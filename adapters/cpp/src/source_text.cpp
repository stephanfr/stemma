#include "source_text.h"

#include <clang/Lex/Lexer.h>

namespace stemma {

std::string FileNames::name(llvm::StringRef path) const {
  for (const Root &root : roots) {
    llvm::StringRef rest = path;
    if (rest.consume_front(root.path) && rest.consume_front("/"))
      return &root == &roots.front() ? rest.str()
                                     : "@" + root.name + "/" + rest.str();
  }
  const size_t slash = path.rfind('/');
  return "@compiler/" +
         (slash == llvm::StringRef::npos ? path : path.substr(slash + 1)).str();
}

const std::string &FileNames::name(clang::FileID file) {
  auto [entry, added] = names.try_emplace(file);
  if (added)
    if (const auto found = sources.getFileEntryRefForID(file))
      entry->second = name(found->getFileEntry().tryGetRealPathName());
  return entry->second;
}

bool FileNames::known(clang::FileID file) {
  const llvm::StringRef found = name(file);
  return !found.empty() && !found.starts_with("@compiler/");
}

clang::CharSourceRange written_range(clang::SourceRange range,
                                     const clang::SourceManager &sources,
                                     const clang::LangOptions &language) {
  const clang::CharSourceRange outer = sources.getExpansionRange(range);
  if (outer.isInvalid())
    return {};
  clang::SourceLocation end = outer.getEnd();
  if (outer.isTokenRange())
    end = clang::Lexer::getLocForEndOfToken(end, 0, sources, language);
  if (end.isInvalid() ||
      sources.getFileID(outer.getBegin()) != sources.getFileID(end) ||
      sources.getFileOffset(outer.getBegin()) >= sources.getFileOffset(end))
    return {};
  return clang::CharSourceRange::getCharRange(outer.getBegin(), end);
}

core::v1::Location location(clang::CharSourceRange range,
                            const clang::SourceManager &sources,
                            FileNames &files) {
  core::v1::Location result;
  const auto [file, begin] = sources.getDecomposedLoc(range.getBegin());
  const unsigned end = sources.getFileOffset(range.getEnd());
  result.set_file(files.name(file));
  result.set_begin_line(sources.getLineNumber(file, begin));
  result.set_begin_column(sources.getColumnNumber(file, begin));
  result.set_end_line(sources.getLineNumber(file, end));
  result.set_end_column(sources.getColumnNumber(file, end));
  return result;
}

void TokenHash::add(llvm::StringRef text) {
  // The length keeps "a" "bc" and "ab" "c" apart.
  hash.update(std::to_string(text.size()) + ":");
  hash.update(text);
}

void TokenHash::add(clang::CharSourceRange range) {
  const auto [file, begin] = sources.getDecomposedLoc(range.getBegin());
  const unsigned end = sources.getFileOffset(range.getEnd());
  const llvm::StringRef buffer = sources.getBufferData(file);
  clang::Lexer lexer(sources.getLocForStartOfFile(file), language,
                     buffer.begin(), buffer.begin() + begin, buffer.end());
  bool directive = false;
  clang::Token token;
  while (true) {
    lexer.LexFromRawLexer(token);
    if (token.is(clang::tok::eof) ||
        sources.getFileOffset(token.getLocation()) >= end)
      break;
    if (token.isAtStartOfLine()) {
      if (directive)
        add("\n");
      directive = token.is(clang::tok::hash);
    }
    add(clang::Lexer::getSpelling(token, sources, language));
  }
}

std::string TokenHash::finish() {
  const std::array<uint8_t, 32> digest = hash.final();
  return {digest.begin(), digest.end()};
}

} // namespace stemma
