#include "package_writer.h"

#include <google/protobuf/io/coded_stream.h>
#include <google/protobuf/io/zero_copy_stream_impl.h>
#include <sys/stat.h>
#include <unistd.h>

#include <cerrno>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <system_error>

namespace stemma {

namespace {

[[noreturn]] void fail(const std::filesystem::path &path, const char *what) {
  throw std::runtime_error(path.string() + ": " + what + ": " +
                           std::generic_category().message(errno));
}

bool write_all(int file, const google::protobuf::MessageLite &package) {
  google::protobuf::io::FileOutputStream output(file);
  {
    google::protobuf::io::CodedOutputStream coded(&output);
    coded.SetSerializationDeterministic(true);
    if (!package.SerializeToCodedStream(&coded))
      return false;
  }
  return output.Flush();
}

} // namespace

void write_package(const google::protobuf::MessageLite &package,
                   const std::filesystem::path &path) {
  // In the same directory, since a rename cannot cross file systems.
  std::string temporary = path.string() + ".XXXXXX";
  const int file = mkstemp(temporary.data());
  if (file < 0)
    fail(path, "cannot create a temporary file beside it");

  const bool written =
      write_all(file, package) && fchmod(file, 0644) == 0 && fsync(file) == 0;
  const int write_error = errno;
  const bool closed = close(file) == 0;
  if (!written || !closed) {
    if (!written)
      errno = write_error;
    const int error = errno;
    unlink(temporary.c_str());
    errno = error;
    fail(path, "cannot write");
  }
  if (rename(temporary.c_str(), path.c_str()) != 0) {
    const int error = errno;
    unlink(temporary.c_str());
    errno = error;
    fail(path, "cannot rename the finished file");
  }
}

} // namespace stemma
