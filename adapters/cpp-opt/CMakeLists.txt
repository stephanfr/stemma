# Part of the C++ adapter's build, which finds LLVM and Protocol Buffers.

# What the adapter and the plugin have to agree on. Nothing in it can be seen
# from outside of the plugin, since Clang may use other libraries of its own.
add_library(release_code STATIC
  ${schema_dir}/facts.proto src/apply.cpp src/code_hash.cpp)
protobuf_generate(TARGET release_code IMPORT_DIRS ${schema_dir})
set_target_properties(release_code PROPERTIES
  POSITION_INDEPENDENT_CODE ON CXX_VISIBILITY_PRESET hidden VISIBILITY_INLINES_HIDDEN ON)
target_include_directories(release_code PUBLIC src ${CMAKE_CURRENT_BINARY_DIR})
target_include_directories(release_code SYSTEM PUBLIC ${LLVM_INCLUDE_DIRS})
target_compile_options(release_code PRIVATE -Wall -Wextra -Werror)
target_link_libraries(release_code PUBLIC protobuf::libprotobuf)

# LLVM itself is the one inside of the Clang that loads it.
add_library(stemma-facts MODULE src/plugin.cpp)
set_target_properties(stemma-facts PROPERTIES
  PREFIX "" CXX_VISIBILITY_PRESET hidden VISIBILITY_INLINES_HIDDEN ON)
target_compile_options(stemma-facts PRIVATE -fno-rtti -Wall -Wextra -Werror)
target_link_libraries(stemma-facts PRIVATE release_code)
target_link_options(stemma-facts PRIVATE -Wl,--exclude-libs,ALL)

add_executable(change_facts test/change_facts.cpp)
target_link_libraries(change_facts PRIVATE release_code)
target_compile_options(change_facts PRIVATE -Wall -Wextra -Werror)
