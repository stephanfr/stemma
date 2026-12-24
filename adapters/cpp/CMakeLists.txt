cmake_minimum_required(VERSION 3.28)
project(stemma-adapter-cpp LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

# The versions must be the ones pinned in tools/versions.env.
file(STRINGS ${CMAKE_CURRENT_SOURCE_DIR}/../../tools/versions.env pins REGEX "^[A-Z0-9_]+=")
foreach(pin IN LISTS pins)
  string(REGEX MATCH "^([A-Z0-9_]+)=(.*)$" _ "${pin}")
  set(PIN_${CMAKE_MATCH_1} "${CMAKE_MATCH_2}")
endforeach()

find_package(Protobuf CONFIG REQUIRED)
if(NOT Protobuf_VERSION MATCHES "(^|\\.)${PIN_PROTOBUF_VERSION}(\\.|$)")
  message(FATAL_ERROR "Protocol Buffers ${PIN_PROTOBUF_VERSION} is pinned, found ${Protobuf_VERSION}")
endif()

set(schema_dir ${CMAKE_CURRENT_SOURCE_DIR}/../../schema)
add_library(core_package STATIC ${schema_dir}/core.proto src/package_writer.cpp)
protobuf_generate(TARGET core_package IMPORT_DIRS ${schema_dir})
target_include_directories(core_package PUBLIC src ${CMAKE_CURRENT_BINARY_DIR})
target_link_libraries(core_package PUBLIC protobuf::libprotobuf)

enable_testing()
add_executable(write_sample test/write_sample.cpp)
target_link_libraries(write_sample PRIVATE core_package)
target_compile_options(write_sample PRIVATE -Wall -Wextra -Werror)

add_executable(package_writer_test test/package_writer_test.cpp)
target_link_libraries(package_writer_test PRIVATE core_package)
target_compile_options(package_writer_test PRIVATE -Wall -Wextra -Werror)
add_test(NAME package_writer COMMAND package_writer_test)
