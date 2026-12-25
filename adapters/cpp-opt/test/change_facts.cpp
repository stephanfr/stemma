// Makes a facts file wrong, to test that this is noticed.
//
//   change_facts lie IN OUT    says of every branch that it never goes the way
//                              it does go
#include <fstream>
#include <iostream>

#include "facts.pb.h"

int main(int count, char **arguments) {
  const std::string command = count == 4 ? arguments[1] : "";
  stemma::facts::v1::Facts facts;
  std::ifstream in(count == 4 ? arguments[2] : "", std::ios::binary);
  if (command != "lie" || !facts.ParseFromIstream(&in)) {
    std::cerr << "usage: change_facts lie IN OUT\n";
    return 1;
  }
  for (auto &copy : *facts.mutable_copies())
    for (auto &never : *copy.mutable_never())
      never.set_value(!never.value());
  std::ofstream out(arguments[3], std::ios::binary);
  return facts.SerializeToOstream(&out) ? 0 : 1;
}
