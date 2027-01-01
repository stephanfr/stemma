// A ring of bytes that one task fills while another one empties it, as a
// miniature of the one in the TCP connection. The faults in `broken` are
// deliberate.

using u8 = unsigned char;
using u32 = unsigned int;
using size = unsigned long;

namespace shared {
class Atomic {
public:
  u32 load() const { return __atomic_load_n(&value_, __ATOMIC_SEQ_CST); }
  void store(u32 value) { __atomic_store_n(&value_, value, __ATOMIC_SEQ_CST); }

private:
  u32 value_;
};

struct Cell {
  u8 bytes[1];
};

struct Block {
  u8 bytes[8];
};

// `first` and `next` start over after twice the size.
struct Ring {
  u8 *bytes;
  u32 size;
  Atomic first;
  Atomic next;

  u32 slot(u32 at) const { return at < size ? at : at - size; }
  u32 after(u32 at) const { return at + 1 == 2 * size ? 0 : at + 1; }
  u32 length() const {
    const u32 from = first.load();
    const u32 to = next.load();
    return to >= from ? to - from : to + 2 * size - from;
  }
};

inline void add(u32 &to, u32 what) { to += what; }

// Where the first byte is. There has to be one.
struct Place {
  const u8 *at;
};
__attribute__((noinline)) Place front(const Ring &r) { return {r.bytes + r.slot(r.first.load())}; }

extern const u8 names[4] = {'w', 'x', 'y', 'z'};

// Somebody will write to this memory later.
struct Loan {
  u8 *at;
};
__attribute__((noinline)) void lend(Loan &to, u8 *memory) { to.at = memory; }
} // namespace shared

namespace broken {
using namespace shared;

// The reader may already look at the byte before it is there.
u32 put(Ring &r, const u8 *from) {
  if (r.length() == r.size)
    return 0;
  const u32 at = r.next.load();
  r.next.store(r.after(at));
  r.bytes[r.slot(at)] = *from;
  return 1;
}

// Forgets that the ring can be full.
u32 fill(Ring &r, const u8 *from) {
  const u32 at = r.next.load();
  r.bytes[r.slot(at)] = *from;
  r.next.store(r.after(at));
  return 1;
}

// The second byte is there already, but it forgets the first one.
void join(Ring &r, const u8 *from) {
  (void)from;
  const u32 at = r.after(r.next.load());
  r.next.store(r.after(at));
}

// The writer may already have put another byte there. Returns how many bytes it took.
u32 take(Ring &r, Cell &to) {
  if (r.length() == 0)
    return 0;
  const u32 at = r.first.load();
  r.first.store(r.after(at));
  to.bytes[0] = r.bytes[r.slot(at)];
  return 1;
}

// The bytes it writes may be some of those it still has to read.
void shift(Block &b, u32 n) { __builtin_memcpy(b.bytes + 3, b.bytes, n); }

// One byte too many is possible.
u8 fit(Block &b, const u8 *from, u32 n) {
  __builtin_memcpy(b.bytes, from, n <= 9 ? n : 9);
  return n < 8 ? 0 : b.bytes[7];
}

// Takes one byte more than there is.
struct Fresh {
  Ring ring;
  Fresh(u8 *memory, u32 length);
};
Fresh::Fresh(u8 *memory, u32 length) : ring{memory, length + 1, {}, {}} {}

// Leaves something out if `n` is odd.
u32 climb(u32 n) {
  u32 at = 0;
  while (at < n)
    add(at, 2);
  return at;
}

// Gives up the byte before it is read.
u8 first(Ring &r) {
  const Place place = front(r);
  r.first.store(r.after(r.first.load()));
  return *place.at;
}

// Somebody could have made a ring of these bytes.
u8 name(Ring &r, const u8 *notes) { return notes[r.length() & 3]; }

// Nobody can write to a constant.
void lend_names(Loan &to) { lend(to, const_cast<u8 *>(names)); }

// Only the contract is wrong: these bytes may be a constant.
void hand_on(Loan &to, u8 *memory) { lend(to, memory); }
} // namespace broken

namespace fixed {
using namespace shared;

u32 put(Ring &r, const u8 *from) {
  if (r.length() == r.size)
    return 0;
  const u32 at = r.next.load();
  r.bytes[r.slot(at)] = *from;
  r.next.store(r.after(at));
  return 1;
}

u32 fill(Ring &r, const u8 *from) {
  if (r.length() >= r.size)
    return 0;
  const u32 at = r.next.load();
  r.bytes[r.slot(at)] = *from;
  r.next.store(r.after(at));
  return 1;
}

void join(Ring &r, const u8 *from) {
  const u32 at = r.next.load();
  r.bytes[r.slot(at)] = *from;
  r.next.store(r.after(r.after(at)));
}

u32 take(Ring &r, Cell &to) {
  if (r.length() == 0)
    return 0;
  const u32 at = r.first.load();
  to.bytes[0] = r.bytes[r.slot(at)];
  r.first.store(r.after(at));
  return 1;
}

void shift(Block &b, u32 n) { __builtin_memcpy(b.bytes + 4, b.bytes, n); }

u8 fit(Block &b, const u8 *from, u32 n) {
  __builtin_memcpy(b.bytes, from, n <= 8 ? n : 8);
  return n < 8 ? 0 : b.bytes[7];
}

struct Fresh {
  Ring ring;
  Fresh(u8 *memory, u32 length);
};
Fresh::Fresh(u8 *memory, u32 length) : ring{memory, length, {}, {}} {}

u32 climb(u32 n) {
  u32 at = 0;
  while (at < n)
    add(at, 1);
  return at;
}

u8 first(Ring &r) {
  const u8 byte = *front(r).at;
  r.first.store(r.after(r.first.load()));
  return byte;
}

u8 name(Ring &r, const u8 *notes) {
  (void)notes;
  return names[r.length() & 3]; }

struct Notes {
  u8 bytes[4];
};
void lend_names(Loan &to, Notes &own) {
  for (u32 i = 0; i < 4; ++i)
    own.bytes[i] = names[i];
  lend(to, own.bytes);
}

void hand_on(Loan &to, u8 *memory) { lend(to, memory); }
} // namespace fixed

namespace unsupported {
u8 local(u32 n, const u8 *from) {
  u8 to[4] = {};
  __builtin_memcpy(to, from, n <= 4 ? n : 4);
  return to[3];
}
} // namespace unsupported
