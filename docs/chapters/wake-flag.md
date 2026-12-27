# The wake flag

Two tasks work at both ends of a buffer. Now and then one of them finds nothing to do and goes to sleep, and the other one has to wake it as soon as there is something. A small flag says whether anybody wants to be woken. The *waiter* sets it, the *waker* takes it.

```stemma
type minimaltcpip::wake_flag
  tasks waiter, waker
  waiter changes set_ where uint32(set_) == 1 or uint32(set_) == uint32(old set_)
  waker changes set_ where uint32(set_) == 0 or uint32(set_) == uint32(old set_)

contract minimaltcpip::wake_flag::wake_flag(this, set: bool)
  changes this
  leaves uint32(this.set_) == (if set then 1 else 0)
```

## Why no wake-up is missed

It is easy to get this wrong. If the waiter looks first and then sets the flag, the waker may bring something in between, find no flag, and wake nobody. So both have to keep to an order:

- The waiter sets the flag, and looks again **after** that. It only sleeps if there is still nothing.
- The waker first brings something, and looks at the flag **after** that.

Whichever of them is first, the other one sees what it did. In a contract, `waits(flag, condition)` says that a function kept to the first rule, and `nobody_waits(flag, condition)` that it kept to the second one. The condition is what the waiter waits for. Only the waker can make it true, and only the waiter can make it false again.

Here the flag is alone, so the conditions say nothing yet. The chapters about the buffers fill them in.

```stemma
contract minimaltcpip::wake_flag::set(this)
  by waiter
  changes this
  leaves waits(this.set_, false)

contract minimaltcpip::wake_flag::take(this)
  by waker
  changes this
  returns some r where r or nobody_waits(this.set_, true)
```

That the waker calls such a function every time it has brought something is not said here. Nor is it proved that the task that was woken runs some time later: that is up to the scheduler.
