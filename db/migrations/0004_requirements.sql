-- What another document asks for, such as a standard, is an item of its own.
ALTER TABLE item DROP CONSTRAINT item_kind_check;
ALTER TABLE item ADD CONSTRAINT item_kind_check CHECK (kind IN
  ('chapter','prose','definition','contract','type_invariant',
   'loop_invariant','requirement','anchor'));
