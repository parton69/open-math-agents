namespace OddValuation17
/-- A proof-carrying closed search state. The record is built from the sound
certificate checker and contains its ordinary kernel-checked proof. -/
structure CheckedState (st : State) : Type where
  closed : st.Closed
end OddValuation17
