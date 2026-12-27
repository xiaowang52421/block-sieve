import BSV2.MeterStep

/-! Fetch from the fixed array and run the finite arithmetic macros. Both success and failure coincide with the instruction semantics. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

abbrev WordState (P : List Instr) (bits R : ℕ) := State P (2^bits) R

def meteredNext (P : List Instr) (w : WordState P bits R) :
    Option (WordState P bits R × ℕ) := do
  let i ← P.toArray[w.1.val]?
  let ((j,v),c) ← meteredAct w.1.val w.2 i
  if hj : j ≤ P.toArray.size then
    return ((⟨j,Nat.lt_succ_of_le (hj.trans_eq (array_size_eq (show P.toArray.toList = P from List.toList_toArray)))⟩,v),c)
  else none

theorem meteredNext_spec (w : WordState P bits R) :
    Tracks (wordArrayNext P P.toArray (by simp) w) (meteredNext P w) := by
  unfold meteredNext wordArrayNext
  cases P.toArray[w.1.val]? with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some i =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rcases meteredAct_spec w.1.val w.2 i with ⟨h,g⟩ | ⟨⟨j,v⟩,c,h,g,hc,hd⟩
    · rw [h,g]
      exact Or.inl ⟨rfl,rfl⟩
    · simp only [h,g,Option.bind_some]
      split
      · exact Or.inr ⟨_,c,rfl,rfl,hc,hd⟩
      · exact Or.inl ⟨rfl,rfl⟩

def meteredRun (P : List Instr) : ℕ → WordState P bits R → Option (WordState P bits R × ℕ)
  | 0, w => some (w,0)
  | a+1, w => do
    let (u,c) ← meteredNext P w
    let (v,d) ← meteredRun P a u
    return (v,c+d)

end BSV2.RAM.Machine
