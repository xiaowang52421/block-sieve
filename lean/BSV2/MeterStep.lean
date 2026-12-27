import BSV2.MachineProblem
import BSV2.LunaReachBitCost

/-! Charge the comparison, branch and join inside word-operation macros. Branch-on-zero also pays for its comparison. Failure of an operand or word operation is preserved. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

def meteredAct (pc : ℕ) (w : Data (2^bits) R) :
    Instr → Option ((ℕ × Data (2^bits) R) × ℕ)
  | .op d o i j => do
    let x ← w.read i
    let y ← w.read j
    if o.legal y.val then
      let u := (macroCode o).eval (BitVec.ofFin x) (BitVec.ofFin y)
      let v ← w.set d u.toNat
      return ((pc+1,v),(macroCode o).cost (BitVec.ofFin x) (BitVec.ofFin y))
    else none
  | .bz i j => do return (← (Instr.bz i j).act pc w,2)
  | a => do return (← a.act pc w,1)

def Tracks {A : Type} (z : Option A) (m : Option (A × ℕ)) : Prop :=
  (z=none ∧ m=none) ∨ ∃ x t, z=some x ∧ m=some (x,t) ∧ 1 ≤ t ∧ t ≤ 4

theorem macro_positive (o : Op) (x y : BitVec bits) : 1 ≤ (macroCode o).cost x y := by
  cases o <;> simp only [macroCode, Code.cost] <;> first | exact le_rfl | split <;> decide

theorem Tracks.unit {A : Type} (x : Option A) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 4) :
    Tracks x (do return (← x,i)) := by
  cases x with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some u => exact Or.inr ⟨u,i,rfl,rfl,hi,hi'⟩

theorem meteredAct_spec (pc : ℕ) (w : Data (2^bits) R) (i : Instr) :
    Tracks (wordAct pc w i) (meteredAct pc w i) := by
  cases i with
  | op d o i j =>
    simp only [wordAct,meteredAct,macroCode_eval]
    cases w.read i with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some x =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases w.read j with
      | none => exact Or.inl ⟨rfl,rfl⟩
      | some y =>
        simp only [Option.bind_some]
        split
        · cases w.set d (wordOp o ⟨x⟩ ⟨y⟩).toNat with
          | none => exact Or.inl ⟨rfl,rfl⟩
          | some v => exact Or.inr ⟨(pc+1,v),_,rfl,rfl,macro_positive o ⟨x⟩ ⟨y⟩,
              macroCode_cost o ⟨x⟩ ⟨y⟩⟩
        · exact Or.inl ⟨rfl,rfl⟩
  | bz i j => exact Tracks.unit _ (by decide : 1 ≤ 2) (by decide)
  | _ => exact Tracks.unit _ (by decide : 1 ≤ 1) (by decide)

end BSV2.RAM.Machine
