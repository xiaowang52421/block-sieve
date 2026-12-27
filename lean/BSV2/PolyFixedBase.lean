import BSV2.PolyTapeLayout
import BSV2.PolyTapeQuery
import BSV2.LunaSelectPolyCoeff
import BSV2.LunaReachPolyProducedShape
import BSV2.LunaSpacePolyListBase

/-! A constant operand is transformed once by the generator. The resulting words are the scalar coefficients of the linear middle layer. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

def VecAt {b : ℕ} (m : Mem) (a W : ℕ) (v : ℕ → ZMod b) :=
  ArrayAt m a W (fun j => (v j).val)

def slot (a W i : ℕ) := a+i*W

def bytes (U : ℕ) := (depth U+1)*width U

def values {b : ℕ} (l U : ℕ) (x : ℕ → ZMod b) (i : ℕ) :=
  run (width U) (front l U) x i

def result {b : ℕ} (l U : ℕ) (x : ℕ → ZMod b) := values l U x (depth U)

theorem slot_next (a W i : ℕ) : slot a W i+W=slot a W (i+1) := by
  rw [slot,slot,Nat.succ_mul,Nat.add_assoc]

theorem slot_mono (a W : ℕ) : Monotone (slot a W) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem slot_zero (a W : ℕ) : slot a W 0 = a := by simp [slot]

theorem bytes_end (a U : ℕ) : slot a (width U) (depth U+1) = a+bytes U := rfl

theorem frozen_width (h : Live origin Γ U) : Frozen Γ (fun x => width (U x)) :=
  fun _ _ _ t => (brief_width (live_brief (h.trans t))).num

theorem frozen_depth (h : Live origin Γ U) : Frozen Γ (fun x => depth (U x)) :=
  fun _ _ _ t => (brief_depth (live_brief (h.trans t))).num

theorem frozen_slot (ha : Frozen Γ a) (hw : Frozen Γ W) (hi : Frozen Γ i) :
    Frozen Γ (fun x => slot (a x) (W x) (i x)) := ha.add (hi.mul hw)

theorem frozen_bytes (h : Live origin Γ U) : Frozen Γ (fun x => bytes (U x)) :=
  ((frozen_depth h).add (.const 1)).mul (frozen_width h)

end BSV2.Appendix.Product.Tape.Fixed
