import BSV2.WaveLocal

/-! Small frequency constants. Compute one representative for each key
before entering the frequency loop. At most 12005 rows per frequency
are evaluated by the geometric algorithm, independently of P.r. -/
namespace BSV2.Wave
open Packed FourierData Finset Layout
variable {b n S : ℕ} {P : Layout S} {E : Type}
variable [CommRing E] [Algebra (ZMod b) E]

def matching (P : Layout S) (n : ℕ) (t : WeightKey) :=
  (range (3 * P.len n)).filter fun w => P.key n w = t

def representative (P : Layout S) (n : ℕ) (t : WeightKey) := (matching P n t).sup id

theorem same_key {w : ℕ} (hw : w < 3 * P.len n) :
    P.key n (representative P n (P.key n w)) = P.key n w := by
  have hm : w ∈ matching P n (P.key n w) := mem_filter.mpr ⟨mem_range.mpr hw,rfl⟩
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup _ ⟨w,hm⟩ id
  exact (congrArg (P.key n) he).trans (mem_filter.mp hj).2

theorem key_count : Fintype.card WeightKey = 5*7^4 := by simp [WeightKey]

variable [NeZero b] (D : FourierData (ZMod b) E P)

def cached (n : ℕ) (t : WeightKey) : Strips b (H n) P.N (Fin P.e) :=
  stripe (H n) (fun p => D.prepared n p.1.val (representative P n t) p.2.val)

def constants (n : ℕ) : Strips b (H n) P.N (Wide P n) :=
  fun d i => if i.1.val < 3*P.len n then
    cached D n (P.key n i.1.val) d i.2 else writeVec 0

def weights (n : ℕ) (i : Fin P.N × Wide P n) := D.weight n i.1.val i.2

theorem constants_eq (n : ℕ) : constants D n = stripe (H n) (weights D n) := by
  funext d i
  by_cases hi : i.1.val < 3*P.len n
  · simp only [constants,ite_eq_left hi,cached,stripe,Function.comp_apply]
    apply congrArg writeVec
    funext s
    simp only [packGroup,weights,weight,ite_eq_left hi]
    split
    · rw [D.prepared_constant n _ (same_key hi)]
    · rfl
  · simp only [constants,ite_eq_right hi,stripe,Function.comp_apply]
    apply congrArg writeVec
    funext s
    simp [packGroup,weights,weight,hi]

end BSV2.Wave
