import BSV2.Tiles
import BSV2.Pairs

/-! Each bit of an ordinary integer supplies one Boolean coordinate.
A pass through bit j adds the upper member of every pair to the lower.
The upper member is unchanged, so all writes can be performed in place. -/
namespace BSV2.RAM.Cube
open Packed.Bits Tensor
variable {k j : ℕ} {x y : Ix k}

def coords (x : Ix k) : BoolGrid k := fun i => if bit x i.val then 1 else 0

theorem coords_bijective (k : ℕ) : Function.Bijective (coords (k:=k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Ix,BoolGrid]⟩
  intro x y h
  apply Packed.Bits.ext
  intro i hi
  have he := congrFun h ⟨i,hi⟩
  change (if bit x i then (1:Fin 2) else 0) = (if bit y i then 1 else 0) at he
  cases hx : bit x i <;> cases hy : bit y i <;> simp_all only [Bool.false_eq_true,
    ite_true,ite_false,one_ne_zero,zero_ne_one]

def allowed (j : ℕ) (x y : Ix k) := ∀ i : Fin k,
  bit x i.val = bit y i.val ∨ i.val < j ∧ bit x i.val = false ∧ bit y i.val = true

instance (j : ℕ) (x y : Ix k) : Decidable (allowed j x y) := by
  unfold allowed
  infer_instance

theorem allowed_zero : allowed 0 x y ↔ x=y := by
  constructor
  · intro h
    exact Packed.Bits.ext (fun i hi => (h ⟨i,hi⟩).resolve_right (fun he => Nat.not_lt_zero _ he.1))
  · rintro rfl
    exact fun _ => Or.inl rfl

theorem allowed_all : allowed k x y ↔ ∀ i, coords x i ≤ coords y i := by
  apply forall_congr'
  intro i
  simp only [coords,i.isLt,true_and]
  cases bit x i.val <;> cases bit y i.val <;> decide

theorem allowed_here (hj : j < k) (h : allowed j x y) : bit x j = bit y j :=
  (h ⟨j,hj⟩).resolve_right (fun he => (lt_irrefl j) he.1)

theorem matches_bit (he : bit x j = bit y j) :
    allowed (j+1) x y ↔ allowed j x y := by
  apply forall_congr'
  intro i
  by_cases h : i.val = j
  · simp [h,he]
  · simp only [show i.val < j+1 ↔ i.val < j by omega]

theorem changes (hx : bit x j = false) (hy : bit y j = true) :
    allowed (j+1) x y ↔ allowed j (flip j x) y := by
  apply forall_congr'
  intro i
  rw [bit_flip _ _ i.isLt]
  by_cases h : j = i.val
  · simp [← h,hx,hy]
  · simp only [h,decide_false,Bool.xor_false,show i.val < j+1 ↔ i.val < j by omega]

variable {R : Type} [CommRing R]
def value (v : Ix k → R) (j : ℕ) (x : Ix k) :=
  ∑ y : Ix k, if allowed j x y then v y else 0

theorem start (v : Ix k → R) (x : Ix k) : value v 0 x = v x := by simp [value,allowed_zero]

theorem finish (v : BoolGrid k → R) (x : Ix k) :
    value (v ∘ coords) k x = shearPower k v (coords x) := by
  rw [value,shearPower,← Equiv.sum_comp (Equiv.ofBijective coords (coords_bijective k))]
  apply Finset.sum_congr rfl
  intro y _
  simp only [allowed_all,Function.comp_apply]
  rfl

theorem same (hj : j < k) (hx : bit x j = true) (v : Ix k → R) :
    value v (j+1) x = value v j x := by
  apply Finset.sum_congr rfl
  intro y _
  cases hy : bit y j with
  | true => simp only [matches_bit (hx.trans hy.symm)]
  | false =>
    have h1 : ¬allowed (j+1) x y := fun h => by
      have he := h ⟨j,hj⟩
      simp [hx,hy] at he
    have h2 : ¬allowed j x y := fun h => by
      have he := allowed_here hj h
      simp [hx,hy] at he
    rw [ite_eq_right h1,ite_eq_right h2]

theorem change (hj : j < k) (hx : bit x j = false) (v : Ix k → R) :
    value v (j+1) x = value v j x + value v j (flip j x) := by
  unfold value
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases hy : bit y j with
  | true =>
    have h1 : ¬ allowed j x y := fun h => by
      have he := allowed_here hj h
      simp [hx,hy] at he
    simp only [changes hx hy,h1,ite_false,zero_add]
  | false =>
    have h1 : ¬ allowed j (flip j x) y := fun h => by
      have he := allowed_here hj h
      simp [bit_flip _ _ hj,hx,hy] at he
    simp only [matches_bit (hx.trans hy.symm),h1,ite_false,add_zero]

end BSV2.RAM.Cube
