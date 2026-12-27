import BSV2.AppendixRectangles

/-!
Explicit orthogonality representation over ZMod l. Repeated coordinate
tests give an ambient space of dimension 1+(l-1)(Lq)^(l-1), avoiding
a quotient by a radical. The leading coordinate is always one.
-/
namespace BSV2.Appendix
open Finset
variable {K : Type} [CommRing K] {l L t a : ℕ}

abbrev Sample (l L : ℕ) := Fin (l-1) → Fin L
abbrev Sampled (l t : ℕ) := Fin (l-1) → Letter t
abbrev Aux (l L t : ℕ) := Sample l L × Sampled l t × Fin (l-1)

def auxDim (l L t : ℕ) := (l-1)*(L*2^t)^(l-1)

theorem aux_card (l L t : ℕ) : Fintype.card (Aux l L t) = auxDim l L t := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun (β:=Letter t),
    Fintype.card_fin,Fintype.card_fin,letter_card,auxDim,mul_pow]
  ring

def probe (l : ℕ) (v : Label L t) (u : Aux l L t) : ZMod l :=
  if v ∘ u.1 = u.2.1 then 1 else 0

theorem agrees_cast (l : ℕ) (v w : Label L t) :
    (agrees v w:ZMod l) = ∑ i, if v i = w i then 1 else 0 := by
  rw [agrees,same,sum_boole]

theorem sample_sum (l : ℕ) (v w : Label L t) :
    (∑ x : Sample l L, if v ∘ x = w ∘ x then (1:ZMod l) else 0) =
      (agrees v w:ZMod l)^(l-1) := by
  calc
    _ = ∑ x : Sample l L, ∏ i, if v (x i) = w (x i) then (1:ZMod l) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [prod_ite_zero,prod_const_one]
      have he : (∀ i ∈ (univ : Finset (Fin (l-1))), v (x i) = w (x i)) ↔ v ∘ x = w ∘ x :=
        ⟨fun h => funext fun i => h i (mem_univ _),fun h i _ => congrFun h i⟩
      simp only [he]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin (l-1)) j => if v j = w j then (1:ZMod l) else 0),
          prod_const,card_univ,Fintype.card_fin,agrees_cast]

theorem probe_sample (l : ℕ) (v w : Label L t) (x : Sample l L) :
    (∑ y : Sampled l t, ∑ z : Fin (l-1), probe l v (x,y,z)*probe l w (x,y,z)) =
      ((l-1:ℕ):ZMod l) * (if v ∘ x = w ∘ x then 1 else 0) := by
  rw [sum_eq_single_of_mem (v ∘ x) (mem_univ _)]
  · by_cases h : w ∘ x = v ∘ x
    · simp [probe,h]
    · simp [probe,h,Ne.symm h]
  · intro y _ hy
    simp [probe,Ne.symm hy]

theorem probe_dot (hl : 1 ≤ l) (v w : Label L t) :
    dot (probe l v) (probe l w) = -(agrees v w:ZMod l)^(l-1) := by
  rw [dot,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,probe_sample]
  rw [← mul_sum,sample_sum,Nat.cast_sub hl,ZMod.natCast_self,Nat.cast_one,zero_sub,neg_one_mul]

theorem probe_isotropic (hl : 2 ≤ l) (v : Label (l*a) t) :
    dot (probe l v) (probe l v) = 0 := by
  rw [probe_dot (by omega), (agrees_all v v).mpr rfl, Nat.cast_mul, ZMod.natCast_self,
      zero_mul,zero_pow (by omega : l-1 ≠ 0),neg_zero]

theorem probe_orthogonal [hl : Fact l.Prime] {v w : Label L t}
    (hn : ¬ l ∣ agrees v w) : 1 + dot (probe l v) (probe l w) = 0 := by
  have h : (agrees v w:ZMod l) ≠ 0 :=
    fun he => hn ((ZMod.natCast_eq_zero_iff ..).mp he)
  rw [probe_dot hl.out.pos,ZMod.pow_card_sub_one_eq_one h,add_neg_cancel]

def Orthogonal (l : ℕ) (r : Rect K (Label L t)) :=
  ∀ v ∈ r.src, ∀ w ∈ r.dst, 1 + dot (probe l v) (probe l w) = 0

theorem high_orthogonal [Fact l.Prime] (K : Type) [CommRing K] (T a : ℕ) (r : High L t) :
    Orthogonal l (highRect K l T a r) := by
  intro v hv w hw
  exact probe_orthogonal ((high_unique l r v w).mp
    ⟨(mem_endpoints ..).mp hv,(mem_endpoints ..).mp hw⟩).1

end BSV2.Appendix
