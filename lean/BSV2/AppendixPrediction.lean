import BSV2.AppendixAffine

/-! A finite sum of products of affine factors for the predictor. -/
namespace BSV2.Appendix
open Finset
variable {K : Type} [CommRing K] {l M : ℕ}

abbrev Atom (l M : ℕ) := Fin M × Fin l
abbrev Term (l M : ℕ) := Fin (span M+1) × Finset (Atom l M)

def activeAtoms (k β : Plane l M) : Finset (Atom l M) :=
  univ.filter fun a => a.2.val < (k a.1 + β a.1).val

def atomValue (K : Type) [CommRing K] (β : Plane l M) (a : Atom l M) (k : Plane l M) : K :=
  if a ∈ activeAtoms k β then 1 else 0

def phaseProduct (F : Phase K l) (k : Plane l M) := χ F (∑ i, k i)

def predictor (F : Phase K l) (β k : Plane l M) :=
  χ F (-(∑ i, β i)) * series F.root (start l M) (span M) (digitSum k β)

def weight (F : Phase K l) (β : Plane l M) (t : Term l M) :=
  if t.2.card = t.1.val then
    χ F (-(∑ i, β i)) * coeff F.root (start l M) (span M) t.1.val else 0

theorem phaseProduct_period (F : Phase K l) (k : Plane l M) :
    phaseProduct F k ^ l = 1 := χ_period .. 

theorem count_lt {n : ℕ} (hn : n ≤ l) :
    (∑ j : Fin l, if j.val < n then 1 else 0) = n := by
  rw [Finset.sum_fin_eq_sum_range]
  calc
    _ = ∑ j ∈ range n, (1:ℕ) := by
      rw [← sum_subset (range_mono hn) (f:=fun j => if _h : j < l then
        (if j < n then 1 else 0) else 0)
        (by intro j _ hj; have := Nat.le_of_not_gt (mt mem_range.mpr hj); split <;> simp [this])]
      exact sum_congr rfl fun j hj => by
        have h := mem_range.mp hj
        simp [h,h.trans_le hn]
    _ = _ := by simp

variable [NeZero l]

theorem activeAtoms_card (k β : Plane l M) : (activeAtoms k β).card = digitSum k β := by
  rw [activeAtoms,card_filter,Fintype.sum_prod_type,digitSum]
  exact sum_congr rfl fun i _ => count_lt (ZMod.val_lt (k i + β i)).le

theorem affine_atom (F : Phase K l) (β : Plane l M) (a : Atom l M) :
    Affine F (atomValue K β a) := by
  have h := affine_axis F a.1 (fun z => if a.2.val < (z+β a.1).val then 1 else 0)
  unfold atomValue
  simpa only [activeAtoms,mem_filter,mem_univ,true_and] using h

theorem digitSum_cast (k β : Plane l M) :
    (digitSum k β:ZMod l) = (∑ i, k i) + ∑ i, β i := by
  simp only [digitSum,Nat.cast_sum,ZMod.natCast_zmod_val,sum_add_distrib]

theorem predictor_eq (F : Phase K l) {k β : Plane l M} (h : β ∉ outliers k) :
    predictor F β k = phaseProduct F k := by
  obtain ⟨h1,h2⟩ := regular_shift h
  rw [predictor,series_exact _ h1 h2,← χ_nat F,← χ_add,digitSum_cast,phaseProduct]
  congr 1
  abel

theorem prediction_terms (F : Phase K l) (β k : Plane l M) :
    (∑ t : Term l M, weight F β t * ∏ a ∈ t.2, atomValue K β a k) = predictor F β k := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin (span M+1), χ F (-(∑ j, β j)) * coeff F.root (start l M) (span M) i.val *
        ((activeAtoms k β).card.choose i.val : K) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [weight,atomValue,subsets_binomial]
    _ = _ := by
      rw [activeAtoms_card,Fin.sum_univ_eq_sum_range (fun i =>
        χ F (-(∑ j, β j)) * coeff F.root (start l M) (span M) i * ((digitSum k β).choose i:K))]
      simp only [predictor,series,mul_sum,mul_assoc]

end BSV2.Appendix
