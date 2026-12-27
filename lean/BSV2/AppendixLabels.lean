import BSV2.AppendixBinomial

/-!
Low rectangles. An index specifies a subset of a copies of positions from
the repeated coordinate set, together with the common letters there.
-/
namespace BSV2.Appendix
open Finset
variable {K : Type} [CommRing K] {t L a T : ℕ}

abbrev Letter (t : ℕ) := Fin t → Bool
abbrev Label (L t : ℕ) := Fin L → Letter t

theorem letter_card (t : ℕ) : Fintype.card (Letter t) = 2^t := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem label_card (L t : ℕ) : Fintype.card (Label L t) = (2^t)^L := by
  rw [Fintype.card_fun,letter_card,Fintype.card_fin]

def same (v w : Label L t) := (univ : Finset (Fin L)).filter fun i => v i = w i
def agrees (v w : Label L t) := (same v w).card

theorem agrees_le (v w : Label L t) : agrees v w ≤ L :=
  ((card_filter_le ..).trans_eq (card_univ ..)).trans_eq (Fintype.card_fin _)

theorem agrees_all (v w : Label L t) : agrees v w = L ↔ v = w := by
  constructor
  · intro h
    have he : same v w = univ :=
      eq_univ_of_card _ (h.trans (Fintype.card_fin _).symm)
    exact funext fun i => (mem_filter.mp (show i ∈ same v w by rw [he]; exact mem_univ _)).2
  · rintro rfl
    simp [agrees,same]

abbrev Positions (L T : ℕ) := Fin L × Fin T
abbrev Subsets (L T a : ℕ) := ↥(powersetCard a (univ : Finset (Positions L T)))
abbrev Low (L t T a : ℕ) := Σ S : Subsets L T a, ↥S.val → Letter t

theorem low_card (L t T a : ℕ) :
    Fintype.card (Low L t T a) = (L*T).choose a * (2^t)^a := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _S : Subsets L T a, (2^t)^a := by
      refine sum_congr rfl fun S _ => ?_
      rw [Fintype.card_fun,letter_card,Fintype.card_coe,(mem_powersetCard.mp S.property).2]
    _ = _ := by
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe,card_powersetCard,card_univ,
        Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

def letters (S : Subsets L T a) (v : Label L t) (i : ↥S.val) := v i.val.1

def containsLow (r : Low L t T a) (v : Label L t) := r.2 = letters r.1 v

instance (r : Low L t T a) (v : Label L t) : Decidable (containsLow r v) := by
  unfold containsLow
  infer_instance

theorem low_agree (S : Subsets L T a) (v w : Label L t) :
    letters S v = letters S w ↔ S.val ⊆ same v w ×ˢ (univ : Finset (Fin T)) := by
  constructor
  · intro h i hi
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,congrFun h ⟨i,hi⟩⟩,mem_univ _⟩
  · intro h
    funext i
    exact (mem_filter.mp (mem_product.mp (h i.property)).1).2

theorem low_fixed (K : Type) [CommRing K] (S : Subsets L T a) (v w : Label L t) :
    (∑ c : ↥S.val → Letter t, if containsLow (a:=a) ⟨S,c⟩ v ∧ containsLow ⟨S,c⟩ w
      then (1:K) else 0) =
    if S.val ⊆ same v w ×ˢ (univ : Finset (Fin T)) then 1 else 0 := by
  rw [sum_eq_single_of_mem (letters S v) (mem_univ _)]
  · simp only [containsLow,true_and,low_agree]
  · intro c _ hc
    exact ite_eq_right (fun h => hc h.1)

theorem subset_count {A : Type} [Fintype A] [DecidableEq A] (K : Type) [CommRing K]
    (S : Finset A) (a : ℕ) :
    (∑ U : ↥(powersetCard a (univ : Finset A)), if U.val ⊆ S then (1:K) else 0) =
      (S.card.choose a:K) := by
  let P := powersetCard a (univ : Finset A)
  have he : P.filter (· ⊆ S) = powersetCard a S := by
    ext U
    simp [P,mem_powersetCard,and_comm]
  rw [← sum_subtype P (p:=fun x => x ∈ P) (fun _ => Iff.rfl)
      (fun U => if U ⊆ S then (1:K) else 0),sum_boole,he,card_powersetCard]

theorem low_sum (K : Type) [CommRing K] (T a : ℕ) (v w : Label L t) :
    (∑ r : Low L t T a, if containsLow r v ∧ containsLow r w then (1:K) else 0) =
      (((agrees v w*T).choose a):K) := by
  rw [Fintype.sum_sigma]
  refine Eq.trans (sum_congr rfl fun S _ => low_fixed K S v w) ?_
  rw [subset_count,card_product,card_univ,Fintype.card_fin]
  rfl

end BSV2.Appendix
