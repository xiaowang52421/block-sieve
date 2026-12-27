import BSV2.AppendixPrefix

/-!
Identity decomposition and endpoint accounting for weighted rectangles.
The cardinality and the two incidence bounds are over the actual indices.
-/
namespace BSV2.Appendix
open Finset
variable {K V : Type} [CommRing K] {L t a T p l ν : ℕ}

structure Rect (K V : Type) where
  src : Finset V
  dst : Finset V
  weight : K

def Rect.entry [DecidableEq V] (r : Rect K V) (v w : V) :=
  if v ∈ r.src ∧ w ∈ r.dst then r.weight else 0

def lowRect (K : Type) [CommRing K] (r : Low L t T a) : Rect K (Label L t) :=
  ⟨univ.filter (containsLow r),univ.filter (containsLow r),1⟩

def endpoints (l : ℕ) (rev : Bool) (r : High L t) := univ.filter (highMember l rev r)

def highRect (K : Type) [CommRing K] (l T a : ℕ) (r : High L t) : Rect K (Label L t) :=
  ⟨endpoints l false r,endpoints l true r,highCost K T a r⟩

theorem mem_endpoints (l : ℕ) (rev : Bool) (r : High L t) (v : Label L t) :
    v ∈ endpoints l rev r ↔ highMember l rev r v := by simp [endpoints]

theorem identity_rectangles (hp : p.Prime) (hc : (p:K)^(ν+1)=0)
    (hl : 0 < l) (ht : l*T % p^(ν+1+a) = 1) (v w : Label (l*a) t) :
    ((∑ r : Low (l*a) t T a, (lowRect K r).entry v w) +
      ∑ r : High (l*a) t, (highRect K l T a r).entry v w) =
      if v=w then 1 else 0 := by
  simp only [Rect.entry,lowRect,highRect,mem_endpoints,mem_filter,mem_univ,true_and]
  rw [low_sum,high_sum]
  by_cases h : l ∣ agrees v w
  · rw [ite_eq_left h,add_zero,equality_on_multiples hp hc hl ht (agrees_le v w) h]
    simp only [agrees_all]
  · have hn : v ≠ w := fun he => h (by rw [(agrees_all v w).mpr he]; exact dvd_mul_right _ _)
    rw [ite_eq_right h,add_neg_cancel,ite_eq_right hn]

theorem pattern_card (L t : ℕ) : Fintype.card (Pattern L t) = (t+1)^L := by
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]

theorem high_card (L t : ℕ) : Fintype.card (High L t) = (t+1)^L*(2^t)^L := by
  rw [Fintype.card_prod,pattern_card,label_card]

theorem endpoint_once (l : ℕ) (rev : Bool) (q : Pattern L t) (v : Label L t) :
    (∑ z : Label L t, if v ∈ endpoints l rev (q,z) then 1 else 0) ≤ 1 := by
  rw [sum_eq_single_of_mem (key rev q v) (mem_univ _)]
  · split <;> omega
  · intro z _ hn
    exact ite_eq_right (fun h => hn ((mem_endpoints ..).mp h).2.symm)

theorem endpoint_degree (l : ℕ) (rev : Bool) (v : Label L t) :
    (∑ r : High L t, if v ∈ endpoints l rev r then 1 else 0) ≤ (t+1)^L := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _q : Pattern L t, 1 := sum_le_sum fun q _ => endpoint_once l rev q v
    _ = _ := by rw [sum_const,card_univ,pattern_card,smul_eq_mul,mul_one]

theorem endpoint_total (L t l : ℕ) (rev : Bool) :
    (∑ r : High L t, (endpoints l rev r).card) ≤ (2^t)^L * (t+1)^L := by
  have h : ∀ r : High L t, (endpoints l rev r).card =
      ∑ v : Label L t, if v ∈ endpoints l rev r then 1 else 0 := by
    intro r
    simp
  simp only [h]
  rw [sum_comm]
  calc
    _ ≤ ∑ _v : Label L t, (t+1)^L := sum_le_sum fun _ _ => endpoint_degree .. 
    _ = _ := by rw [sum_const,card_univ,label_card,smul_eq_mul]

theorem endpoints_total (K : Type) [CommRing K] (L t l T a : ℕ) :
    (∑ r : High L t, ((highRect K l T a r).src.card + (highRect K l T a r).dst.card)) ≤
      2*(2^t)^L*(t+1)^L := by
  rw [sum_add_distrib,two_mul,add_mul]
  exact Nat.add_le_add (endpoint_total L t l false) (endpoint_total L t l true)

end BSV2.Appendix
