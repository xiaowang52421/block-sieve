import BSV2.PolyTapeSingle

/-! All intermediate vectors occur at their actual scheduled widths. The result retains the first two times the input length, including the trailing zero. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

def AtInput (l U i : ℕ) (x : ℕ → R) (X : Grid R) :=
  Holds (width U) (rows l 1 U i) (Product.size l U i) x (data l U X i)

def AtOutput (l U i : ℕ) (x : ℕ → R) (X Y : Grid R) :=
  Holds (width U) (rows l 1 U i) (2*Product.size l U i) x
    (convolve (Product.size l U i) (data l U X i) (data l U Y i))

theorem descend_once (hl : l=2 ∨ l=3) (hU : 0<U) (hx : AtInput l U i x X) :
    AtInput l U (i+1) (run (width U) (downRound l (Product.size l U i)) x (segment U)) X := by
  unfold AtInput
  by_cases h : 32 < bits (Product.size l U i)
  · have hw := width_bound hl hU (i+1)
    rw [rows_large 1 h,size_large h] at hw
    rw [rows_large 1 h,size_large h,data_large X h]
    exact descend hl h (size_bound hl hU i).2 hw hx
  have he := le_of_not_gt h
  rw [rows_small 1 he,size_small he,data_small X he,downRound,ite_eq_right h]
  exact copies hx _

theorem forward (hl : l=2 ∨ l=3) (hU : 0<U)
    (hx : Holds (width U) 1 U x X) (i : ℕ) :
    AtInput l U i (run (width U) (front l U) x (i*segment U)) X := by
  induction i with
  | zero => rw [Nat.zero_mul,run]; exact hx
  | succ i ih =>
    rw [run_front hU]
    exact descend_once hl hU ih

variable [Nontrivial R] {z : R}

theorem ascend_once (hl : l=2 ∨ l=3) (hU : 0<U) (hz : z*(l:R)=1)
    (hx : AtOutput l U (i+1) x X Y) :
    AtOutput l U i (run (width U) (upRound l (Product.size l U i) z) x (segment U)) X Y := by
  unfold AtOutput at hx ⊢
  by_cases h : 32 < bits (Product.size l U i)
  · have hw := width_bound hl hU (i+1)
    rw [rows_large 1 h,size_large h] at hw
    rw [rows_large 1 h,size_large h,data_large X h,data_large Y h] at hx
    obtain ⟨ha,hb⟩ := size_bound hl hU i
    exact ascend_product hl h ha hb hw (width_bound hl hU i) z hz hx
  have he := le_of_not_gt h
  rw [rows_small 1 he,size_small he,data_small X he,data_small Y he] at hx
  rw [upRound,ite_eq_right h]
  exact copies hx _

theorem backward (hl : l=2 ∨ l=3) (hU : 0<U) (hz : z*(l:R)=1)
    (hx : AtOutput l U (bits U) x X Y) (hi : i ≤ bits U) :
    AtOutput l U (bits U-i) (run (width U) (backLayer l U z) x (i*segment U)) X Y := by
  induction i with
  | zero => rw [Nat.zero_mul,run,Nat.sub_zero]; exact hx
  | succ i ih =>
    have hh := ih (by omega)
    rw [show bits U-i=bits U-1-i+1 by omega] at hh
    rw [run_back hU,show bits U-(i+1)=bits U-1-i by omega]
    exact ascend_once hl hU hz hh

theorem evaluate (hl : l=2 ∨ l=3) (hU : 0<U) (hz : z*(l:R)=1)
    (hx : Holds (width U) 1 U x X) (hy : Holds (width U) 1 U y Y) :
    Holds (width U) 1 (2*U) ((circuit l z U).eval x y) (convolve U X Y) := by
  have hm := schoolPairs_ok (terminal hl U) (width_bound hl hU (bits U))
    (forward hl hU hx (bits U)) (forward hl hU hy (bits U))
  have hf := backward (X:=X) (Y:=Y) hl hU hz hm (le_refl (bits U))
  rw [Nat.sub_self] at hf
  simp only [Plan.eval,circuit,lengthAt,active_eq hU]
  exact hf

end BSV2.Appendix.Product.Tape
