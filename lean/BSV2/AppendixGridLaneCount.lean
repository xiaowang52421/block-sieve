import BSV2.AppendixGridClockPeak

/-! Consecutive packs with the last one at its actual number of
lanes. Compute the number of packs without ever adding r and L. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Batch
open Boundary Moves
variable {W : ℕ}

def width (r L i : ℕ) := min L (r-i*L)
abbrev Pack (r L : ℕ) := Fin (chunks r L)

theorem begins (hL : 0<L) (i : Pack r L) : i.val*L < r :=
  lt_of_not_ge fun h => (Nat.not_le.mpr i.isLt) ((chunk_minimal _ _ hL).mpr h)

theorem width_pos (hL : 0<L) (i : Pack r L) : 0 < width r L i.val :=
  lt_min hL (Nat.sub_pos_of_lt (begins hL i))

theorem width_le (r L i : ℕ) : width r L i ≤ L := min_le_left _ _

theorem fits (hL : 0<L) (i : Pack r L) (l : Fin (width r L i.val)) :
    i.val*L+l.val < r := by
  have := begins hL i
  have := l.isLt.trans_le (show width r L i.val ≤ r-i.val*L from min_le_right _ _)
  omega

theorem place (hL : 0<L) (i : Fin r) :
    i.val/L < chunks r L ∧ i.val%L < width r L (i.val/L) := by
  refine ⟨(Nat.div_lt_iff_lt_mul hL).mpr (i.isLt.trans_le (chunk_cover _ hL)),?_⟩
  have he : i.val/L*L+i.val%L=i.val := by rw [Nat.mul_comm,Nat.div_add_mod]
  exact lt_min (Nat.mod_lt _ hL) (by have := i.isLt;omega)

theorem full_before_last (hL : 0<L) (i : Pack r L) (hi : i.val+1 < chunks r L) :
    width r L i.val=L := by
  have h := begins hL (show Pack r L from ⟨i.val+1,hi⟩)
  change (i.val+1)*L < r at h
  rw [Nat.succ_mul] at h
  exact min_eq_left (by omega)

theorem width_space [NeZero b] (hs : Planes.Space b L B) (r i : ℕ) :
    Planes.Space b (width r L i) B :=
  ⟨hs.1,(Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_le_mul_left _ (width_le ..))).trans hs.2⟩

def countE := branch (reg 2)
  (op .add (lit 1) (op .div (op .sub (reg 2) (lit 1)) (reg 3))) (lit 0)

theorem countE_ok (m : Mem) (hr : s 2=r) (hw : s 3=L) (hL : 0<L) (ht : r ≤ B) (hb : L ≤ B) :
    Runs m s B 10 (chunks r L) countE := by
  have h₂ := Expr.slot_ok m 2 hr ht
  have h₃ := Expr.slot_ok m 3 hw hb
  have h₁ := lit_ok m s (show 1 ≤ B by omega)
  by_cases he : r=0
  · rw [he] at h₂ ⊢
    have hz : chunks 0 L=0 := Nat.eq_zero_of_le_zero ((chunk_minimal _ _ hL).mpr (by omega))
    rw [hz]
    exact (no_ok h₂ _ (lit_ok m s (Nat.zero_le _))).mono (by decide)
  have hl : chunks r L = 1+(r-1)/L := by
    rw [chunks,show r+L-1=r-1+L by omega,Nat.add_div_right _ hL,Nat.add_comm]
  have hq := div_ok (sub_ok h₂ h₁) h₃ hL
  have hq' := Nat.div_le_self (r-1) L
  rw [hl]
  exact yes_ok h₂ he (add_ok h₁ hq (by omega)) _

def widthE := op .min (reg 4) (op .sub (reg 3) (op .mul (reg 0) (reg 4)))

theorem widthE_ok (m : Mem) (i : Pack r L) (hi : s 0=i.val) (hr : s 3=r)
    (hw : s 4=L) (hL : 0<L) (ht : r ≤ B) (hb : L ≤ B) :
    Runs m s B 9 (width r L i.val) widthE := by
  have h := begins hL i
  have h' := Nat.le_mul_of_pos_right i.val hL
  have h₀ := Expr.slot_ok m 0 hi (show i.val ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 hr ht
  have h₄ := Expr.slot_ok m 4 hw hb
  exact op_ok .min h₄ (sub_ok h₃ (mul_ok h₀ h₄ (by omega))) ((width_le ..).trans hb)

end Batch
end BSV2.Appendix.Gen.Emit.Grid
