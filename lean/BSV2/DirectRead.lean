import BSV2.DirectSite

/-! Constant-time scalar reads from rank zero, with explicit
zero extension and the alternative one-point operand. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
open Prefix (capacity location Legal)
variable {n b v D B a r w x j t : ℕ} {m s : Mem} {F : ℕ → ZMod b}
  {X N M e : Expr} {mode : Bool}

def firstCell (X N e : Expr) := op .add X (op .mul e (op .add N (lit 1)))
def scalarRead (X N M e : Expr) := branch (op .lt M e) (lit 0) (load (firstCell X N e))
def operandRead (mode : Bool) (X N M e : Expr) :=
  if mode then branch (op .eq e (lit 1)) X (lit 0) else scalarRead X N M e

theorem firstCell_ok (hp : x+capacity n ≤ B) (hj : Legal n j 0)
    (hX : Runs m s B 1 x X) (hN : Runs m s B 1 n N) (he : Runs m s B t j e) :
    Runs m s B (t+6) (location x n j 0) (firstCell X N e) := by
  have hm := result_le hN
  have hx := (hj.location x).2.trans_le hp
  have hc : n+1 ≤ capacity n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold location Prefix.key at hx ⊢
  rw [Nat.add_zero]
  exact (add_ok hX (mul_ok he (add_ok hN (lit_ok _ _ (by omega : 1≤B))
    (by omega)) (by omega)) (by omega)).mono (by omega)

theorem scalarRead_ok [NeZero b] (l : Large n b) (ht : Prefix.Table m n x F)
    (hf : SmallInput n F) (hp : x+capacity n≤B) (hj : 0<j)
    (hX : Runs m s B 1 x X) (hN : Runs m s B 1 n N) (hM : Runs m s B 1 n.sqrt M)
    (he : Runs m s B t j e) :
    Runs m s B (2*t+10) (F j).val (scalarRead X N M e) := by
  have hn := result_le hN
  have hb := result_le he
  have L := lt_ok hM he (by omega)
  by_cases h : n.sqrt < j
  · rw [ite_eq_left h] at L
    rw [hf j h,ZMod.val_zero]
    exact (yes_ok L one_ne_zero (lit_ok _ _ (Nat.zero_le _)) _).mono (by omega)
  · rw [ite_eq_right h] at L
    have hl : Legal n j 0 := ⟨mem_initial.mpr ⟨hj,by omega⟩,Nat.zero_le _⟩
    have A := firstCell_ok hp hl hX hN he
    have H := (ht _ _ hl).trans (stored_zero l F hj)
    have hu := (ZMod.val_lt (F j)).trans l.bound
    have hm := l.table_size.trans (Nat.sqrt_le_self n)
    exact (no_ok L _ (read_ok A H (by omega))).mono (by omega)

theorem operandRead_ok [NeZero b] (l : Large n b) (ht : Supplied mode n a x F m)
    (ha : a ≤ B) (hj : 0<j)
    (hX : Runs m s B 1 x X) (hN : Runs m s B 1 n N) (hM : Runs m s B 1 n.sqrt M)
    (he : Runs m s B t j e) :
    Runs m s B (2*t+10) (F j).val (operandRead mode X N M e) := by
  cases mode with
  | false =>
    obtain ⟨hh,hf,hs⟩ : x+capacity n ≤ a ∧ Prefix.Table m n x F ∧ SmallInput n F := ht
    exact scalarRead_ok l hf hs (hh.trans ha) hj hX hN hM he
  | true =>
    obtain ⟨z,rfl,rfl⟩ : ∃ z : ZMod b, x=z.val ∧ F=atom z := ht
    have hb := result_le he
    have E := eq_ok he (lit_ok _ _ (by omega : 1≤B)) (by omega)
    by_cases h : j=1
    · rw [ite_eq_left h] at E
      rw [atom,ite_eq_left h]
      exact (yes_ok E one_ne_zero hX _).mono (by omega)
    · rw [ite_eq_right h] at E
      rw [atom,ite_eq_right h,ZMod.val_zero]
      exact (no_ok E _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)

end BSV2.RAM.Packets
