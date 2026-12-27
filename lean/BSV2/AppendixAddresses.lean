import BSV2.AppendixPageBounds

/-!
Expressions for callers. The arguments t, v and k are arbitrary
expressions in the caller's register frame. Costs include every use of
those expressions and the memory load for the gate count.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM Expr
variable {m s : Mem} {B t v k x dt dv dk : ℕ} {T V K : Expr}

def spanExpr (v k : Expr) :=
  let n := op .shl (lit 2) k
  op .add (op .mul (lit 4) (op .mul (op .mul v n) (op .add k (lit 1)))) n

def spaceExpr (v k : Expr) :=
  op .mul (op .add (op .add (op .div (op .add k (lit 1)) (lit 2)) (lit 1)) (lit 1))
    (op .add (spanExpr v k) (lit 1))

def countExpr (t v k : Expr) := Expr.load (op .add t (spanExpr v k))

theorem page_le (v k : ℕ) : span v k+1 ≤ space v k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem widths_le (v k : ℕ) : widths k+1 ≤ space v k :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem span_ge (v k : ℕ) : k+1 ≤ 2*2^k ∧ 2*2^k ≤ span v k :=
  ⟨(show k+1 ≤ 2^k from Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_left _ (by decide)),
    Nat.le_add_left _ _⟩

theorem space_ge (v k : ℕ) : 4 ≤ space v k := by
  have hl : 2 ≤ widths k+1 := by unfold widths;omega
  have hv := (span_ge v k).2
  have hn : 1 ≤ 2^k := Nat.one_le_two_pow
  exact Nat.mul_le_mul hl (show 2 ≤ span v k+1 by omega)

theorem spanExpr_ok (hv : Expr.Runs m s B dv v V) (hk : Expr.Runs m s B dk k K)
    (hb : space v k ≤ B) :
    Expr.Runs m s B (dv+3*dk+11) (span v k) (spanExpr V K) := by
  have h4 := (space_ge v k).trans hb
  have hz := (page_le v k).trans hb
  obtain ⟨hu,hn⟩ := span_ge v k
  have h : Expr.Runs m s B (1+(dk+1)) (2*2^k) (op .shl (lit 2) K) := by
    rw [← Nat.shiftLeft_eq]
    exact Expr.op_ok .shl (lit_ok _ _ (by omega)) hk
      (by rw [RAM.Op.run,Nat.shiftLeft_eq];omega)
  have hl := Nat.le_mul_of_pos_right (v*(2*2^k)) (show 0<k+1 by omega)
  have ht := add_ok hk (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  unfold span at hz
  exact (add_ok (mul_ok (lit_ok _ _ h4)
    (mul_ok (mul_ok hv h (by omega)) ht (by omega)) (by omega))
    h (by omega)).mono (by omega)

theorem spaceExpr_ok (hv : Expr.Runs m s B dv v V) (hk : Expr.Runs m s B dk k K)
    (hb : space v k ≤ B) :
    Expr.Runs m s B (dv+4*dk+22) (space v k) (spaceExpr V K) := by
  have h4 := (space_ge v k).trans hb
  have hz := (page_le v k).trans hb
  obtain ⟨hu,hn⟩ := span_ge v k
  have hw := (widths_le v k).trans hb
  unfold widths at hw
  have h1 := lit_ok m s (show 1 ≤ B by omega)
  have h2 := lit_ok m s (show 2 ≤ B by omega)
  have hd := div_ok (add_ok hk h1 (by omega)) h2 (by decide)
  have ha := add_ok (add_ok hd h1 (by omega)) h1 hw
  exact (mul_ok ha (add_ok (spanExpr_ok hv hk hb) h1 hz) hb).mono (by omega)

theorem countExpr_ok (ht : Expr.Runs m s B dt t T) (hv : Expr.Runs m s B dv v V)
    (hk : Expr.Runs m s B dk k K) (hb : t+space v k ≤ B)
    (hc : m (t+span v k)=x) (hx : 4*x+2^k ≤ span v k) :
    Expr.Runs m s B (dt+dv+3*dk+13) x (countExpr T V K) := by
  have hz := page_le v k
  have hx' : 4*x ≤ span v k := (Nat.le_add_right _ _).trans hx
  exact (read_ok (add_ok ht (spanExpr_ok hv hk (by omega)) (by omega))
    hc (by omega)).mono (by omega)

end BSV2.Appendix.Gen.Emit
