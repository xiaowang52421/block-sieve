import BSV2.BundleDigit

/-! A reusable factor-page expression reconstructs either a divisor
or its total number of prime factors, counted with multiplicity. -/
namespace BSV2.RAM

def Expr.call : List Expr → Expr → Expr
  | [], e => e
  | a::args, e => call args (.save (reindex a (fun i => i+args.length)) e)

theorem Expr.call_ok {m s : Mem} {B t u x : ℕ} {xs : List ℕ} {es : List Expr} {e : Expr}
    (h : Args m s B t xs es) (he : Expr.Runs m (frame s xs) B u x e) :
    Expr.Runs m s B (t+u) x (.call es e) := by
  induction h generalizing u e with
  | nil => rw [Nat.zero_add]; exact he
  | @cons y ys t v a as ha hs ih =>
    have A : Expr.Runs m (frame s ys) B t y (reindex a (fun i => i+as.length)) := by
      unfold Expr.Runs
      rw [reindex_eval a _ _ s _ (by rw [hs.length]; exact frame_get s ys)]
      exact ha
    exact (ih (Expr.save_ok A he)).mono (by omega)

namespace Packets
open Expr BSV2.Bundle ArithmeticFunction
open Prefix (fieldE)
variable {n v D B i k L U j t : ℕ} {m s : Mem} {e g : Expr}

def next := op .add (reg 1) (lit 1)
def digitE := op .mod (op .div (reg 2) (fieldE 1 (reg 1)))
  (op .add (fieldE 3 next) (lit 1))

theorem digit_ok (h : Page n v D B m) (hi : i < degree v)
    (hD : s 3=D) (he : s 1=i) (hj : s 2=k) (hk : k ≤ B) :
    Runs m s B 27 (digit v i k) digitE := by
  have hd := h.depth
  have hb := h.small
  have I := slot_ok m 1 he (by omega : i≤B)
  have J := slot_ok m 2 hj hk
  have O := lit_ok m s (by omega : 1≤B)
  have P := h.power hD (add_ok I O (by omega)) hi
  have Y := div_ok J (h.count hD I hi.le) (Boundary.tau_pos (Boundary.prefix_pos ..))
  have := h.power_le hi
  exact mod_ok Y (add_ok P O (by omega)) (Nat.succ_pos _)

def advance (wt : Bool) :=
  if wt then op .add (reg 0) digitE else
    Expr.call [fieldE 2 next,digitE,reg 0] (timesPow 0 (reg 1) (reg 2))

def partialValue (wt : Bool) (v k i : ℕ) :=
  if wt then cardFactors (pick v i k) else pick v i k

theorem partial_le (wt : Bool) (h : Page n v D B m) (hi : i ≤ degree v) (k : ℕ) :
    partialValue wt v k i ≤ n := by
  have hv := (pick_le h.pos hi k).trans h.le
  unfold partialValue
  split
  · exact (degree_le_self (Nat.pos_of_mem_divisors (pick_mem hi k))).trans hv
  · exact hv

theorem advance_ok (wt : Bool) (h : Page n v D B m) (hi : i < degree v)
    (hD : s 3=D) (he : s 1=i) (hj : s 2=k) (hk : k ≤ B)
    (ha : s 0=partialValue wt v k i) (hu : exponent v (i+1) ≤ U) :
    Runs m s B (47+6*U) (partialValue wt v k (i+1)) (advance wt) := by
  have hb := h.small
  have hl := h.depth
  have A := slot_ok m 0 ha ((partial_le wt h hi.le k).trans (by omega : n≤B))
  have E := (partial_le wt h hi k).trans (by omega : n≤B)
  have J := digit_ok h hi hD he hj hk
  cases wt with
  | true =>
    simp only [partialValue,↓reduceIte] at A E ⊢
    rw [degree_pick hi] at E ⊢
    exact (add_ok A J E).mono (by omega)
  | false =>
    simp only [partialValue,Bool.false_eq_true,ite_false] at A E ⊢
    rw [pick_step hi] at E ⊢
    have I := slot_ok m 1 he (by omega : i≤B)
    have P := h.factor hD (add_ok I (lit_ok _ _ (by omega : 1≤B)) (by omega)) hi
    let r := frame s [prime v (i+1),digit v i k,pick v i k]
    have X := slot_ok m 2 (s:=r) (x:=pick v i k) rfl (result_le A)
    have Z := slot_ok m 1 (s:=r) (x:=digit v i k) rfl (result_le J)
    have H := timesPow_ok (i:=0) rfl (part_after hi).prime.pos (result_le P) Z X E
    have := (digit_le v i k).trans hu
    exact (Expr.call_ok (.cons P (.cons J (.cons A .nil))) H).mono (by omega)

end Packets
end BSV2.RAM
