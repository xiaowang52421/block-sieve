import BSV2.BundleReturn

/-! All registers needed while enumerating the roots of a packet
convolution. There is no external list of divisors. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle ArithmeticFunction
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
open Boundary (tau tau_pos)
variable {n b v D p B a o r k t : ℕ} {m s : Mem} {e : Expr}

def rows (n v : ℕ) := padded (rootCount n v)
def rowBase (n v : ℕ) := base n ^ span n (front n v)

def sheet (s : Mem) (n v D p a o r : ℕ) :=
  frame s [D,p,n,n.sqrt,radix n,step n,ell n+1,bits n,cutRank n v,mult n v,
    rowBase n v,rootCount n v,a,o,r,rows n v]
def sheetAt (s : Mem) (n v D p a o r k : ℕ) := push (sheet s n v D p a o r) k

theorem Regular.length_bound (h : Regular n v) (k : ℕ) :
    0 < rootCount k v ∧ rootCount k v ≤ n ∧ mult k v ≤ n := by
  have hc := front_cut k h.pos
  have H := (Nat.card_divisors_le_self v).trans h.le
  change tau v ≤ n at H
  rw [hc.tau_eq] at H
  exact ⟨tau_pos hc.right,(Nat.le_mul_of_pos_left _ (tau_pos hc.left)).trans H,
    (Nat.le_mul_of_pos_right _ (tau_pos hc.right)).trans H⟩

theorem Regular.rows_bound (h : Regular n v) :
    0<rows n v ∧ rootCount n v ≤ rows n v ∧ rows n v ≤ 2*n := by
  obtain ⟨hl,hh,_⟩ := h.length_bound n
  exact ⟨hl.trans_le (padded_ge _),padded_ge _,(padded_le hl).trans (Nat.mul_le_mul_left _ hh)⟩

theorem Fit.params (h : Fit n b v D p B) :
    bits n ≤ n ∧ step n ≤ n ∧ rowBase n v ≤ packetLimit n ∧ packetLimit n ≤ n := by
  have hx := h.large.table_size.trans (Nat.sqrt_le_self _)
  have hy : bits n < base n := Nat.lt_two_pow_self
  exact ⟨hy.le.trans (h.large.base_le.trans hx),
    h.large.step_le.trans (h.large.slots_le.trans h.cap_bound.2.1),
    Nat.pow_le_pow_right (base_pos _) (span_le (front_fit h.large v)), hx⟩

def compE := op .sub (op .sub (reg 12) (lit 1)) (reg 0)
def tailE (wt : Bool) (e : Expr) := query wt (op .mul e (reg 10)) (reg 1)

theorem tail_ok (h : Fit n b v D p B) (hp : Factors.Book m D v v) (wt : Bool)
    (hs : s 1=D) (hm : s 10=mult n v) (he : Runs m s B t k e) (hk : k<rootCount n v) :
    Runs m s B (t+5+pickTime n)
      (if wt then cardFactors (root n v k) else root n v k) (tailE wt e) := by
  have hh := h.n_le
  have hd := h.page
  have ht := (h.reg.length_bound n).2.2
  have hv := (root_mul_le h.reg.pos hk).le.trans ((Nat.card_divisors_le_self _).trans h.reg.le)
  have D' := slot_ok m 1 hs (by omega : D≤B)
  have M := mul_ok he (slot_ok m 10 hm (by omega)) (by omega)
  have Q := query_ok (h.asPage hp) h.reg.budget wt M D'
  rw [root_value h.reg.pos hk] at Q
  exact Q.mono (by unfold pickTime; omega)

theorem comp_ok (h : Fit n b v D p B) (hk : k<rootCount n v) (m : Mem)
    (hs : s 12 = rootCount n v) (hi : s 0 = k) :
    Runs m s B 7 (complement n v k) compE := by
  have hh := h.n_le
  have ht := (h.reg.length_bound n).2.1
  exact sub_ok (sub_ok (slot_ok _ _ hs (by omega))
    (lit_ok _ _ (by omega : 1≤B))) (slot_ok _ _ hi (by omega))

end BSV2.RAM.Packets
