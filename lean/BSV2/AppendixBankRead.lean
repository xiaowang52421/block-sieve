import BSV2.AppendixBankAccess

/-! A read-only version of the call convention for output addresses,
gate counts and temporary storage queries. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
open RAM.Tape RAM.Planes
variable {S c L : ℕ} {D : Suite A} {x : BoolGrid k → V (Part.modulus q) L}

def applyExpr : List Expr → Expr → Expr
  | [], e => e
  | a::as, e => applyExpr as (.save (reindex a (fun i => i+as.length)) e)

theorem applyExpr_ok {xs : List ℕ} {es : List Expr} {u z : ℕ} {e : Expr}
    (h : Args m s B t xs es) (he : Expr.Runs m (frame s xs) B u z e) :
    Expr.Runs m s B (t+u) z (applyExpr es e) := by
  induction h generalizing u e with
  | nil => rw [Nat.zero_add];exact he
  | @cons x xs t v a as ha hs ih =>
    have hp : Expr.Runs m (frame s xs) B t x (reindex a (fun i => i+as.length)) := by
      unfold Expr.Runs
      rw [reindex_eval a _ _ s _ (by rw [hs.length];exact frame_get s xs)]
      exact ha
    exact (ih (Expr.save_ok hp he)).mono (by omega)

def fetchExpr (q : Part b) (e : Expr) : Expr :=
  .save (.load (.reg 3)) (.save (.load (.op .add (.reg 4) (.lit 1)))
    (.save (sizeExpr (.reg 1) (.reg 0)) (applyExpr (fetched q) e)))

theorem Entry.read {e : Expr} {u z : ℕ} (h : Entry q m s B n S t k L d)
    (hc : Expr.Runs m (fetchRegs s n S t k L d q) B u z e) :
    Expr.Runs m (runRegs s t k L d) B (58+u) z (fetchExpr q e) :=
  (Expr.save_ok h.cap (Expr.save_ok h.top (Expr.save_ok h.stride
    (applyExpr_ok h.args hc)))).mono (by omega)

abbrev table (D : Suite A) (q : Part b) (n k : ℕ) :=
  (A q).selected (Cost.stage D.registry.spent n) k

abbrev width (n S : ℕ) := topWidth (ell n) S

def loadCount (q : Part b) := fetchExpr q gatesExpr
def loadOutput (q : Part b) := fetchExpr q resultExpr
def loadNeed (q : Part b) : Expr :=
  .op .add (.op .sub (loadOutput q) (.reg 0)) axisExpr

theorem base_end (n S t : ℕ) (q : Part b) :
    base n S (t+2) q + size (ell n) (width n S) ≤ t+length b n S := by
  rw [length,← add_assoc]
  exact (alloc ..).2

theorem Cache.count (h : Cache D n S t m) (s : Mem) (q : Part b)
    (ht : t+length b n S ≤ B) (hk : k ≤ width n S) (hL : L ≤ B) (hd : d ≤ B) :
    Expr.Runs m (runRegs s t k L d) B 106 (table D q n k).count (loadCount q) := by
  have he := h.entry s q ht hk hL hd
  have hb := (base_end n S t q).trans ht
  have hs := Book.addresses (h.pages q)
    (cacheRegs s t k L d (ell n) (width n S)) L d hk hb
  exact he.read hs.2.1

theorem Cache.result (h : Cache D n S t m) (s : Mem) (q : Part b)
    (ht : t+length b n S ≤ B) (hk : k ≤ width n S) (hL : L ≤ B)
    (hd : output d k (table D q n k).count ≤ B) :
    Expr.Runs m (runRegs s t k L d) B 114
      (output d k (table D q n k).count) (loadOutput q) := by
  have hd' : d ≤ B := (Nat.le_add_right _ _).trans ((Nat.le_add_right ..).trans hd)
  have he := h.entry s q ht hk hL hd'
  exact he.read (Book.result (h.pages q) (cacheRegs s t k L d (ell n) (width n S)) L hk
    ((base_end n S t q).trans ht) hd)

theorem Cache.need (h : Cache D n S t m) (s : Mem) (q : Part b)
    (ht : t+length b n S ≤ B) (hk : k ≤ width n S) (hL : L ≤ B)
    (hd : d+Bank.need k (table D q n k).count ≤ B) :
    Expr.Runs m (runRegs s t k L d) B 121
      (Bank.need k (table D q n k).count) (loadNeed q) := by
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold Bank.need at hd
  have ho := h.result s q ht hk hL (d:=d) (by unfold output endAt;omega)
  have rd := Expr.slot_ok m 0 (s:=runRegs s t k L d) (x:=d) rfl (show d ≤ B by omega)
  have rk := Expr.slot_ok m 2 (s:=runRegs s t k L d) (x:=k) rfl
    (Nat.lt_two_pow_self.le.trans (by omega : 2^k ≤ B))
  have hp := pow2_ok rk (by omega)
  have hr := Expr.sub_ok ho rd
  rw [output,endAt,add_assoc,Nat.add_sub_cancel_left] at hr
  exact Expr.add_ok hr hp (by omega)

end BSV2.Appendix.Gen.Emit.Bank
