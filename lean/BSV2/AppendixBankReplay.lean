import BSV2.AppendixBankCache

/-! Constant-time selection of a table from a component bank, followed
by the existing packed interpreter. Neither a size, a gate count nor
an output address has to be supplied by a certificate. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n : ℕ} [NeZero b] {A : Engine (ZMod b)}
  {s m w : Mem}
open RAM.Tape RAM.Planes
variable {L : ℕ} {x : BoolGrid k → V b L}
open Expr

def replayRegs (s : Mem) (t v K k L d : ℕ) := frame s [d,L,k,K,v,t]

def tableExpr := addressExpr (reg 5) (reg 4) (reg 3) (reg 2)
def gatesExpr := countExpr tableExpr (reg 4) (reg 2)
def axisExpr := op .shl (lit 1) (reg 2)
def refsExpr := op .add tableExpr (op .mul (lit 4) gatesExpr)
def resultExpr := op .add (op .add (reg 0) (op .add axisExpr (lit 1))) gatesExpr

def replay (b : ℕ) : Cmd :=
  .call [gatesExpr,op .add axisExpr (lit 1),reg 0,tableExpr,reg 1,axisExpr,refsExpr]
    (execute b)

theorem pow2_ok {x : ℕ} {e : Expr} (he : Runs m s B x k e) (hb : 2^k ≤ B) :
    Runs m s B (x+2) (2^k) (op .shl (lit 1) e) := by
  have h : 1 ≤ B := Nat.one_le_two_pow.trans hb
  have hp := op_ok .shl (lit_ok _ _ h) he (by rw [Op.run,Nat.shiftLeft_eq,one_mul];exact hb)
  rw [Op.run,Nat.shiftLeft_eq,one_mul] at hp
  exact hp.mono (by simp only [Op.time];omega)

theorem Book.addresses (h : Book A j t v K m) (s : Mem) (L d : ℕ)
    (hk : k ≤ K) (hb : t+size v K ≤ B) :
    let u := replayRegs s t v K k L d
    let P := A.selected j k
    Runs m u B 31 (address t v K k) tableExpr ∧
    Runs m u B 48 P.count gatesExpr ∧ Runs m u B 3 (2^k) axisExpr ∧
    Runs m u B 82 (address t v K k+4*P.count) refsExpr := by
  let u := replayRegs s t v K k L d
  have hp : Stored (digitEquiv b).symm _ _ _ _ _ _ := h.atWidth k hk
  have hi := (interval t v hk).2.trans hb
  have ht := hp.fit
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  have hs := page_le v k
  have h4 := (room_size v K).2.1
  have hu := (room_size v K).2.2
  have hv := credit_le v K
  have rt := Expr.slot_ok m 5 (s:=u) (x:=t) rfl (show t ≤ B by omega)
  have rv := Expr.slot_ok m 4 (s:=u) (x:=v) rfl (show v ≤ B by omega)
  have rK := Expr.slot_ok m 3 (s:=u) (x:=K) rfl (show K ≤ B by omega)
  have rk := Expr.slot_ok m 2 (s:=u) (x:=k) rfl (show k ≤ B by omega)
  have ra := addressExpr_ok rt rv rK rk hk hb
  have rg := countExpr_ok ra rv rk hi hp.count hp.fit
  have rp := pow2_ok rk (by omega)
  exact ⟨ra,rg,rp,add_ok ra (mul_ok (lit_ok _ _ (show 4 ≤ B by omega)) rg
    (by omega)) (by omega)⟩

theorem Book.result (h : Book A j t v K m) (s : Mem) (L : ℕ)
    (hk : k ≤ K) (hb : t+size v K ≤ B)
    (hd : endAt d (2^k) (A.selected j k).count ≤ B) :
    Runs m (replayRegs s t v K k L d) B 56
      (endAt d (2^k) (A.selected j k).count) resultExpr := by
  obtain ⟨_,rg,rp,_⟩ := h.addresses s L d hk hb
  unfold endAt at hd
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  have rd := Expr.slot_ok m 0 (s:=replayRegs s t v K k L d) (x:=d) rfl (show d ≤ B by omega)
  exact add_ok (add_ok rd (add_ok rp (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)) (by omega)) rg hd

end BSV2.Appendix.Gen.Emit.Bank
