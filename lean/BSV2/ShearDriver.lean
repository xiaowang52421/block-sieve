import BSV2.ShearSource

/-! Address a tape with a single-word width header, using the same packed interpreter for every circuit supplied by the uniform hypothesis. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes Cost Filter
variable {b : ℕ} [NeZero b] {α : ℝ} {t v K k a B L d n S : ℕ} {m s w : Mem}

namespace UniformShear
variable (U : UniformShear b α)
open Expr

def ports : List Expr :=
  [reg 0,reg 1,reg 2,Expr.load (reg 3),lit U.factor,op .add (reg 3) (lit 1)]

def driver : Driver := ⟨.call U.ports (replay b),applyExpr U.ports resultExpr⟩

def plan (t K : ℕ) : Plan b where
  driver := U.driver
  ready := U.Ready t K
  base := t
  stop := t+(1+U.bankWords K)
  cap := K
  area k := need k (U.table k).count
  time k := runTime b k (U.table k).count

theorem ports_ok (s : Mem) (h : U.Ready t K m)
    (ht : t+1+size U.factor K ≤ B) (hk : k ≤ K) (hL : L ≤ B) (hd : d ≤ B) :
    Args m (runRegs s t k L d) B 15 [d,L,k,K,U.factor,t+1] U.ports := by
  have hv := credit_le U.factor K
  have hK := (room_size U.factor K).2.2
  let u := runRegs s t k L d
  have rt := Expr.slot_ok (s:=u) m 3 (x:=t) rfl (show t ≤ B by omega)
  have rK := read_ok rt h.1 (by omega)
  exact .cons (Expr.slot_ok m 0 rfl hd) (.cons (Expr.slot_ok m 1 rfl hL)
    (.cons (Expr.slot_ok m 2 (x:=k) rfl (hk.trans (by omega))) (.cons rK (.cons (lit_ok _ _ (by omega : U.factor ≤ B))
      (.cons (add_ok rt (lit_ok _ _ (by omega : 1≤B)) (by omega)) .nil)))))

theorem Ready.left {U : UniformShear b α} (h : U.Ready t K m)
    {r : ℕ} (hk : Keeps a r m w) (he : t+(1+U.bankWords K) ≤ a) :
    U.Ready t K w := by
  have hs : t+1+size U.factor K ≤ a := by unfold bankWords at he; omega
  refine ⟨(hk _ (.inl (by omega : t < a))).trans h.1,fun l hl => ?_⟩
  exact (h.2 l hl).left hk ((Nat.add_le_add_left (page_le ..) _).trans
    ((interval (t+1) U.factor hl).2.trans hs))

end UniformShear

end BSV2.Appendix.Gen.Emit.Bank
