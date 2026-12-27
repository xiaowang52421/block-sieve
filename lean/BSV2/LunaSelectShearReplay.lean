import BSV2.ShearSource
import BSV2.AppendixBankReplay

/-! Address and output computations for a uniformly generated shear page. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM Tensor RAM.Tape RAM.Planes Expr
variable {b t K k B d a n : ℕ} [NeZero b] {α : ℝ} {U : UniformShear b α}
  {s m w : Mem}

theorem Pages.left (h : U.Pages t K m) (hk : Keeps a n m w)
    (he : t+size U.factor K ≤ a) : U.Pages t K w := by
  intro k h₁
  have hp : Stored (digitEquiv b).symm (cubeCode k) (cubeCode k) (U.table k) m
      (address t U.factor K k) (span U.factor k) := h k h₁
  exact hp.left hk ((Nat.add_le_add_left (page_le ..) _).trans
    ((interval t U.factor h₁).2.trans he))

theorem Pages.addresses (h : U.Pages t K m) (s : Mem) (L d : ℕ)
    (hk : k ≤ K) (hb : t+size U.factor K ≤ B) :
    let u := replayRegs s t U.factor K k L d
    let P := U.table k
    Runs m u B 31 (address t U.factor K k) tableExpr ∧
    Runs m u B 48 P.count gatesExpr ∧ Runs m u B 3 (2^k) axisExpr ∧
    Runs m u B 82 (address t U.factor K k+4*P.count) refsExpr := by
  let u := replayRegs s t U.factor K k L d
  have hp : Stored (digitEquiv b).symm _ _ _ _ _ _ := h k hk
  have hi := (interval t U.factor hk).2.trans hb
  have ht := hp.fit
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  have hs := page_le U.factor k
  have h4 := (room_size U.factor K).2.1
  have hu := (room_size U.factor K).2.2
  have hv := credit_le U.factor K
  have rt := Expr.slot_ok m 5 (s:=u) (x:=t) rfl (show t ≤ B by omega)
  have rv := Expr.slot_ok m 4 (s:=u) (x:=U.factor) rfl (show U.factor ≤ B by omega)
  have rK := Expr.slot_ok m 3 (s:=u) (x:=K) rfl (show K ≤ B by omega)
  have rk := Expr.slot_ok m 2 (s:=u) (x:=k) rfl (show k ≤ B by omega)
  have ra := addressExpr_ok rt rv rK rk hk hb
  have rg := countExpr_ok ra rv rk hi hp.count hp.fit
  have rp := pow2_ok rk (by omega)
  exact ⟨ra,rg,rp,add_ok ra (mul_ok (lit_ok _ _ (show 4 ≤ B by omega)) rg
    (by omega)) (by omega)⟩

theorem Pages.result (h : U.Pages t K m) (s : Mem) (L : ℕ)
    (hk : k ≤ K) (hb : t+size U.factor K ≤ B)
    (hd : endAt d (2^k) (U.table k).count ≤ B) :
    Runs m (replayRegs s t U.factor K k L d) B 56
      (endAt d (2^k) (U.table k).count) resultExpr := by
  obtain ⟨_,rg,rp,_⟩ := h.addresses s L d hk hb
  unfold endAt at hd
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  have rd := Expr.slot_ok m 0 (s:=replayRegs s t U.factor K k L d) (x:=d) rfl
    (show d ≤ B by omega)
  exact add_ok (add_ok rd (add_ok rp (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)) (by omega)) rg hd

end BSV2.Appendix.Gen.Emit.Bank.UniformShear
