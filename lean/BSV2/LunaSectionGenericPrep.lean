import BSV2.LunaSectionGenericFill

/-! Install a header and fill a bank at the width supplied in a register. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM RAM.Expr
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {g t B : ℕ} {m s : Mem}

def givenPrep : Cmd :=
  .seq (.store (.reg 0) (.reg 1))
    (.call [.lit U.tag,.reg 1,.lit U.factor,.op .add (.reg 0) (.lit 1)] U.fill)

theorem given_prep_ok (s m : Mem) (he : t+1+U.bankWords g ≤ B)
    (hw : ceiling (t+1) U.factor g U.degree ≤ B)
    (ht : s 0 = t) (hgr : s 1 = g) :
    ∃ w, Cmd.Runs m s B (13+duration U.factor g U.degree) w U.givenPrep ∧
      Keeps t (1+U.bankWords g) m w ∧ (U.plan t g).ready w := by
  have hf : U.factor ≤ B := by
    have hf' := credit_le U.factor g
    unfold bankWords at he
    omega
  have ht' : t ≤ B := by omega
  have hg' : g ≤ B := by
    have hg' := (room_size U.factor g).2.2
    unfold bankWords at he
    omega
  have h1 : 1 ≤ B := by omega
  have htag : U.tag ≤ B := U.small.trans hf
  let m' := write m t g
  obtain ⟨w,hc,hk,hs⟩ := U.fill_ok s m' he hw
  have rt := Expr.slot_ok m 0 ht ht'
  have rg := Expr.slot_ok m 1 hgr hg'
  have hs0 : Cmd.Runs m s B 3 m' (.store (.reg 0) (.reg 1)) :=
    Cmd.store_ok rt rg
  have ra := add_ok (Expr.slot_ok m' 0 ht ht') (lit_ok m' s h1) (show t+1 ≤ B by omega)
  have args : Args m' s B 10 [U.tag,g,U.factor,t+1]
      [.lit U.tag,.reg 1,.lit U.factor,.op .add (.reg 0) (.lit 1)] :=
    .cons (lit_ok m' s htag) (.cons (Expr.slot_ok m' 1 hgr hg')
      (.cons (lit_ok m' s hf) (.cons ra .nil)))
  have call : Cmd.Runs m' s B (10+duration U.factor g U.degree) w
      (.call [.lit U.tag,.reg 1,.lit U.factor,.op .add (.reg 0) (.lit 1)] U.fill) :=
    Cmd.call_ok args hc
  have hk0 : Keeps t 1 m m' := by
    simpa only [Nat.add_zero] using (Keeps.refl t 0 m).write_next g
  have hw0 : w t = g := by
    rw [hk t (.inl (by omega))]
    simp only [m',write,ite_true]
  exact ⟨w,(Cmd.seq_ok hs0 call).mono (by omega),hk0.adjacent hk,⟨hw0,hs⟩⟩

end BSV2.Appendix.Gen.Emit.Bank.UniformShear