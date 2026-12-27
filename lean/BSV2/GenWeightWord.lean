import BSV2.GenLanes
import BSV2.WaveWeights

/-! Compact, zero-padded rows of functional coefficients packed along
the frequency axis. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Boundary Planes
variable {A : Type} {Γ : Scope A} {p : ℕ} [hp : Fact p.Prime]
  {n L S g z i : A → ℕ}

noncomputable def weightLane {p n L S : ℕ} [Fact p.Prime] (h : Seed.Ready p n L S)
    (d g z i : ℕ) : V (p^(d+1)) (lanes (p^(d+1)) (H n)) :=
  fun u =>
    let k := g*lanes (p^(d+1)) (H n)+u.val
    if k<Seed.period n p L S then (h.design d).data.byKey n k z i else 0

noncomputable def weightWord {p n L S : ℕ} [Fact p.Prime] (h : Seed.Ready p n L S)
    (d g z i : ℕ) := encode (weightLane h d g z i)

theorem Setup.weightWord (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (hh : Short Γ.toFrame (fun x => H (n x)))
    (hw : Wide Γ.toFrame (fun x => 2^(p^(d+1)*lanes (p^(d+1)) (H (n x)))))
    (cg : Calc Γ g) (cz : Calc Γ z) (ci : Calc Γ i) (hi : ∀ x, i x<Seed.rank p (L x)) :
    Calc Γ (fun x => Gen.weightWord (h.ready x) d (g x) (z x) (i x)) := by
  have hb : 2 ≤ p^(d+1) := Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt
  have c := Calc.lanes hb ch hh
  have s : Short Γ.toFrame (fun x => lanes (p^(d+1)) (H (n x))) :=
    hh.mono fun _ => Planes.lanes_height _ _
  unfold Gen.weightWord
  apply c.encode s (fun _ => lanes_pos ..) hw
  intro B Δ f t j cj _
  have k := ((cg.mul c).scope t).add cj
  unfold weightLane
  dsimp only
  apply Residue.branch (k.less (h.period.scope t))
  · intro C Θ r u _
    have a := t.trans u
    exact (h.scope a).weight d (ch.scope a) (a.short hh) (k.scope u)
      (cz.scope a) (ci.scope a) (fun _ => hi _)
  intro C Θ r u _
  exact .const _

theorem packed_weight {p n L S : ℕ} [Fact p.Prime] (h : Seed.Ready p n L S) (d g w i : ℕ) :
    Rep (fun u : Fin (lanes (p^(d+1)) (H n)) =>
        let k := g*lanes (p^(d+1)) (H n)+u.val
        if k<Seed.period n p L S then (h.design d).data.prepared n k w i else 0)
      (weightWord h d g (Layout.code (h.layout.key n w)) i) := by
  unfold weightWord weightLane
  simp only [show h.layout = (h.design d).layout from rfl,FourierData.byKey_eq]
  exact encode_rep _

end BSV2.RAM.Gen
