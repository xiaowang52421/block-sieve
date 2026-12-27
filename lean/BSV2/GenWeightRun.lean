import BSV2.GenWeights

/-! Generation of a selected coefficient of the compressed functional.
The control base need only dominate L and H, independently of r. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Polynomial Finset
variable {A : Type} {Γ : Scope A} {p : ℕ} [hp : Fact p.Prime]
  {n L S i k z : A → ℕ}

theorem Setup.weight (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (hh : Short Γ.toFrame (fun x => H (n x)))
    (ck : Calc Γ k) (cz : Calc Γ z) (ci : Calc Γ i) (hi : ∀ x, i x < Seed.rank p (L x)) :
    Residue Γ (fun x => ((h.ready x).design d).data.byKey (n x) (k x) (z x) (i x)) := by
  have : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  have he : Short Γ.toFrame (fun x => Seed.rank p (L x)) := (h.smooth.seed p h.small).small
  have a := ((h.root d).geo ch hh (h.period.sub ck)).1
  have v := (Elt.gen (h.field d)).pow ci (he.mono (fun x => (hi x).le))
  unfold FourierData.byKey
  dsimp only
  apply Residue.sum h.rank he
  intro B Δ f t j cj hj
  have r := (h.shape.scope t).reach (cz.scope t) cj
  have g := ((a.scope t).geo (ch.scope t) (t.short hh) r).2
  have w := ((h.inv d).scope t).mul (g.mul (v.scope t))
  have hj' y : j y < (Seed.lifted p d (L (f y))).natDegree :=
    (hj y).trans_eq (Seed.lifted_ok (h.ready (f y)).smooth.1).2.1.symm
  exact (w.get cj hj').congr fun y =>
    (setup_coord (h.ready (f y)) d _ (hj y) _).symm

end BSV2.RAM.Gen
