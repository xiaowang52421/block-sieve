import BSV2.LunaRateVDenseCalc

/-! Scalar computations for page capacity and its generator word cap. -/
namespace BSV2.Appendix.Gen.Emit.Bank

open BSV2.RAM.Gen (Scope)
open BSV2.Appendix.Gen.Emit (Short Wide Budget)
noncomputable section
variable {X : Type} {Γ : BSV2.RAM.Gen.Scope X} {k V : X → ℕ}

theorem dense_power_calc (ck : BSV2.RAM.Gen.Calc Γ k) (sk : Short Γ.toFrame k)
    (cv : BSV2.RAM.Gen.Calc Γ V) (hp : ∀ x, 2^k x ≤ V x) :
    BSV2.RAM.Gen.Calc Γ (fun x => 2^k x) := by
  apply ((BSV2.RAM.Gen.Calc.const 2).cap (fun _ => by decide) ck sk cv).congr
  intro x
  exact min_eq_left (hp x)

theorem dense_size_calc (v : ℕ) (ck : BSV2.RAM.Gen.Calc Γ k)
    (sk : Short Γ.toFrame k) (cv : BSV2.RAM.Gen.Calc Γ V) (hp : ∀ x, 2^k x ≤ V x) :
    BSV2.RAM.Gen.Calc Γ (fun x => size v (k x)) := by
  have cp := dense_power_calc ck sk cv hp
  have cs : BSV2.RAM.Gen.Calc Γ (fun x => span v (k x)) := by
    unfold span
    exact (((BSV2.RAM.Gen.Calc.const 4).mul
      (((BSV2.RAM.Gen.Calc.const v).mul ((BSV2.RAM.Gen.Calc.const 2).mul cp)).mul
        (ck.add (.const 1)))).add ((BSV2.RAM.Gen.Calc.const 2).mul cp))
  have cw : BSV2.RAM.Gen.Calc Γ (fun x => widths (k x)) := by
    unfold widths
    exact (((ck.add (.const 1)).quot (.const 2) (fun _ => by decide)).add (.const 1))
  unfold size space
  exact (ck.add (.const 1)).mul ((cw.add (.const 1)).mul (cs.add (.const 1)))

theorem dense_bank_calc {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
    {g : X → ℕ} (cg : BSV2.RAM.Gen.Calc Γ g) (sg : Short Γ.toFrame g)
    (cv : BSV2.RAM.Gen.Calc Γ V) (hv : ∀ x, 0 < V x) :
    BSV2.RAM.Gen.Calc Γ (fun x => U.bankWords (denseK (g x) (V x))) := by
  have ck := denseK_calc cg sg cv hv
  have sk := denseK_short (V:=V) sg
  have hp x := denseK_pow (g x) (V x) (hv x)
  have cp := dense_power_calc ck sk cv hp
  have cs := dense_size_calc U.factor ck sk cv hp
  unfold UniformShear.bankWords steps
  exact cs.add (cp.mul ((((BSV2.RAM.Gen.Calc.const U.factor).add ck).add
    (.const 2)).pow U.degree))

theorem dense_bank_wide {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
    {g : X → ℕ} (cg : BSV2.RAM.Gen.Calc Γ g) (sg : Short Γ.toFrame g)
    (cv : BSV2.RAM.Gen.Calc Γ V) (hv : ∀ x, 0 < V x) :
    Wide Γ.toFrame (fun x => U.bankWords (denseK (g x) (V x))) :=
  (dense_bank_calc U cg sg cv hv).wide
theorem dense_ceiling_wide {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
    {g t : X → ℕ} (cg : BSV2.RAM.Gen.Calc Γ g) (sg : Short Γ.toFrame g)
    (cv : BSV2.RAM.Gen.Calc Γ V) (hv : ∀ x, 0 < V x) (ht : Wide Γ.toFrame t) :
    Wide Γ.toFrame (fun x => ceiling (t x) U.factor (denseK (g x) (V x)) U.degree) := by
  have ck := denseK_calc cg sg cv hv
  have sk := denseK_short (V:=V) sg
  have hp x := denseK_pow (g x) (V x) (hv x)
  have cp := dense_power_calc ck sk cv hp
  have cs := dense_size_calc U.factor ck sk cv hp
  unfold ceiling
  exact ((((ht.add cs.wide).add (.const 2)).mul
    (((Bound.const U.factor).add ck.wide).add (.const 2))).mul cp.wide).raised _
theorem dense_sharp_budget {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
    {g : X → ℕ} (sg : Short Γ.toFrame g) (hv : ∀ x, 0 < V x) :
    Budget Γ.toFrame V (fun x => U.sharpDuration (denseK (g x) (V x))) := by
  refine ⟨fun x => 5+84*((U.factor+1)*(g x+2))^U.degree, ?_, ?_⟩
  · exact (Bound.const 5).add ((Bound.const 84).mul
      (((Bound.const (U.factor+1)).mul (sg.add (Bound.const 2))).raised U.degree))
  intro x
  have hd := U.sharpDuration_le (denseK (g x) (V x)) (V x) (g x) rfl (hv x)
  calc
    _ ≤ 5+84*V x*((U.factor+1)*(g x+2))^U.degree := hd
    _ ≤ V x*(5+84*((U.factor+1)*(g x+2))^U.degree) := by
      calc
        _ ≤ V x*5+84*V x*((U.factor+1)*(g x+2))^U.degree :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (hv x)) _
        _ = _ := by ring

end
end BSV2.Appendix.Gen.Emit.Bank


