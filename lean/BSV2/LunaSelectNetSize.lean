import BSV2.LunaSelectNetSizeStride
import BSV2.ListedGridSequence
import BSV2.LunaRateVDenseHeadersBudget
import BSV2.LunaEdgesVDenseLedger

/-! The volume is paid for once. All remaining factors have polynomial control. -/
namespace BSV2.RAM.Gen.ListedGrid
open BSV2.Appendix.Gen.Emit BSV2.Appendix.Gen.Emit.Bank BSV2.Appendix.Gen.Emit.Grid
open BSV2.Appendix.Product.Tape.Fixed
noncomputable section
variable {b : ℕ} [Fact (1<b)] {α : ℝ} (W : UniformShear b α)

def sequenceControl (g F e n : ℕ) :=
  (8*(W.factor+1)*(g+2)^3 + ((W.factor+1)*(g+2))^W.degree) +
    n*(g+g*F+20*(g+1)*(F+1)+stride e)

private theorem sequenceLength_le (g F e n V : ℕ) (hV : 0 < V) :
    sequenceLength W g F V e n ≤ V * sequenceControl W g F e n := by
  have hb := dense_bank_le W (denseK g V) g V (min_le_left ..) (denseK_pow g V hV)
  have hb' : W.bankWords (denseK g V) ≤
      V*(8*(W.factor+1)*(g+2)^3 + ((W.factor+1)*(g+2))^W.degree) := by
    calc
      _ ≤ _ := hb
      _ = _ := by ring
  have hd : denseLen g F V ≤ V*(g+g*F+20*(g+1)*(F+1)) := by
    have hc := DenseLedger.capacity_bound g F V hV
    have h₁ : g+g*F ≤ V*(g+g*F) := Nat.le_mul_of_pos_left _ hV
    unfold denseLen
    calc
      _ ≤ V*(g+g*F)+20*V*(g+1)*(F+1) := Nat.add_le_add h₁ hc
      _ = _ := by ring
  have ht : tickWords g F V e ≤ V*(g+g*F+20*(g+1)*(F+1)+stride e) := by
    unfold tickWords monoWords
    calc
      _ ≤ V*(g+g*F+20*(g+1)*(F+1)) + V*stride e := Nat.add_le_add_right hd _
      _ = _ := by ring
  unfold sequenceLength sequenceControl
  calc
    _ ≤ V*(8*(W.factor+1)*(g+2)^3 + ((W.factor+1)*(g+2))^W.degree) +
          n*(V*(g+g*F+20*(g+1)*(F+1)+stride e)) :=
      Nat.add_le_add hb' (Nat.mul_le_mul_left _ ht)
    _ = _ := by ring

private theorem control_bound {X : Type} {L : Level X} {g F e n : X → ℕ}
    (hg : Bound L g) (hF : Bound L F) (he : Bound L e) (hn : Bound L n) :
    Bound L (fun x => sequenceControl W (g x) (F x) (e x) (n x)) := by
  unfold sequenceControl
  have hg2 := hg.add (.const 2)
  have hb := ((Bound.const (8*(W.factor+1))).mul (hg2.raised 3)).add
    ((((Bound.const (W.factor+1)).mul hg2).raised W.degree))
  have ht := ((hg.add (hg.mul hF)).add
    (((Bound.const 20).mul (hg.add (.const 1))).mul (hF.add (.const 1)))).add (stride_bound he)
  exact hb.add (hn.mul ht)

theorem sequenceLength_bound : ∃ k : ℕ, ∀ g F e n V : ℕ, 0<V →
    sequenceLength W g F V e n ≤ V*(g+F+e+n+2)^k := by
  let L : Level (ℕ × ℕ × ℕ × ℕ) := ⟨fun x => x.1+x.2.1+x.2.2.1+x.2.2.2+2,
    fun _ => by omega⟩
  have hg : Bound L (fun x => x.1) := ⟨1,fun x => by simp only [pow_one]; dsimp [L]; omega⟩
  have hF : Bound L (fun x => x.2.1) := ⟨1,fun x => by simp only [pow_one]; dsimp [L]; omega⟩
  have he : Bound L (fun x => x.2.2.1) := ⟨1,fun x => by simp only [pow_one]; dsimp [L]; omega⟩
  have hn : Bound L (fun x => x.2.2.2) := ⟨1,fun x => by simp only [pow_one]; dsimp [L]; omega⟩
  obtain ⟨k,hk⟩ := control_bound W hg hF he hn
  exact ⟨k,fun g F e n V hV => (sequenceLength_le W g F e n V hV).trans
    (Nat.mul_le_mul_left _ (hk (g,F,e,n)))⟩

theorem sequenceLength_budget {X : Type} {Γ : Scope X} {g F V e n : X → ℕ}
    (hg : Short Γ.toFrame g) (hF : Short Γ.toFrame F) (he : Short Γ.toFrame e)
    (hn : Short Γ.toFrame n) (hV : ∀ x, 0<V x) :
    Budget Γ.toFrame V (fun x => sequenceLength W (g x) (F x) (V x) (e x) (n x)) := by
  obtain ⟨k,hk⟩ := sequenceLength_bound W
  refine ⟨_, ((((hg.add hF).add he).add hn).add (.const 2)).raised k,?_⟩
  exact fun x => hk _ _ _ _ _ (hV x)

end
end BSV2.RAM.Gen.ListedGrid

