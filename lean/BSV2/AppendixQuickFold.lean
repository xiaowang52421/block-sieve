import BSV2.AppendixQuick

/-! Bounded folds with an explicit invariant for intermediate words. -/
namespace BSV2.Appendix.Gen.Emit
open RAM Finset
variable {X : Type} {Γ : Frame X} {a b i k : X → ℕ}

def Fits (Γ : Frame X) (k : X → ℕ) (v : X → ℕ → ℕ) :=
  ∃ u, Wide Γ u ∧ ∀ x i, i ≤ k x → v x i ≤ u x

namespace Quick

theorem fold (hk : Quick Γ k) (hs : Short Γ k) (v : X → ℕ → ℕ)
    (hw : Fits Γ k v) (hz : Quick Γ (fun x => v x 0))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : Y → ℕ}, Quick Δ i → (∀ y, i y < k (f y)) →
      Quick Δ (fun y => v (f y) (i y)) → Quick Δ (fun y => v (f y) (i y+1))) :
    Quick Γ (fun x => v x (k x)) := by
  intro Y Δ f p
  obtain ⟨u,B,T,hB,hT,hu⟩ := hk p
  obtain ⟨z,C,U,hC,hU,hz'⟩ := hz p
  obtain ⟨w,hw,hv⟩ := hw
  let Z := {q : Y × ℕ // q.2 < k (f q.1)}
  let g := fun q : Z => q.val.1
  let j := fun q : Z => q.val.2
  let a := fun q => v (f (g q)) (j q)
  let E := Δ.pull g
  let b := ((p.trans (Δ.restrict g)).trans (E.extend j)).trans ((E.push j).extend a)
  have hj : Wide ((E.push j).push a) j :=
    (b.wide hk.wide).mono fun q => q.property.le
  have ha : Wide ((E.push j).push a) a :=
    (b.wide hw).mono fun q => hv (f (g q)) (j q) q.property.le
  obtain ⟨e,d,he⟩ := (step b (i:=j) (reg 1 hj) (fun q => q.property) (reg 0 ha)).uniform
  refine ⟨.fold u z e,_,_,hB.max (hC.max (Δ.words.bound d)),hT.add (hU.add
    ((Bound.const 2).add ((p.short hs).mul ((Δ.control.bound d).add (.const 3))))),
    fun y => ?_⟩
  apply Expr.fold_ok (raisePeak (hu y) (le_max_left _ _))
    (raisePeak (hz' y) ((le_max_left _ _).trans (le_max_right _ _)))
    ((Expr.result_le (hu y)).trans (le_max_left _ _)) (v (f y)) rfl
  exact fun i hi => raisePeak (he ⟨(y,i),hi⟩)
    ((le_max_right _ _).trans (le_max_right _ _))

theorem pow (ha : Quick Γ a) (hk : Quick Γ k) (hs : Short Γ k)
    (hw : Wide Γ (fun x => a x^k x)) : Quick Γ (fun x => a x ^ k x) := by
  refine hk.fold hs (fun x i => a x^i) ⟨_,(Bound.const 1).max hw,?_⟩
    ((const 1).congr (by simp)) ?_
  · intro x i hi
    by_cases h : 0 < a x
    · exact (Nat.pow_le_pow_right h hi).trans (le_max_right _ _)
    · dsimp only
      rw [Nat.eq_zero_of_not_pos h]
      exact (Nat.pow_le_pow_left (by decide : 0 ≤ 1) i).trans
        ((one_pow i).le.trans (le_max_left _ _))
  · intro Y Δ f p i _ _ hv
    exact (hv.mul (ha.scope p)).congr (fun _ => (pow_succ _ _).symm)

theorem sum (hk : Quick Γ k) (hs : Short Γ k) (v : X → ℕ → ℕ)
    (hw : Wide Γ (fun x => ∑ i ∈ range (k x), v x i))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : Y → ℕ}, Quick Δ i → (∀ y, i y < k (f y)) →
      Quick Δ (fun y => v (f y) (i y))) :
    Quick Γ (fun x => ∑ i ∈ range (k x), v x i) := by
  refine hk.fold hs (fun x n => ∑ i ∈ range n, v x i)
    ⟨_,hw,fun _ _ h => sum_le_sum_of_subset (range_mono h)⟩
    ((const 0).congr (by simp)) ?_
  intro Y Δ f p i hi he hv
  exact (hv.add (step p hi he)).congr (fun _ => (sum_range_succ ..).symm)

theorem finSum (hk : Quick Γ k) (hs : Short Γ k) (v : ∀ x, Fin (k x) → ℕ)
    (hw : Wide Γ (fun x => ∑ i, v x i))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, Fin (k (f y))}, Quick Δ (fun y => (i y).val) →
      Quick Δ (fun y => v (f y) (i y))) :
    Quick Γ (fun x => ∑ i, v x i) := by
  refine (hk.sum hs (fun x i => if h : i < k x then v x ⟨i,h⟩ else 0)
    (hw.congr (fun x => sum_fin_eq_sum_range _)) ?_).congr
    (fun x => (sum_fin_eq_sum_range _).symm)
  intro Y Δ f p i hi he
  exact (step p (i:=fun y => ⟨i y,he y⟩) hi).congr (fun y => by rw [dite_eq_left (he y)])

end Quick
end BSV2.Appendix.Gen.Emit
