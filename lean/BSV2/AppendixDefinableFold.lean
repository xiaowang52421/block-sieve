import BSV2.AppendixDefinable

/-! A loop invariant is enough to construct a single bounded-fold term.
The dependent proof context supplies exactly the indices reached at
runtime, so all later uses can rely on their own local size contracts. -/
namespace BSV2.Appendix.Gen
open RAM Finset
variable {X : Type} {s : X → Mem} {a k : X → ℕ}

theorem Calc.fold_value (s : Mem) {n : ℕ} {u z d : Calc} (v : ℕ → ℕ)
    (hn : u.value s=n) (hz : z.value s=v 0)
    (hd : ∀ i < n, d.value (push (push s i) (v i))=v (i+1)) :
    (Calc.fold u z d).value s = v n := by
  let f := fun i x => d.eval (push (push s i) x)
  have h (j : ℕ) (hj : j ≤ n) : (Stamp.iter f (z.eval s) j).out = v j := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      change d.value (push (push s j) (Stamp.iter f (z.eval s) j).out)=_
      rw [ih (by omega),hd j hj]
  change (Stamp.iter f (z.eval s) (u.value s)).out = _
  rw [hn]
  exact h n le_rfl

namespace Can

theorem fold (hk : Can s k) (v : X → ℕ → ℕ)
    (hz : Can s (fun x => v x 0))
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : Y → ℕ}, Can r i → (∀ y, i y < k (f y)) →
      Can r (fun y => v (f y) (i y)) → Can r (fun y => v (f y) (i y+1))) :
    Can s (fun x => v x (k x)) := by
  intro Y r f p
  obtain ⟨u,hu⟩ := hk p
  obtain ⟨z,hz'⟩ := hz p
  let Z := {q : Y × ℕ // q.2 < k (f q.1)}
  let g := fun q : Z => q.val.1
  let j := fun q : Z => q.val.2
  let e := (p.sub g).extend j
  let b := e.extend (fun q => v (f (g q)) (j q))
  obtain ⟨d,hd⟩ := (hs b (i:=j) (reg 1) (fun y => y.property) (reg 0)).realize
  exact ⟨.fold u z d,fun y => Calc.fold_value _ (v (f y)) (hu y) (hz' y)
    (fun i hi => hd ⟨(y,i),hi⟩)⟩

theorem pow (ha : Can s a) (hk : Can s k) : Can s (fun x => a x ^ k x) := by
  refine hk.fold (fun x i => a x^i) ((const 1).congr (by simp)) ?_
  intro Y r f p i _ _ hv
  exact (hv.mul (ha.scope p)).congr (fun _ => (pow_succ _ _).symm)

theorem sum (hk : Can s k) (v : X → ℕ → ℕ)
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : Y → ℕ}, Can r i → (∀ y, i y < k (f y)) → Can r (fun y => v (f y) (i y))) :
    Can s (fun x => ∑ i ∈ range (k x), v x i) := by
  refine hk.fold (fun x n => ∑ i ∈ range n, v x i) ((const 0).congr (by simp)) ?_
  intro Y r f p i hi he hv
  exact (hv.add (hs p hi he)).congr (fun _ => (sum_range_succ ..).symm)

theorem finSum (hk : Can s k) (v : ∀ x, Fin (k x) → ℕ)
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : ∀ y, Fin (k (f y))}, Can r (fun y => (i y).val) → Can r (fun y => v (f y) (i y))) :
    Can s (fun x => ∑ i, v x i) := by
  refine (hk.sum (fun x i => if h : i < k x then v x ⟨i,h⟩ else 0) ?_).congr
    (fun x => (sum_fin_eq_sum_range _).symm)
  intro Y r f p i hi he
  exact (hs p (i:=fun y => ⟨i y,he y⟩) hi).congr (fun y => by rw [dite_eq_left (he y)])

end Can
end BSV2.Appendix.Gen
