import BSV2.KernelRadixFrame

/-! Use one fixed encoded script for all widths and read the exact previously generated subproblems. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open RAM
variable {K : Type} [CommRing K] [Fintype K] [DecidableEq K] {l j q : ℕ} [NeZero l]
  {r : K ≃ Fin q} {F : Phase K l} {T : Template K l}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {k i : X → ℕ}

def Page (r : K ≃ Fin q) (h : Valid F j T) (k i : ℕ) (m : Mem) :=
  Stored r (planeOrder l i) (planeOrder l i) (Gen.compile F T h.1 h.2.1 i)
    m (place l (coefficient l T) k i) (area l (coefficient l T) k)

def Ready (r : K ≃ Fin q) (h : Valid F j T) (k n : ℕ) (m : Mem) :=
  ∀ i < n, Page r h k i m

theorem Ready.preserved {h : Valid F j T} {k n : ℕ} {m w : Mem} (s : Ready r h k n m)
    (hn : n ≤ k)
    (hw : Keeps (place l (coefficient l T) k n) (area l (coefficient l T) k+1) m w) :
    Ready r h k n w :=
  fun i hi => Stored.right (s i hi) hw (disjoint _ _ _ hi hn)

theorem Ready.append {h : Valid F j T} {k n : ℕ} {m : Mem}
    (s : Ready r h k n m) (hP : Page r h k n m) : Ready r h k (n+1) m := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
  · exact s i he
  · exact hP

omit [Fintype K] in
theorem fixed_script (Γ : Frame X) (r : K ≃ Fin q) (T : Template K l) :
    Available Γ r (fun _ => T) := by
  obtain ⟨z,hz⟩ := template_encoded r T
  exact Available.of_code (.const z) (fun _ => hz) (.const _)

namespace Inputs

theorem read {h : Valid F j T} (a : Inputs Γ l k) (hi : Brief Γ i)
    (he : ∀ x, i x ≤ k x) (hs : ∀ x, Page r h (k x) (i x) (Γ.mem x)) :
    Indexed Γ r (fun x => planeOrder l (i x)) (fun x => planeOrder l (i x))
      (fun x => Gen.compile F T h.1 h.2.1 (i x)) := by
  have hn := (Quick.const l).power hi (a.smaller he)
  have hp := (a.size (coefficient l T)).num
  have ht := (Quick.const 1).add ((a.width.num.sub hi.num).mul (hp.add (.const 1)))
  exact Stored.indexed hs hn hn ht hp
    (fun x => (compile_good h.1 h.2.1 (test_sound h.2.2.2) (i x)).1)

theorem step {h : Valid F j T} (a : Inputs Γ l k) (hi : Brief Γ i)
    (he : ∀ x, i x ≤ k x) (hs : ∀ x, Ready r h (k x) (i x) (Γ.mem x)) :
    Indexed Γ r (fun x => planeOrder l (i x)) (fun x => planeOrder l (i x))
      (fun x => Gen.compile F T h.1 h.2.1 (i x)) := by
  refine (fixed_script Γ r T).compile F hi (a.smaller he) (.const _)
    (fun _ => h.1) (fun _ => h.2.1) (fun _ => test_sound h.2.2.2) ?_
  intro Y Δ f t n hn hlt
  refine (a.scope t.live).read (h:=h) hn (fun y => (hlt y).le.trans (he _)) ?_
  intro y
  rw [t.memory]
  exact hs _ _ (hlt y)

end Inputs

end BSV2.Appendix.Gen.Emit.Radix
