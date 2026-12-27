import BSV2.LunaScaleNetPlay
import BSV2.LunaScaleVDenseAction

/-! A numerical gate table represents an operator under a change of address codes. Composition uses the same code on adjacent layers. -/
namespace BSV2.RAM.Gen.ListedGrid
noncomputable section
variable {X Y R : Type} [CommRing R] {c : X ≃ Y}
  {p q : Net R Y Y} {u v : (X → R) → X → R}

def Represents (c : X ≃ Y) (p : Net R Y Y) (u : (X → R) → X → R) :=
  ∀ x i, p.run x (c i) = u (x ∘ c) i

theorem Represents.seq (hp : Represents c p u) (hq : Represents c q v) :
    Represents c (p.seq q) (v ∘ u) := by
  intro x i
  rw [Net.run_seq,hq]
  exact congrArg (fun f => v f i) (funext (hp x))

theorem Represents.play {ps : ℕ → Net R Y Y} {ops : ℕ → (X → R) → X → R}
    (N : ℕ) (h : ∀ i<N, Represents c (ps i) (ops i)) :
    Represents c (Net.playNet ps N) (play ops N) := by
  induction N with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact (ih (fun i hi => h i (by omega))).seq (h n (by omega))

def numberMatrix (c : X ≃ Y) (M : Matrix X X R) : Matrix Y Y R :=
  Matrix.of fun i j => M (c.symm i) (c.symm j)

variable [Fintype X] [Fintype Y] {M : Matrix X X R}

theorem numberMatrix_run (c : X ≃ Y) (M : Matrix X X R) (x : Y → R) (i : X) :
    (numberMatrix c M).mulVec x (c i) = M.mulVec (x ∘ c) i := by
  change (∑ y, M (c.symm (c i)) (c.symm y)*x y) = ∑ j, M i j*x (c j)
  rw [← Equiv.sum_comp c]
  simp only [Equiv.symm_apply_apply]

theorem Represents.matrix (h : Represents c p M.mulVec) :
    p.run = (numberMatrix c M).mulVec := by
  funext x y
  obtain ⟨i,rfl⟩ := c.surjective y
  exact (h x i).trans (numberMatrix_run c M x i).symm

omit [Fintype Y] in
theorem Represents.interpret (h : Represents c p M.mulVec) (x : X → R) (i : X) :
    p.run (x ∘ c.symm) (c i) = M.mulVec x i := by
  rw [h]
  simp only [Function.comp_def,Equiv.symm_apply_apply]

end

end BSV2.RAM.Gen.ListedGrid
