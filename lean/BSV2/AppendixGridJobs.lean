import BSV2.AppendixGridShuffle

/-! A compact ledger describes exactly one in-place job per retained
cube, including singletons. The inverse enumeration is used solely to
state and prove specifications. Code reads the two physical columns. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}

noncomputable def blocks (D : Layout I) : Fin D.M ≃ D.Node :=
  (Equiv.ofBijective D.serial D.serial_bijective).symm

theorem blocks_serial (D : Layout I) (i : Fin D.M) : D.serial (blocks D i) = i :=
  (Equiv.ofBijective D.serial D.serial_bijective).apply_symm_apply _

def localJob (D : Layout I) (a : ℕ) (p : Bool) (z : Address I → V b L)
    (j : D.Node) : Bank.Job b :=
  ⟨dim D.pairs j.val,L,a+D.offset j.val,a+D.offset j.val,p,face D.pairs j.val z⟩

noncomputable def jobs (D : Layout I) (a : ℕ) (p : Bool) (z : Address I → V b L) :=
  localJob D a p z ∘ blocks D

structure Inside (P : Bank.Plan b) (D : Layout I) (B L a d R : ℕ) : Prop where
  space : Planes.Space b L B
  two : 2 ≤ B
  cap : ∀ j : D.Node, dim D.pairs j.val ≤ P.cap
  stop : P.stop ≤ a
  data : a+D.V ≤ d
  fits : d+R ≤ B
  area : ∀ j : D.Node, P.area (dim D.pairs j.val) ≤ R

theorem Inside.request (h : Inside P D B L a d R) (j : D.Node) :
    Bank.Request P B d L (dim D.pairs j.val) (a+D.offset j.val) (a+D.offset j.val) := by
  have hs := D.disjoint_sites j
  have hd := h.data
  have hf := h.fits
  have hr := h.area j
  exact ⟨h.space,h.two,h.cap j,by omega,by omega,
    h.stop.trans (Nat.le_add_right ..),by omega⟩

theorem Inside.schedule (h : Inside P D B L a d R) (p : Bool) (z : Address I → V b L) :
    Bank.Schedule P B d (jobs D a p z) := by
  have he (i j : Fin D.M) (hi : i < j) :
      (jobs D a p z i).avoids (jobs D a p z j).dst (2^(jobs D a p z j).k) := by
    have hj := D.separated (blocks D i) (blocks D j) ((blocks D).injective.ne hi.ne)
    simp only [Layout.scale] at hj
    simp only [jobs,Function.comp_apply,localJob,Bank.Job.avoids]
    omega
  exact ⟨fun i => h.request (blocks D i),he,he⟩

theorem Row.inputs (h : Row D true m a z) (p : Bool) :
    ∀ i, (jobs D a p z i).input m :=
  fun i => Row.faces.mp h (blocks D i)

theorem row_output {E : Type} [CommRing E] [Algebra (ZMod b) E]
    (A : PowerVec (ZMod b) E e) (x : Coding.Cell I e → V b L) (j : Fin e)
    (h : ∀ i, (jobs D a p (fun y => x (y,j)) i).output w) :
    Row D true w a (fun y => action D.pairs A p x (y,j)) := by
  apply Row.faces.mpr
  intro z
  obtain ⟨i,rfl⟩ := (blocks D).surjective z
  rw [← face_action]
  exact h i

theorem Inside.protect (h : Inside P D B L a d R)
    (hk : Bank.Frozen P d (jobs D a p z) D.M m w) : Bank.Protect d R a D.V m w := by
  intro i hi hi'
  apply hk
  intro j _
  have h₁ := h.area (blocks D j)
  have h₂ := D.disjoint_sites (blocks D j)
  simp only [jobs,Function.comp_apply,localJob,Bank.Job.outside]
  omega

end BSV2.Appendix.Gen.Emit.Grid
