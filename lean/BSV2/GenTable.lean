import BSV2.GenBranch

/-! Random access by computed indices. In a forward recurrence only
the finished prefix is visible. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {a n i W : X → ℕ} {F : X → ℕ → ℕ}

def Table (Γ : Scope X) (n : X → ℕ) (F : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Calc Δ i → (∀ y, i y < n (f y)) → Calc Δ (fun y => F (f y) (i y))

def Step (Γ : Scope X) (n : X → ℕ) (F : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Read Δ i → (∀ y, i y < n (f y)) →
      Table Δ i (fun y => F (f y)) → Calc Δ (fun y => F (f y) (i y))

namespace Table

theorem scope (h : Table Γ n F) (p : Link Γ Δ f) :
    Table Δ (fun y => n (f y)) (fun y => F (f y)) := fun _ _ _ q => h (p.trans q)

theorem get (h : Table Γ n F) (c : Calc Γ i) (hi : ∀ x, i x < n x) :
    Calc Γ (fun x => F x (i x)) := h (.refl Γ) c hi

theorem read (ha : Read Γ a) (he : ∀ x, a x + n x ≤ Γ.free x)
    (hm : ∀ x, ArrayAt (Γ.mem x) (a x) (n x) (F x))
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j<n x → F x j ≤ W x) :
    Table Γ n F := by
  intro Y Δ f p j cj hj
  have hl : ∀ y, a (f y)+j y < Γ.free (f y) :=
    fun y => (Nat.add_lt_add_left (hj y) _).trans_le (he _)
  exact ((ha.scope p).calc.add cj).load (fun y => (hl y).trans_le (p.lower y))
    (fun y => (p.same y _ (hl y)).trans (hm _ _ (hj y)))
    ((p.wide hw).mono fun y => hv _ _ (hj y))

theorem congr {m : X → ℕ} {G : X → ℕ → ℕ} (h : Table Γ n F)
    (hl : ∀ x, m x ≤ n x) (he : ∀ x j, j<m x → F x j = G x j) :
    Table Γ m G := by
  intro Y Δ f p i c hi
  exact (h p c (fun y => (hi y).trans_le (hl _))).congr (fun y => he _ _ (hi y))

end Table

theorem Step.scope (h : Step Γ n F) (p : Link Γ Δ f) :
    Step Δ (fun y => n (f y)) (fun y => F (f y)) := fun _ _ _ q => h (p.trans q)

structure Visit (Γ : Scope X) (n : X → ℕ) (F : X → ℕ → ℕ) where
  x : X
  i : ℕ
  mem : Mem
  lt : i < n x
  old : ∀ j, j < Γ.free x → mem j = Γ.mem x j
  prev : ArrayAt mem (Γ.free x) i (F x)

theorem Step.body (h : Step Γ n F) (hn : Short Γ.toFrame n)
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j<n x → F x j ≤ W x) :
    ∃ (c : Cmd) (d : ℕ), ∀ y : Visit Γ n F,
      ∃ w, Cmd.Runs y.mem (push (push (push (Γ.regs y.x) (Γ.free y.x)) y.i) (Γ.free y.x+y.i))
          (Γ.words y.x^d) (Γ.control y.x^d) w c ∧
        Keeps (Γ.free y.x+y.i) (Γ.control y.x^d) y.mem w ∧
        w (Γ.free y.x+y.i) = F y.x y.i := by
  let a := fun y : Visit Γ n F => Γ.free y.x
  let i := fun y : Visit Γ n F => y.i
  let G := Γ.pull (Visit.x (Γ:=Γ) (n:=n) (F:=F))
  have p : Link Γ G Visit.x := Γ.sub _
  have hi : Short G.toFrame i := (p.short hn).mono fun y => y.lt.le
  let D := G.after Visit.mem i hi
  have q : Link G D id := G.save Visit.mem hi Visit.old
  let Δ := D.push i
  have r : Link D Δ id := D.more i
  have t : Link Γ Δ Visit.x := p.trans (q.trans r)
  have I : Read Δ i := .reg 0 (hi.larger G.le) fun _ => rfl
  have A : Read Δ a := .reg 1 (t.wide Γ.room) fun _ => rfl
  have H := Table.read (n:=i) (F:=fun y => F y.x) A (fun _ => le_rfl) Visit.prev
    (t.wide hw) (fun y j hj => hv _ j (hj.trans y.lt))
  exact (h t I Visit.lt H).build.uniform

end BSV2.RAM.Gen
