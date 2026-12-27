import BSV2.WaveScatter

/-! Each layer has its own compiled linear circuit, shared by all the slots
of each word. The return path uses its actual transposed circuit, including
the accumulation of duplicate output references. -/
namespace BSV2.Wave
open Finset FourierData
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {n S B : ℕ} {P : Layout S}

abbrev Tape (R : Type) (P : Layout S) (B : ℕ) := Net R (WordIx P B) (WordIx P B)
abbrev Bank (R : Type) (n : ℕ) (P : Layout S) (B : ℕ) := Level n → Tape R P B

def run (Q : Bank R n P B) (x : Site n P B → R) (z : Site n P B) :=
  ((Q z.1).specialize Net.broadcast).run (fun i j => x (z.1,j,i)) z.2.2 z.2.1

noncomputable def back (Q : Bank R n P B) : Bank R n P B := fun j => (Q j).transpose

theorem run_pair (Q : Bank R n P B) (x y : Site n P B → R) :
    pairing (run Q x) y = pairing x (run (back Q) y) := by
  rw [pairing,pairing,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp only [run,back,Net.run_broadcast]
  exact (Q j).transpose_pair (fun i => x (j,u,i)) (fun i => y (j,u,i))

def forward (A : Tags n S) (hB : 0 < B) (Q : Bank R n P B) (x : Small n → R) :=
  run Q (send A hB x) ∘ site hB

noncomputable def reverse (A : Tags n S) (hB : 0 < B) (Q : Bank R n P B)
    (y : Frequencies n P → R) : Small n → R :=
  run (back Q) (deposit (site hB) y) ∘ site hB ∘ A.address P

theorem forward_pair (A : Tags n S) (hB : 0 < B) (Q : Bank R n P B)
    (x : Small n → R) (y : Frequencies n P → R) :
    pairing (forward A hB Q x) y = pairing x (reverse A hB Q y) := by
  rw [pairing_swap, forward, reverse, pairing]
  simp only [Function.comp_apply]
  rw [← deposit_sum (site hB) y (run Q (send A hB x)),
    ← pairing,pairing_swap,run_pair]
  exact deposit_sum (site hB ∘ A.address P) _ _

variable (D : FourierData R E P) (A : Tags n S)

def Correct (Q : Bank R n P B) : Prop :=
  ∀ j : Level n, (Q j).run = Row.batch (Boundary.chunks P.r B)
    (maskedTransform (PowerVec.ofData D) D.F.forwardMatrix (A.entries P j.val))

theorem forward_eq (hB : 0 < B) {Q : Bank R n P B} (hc : Correct D A Q) :
    forward A hB Q = D.allWaves n A.label := by
  funext x ⟨k,w,a⟩
  simp only [forward,Function.comp_apply,run,Net.run_broadcast]
  rw [hc]
  exact run_layer D A hB x w k a

theorem bank_feasible (hB : 0 < B) {Q : Bank R n P B} (hc : Correct D A Q) :
    Feasible (D.allWaves n A.label) (Fintype.card (Small n) + ∑ j : Level n, B*(Q j).size) := by
  rw [← forward_eq D A hB hc]
  have hg (j : Level n) : Feasible (fun (x : Site n P B → R) (z : Fin B × WordIx P B) =>
      run Q x (j,z)) (B*(Q j).size) := by
    have h := (Feasible.replicate (J:=Fin B) (show Feasible (Q j).run (Q j).size from
      ⟨_,rfl,le_rfl⟩)).input (fun z => (j,z))
    rw [Fintype.card_fin] at h
    exact h.congr fun x z => by simp [run,Net.run_broadcast]
  exact ((deposit_feasible (site hB ∘ A.address P)).seq
    (Feasible.blocks _ _ hg)).post (site hB)

end BSV2.Wave
