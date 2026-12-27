import BSV2.RAMLongMaskTime
import BSV2.RAMLongCharge

/-! Attach the support builder to a kernel that can read its mask in
block 13. In particular the kernel never needs a support oracle. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {a : ℕ → ℕ} {N i j : ℕ} {T : ℕ → ℕ → ℕ} {rev : Bool} {m w : Mem}

theorem LayerStored.scratch {A : x.StripeRow} (hs : x.LayerStored m i j A)
    (hi : i<13) (hj : j<H x.n+3) (hw : Region x.n 13 m w) : x.LayerStored w i j A := by
  obtain ⟨_,hk⟩ := hw
  intro t
  have hl := (Nat.add_lt_add_left (x.localWord t).isLt (x.layerBase i j)).trans_le
    ((x.layer_end i ⟨j,hj⟩).trans (x.row_room hi))
  rw [hk _ (Or.inl hl)]
  exact hs t

def MaskedLayers (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (N : ℕ)
    (T : ℕ → ℕ → ℕ) (rev : Bool) (i : ℕ) :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃f : X → Job p d b⦄, Live (frame p d b) Γ f →
    (∀ z, Allowed a N (f z)) → ∀ ⦃j : X → ℕ⦄, Frozen Γ j →
    (∀ z, j z < H (f z).n+3) → (∀ z, Region (f z).n 10 (f z).m (Γ.mem z)) →
    (∀ z, (f z).Mask rev (j z) (block (f z).n 13) (Γ.mem z)) →
    ∀ ⦃A : ∀ z, (f z).StripeRow⦄,
    (∀ z, (f z).LayerStored (Γ.mem z) i (j z) (A z)) →
      Work Γ (fun z => T (f z).n (j z)) (fun z w =>
        (f z).Changed i (j z) (Γ.mem z) w ∧
        (f z).LayerStored w i (j z) ((f z).applyRow rev (j z) (A z)))

theorem MaskedLayers.toLayers (h : MaskedLayers p d b a N T rev i) (hi : i<13) :
    Layers p d b a N (fun n j => maskCost p a n j+T n j) rev i := by
  intro X Γ f t ha j hj hl hs A hA
  have h₁ := mask rev t hj hl (a:=fun z => block (f z).n 13)
    ((gapAt 13).scope t) (fun _ => le_rfl) hs
  apply Work.seq (S:=fun z => T (f z).n (j z)) (h₁.mono (fun z => (maskTime_eq (ha z) _).le))
  intro Y Δ g u hv
  have k (y : Y) : Region (f (g y)).n 13 (Γ.mem (g y)) (Δ.mem y) := ⟨_,(hv y).1⟩
  apply (h (t.trans u) (fun y => ha (g y)) (hj.scope u) (fun y => hl (g y))
    (fun y => (hs _).next (k y) (by decide)) (fun y => (hv y).2)
    (A:=fun y => A (g y)) (fun y => (hA _).scratch hi (hl _) (k y))).post
  intro y w hw
  exact ⟨⟨((k y).lower hi.le).trans hw.1.region,(Touch.scratch (k y)).trans hw.1.touch⟩,hw.2⟩

end

end BSV2.RAM.Main.Job
