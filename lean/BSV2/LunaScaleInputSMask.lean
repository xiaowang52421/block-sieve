import BSV2.RAMLongMasked
import BSV2.LunaSpaceInputSLoop
import BSV2.LunaRateInputSMask

/-! Attach the physical mask to a layer at the resolution carried by the job. -/
namespace BSV2.RAM.AtResolution
open Main Main.Job Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)

noncomputable section
variable {p d b : ℕ} [Fact p.Prime] {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
  {f : X → Job p d b} {g : Y → X} {N i : ℕ} {rev : Bool} {T : ℕ → ℕ → ℕ → ℕ}

def maskCost (p : ℕ) [Fact p.Prime] (n S j : ℕ) :=
  Seed.period n p (parameter n) S+1+prefixLength n j

theorem maskTime_input_eq (x : Job p d b) (j : ℕ) :
    x.maskTime j = maskCost p x.n x.S j := rfl

def MaskedLayers (p d b : ℕ) [Fact p.Prime] (N : ℕ)
    (T : ℕ → ℕ → ℕ → ℕ) (rev : Bool) (i : ℕ) :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃f : X → Job p d b⦄, Live (Main.Job.frame p d b) Γ f →
    (∀ z, N ≤ (f z).n) → ∀ ⦃j : X → ℕ⦄, Frozen Γ j →
    (∀ z, j z < H (f z).n+3) → (∀ z, Region (f z).n 10 (f z).m (Γ.mem z)) →
    (∀ z, (f z).Mask rev (j z) (block (f z).n 13) (Γ.mem z)) →
    ∀ ⦃A : ∀ z, (f z).StripeRow⦄,
    (∀ z, (f z).LayerStored (Γ.mem z) i (j z) (A z)) →
      Work Γ (fun z => T (f z).n (f z).S (j z)) (fun z w =>
        (f z).Changed i (j z) (Γ.mem z) w ∧
        (f z).LayerStored w i (j z) ((f z).applyRow rev (j z) (A z)))

theorem MaskedLayers.toLayers (h : MaskedLayers p d b N T rev i) (hi : i<13) :
    Layers p d b N (fun n S j => maskCost p n S j+T n S j) rev i := by
  intro X Γ f t ha j hj hl hs A hA
  have h₁ := mask rev t hj hl (a:=fun z => block (f z).n 13)
    ((gapAt 13).scope t) (fun _ => le_rfl) hs
  apply Work.seq (S:=fun z => T (f z).n (f z).S (j z))
    (h₁.mono (fun z => (maskTime_input_eq (f z) _).le))
  intro Y Δ g u hv
  have k (y : Y) : Region (f (g y)).n 13 (Γ.mem (g y)) (Δ.mem y) := ⟨_,(hv y).1⟩
  apply (h (t.trans u) (fun y => ha (g y)) (hj.scope u) (fun y => hl (g y))
    (fun y => (hs _).next (k y) (by decide)) (fun y => (hv y).2)
    (A:=fun y => A (g y)) (fun y => (hA _).scratch hi (hl _) (k y))).post
  intro y w hw
  exact ⟨⟨((k y).lower hi.le).trans hw.1.region,(Touch.scratch (k y)).trans hw.1.touch⟩,hw.2⟩

end
end BSV2.RAM.AtResolution

