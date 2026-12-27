import BSV2.LunaRateWorkspace

/-! Separate the unit monomial moves and the disjoint unit shears of each tick. -/
namespace BSV2.Sync
variable {E X : Type} [CommRing E] {d c l q : ℕ}

inductive PrimitiveLayer : Endo E X → Prop where
  | move (s : Equiv.Perm X) (w : X → E) (hw : ∀ i, IsUnit (w i)) :
      PrimitiveLayer (fun x i => w i * x (s i))
  | shear (M : Match X) : PrimitiveLayer M.act

inductive LayerDepth : ℕ → Endo E X → Prop where
  | zero : LayerDepth 0 id
  | step {f} : PrimitiveLayer f → LayerDepth 1 f
  | seq {a b : ℕ} {f g : Endo E X} : LayerDepth a f → LayerDepth b g → LayerDepth (a+b) (g ∘ f)

theorem Tick.layers (A : Tick E X) (hu : ∀ i, IsUnit (A.scale i)) :
    LayerDepth 2 A.act := by
  have hm : LayerDepth 1 A.first := LayerDepth.step (PrimitiveLayer.move A.src A.scale hu)
  have hs : LayerDepth 1 A.combine.act := LayerDepth.step (PrimitiveLayer.shear (E:=E) A.combine)
  exact hm.seq hs

theorem run_layers (P : ℕ → Tick E X) (d : ℕ)
    (hu : ∀ i < d, ∀ j, IsUnit ((P i).scale j)) : LayerDepth (2*d) (run P d) := by
  induction d with
  | zero => exact LayerDepth.zero
  | succ d ih =>
    have h := (ih (fun i hi => hu i (by omega))).seq ((P d).layers (hu d (by omega)))
    exact h

theorem UnitDepth.toLayers {f : Endo E X} (h : UnitDepth d f) : LayerDepth (2*d) f := by
  obtain ⟨P,hP,hu⟩ := h
  subst f
  exact run_layers P d hu

def LayerSpace (d c : ℕ) (f : Endo E X) : Prop :=
  ∀ (W : Type) [Fintype W], c ≤ Fintype.card W → ∀ j : X ↪ W,
    LayerDepth d (onEmbed j f)

theorem UnitSpace.toLayers {f : Endo E X} (h : UnitSpace d c f) : LayerSpace (2*d) c f :=
  fun W _ hw j => (h W hw j).toLayers

theorem workspace_prime_layers (F : Phase E q) (hE : Local E) (hq : q.Prime)
    (hl : l=2 ∨ l=3) (hA : 3<q → Nonempty (Phase E (Workspace.padSize l q))) :
    LayerSpace (2*(2409*(1+Nat.clog 2 q))) (16*q) F.forwardMatrix.mulVec :=
  (workspace_prime F hE hq hl hA).toLayers

end BSV2.Sync

