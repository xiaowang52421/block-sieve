import BSV2.LunaRateWorkspaceUnit
import BSV2.LunaSpaceWorkspaceBounds
import BSV2.LunaSpaceWorkspaceInverse

/-! The prime-axis workspace bound with unit scales and dirty registers restored. -/
namespace BSV2.Sync
variable {E : Type} [CommRing E] {X : Type} {d c l q : ℕ}

theorem Space.toUnit {f : Endo E X} (h : Space d c f) (hs : Function.Surjective f) :
    UnitSpace d c f :=
  fun _ _ hw j => (h _ hw j).toUnit (onEmbed_surjective j f hs)

theorem workspace_prime (F : Phase E q) (hE : Local E) (hq : q.Prime)
    (hl : l=2 ∨ l=3) (hA : 3<q → Nonempty (Phase E (Workspace.padSize l q))) :
    UnitSpace (2409*(1+Nat.clog 2 q)) (16*q) F.forwardMatrix.mulVec := by
  apply Space.toUnit ?_ F.forward_surjective
  by_cases h2 : q=2
  · subst q
    exact (workspace_small F hE (Or.inl rfl)).mono (by decide) le_rfl
  by_cases h3 : q=3
  · subst q
    exact (workspace_small F hE (Or.inr rfl)).mono (by decide) le_rfl
  have hq' : 3<q := by have := hq.two_le; omega
  have ho := hq.eq_two_or_odd.resolve_left h2
  obtain ⟨A⟩ := hA hq'
  have hb := Workspace.padSize_bounds hl F.pos
  exact workspace_odd (l:=l) (k:=Workspace.padK l q) F A hE ho hl hb.1 hb.2
    (Workspace.padCost_le hl)

end BSV2.Sync
