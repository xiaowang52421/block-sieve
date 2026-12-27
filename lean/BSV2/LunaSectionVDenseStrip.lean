import BSV2.GenStripMany
import BSV2.GenGridVisible

/-! A short strip may be written at any readable address beyond the live prefix. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {n a : X → ℕ} {P : X → ℕ → Mem → Prop}

namespace Strip

theorem scope (h : Strip Γ n P) (t : Link Γ Δ f) :
    Strip Δ (fun y => n (f y)) (fun y => P (f y)) := by
  obtain ⟨F,c,hp⟩ := h
  exact ⟨fun y => F (f y),⟨c.length.scope t,t.short c.small,c.atIndex.scope t⟩,
    fun y => hp (f y)⟩

theorem taskAt (h : Strip Γ n P) (ha : Read Γ a) (hle : ∀ x, Γ.free x ≤ a x) :
    Task Γ.toFrame (fun _ => 1)
      (fun x w => P x (a x) w ∧ ∀ j < a x, w j = Γ.mem x j) := by
  let Ω : Scope X := { Γ with free := a, room := ha.wide }
  have t : Link Γ Ω id := ⟨.refl _,hle,fun _ _ _ => rfl⟩
  obtain ⟨c,B,T,hB,hT,H⟩ := (h.scope t).output
  obtain ⟨e,D,S,hD,hS,he⟩ := ha.query.realize
  refine ⟨.save e c,_,_,hD.max hB,.short (hS.add ((Bound.const 1).add hT))
    (fun _ => le_rfl),fun x => ?_⟩
  obtain ⟨w,hw,hk,hp⟩ := H x
  exact ⟨w,Cmd.save_ok (raisePeak (he x) (le_max_left _ _)) (hw.expand (le_max_right _ _)),
    hp,fun j hj => hk j (Or.inl hj)⟩

end Strip
end BSV2.RAM.Gen