import BSV2.LunaSelectFixedAct
import BSV2.AppendixFill

namespace BSV2.Appendix.Product.Tape.Fixed

open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X : Type} {Γ : Gen.Emit.Frame X}
  {U a : X → ℕ} {v : X → ℕ → ZMod b}

/-- Materialize each forward layer in its own consecutive buffer. -/
theorem run_front (hl : l=2 ∨ l=3) (h : Live origin Γ U)
    (ha : Frozen Γ a) (haS : Short Γ a)
    (hv : ∀ x, VecAt (Γ.mem x) (a x) (width (U x)) (v x)) :
    Task Γ (fun _ => 1) (fun x m => Keeps (a x) (bytes (U x)) (Γ.mem x) m ∧
      VecAt m (slot (a x) (width (U x)) (depth (U x))) (width (U x)) (result l (U x) (v x))) := by
  have hU := live_brief h
  have hW := brief_width hU
  have hD := brief_depth hU
  let I := fun x i m => Keeps (a x) (bytes (U x)) (Γ.mem x) m ∧
    VecAt m (slot (a x) (width (U x)) i) (width (U x)) (values l (U x) (v x) i)
  refine Task.loop hD.num (fun _ => le_rfl) (M:=fun _ => 1)
    (fun _ => le_rfl) (Budget.short (hD.short.mul (Bound.const 1)) (fun _ => le_rfl)) I ?_ ?_
  · intro x
    exact ⟨Keeps.refl _ _ _,by simpa only [I,slot_zero,values,run] using hv x⟩
  · intro Y Δ f p i hi hiD hI
    let src := fun y => slot (a (f y)) (width (U (f y))) (i y)
    let dst := fun y => slot (a (f y)) (width (U (f y))) (i y+1)
    have hU' := live_brief (h.trans p)
    have hW' := brief_width hU'
    have hiB : Brief Δ i := ⟨hi.num,(p.short hD.short).mono (fun y => (hiD y).le)⟩
    have hs : Frozen Δ src := frozen_slot (ha.scope p) ((frozen_width h).scope p) hi
    have haB : Brief Δ (fun y => a (f y)) := ⟨(ha.scope p).num,p.short haS⟩
    have hsB : Brief Δ src := haB.add (hiB.mul hW')
    have ht : Frozen Δ dst := frozen_slot (ha.scope p) ((frozen_width h).scope p)
      (hi.add (.const 1))
    have hfill := Task.fill (t:=dst) ht hW'.num (fun _ => le_rfl)
      (Budget.short hW'.short (fun _ => le_rfl))
      (fun y k => (act (width (U (f y))) (front l (U (f y)) (i y))
        (values l (U (f y)) (v (f y)) (i y)) k).val) (by
          intro Z Ξ g q k hk hkW hkeep
          have hv' : ∀ z, VecAt (Ξ.mem z) (src (g z)) (width (U (f (g z))))
              (values l (U (f (g z))) (v (f (g z))) (i (g z))) := by
            intro z
            exact ArrayAt.left (hI (g z)).2 (hkeep z)
              (slot_next (a (f (g z))) (width (U (f (g z)))) (i (g z))).le
          have hi' : Brief Ξ (fun z => i (g z)) :=
            ⟨hi q,q.short hiB.short⟩
          have hs' : Brief Ξ (fun z => src (g z)) := ⟨hs q,q.short hsB.short⟩
          have hk' : Brief Ξ k :=
            ⟨hk,(q.short hW'.short).mono (fun z => (hkW z).le)⟩
          have hu' := live_brief ((h.trans p).trans q)
          exact (show Brief Ξ _ from act_coeff hl hu' hi' hs' hk' hv').num)
    exact hfill.weaken (fun y w hw => by
      have hright : dst y + width (U (f y)) ≤ a (f y) + bytes (U (f y)) :=
        (slot_next _ _ _).le.trans ((slot_mono _ _
          (Nat.succ_le_succ (Nat.succ_le_of_lt (hiD y)))).trans_eq (bytes_end ..))
      exact ⟨(hI y).1.trans (hw.1.subset (Nat.le_add_right _ _) hright),hw.2⟩)

end BSV2.Appendix.Product.Tape.Fixed
