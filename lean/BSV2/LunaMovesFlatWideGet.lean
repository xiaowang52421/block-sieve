import BSV2.GenFlatQuery
import BSV2.LunaMovesFlatWideQuery

/-! Evaluate a source query with a wide address space and a short output window. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {n u d i a B T L : X → ℕ} {P : X → Mem → Prop} {q : Cmd}
  {Q : X → Mem → Prop}

theorem SourceRuns.build_wide (h : SourceRuns P u d B T q Q) (p : InputBlock Γ n P)
    (cu : Calc Γ u) (cd : Calc Γ d) (ci : Calc Γ i)
    (hb : Wide Γ.toFrame B) (ht : Short Γ.toFrame T) (hL : Short Γ.toFrame L)
    (ha : Wide Γ.toFrame a) (read : ∀ x v, Q x v → v (i x)=a x)
    (keep : ∀ x m v, P x m → Cmd.Runs m (frame 0 [u x,d x]) (B x) (T x) v q →
      Q x v → Keeps 0 (L x) m v) :
    Build Γ (fun x w => w (Γ.free x)=a x) := by
  obtain ⟨cmd,R,S,hR,hS,H⟩ := p.header cu cd ci
  let C x := Γ.free x+3+(B x+i x+u x+d x+a x+1)
  have hw : Wide Γ.toFrame C := (Γ.room.add (.const 3)).add
    (((((hb.add ci.wide).add cu.wide).add cd.wide).add ha).add (.const 1))
  let D x := S x+(T x*3+100)+(L x+4)
  have hd : Short Γ.toFrame D :=
    (hS.add ((ht.mul (.const 3)).add (.const 100))).add (hL.add (.const 4))
  refine ⟨.seq cmd (Flat.query q),_,_,hR.max hw,hd,fun x => ?_⟩
  obtain ⟨m,hm,hk,hu,hd',hi,hp⟩ := H x
  obtain ⟨v,hv,hq⟩ := h x _ hp
  have he := read x v hq
  have hb' : Γ.free x+3+(B x+i x+u x+d x+v (i x)+1) ≤ max (R x) (C x) := by
    rw [he]
    exact le_max_right _ _
  obtain ⟨w,hr,hj,ho⟩ := Flat.query_wide_ok (t:=Γ.free x)
    (s:=push (Γ.regs x) (Γ.free x)) rfl hu hd' hi hb' hv (keep x _ _ hp hv hq)
  refine ⟨w,(Cmd.seq_ok (hm.expand (le_max_left ..)) hr).mono (Nat.le_add_right ..),
    ?_,ho.trans he⟩
  exact (hk.subset le_rfl (by unfold D; omega)).trans
    (hj.subset le_rfl (by unfold D; omega))

theorem SourceRuns.get_wide (h : SourceRuns P u d B T q Q) (p : InputBlock Γ n P)
    (cu : Calc Γ u) (cd : Calc Γ d) (ci : Calc Γ i)
    (hb : Wide Γ.toFrame B) (ht : Short Γ.toFrame T) (hL : Short Γ.toFrame L)
    (ha : Wide Γ.toFrame a) (read : ∀ x v, Q x v → v (i x)=a x)
    (keep : ∀ x m v, P x m → Cmd.Runs m (frame 0 [u x,d x]) (B x) (T x) v q →
      Q x v → Keeps 0 (L x) m v) : Calc Γ a :=
  ⟨ha,fun _ _ f t => (h.scope f).build_wide (p.scope t) (cu.scope t) (cd.scope t)
    (ci.scope t) (t.wide hb) (t.short ht) (t.short hL) (t.wide ha)
    (fun y => read (f y)) (fun y => keep (f y))⟩

end BSV2.RAM.Gen
