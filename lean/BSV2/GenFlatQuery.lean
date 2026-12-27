import BSV2.GenFlatHeader
import BSV2.LunaMovesFlatQuery

/-! Evaluate one word of a bounded local generator inside a larger computation. Wide addresses require no scan of the preceding memory. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {n u d i a B T L j : X → ℕ} {P : X → Mem → Prop} {q : Cmd}

variable {Q : X → Mem → Prop}

theorem SourceRuns.build (h : SourceRuns P u d B T q Q) (p : InputBlock Γ n P)
    (cu : Calc Γ u) (cd : Calc Γ d) (ci : Calc Γ i)
    (hs : Short Γ.toFrame B) (ht : Short Γ.toFrame T) (ha : Wide Γ.toFrame a)
    (read : ∀ x v, Q x v → v (i x)=a x) :
    Build Γ (fun x w => w (Γ.free x)=a x) := by
  obtain ⟨cmd,R,S,hR,hS,H⟩ := p.header cu cd ci
  let C x := Γ.free x+3+(B x+i x+u x+d x+a x+1)
  have hw : Wide Γ.toFrame C := (Γ.room.add (.const 3)).add
    ((((((hs.larger Γ.le).add ci.wide).add cu.wide).add cd.wide).add ha).add (.const 1))
  let L x := S x+(T x*3+100)+(B x+4)
  have hl : Short Γ.toFrame L :=
    (hS.add ((ht.mul (.const 3)).add (.const 100))).add (hs.add (.const 4))
  refine ⟨.seq cmd (Flat.query q),_,_,hR.max hw,hl,fun x => ?_⟩
  obtain ⟨m,hm,hk,hu,hd,hi,hp⟩ := H x
  obtain ⟨v,hv,hq⟩ := h x _ hp
  have he := read x v hq
  have hb : Γ.free x+3+(B x+i x+u x+d x+v (i x)+1) ≤ max (R x) (C x) := by
    rw [he]
    exact le_max_right _ _
  obtain ⟨w,hr,hj,ho⟩ := Flat.query_ok (t:=Γ.free x) (s:=push (Γ.regs x) (Γ.free x)) rfl hu hd hi hb hv
  refine ⟨w,(Cmd.seq_ok (hm.expand (le_max_left ..)) hr).mono (Nat.le_add_right ..),
    ?_,ho.trans he⟩
  exact (hk.subset le_rfl (by unfold L; omega)).trans
    (hj.subset le_rfl (by unfold L; omega))

theorem SourceRuns.get (h : SourceRuns P u d B T q Q) (p : InputBlock Γ n P)
    (cu : Calc Γ u) (cd : Calc Γ d) (ci : Calc Γ i)
    (hs : Short Γ.toFrame B) (ht : Short Γ.toFrame T) (ha : Wide Γ.toFrame a)
    (read : ∀ x v, Q x v → v (i x)=a x) : Calc Γ a :=
  ⟨ha,fun _ _ f t => (h.scope f).build (p.scope t) (cu.scope t) (cd.scope t) (ci.scope t)
    (t.short hs) (t.short ht) (t.wide ha) (fun y => read (f y))⟩

end BSV2.RAM.Gen
