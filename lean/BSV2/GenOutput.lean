import BSV2.GenPhase

/-! Materialization of an arbitrary computed table. Its length can
itself be the result of a nontrivial program. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Expr
variable {A : Type} {Γ : Scope A} {n : A → ℕ} {F : A → ℕ → ℕ}

theorem Table.exponent (h : Table Γ n F) (hn : Short Γ.toFrame n) :
    ∃ d : ℕ, ∀ x j, j<n x → F x j ≤ Γ.words x^d := by
  let B := Σ x, Fin (n x)
  let f : B → A := Sigma.fst
  let i := fun y : B => y.2.val
  let D := Γ.pull f
  let Δ := D.push i
  have p : Link Γ Δ f := (Γ.sub f).trans (D.more i)
  have hw : Wide Δ.toFrame i := (p.wide (hn.larger Γ.le)).mono fun y => y.2.isLt.le
  have r : Read Δ i := Read.reg 0 hw fun _ => rfl
  obtain ⟨d,hd⟩ := (h p r.calc (fun y => y.2.isLt)).wide
  exact ⟨d,fun x j hj => hd ⟨x,j,hj⟩⟩

theorem Table.fill (h : Table Γ n F) (hn : Short Γ.toFrame n) (hr : Read Γ n) :
    Build Γ (fun x w => ArrayAt w (Γ.free x) (n x) (F x)) := by
  obtain ⟨d,hd⟩ := h.exponent hn
  have s : Step Γ n F := by
    intro B Δ f p i c hi _
    exact h p c.calc hi
  exact s.fill hn hr (Γ.words.bound d) hd

def materialize (c d : Cmd) := Cmd.seq c (.save (load (reg 0)) (.save (reg 1) d))

theorem Table.output (h : Table Γ n F) (cn : Calc Γ n) (hn : Short Γ.toFrame n) :
    Build Γ (fun x w => ArrayAt w (Γ.free x) (n x) (F x)) := by
  obtain ⟨c,B,T,hB,hT,H⟩ := cn.build
  unfold Result at H
  choose v V hv hn' using H
  let D := Γ.after v (fun _ => 0) (.const 0)
  have p : Link Γ D id := Γ.save v (n:=fun _ => 0) (.const 0)
    (fun x i hi => hv x i (Or.inl hi))
  let Δ := D.push n
  have t : Link Γ Δ id := p.trans (D.more n)
  have r : Read Δ n := .reg 0 (t.wide cn.wide) (fun _ => rfl)
  obtain ⟨d,C,U,hC,hU,W⟩ := (h.scope t).fill (t.short hn) r
  let L x := B x+C x+Γ.free x+n x
  let A x := T x+(2+(1+(1+(1+U x))))
  refine ⟨materialize c d,L,A,((hB.add hC).add Γ.room).add cn.wide,
    hT.add ((Bound.const 2).add ((Bound.const 1).add ((Bound.const 1).add
      ((Bound.const 1).add hU)))),fun x => ?_⟩
  have hl : L x=B x+C x+Γ.free x+n x := rfl
  have ha : A x=T x+(2+(1+(1+(1+U x)))) := rfl
  let s := push (Γ.regs x) (Γ.free x)
  have addr := slot_ok (v x) 0 (s:=s) (x:=Γ.free x) rfl (by omega : Γ.free x≤L x)
  have N := read_ok addr (hn' x) (by omega)
  have R := slot_ok (v x) 1 (s:=push s (n x)) (x:=Γ.free x) rfl (by omega : Γ.free x≤L x)
  obtain ⟨w,X,hk,hf⟩ := W x
  have Z := Cmd.seq_ok ((V x).expand (by omega : B x≤L x))
    (Cmd.save_ok N (Cmd.save_ok R (X.expand (by omega : C x≤L x))))
  change Keeps (Γ.free x) (U x) (v x) w at hk
  exact ⟨w,Z,(hv x).subset le_rfl (by omega) |>.trans (hk.subset le_rfl (by omega)),hf⟩

end BSV2.RAM.Gen
