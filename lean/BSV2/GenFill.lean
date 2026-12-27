import BSV2.GenTable

/-! For each new entry, a private scratch region begins immediately
after the existing prefix. Its first word becomes part of the prefix. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {n W b : X → ℕ} {F : X → ℕ → ℕ}

theorem Step.fill (h : Step Γ n F) (hn : Short Γ.toFrame n) (hr : Read Γ n)
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j<n x → F x j ≤ W x) :
    Build Γ (fun x w => ArrayAt w (Γ.free x) (n x) (F x)) := by
  obtain ⟨c,d,hc⟩ := h.body hn hw hv
  obtain ⟨e,B,T,hB,hT,he⟩ := (hr (Γ.more Γ.free)).realize
  let L x := max (Γ.free x+n x) (max (Γ.words x^d) (B x))
  let A x := Γ.control x^d
  let H x := T x+(2+n x*(3+(1+A x)+3))+(n x+A x)
  have ht : Short Γ.toFrame A := Γ.control.bound d
  have hl : Wide Γ.toFrame L := (Γ.room.add (hn.larger Γ.le)).max ((Γ.words.bound d).max hB)
  have hh : Short Γ.toFrame H := (hT.add ((Bound.const 2).add
    (hn.mul (((Bound.const 3).add ((Bound.const 1).add ht)).add (.const 3))))).add (hn.add ht)
  refine ⟨.repeatN e (.save (roots 1 0) c),L,H,hl,hh,fun x => ?_⟩
  let P i v := Keeps (Γ.free x) (n x+A x) (Γ.mem x) v ∧ ArrayAt v (Γ.free x) i (F x)
  have E := (he x).expand (show B x ≤ L x from
    (le_max_right _ _).trans (le_max_right _ _))
  have H₀ : P 0 (Γ.mem x) := ⟨.refl _ _ _,fun _ hi => by omega⟩
  have step (i : ℕ) (hi : i<n x) (v : Mem) (hp : P i v) :
      ∃ w, Cmd.Runs v (push (push (Γ.regs x) (Γ.free x)) i)
        (L x) (3+(1+A x)) w (.save (roots 1 0) c) ∧ P (i+1) w := by
    obtain ⟨w,W,hw,hz⟩ := hc ⟨x,i,v,hi,fun _ hj => hp.1 _ (Or.inl hj),hp.2⟩
    have hb : Γ.free x + i ≤ L x :=
      (Nat.add_le_add_left hi.le _).trans (le_max_left _ _)
    have hb' : Γ.words x^d ≤ L x := (le_max_left _ _).trans (le_max_right _ _)
    have K : Keeps (Γ.free x+i) (A x) v w := hw
    refine ⟨w,Cmd.save_ok (pair_ok v rfl rfl hb) (W.expand hb'),
      hp.1.trans (K.subset (Nat.le_add_right ..) (by omega)),?_⟩
    intro j hj
    by_cases hji : j=i
    · subst j; exact hz
    exact hp.2.left K le_rfl j (by omega)
  obtain ⟨w,W,hk,hv'⟩ := Cmd.repeat_const E P H₀ step
  exact ⟨w,W.mono (Nat.le_add_right ..),hk.subset le_rfl
    (Nat.add_le_add_left (Nat.le_add_left ..) _),hv'⟩

theorem Read.tabulate (hr : Read Γ n) (hn : Short Γ.toFrame n)
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j<n x → F x j ≤ W x) (h : Step Γ n F)
    (next : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      Table Δ (fun y => n (f y)) (fun y => F (f y)) → Calc Δ (fun y => b (f y))) :
    Calc Γ b := by
  have follow {Y : Type} {Δ : Scope Y} {f : Y → X} (p : Link Γ Δ f)
      (v : Y → Mem) (hv' : ∀ y i, i<Δ.free y → v y i = Δ.mem y i)
      (ha : ∀ y, ArrayAt (v y) (Δ.free y) (n (f y)) (F (f y))) :
      Calc (Δ.after v _ (p.short hn)) (fun y => b (f y)) := by
    have q := Δ.save v (p.short hn) hv'
    have A : Read (Δ.after v _ (p.short hn)) Δ.free := .reg 0 Δ.room fun _ => rfl
    exact next (p.trans q) (Table.read A (fun _ => le_rfl) ha
      (p.wide hw) (fun _ => hv _))
  have WideB : Wide Γ.toFrame b := by
    let v := fun x i => if i < Γ.free x then Γ.mem x i else F x (i-Γ.free x)
    apply (follow (.refl Γ) v (fun _ _ hi => ite_eq_left hi) ?_).wide
    intro x i _
    simp only [v,ite_eq_right (show ¬ Γ.free x+i < Γ.free x by omega),
      Nat.add_sub_cancel_left,id_eq]
  exact ⟨WideB,fun _ _ _ p =>
    ((h.scope p).fill (p.short hn) (hr.scope p) (p.wide hw) (fun _ => hv _)).follow
      (p.short hn) (hr.scope p) (p.wide WideB) (fun v h' ha => (follow p v h' ha).build)⟩

theorem Calc.tabulate (hc : Calc Γ n) (hn : Short Γ.toFrame n)
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j<n x → F x j ≤ W x) (h : Step Γ n F)
    (next : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      Table Δ (fun y => n (f y)) (fun y => F (f y)) → Calc Δ (fun y => b (f y))) :
    Calc Γ b := by
  apply hc.bind
  intro Y Δ f p hr
  exact hr.tabulate (p.short hn) (p.wide hw) (fun _ => hv _) (h.scope p)
    (fun q => next (p.trans q))

end BSV2.RAM.Gen
