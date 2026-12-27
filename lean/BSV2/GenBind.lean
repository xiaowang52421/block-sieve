import BSV2.GenBuild

/-! An intermediate table stays accessible while a continuation
uses the remaining memory. Only the result scalar is copied back. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Expr
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {a b n : X → ℕ} {P : X → Mem → Prop}

def resume (e : Expr) (c : Cmd) := Cmd.save (op .add (reg 0) e)
  (.seq c (.store (reg 1) (load (reg 0))))

theorem Build.follow (h : Build Γ P) (hn : Short Γ.toFrame n) (hr : Read Γ n)
    (hb : Wide Γ.toFrame b)
    (k : ∀ v : X → Mem, (∀ x i, i < Γ.free x → v x i = Γ.mem x i) → (∀ x, P x (v x)) →
      Build (Γ.after v n hn) (fun x w => w (Γ.free x+n x)=b x)) :
    Build Γ (fun x w => w (Γ.free x) = b x) := by
  obtain ⟨c,A,T,hA,hT,H⟩ := h
  unfold Result at H
  choose v V hv hh using H
  have hp : ∀ x i, i < Γ.free x → v x i = Γ.mem x i :=
    fun x i hi => hv x i (Or.inl hi)
  let Δ := Γ.after v n hn
  have p : Link Γ Δ id := Γ.save v hn hp
  obtain ⟨e,B,U,hB,hU,E⟩ := (hr p).realize
  obtain ⟨d,C,R,hC,hR,D⟩ := k v hp hh
  let L x := A x+B x+C x+Δ.free x+b x
  let F x := T x+U x+R x+n x+8
  have hw : Wide Γ.toFrame L := (((hA.add hB).add hC).add Δ.room).add hb
  have ht : Short Γ.toFrame F := (((hT.add hU).add hR).add hn).add (.const 8)
  refine ⟨.seq c (resume e d),L,F,hw,ht,fun x => ?_⟩
  let r := push (Γ.regs x) (Γ.free x)
  let s := push r (Γ.free x+n x)
  have hl : L x=A x+B x+C x+(Γ.free x+n x)+b x := rfl
  have ht' : F x=T x+U x+R x+n x+8 := rfl
  have ho := slot_ok (v x) 0 (s:=r) (x:=Γ.free x) rfl (by omega : Γ.free x ≤ L x)
  have H₁ := add_ok ho ((E x).expand (by omega : B x≤L x)) (by omega : Γ.free x+n x≤L x)
  obtain ⟨w,W,hw',hw''⟩ := D x
  have H₂ := slot_ok w 1 (s:=s) (x:=Γ.free x) rfl (by omega : Γ.free x≤L x)
  have H₃ := slot_ok w 0 (s:=s) (x:=Γ.free x+n x) rfl (by omega : Γ.free x+n x≤L x)
  have S := Cmd.store_ok H₂ (read_ok H₃ hw'' (by omega))
  have W' := Cmd.seq_ok (W.expand (by omega : C x≤L x)) S
  have X' := Cmd.seq_ok ((V x).expand (by omega : A x≤L x)) (Cmd.save_ok H₁ W')
  refine ⟨_,X'.mono (by omega),?_,ite_eq_left rfl⟩
  change Keeps (Γ.free x+n x) (R x) (v x) w at hw'
  intro i hi
  rw [write,ite_eq_right (by omega),hw' _ (by omega),hv x _ (by omega)]

theorem Calc.bind (h : Calc Γ a)
    (next : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      Read Δ (fun y => a (f y)) → Calc Δ (fun y => b (f y))) :
    Calc Γ b := by
  have step {Y : Type} {Δ : Scope Y} {f : Y → X} (p : Link Γ Δ f)
      (v : Y → Mem) (hv : ∀ y i, i < Δ.free y → v y i=Δ.mem y i)
      (hh : ∀ y, v y (Δ.free y)=a (f y)) :
      Calc (Δ.after v (fun _ => 1) (.const 1)) (fun y => b (f y)) := by
    have q := Δ.save v (n:=fun _ => 1) (.const 1) hv
    have A := Read.reg (Γ:=Δ.after v (fun _ => 1) (.const 1)) 0
      (a:=Δ.free) Δ.room (fun _ => rfl)
    exact next (p.trans q) (A.load (fun y => Nat.lt_succ_self _) hh (p.wide h.wide))
  have H : Wide Γ.toFrame b := by
    let v := fun x => write (Γ.mem x) (Γ.free x) (a x)
    exact (step (.refl Γ) v (fun _ _ hi => ite_eq_right hi.ne)
      (fun _ => ite_eq_left rfl)).wide
  exact ⟨H,fun _ _ _ p => (h.run p).follow (.const 1) (.const 1) (p.wide H)
    (fun v hv hv' => (step p v hv hv').build)⟩

end BSV2.RAM.Gen
