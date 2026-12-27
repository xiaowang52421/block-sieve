import BSV2.GenBuild
import BSV2.AppendixTask

/-! Compute a scalar at a caller-chosen address, retain it in a register, and
    run the continuation with the original free boundary. -/
namespace BSV2.Appendix.Gen.Emit
open RAM RAM.Gen
variable {X : Type} {Γ : Scope X} {a t R : X → ℕ} {P : X → Mem → Prop}

theorem Task.withCalc (ca : RAM.Gen.Calc Γ a) (ht : Read Γ t)
    (hle : ∀ x, Γ.free x ≤ t x) (hr : ∀ x, 1 ≤ R x)
    (next : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      Read Δ (a ∘ f) → Read Δ (t ∘ f) → (∀ y, Δ.free y ≤ t (f y)) →
      (∀ y i, i < t (f y) → Δ.mem y i = Γ.mem (f y) i) →
      Task Δ.toFrame (R ∘ f) (fun y w => P (f y) w)) :
    Task Γ.toFrame R P := by
  let G : Scope X := {Γ with free := t, room := ht.wide}
  have p₀ : Link Γ G id :=
    ⟨Live.refl _,hle,fun _ _ _ => rfl⟩
  obtain ⟨e,n,he⟩ := ht.query.uniform
  obtain ⟨c,g,hc⟩ := (ca.scope p₀).build.uniform
  change ∀ x, ∃ w, Cmd.Runs (Γ.mem x) (push (Γ.regs x) (t x))
    (Γ.words x^g) (Γ.control x^g) w c ∧
    Keeps (t x) (Γ.control x^g) (Γ.mem x) w ∧ w (t x)=a x at hc
  choose v hv hk ha using hc
  have hp : ∀ x i, i < t x → v x i = Γ.mem x i :=
    fun x i hi => hk x i (Or.inl hi)
  let D : Scope X := { (Γ.push t).push a with mem := v }
  have p : Link Γ D id :=
    ⟨⟨fun _ => rfl,fun _ => rfl,((Γ.more t).trans ((Γ.push t).more a)).slots⟩,
      fun _ => le_rfl,fun x i hi => hp x i (hi.trans_le (hle x))⟩
  have haD : Read D a := Read.reg 0 (p.wide ca.wide) (fun _ => rfl)
  have htD : Read D t := ht.scope p
  obtain ⟨d,j,hd⟩ := (next p haD htD hle hp).uniform
  let W x := max (Γ.words x^n) (max (Γ.words x^g)
    (max (Γ.words x^j) (max (t x) (a x))))
  let T x := Γ.control x^n + Γ.control x^g + R x*Γ.control x^j + 4
  have hw : Wide Γ.toFrame W :=
    (Γ.words.bound n).max ((Γ.words.bound g).max
      ((Γ.words.bound j).max (ht.wide.max ca.wide)))
  have hT : Budget Γ.toFrame R T :=
    (((Budget.short (Γ.control.bound n) hr).add
      (Budget.short (Γ.control.bound g) hr)).add
      ((Budget.identity Γ.toFrame R).mul (Γ.control.bound j))).add
        (Budget.short (.const 4) hr)
  refine ⟨.save e (.seq c (.save (.load (.reg 0)) d)),W,T,hw,hT,fun x => ?_⟩
  obtain ⟨w,hww,hwP⟩ := hd x
  have hn : Γ.words x^n ≤ W x := le_max_left ..
  have hg : Γ.words x^g ≤ W x := (le_max_left ..).trans (le_max_right ..)
  have hj : Γ.words x^j ≤ W x :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have htx : t x ≤ W x :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hax : a x ≤ W x :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hread := Expr.read_ok
    (Expr.slot_ok (v x) 0 (s:=push (Γ.regs x) (t x)) rfl htx) (ha x) hax
  have hrun := Cmd.save_ok (raisePeak (he x) hn)
    (Cmd.seq_ok (raisePeak (hv x) hg)
      (Cmd.save_ok hread (raisePeak hww hj)))
  exact ⟨w,hrun.mono (by
    dsimp only [T,Function.comp_apply,id_eq]
    rw [show D.control = Γ.control from rfl]
    omega),hwP⟩

end BSV2.Appendix.Gen.Emit
