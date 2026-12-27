import BSV2.GenTickButterfly

/-! An input-dependent power-of-radix DFT with a uniform random
access generator for all forty times k clock positions. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable [Fact (1<b)] {z : ∀ x, AdjoinRoot (Q x)} {l : ℕ} {k : A → ℕ}

theorem radix_size (hl : 0<l) (sn : Short Γ.toFrame n) (h : ∀ x, n x=l^k x)
    (ci : Calc Γ m) (si : Short Γ.toFrame m) (hi : ∀ x, m x ≤ k x) :
    Calc Γ (fun x => l^m x) ∧ Short Γ.toFrame (fun x => l^m x) := by
  have s : Short Γ.toFrame (fun x => l^m x) :=
    sn.mono fun x => (Nat.pow_le_pow_right hl (hi x)).trans_eq (h x).symm
  exact ⟨(Calc.const l).exp (fun _ => hl) ci si (s.larger Γ.le),s⟩

theorem Tape.power (e : UnitOps E) (hl : l=2 ∨ l=3) (hz : Elt E z)
    (cn : Calc Γ n) (sn : Short Γ.toFrame n) (ck : Calc Γ k)
    (h : ∀ x, n x=l^k x) (hu : ∀ x, z x^n x=1) :
    Tape (Book.fin cn sn) E (fun x => 40*k x) (fun x => dft (n x) (z x)) := by
  let t := Request.into Γ k
  let F (u : Request k) := Radix.step (Radix.factor (h u.1) u.2) (z u.1)
  let G (x : A) := Radix.cut (h x) (z x)
  have pos : 0<l := by omega
  have sk : Short Γ.toFrame k :=
    sn.mono fun x => (Nat.lt_pow_self (n:=k x) (by omega : 1<l)).le.trans_eq (h x).symm
  have si : Short (Request.env Γ k).toFrame Request.slot :=
    (t.short sk).mono fun y => y.2.isLt.le
  have ci := Request.index ck.wide
  obtain ⟨cm,sm⟩ := radix_size pos (t.short sn) (fun u => h u.1) ci si
    (fun u => u.2.isLt.le)
  obtain ⟨cr,sr⟩ := radix_size pos (t.short sn) (fun u => h u.1)
    ((ck.scope t).sub (ci.add (.const 1))) ((t.short sk).mono fun _ => Nat.sub_le ..)
    (fun _ => Nat.sub_le ..)
  have hf : Tape ((Book.fin cn sn).scope t) (E.scope t) (fun _ => 40) F :=
    radixStep (e.scope t) hl (hz.scope t) cm sm (fun _ => Nat.pow_pos pos) cr sr
      (cn:=cn.scope t) (sn:=t.short sn) (fun u => Radix.factor (h u.1) u.2)
  have v := cycles (T:=G) (m:=fun _ => 40) (D:=Book.fin cn sn) (E:=E) (step:=F)
    (.const 40) (fun _ => by decide) hf (fun x => Radix.cut_zero (h x) (z x))
    (fun x => Radix.cut_next (h x) (z x) pos (hu x))
  exact (v.duration (m:=fun x => 40*k x) (fun _ => Nat.mul_comm ..)).congr
    fun x a i => congrFun (congrFun (Radix.cut_all (h x) (z x)) a) i

end BSV2.RAM.Gen
