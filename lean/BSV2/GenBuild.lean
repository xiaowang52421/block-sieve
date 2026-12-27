import BSV2.GenScope

/-! A computed scalar is stored in the first free cell. Every
realization is one fixed Cmd, including its address computations. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Expr
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {a b : X → ℕ} {P : X → Mem → Prop}

def Result (Γ : Scope X) (x : X) (B T : ℕ) (c : Cmd) (P : Mem → Prop) :=
  ∃ w, Cmd.Runs (Γ.mem x) (push (Γ.regs x) (Γ.free x)) B T w c ∧
    Keeps (Γ.free x) T (Γ.mem x) w ∧ P w

def Build (Γ : Scope X) (P : X → Mem → Prop) :=
  ∃ (c : Cmd) (B T : X → ℕ), Wide Γ.toFrame B ∧ Short Γ.toFrame T ∧
    ∀ x, Result Γ x (B x) (T x) c (P x)

theorem Result.mono {B B' T T' : ℕ} {c : Cmd} {x : X} {Q : Mem → Prop}
    (h : Result Γ x B T c Q) (hb : B≤B') (ht : T≤T') : Result Γ x B' T' c Q := by
  obtain ⟨w,W,hw,hq⟩ := h
  exact ⟨w,(W.expand hb).mono ht,hw.subset le_rfl (by omega),hq⟩

theorem Build.uniform (h : Build Γ P) :
    ∃ (c : Cmd) (d : ℕ), ∀ x, Result Γ x (Γ.words x^d) (Γ.control x^d) c (P x) := by
  obtain ⟨c,_,_,⟨i,hi⟩,⟨j,hj⟩,H⟩ := h
  exact ⟨c,max i j,fun x => (H x).mono
    ((hi x).trans (Γ.words.mono x (le_max_left _ _)))
    ((hj x).trans (Γ.control.mono x (le_max_right _ _)))⟩

structure Calc (Γ : Scope X) (a : X → ℕ) : Prop where
  wide : Wide Γ.toFrame a
  run : ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
    Build Δ (fun y w => w (Δ.free y) = a (f y))

namespace Calc

theorem scope (h : Calc Γ a) (p : Link Γ Δ f) : Calc Δ (fun y => a (f y)) :=
  ⟨p.wide h.wide,fun _ _ _ q => h.run (p.trans q)⟩

theorem build (h : Calc Γ a) : Build Γ (fun x w => w (Γ.free x) = a x) := h.run (.refl Γ)

theorem congr (h : Calc Γ a) (e : ∀ x, a x=b x) : Calc Γ b := (funext e : a=b) ▸ h

end Calc

theorem single {m : Mem} {x y : ℕ} : Keeps x 1 m (write m x y) :=
  fun _ hi => ite_eq_right (by omega)

theorem Read.calc (h : Read Γ a) : Calc Γ a := by
  refine ⟨h.wide,?_⟩
  intro Y Δ f p
  obtain ⟨e,B,T,hB,hT,he⟩ := (h (p.trans (Δ.more Δ.free))).realize
  refine ⟨.store (Expr.reg 0) e,fun y => max (Δ.free y) (B y),fun y => 1+(T y+1),
    Δ.room.max hB,(Bound.const 1).add (hT.add (.const 1)),fun y => ?_⟩
  have A := slot_ok (Δ.mem y) 0 (s:=push (Δ.regs y) (Δ.free y)) (x:=Δ.free y) rfl
    (le_max_left _ (B y))
  exact ⟨_,Cmd.store_ok A ((he y).expand (le_max_right _ _)),
    single.subset le_rfl (Nat.add_le_add_left (Nat.le_add_right 1 (T y+1)) _),
    ite_eq_left rfl⟩

theorem Calc.const (i : ℕ) : Calc Γ (fun _ => i) := (Read.const i).calc

end BSV2.RAM.Gen
