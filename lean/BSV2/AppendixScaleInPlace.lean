import BSV2.AppendixScaleReplay

/-! Exact two-interval frame and amortized per-row bound of a
reusable in-place monomial pass. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}


def run (b l : ℕ) := Cmd.seq (replay b l)
  (.call [op .mul (reg 2) (reg 1),reg 8,reg 7] copyCode)
def time (b N U : ℕ) := ticks b N U+11+N*U*11
def factor (b U : ℕ) := (82+constCoeff b)*(ShortCost.bits U)^32

theorem time_bound (b N : ℕ) (hu : 0<U) :
    time b N U ≤ 14+N*(factor b U*U) := by
  have h₁ := Nat.le_mul_of_pos_right U (Nat.pow_pos (n:=32) (bits_pos U))
  have h₂ : service b U+3+U*11≤factor b U*U := by
    unfold service factor
    nlinarith only [hu,h₁,const_bound b hu]
  unfold time ticks
  nlinarith only [Nat.mul_le_mul_left N h₂]

theorem area_bound (N U : ℕ) : area N U ≤ N*U+43*U^2 := by
  unfold area constSize extSize
  have := Nat.le_self_pow (show 2≠0 by decide) U
  omega

namespace Ready
variable [Fact (1<b)] [NeZero L] (env : Ready b B L l U N a d t p u h)
include env

theorem run_ok (s : Mem) (rev : Bool) (ht : Tables m a d U W.relation)
    (hc : Deck W C T m t p) (hx : Data C m u A) :
    ∃ v w, Cmd.Runs m (regs s L U N a d t p u h rev) B (time b N U) w (run b l) ∧
      Keeps h (area N U) m v ∧ Keeps u (N*U) v w ∧ Data C w u (action W T rev A) := by
  let g := regs s L U N a d t p u h rev
  obtain ⟨hn,hu,_,hh⟩ := env.limits
  have hx' := env.data
  obtain ⟨v,hv,hk,hy⟩ := env.replay_ok s rev ht hc hx
  have c₁ := slot_ok v 1 (s:=g) (x:=U) rfl hu
  have c₂ := slot_ok v 2 (s:=g) (x:=N) rfl hn
  have c₇ := slot_ok v 7 (s:=g) (x:=u) rfl (show u≤B by omega)
  have c₈ := slot_ok v 8 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hd := mul_ok c₂ c₁ (by omega)
  obtain ⟨w,hw,kw,hz⟩ := copy_ok (h:=u) g env.fit.space (by omega) (by omega)
    (Or.inr hx') hy.linear
  have r := Cmd.call_ok (.cons hd (.cons c₈ (.cons c₇ .nil))) hw
  exact ⟨v,w,(Cmd.seq_ok hv r).mono (by unfold time;omega),hk,kw,Data.unlinear hz⟩

theorem run_bound [Fintype X] [DecidableEq X] (s : Mem) (rev : Bool)
    (ht : Tables m a d U W.relation) (hc : Deck W C T m t p) (hx : Data C m u A) :
    ∃ v w, Cmd.Runs m (regs s L U N a d t p u h rev) B
        (14+N*(factor b U*U)) w (run b l) ∧
      Keeps h (area N U) m v ∧ Keeps u (N*U) v w ∧
      Data C w u (fun i r => (matrix W T rev).mulVec (fun a => A a r) i) := by
  obtain ⟨v,w,hw,hk,kw,hy⟩ := env.run_ok s rev ht hc hx
  have hu := env.fit.order
  refine ⟨v,w,hw.mono (time_bound _ _ (by omega)),hk,kw,?_⟩
  have he : action W T rev A=(fun i r => (matrix W T rev).mulVec (fun a => A a r) i) :=
    funext (fun i => funext (fun r => action_eq W T rev A r i))
  rwa [←he]

end Ready

end BSV2.Appendix.Product.Machine.Scale
