import BSV2.AppendixGridSweepPass

/-! A single RAM command for both factor orders and both drivers.
The arguments contain no number of hits or variable block data. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}
variable {J : Finset (Fin G)} {S : Finset (Address I)}
namespace Sweep
open Moves
variable {o₁ o₂ : ℕ} {f : ℕ}
variable {hs : eligible S Jᶜ}

def regs (s : Mem) (e L t o₁ o₂ v a u d f : ℕ) (p : Bool) :=
  frame s [e,L,t,o₁,o₂,v,a,u,d,f,p.toNat]

def passes (driver : Bank.Driver) :=
  let code := Grid.active driver
  Cmd.seq (.call [reg 2,reg 3,reg 4,reg 5,reg 9,reg 11,reg 12] code)
    (.seq (.call [reg 1,reg 0,reg 9,reg 10,op .add (op .add (reg 8) (reg 1)) (lit 1),
      op .mul (reg 2) (reg 0)] Moves.gather)
      (.seq (.call [reg 2,reg 3,reg 4,reg 6,reg 10,reg 11,reg 12] code)
        (.call [reg 0,reg 1,reg 10,reg 9,reg 7,reg 8,reg 3,op .mul (reg 2) (reg 1)] Moves.scatter)))

def run (driver : Bank.Driver) := Cmd.save (Expr.load (reg 3))
  (.save (indexE 5 (lit 1)) (passes driver))

noncomputable def time (P : Bank.Plan b) (C : Radix.Letters I) (Q : Pairs I)
    (hs : eligible S Jᶜ) (e : ℕ) :=
  78 + 22*e*S.card + 29*e*total I + charge P (front C Q J) e + charge P (rear C Q hs) e

set_option maxHeartbeats 300000 in
theorem run_ok [NeZero b] (env : Room P C Q hs B e L o₁ o₂ a u d f R)
    (hp : P.Sound) (s : Mem) (p : Bool) (hr : P.ready m)
    (hx : Stored C Q hs m o₁ o₂ v a) (A : PowerVec (ZMod b) E e) (hi : Physical C m u X) :
    ∃ w, Cmd.Runs m (regs s e L P.base o₁ o₂ v a u d f p) B (time P C Q hs e)
        w (run P.driver) ∧
      Frozen u d f e (total I) S.card R m w ∧ P.ready w ∧
      Stored C Q hs w o₁ o₂ v a ∧ Physical C w u (result Q S A p X) := by
  let g := regs s e L P.base o₁ o₂ v a u d f p
  let g₁ := push g (total I)
  let g₂ := push g₁ S.card
  obtain ⟨ht,h₁,h₂,hv,ha,hu,hd,hf,hN,hV,hb,h₃,hU,hD⟩ := env.pointer hp hx
  have h₄ := env.dense
  have h₅ := env.cache
  obtain ⟨m₁,r₁,k₁,t₁,hx₁,x₁⟩ := env.firstPass hp g₂ p hr hx A hi
  obtain ⟨m₂,r₂,k₂,hx₂,x₂⟩ := env.gather g₂ hx₁ x₁
  have t₂ := hp.stable t₁ k₂ (by omega)
  obtain ⟨m₃,r₃,k₃,t₃,hx₃,x₃⟩ := env.secondPass hp g₂ p t₂ hx₂ A x₂
  rw [split_action] at x₃
  have hz : Padded (rear C Q hs) (result Q S A p X) :=
    fun j x hx => zero_off Q S A p X (x,j) hx
  obtain ⟨w,r₄,k₄,hx₄,x₄⟩ := env.restore g₂ hx₃ x₃ hz
  have ho := Expr.slot_ok m 3 (s:=g) (x:=o₁) rfl h₁
  have ho' := Expr.slot_ok m 5 (s:=g₁) (x:=o₂) rfl h₂
  have hN' := Expr.read_ok ho hx.front.full hN
  have hV' := Expr.read_ok (add_ok ho' (lit_ok m g₁ (show 1 ≤ B by omega))
    (by have := env.second;unfold storage at this;omega)) hx.rear.volume hV
  rw [rear_volume] at hV'
  have s₀ (w : Mem) := Expr.slot_ok w 0 (s:=g₂) (x:=S.card) rfl hV
  have s₁ (w : Mem) := Expr.slot_ok w 1 (s:=g₂) (x:=total I) rfl hN
  have s₂ (w : Mem) := Expr.slot_ok w 2 (s:=g₂) (x:=e) rfl env.rank
  have s₃ (w : Mem) := Expr.slot_ok w 3 (s:=g₂) (x:=L) rfl
    (Nat.lt_two_pow_self.le.trans env.space.span)
  have s₄ (w : Mem) := Expr.slot_ok w 4 (s:=g₂) (x:=P.base) rfl ht
  have s₅ := Expr.slot_ok m 5 (s:=g₂) (x:=o₁) rfl h₁
  have s₆ := Expr.slot_ok m₂ 6 (s:=g₂) (x:=o₂) rfl h₂
  have s₇ := Expr.slot_ok m₃ 7 (s:=g₂) (x:=v) rfl hv
  have s₈ (w : Mem) := Expr.slot_ok w 8 (s:=g₂) (x:=a) rfl ha
  have s₉ (w : Mem) := Expr.slot_ok w 9 (s:=g₂) (x:=u) rfl hu
  have s₁₀ (w : Mem) := Expr.slot_ok w 10 (s:=g₂) (x:=d) rfl hd
  have s₁₁ (w : Mem) := Expr.slot_ok w 11 (s:=g₂) (x:=f) rfl hf
  have s₁₂ (w : Mem) := Expr.slot_ok w 12 (s:=g₂) (x:=p.toNat) rfl
    (show p.toNat ≤ B by cases p <;> simp;omega)
  unfold inverseAt at hb
  have haddr := add_ok (add_ok (s₈ m₁) (s₁ m₁) (by omega))
    (lit_ok _ _ (show 1 ≤ B by omega)) hb
  have sz := mul_ok (s₂ m₁) (s₀ m₁) hD
  have sz' := mul_ok (s₂ m₃) (s₁ m₃) hU
  have a₁ := Cmd.call_ok (.cons (s₂ m) (.cons (s₃ m) (.cons (s₄ m) (.cons s₅
    (.cons (s₉ m) (.cons (s₁₁ m) (.cons (s₁₂ m) .nil))))))) r₁
  have a₂ := Cmd.call_ok (.cons (s₁ m₁) (.cons (s₀ m₁) (.cons (s₉ m₁) (.cons (s₁₀ m₁)
    (.cons haddr (.cons sz .nil)))))) r₂
  have a₃ := Cmd.call_ok (.cons (s₂ m₂) (.cons (s₃ m₂) (.cons (s₄ m₂) (.cons s₆
    (.cons (s₁₀ m₂) (.cons (s₁₁ m₂) (.cons (s₁₂ m₂) .nil))))))) r₃
  have a₄ := Cmd.call_ok (.cons (s₀ m₃) (.cons (s₁ m₃) (.cons (s₁₀ m₃) (.cons (s₉ m₃)
    (.cons s₇ (.cons (s₈ m₃) (.cons (s₃ m₃) (.cons sz' .nil)))))))) r₄
  have hrun := Cmd.save_ok hN' (Cmd.save_ok hV'
    (Cmd.seq_ok a₁ (Cmd.seq_ok a₂ (Cmd.seq_ok a₃ a₄))))
  refine ⟨w,hrun.mono ?_,frozen_join (card_le_univ _) k₁ k₂ k₃ k₄,
    hp.stable t₃ k₄ h₅,hx₄,x₄⟩
  unfold time gatherTime scatterTime
  omega

end Sweep
end BSV2.Appendix.Gen.Emit.Grid
