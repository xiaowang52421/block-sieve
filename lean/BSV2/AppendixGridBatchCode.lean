import BSV2.AppendixGridBatchRoom

/-! [e,r,L,t,front,rear,mask,map,data,scratch,transpose]. All
pack strides and the exact last-pack width are evaluated by Cmd. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Batch
open Boundary Moves
variable {W : ℕ}
variable {J : Finset (Fin G)} {S : Finset (Address I)} {hs : eligible S Jᶜ}
variable {P : Bank.Plan b} {o₁ o₂ z R : ℕ} {p : Bool} {X Y : Packs I b e r L}

def regs (s : Mem) (e r L t o₁ o₂ v a u z : ℕ) (p : Bool) :=
  frame s [e,r,L,t,o₁,o₂,v,a,u,z,p.toNat]

def args := [reg 2,widthE,reg 5,reg 6,reg 7,reg 8,reg 9,
  op .add (reg 10) (op .mul (reg 0) (reg 1)),reg 11,op .add (reg 11) (reg 1),reg 12]

def strideE := op .mul (reg 0) (Expr.load (reg 4))
def run (driver : Bank.Driver) := Cmd.save strideE
  (.repeatN countE (.call args (Sweep.run driver)))

noncomputable def cost (P : Bank.Plan b) (C : Radix.Letters I) (Q : Pairs I)
    (hs : eligible S Jᶜ) (e r L : ℕ) :=
  17+chunks r L*(39+Sweep.time P C Q hs e)

theorem args_ok [NeZero b] (env : Room P C Q hs B e r L o₁ o₂ a u z R)
    (hp : P.Sound) (s : Mem) (p : Bool) (i : Pack r L)
    (hx : Sweep.Stored C Q hs m o₁ o₂ v a) :
    Args m (push (push (regs s e r L P.base o₁ o₂ v a u z p) (e*total I)) i.val)
      B 36 [e,width r L i.val,P.base,o₁,o₂,v,a,base u e (total I) i.val,z,z+e*total I,p.toNat]
      args := by
  let f := push (push (regs s e r L P.base o₁ o₂ v a u z p) (e*total I)) i.val
  obtain ⟨ht,h₁,h₂,hv,ha,_,hz,hf,_,_,_,hb,hU,_⟩ := (env.sweep i).pointer hp hx
  have h₃ := (Nat.le_mul_of_pos_right i.val env.lanes).trans
    ((begins env.lanes i).le.trans env.count)
  have h₄ := env.row i
  have h₅ := Nat.lt_two_pow_self.le.trans env.space.span
  unfold base at h₄
  have s₀ := Expr.slot_ok m 0 (s:=f) (x:=i.val) rfl h₃
  have s₁ := Expr.slot_ok m 1 (s:=f) (x:=e*total I) rfl hU
  have s₂ := Expr.slot_ok m 2 (s:=f) (x:=e) rfl env.rank
  have s₃ := widthE_ok m i (s:=f) rfl rfl rfl env.lanes env.count h₅
  have s₅ := Expr.slot_ok m 5 (s:=f) (x:=P.base) rfl ht
  have s₆ := Expr.slot_ok m 6 (s:=f) (x:=o₁) rfl h₁
  have s₇ := Expr.slot_ok m 7 (s:=f) (x:=o₂) rfl h₂
  have s₈ := Expr.slot_ok m 8 (s:=f) (x:=v) rfl hv
  have s₉ := Expr.slot_ok m 9 (s:=f) (x:=a) rfl ha
  have s₁₀ := Expr.slot_ok m 10 (s:=f) (x:=u) rfl (show u ≤ B by omega)
  have s₁₁ := Expr.slot_ok m 11 (s:=f) (x:=z) rfl hz
  have s₁₂ := Expr.slot_ok m 12 (s:=f) (x:=p.toNat) rfl
    (show p.toNat ≤ B by cases p <;> simp;omega)
  have hs' := add_ok s₁₀ (mul_ok s₀ s₁ (by omega)) (by omega)
  have hf' := add_ok s₁₁ s₁ hf
  exact .cons s₂ (.cons s₃ (.cons s₅ (.cons s₆ (.cons s₇ (.cons s₈ (.cons s₉
    (.cons hs' (.cons s₁₁ (.cons hf' (.cons s₁₂ .nil))))))))))

end Batch
end BSV2.Appendix.Gen.Emit.Grid
