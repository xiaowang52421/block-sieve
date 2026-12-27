import BSV2.AppendixScaleGroups

/-! Full-group caller for powered and transposed monomial passes. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}

open BSV2.Appendix.Gen.Emit
variable {D F₁ : Fin k → X × Fin U → V b L} {e : Expr} {body : Cmd}


def manyRegs (s : Mem) (L U N a d t p u h : ℕ) (rev : Bool) (k : ℕ) :=
  frame s [L,U,N,a,d,t,p,u,h,rev.toNat,k]
def groupBase := op .add (reg 8) (op .mul (reg 0) (op .mul (reg 3) (reg 2)))
def groupArgs := [reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,groupBase,reg 9,reg 10]
def many (b l : ℕ) := Cmd.repeatN (reg 10) (.call groupArgs (run b l))
def manyTime (b N U k : ℕ) := 3+k*(29+time b N U)

structure Uniform (b B L l U N a d t p u h k : ℕ) : Prop where
  fit : Fit b L B l (2*U)
  inverse : a+U≤u
  front : d+U≤u
  source : t+N≤u
  scales : p+N*U≤u
  data : u+k*(N*U)≤h
  total : h+area N U≤B
  count : k≤B

namespace Uniform
variable (env : Uniform b B L l U N a d t p u h k)
include env

theorem group (i : Fin k) : Ready b B L l U N a d t p (u+i.val*(N*U)) h := by
  have hu : u≤h := (Nat.le_add_right ..).trans env.data
  exact ⟨env.fit,env.inverse.trans hu,env.front.trans hu,env.source.trans hu,
    env.scales.trans hu,(next_le u _ i).trans env.data,by
      rw [Nat.add_assoc];exact env.total⟩

theorem arguments [NeZero b] (s m : Mem) (rev : Bool) (i : Fin k) :
    Args m (push (manyRegs s L U N a d t p u h rev k) i.val) B 26
      [L,U,N,a,d,t,p,u+i.val*(N*U),h,rev.toNat] groupArgs := by
  let g := push (manyRegs s L U N a d t p u h rev k) i.val
  obtain ⟨hn,hu,_,hh⟩ := (env.group i).limits
  have ha := env.inverse
  have hd := env.front
  have ht := env.source
  have hp := env.scales
  have hx := (env.group i).data
  have hk := env.count
  have hc := slot_ok m 0 (s:=g) (x:=i.val) rfl (show i.val≤B by omega)
  have c₂ := slot_ok m 2 (s:=g) (x:=U) rfl hu
  have c₃ := slot_ok m 3 (s:=g) (x:=N) rfl hn
  have c₈ := slot_ok m 8 (s:=g) (x:=u) rfl (show u≤B by omega)
  have hbase := add_ok c₈ (mul_ok hc (mul_ok c₃ c₂ (by omega)) (by omega)) (by omega)
  have hb := env.fit.arithmetic
  have hr := slot_ok m 10 (s:=g) (x:=rev.toNat) rfl
    (show rev.toNat≤B by cases rev <;> simp;omega)
  exact .cons (slot_ok m 1 rfl env.fit.space.lanes) (.cons c₂ (.cons c₃
    (.cons (slot_ok m 4 (x:=a) rfl (by omega)) (.cons (slot_ok m 5 (x:=d) rfl (by omega))
      (.cons (slot_ok m 6 (x:=t) rfl (by omega)) (.cons (slot_ok m 7 (x:=p) rfl (by omega))
        (.cons hbase (.cons (slot_ok m 9 (x:=h) rfl (by omega)) (.cons hr .nil)))))))))

theorem many_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool)
    (ht : Tables m a d U W.relation) (hc : Deck W C T m t p) (hx : Groups C m u D) :
    ∃ v, Cmd.Runs m (manyRegs s L U N a d t p u h rev k) B (manyTime b N U k)
        v (many b l) ∧ Bank.Protect h (area N U) u (k*(N*U)) m v ∧
      Groups C v u (fun i => action W T rev (D i)) := by
  let g := manyRegs s L U N a d t p u h rev k
  have hn := slot_ok m 10 (s:=g) (x:=k) rfl env.count
  unfold manyTime many
  rw [show 3+k*(29+time b N U)=1+(2+k*(26+time b N U+3)) by ring]
  refine batch (n:=26+time b N U) hn hx env.data ?_
  intro i v hv hi
  have htv : Tables v a d U W.relation := by
    have ha := env.inverse
    have hd := env.front
    exact ⟨ht.degree,fun j => (hv _ (by omega)).trans (ht.front j),
      fun j => (hv _ (by omega)).trans (ht.inverse j)⟩
  have hcv : Deck W C T v t p := by
    have hp := env.scales
    have ht := env.source
    exact ⟨fun j => (hv _ (by omega)).trans (hc.source j),fun j q =>
      (hv _ (by have := row_end p C j U;omega)).trans (hc.coeff j q)⟩
  obtain ⟨z,w,hw,kv,kw,hy⟩ := (env.group i).run_ok (push g i.val) rev htv hcv hi
  exact ⟨w,Cmd.call_ok (env.arguments s v rev i) hw,
    fun j hj hj' => (kw j hj').trans (kv j hj),hy⟩

end Uniform

theorem many_bound (b N k : ℕ) (hu : 0<U) :
    manyTime b N U k ≤ 3+k*(43+N*(factor b U*U)) := by
  unfold manyTime
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := time_bound b N hu;omega)) _

end BSV2.Appendix.Product.Machine.Scale
