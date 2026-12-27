import BSV2.AppendixScaleAxisDeck

/-! Publish one reusable deck, then apply it to every full group.
Its construction is charged once and has an explicit time bound. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open ShortCost (bits_pos)
variable {b B L U l a d u h r q F G c g t p o z k : ℕ} {m : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)}
  {D : Fin k → Address I × Fin U → V b L}

def buildRate (b : ℕ) := 150+10*b+constCoeff b

theorem build_bound (b G N : ℕ) (hu : 0<U) :
    buildTime b G U N ≤ 3+N*((G+1)*(buildRate b*U*(ShortCost.bits U)^32)) := by
  let v := U*(ShortCost.bits U)^32
  have hv : U≤v := Nat.le_mul_of_pos_right _ (Nat.pow_pos (bits_pos U))
  have hv₁ := Nat.mul_le_mul_left (10*b) hv
  have hc : constTime b U≤constCoeff b*v := by
    simpa only [v,mul_assoc] using const_bound b hu
  have h₁ : 66+U*(33+10*b)≤buildRate b*v := by
    unfold buildRate
    nlinarith only [hu,hv,hv₁,Nat.zero_le (constCoeff b*v)]
  have h₂ : 134+11*U+constTime b U≤buildRate b*v := by
    unfold buildRate
    nlinarith only [hu,hv,hc,Nat.zero_le (10*b*v)]
  have hh := Nat.mul_le_mul_left G h₂
  have hper : publishTime b G U+3≤(G+1)*(buildRate b*v) := by
    unfold publishTime processTime startTime stepTime updateTime unrollTime unpackTime
    nlinarith only [h₁,hh]
  unfold buildTime
  simpa only [v,mul_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_left N hper) 3

def cycleRegs (s : Mem) (U G F r u q g a d t p h N L o z : ℕ) (rev : Bool) (k : ℕ) :=
  frame s [U,G,F,r,u,q,g,a,d,t,p,h,N,L,o,z,rev.toNat,k]
def buildArgs : List Expr := (List.range 13).map reg
def manyArgs := [reg 13,reg 0,reg 12,reg 7,reg 8,reg 9,reg 10,reg 14,reg 15,reg 16,reg 17]
def cycle (b l : ℕ) := Cmd.seq (.call buildArgs (build b l)) (.call manyArgs (many b l))

structure CycleRoom (b B L l U G F N c a d t p h o z k : ℕ) : Prop where
  install : DeckRoom b B l U G F N c t p h
  installed : h+room U≤o
  replay : Uniform b B L l U N a d t p o z k

namespace CycleRoom
variable (env : CycleRoom b B L l U G F (total I) c a d t p h o z k)
include env

theorem cycle_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool)
    (hi : Input W C M J m r F u q g a d c) (hx : Groups (Radix.code C) m o D) :
    ∃ v w, Cmd.Runs m (cycleRegs s U G F r u q g a d t p h (total I) L o z rev k)
        B (48+buildTime b G U (total I)+manyTime b (total I) U k) w (cycle b l) ∧
      Keeps t (h+room U-t) m v ∧ Bank.Protect z (area (total I) U) o (k*(total I*U)) v w ∧
      Deck W (Radix.code C) (Mono.parallel (Mono.mask M J)) w t p ∧
      Groups (Radix.code C) w o (fun j => action W (Mono.parallel (Mono.mask M J)) rev (D j)) := by
  let f := cycleRegs s U G F r u q g a d t p h (total I) L o z rev k
  obtain ⟨_,hh,_,_,hb⟩ := env.install.work.limits
  have hct := env.install.before
  have ht := env.install.sources
  have hp := env.install.coeffs
  have hi' := env.installed
  have hu := env.replay.data
  have hz := env.replay.total
  have ha := hi.inverse
  have hd := hi.front
  have hr := hi.rows.sizes.room
  have hus := hi.rows.sources
  have hq := hi.rows.factors
  have hg := hi.mask.room
  have hLabs := env.replay.fit.space.lanes
  have h₀ := slot_ok m 0 (s:=f) (x:=U) rfl (show U≤B by omega)
  have h₁ := slot_ok m 1 (s:=f) (x:=G) rfl env.install.work.arity
  have h₂ := slot_ok m 2 (s:=f) (x:=F) rfl env.install.work.stride
  have h₁₂ := slot_ok m 12 (s:=f) (x:=total I) rfl env.install.work.size
  have args : Args m f B 26 [U,G,F,r,u,q,g,a,d,t,p,h,total I] buildArgs :=
    .cons h₀ (.cons h₁ (.cons h₂ (.cons (slot_ok m 3 (x:=r) rfl (by omega))
      (.cons (slot_ok m 4 (x:=u) rfl (by omega)) (.cons (slot_ok m 5 (x:=q) rfl (by omega))
        (.cons (slot_ok m 6 (x:=g) rfl (by omega)) (.cons (slot_ok m 7 (x:=a) rfl (by omega))
          (.cons (slot_ok m 8 (x:=d) rfl (by omega)) (.cons (slot_ok m 9 (x:=t) rfl (by omega))
            (.cons (slot_ok m 10 (x:=p) rfl (by omega)) (.cons (slot_ok m 11 (x:=h) rfl (by omega))
              (.cons h₁₂ .nil))))))))))))
  obtain ⟨v,hv,hvk,hdeck⟩ := env.install.build_ok f hi
  have htv := hi.tables.transfer hvk (by omega) (by omega)
  have hxv := hx.retain (fun j hj _ => hvk _ (Or.inr (by omega)))
  obtain ⟨w,hw,hwk,hy⟩ := env.replay.many_ok f rev htv hdeck hxv
  have hrev : rev.toNat≤B := by
    cases rev
    · exact Nat.zero_le _
    · exact (show 1≤2 by decide).trans hb
  have argm : Args v f B 22 [L,U,total I,a,d,t,p,o,z,rev.toNat,k] manyArgs :=
    .cons (slot_ok v 13 rfl hLabs)
      (.cons (slot_ok v 0 rfl (result_le h₀)) (.cons (slot_ok v 12 rfl env.install.work.size)
        (.cons (slot_ok v 7 (x:=a) rfl (by omega)) (.cons (slot_ok v 8 (x:=d) rfl (by omega))
          (.cons (slot_ok v 9 (x:=t) rfl (by omega)) (.cons (slot_ok v 10 (x:=p) rfl (by omega))
            (.cons (slot_ok v 14 (x:=o) rfl (by omega)) (.cons (slot_ok v 15 (x:=z) rfl (by omega))
              (.cons (slot_ok v 16 rfl hrev) (.cons (slot_ok v 17 rfl env.replay.count) .nil))))))))))
  refine ⟨v,w,(Cmd.seq_ok (Cmd.call_ok args hv) (Cmd.call_ok argm hw)).mono (by omega),hvk,hwk,?_,hy⟩
  constructor
  · intro x
    have hx : (Radix.code C x).val<total I := (Radix.code C x).isLt
    exact (hwk _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hdeck.source x)
  · intro x j
    have hrow := (row_end p (Radix.code C) x U).trans hp
    exact (hwk _ (Or.inl (by have := j.isLt;omega)) (Or.inl (by have := j.isLt;omega))).trans
      (hdeck.coeff x j)

end CycleRoom
end BSV2.Appendix.Product.Machine.Scale.Axis
