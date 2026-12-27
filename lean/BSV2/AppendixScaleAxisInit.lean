import BSV2.AppendixScaleAxisCode

/-! Initialization of the mixed-radix walk and its packed product. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l N n k a d p t u h r q w j i F G c g f o R : ℕ}
  {m s v z : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)} {x : Address I}

namespace Setup
variable (env : Setup b B l U G F (total I) c h)
include env


theorem initial [Fact (1<b)] (s m : Mem) (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (M : ∀ i, Mono (I i) E) (J : Finset (Fin G)) (x : Address I) (r u q g a d : ℕ) :
    ∃ v, Cmd.Runs m (workRegs s U G F r u q g a d h (Radix.code C x).val)
        B (startTime U) v init ∧ Keeps h (room U) m v ∧ State W C M J x v h 0 := by
  let z := workRegs s U G F r u q g a d h (Radix.code C x).val
  obtain ⟨_,hh,_,hu,hb⟩ := env.limits
  let v := write m h 0
  let w := write v (h+1) 1
  have c₉ := slot_ok m 9 (s:=z) (x:=h) rfl (show h≤B by omega)
  have v₉ := slot_ok v 9 (s:=z) (x:=h) rfl (show h≤B by omega)
  have w₀ := slot_ok w 0 (s:=z) (x:=U) rfl (show U≤B by omega)
  have w₉ := slot_ok w 9 (s:=z) (x:=h) rfl (show h≤B by omega)
  have c := lit_ok v z (show 1≤B by omega)
  have r₁ := Cmd.store_ok c₉ (lit_ok m z (Nat.zero_le B))
  have r₂ := Cmd.store_ok (add_ok v₉ c (by omega)) c
  obtain ⟨y,hy,hk,hr⟩ := identity_ok W hu z w (show h+2+U≤B by omega) hb
  have h₂ := add_ok w₉ (lit_ok w z hb) (by omega)
  have r₃ := Cmd.call_ok (.cons w₀ (.cons h₂ .nil)) hy
  refine ⟨y,(Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃)).mono (by unfold startTime;omega),?_,
    ⟨?_,?_,?_⟩⟩
  · intro j hj
    unfold room at hj
    rw [hk _ (by omega)]
    simp [w,v,write,show j≠h+1 by omega,show j≠h by omega]
  · rw [hk _ (Or.inl (by omega))]
    simp [w,v,write,sourcePart,prefix_zero]
  · rw [hk _ (Or.inl (by omega))]
    simp [w,write,base,prefix_zero]
  · simpa only [multiplier,prefix_zero,prod_empty] using hr

theorem basic (s : Mem) (i : Fin G) (x : Address I)
    (hd : Input W C M J m r F u q g a d c) :
    let z := loopRegs s U G F r u q g a d h (Radix.code C x).val i.val
    Runs m z B 1 h (reg 10) ∧ Runs m z B 3 (h+1) strideAddr ∧
      Runs m z B 4 (Radix.sizes I i) width ∧ Runs m z B 4 (m (g+i.val)) active := by
  let z := loopRegs s U G F r u q g a d h (Radix.code C x).val i.val
  obtain ⟨hc,hh,_,_,hb⟩ := env.limits
  have hr := hd.rows.sizes.room
  have hm := hd.mask.room
  have c₀ := slot_ok m 0 (s:=z) (x:=i.val) rfl (show i.val≤B by omega)
  have c₄ := slot_ok m 4 (s:=z) (x:=r) rfl (show r≤B by omega)
  have c₇ := slot_ok m 7 (s:=z) (x:=g) rfl (show g≤B by omega)
  have c₁₀ := slot_ok m 10 (s:=z) (x:=h) rfl (show h≤B by omega)
  exact ⟨c₁₀,add_ok c₁₀ (lit_ok m z (by omega)) (by omega),
    read_ok (add_ok c₄ c₀ (by omega)) (hd.rows.sizes.reads i)
      ((hd.rows.sizes.bound i).trans env.stride),
    read_ok (add_ok c₇ c₀ (by omega)) rfl ((hd.mask.bound i).trans (by omega))⟩

end Setup

end BSV2.Appendix.Product.Machine.Scale.Axis
