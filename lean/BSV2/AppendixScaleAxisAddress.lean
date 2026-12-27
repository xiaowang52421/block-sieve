import BSV2.AppendixScaleAxisInit

/-! Decode the current mixed-radix letter and address its raw factor.
All arithmetic is bounded by the size of the physical tables. -/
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


theorem read_stride (s : Mem) (i : Fin G) (x : Address I)
    (hi : Input W C M J m r F u q g a d c) (hs : m (h+1)=base I i.val) :
    Runs m (loopRegs s U G F r u q g a d h (Radix.code C x).val i.val)
      B 4 (base I i.val) Axis.stride := by
  have hN := Nat.zero_lt_of_lt (Radix.code C x).isLt
  obtain ⟨_,h₁,h₂⟩ := positions hN i
  have hh := (env.basic s i x hi).2.1
  exact read_ok hh hs (((Nat.le_mul_of_pos_right _ h₂).trans h₁).trans env.size)

theorem read_letter (s : Mem) (i : Fin G) (x : Address I)
    (hi : Input W C M J m r F u q g a d c) (hs : m (h+1)=base I i.val) :
    let z := loopRegs s U G F r u q g a d h (Radix.code C x).val i.val
    Runs m z B 11 (C i (x i)).val digit ∧ Runs m z B 15 (slot C F i (x i)) letter := by
  let z := loopRegs s U G F r u q g a d h (Radix.code C x).val i.val
  have hN := Nat.zero_lt_of_lt (Radix.code C x).isLt
  obtain ⟨h₁,_,h₂⟩ := positions hN i
  have h₃ := env.read_stride s i x hi hs
  have h₄ := (env.basic s i x hi).2.2.1
  have h₅ := slot_ok m 11 (s:=z) (x:=(Radix.code C x).val) rfl
    ((Radix.code C x).isLt.le.trans env.size)
  have hv := mod_ok (div_ok h₅ h₃ h₁) h₄ h₂
  have he : (Radix.code C x).val / base I i.val % Radix.sizes I i=(C i (x i)).val := by
    rw [base_eq]
    exact Radix.code_digit C x i
  rw [he] at hv
  have hc := env.before
  have hh := env.limits.2.2.1
  have hr := hi.rows.sources
  have hq := hi.rows.slot_lt i (x i)
  unfold slot at hq
  have c₀ := slot_ok m 0 (s:=z) (x:=i.val) rfl (i.isLt.le.trans env.arity)
  have c₃ := slot_ok m 3 (s:=z) (x:=F) rfl env.stride
  exact ⟨hv,add_ok (mul_ok c₀ c₃ (by omega)) hv (by omega)⟩

theorem read_src (s : Mem) (i : Fin G) (x : Address I)
    (hi : Input W C M J m r F u q g a d c) (hs : m (h+1)=base I i.val) :
    Runs m (loopRegs s U G F r u q g a d h (Radix.code C x).val i.val)
      B 23 (C i (shifted M J x i)).val actual := by
  let z := loopRegs s U G F r u q g a d h (Radix.code C x).val i.val
  obtain ⟨h₁,h₂⟩ := env.read_letter s i x hi hs
  have h₃ := (env.basic s i x hi).2.2.2
  by_cases ht : i∈J
  · have hc := env.before
    have hh := env.limits.2.2.1
    have hr := hi.rows.sources
    have hq := hi.rows.slot_lt i (x i)
    have c₅ := slot_ok m 5 (s:=z) (x:=u) rfl (show u≤B by omega)
    have hv := read_ok (add_ok c₅ h₂ (by omega)) (hi.rows.letter i (x i))
      (((C i _).isLt.le.trans (hi.rows.sizes.bound i)).trans env.stride)
    rw [shifted_on M x ht]
    exact yes_ok h₃ ((hi.mask.set i).mpr ht) hv _
  have hz := of_not_not (mt (hi.mask.set i).mp ht)
  rw [hz] at h₃
  rw [shifted_off M x ht]
  exact (no_ok h₃ _ h₁).mono (by decide)

end Setup

end BSV2.Appendix.Product.Machine.Scale.Axis
