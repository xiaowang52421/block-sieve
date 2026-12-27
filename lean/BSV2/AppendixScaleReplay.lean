import BSV2.AppendixScaleArgs

/-! A permutation proof justifies writing each row once, even when
the reversed transformation scatters the outputs out of order. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}


theorem separated (C : X ≃ Fin N) {i j : X} (g : Equiv.Perm X)
    (hij : i≠j) (h U : ℕ) : Apart (h+(C (g i)).val*U) U (h+(C (g j)).val*U) U := by
  have hn : (C (g i)).val≠(C (g j)).val :=
    fun eq => hij (g.injective (C.injective (Fin.ext eq)))
  unfold Apart
  rcases lt_or_gt_of_ne hn with h₁|h₁
  · left
    have := Nat.mul_le_mul_right U (show (C (g i)).val+1≤(C (g j)).val from h₁)
    rw [Nat.succ_mul] at this
    omega
  right
  have := Nat.mul_le_mul_right U (show (C (g j)).val+1≤(C (g i)).val from h₁)
  rw [Nat.succ_mul] at this
  omega

namespace Ready
variable [Fact (1<b)] [NeZero L] (env : Ready b B L l U N a d t p u h)
include env

theorem replay_ok (s : Mem) (rev : Bool) (ht : Tables m a d U W.relation)
    (hc : Deck W C T m t p) (hx : Data C m u A) :
    ∃ v, Cmd.Runs m (regs s L U N a d t p u h rev) B (ticks b N U) v (replay b l) ∧
      Keeps h (area N U) m v ∧ Data C v h (action W T rev A) := by
  let g := regs s L U N a d t p u h rev
  let J (k : ℕ) (v : Mem) := Keeps h (area N U) m v ∧ ∀ i : X, (C i).val<k →
    Vector v (h+(C (dst T rev i)).val*U) (value W T rev A i)
  have init : J 0 m := ⟨Keeps.refl _ _ _,fun _ h => by omega⟩
  have step (k : ℕ) (hk : k<N) (v : Mem) (hv : J k v) :
      ∃ w, Cmd.Runs v (push g k) B (service b U) w (single b l) ∧ J (k+1) w := by
    let i := C.symm ⟨k,hk⟩
    have hi : (C i).val=k := congrArg Fin.val (C.apply_symm_apply _)
    obtain ⟨z,w,hw,hz,hkw,hy⟩ := env.single_ok s rev i
      (ht.transfer hv.1 env.inverse env.front) (hc.transfer hv.1 env.source env.scales)
      (hx.transfer hv.1 (Or.inl env.data))
    rw [hi] at hw
    have hl := row_end h C (dst T rev i) U
    refine ⟨w,hw,hv.1.trans ((hz.subset (by omega) (by unfold area;omega)).trans
      (hkw.subset (by omega) (by unfold area;omega))),?_⟩
    intro j hj
    by_cases he : j=i
    · rw [he]
      exact hy
    have hj' : (C j).val<k := by
      have : (C j).val≠(C i).val := fun h => he (C.injective (Fin.ext h))
      omega
    exact ((hv.2 j hj').transfer hz (Or.inl (row_end _ _ _ _))).transfer hkw
      (separated C _ he h U)
  have hn := slot_ok m 2 (s:=g) (x:=N) rfl env.limits.1
  obtain ⟨v,hv,hk,hy⟩ := Cmd.repeat_const hn J init step
  refine ⟨v,hv.mono (by unfold ticks;omega),hk,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := (dst T rev).surjective j
  rw [action_at]
  exact hy i (C i).isLt

end Ready

end BSV2.Appendix.Product.Machine.Scale
