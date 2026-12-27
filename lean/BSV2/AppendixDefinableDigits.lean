import BSV2.AppendixDefinableLogic

/-! Natural pairing, indexed tables and fixed finite functions. The
variable-length word convention is little-endian, as in funCode. -/
namespace BSV2.Appendix.Gen
open RAM Finset
variable {X Y I : Type} {s : X → Mem} {a b i k : X → ℕ} {n m : ℕ}

def nth (m z i : ℕ) := z / m^i % m

theorem nth_function (f : Fin n → Fin m) (i : Fin n) :
    nth m (finFunctionFinEquiv f).val i.val = (f i).val := by
  rw [nth,← finFunctionFinEquiv_symm_apply_val,Equiv.symm_apply_apply]

theorem nth_code {A B : Type} (x : A ≃ Fin n) (y : B ≃ Fin m) (f : A → B) (a : A) :
    nth m (funCode x y f).val (x a).val = (y (f a)).val := by
  unfold funCode
  rw [Equiv.trans_apply,nth_function]
  simp [Equiv.arrowCongr_apply]

namespace Can

theorem nth (hb : Can s b) (ha : Can s a) (hi : Can s i) :
    Can s (fun x => Gen.nth (b x) (a x) (i x)) :=
  (ha.div (hb.pow hi)).mod hb

theorem pair (ha : Can s a) (hb : Can s b) :
    Can s (fun x => Nat.pair (a x) (b x)) :=
  (ha.less hb).choose ((hb.mul hb).add ha) (((ha.mul ha).add ha).add hb)

theorem sqrt (ha : Can s a) : Can s (fun x => (a x).sqrt) := by
  refine (ha.fold (fun x i => min i (a x).sqrt) ((const 0).congr (by simp)) ?_).congr
    (fun _ => min_eq_right (Nat.sqrt_le_self _))
  intro Y r f p i hi _ hv
  have h := hi.add (.const 1)
  refine (((h.mul h).le (ha.scope p)).choose h hv).congr ?_
  intro y
  simp only [← Nat.le_sqrt]
  split <;> omega

theorem unpair (ha : Can s a) :
    Can s (fun x => (a x).unpair.1) ∧ Can s (fun x => (a x).unpair.2) := by
  have h := ha.sqrt
  have d := ha.sub (h.mul h)
  constructor
  · exact ((d.less h).choose d h).congr (fun x => by unfold Nat.unpair;dsimp only;split <;> rfl)
  · exact ((d.less h).choose h (d.sub h)).congr
      (fun x => by unfold Nat.unpair;dsimp only;split <;> rfl)

theorem fixedSum (S : Finset I) (v : X → I → ℕ)
    (h : ∀ i ∈ S, Can s (fun x => v x i)) : Can s (fun x => ∑ i ∈ S, v x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (const 0).congr (by simp)
  | @insert i S hi ih =>
    refine ((h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))).congr ?_
    exact fun _ => (sum_insert hi).symm

theorem finite [Fintype I] (v : X → I) (c : I → ℕ) (hc : Function.Injective c)
    (hv : Can s (fun x => c (v x))) (g : I → ℕ) :
    Can s (fun x => g (v x)) := by
  classical
  refine (fixedSum univ (fun x i => if c (v x)=c i then g i else 0)
    (fun i _ => (hv.equal (const _)).choose (const _) (const _))).congr ?_
  intro x
  simp only [hc.eq_iff,Fintype.sum_ite_eq]

theorem finitePair {J : Type} [Fintype I] [Fintype J] (v : X → I) (w : X → J)
    (c : I → ℕ) (d : J → ℕ) (hc : Function.Injective c) (hd : Function.Injective d)
    (hv : Can s (fun x => c (v x))) (hw : Can s (fun x => d (w x))) (g : I → J → ℕ) :
    Can s (fun x => g (v x) (w x)) := by
  refine finite (fun x => (v x,w x)) (fun i => Nat.pair (c i.1) (d i.2)) ?_
    (hv.pair hw) (fun i => g i.1 i.2)
  intro i j h
  have he := congrArg Nat.unpair h
  simp only [Nat.unpair_pair,Prod.mk.injEq] at he
  exact Prod.ext (hc he.1) (hd he.2)

end Can
end BSV2.Appendix.Gen
