import BSV2.Size

/-! A finite field is used to certify the computation in a small
quotient. Only the quotient, over the prime field, will be materialized. -/
namespace BSV2.Seed
open Polynomial
variable {p J q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {Q : (ZMod p)[X]}

structure Split (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (Q : (ZMod p)[X]) : Prop where
  monic : Q.Monic
  pos : 0<Q.natDegree
  divides : Q ∣ X^Fintype.card K-X

def Fiber (K : Type) [Field K] [Algebra (ZMod p) K] (Q : (ZMod p)[X]) :=
  {x : K // aeval x Q = 0}

namespace Fiber

noncomputable def atRoot (x : Fiber K Q) := AdjoinRoot.lift (algebraMap _ K) x.val x.property

@[simp] theorem root (x : Fiber K Q) : x.atRoot (AdjoinRoot.root Q) = x.val :=
  AdjoinRoot.lift_root _

@[simp] theorem scalar (x : Fiber K Q) (c : ZMod p) :
    x.atRoot (AdjoinRoot.of Q c) = algebraMap _ K c :=
  AdjoinRoot.lift_of _

end Fiber

namespace Split
variable [Fintype K] (h : Split K Q)
include h

theorem facts :
    let W := Q.map (algebraMap _ K)
    W.Splits ∧ W.roots.Nodup := by
  have h₁ : (X^Fintype.card K-X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have h₂ := Polynomial.map_dvd (algebraMap _ K) h.divides
  have h₃ := FiniteField.splits_X_pow_card_sub_X p (K:=K)
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] at h₂ h₃
  refine ⟨h₃.of_dvd h₁ h₂,Multiset.nodup_of_le (roots.le_of_dvd h₁ h₂) ?_⟩
  rw [FiniteField.roots_X_pow_card_sub_X]
  exact Finset.nodup _

theorem point : Nonempty (Fiber K Q) := by
  have h₁ := (h.monic.map (algebraMap _ K)).ne_zero
  have h₂ : (Q.map (algebraMap _ K)).degree ≠ 0 := by
    rw [degree_eq_natDegree h₁,h.monic.natDegree_map]
    exact_mod_cast h.pos.ne'
  obtain ⟨x,hx⟩ := h.facts.1.exists_eval_eq_zero h₂
  exact ⟨x,by rw [aeval_def,eval₂_eq_eval_map]; exact hx⟩

theorem zero {v : AdjoinRoot Q} : v=0 ↔ ∀ x : Fiber K Q, x.atRoot v=0 := by
  constructor
  · rintro rfl x
    exact map_zero _
  intro hv
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective v
  rw [AdjoinRoot.mk_eq_zero,← Polynomial.map_dvd_map (algebraMap _ K)
    (algebraMap (ZMod p) K).injective h.monic]
  by_cases hf : f.map (algebraMap _ K) = 0
  · rw [hf]; exact dvd_zero _
  have hu := (h.monic.map (algebraMap _ K)).ne_zero
  apply h.facts.1.dvd_of_roots_le_roots hu
  rw [Multiset.le_iff_subset h.facts.2]
  intro x hx
  have hx' := (mem_roots hu).mp hx
  have hr : aeval x Q = 0 := by rw [aeval_def,eval₂_eq_eval_map]; exact hx'
  have he := hv ⟨x,hr⟩
  rw [mem_roots hf,IsRoot.def,eval_map]
  exact (AdjoinRoot.lift_mk (show eval₂ (algebraMap _ K) x Q=0 from hr) f).symm.trans he

theorem nonzero {v : AdjoinRoot Q} : v≠0 ↔ ∃ x : Fiber K Q, x.atRoot v≠0 := by
  rw [Ne,h.zero,not_forall]

end Split
end BSV2.Seed
