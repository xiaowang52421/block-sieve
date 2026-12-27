import BSV2.AppendixCross

/-!
The auxiliary orthogonal directions for a rectangle. Rank-nullity gives
the required volume inequality without requiring the restricted form to
be nondegenerate. Both halves may use dual coordinates.
-/
namespace BSV2.Appendix
open Finset Module
variable {l : ℕ} [Fact l.Prime] {I V K : Type} [Fintype I]

abbrev Space (l : ℕ) [Fact l.Prime] (I : Type) := Submodule (ZMod l) (Axis l I)

def covector (x : Axis l I) : Axis l I →ₗ[ZMod l] ZMod l where
  toFun := pairing x
  map_add' := pair_add x
  map_smul' := fun a y => pair_scale x y a

theorem covector_apply (x y : Axis l I) : covector x y = pairing x y := rfl

theorem axis_rank (l : ℕ) [Fact l.Prime] (I : Type) [Fintype I] :
    finrank (ZMod l) (Axis l I) = Fintype.card I + 1 := by
  rw [finrank_prod,finrank_self,finrank_pi,add_comm]

namespace Space

noncomputable abbrev rank (H : Space l I) := finrank (ZMod l) H

abbrev Digits (H : Space l I) := Plane l (rank H)
abbrev Both (H : Space l I) := Fin (rank H) ⊕ Fin (rank H)

omit [Fintype I] in
theorem both_card (H : Space l I) : Fintype.card (Both H) = 2*rank H := by
  rw [Fintype.card_sum,Fintype.card_fin,two_mul]

theorem rank_le (H : Space l I) : rank H ≤ Fintype.card I+1 :=
  H.finrank_le.trans_eq (axis_rank ..)

noncomputable def basis (H : Space l I) := finBasis (ZMod l) H

noncomputable def embed (H : Space l I) : Digits H →ₗ[ZMod l] Axis l I :=
  H.subtype.comp (basis H).equivFun.symm.toLinearMap

theorem embed_inj (H : Space l I) : Function.Injective (embed H) :=
  H.subtype_injective.comp (basis H).equivFun.symm.injective

theorem embed_mem (H : Space l I) (x : Digits H) : embed H x ∈ H :=
  ((basis H).equivFun.symm x).property

theorem covered (H : Space l I) {x : Axis l I} (h : x ∈ H) :
    ∃ y, embed H y = x := by
  refine ⟨(basis H).equivFun ⟨x,h⟩,?_⟩
  rw [embed,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply,Submodule.subtype_apply]

noncomputable def project (H : Space l I) : Axis l I →ₗ[ZMod l] Digits H where
  toFun := fun y i => pairing (basis H i) y
  map_add' := fun _ _ => funext fun _ => pair_add .. 
  map_smul' := fun _ _ => funext fun _ => pair_scale .. 

theorem evaluation (H : Space l I) (x : Digits H) (y : Axis l I) :
    dot (project H y) x = pairing (embed H x) y := by
  rw [pair_comm (embed H x),← covector_apply,embed,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,Module.Basis.equivFun_symm_apply]
  simp only [map_sum,map_smul,smul_eq_mul,Submodule.subtype_apply,covector_apply,dot]
  refine sum_congr rfl fun i _ => ?_
  change pairing (basis H i) y * x i = x i * pairing y (basis H i)
  rw [pair_comm,mul_comm]

noncomputable def perp (H : Space l I) : Space l I := LinearMap.ker (project H)

theorem perpendicular (H : Space l I) {x y : Axis l I} (hx : x ∈ H) (hy : y ∈ perp H) :
    pairing x y = 0 := by
  obtain ⟨u,rfl⟩ := covered H hx
  rw [← evaluation, show project H y = 0 from LinearMap.mem_ker.mp hy]
  simp [dot]

theorem dimension (H : Space l I) :
    Fintype.card I + 1 ≤ rank H + rank (perp H) := by
  have h := (project H).finrank_range_add_finrank_ker
  have hb := (project H).range.finrank_le
  rw [axis_rank] at h
  have he : finrank (ZMod l) (Digits H) = rank H := by rw [finrank_pi,Fintype.card_fin]
  rw [he] at hb
  exact h.symm.le.trans (Nat.add_le_add_right hb _)

end Space

def avoids (v : Vec l I) (H : Space l I) := ∀ z ∈ H, pairing (direction v) z = 0

def targetSpace (v : V → Vec l I) (r : Rect K V) : Space l I :=
  Submodule.span (ZMod l) ((direction ∘ v) '' (r.dst : Set V))

theorem avoids_source {v : V → Vec l I} {r : Rect K V}
    (h : ∀ u ∈ r.src, ∀ w ∈ r.dst, 1+dot (v u) (v w) = 0)
    {u : V} (hu : u ∈ r.src) : avoids (v u) (targetSpace v r) := by
  have hker : targetSpace v r ≤ LinearMap.ker (covector (direction (v u))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w,hw,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,covector_apply,Function.comp_apply,pair_direction]
    exact h u hu w hw
  exact fun z hz => LinearMap.mem_ker.mp (hker hz)

theorem avoids_target (v : V → Vec l I) {r : Rect K V} {w : V} (hw : w ∈ r.dst) :
    avoids (v w) (Space.perp (targetSpace v r)) :=
  fun _ hz => Space.perpendicular (targetSpace v r) (Submodule.subset_span ⟨w,hw,rfl⟩) hz

end BSV2.Appendix
