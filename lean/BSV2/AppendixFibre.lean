import BSV2.AppendixSubspace

/-!
Cosets inside the auxiliary part of a label. The two specified coordinates
are untouched. A linear left inverse for the auxiliary directions gives a
concrete bijection between all auxiliary inputs and coset/frequency pairs.
-/
namespace BSV2.Appendix
open Finset
variable {l : ℕ} [Fact l.Prime] {I : Type} [Fintype I]

abbrev AuxPair (l : ℕ) (I : Type) := Twins (Vec l I)
abbrev Modes (H : Space l I) := Vec l H.Both

namespace Space

noncomputable def line (H : Space l I) (z : Modes H) : Twins (Axis l I) :=
  (H.embed (fun j => z (.inl j)), H.embed (fun j => z (.inr j)))

theorem line_mem (H : Space l I) (z : Modes H) : (H.line z).1 ∈ H ∧ (H.line z).2 ∈ H :=
  ⟨H.embed_mem _,H.embed_mem _⟩

noncomputable def tune (H : Space l I) (a : ZMod l) (y : Twins (Axis l I)) : Modes H :=
  a⁻¹ • glue l _ _ (H.project y.2,H.project y.1)

theorem tune_eval (H : Space l I) (a : ZMod l) (y : Twins (Axis l I)) (z : Modes H) :
    dot (H.tune a y) z =
      a⁻¹*(pairing (H.line z).1 y.2 + pairing (H.line z).2 y.1) := by
  let w := ((fun j => z (.inl j)),(fun j => z (.inr j)))
  have he : glue l _ _ w = z := by funext i; cases i <;> rfl
  rw [tune,dot_scale_left]
  conv_lhs => arg 2; arg 2; rw [← he]
  rw [dot_glue,Space.evaluation,Space.evaluation]
  rfl

noncomputable def pull (H : Space l I) (v : Vec l I) :
    Modes H →ₗ[ZMod l] AuxPair l I where
  toFun z := ((H.line z).1.2,(H.line z).2.2 - (H.line z).2.1 • v)
  map_add' := by
    intro z w
    have ha : H.line (z+w) = H.line z + H.line w :=
      Prod.ext (map_add H.embed (fun j => z (.inl j)) (fun j => w (.inl j)))
        (map_add H.embed (fun j => z (.inr j)) (fun j => w (.inr j)))
    rw [ha]
    apply Prod.ext
    · rfl
    · simp only [Prod.fst_add,Prod.snd_add,add_smul]
      abel
  map_smul' := by
    intro a z
    have ha : H.line (a • z) = a • H.line z :=
      Prod.ext (map_smul H.embed a (fun j => z (.inl j)))
        (map_smul H.embed a (fun j => z (.inr j)))
    rw [ha]
    apply Prod.ext
    · rfl
    · simp only [Prod.smul_snd,Prod.smul_fst,smul_sub,smul_smul,smul_eq_mul]
      rfl

theorem pull_primary (H : Space l I) {v : Vec l I} (ho : avoids v H)
    (z : Modes H) (x : Vec l I) (a : ZMod l) :
    primary v (a,x+(H.pull v z).1) = primary v (a,x) + (H.line z).1 :=
  primary_shift v x a (ho _ (H.line_mem z).1)

theorem pull_secondary (H : Space l I) {v : Vec l I} (hv : dot v v=0) (ho : avoids v H)
    (z : Modes H) (x : Vec l I) (a : ZMod l) :
    secondary v (a,x+(H.pull v z).2) = secondary v (a,x) + (H.line z).2 :=
  secondary_shift hv x a (ho _ (H.line_mem z).2)

theorem pull_inj (H : Space l I) {v : Vec l I} (hv : dot v v=0) (ho : avoids v H) :
    Function.Injective (H.pull v) := by
  intro z w h
  have h1 : (H.line z).1 = (H.line w).1 := by
    have hx := H.pull_primary ho z 0 0
    rw [h,H.pull_primary ho] at hx
    exact (add_left_cancel hx).symm
  have h2 : (H.line z).2 = (H.line w).2 := by
    have hx := H.pull_secondary hv ho z 0 0
    rw [h,H.pull_secondary hv ho] at hx
    exact (add_left_cancel hx).symm
  have he := H.embed_inj (a₁:=fun j => z (.inl j)) (a₂:=fun j => w (.inl j)) h1
  have he' := H.embed_inj (a₁:=fun j => z (.inr j)) (a₂:=fun j => w (.inr j)) h2
  funext i
  cases i with
  | inl j => exact congrFun he j
  | inr j => exact congrFun he' j

end Space

structure Cut (v : Vec l I) (H : Space l I) where
  Static : Type
  fin : Fintype Static
  dec : DecidableEq Static
  origin : Static → AuxPair l I
  table : AuxPair l I ≃ Static × Modes H
  recon : ∀ u z, table.symm (u,z) = origin u + H.pull v z

attribute [instance] Cut.fin Cut.dec

theorem cut_exists [DecidableEq I] (H : Space l I) {v : Vec l I}
    (hv : dot v v=0) (ho : avoids v H) : Nonempty (Cut v H) := by
  classical
  let β := H.pull v
  obtain ⟨α,hα⟩ := β.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (H.pull_inj hv ho))
  have ha : ∀ z, α (β z) = z := fun z => DFunLike.congr_fun hα z
  let S := LinearMap.ker α
  let e : AuxPair l I ≃ S × Modes H :=
    { toFun := fun x => (⟨x - β (α x),by rw [LinearMap.mem_ker,map_sub,ha,sub_self]⟩,α x)
      invFun := fun y => y.1.val + β y.2
      left_inv := fun x => sub_add_cancel .. 
      right_inv := by
        rintro ⟨u,z⟩
        have he : α u.val = 0 := LinearMap.mem_ker.mp u.property
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          rw [map_add,he,ha,zero_add,add_sub_cancel_right]
        · dsimp only
          rw [map_add,he,ha,zero_add] }
  exact ⟨⟨S,Fintype.ofFinite S,inferInstance,Subtype.val,e,fun _ _ => rfl⟩⟩

end BSV2.Appendix
