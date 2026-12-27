import BSV2.GenBookPair
import BSV2.AppendixGridPrefix

/-! Restrict a numbering to a decidable subset. Both the size and
the increasing rank are determined by a bounded scan. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

namespace Book
open Grid.Prefix Finset
variable {D : Book Γ I} {S : ∀ x, Finset (I x)} {i : ∀ x, I x}

def Chosen (D : Book Γ I) (S : ∀ x, Finset (I x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i → Detect Δ (fun y => i y ∈ S (f y))

theorem Chosen.scope (h : D.Chosen S) (t : Link Γ Δ f) :
    (D.scope t).Chosen (fun y => S (f y)) :=
  fun _ _ _ u _ hi => h (t.trans u) hi

theorem size_bound (D : Book Γ I) (x : A) (s : Finset (I x)) : s.card ≤ D.size x := by
  let : Fintype (I x) := Fintype.ofEquiv _ (D.key x).symm
  exact (card_le_univ s).trans_eq (D.card x)

theorem Chosen.rank (h : D.Chosen S) (cn : Calc Γ n) (hn : ∀ x, n x≤D.size x) :
    Calc Γ (fun x => Grid.Prefix.count (S x) (D.num x) (n x)) := by
  let F x i := Grid.Prefix.count (S x) (D.num x) i
  apply cn.loop (F:=F) (D.short.mono hn) D.count.wide
    (fun x _ _ => (max_count ..).trans (D.size_bound x _))
  · exact (Calc.const 0).congr fun _ => (begin_count ..).symm
  intro B Δ f t j cj hj prev
  have hl y := (hj y).trans_le (hn _)
  let u y := (D.key (f y)).symm ⟨j y,hl y⟩
  have he y : D.num (f y) (u y) = j y := congrArg Fin.val (Equiv.apply_symm_apply ..)
  have hu : (D.scope t).Known u := cj.congr fun y => (he y).symm
  classical
  apply ((h t hu).ite (prev.add (.const 1)) prev).congr
  intro y
  by_cases hv : u y ∈ S (f y)
  · rw [ite_eq_left hv]
    unfold F
    rw [← he y,unit_step (D.num_inj _) hv]
  rw [ite_eq_right hv]
  exact (skip (fun v h₁ eq => hv ((D.num_inj _ (eq.trans (he y).symm)) ▸ h₁))).symm

theorem Chosen.length (h : D.Chosen S) : Calc Γ (fun x => (S x).card) :=
  (h.rank D.count (fun _ => le_rfl)).congr fun x => end_count (D.num_lt x) _

noncomputable def Chosen.book (h : D.Chosen S) : Book Γ (fun x => ↥(S x)) :=
  ⟨fun x => (S x).card,fun x => Equiv.ofBijective _ (bijective (S x) (D.num_inj x)),
    h.length,D.short.mono fun x => D.size_bound x _⟩

end Book

end BSV2.RAM.Gen
