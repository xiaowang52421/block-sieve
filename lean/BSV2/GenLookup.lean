import BSV2.GenMaybe
import BSV2.Adder

/-! Reverse a partial permutation by bounded search over the short
axis. No global address space is searched. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

namespace Book
open Seed
variable {D : Book Γ I} {U : Book Γ J} {a : ∀ x, Option (I x)}

theorem pack_eq (D : Book Γ I) (x : A) (r : Option (I x)) (i : I x) :
    D.pack x r = D.num x i ↔ r=some i := by
  cases r with
  | none => exact iff_of_false (D.num_lt x i).ne' (by simp)
  | some j => exact (D.num_inj x).eq_iff.trans ⟨congrArg some, Option.some.inj⟩

theorem Maybe.test (h : D.Maybe a) {i : ∀ x, I x} (hi : D.Known i) :
    Detect Γ (fun x => a x=some (i x)) :=
  (h.calc.test hi.calc).congr fun x => D.pack_eq x _ _

theorem find (D : Book Γ I)
    (k : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
      ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i → Detect Δ (fun y => a (f y)=some (i y))) :
    D.Maybe a := by
  let P x j := D.pack x (a x) = j
  have c : Calc Γ (fun x => Seed.locate (D.size x) (P x)) := by
    apply D.count.locate D.short
    intro B Δ f t i ci hi
    apply (k t ((D.scope t).decode ci hi)).congr
    intro y
    rw [← D.pack_eq]
    have he := congrArg Fin.val ((D.key (f y)).apply_symm_apply ⟨i y,hi y⟩)
    exact iff_of_eq (congrArg (fun j => D.pack (f y) (a (f y))=j) he)
  apply c.congr
  intro x
  by_cases hv : D.pack x (a x) < D.size x
  · exact (locate_ok (P:=P x) ⟨_,hv,rfl⟩).2.symm
  have hl : D.pack x (a x) ≤ D.size x := by
    cases a x with
    | some i => exact (D.num_lt x i).le
    | none => exact le_rfl
  have hu := locate_bound (D.size x) (P x)
  rcases hu.eq_or_lt with h|h
  · exact h.trans (le_antisymm (le_of_not_gt hv) hl)
  exact (show D.pack x (a x) = _ from locate_lt h).symm

def Sends (D : Book Γ I) (U : Book Γ J) (r : ∀ x, I x → J x) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i → (U.scope t).Known (fun y => r (f y) (i y))

theorem Sends.scope {r : ∀ x, I x → J x} (h : D.Sends U r) (t : Link Γ Δ f) :
    (D.scope t).Sends (U.scope t) (fun y => r (f y)) :=
  fun _ _ _ u _ hi => h (t.trans u) hi

theorem Sends.preimage [∀ x, Fintype (I x)] {r : ∀ x, I x ↪ J x} (h : D.Sends U (fun x => r x))
    {j : ∀ x, J x} (hj : U.Known j) :
    D.Maybe (fun x => Sync.inverseAt (r x) (j x)) := by
  apply D.find
  intro B Δ f t i hi
  exact ((h t hi).test (hj.scope t)).congr fun _ => (Sync.inverseAt_iff ..).symm

theorem Sends.symm {r : ∀ x, I x ≃ J x} (h : D.Sends U (fun x => r x)) :
    U.Sends D (fun x => (r x).symm) := by
  intro B Δ f t i hi
  let : ∀ y, Fintype (I (f y)) := fun y => Fintype.ofEquiv _ (D.key (f y)).symm
  have v := (h.scope t).preimage (r:=fun y => (r (f y)).toEmbedding) hi
  exact v.item fun y => (Sync.inverseAt_iff _ _ _).mpr ((r (f y)).apply_symm_apply (i y))

end Book

end BSV2.RAM.Gen
