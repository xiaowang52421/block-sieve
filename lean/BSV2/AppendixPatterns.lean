import BSV2.AppendixFiniteScript

/-!
Finite testing of tensor powers over a finite ring. A row/column pair is
observed by any square matrix only through its multiplicities of ordered
letter pairs. The same power reduction works simultaneously for every
matrix, including nonunits and zero divisors.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X : Type} [CommRing K] [Fintype K] [DecidableEq K] [Fintype X]

abbrev Probe (K X : Type) := Matrix X X K → K

def periodCap (q : ℕ) := q^q

abbrev Pattern (K X : Type) [Fintype K] := X × X → Fin (periodCap (Fintype.card K))

def observe (K : Type) [CommRing K] {f : ℕ} (y x : Columns f X) : Probe K X :=
  fun A => power A f y x

def evaluatePattern (p : Pattern K X) : Probe K X :=
  fun A => ∏ u : X × X, A u.1 u.2 ^ (p u).val

theorem power_repeats (K : Type) [CommRing K] [Fintype K] [DecidableEq K] :
    ∃ a b, a < b ∧ b ≤ periodCap (Fintype.card K) ∧ ∀ x : K, x^a=x^b := by
  let p := periodCap (Fintype.card K)
  let g := fun (i : Fin (p+1)) (x : K) => x^i.val
  have he : Fintype.card (K → K) < Fintype.card (Fin (p+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i,j,h,hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g he
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i.val,j.val,h,Nat.le_of_lt_succ j.isLt,congrFun hg⟩
  · exact ⟨j.val,i.val,h,Nat.le_of_lt_succ i.isLt,congrFun hg.symm⟩

theorem power_reduce (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (n : ℕ) :
    ∃ a : Fin (periodCap (Fintype.card K)), ∀ x : K, x^n=x^a.val := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < periodCap (Fintype.card K)
    · exact ⟨⟨n,h⟩,fun _ => rfl⟩
    obtain ⟨a,b,hab,hb,he⟩ := power_repeats K
    obtain ⟨i,hi⟩ := ih (a+(n-b)) (by omega)
    refine ⟨i,fun x => ?_⟩
    rw [← hi,pow_add,he,← pow_add,Nat.add_sub_of_le (show b ≤ n by omega)]

theorem observed_pattern {f : ℕ} (y x : Columns f X) :
    ∃ p : Pattern K X, observe K y x = evaluatePattern p := by
  classical
  let g := fun i => (y i,x i)
  let n := fun u => (univ.filter (fun i => g i=u)).card
  choose p hp using fun u => power_reduce K (n u)
  refine ⟨p,funext fun A => ?_⟩
  rw [observe,power_apply,← univ.prod_fiberwise g,evaluatePattern]
  refine prod_congr rfl fun u _ => ?_
  rw [← hp u]
  exact (prod_congr rfl fun i hi => congrArg (fun z : X × X => A z.1 z.2)
    (mem_filter.mp hi).2).trans (prod_const _)

omit [DecidableEq K] in
theorem pattern_realized (p : Pattern K X) :
    ∃ (f : ℕ) (y x : Columns f X), evaluatePattern p = observe K y x := by
  let U := Σ u : X × X, Fin (p u).val
  let e := (Fintype.equivFin U).symm
  refine ⟨Fintype.card U,fun i => (e i).1.1,fun i => (e i).1.2,funext fun A => ?_⟩
  rw [observe,power_apply,Equiv.prod_comp e (fun z : U => A z.1.1 z.1.2)]
  rw [Fintype.prod_sigma]
  simp only [prod_const,card_univ,Fintype.card_fin]
  rfl

end BSV2.Appendix.Gen
