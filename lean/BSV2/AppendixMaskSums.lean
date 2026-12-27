import BSV2.AppendixFourierPages
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
Mask counts depend only on the number of selected symbols. Counting
a complete suffix therefore needs one binomial sum. Counting before
a given mask uses the leading differing bit and a shorter suffix.
-/
namespace BSV2.Appendix.Gen.Emit
open Finset
variable {n : ℕ}

abbrev Mask (n : ℕ) := Columns n (Fin 2)
abbrev binary (n : ℕ) := wordCode (Equiv.refl (Fin 2)) n

def pop (a : Mask n) := ∑ i, (a i).val

theorem pop_mask (s : Finset (Fin n)) : pop (littleMask n s) = s.card := by
  unfold pop
  have h (i : Fin n) : (littleMask n s i).val = if i ∈ s then 1 else 0 := by
    by_cases hi : i ∈ s <;> simp [littleMask,hi]
  simp [h]

theorem pop_le (a : Mask n) : pop a ≤ n := by
  obtain ⟨s,rfl⟩ := (littleMask n).surjective a
  rw [pop_mask]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem pop_cons (x : Fin 2) (a : Mask n) :
    pop (Fin.cons (α:=fun _ => Fin 2) x a) = x.val + pop a := by
  rw [pop,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,pop]

def mass (w : ℕ → ℕ) (n b : ℕ) := ∑ a : Mask n, w (b+pop a)

theorem mass_sets (w : ℕ → ℕ) (n b : ℕ) :
    mass w n b = ∑ s : Finset (Fin n), w (b+s.card) := by
  rw [mass,← Equiv.sum_comp (littleMask n)]
  simp only [pop_mask]

theorem mass_eq (w : ℕ → ℕ) (n b : ℕ) :
    mass w n b = ∑ i ∈ range (n+1), n.choose i*w (b+i) := by
  rw [mass_sets,← powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl (fun i _ => ?_)
  simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_powersetCard i (univ : Finset (Fin n)) (fun j => w (b+j))

theorem mass_le {w : ℕ → ℕ} {b u : ℕ} (h : ∀ i ≤ b+n, w i ≤ u) :
    mass w n b ≤ 2^n*u := by
  rw [mass_sets]
  refine (sum_le_sum (g:=fun _ => u) (fun s _ => h _
    (Nat.add_le_add_left ((card_le_univ s).trans_eq (Fintype.card_fin _)) b))).trans ?_
  simp [Fintype.card_finset]

def prior (w : ℕ → ℕ) (b : ℕ) (a : Mask n) :=
  ∑ y : Mask n, if (binary n y).val < (binary n a).val then w (b+pop y) else 0

theorem prior_le (w : ℕ → ℕ) (b : ℕ) (a : Mask n) : prior w b a ≤ mass w n b := by
  unfold prior mass
  exact sum_le_sum (fun _ _ => by split <;> omega)

theorem prior_zero (w : ℕ → ℕ) (b : ℕ) (a : Mask 0) : prior w b a = 0 := by
  simp [prior,binary,wordCode,noLetters]

theorem binary_cons_lt (x y : Fin 2) (a b : Mask n) :
    (binary (n+1) (Fin.cons (α:=fun _ => Fin 2) x a)).val <
      (binary (n+1) (Fin.cons (α:=fun _ => Fin 2) y b)).val ↔
      x.val < y.val ∨ x=y ∧ (binary n a).val < (binary n b).val := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)
  change (prodCode (Equiv.refl _) (binary n) (e.symm (e (x,a)))).val <
    (prodCode (Equiv.refl _) (binary n) (e.symm (e (y,b)))).val ↔ _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact prod_lt

theorem prior_step (w : ℕ → ℕ) (b : ℕ) (a : Mask (n+1)) :
    prior w b a =
      (if (a 0).val=1 then mass w n b else 0)+prior w (b+(a 0).val) (Fin.tail a) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).surjective a
  rw [prior,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)),
    Fintype.sum_prod_type,Fin.sum_univ_two]
  have he (u : Fin 2) (v : Mask n) :
      Fin.consEquiv (fun _ : Fin (n+1) => Fin 2) (u,v) =
        Fin.cons (α:=fun _ => Fin 2) u v := rfl
  simp only [he,binary_cons_lt,pop_cons,Fin.cons_zero,Fin.tail_cons]
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> simp [prior,mass,add_assoc]

end BSV2.Appendix.Gen.Emit
