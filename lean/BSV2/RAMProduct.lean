import BSV2.RAMTrial
import BSV2.Supply

/-! A bounded accumulator for Supply.allPrimes. The code never forms the
full product once it exceeds the threshold. The one temporary product
of a capped accumulator and the next prime is included in the word bound. -/
namespace BSV2.RAM
open Expr Trace Finset
variable {m s : Mem} {B T L D i : ℕ}

def partialProduct (T L i : ℕ) :=
  min T (∏ q ∈ range (i+2) with q.Prime ∧ q-1 ∣ L, q)

theorem product_zero (hT : 1 ≤ T) (L : ℕ) : partialProduct T L 0 = 1 := by
  unfold partialProduct
  rw [show (range (0+2)).filter (fun q => q.Prime ∧ q-1 ∣ L) = ∅ by
    ext q
    simp only [mem_filter,mem_range,notMem_empty,iff_false]
    exact fun h => (not_lt_of_ge h.2.1.two_le) h.1, prod_empty,min_eq_right hT]

theorem cap_mul (T a q : ℕ) (hq : 1 ≤ q) :
    min T (min T a * q) = min T (a*q) := by
  rw [min_mul,← min_assoc,min_eq_left (Nat.le_mul_of_pos_right T hq)]

theorem product_step (T L i : ℕ) : partialProduct T L (i+1) =
    if (i+2).Prime ∧ i+1 ∣ L then min T (partialProduct T L i * (i+2))
    else partialProduct T L i := by
  unfold partialProduct
  rw [prod_filter,prod_range_succ,← prod_filter]
  split <;> simp_all [cap_mul T _ (i+2) (by omega)]

/-- Scope on entry is accumulator, i, L, T. After the save the new
register zero contains q = i+2. -/
def productStep : Expr :=
  save (op .add (reg 1) (lit 2))
    (branch (op .mod (reg 3) (op .sub (reg 0) (lit 1))) (reg 1)
      (branch (trial (reg 0)) (op .min (reg 4) (op .mul (reg 1) (reg 0))) (reg 1)))

def primeProduct := fold (reg 0) (lit 1) productStep

theorem product_body (m s : Mem) (hT : 1 ≤ T) (hD : L+1 ≤ D) (hB : T*D ≤ B) (hi : i < L) :
    Runs m (push (push (push (push s T) L) i) (partialProduct T L i)) B
      (31+D*10) (partialProduct T L (i+1)) productStep := by
  let a := partialProduct T L i
  let v := push (push (push (push s T) L) i) a
  let u := push v (i+2)
  have hd := (Nat.le_mul_of_pos_left D hT).trans hB
  have ht := (Nat.le_mul_of_pos_right T (by omega : 0 < D)).trans hB
  have ha : a ≤ T := min_le_left _ _
  have hq : i+2 ≤ D := by omega
  have hmk := op_add (reg_ok m 1 (s:=v) (B:=B) (by change i ≤ B; omega))
    (lit_ok m v (by omega : 2 ≤ B)) (by change i+2 ≤ B; omega)
  have q0 : Runs m u B 1 (i+2) (reg 0) := reg_ok _ _ (s:=u) (hq.trans hd)
  have a1 : Runs m u B 1 a (reg 1) := reg_ok _ _ (s:=u) (ha.trans ht)
  have l3 : Runs m u B 1 L (reg 3) := reg_ok _ _ (s:=u) (by change L ≤ B; omega)
  have t4 : Runs m u B 1 T (reg 4) := reg_ok _ _ (s:=u) ht
  have hdv : Runs m u B 6 (L%(i+1)) (op .mod (reg 3) (op .sub (reg 0) (lit 1))) :=
    op_mod l3 (op_sub q0 (lit_ok m u (by omega : 1 ≤ B))) (by omega)
  have hmul := op_min t4 (op_mul a1 q0 ((Nat.mul_le_mul ha hq).trans hB))
  have htr := trial_ok q0 hq (by omega)
  rw [product_step]
  by_cases hh : i+1 ∣ L
  · rw [Nat.mod_eq_zero_of_dvd hh] at hdv
    by_cases hp : (i+2).Prime
    · rw [ite_eq_left ⟨hp,hh⟩]
      have hu := yes_ok htr (by simp [hp]) hmul (reg 1)
      exact (save_ok hmk (no_ok hdv (reg 1) hu)).mono (by omega)
    · rw [ite_eq_right (by simp [hp])]
      rw [flag_zero.mpr hp] at htr
      have hu := no_ok htr (op .min (reg 4) (op .mul (reg 1) (reg 0))) a1
      exact (save_ok hmk (no_ok hdv (reg 1) hu)).mono (by omega)
  · rw [ite_eq_right (by simp [hh])]
    exact (save_ok hmk (yes_ok hdv (mt Nat.dvd_of_mod_eq_zero hh) a1
      (branch (trial (reg 0)) (op .min (reg 4) (op .mul (reg 1) (reg 0))) (reg 1)))).mono
        (by omega)

theorem prime_product_ok (m s : Mem) (hT : 1 ≤ T) (hD : L+1 ≤ D) (hB : T*D ≤ B) :
    Runs m (push (push s T) L) B (4+D*(34+D*10)) (min T (Supply.allPrimes L)) primeProduct := by
  have hd := (Nat.le_mul_of_pos_left D hT).trans hB
  have hu : Runs m (push (push s T) L) B 1 L (reg 0) :=
    reg_ok _ _ (s:=push (push s T) L) (by change L ≤ B; omega)
  have h := fold_ok hu (lit_ok _ _ (by omega : 1 ≤ B)) (by omega) (partialProduct T L)
    (product_zero hT L) (fun i hi => product_body m s hT hD hB hi)
  exact h.mono (by
    have h1 := Nat.mul_le_mul_right (34+D*10) (show L ≤ D by omega)
    rw [show 31+D*10+3 = 34+D*10 by omega]
    omega)

end BSV2.RAM
