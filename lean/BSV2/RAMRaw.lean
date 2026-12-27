import BSV2.RAMGridBudget

/-! The rational part of a label is evaluated by two reads from a
single prefix table. All divisions are integer divisions. -/
namespace BSV2.RAM.Lookup
open Expr Grid
variable {n S B d i j k x u t : ℕ} {m s : Mem} {a e : Expr}

structure RawRegs (s : Mem) (S d i j k : ℕ) : Prop where
  length : s i = size S
  units : s j = scale S
  base : s k = d

def rawE (i j k : ℕ) (a e : Expr) :=
  let N := reg i
  let y := op .div (op .mul N a) (op .shl (lit 1) e)
  op .add (op .mul (reg j) e)
    (op .div (op .mul (reg j) (indexE k (op .sub y N))) (indexE k N))

theorem raw_ok (h : allowance n S ≤ B) (hs : 0 < S) (hd : d+(size S+1) ≤ B)
    (hr : RawRegs s S d i j k) (ht : ArrayAt m d (size S+1) (cumul (size S)))
    (ha : Runs m s B t x a) (he : Runs m s B u (Nat.log 2 x) e) (hx : 0 < x) (hu : x ≤ n) :
    Runs m s B (t+2*u+21) (raw S x) (rawE i j k a e) := by
  obtain ⟨_,hN,hc,hn,h3,h4⟩ := space_basic h
  have r := slot_ok m i hr.length hN
  have c := slot_ok m j hr.units hc
  have hM := Nat.mul_le_mul (size_le n S) (hu.trans (input_le n S))
  rw [← sq] at hM
  have m1 := mul_ok r ha (hM.trans ((unit_sq n S).trans h4))
  have sh := exp_ok he ((Nat.pow_log_le_self _ hx.ne').trans (by omega))
  have y := div_ok m1 sh (by positivity)
  change Runs m s B _ (slot (size S) x) _ at y
  have hy := slot_range (show 0 < size S by unfold size; omega) hx
  have hz : slot (size S) x-size S ≤ size S := by omega
  have z := index_ok hd hr.base ht (sub_ok y r) (Nat.lt_succ_of_le hz)
    ((cum_at hz).trans (by omega))
  have w := index_ok hd hr.base ht r (Nat.lt_succ_self _) ((cum_at le_rfl).trans (by omega))
  have frac := div_ok (mul_ok c z ((fraction n S hz).trans h4)) w (cum_positive hs)
  have intp := mul_ok c he ((whole_part n S hu).trans h4)
  have hb := (space_four n S).trans h
  have ht' : raw S x ≤ B := (raw_le hs hx hu).trans (by omega)
  have heq : raw S x = scale S*Nat.log 2 x +
      scale S*cumul (size S) (slot (size S) x-size S)/cumul (size S) (size S) := by
    rw [final_cum,cumul,Nat.add_sub_of_le hy.1]
    rfl
  rw [heq] at ht' ⊢
  exact (add_ok intp frac ht').mono (by omega)

def roundE (a e : Expr) :=
  op .div (op .sub (op .add a (lit 24)) e) (lit 16)

theorem round_ok {y : ℕ} (h : 24 ≤ B) (ha : Runs m s B t x a) (he : Runs m s B u y e)
    (hb : x+24 ≤ B) : Runs m s B (t+u+6) (rounded x y) (roundE a e) := by
  have q := sub_ok (add_ok ha (lit_ok _ _ h) hb) he
  exact (div_ok q (lit_ok _ _ (show 16 ≤ B by omega)) (by decide)).mono (by omega)

def labelE (a : Expr) (threshold offset : Expr) := roundE (op .add threshold a) offset

theorem label_ok {y z v : ℕ} {l : Expr} (h : allowance n S ≤ B)
    (ha : Runs m s B t (raw S x) a) (he : Runs m s B u y e) (hl : Runs m s B v z l)
    (hs : 0 < S) (hx : 0 < x) (hu : x ≤ n) (hy : y ≤ 16*cutoff n S) :
    Runs m s B (t+u+v+7) (rounded (y+raw S x) z) (labelE a e l) := by
  have hm := unit_min n S
  have hw := unit_power n S
  have hc := (space_four n S).trans h
  have h1 := raw_le hs hx hu
  have h2 := hy.trans (threshold_le n S)
  exact (round_ok (by omega) (add_ok he ha (by omega)) hl (by omega)).mono (by omega)

end BSV2.RAM.Lookup
