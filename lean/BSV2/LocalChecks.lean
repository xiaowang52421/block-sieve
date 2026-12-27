import Std
/-!
  Finite ingredients of the block-sieve paper.
  Lean 4.36.0, Std only. No asymptotic or entire algorithmic claim is formalized.
-/
namespace BlockSieve

/-- Every quotient x = floor(n/i) closes under the dual involution.
The case n/i = 0 is deliberately excluded. -/
theorem quotient_dual (n i : Nat) (hi : 0 < i) (hle : i ≤ n) :
    n / (n / (n / i)) = n / i := by
  have hq : 0 < n / i := by
    have : 1 ≤ n / i := (Nat.le_div_iff_mul_le hi).mpr (by simpa using hle)
    omega
  have hx : i ≤ n / (n / i) := (Nat.le_div_iff_mul_le hq).mpr (Nat.mul_div_le n i)
  have hy : 0 < n / (n / i) := by omega
  exact Nat.le_antisymm (Nat.div_le_div_left hx hi)
    ((Nat.le_div_iff_mul_le hy).mpr (Nat.mul_div_le n (n / i)))

theorem quotient_threshold (n i j t : Nat) (hj : 0 < j) (ht : 0 < t) :
    i * j ≤ n / t ↔ i ≤ n / (j * t) := by
  rw [Nat.le_div_iff_mul_le ht, Nat.le_div_iff_mul_le (Nat.mul_pos hj ht), Nat.mul_assoc]

theorem three_radices_no_wrap (l a b c : Nat)
    (ha : a < (l+2)/3) (hb : b < (l+2)/3) (hc : c < (l+2)/3) :
    a+b+c < l := by omega

theorem correction_mask (s : Int) (hl : -26 < s) (hu : s ≤ 6) :
    0 < s ↔ 1 ≤ s % 64 ∧ s % 64 ≤ 6 := by omega

theorem weak_mask_ambiguity :
    (1026 % 16, 834 % 16, 1329 % 16) = (1266 % 16, 866 % 16, 1073 % 16) ∧
    1026 + 834 + 1329 < (3200 : Nat) ∧ (3200 : Nat) < 1266 + 866 + 1073 := by decide

/-- Summation over positive indices 1,...,n. -/
def tsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tsum f n + f (n+1)

theorem tsum_add (f g : Nat → Nat) (n : Nat) :
    tsum (fun i => f i + g i) n = tsum f n + tsum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tsum, ih]; omega

theorem tsum_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) : tsum f n = tsum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tsum, ih (by intro i hi he; exact h i hi (by omega)), h (n+1) (by omega) (by omega)]

theorem tsum_bound (f : Nat → Nat) (n p b : Nat)
    (h : ∀ i, 1 ≤ i → i ≤ n → p * f i ≤ b) : p * tsum f n ≤ n * b := by
  induction n with
  | zero => simp [tsum]
  | succ n ih =>
    rw [tsum, Nat.mul_add, Nat.succ_mul]
    exact Nat.add_le_add (ih (by intro i hi he; exact h i hi (by omega)))
      (h (n+1) (by omega) (by omega))

/-- A perfect dyadic segment tree with integer leaf scores at most one. -/
inductive Tree : Nat → Type
  | leaf (x : Int) (hx : x ≤ 1) : Tree 0
  | join {n : Nat} (l r : Tree n) : Tree (n+1)

def Tree.score {n : Nat} (t : Tree n) : Int :=
  match t with
  | .leaf x _ => x
  | .join l r => l.score + r.score

/-- Count all hits at depth i measured upwards from the leaves. -/
def Tree.hits (c : Nat → Nat) {n : Nat} (t : Tree n) (i : Nat) : Nat :=
  match t with
  | .leaf _ _ => 0
  | @Tree.join k l r =>
    if i = k+1 then
      if (c i : Int) < l.score + r.score then 1 else 0
    else Tree.hits c l i + Tree.hits c r i

def Tree.charge (c : Nat → Nat) {n : Nat} (t : Tree n) : Nat :=
  tsum (fun i => c i * t.hits c i) n

theorem Tree.split_charge (c : Nat → Nat) {n : Nat} (l r : Tree n) :
    (l.join r).charge c = l.charge c + r.charge c +
      c (n+1) * (if (c (n+1) : Int) < l.score + r.score then 1 else 0) := by
  unfold Tree.charge
  rw [tsum]
  have aux : tsum (fun i => c i * (l.join r).hits c i) n =
      tsum (fun i => c i * l.hits c i + c i * r.hits c i) n := by
    apply tsum_congr
    intro i _ hi
    simp [Tree.hits, show i ≠ n+1 by omega, Nat.mul_add]
  rw [aux, tsum_add (fun i => c i * l.hits c i) (fun i => c i * r.hits c i)]
  simp [Tree.hits]

theorem Tree.local_bound (c : Nat → Nat) (h0 : 1 ≤ c 0)
    (hm : ∀ i, c i ≤ c (i+1)) {n : Nat} (t : Tree n) :
    t.score ≤ (c n : Int) + 2 * (t.charge c : Int) := by
  induction t with
  | leaf x hx => simp [Tree.score, Tree.charge, tsum]; omega
  | @join k l r hl hr =>
    rw [Tree.split_charge, Tree.score]
    have := hm k
    by_cases h : (c (k+1) : Int) < l.score + r.score
    · simp only [ite_eq_left h, Nat.mul_one, Int.natCast_add]; omega
    · simp only [ite_eq_right h, Nat.mul_zero, Int.natCast_add]; omega

/-- A forest models the initial G/d* disjoint dyadic pieces.
Charges count every hit at its own scale, even under an unhit parent. -/
def forestHits (c : Nat → Nat) {n : Nat} (trees : List (Tree n)) (i : Nat) : Nat :=
  (trees.map (fun t => t.hits c i)).sum

def forestCharge (c : Nat → Nat) {n : Nat} (trees : List (Tree n)) : Nat :=
  tsum (fun i => c i * forestHits c trees i) n

theorem forestCharge_cons (c : Nat → Nat) {n : Nat} (t : Tree n) (ts : List (Tree n)) :
    forestCharge c (t::ts) = t.charge c + forestCharge c ts := by
  unfold forestCharge Tree.charge
  simp only [forestHits, List.map_cons, List.sum_cons, Nat.mul_add]
  exact tsum_add (fun i => c i * t.hits c i)
    (fun i => c i * (ts.map (fun x => x.hits c i)).sum) n

theorem forest_bound (c : Nat → Nat) (h0 : 1 ≤ c 0)
    (hm : ∀ i, c i ≤ c (i+1)) {n : Nat} (trees : List (Tree n)) :
    (trees.map Tree.score).sum ≤ ((trees.length * c n : Nat) : Int)
       + 2 * (forestCharge c trees : Int) := by
  induction trees with
  | nil => simp; omega
  | cons t ts ih =>
    have h := t.local_bound c h0 hm
    rw [forestCharge_cons, List.map_cons, List.sum_cons, List.length_cons,
        Nat.succ_mul, Int.natCast_add, Int.natCast_add]
    omega

theorem multiscale (c : Nat → Nat) (h0 : 1 ≤ c 0) (hm : ∀ i, c i ≤ c (i+1))
    {n : Nat} (trees : List (Tree n)) (ell b : Nat) (he : 1 ≤ ell) (hn : n ≤ 2*ell)
    (hroot : 4 * (trees.length * c n) ≤ b)
    (hl : (b : Int) < (trees.map Tree.score).sum) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ b ≤ 8 * ell * (c i * forestHits c trees i) := by
  apply Classical.byContradiction
  intro bad
  have pointwise : ∀ i, 1 ≤ i → i ≤ n → 8 * ell * (c i * forestHits c trees i) ≤ b := by
    intro i hi ht
    apply Nat.le_of_not_gt
    intro h
    exact bad ⟨i, hi, ht, Nat.le_of_lt h⟩
  have sumle : 8 * ell * forestCharge c trees ≤ n * b :=
    tsum_bound (fun i => c i * forestHits c trees i) n (8 * ell) b pointwise
  have h1 := Nat.le_trans sumle (Nat.mul_le_mul_right b hn)
  have ident : 8 * ell * forestCharge c trees = 2 * ell * (4 * forestCharge c trees) := by
    grind
  rw [ident] at h1
  have h2 : 4 * forestCharge c trees ≤ b := Nat.le_of_mul_le_mul_left h1 (by omega)
  have h3 := forest_bound c h0 hm trees
  omega

theorem sqrt_mono {a b : Nat} (h : a ≤ b) : a.sqrt ≤ b.sqrt := by
  apply Nat.le_of_not_gt
  intro hbad
  have hx := Nat.mul_le_mul (show b.sqrt.succ ≤ a.sqrt by omega)
    (show b.sqrt.succ ≤ a.sqrt by omega)
  have hy := Nat.sqrt_le a
  have hz := Nat.lt_succ_sqrt b
  omega

def cut (ell i : Nat) : Nat := (64^2 * 2^i * ell).sqrt

theorem cut_mono (ell i : Nat) : cut ell i ≤ cut ell (i+1) := by
  apply sqrt_mono
  exact Nat.mul_le_mul_right ell (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cut_zero (ell : Nat) (h : 1 ≤ ell) : 1 ≤ cut ell 0 := by
  have h' : 1 ≤ 64^2 * 2^0 * ell := by omega
  exact Nat.le_trans (show 1 ≤ Nat.sqrt 1 by decide) (sqrt_mono h')

/-- The squared threshold is exactly the integer test for k_d in the paper. -/
theorem dyadic_locator {n : Nat} (trees : List (Tree n)) (ell b : Nat) (he : 1 ≤ ell)
    (hn : n ≤ 2*ell) (hroot : 4 * (trees.length * cut ell n) ≤ b)
    (hl : (b : Int) < (trees.map Tree.score).sum) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧
      b^2 ≤ (8*64)^2 * ell^3 * 2^i * (forestHits (cut ell) trees i)^2 := by
  obtain ⟨i, h1, h2, h3⟩ :=
    multiscale (cut ell) (cut_zero ell he) (cut_mono ell) trees ell b he hn hroot hl
  refine ⟨i, h1, h2, ?_⟩
  let a := forestHits (cut ell) trees i
  have h4 := Nat.sqrt_le (64^2 * 2^i * ell)
  have h5 : cut ell i * cut ell i ≤ 64^2 * 2^i * ell := h4
  calc
    b^2 ≤ (8 * ell * (cut ell i * a))^2 := Nat.pow_le_pow_left h3 2
    _ = (8 * ell * a)^2 * (cut ell i * cut ell i) := by grind
    _ ≤ (8 * ell * a)^2 * (64^2 * 2^i * ell) := Nat.mul_le_mul_left _ h5
    _ = (8*64)^2 * ell^3 * 2^i * a^2 := by grind

/-- The d* inequality gives the root budget, using only the squared integers. -/
theorem root_budget (m n ell b : Nat)
    (h : (4*64)^2 * (m * 2^n)^2 * ell ≤ 2^n * b^2) :
    4 * (m * cut ell n) ≤ b := by
  have hc : cut ell n * cut ell n ≤ 64^2 * 2^n * ell := Nat.sqrt_le _
  have hsq : (4 * (m * cut ell n))^2 ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n) (show 0 < 2 by decide))
    calc
      _ = (2^n * (4*m)^2) * (cut ell n * cut ell n) := by grind
      _ ≤ (2^n * (4*m)^2) * (64^2 * 2^n * ell) := Nat.mul_le_mul_left _ hc
      _ = (4*64)^2 * (m * 2^n)^2 * ell := by grind
      _ ≤ _ := h
  apply Nat.le_of_not_gt
  intro hbad
  exact (Nat.not_lt_of_ge hsq) (Nat.pow_lt_pow_left hbad (by decide))

theorem integer_threshold (b D a : Nat) (hb : 0 < b) (hD : 0 < D)
    (h : b^2 ≤ D * a^2) : 1 + Nat.sqrt ((b^2-1)/D) ≤ a := by
  have hb2 : 0 < b^2 := Nat.pow_pos hb
  have h' : (b^2-1)/D < a^2 := (Nat.div_lt_iff_lt_mul hD).mpr (by rw [Nat.mul_comm]; omega)
  have hs := Nat.sqrt_le ((b^2 - 1)/D)
  apply Nat.le_of_not_gt
  intro hn
  have hu : a ≤ Nat.sqrt ((b^2 - 1)/D) := by omega
  have he := Nat.le_trans (Nat.mul_le_mul hu hu) hs
  rw [Nat.pow_two a] at h'
  omega

theorem normal_step (x y : Int) (b r : Nat)
    (hx : x ≤ (b : Int)) (hy : -(b : Int) ≤ y) (h : x = y + 2 * (r : Int)) :
    r ≤ b := by omega

open Lean.Grind in
theorem first_exit {A : Type} [AddCommGroup A] (v : A) (U Q E0 E1 : A → A)
    (hU : ∀ x y, U (x+y) = U x + U y) (hQ : ∀ x y, Q (x+y) = Q x + Q y) :
    Q (U v) = Q (U (E0 v)) +
      (Q (E1 (U (v - E0 v))) + Q (U (v - E0 v) - E1 (U (v - E0 v)))) := by
  rw [← hQ _ (U (v - E0 v) - E1 (U (v - E0 v))), ← hQ]
  have hx : E1 (U (v - E0 v)) + (U (v - E0 v) - E1 (U (v - E0 v))) =
    U (v - E0 v) := by rw [AddCommMonoid.add_comm, AddCommGroup.sub_add_cancel]
  rw [hx, ← hU, AddCommMonoid.add_comm (E0 v), AddCommGroup.sub_add_cancel]

open Lean.Grind in
theorem restored_addition {A : Type} [AddCommGroup A]
    (f g : A → A) (hg : ∀ x y, g (x+y) = g x + g y) (x y z : A) :
    let z' := z + f x
    let y' := y + g z'
    let z'' := z' - f x
    let y'' := y' - g z''
    z'' = z ∧ y'' = y + g (f x) := by
  dsimp
  rw [hg z (f x), AddCommGroup.add_sub_cancel, AddCommMonoid.add_comm (g z),
      ← AddCommMonoid.add_assoc, AddCommGroup.add_sub_cancel]
  exact ⟨rfl, rfl⟩

open Lean.Grind in
theorem correction_row {A : Type} [Ring A] (x y z p : A) (h : p=z ∨ x=y) :
    p*x - p*y + z*y = z*x := by grind

/-- End-to-end integer form of the nontruncated multiscale lemma.
The trees have 2^n leaves and |trees| * 2^n = G.
Only the upper leaf bound is needed; apply separately to the negated scores. -/
theorem threshold_at_some_scale {n : Nat} (trees : List (Tree n)) (ell b : Nat)
    (he : 1 ≤ ell) (hb : 0 < b) (hn : n ≤ 2*ell)
    (hd : (4 * 64)^2 * (trees.length * 2^n)^2 * ell ≤ 2^n * b^2)
    (hl : (b : Int) < (trees.map Tree.score).sum) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧
      1 + Nat.sqrt ((b^2 - 1) / ((8*64)^2 * ell^3 * 2^i)) ≤
      forestHits (cut ell) trees i := by
  obtain ⟨i, hi, hn', h⟩ := dyadic_locator trees ell b he hn (root_budget _ _ _ _ hd) hl
  have pos : 0 < (8*64)^2 * ell^3 * 2^i :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos he)) (Nat.pow_pos (by decide))
  exact ⟨i, hi, hn', integer_threshold _ _ _ hb pos h⟩

namespace OperatorAlgebra
open Lean.Grind

/-- Apply to endomorphisms with X=(a-1)P, Y=(a-1)Q and the primed versions
formed from the inverse of a. PQ=0 gives both annihilation hypotheses. -/
theorem rank_one_commutator {A : Type} [Ring A] (X Y X' Y' : A)
    (hx : (1 + X) * (1 + X') = 1) (hy : (1 + Y) * (1 + Y') = 1)
    (hxy : X * Y = 0) (hxy' : X' * Y' = 0) :
    (1+X)*(1+Y)*(1+X')*(1+Y') = 1 + Y*X' := by
  have f1 : (1+X)*(1+Y) = (1+X)+Y := by
    rw [Semiring.left_distrib, Semiring.mul_one, Semiring.right_distrib _ _ Y,
        Semiring.one_mul, hxy, Semiring.add_zero]
  have f2 : ((1+X)+Y)*(1+X') = (1+Y)+Y*X' := by
    rw [Semiring.right_distrib, hx, Semiring.left_distrib, Semiring.mul_one,
        Semiring.add_assoc]
  rw [f1, f2, Semiring.right_distrib, hy, Semiring.left_distrib,
      Semiring.mul_one, Semiring.mul_assoc, hxy', Semiring.mul_zero, Semiring.add_zero]

/-- A block identity valid even for noncommuting S and other matrix scalings. -/
theorem workspace_block {A : Type} [Ring A] (S T x y : A)
    (h1 : S*T=1) (h2 : T*S=1) :
    let x' := -y + S*x
    let y' := x - T*x'
    (x' + S*y', y') = (S*x, T*y) := by
  dsimp
  have e : x - T*(-y+S*x) = T*y := by
    rw [Semiring.left_distrib, ← Semiring.mul_assoc T S x, h2, Semiring.one_mul]
    grind
  rw [e, ← Semiring.mul_assoc S T y, h1, Semiring.one_mul]
  apply Prod.ext
  · dsimp; grind
  · rfl

end OperatorAlgebra

namespace LocalRepair
open Lean.Grind
attribute [local instance] Semiring.natCast

theorem power_mul {A : Type} [CommRing A] (x : A) (n m : Nat) :
    x^(n*m) = (x^n)^m := by
  induction m with
  | zero => simp [Semiring.pow_zero]
  | succ m ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

theorem linear_term {A : Type} [CommRing A] (x : A) (n : Nat) :
    ∃ t, (1+x)^n = 1+(n:A)*x+x^2*t := by
  induction n with
  | zero => exact ⟨0, by grind⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(n:A)+t+x*t,?_⟩
    rw [Semiring.pow_succ,ht,Semiring.natCast_succ]
    grind

theorem principal_power {A : Type} [CommRing A] (x : A) (p d : Nat) :
    ∃ t, (1+(p:A)*x)^(p^d) = 1 + (p:A)^(d+1)*t := by
  induction d with
  | zero => exact ⟨x, by simp [Semiring.pow_one]⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := linear_term ((p:A)^(d+1)*t) p
    refine ⟨t+(p:A)^d*t^2*u, ?_⟩
    rw [Nat.pow_succ, power_mul, ht, hu]
    rw [Semiring.pow_succ (p:A) (d+1),Semiring.pow_succ (p:A) d]
    grind

theorem unit_or_zero {A : Type} [CommRing A] (p d : Nat) (v z : A)
    (hchar : (p:A)^(d+1) = 0) (hu : ∃ t, z*t = 1) (hz : z^(p^d) = z)
    (hlocal : ∀ a : A, (∃ t, a = (p:A)*t) ∨ (∃ t, a*t=1))
    (hfrob : (∃ t, v^(p^d)-z^(p^d) = (p:A)*t) → ∃ t, v-z=(p:A)*t) :
    v^(p^d) = z ∨ ∃ t, (v^(p^d)-z)*t=1 := by
  rcases hlocal (v^(p^d)-z) with h | h
  · left
    obtain ⟨t, ht⟩ := hfrob (by rw [hz]; exact h)
    obtain ⟨b, hb⟩ := hu
    have hv : v = z * (1+(p:A)*(b*t)) := by grind
    obtain ⟨u, hpow⟩ := principal_power (b*t) p d
    rw [hv, CommSemiring.mul_pow, hz, hpow, hchar]
    grind
  · exact Or.inr h
end LocalRepair

namespace Digits

/-- The final unbounded digit is zero in the domain 0 <= x < product radices. -/
def weight : List Nat → Nat → Nat
  | [], x => x
  | r::rs, x => x%r + weight rs (x/r)

def noCarry : List Nat → Nat → Nat → Prop
  | [], _, _ => True
  | r::rs, x, y => x%r + y%r < r ∧ noCarry rs (x/r) (y/r)

def basesOK (rs : List Nat) := ∀ r ∈ rs, 2 ≤ r

theorem wt_zero (rs : List Nat) : weight rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [weight, ih]

theorem wt_one (rs : List Nat) (hv : basesOK rs) : weight rs 1 = 1 := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have hr : 1 < r := hv r (by simp)
    rw [weight, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, wt_zero, Nat.add_zero]

theorem digit_add (r x y : Nat) (hr : 0 < r) :
    let c := if r ≤ x%r + y%r then 1 else 0
    (x+y)/r = x/r + y/r + c ∧ (x+y)%r + r*c = x%r + y%r := by
  have hd := Nat.add_div (a:=x) (b:=y) hr
  have h1 := Nat.mod_add_div x r
  have h2 := Nat.mod_add_div y r
  have h3 := Nat.mod_add_div (x+y) r
  rw [hd, Nat.mul_add, Nat.mul_add] at h3
  exact ⟨hd, by omega⟩

/-- Equivalence between preserving digit weight and carrying nowhere, for every mixed radix. -/
theorem no_carry_iff (rs : List Nat) (hv : basesOK rs) (x y : Nat) :
    weight rs (x+y) ≤ weight rs x + weight rs y ∧
    (weight rs (x+y) = weight rs x + weight rs y ↔ noCarry rs x y) := by
  induction rs generalizing x y with
  | nil => simp [weight, noCarry]
  | cons r rs ih =>
    have hr : 2 ≤ r := hv r (by simp)
    have ht : basesOK rs := fun p hp => hv p (List.mem_cons_of_mem r hp)
    have hi := ih ht (x/r) (y/r)
    have hstep := digit_add r x y (by omega)
    by_cases h : r ≤ x%r + y%r
    · simp only [ite_eq_left h, Nat.mul_one] at hstep
      have hmore := (ih ht (x/r+y/r) 1).1
      rw [wt_one rs ht] at hmore
      simp only [weight, hstep.1, noCarry]
      omega
    · simp only [ite_eq_right h, Nat.mul_zero, Nat.add_zero] at hstep
      simp only [weight, hstep.1, hstep.2, noCarry, ← hi.2]
      omega

/-- An axis consists of a prime (or any positive generator with weight one)
and a radix a+1. -/
abbrev Axes := List (Nat × Nat)

def value : Axes → Nat → Nat
  | [], _ => 1
  | (p,r)::rest, x => p^(x%r) * value rest (x/r)

def radices (as' : Axes) := as'.map Prod.snd

theorem value_add (axes : Axes) (hv : basesOK (radices axes)) (x y : Nat)
    (hn : noCarry (radices axes) x y) :
    value axes (x+y) = value axes x * value axes y := by
  induction axes generalizing x y with
  | nil => simp [value]
  | cons axis axes ih =>
    obtain ⟨p,r⟩ := axis
    change basesOK (r :: radices axes) at hv
    change noCarry (r :: radices axes) x y at hn
    rw [noCarry] at hn
    have hr : 2 ≤ r := hv r (by simp)
    have ht : basesOK (radices axes) := fun a ha => hv a (List.mem_cons_of_mem _ ha)
    have h := digit_add r x y (by omega)
    simp only [ite_eq_right (Nat.not_le.mpr hn.1), Nat.mul_zero, Nat.add_zero] at h
    simp only [value, h.1, h.2, Nat.pow_add, ih ht _ _ hn.2]
    grind

theorem full_sum_no_carry (rs : List Nat) (hv : basesOK rs) (x y : Nat)
    (he : x+y+1 = rs.prod) : noCarry rs x y := by
  induction rs generalizing x y with
  | nil => trivial
  | cons r rs ih =>
    have hr : 2 ≤ r := hv r (by simp)
    have hp : 0 < r := by omega
    have ht : basesOK rs := fun a ha => hv a (List.mem_cons_of_mem _ ha)
    rw [List.prod_cons] at he
    have htpos : 0 < rs.prod := by
      by_cases h : rs.prod = 0
      · rw [h, Nat.mul_zero] at he; omega
      · omega
    have divs : (x+y)/r = rs.prod-1 ∧ (x+y)%r = r-1 := by
      apply (Nat.div_mod_unique hp).mpr
      have h : r * (rs.prod-1) + r = r * rs.prod := by
        rw [← Nat.mul_succ, show (rs.prod-1).succ = rs.prod by omega]
      omega
    have add := digit_add r x y hp
    by_cases hc : r ≤ x%r+y%r
    · simp only [ite_eq_left hc, Nat.mul_one] at add
      have hx := Nat.mod_lt x hp
      have hy := Nat.mod_lt y hp
      omega
    · simp only [ite_eq_right hc, Nat.add_zero] at add
      exact ⟨by omega, ih ht (x/r) (y/r) (by omega)⟩

theorem complement (axes : Axes) (hv : basesOK (radices axes)) (x : Nat)
    (hx : x < (radices axes).prod) :
    value axes x * value axes ((radices axes).prod-1-x) = value axes ((radices axes).prod-1) := by
  let y := (radices axes).prod-1-x
  have h : x + y + 1 = (radices axes).prod := by dsimp [y]; omega
  have h1 := value_add axes hv x y (full_sum_no_carry _ hv x y h)
  rw [show x+y = (radices axes).prod-1 by omega] at h1
  exact h1.symm


def generatorsOK (deg : Nat → Nat) (axes : Axes) : Prop :=
  ∀ u ∈ axes, 0 < u.1 ∧ deg u.1 = 1

def additiveDegree (deg : Nat → Nat) : Prop :=
  deg 1 = 0 ∧ ∀ a b, 0 < a → 0 < b → deg (a*b) = deg a + deg b

theorem eval_power (deg : Nat → Nat) (hd : additiveDegree deg) (p : Nat)
    (hp : 0 < p) (hp' : deg p = 1) (n : Nat) : deg (p^n) = n := by
  induction n with
  | zero => rw [Nat.pow_zero, hd.1]
  | succ n ih =>
    rw [Nat.pow_succ, hd.2 _ _ (Nat.pow_pos hp) hp, hp', ih]

theorem eval_pos (axes : Axes) (deg : Nat → Nat) (hv : generatorsOK deg axes) (x : Nat) :
    0 < value axes x := by
  induction axes generalizing x with
  | nil => exact Nat.zero_lt_one
  | cons axis axes ih =>
    obtain ⟨p, r⟩ := axis
    have h : 0 < p := (hv (p,r) (by simp)).1
    have ht : generatorsOK deg axes := fun a ha => hv a (List.mem_cons_of_mem _ ha)
    rw [value]
    exact Nat.mul_pos (Nat.pow_pos h) (ih ht _)

theorem eval_degree (axes : Axes) (deg : Nat → Nat) (hd : additiveDegree deg)
    (hv : generatorsOK deg axes) (hr : basesOK (radices axes)) (x : Nat)
    (hx : x < (radices axes).prod) :
    deg (value axes x) = weight (radices axes) x := by
  induction axes generalizing x with
  | nil =>
    change x < 1 at hx
    change deg 1 = x
    rw [hd.1]; omega
  | cons axis axes ih =>
    obtain ⟨p,r⟩ := axis
    have hp : 0 < p ∧ deg p = 1 := hv (p,r) (by simp)
    have ht : generatorsOK deg axes := fun u hu => hv u (List.mem_cons_of_mem _ hu)
    change basesOK (r :: radices axes) at hr
    have hr' : 2 ≤ r := hr r (by simp)
    have hb : basesOK (radices axes) := fun u hu => hr u (List.mem_cons_of_mem _ hu)
    change x < r * (radices axes).prod at hx
    have hl : x/r < (radices axes).prod :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hx)
    change deg (p^(x%r) * value axes (x/r)) = x%r + weight (radices axes) (x/r)
    rw [hd.2 _ _ (Nat.pow_pos hp.1) (eval_pos axes deg ht _), ih ht hb _ hl,
       eval_power deg hd p hp.1 hp.2]

/-- The two equivalences used in the correction polynomial. -/
theorem exact_mixed_product (axes : Axes) (deg : Nat → Nat) (hd : additiveDegree deg)
    (hv : generatorsOK deg axes) (hr : basesOK (radices axes))
    (x y : Nat) (hxy : x + y < (radices axes).prod) :
    (value axes x * value axes y = value axes (x+y) ↔ noCarry (radices axes) x y) ∧
    (noCarry (radices axes) x y ↔
       deg (value axes x) + deg (value axes y) = deg (value axes (x+y))) := by
  have he : noCarry (radices axes) x y ↔
       deg (value axes x) + deg (value axes y) = deg (value axes (x+y)) := by
    rw [eval_degree axes deg hd hv hr _ hxy, eval_degree axes deg hd hv hr x (by omega),
        eval_degree axes deg hd hv hr y (by omega), eq_comm]
    exact (no_carry_iff _ hr x y).2.symm
  refine ⟨⟨?_, ?_⟩, he⟩
  · intro hm
    apply he.mpr
    rw [← hm, hd.2 _ _ (eval_pos axes deg hv x) (eval_pos axes deg hv y)]
  · intro hc
    exact (value_add axes hr x y hc).symm

end Digits

namespace DivisorCounts

/-- Exact numerator and common denominator of H_n, with denominator n!. -/
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def numer : Nat → Nat
  | 0 => 0
  | n+1 => (n+1) * numer n + fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem harm_at_least (n : Nat) : 5 * fac (n+3) ≤ 3 * numer (n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let k := n + 3
    have h : 5 * fac k ≤ 3 * numer k := ih
    have h1 := Nat.mul_le_mul_left (k+1) h
    change 5 * ((k+1) * fac k) ≤ 3 * ((k+1) * numer k + fac k)
    calc
      _ = (k+1) * (5 * fac k) := by grind
      _ ≤ (k+1) * (3 * numer k) := h1
      _ = 3 * ((k+1) * numer k) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem fifth_step (n : Nat) :
    5^5 * (n+1)^2 * n^3 ≤ (5*n+2)^5 := by
  have expand : (5*n+2)^5 =
    5^5 * (n+1)^2 * n^3 + (1875*n^3 + 2000*n^2 + 400*n + 32) := by grind
  rw [expand]
  exact Nat.le_add_right _ _

/-- An integer proof of H_n^5 ≤ n^3, with the n=2 and n=3 transition included. -/
theorem harmonic_fifth (n : Nat) : numer n ^ 5 ≤ n^3 * fac n ^ 5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hsmall : n < 2
    · have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl <;> decide
    have hlarge : 5 * fac (n+1) ≤ 3 * numer (n+1) := by
      have hn : n+1 = n-2+3 := by omega
      rw [hn]
      exact harm_at_least _
    have h1 : (5*n+2) * numer (n+1) ≤ 5 * (n+1)^2 * numer n := by
      have id : (5*n+2) * numer (n+1) + 3 * numer (n+1)
          = 5 * (n+1)^2 * numer n + 5 * fac (n+1) := by
        rw [numer, fac]
        grind
      omega
    have hpos : 0 < (5*n+2)^5 := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      _ = ((5*n+2) * numer (n+1))^5 := (Nat.mul_pow _ _ _).symm
      _ ≤ (5 * (n+1)^2 * numer n)^5 := Nat.pow_le_pow_left h1 5
      _ = (5 * (n+1)^2)^5 * numer n ^ 5 := Nat.mul_pow _ _ _
      _ ≤ (5 * (n+1)^2)^5 * (n^3 * fac n ^ 5) := Nat.mul_le_mul_left _ ih
      _ = (5^5 * (n+1)^2 * n^3) * ((n+1)^8 * fac n ^ 5) := by grind
      _ ≤ (5*n+2)^5 * ((n+1)^8 * fac n ^ 5) := Nat.mul_le_mul_right _ (fifth_step n)
      _ = (5*n+2)^5 * ((n+1)^3 * fac (n+1)^5) := by rw [fac]; grind

/-- For a divisor d, t stands for tau(d), w for the common denominator divided by t. -/
structure Row where
  t : Nat
  w : Nat

def mass (xs : List Row) : Nat := (xs.map Row.w).sum
def moment (xs : List Row) : Nat := (xs.map (fun u => u.t^4)).sum
def valid (xs : List Row) (den : Nat) : Prop := ∀ u ∈ xs, u.t * u.w = den
def pair (a b : Row) : Row := ⟨a.t * b.t, a.w * b.w⟩

def axis : Nat → List Row
  | 0 => []
  | n+1 => ⟨n+1, fac n⟩ :: (axis n).map (pair ⟨1,n+1⟩)

def combine (ys : List Row) : List Row → List Row
  | [] => []
  | x::xs => (ys.map (pair x)) ++ combine ys xs

def box : List Nat → List Row
  | [] => [⟨1,1⟩]
  | k::ks => combine (box ks) (axis k)

def common (ns : List Nat) : Nat := (ns.map fac).prod

theorem common_pos (ns : List Nat) : 0 < common ns := by
  induction ns with
  | nil => decide
  | cons k ks ih => exact Nat.mul_pos (fac_pos k) ih

theorem mass_cons (x : Row) (xs : List Row) :
    mass (x::xs) = x.w + mass xs := by simp [mass]

theorem moment_cons (x : Row) (xs : List Row) :
    moment (x::xs) = x.t^4 + moment xs := by simp [moment]

theorem map_mass (x : Row) (ys : List Row) :
    mass (ys.map (pair x)) = x.w * mass ys := by
  induction ys with
  | nil => simp [mass]
  | cons y ys ih =>
    rw [List.map_cons, mass_cons, mass_cons y, Nat.mul_add, ih]
    rfl

theorem axis_mass (n : Nat) : mass (axis n) = numer n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [axis, mass_cons, map_mass, ih, numer, Nat.add_comm]

theorem axis_length (n : Nat) : (axis n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [axis, ih]

theorem axis_valid (n : Nat) : valid (axis n) (fac n) := by
  induction n with
  | zero => simp [axis, valid]
  | succ n ih =>
    intro u hu
    rw [axis, List.mem_cons] at hu
    rcases hu with h | h
    · rw [h]; rfl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    have h0 := ih v hv
    change 1 * v.t * ((n+1) * v.w) = (n+1) * fac n
    rw [← h0]
    grind

theorem combine_length (xs ys : List Row) :
    (combine ys xs).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [combine]
  | cons x xs ih =>
    rw [combine, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem combine_mass (xs ys : List Row) :
    mass (combine ys xs) = mass xs * mass ys := by
  induction xs with
  | nil => simp [combine, mass]
  | cons x xs ih =>
    rw [combine, mass_cons, Nat.add_mul]
    have hh : ∀ l r : List Row, mass (l ++ r) = mass l + mass r := by
      intro l r
      simp [mass]
    rw [hh, map_mass, ih]

theorem combine_valid {xs ys : List Row} {a b : Nat} (hx : valid xs a) (hy : valid ys b) :
    valid (combine ys xs) (a*b) := by
  induction xs with
  | nil => simp [combine, valid]
  | cons x xs ih =>
    intro u hu
    rw [combine, List.mem_append] at hu
    rcases hu with h | h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have h1 := hx x (by simp)
      have h2 := hy v hv
      change (x.t * v.t) * (x.w * v.w) = a * b
      rw [← h1, ← h2]
      grind
    · exact ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)) u h

theorem box_valid (ns : List Nat) : valid (box ns) (common ns) := by
  induction ns with
  | nil => simp [box, common, valid]
  | cons k ks ih => exact combine_valid (axis_valid k) ih

theorem box_size (ns : List Nat) : (box ns).length = ns.prod := by
  induction ns with
  | nil => rfl
  | cons k ks ih => rw [box, combine_length, ih, axis_length, List.prod_cons]

theorem box_harmonic (ns : List Nat) :
    (mass (box ns))^5 ≤ (box ns).length ^ 3 * (common ns)^5 := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    have com : common (n :: ns) = fac n * common ns := rfl
    rw [box, combine_mass, combine_length, axis_mass, axis_length, com, Nat.mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul (harmonic_fifth n) ih) (by grind)

theorem fifth_young (x y : Nat) : 5*x*y^4 ≤ x^5 + 4*y^5 := by
  by_cases h : y ≤ x
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have ident : (y+k)^5 + 4*y^5 =
        5*(y+k)*y^4 + (10*y^3*k^2 + 10*y^2*k^3 + 5*y*k^4 + k^5) := by grind
    rw [ident]
    exact Nat.le_add_right _ _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show x ≤ y by omega)
    have ident : x^5 + 4*(x+k)^5 =
        5*x*(x+k)^4 + (10*x^3*k^2 + 20*x^2*k^3 + 15*x*k^4 + 4*k^5) := by grind
    rw [ident]
    exact Nat.le_add_right _ _

theorem young_row (u : Row) (a b y : Nat) (hu : u.t * u.w = b) :
    5*a*b*y^4 ≤ a^5*b*u.t^4 + 4*y^5*u.w := by
  rw [← hu]
  have h := Nat.mul_le_mul_right u.w (fifth_young (a * u.t) y)
  calc
    _ = 5*(a*u.t)*y^4*u.w := by grind
    _ ≤ ((a*u.t)^5 + 4*y^5)*u.w := h
    _ = _ := by grind

theorem young_sum (xs : List Row) (a b y : Nat) (h : valid xs b) :
    5*a*b*y^4*xs.length ≤ a^5*b*moment xs + 4*y^5*mass xs := by
  induction xs with
  | nil => simp [mass, moment]
  | cons x xs ih =>
    have h1 := young_row x a b y (h x (by simp))
    have h2 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.length_cons, Nat.mul_succ, moment_cons, mass_cons,
        Nat.mul_add (a^5*b), Nat.mul_add (4*y^5)]
    omega

theorem mass_mono {xs ys : List Row} (h : xs.Sublist ys) : mass xs ≤ mass ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [mass_cons]; omega
  | cons_cons x _ ih => rw [mass_cons, mass_cons x]; omega

theorem mass_pos {xs : List Row} {b : Nat} (h : valid xs b) (hb : 0 < b)
    (hlen : 0 < xs.length) : 0 < mass xs := by
  cases xs with
  | nil => simp at hlen
  | cons u us =>
    have hx := h u (by simp)
    rw [mass_cons]
    have hp : u.w ≠ 0 := by
      intro he
      rw [he, Nat.mul_zero] at hx
      omega
    omega

/-- Integer Hölder inequality without importing a real-analysis library. -/
theorem weighted_holder (xs : List Row) (b : Nat) (h : valid xs b) (hb : 0 < b) :
    xs.length^5 * b^4 ≤ (mass xs)^4 * moment xs := by
  by_cases hlen : 0 < xs.length
  · let a := mass xs
    let s := xs.length
    have ha : 0 < a := mass_pos h hb hlen
    have hsum : 5*a*b*(s*b)^4*s ≤ a^5*b*moment xs + 4*(s*b)^5*a :=
      young_sum xs a b (s*b) h
    have eql : 5*a*b*(s*b)^4*s = a*b*(s^5*b^4) + 4*(s*b)^5*a := by grind
    have eqr : a^5*b*moment xs = a*b*(a^4*moment xs) := by grind
    rw [eql, eqr] at hsum
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hsum) (Nat.mul_pos ha hb)
  · rw [show xs.length = 0 by omega]; simp

/-- Uniformly over all lists of prime-power radices, every sublist containing
at least half of the exponent vectors satisfies D^13 <= (32 sum tau(d)^4)^5.
The application takes the divisors d <= m, with D = tau(v). -/
theorem moment_thirteen_fifths (ns : List Nat) (xs : List Row)
    (hs : xs.Sublist (box ns)) (hh : (box ns).length ≤ 2 * xs.length) :
    (box ns).length^13 ≤ (32 * moment xs)^5 := by
  let d := (box ns).length
  let b := common ns
  let a := mass xs
  have hb : 0 < b := common_pos ns
  have hv : valid xs b := fun u hu => box_valid ns u (hs.subset hu)
  have h1 : d^5*b^4 ≤ (32*moment xs)*a^4 := by
    calc
      _ ≤ (2 * xs.length)^5 * b^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 5)
      _ = 32 * (xs.length^5 * b^4) := by grind
      _ ≤ 32 * (a^4 * moment xs) := Nat.mul_le_mul_left _ (weighted_holder xs b hv hb)
      _ = _ := by grind
  have h2 : a^5 ≤ d^3 * b^5 :=
    Nat.le_trans (Nat.pow_le_pow_left (mass_mono hs) 5) (box_harmonic ns)
  change d^13 ≤ _
  by_cases hd : 0 < d
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n:=12) hd) (Nat.pow_pos (n:=20) hb))
    calc
      _ = (d^5*b^4)^5 := by grind
      _ ≤ ((32 * moment xs)*a^4)^5 := Nat.pow_le_pow_left h1 5
      _ = (32 * moment xs)^5 * (a^5)^4 := by grind
      _ ≤ (32 * moment xs)^5 * (d^3*b^5)^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4)
      _ = _ := by grind
  · rw [show d = 0 by omega]; simp

/-- The reciprocal-divisor estimate implies the exceptional threshold used in §6. -/
theorem large_tail (ns : List Nat) (xs : List Row)
    (hs : xs.Sublist (box ns)) (hh : (box ns).length ≤ 2 * xs.length)
    (H : Nat) (hD : H^30 < (box ns).length) :
    (box ns).length^2 * H^18 ≤ 32 * moment xs := by
  let d := (box ns).length
  have hm := moment_thirteen_fifths ns xs hs hh
  have h5 : (d^2 * H^18)^5 ≤ (32 * moment xs)^5 := by
    calc
      _ = d^10 * (H^30)^3 := by grind
      _ ≤ d^10 * d^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hD) 3)
      _ = d^13 := by grind
      _ ≤ _ := hm
  apply Nat.le_of_not_gt
  intro hn
  exact (Nat.not_lt_of_ge h5) (Nat.pow_lt_pow_left hn (by decide))

def rising (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n+k+1) * rising n k

theorem rising_step (n k : Nat) :
    (n+1) * rising (n+1) k = (n+k+1) * rising n k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    simp only [rising]
    calc
      _ = (n+1+k+1) * ((n+1) * rising (n+1) k) := by grind
      _ = _ := by rw [ih]; grind

theorem choose_sixteen (n : Nat) :
    (n+1)^4 ≤ rising n 15 / fac 15 := by
  apply (Nat.le_div_iff_mul_le (fac_pos 15)).mpr
  induction n with
  | zero => decide
  | succ n ih =>
    have h : (n+2)^4 ≤ (n+1)^3*(n+16) := by
      have ident : (n+1)^3*(n+16) =
        (n+2)^4 + (11*n^3+27*n^2+17*n) := by grind
      rw [ident]
      exact Nat.le_add_right _ _
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      _ = ((n+2)^4) * ((n+1)*fac 15) := by grind
      _ ≤ ((n+1)^3*(n+16)) * ((n+1)*fac 15) := Nat.mul_le_mul_right _ h
      _ = (n+16) * ((n+1)^4 * fac 15) := by grind
      _ ≤ (n+16) * rising n 15 := Nat.mul_le_mul_left _ ih
      _ = _ := (rising_step n 15).symm

/-- If c and d have no prime factor <= Z, multiplication by 1,...,Z gives
a disjoint family. Only the coprimality consequence is needed. -/
theorem rough_injective (Z a b c d : Nat) (ha : 0 < a) (hb : 0 < b)
    (haZ : a ≤ Z) (hbZ : b ≤ Z)
    (hc : ∀ u, 0 < u → u ≤ Z → Nat.Coprime u c)
    (hd : ∀ u, 0 < u → u ≤ Z → Nat.Coprime u d)
    (he : a*c=b*d) : a=b ∧ c=d := by
  have h1 : a ∣ b := (hd a ha haZ).dvd_of_dvd_mul_right (by rw [← he]; exact Nat.dvd_mul_right _ _)
  have h2 : b ∣ a := (hc b hb hbZ).dvd_of_dvd_mul_right (by rw [he]; exact Nat.dvd_mul_right _ _)
  have eq := Nat.dvd_antisymm h1 h2
  rw [← eq] at he
  exact ⟨eq, Nat.eq_of_mul_eq_mul_left ha he⟩

end DivisorCounts

/-- Squared and cleared finite-program inequality from Appendix A.7.
With t=lambda^r0 and j>=3, this is 2*b'*f^theta < k^theta for f>0. -/
theorem uniform_contraction (j A W sigma t f k : Nat)
    (h1 : (4*sigma)^(2*j) < W^(2*j)*A^(j+2))
    (hw : W ≤ t) (ht : 0 < t) (hf : 0 < f) (hk : A*f ≤ k) :
    (2*sigma*(t+W))^(2*j) * f^(j+2) < (W*t)^(2*j) * k^(j+2) := by
  have h : 2*sigma*(t+W) ≤ 4*sigma*t := by
    have h' := Nat.mul_le_mul_left (2*sigma) (show t+W ≤ t+t by omega)
    exact Nat.le_trans h' (by grind)
  calc
    _ ≤ (4*sigma*t)^(2*j) * f^(j+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = (4*sigma)^(2*j) * (t^(2*j) * f^(j+2)) := by rw [Nat.mul_pow]; grind
    _ < (W^(2*j)*A^(j+2)) * (t^(2*j) * f^(j+2)) :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (Nat.pow_pos ht) (Nat.pow_pos hf))
    _ = (W*t)^(2*j) * (A*f)^(j+2) := by rw [Nat.mul_pow W, Nat.mul_pow A]; grind
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)

/-- The exact shift chosen after the template index j is known. -/
theorem selected_shift (H j l : Nat) (hj : 0 < j) (lo : 2^l ≤ H) (hi : H < 2^(l+1)) :
    let d := l / (2*j)
    (2^d)^(2*j) ≤ H ∧ H < (2^(d+1))^(2*j) := by
  let d := l / (2*j)
  have hpos : 0 < 2*j := by omega
  have hu : l < (d+1)*(2*j) :=
    (Nat.div_lt_iff_lt_mul hpos).mp (show l/(2*j) < d+1 by omega)
  have hl : d*(2*j) ≤ l := Nat.div_mul_le_self _ _
  dsimp
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) lo,
          Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hu)⟩

/-- Enlargement never changes the residue test, since SW <= 9n. -/
theorem rescaled_window (n S : Nat) (hp : 0 < S) (hs : S ≤ n) :
    let W := (8*n + S - 1) / S
    8*n ≤ W*S ∧ W*S ≤ 9*n := by
  let W := (8*n + S - 1) / S
  have low := Nat.div_mul_le_self (8*n + S - 1) S
  have high : 8*n + S - 1 < (W+1)*S :=
    (Nat.div_lt_iff_lt_mul hp).mp (show (8*n + S - 1)/S < W+1 by omega)
  rw [Nat.succ_mul W S] at high
  dsimp [W] at high
  dsimp
  omega

end BlockSieve
