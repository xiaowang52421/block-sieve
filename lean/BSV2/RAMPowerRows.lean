import BSV2.RAMMultiples

/-! Power loops need no logarithm oracle. For p squared larger than m
there are at most three relevant powers; for smaller p a short capped
power computation suffices. -/
namespace BSV2.RAM.Sieve
open Expr Boundary
variable {n B i j l a p : ℕ} {s m : Mem}

def powers (n p : ℕ) := if p*p ≤ n.sqrt then 2*H n else 3

def capped (n p a : ℕ) := min (n+1) (p^a)

theorem capped_pos (hp : 0 < p) : 0 < capped n p a :=
  lt_min (Nat.succ_pos _) (pow_pos hp _)

theorem capped_dvd {v : ℕ} (hv : 0 < v) (hu : v ≤ n) : capped n p a ∣ v ↔ p^a ∣ v := by
  unfold capped
  rcases le_total (p^a) (n+1) with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    exact iff_of_false (fun hd => (show v < n+1 by omega).not_ge (Nat.le_of_dvd hv hd))
      (fun hd => (show v < p^a by omega).not_ge (Nat.le_of_dvd hv hd))

theorem enough_powers (hp : p.Prime) (hu : p^a ≤ n) : a ≤ powers n p := by
  unfold powers
  split
  · have h := (Nat.pow_le_pow_left hp.two_le a).trans
      (hu.trans (product_height (m:=n.sqrt) (H:=H n) rfl rfl).le)
    exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp h
  next hg =>
    by_contra! hh
    have hq : n.sqrt+1 ≤ p*p := by omega
    have hr := Nat.mul_le_mul hq hq
    rw [show p*p*(p*p) = p^4 by ring] at hr
    exact (Nat.lt_succ_sqrt n).not_ge (hr.trans ((Nat.pow_le_pow_right hp.pos hh).trans hu))

def boundE (i j l : ℕ) :=
  branch (op .lt (reg j) (op .mul (reg i) (reg i)))
    (lit 3) (op .mul (lit 2) (reg l))

theorem bound_ok (m : Mem) (hi : s i = p) (hj : s j = n.sqrt) (hl : s l = H n)
    (hn : 0 < n) (hp : p ≤ n.sqrt) (hw : (n+2)^3 ≤ B) :
    Runs m s B 9 (powers n p) (boundE i j l) := by
  have h1 := (scale_small hw).2.1
  have h2 := height_le hn
  have h3 := Nat.sqrt_le_self n
  have h4 := (Nat.mul_le_mul hp hp).trans (Nat.sqrt_le n)
  have x := slot_ok m i hi (show p ≤ B by omega)
  have t := lt_ok (slot_ok m j hj (by omega)) (mul_ok x x (by omega)) (by omega)
  unfold powers
  split
  next h =>
    rw [ite_eq_right (not_lt.mpr h)] at t
    exact no_ok t (lit 3) (mul_ok (lit_ok _ _ (show 2 ≤ B by omega))
      (slot_ok m l hl (by omega)) (by omega))
  next h =>
    exact (yes_ok t (by simp [Nat.lt_of_not_le h])
      (lit_ok _ _ (show 3 ≤ B by omega)) (op .mul (lit 2) (reg l))).mono (by decide)

def powerE (i j l : ℕ) :=
  fold (reg l) (lit 1) (op .min (nextE (i+2)) (op .mul (reg 0) (reg (j+2))))

theorem power_ok (m : Mem) (hi : s i = n) (hj : s j = p) (hl : s l = a)
    (hp : 0 < p) (hu : p ≤ n) (ha : a ≤ B) (hw : (n+2)^3 ≤ B) :
    Runs m s B (4+11*a) (capped n p a) (powerE i j l) := by
  have h := (scale_small hw).2.2
  have f := slot_ok m l hl ha
  have z : capped n p 0 = 1 := by simp [capped]
  refine (fold_ok (t':=8) f (lit_ok _ _ (by omega : 1 ≤ B)) ha (capped n p) z ?_).mono
    (le_of_eq (by ring))
  intro r _
  let u := push (push s r) (capped n p r)
  have hc : capped n p r ≤ n+1 := min_le_left _ _
  have ht : capped n p r * p ≤ B := (Nat.mul_le_mul hc (hu.trans (Nat.le_succ n))).trans
    (by rw [← sq]; exact (scale_small hw).1)
  have x := slot_ok m (i+2) (s:=u) hi (show n ≤ B by omega)
  have y := slot_ok m (j+2) (s:=u) hj (show p ≤ B by omega)
  have v := slot_ok m 0 (s:=u) (x:=capped n p r) rfl (show capped n p r ≤ B by omega)
  have o := op_min (add_ok x (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)) (mul_ok v y ht)
  unfold capped at o ⊢
  rw [cap_mul _ _ _ hp,← pow_succ] at o
  exact o

end BSV2.RAM.Sieve
