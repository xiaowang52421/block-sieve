import BSV2.LunaMovesHighPart

/-! Read a binary logarithm in constant word time from a base-power table.
The four cases select the leading nonzero base-`N` digit. -/
namespace BSV2.RAM.Lookup
open Expr
variable {m s : Mem} {B d i j l r N J x : ℕ}

def highE (i j l r : ℕ) :=
  branch (op .lt (reg r) (reg l)) (indexE i (reg r))
    (branch (op .lt (reg r) (highPowE l 2)) (highPartE i j l r 1)
      (branch (op .lt (reg r) (highPowE l 3))
        (highPartE i j l r 2) (highPartE i j l r 3)))

theorem high_ok (m s : Mem) (hN : N = 2^J) (hJ : 0 < J)
    (hu : x < N^4) (ha : d+(N+1) ≤ B) (hb : N^4 ≤ B)
    (logs : ArrayAt m d (N+1) (Nat.log 2))
    (hd : s i = d) (hj : s j = J) (hl : s l = N) (hr : s r = x) :
    Runs m s B 100 (Nat.log 2 x) (highE i j l r) := by
  have hn : 0 < N := by rw [hN]; positivity
  have hnB : N ≤ B := (show N ≤ N^4 by
    simpa only [pow_one] using Nat.pow_le_pow_right hn (by decide : 1 ≤ 4)).trans hb
  have h2 : N^2 ≤ B := (Nat.pow_le_pow_right hn (by decide : 2 ≤ 4)).trans hb
  have h3 : N^3 ≤ B := (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4)).trans hb
  have hxB : x ≤ B := hu.le.trans hb
  have vx := slot_ok m r hr hxB
  have test1 := lt_ok vx (slot_ok m l hl hnB) (by omega : 1 ≤ B)
  have test2 := lt_ok vx (highPow_ok m s hn hl h2) (by omega : 1 ≤ B)
  have test3 := lt_ok vx (highPow_ok m s hn hl h3) (by omega : 1 ≤ B)
  unfold highE
  by_cases h1 : x < N
  · simp only [h1, ite_true] at test1
    have hread := index_ok ha hd logs vx (h1.trans_le (Nat.le_succ N)) ((log_le x).trans hxB)
    exact (yes_ok test1 (by decide) hread _).mono (by omega)
  · simp only [h1, ite_false] at test1
    by_cases h2' : x < N^2
    · simp only [h2', ite_true] at test2
      have hp := highPart_ok m s hN hJ hn (by decide : 0 < 1) (by decide : 1 ≤ 3)
        hb ha hd hj hl hr (by simpa only [pow_one] using (show N ≤ x by omega)) h2' hxB logs
      exact (no_ok test1 _ (yes_ok test2 (by decide) hp _)).mono (by omega)
    · simp only [h2', ite_false] at test2
      by_cases h3' : x < N^3
      · simp only [h3', ite_true] at test3
        have hp := highPart_ok m s hN hJ hn (by decide : 0 < 2) (by decide : 2 ≤ 3)
          hb ha hd hj hl hr (by omega : N^2 ≤ x) h3' hxB logs
        exact (no_ok test1 _ (no_ok test2 _ (yes_ok test3 (by decide) hp _))).mono (by omega)
      · simp only [h3', ite_false] at test3
        have hp := highPart_ok m s hN hJ hn (by decide : 0 < 3) (by decide : 3 ≤ 3)
          hb ha hd hj hl hr (by omega : N^3 ≤ x) hu hxB logs
        exact (no_ok test1 _ (no_ok test2 _ (no_ok test3 _ hp))).mono (by omega)

end BSV2.RAM.Lookup


