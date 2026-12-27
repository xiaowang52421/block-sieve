import BSV2.RAMAdvance

/-! Sparse pages: the stride affects only address length. The program
never initializes unused rows, and may start from arbitrary memory. -/
namespace BSV2.RAM.Factors
open Expr Boundary Sieve
variable {n v w k a B d t i j l p : ℕ} {m u s : Mem}

def stride (n : ℕ) := 4*n+5
def address (d n v : ℕ) := d+v*stride n
def span (n : ℕ) := (n+1)*stride n

theorem start_le (d n v : ℕ) : d ≤ address d n v := Nat.le_add_right _ _

theorem page_lt (d n : ℕ) (h : v < w) :
    address d n v + stride n ≤ address d n w := by
  unfold address
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem page_end (d : ℕ) (hv : v ≤ n) : address d n v+stride n ≤ d+span n :=
  page_lt d n (Nat.lt_succ_of_le hv)

theorem room (h : d+span n ≤ B) (hv : v ≤ n) : line (address d n v) v+4 ≤ B := by
  have he := (page_end d hv).trans h
  unfold line
  unfold stride at he
  omega

theorem zone (hv : v ≤ n) (hf : Keeps (address d n v) (4*v+5) m u) :
    Keeps d (span n) m u := by
  have h := page_end d hv
  unfold stride at h
  exact hf.subset (start_le ..) (by omega)

theorem separate (h : v ≠ w) (hf : Keeps (address d n v) (4*v+5) m u)
    (hv : v ≤ n) :
    Fixed m u (address d n w) n ∧ u (address d n w) = m (address d n w) := by
  rcases lt_or_gt_of_ne h with h|h
  · have he := page_lt d n h
    unfold stride at he
    exact ⟨fun _ _ _ => hf _ (Or.inr (by omega)),hf _ (Or.inr (by omega))⟩
  · have he := page_lt d n h
    unfold stride at he
    refine ⟨fun z _ hz => hf z (Or.inl ?_),hf _ (Or.inl (by omega))⟩
    unfold line at hz
    omega

theorem book_else (h : v ≠ w) (hf : Keeps (address d n v) (4*v+5) m u)
    (hv : v ≤ n) (hw : 0 < w) (hu : w ≤ n) (hb : Book m (address d n w) w k) :
    Book u (address d n w) w k := by
  obtain ⟨hs,he⟩ := separate h hf hv
  exact hb.fixed hs ((rank_bound hw k).trans hu) he

theorem current_else (h : v ≠ w) (hf : Keeps (address d n v) (4*v+5) m u)
    (hv : v ≤ n) (hw : 0 < w) (hu : w ≤ n) (ha : a ≤ w.factorization p)
    (hb : Current m (address d n w) w k p a)
    (hn : p = k+1) : Current u (address d n w) w k p a := by
  obtain ⟨hs,he⟩ := separate h hf hv
  refine hb.fixed hs (le_trans ?_ hu) he
  rcases eq_or_ne a 0 with h|h
  · simpa [h,used] using rank_bound hw k
  · have hp : p ∈ w.primeFactors := Finsupp.mem_support_iff.mpr (show w.factorization p ≠ 0 by omega)
    exact current_bound hw ⟨hp,by omega,by intro q _ hq; omega⟩ a

def pageE (i j l : ℕ) :=
  op .add (reg i) (op .mul (reg l) (op .add (op .mul (lit 4) (reg j)) (lit 5)))

theorem page_ok (m : Mem) (hi : s i = d) (hj : s j = n) (hl : s l = v)
    (hv : v ≤ n) (h : d+span n ≤ B) :
    Runs m s B 9 (address d n v) (pageE i j l) := by
  have hb := (page_end d hv).trans h
  unfold address stride at hb
  have he : 4*n+5 ≤ B := (Nat.le_add_left _ _).trans hb
  have hd := slot_ok m i hi (by omega : d ≤ B)
  have hu := slot_ok m l hl (by omega : v ≤ B)
  have hz := mul_ok (lit_ok m s (by omega : 4 ≤ B)) (slot_ok m j hj (by omega)) (by omega)
  exact add_ok hd (mul_ok hu (add_ok hz (lit_ok _ _ (by omega : 5 ≤ B)) he)
    (by omega)) (by omega)

end BSV2.RAM.Factors
