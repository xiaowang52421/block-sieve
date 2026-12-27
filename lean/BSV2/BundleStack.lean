import BSV2.BundleForest

/-! Each explicit stack frame is encoded in one bounded word. The
height word at p is followed by entries at p+1,...,p+q. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
variable {n b v D p B i q t j r : ℕ} {m s w : Mem} {u : Node} {f : Forest}

def radix (n : ℕ) := 3*n+1
def pack (n : ℕ) (u : Node) := u.level+radix n*(u.tail+radix n*u.shift)
def room (n : ℕ) := 1+2*n

structure Regular (n v : ℕ) : Prop extends Ordinary n v where
  small : ∀ i, i < degree v → exponent v (i+1) ≤ 80*ell n
  le : v ≤ n

theorem of_regular {W : ℕ} (hv : v ∈ Boundary.regular n n.sqrt W (H n) (ell n)) :
    Regular n v :=
  ⟨ordinary_of_regular hv,fun _ hi => (Boundary.mem_regular.mp hv).2.2 _ (prime_next hi).1,
    Boundary.v_le rfl (Boundary.mem_regular.mp hv).1⟩

structure Fit (n b v D p B : ℕ) : Prop where
  large : Large n b
  reg : Regular n v
  word : (n+2)^6 ≤ B
  left : D+1+4*n+4 ≤ p
  right : p+room n ≤ B

def Stack (n p q : ℕ) (f : Forest) (m : Mem) :=
  m p = q ∧ ArrayAt m (p+1) q (fun i => pack n (f i))

theorem Stack.right (h : Stack n p q f m) {a k : ℕ} (hk : Keeps a k m w) (ha : a+k ≤ p) :
    Stack n p q f w :=
  ⟨(hk _ (Or.inr ha)).trans h.1,h.2.right hk (by omega)⟩

theorem radix_pos (n : ℕ) : 0 < radix n := Nat.succ_pos _

theorem pack_bound (hu : u.level < radix n) (hc : u.tail < radix n) (hs : u.shift < radix n) :
    pack n u < radix n^3 := by
  have inner : u.tail+radix n*u.shift < radix n^2 := by
    have h := Nat.mul_le_mul_left (radix n) hs
    rw [Nat.mul_succ,← sq] at h
    omega
  have h := Nat.mul_le_mul_left (radix n) inner
  rw [Nat.mul_succ,← pow_succ'] at h
  change _ < radix n^(2+1)
  unfold pack
  omega

theorem pack_bounds (l : Large n b) (hv : v ≤ n) (h : Node.Sound n v u) :
    u.level < radix n ∧ u.tail < radix n ∧ u.shift < radix n := by
  obtain ⟨hi,hc,ho⟩ := h.bounds l hv
  unfold radix
  omega

theorem packet_fits (hw : (n+2)^6 ≤ B) : radix n^3 ≤ B := by
  have h : radix n ≤ (n+2)^2 := by unfold radix; nlinarith [Nat.zero_le n]
  exact (Nat.pow_le_pow_left h 3).trans ((pow_mul (n+2) 2 3) ▸ hw)

theorem low (hw : (n+2)^6 ≤ B) : radix n ≤ B :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (packet_fits hw)

theorem fits (hw : (n+2)^6 ≤ B) (l : Large n b) (hv : v ≤ n) (h : Node.Sound n v u) :
    pack n u ≤ B := by
  obtain ⟨hi,hc,ho⟩ := pack_bounds l hv h
  exact (pack_bound hi hc ho).le.trans (packet_fits hw)

theorem decode (l : Large n b) (hv : v ≤ n) (h : Node.Sound n v u) :
    pack n u % radix n = u.level ∧ pack n u / radix n % radix n = u.tail ∧
      pack n u / radix n / radix n = u.shift := by
  obtain ⟨hi,hc,_⟩ := pack_bounds l hv h
  simp only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (radix_pos _),Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hc,Nat.zero_add,and_self]

theorem Fit.n_le (h : Fit n b v D p B) : n+2 ≤ B :=
  (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans h.word

theorem Fit.page (h : Fit n b v D p B) : D+1+4*n+4 ≤ B := by
  have := h.right; have := h.left; omega

theorem Fit.size (h : Fit n b v D p B) : 2*n+1 ≤ B := by
  have := h.right; unfold room at this; omega

theorem book_left (h : Factors.Book m D v v) (hv : 0<v) (hl : v≤n)
    (hk : Keeps p q m w) (hp : D+1+4*n+4 ≤ p) : Factors.Book w D v v := by
  have hf : Factors.Fixed m w D n := by
    intro z _ hh
    unfold Factors.line at hh
    exact hk _ (Or.inl (by omega))
  exact h.fixed hf ((Factors.rank_bound hv v).trans hl) (hk _ (Or.inl (by omega)))

end BSV2.RAM.Packets
