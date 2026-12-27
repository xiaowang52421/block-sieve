import BSV2.BundleFetch

/-! Random access to a factor page from the decoded frame. The same
page interface is used for root enumeration and exception handling. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle Prefix
variable {n b v D p B q t i j k z : ℕ} {m s : Mem} {u : Node} {e : Expr}

structure Page (n v D B : ℕ) (m : Mem) : Prop where
  pos : 0<v
  le : v≤n
  book : Factors.Book m D v v
  room : D+1+4*n+4 ≤ B

theorem Fit.asPage (h : Fit n b v D p B) (hp : Factors.Book m D v v) :
    Page n v D B m := ⟨h.reg.pos,h.reg.le,hp,h.page⟩

namespace Page
variable (h : Page n v D B m)
include h

theorem small : n+2 ≤ B := by have := h.room; omega
theorem depth : degree v ≤ n := (Factors.card_le h.pos).trans h.le

theorem length (hD : s j = D) : Runs m s B 2 (degree v) (load (reg j)) := by
  have hd := h.room
  have he := h.book.count
  rw [rank_full] at he
  exact read_ok (slot_ok _ _ hD (by omega)) he (h.depth.trans (by omega))

theorem field (hD : s 3 = D) (hi : Runs m s B t i e) (hd : i ≤ degree v)
    (hk : k < 4) (he : m (Factors.line D i+k)=z) (hz : z ≤ n) :
    Runs m s B (t+9) z (fieldE k e) := by
  have hr := h.room
  have hh := h.depth
  unfold Factors.line at he
  have P := slot_ok m 3 hD (by omega : D ≤ B)
  have A := add_ok P (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have M := mul_ok (lit_ok _ _ (by omega : 4 ≤ B)) hi (by omega)
  have W := add_ok (add_ok A M (by omega)) (lit_ok _ _ (by omega : k ≤ B)) (by omega)
  exact (read_ok W he (by omega)).mono (by omega)

theorem product (hD : s 3 = D) (hi : Runs m s B t i e) (hd : i ≤ degree v) :
    Runs m s B (t+9) (part v i) (fieldE 0 e) :=
  h.field hD hi hd (by decide) (book_row h.book h.pos hd).product
    ((Factors.prefix_le h.pos _).trans h.le)

theorem count (hD : s 3 = D) (hi : Runs m s B t i e) (hd : i ≤ degree v) :
    Runs m s B (t+9) (Boundary.tau (part v i)) (fieldE 1 e) :=
  h.field hD hi hd (by decide) (book_row h.book h.pos hd).divisors
    ((Factors.count_le h.pos _).trans h.le)

theorem base_le (hi : i < degree v) : prime v (i+1) ≤ n :=
  (Nat.le_of_dvd h.pos (Nat.mem_primeFactors.mp (prime_next hi).1).2.1).trans h.le

theorem power_le (hi : i < degree v) : exponent v (i+1) ≤ n :=
  (Factors.exponent_le h.pos (part_after hi).prime).le.trans h.le

theorem factor (hD : s 3 = D) (hi : Runs m s B t (i+1) e) (hd : i < degree v) :
    Runs m s B (t+9) (prime v (i+1)) (fieldE 2 e) :=
  h.field hD hi hd (by decide) (book_row h.book h.pos hd).prime (h.base_le hd)

theorem power (hD : s 3 = D) (hi : Runs m s B t (i+1) e) (hd : i < degree v) :
    Runs m s B (t+9) (exponent v (i+1)) (fieldE 3 e) :=
  h.field hD hi hd (by decide) (book_row h.book h.pos hd).exponent (h.power_le hd)

end Page
end BSV2.RAM.Packets
