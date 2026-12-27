import BSV2.DirectDivisors

/-! Layout common to both branches. Preservation of every read-only
object when an individual exceptional coefficient is posted. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit
open Prefix (capacity)
variable {n b v D B a r w x y W : ℕ} {m u : Mem} {F G : ℕ → ZMod b} {mode : Bool}

structure Site (n b D a r w B : ℕ) : Prop where
  large : Large n b
  word : (n+2)^6 ≤ B
  page : D+1+4*n+4 ≤ a
  trim : r+packetLimit n ≤ a
  cells : a+capacity n ≤ w
  scratch : w+scratchSize n ≤ B

namespace Site
variable (z : Site n b D a r w B)
include z

theorem bounds : n+2 ≤ B ∧ w ≤ B ∧ a+capacity n ≤ B ∧ r+packetLimit n ≤ B ∧
    D+1+4*n+4 ≤ B := by
  have h := z.scratch
  have i := z.cells
  have j := z.trim
  have d := z.page
  omega

theorem modFits : ModFits b B := by
  have he : b ≤ n := z.large.ring.trans ((height_le (Nat.sqrt_pos.mp z.large.sqrt_pos)).trans
    (Nat.sqrt_le_self n))
  unfold ModFits
  exact (show b*b+2*b ≤ (n+2)^2 by nlinarith).trans
    ((Nat.pow_le_pow_right (by omega : 0<n+2) (by decide : 2≤6)).trans z.word)

theorem zone (h : Regular n v) : Zone n b v D a r w B := by
  have hc := z.cells
  have hd := z.page
  refine ⟨⟨z.large,h,z.word,?_,?_⟩,hd,z.trim,hc⟩
  · unfold stackBase; omega
  · simpa only [stackBase,Nat.add_assoc,scratchSize] using z.scratch

theorem asPage (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W) :
    Page n v D B m :=
  ⟨Boundary.v_pos hv,Boundary.v_le rfl hv,d.book,z.bounds.2.2.2.2⟩

theorem preserve (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W)
    (hk : Keeps a (capacity n) m u) (ha : Prefix.Account b n a u) :
    Data mode n v D x y a r F G u := by
  have hp := z.asPage d hv
  refine ⟨book_left d.book hp.pos hp.le hk z.page,?_,d.second.left hk d.before,
    d.small,d.before,ha,ArrayAt.left d.trim hk z.trim⟩
  have ht := d.first
  unfold Supplied at ht ⊢
  split at ht
  · next h => rwa [ite_eq_left h]
  · next h => rw [ite_eq_right h]; exact ⟨ht.1,ht.2.1.left hk ht.1,ht.2.2⟩

end Site
end BSV2.RAM.Packets
