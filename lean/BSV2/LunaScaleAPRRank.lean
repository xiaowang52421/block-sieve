import BSV2.SeedDesign
import BSV2.SeedPeriod

/-! The seed's minimal-polynomial degree divides the chosen field degree.
The divisibility uses the Frobenius fixed-point criterion. -/
namespace BSV2.Seed
open Supply Polynomial
variable {p L : ℕ} [hp : Fact p.Prime]

theorem rank_dvd_degree (hL : 0 < L) : rank p L ∣ degree p L := by
  let _ := Fintype.ofFinite (GaloisField p (degree p L))
  obtain ⟨hj,x,hx,he⟩ := (seed_ok (p:=p) hL).1
  have hf : x^(p^(degree p L)) = x :=
    (power_test hj hx _).mpr (order_dvd hp.out L)
  have hd := (degree_period x (degree p L)).mpr hf
  unfold rank
  rw [he]
  exact hd

theorem rank_degree_bounds (hL : 0 < L) :
    0 < rank p L ∧ rank p L ∣ degree p L ∧
      rank p L ≤ degree p L ∧ rank p L ≤ 18*(L+1)^2 := by
  have hd := rank_dvd_degree (p:=p) hL
  have hb := rank_bounds (p:=p) hL
  exact ⟨hb.1,hd,Nat.le_of_dvd (degree_bounds p hL).1 hd,hb.2⟩

end BSV2.Seed
