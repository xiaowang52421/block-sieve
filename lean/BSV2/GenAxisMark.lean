import BSV2.GenTickOdd
import BSV2.AxisSupply
import BSV2.GenGeo
import BSV2.GenPhase

/-! Recover a CRT idempotent by a search of length q, not of
length N. Only the short cofactor multiplier is searched. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Supply Seed
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p d : ℕ} [hp : Fact p.Prime] {L n S : A → ℕ}

namespace Mark
variable {N q a v : ℕ}

theorem agree (ha : a%q=1) (hv : v<N) (hd : N ∣ v*q) : (a*v)%N=v := by
  obtain ⟨r,hr⟩ := hd
  have he : a=1+q*(a/q) := by rw [← ha,Nat.mod_add_div]
  have h : a*v=v+N*(r*(a/q)) := by
    rw [← Nat.mul_assoc N,← hr]
    conv => lhs; rw [he]
    ring
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]

theorem unique (ha : a%q=1) (hv : v%q=1)
    (hl : a<N) (hr : v<N) (h : N∣a*q) (g : N∣v*q) : a=v := by
  rw [← agree hv hl h,Nat.mul_comm,agree ha hr g]

noncomputable def recover (N q : ℕ) :=
  N/q * Seed.locate q (fun j => (N/q*j)%q=1)

theorem exact_mark (hq : 0<q) (h : q ∣ N) (hv : v%q=1) (hl : v<N)
    (hd : N∣v*q) : recover N q = v := by
  have e := Nat.div_mul_cancel h
  have hp : 0<N/q := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hl) h) hq
  obtain ⟨t,ht⟩ := hd
  have ht' : N/q*t=v := by
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [Nat.mul_right_comm,e,ht]
  have he : t<q := (Nat.mul_lt_mul_left hp).mp (by rw [ht',e];exact hl)
  obtain ⟨hc,hc'⟩ := Seed.locate_ok (P:=fun j => (N/q*j)%q=1) ⟨t,he,by rw [ht',hv]⟩
  apply unique hc' hv ((Nat.mul_lt_mul_of_pos_left hc hp).trans_eq e) hl
  · rw [Nat.mul_right_comm,e]
    exact dvd_mul_right ..
  exact ⟨_,ht⟩

theorem idempotent {J : Type} [Fintype J] [DecidableEq J] (M : Moduli J N) (i : J) :
    recover N (M.q i) = (M.idempotent i).val :=
  exact_mark (M.prime i).pos (M.divides i) ((M.residue i i).trans (ite_eq_left rfl))
    (M.idempotent i).isLt (M.idempotent_kills i)

theorem generate (cn : Calc Γ n) (cq : Calc Γ S) (hs : Short Γ.toFrame S)
    (hq : ∀ x, 0<S x) : Calc Γ (fun x => recover (n x) (S x)) := by
  have cv := cn.quot cq hq
  apply cv.mul
  apply cq.locate hs
  intro B Δ f t j cj _
  exact (((cv.scope t).mul cj).rem (cq.scope t) (fun _ => hq _)).test (.const 1)

end Mark

end BSV2.RAM.Gen
