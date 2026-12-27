import BSV2.RadixBounds

/-! Extracting any coefficient, including the part contributed by the
preceding word. All calculations up to the last cast are natural numbers. -/
namespace BSV2.Radix
open Finset
variable {ι : Type*} {R W q r A : ℕ} {s : Finset ι} {x y e : ι → ℕ}

theorem carry (a b z q : ℕ) (hr : r < W) :
    (if a%W+b%W=r then (if a/W+b/W=q then z else 0) else 0) +
    (if 0<q then (if a%W+b%W=W+r then (if a/W+b/W=q-1 then z else 0) else 0) else 0) =
      if a+b=q*W+r then z else 0 := by
  have hw : 0<W := by omega
  have hu := Nat.mod_lt a hw
  have hv := Nat.mod_lt b hw
  have eq : (a/W+b/W)*W+(a%W+b%W)=a+b := by
    rw [Nat.add_mul,Nat.mul_comm (a/W),Nat.mul_comm (b/W)]
    have := Nat.div_add_mod a W
    have := Nat.div_add_mod b W
    omega
  have hc := BSV2.Dyadic.carry_iff (c:=a/W+b/W) (d:=q) (w:=a%W+b%W) (by omega) hr
  rw [eq] at hc
  split_ifs <;> omega

def coefficient (s : Finset ι) (x y e : ι → ℕ) (t : ℕ) :=
  ∑ p ∈ s ×ˢ s, if e p.1+e p.2=t then x p.1*y p.2 else 0

theorem Light.recover (h : Light R A s x y) (e : ι → ℕ) (q : ℕ) (hr : r < W) :
    atDigit R (overlap R W (exactRow R W s x y e) q) r =
      coefficient s x y e (q*W+r) := by
  have hw : 0<W := by omega
  rw [overlap,(h.lower e W q).2.sum (h.upper hw e q).2 h.room,at_mod _ hr]
  have hh (a t : ℕ) :
      atDigit R (exactRow R W s x y e a) t =
        ∑ p ∈ s ×ˢ s, if degree W e p=t then mass W x y e a p else 0 :=
    sparse_digit h.room ((mass_le ..).trans_lt h.both) _ _
  by_cases hq : 0<q
  · rw [ite_eq_left hq,at_div,hh,hh,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have c := carry (e p.1) (e p.2) (x p.1*y p.2) q hr
    rw [ite_eq_left hq] at c
    exact c
  · rw [ite_eq_right hq,digit_zero,Nat.add_zero,hh]
    refine sum_congr rfl fun p _ => ?_
    have c := carry (e p.1) (e p.2) (x p.1*y p.2) q hr
    rw [ite_eq_right hq,Nat.add_zero] at c
    exact c

theorem Light.coeff (h : Light R A s x y) (e : ι → ℕ) (hW : 0 < W) (i : ℕ) :
    atDigit R (overlap R W (exactRow R W s x y e) (i/W)) (i%W) =
      coefficient s x y e i := by
  rw [h.recover e _ (Nat.mod_lt _ hW),Nat.mul_comm (i/W),Nat.div_add_mod]

end BSV2.Radix
