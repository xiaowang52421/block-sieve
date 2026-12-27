import BSV2.AppendixProductPreparation

/-! Inverse scaling and mirrored row lookup. A guard on each index
is required for the at most two overlapping contributions. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A r₀ α α' g₀ : ℕ}
variable {en ec ei ej eA el ea ep : Expr}
variable {tn tc ti tj tA tl ta tp : ℕ}
variable {ed ez : Expr} {td : ℕ}

def mirrorE (n i d : Expr) := op .add (op .mul i n) (op .mod (op .sub n d) n)
def pickE (b k : ℕ) (z a n c i d j : Expr) :=
  branch (op .lt d n)
    (branch (op .lt j c)
      (mulE b k (broadcast k z) (fetch a c (mirrorE n i d) j)) (zeroE k))
    (zeroE k)

theorem mirror_lt (d : ℕ) (hi : i<q) (hn : 0<n) :
    i*n+(n-d)%n < q*n := linear_lt hi (Nat.mod_lt _ hn)

theorem mirror_ok (hn : Runs m s B 1 n en) (hi : Runs m s B 1 i ei)
    (hd : Runs m s B td d ed) (hi' : i<q) (hp : 0<n) (hb : q*n≤B) :
    Runs m s B (td+9) (i*n+(n-d)%n) (mirrorE en ei ed) := by
  have h := (mirror_lt d hi' hp).le.trans hb
  exact (add_ok (mul_ok hi hn (by omega)) (mod_ok (sub_ok hn hd) hn hp) h).mono (by omega)

theorem pick_ok [NeZero b] (hs : Space b L B) (hk : s k=L)
    (hx : Stored m a (q*n) c X) (ha : a+q*n*c≤B)
    (hp : 0<n) (hr : 0<c) {ξ : ZMod b}
    (hz : Runs m s B 1 ξ.val ez) (h₁ : Runs m s B 1 a ea)
    (hn : Runs m s B 1 n en) (hc : Runs m s B 1 c ec) (hi : Runs m s B 1 i ei)
    (hd : Runs m s B td d ed) (hj : Runs m s B tj j ej) (hi' : i<q) :
    Gets m s B (2*td+2*tj+32+mixCost b)
      (lookup2 n c (reverseRows n (fun _ => ξ) X i) d j)
      (pickE b k ez ea en ec ei ed ej) := by
  have h := hp.trans_le (result_le hn)
  have h₂ := lt_ok hd hn h
  have h₃ := lt_ok hj hc h
  have h₄ := zeroE_ok hs hk m
  unfold lookup2 pad
  by_cases hd' : d<n
  · rw [ite_eq_left hd'] at h₂ ⊢
    by_cases hj' : j<c
    · rw [ite_eq_left hj'] at h₃ ⊢
      have h₅ := mirror_ok hn hi hd hi' hp
        ((Nat.le_mul_of_pos_right _ hr).trans (by omega))
      have h₆ := fetch_ok hs hx ha h₁ hc h₅ hj (mirror_lt d hi' hp) hj'
      have h₇ := mulE_ok hs hk (broadcast_gets hs hk hz) h₆
      exact (Gets.yes h₂ one_ne_zero (Gets.yes h₃ one_ne_zero h₇ _) _).mono (by omega)
    rw [ite_eq_right hj'] at h₃ ⊢
    exact (Gets.yes h₂ one_ne_zero (Gets.no h₃ _ h₄) _).mono (by omega)
  rw [ite_eq_right hd'] at h₂ ⊢
  exact (Gets.no h₂ _ h₄).mono (by omega)


end BSV2.Appendix.Product.Machine
