import BSV2.AppendixGridPacks

/-! Reuse the same ledger, map and scratch for every pack. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Batch
open Boundary Moves
variable {W : ℕ}
variable {J : Finset (Fin G)} {S : Finset (Address I)} {hs : eligible S Jᶜ}
variable {P : Bank.Plan b} {o₁ o₂ z R : ℕ} {p : Bool} {X Y : Packs I b e r L}

structure Room (P : Bank.Plan b) (C : Radix.Letters I) (Q : Pairs I)
    (hs : eligible S Jᶜ) (B e r L o₁ o₂ a u z R : ℕ) : Prop where
  space : Planes.Space b L B
  lanes : 0<L
  rank : e ≤ B
  count : r ≤ B
  cache : P.stop ≤ u
  first : o₁+storage (total I) ≤ u
  second : o₂+storage (total I) ≤ u
  index : a+mapSize (total I) ≤ u
  data : u+span r L e (total I) ≤ z
  fits : z+e*total I+total I+R ≤ B
  frontWidth : Score.readyWidth P (Sweep.front C Q J) R
  rearWidth : Score.readyWidth P (Sweep.rear C Q hs) R

namespace Room
variable (env : Room P C Q hs B e r L o₁ o₂ a u z R)
include env

theorem row (i : Pack r L) :
    base u e (total I) i.val+e*total I ≤ z := (base_end ..).trans env.data

theorem sweep [NeZero b] (i : Pack r L) :
    Sweep.Room P C Q hs B e (width r L i.val) o₁ o₂ a (base u e (total I) i.val)
      z (z+e*total I) R := by
  have hv : S.card ≤ total I := card_le_univ _
  have h₀ : u ≤ base u e (total I) i.val := Nat.le_add_right ..
  exact ⟨width_space env.space _ _,env.rank,env.cache.trans h₀,
    env.first.trans h₀,env.second.trans h₀,env.index.trans h₀,env.row i,
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _,env.fits,env.frontWidth,env.rearWidth⟩

end Room

structure Through (P : Bank.Plan b) (C : Radix.Letters I) (Q : Pairs I)
    (hs : eligible S Jᶜ) (o₁ o₂ v a u z R : ℕ) (m : Mem)
    (Y : Packs I b e r L) (i : ℕ) (w : Mem) : Prop where
  protect : Bank.Protect z (e*total I+total I+R) u (i*(e*total I)) m w
  ready : P.ready w
  tables : Sweep.Stored C Q hs w o₁ o₂ v a
  outputs : ∀ j : Pack r L, j.val < i → Physical C w (base u e (total I) j.val) (Y j)

namespace Through
variable {w' : Mem}

theorem start (hr : P.ready m) (ht : Sweep.Stored C Q hs m o₁ o₂ v a) :
    Through P C Q hs o₁ o₂ v a u z R m Y 0 m :=
  ⟨fun _ _ _ => rfl,hr,ht,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem input (env : Room P C Q hs B e r L o₁ o₂ a u z R)
    (i : Pack r L) (hi : Through P C Q hs o₁ o₂ v a u z R m Y i.val w)
    (hx : Stored C m u X) : Physical C w (base u e (total I) i.val) (X i) := by
  have ht := env.row i
  refine (hx i).transfer ?_
  intro j hj
  exact hi.protect _ (Or.inl (by omega)) (Or.inr (by unfold base;omega))

theorem advance (env : Room P C Q hs B e r L o₁ o₂ a u z R) (i : Pack r L)
    (hi : Through P C Q hs o₁ o₂ v a u z R m Y i.val w)
    (hk : Sweep.Frozen (base u e (total I) i.val) z (z+e*total I)
      e (total I) S.card R w w')
    (hr : P.ready w') (ht : Sweep.Stored C Q hs w' o₁ o₂ v a)
    (hy : Physical C w' (base u e (total I) i.val) (Y i)) :
    Through P C Q hs o₁ o₂ v a u z R m Y (i.val+1) w' := by
  have hv := Nat.mul_le_mul_left e (show S.card ≤ total I from card_le_univ _)
  refine ⟨?_,hr,ht,?_⟩
  · intro j hj h
    rw [Nat.succ_mul] at h
    rw [hk _ (by unfold base;omega) (by omega) (by omega),hi.protect _ hj (by omega)]
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with he|he
  · obtain rfl := Fin.ext he
    exact hy
  have h₁ := env.row j
  have h₂ := base_order u e (total I) he
  refine (hi.outputs j he).transfer ?_
  intro k hk'
  exact hk _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

end Through
end Batch
end BSV2.Appendix.Gen.Emit.Grid
