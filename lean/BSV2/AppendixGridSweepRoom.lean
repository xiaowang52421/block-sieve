import BSV2.AppendixGridSweep

/-! Two reusable scratch intervals. The first holds the compact
image and the second is shared by both grid passes. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}
variable {J : Finset (Fin G)} {S : Finset (Address I)}
namespace Sweep
open Moves
variable {o₁ o₂ : ℕ} {f : ℕ}
variable {hs : eligible S Jᶜ}

structure Room (P : Bank.Plan b) (C : Radix.Letters I) (Q : Pairs I)
    (hs : eligible S Jᶜ) (B e L o₁ o₂ a u d f R : ℕ) : Prop where
  space : Planes.Space b L B
  rank : e ≤ B
  cache : P.stop ≤ u
  first : o₁+storage (total I) ≤ u
  second : o₂+storage (total I) ≤ u
  index : a+mapSize (total I) ≤ u
  dense : u+e*total I ≤ d
  compact : d+e*S.card ≤ f
  fits : f+total I+R ≤ B
  frontWidth : Score.readyWidth P (front C Q J) R
  rearWidth : Score.readyWidth P (rear C Q hs) R

namespace Room
variable (env : Room P C Q hs B e L o₁ o₂ a u d f R)
include env

theorem frontRoom : Grid.Room P (front C Q J) B L e o₁ u f R := by
  have hd := env.dense
  have hc := env.compact
  have hf := env.fits
  refine ⟨env.space,env.rank,fun i => (env.frontWidth i).1,env.cache,env.first,?_,?_,
    fun i => (env.frontWidth i).2⟩ <;> rw [front_volume] <;> omega

theorem rearRoom : Grid.Room P (rear C Q hs) B L e o₂ d f R := by
  have hi := env.second
  have ht := env.cache
  have hd := env.dense
  have hc := env.compact
  have hf := env.fits
  have hv : S.card ≤ total I := card_le_univ _
  refine ⟨env.space,env.rank,fun i => (env.rearWidth i).1,by omega,by omega,?_,?_,
    fun i => (env.rearWidth i).2⟩ <;> rw [rear_volume] <;> omega

theorem pointer (hp : P.Sound) (hx : Stored C Q hs m o₁ o₂ v a) :
    P.base ≤ B ∧ o₁ ≤ B ∧ o₂ ≤ B ∧ v ≤ B ∧ a ≤ B ∧ u ≤ B ∧ d ≤ B ∧ f ≤ B ∧
    total I ≤ B ∧ S.card ≤ B ∧ inverseAt a (total I) ≤ B ∧ 3 ≤ B ∧
    e*total I ≤ B ∧ e*S.card ≤ B := by
  have h₀ := hp.header
  have h₁ := env.first
  have h₂ := env.second
  have h₃ := env.index
  have h₄ := hx.mapping.mask.room
  have h₅ := env.dense
  have h₆ := env.compact
  have h₇ := env.fits
  have h₈ := env.cache
  have h₉ : S.card ≤ total I := card_le_univ _
  unfold storage at h₁ h₂
  unfold mapSize at h₃
  unfold inverseAt
  omega

theorem gather (s : Mem) (hx : Stored C Q hs m o₁ o₂ v a) (hi : Physical C m u X) :
    ∃ w, Cmd.Runs m (gatherRegs s (total I) S.card u d (inverseAt a (total I)) e)
        B (gatherTime e S.card) w Moves.gather ∧
      Keeps d (e*S.card) m w ∧ Stored C Q hs w o₁ o₂ v a ∧ Packed (rear C Q hs) w d X := by
  have hd := env.dense
  have hc := env.compact
  have hf := env.fits
  have hm := env.index
  have hr : inverseAt a (total I)+total I ≤ d := by
    unfold inverseAt
    unfold mapSize at hm
    omega
  obtain ⟨w,hw,hk,hy⟩ := gather_ok s hx.mapping.back env.space hi hr
    (by omega) (by rw [rear_volume];omega) (Or.inl hd)
  change Keeps d (e*S.card) m w at hk
  exact ⟨w,hw,hk,hx.transfer env.first env.second hm (fun i hi => hk i (Or.inl (by omega))),hy⟩

theorem restore [NeZero b] (s : Mem) (hx : Stored C Q hs m o₁ o₂ v a)
    (hi : Packed (rear C Q hs) m d X) (hz : Padded (rear C Q hs) X) :
    ∃ w, Cmd.Runs m (scatterRegs s (total I) S.card d u v a L e)
        B (scatterTime e (total I)) w Moves.scatter ∧
      Keeps u (e*total I) m w ∧ Stored C Q hs w o₁ o₂ v a ∧ Physical C w u X := by
  have hd := env.dense
  have hc := env.compact
  have hf := env.fits
  obtain ⟨w,hw,hk,hy⟩ := scatter_ok s hx.mapping env.space hi hz env.index
    (by omega) (by rw [rear_volume];omega) (Or.inl hd)
  exact ⟨w,hw,hk,hx.transfer env.first env.second env.index (fun i hi => hk i (Or.inl hi)),hy⟩

end Room
end Sweep
end BSV2.Appendix.Gen.Emit.Grid
