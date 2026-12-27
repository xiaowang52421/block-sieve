import BSV2.AppendixGridSweepRoom

/-! The two dynamic ledger calls leave all tables and programmed
component caches reusable. -/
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

namespace Room
variable (env : Room P C Q hs B e L o₁ o₂ a u d f R)
include env

theorem firstPass [NeZero b] (hp : P.Sound) (s : Mem) (p : Bool) (hr : P.ready m)
    (hx : Stored C Q hs m o₁ o₂ v a) (A : PowerVec (ZMod b) E e)
    (hi : Physical C m u X) :
    ∃ w, Cmd.Runs m (Grid.runRegs s e L P.base o₁ u f p) B
        (charge P (front C Q J) e) w (Grid.active P.driver) ∧
      Bank.Protect f (total I+R) u (e*total I) m w ∧ P.ready w ∧
      Stored C Q hs w o₁ o₂ v a ∧ Physical C w u (action (SparseCount.restrict Q J) A p X) := by
  have he : (front C Q J).selected=univ := rfl
  obtain ⟨w,hw,hk,hr',_,hy⟩ := active_ok env.frontRoom hp s p hr hx.front A
    ((physical_iff he).mp hi)
  have hd := env.dense
  have hc := env.compact
  rw [front_volume] at hk
  exact ⟨w,hw,hk,hr',hx.transfer env.first env.second env.index
    (fun i hi => hk i (Or.inl (by omega)) (Or.inl hi)),(physical_iff he).mpr hy⟩

theorem secondPass [NeZero b] (hp : P.Sound) (s : Mem) (p : Bool) (hr : P.ready m)
    (hx : Stored C Q hs m o₁ o₂ v a) (A : PowerVec (ZMod b) E e)
    (hi : Packed (rear C Q hs) m d X) :
    ∃ w, Cmd.Runs m (Grid.runRegs s e L P.base o₂ d f p) B
        (charge P (rear C Q hs) e) w (Grid.active P.driver) ∧
      Bank.Protect f (S.card+R) d (e*S.card) m w ∧ P.ready w ∧
      Stored C Q hs w o₁ o₂ v a ∧
      Packed (rear C Q hs) w d (selectedAction Q Jᶜ S A p X) := by
  obtain ⟨w,hw,hk,hr',_,hy⟩ := active_ok env.rearRoom hp s p hr hx.rear A hi
  have hd := env.dense
  have hc := env.compact
  rw [rear_volume] at hk
  exact ⟨w,hw,hk,hr',hx.transfer env.first env.second env.index
    (fun i hi => hk i (Or.inl (by omega)) (Or.inl (by omega))),packed_restrict C Q hs hy⟩

end Room

def Frozen (u d f e N V R : ℕ) (m w : Mem) :=
  ∀ i, (i<u ∨ u+e*N ≤ i) → (i<d ∨ d+e*V ≤ i) → (i<f ∨ f+N+R ≤ i) → w i=m i

theorem frozen_join {m₁ m₂ m₃ : Mem} {V : ℕ} (hv : V ≤ N)
    (h₁ : Bank.Protect f (N+R) u (e*N) m m₁)
    (h₂ : Keeps d (e*V) m₁ m₂)
    (h₃ : Bank.Protect f (V+R) d (e*V) m₂ m₃)
    (h₄ : Keeps u (e*N) m₃ w) :
    Frozen u d f e N V R m w := by
  intro i hi hj hk
  rw [h₄ i hi,h₃ i (by omega) hj,h₂ i hj,h₁ i (by omega) hi]

end Sweep
end BSV2.Appendix.Gen.Emit.Grid
