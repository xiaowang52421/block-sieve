import BSV2.AppendixGridPartial

/-! Implemented plans at their actual word and scratch bounds.
Only the selected volume needs to meet the installed width limit. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
open Cost Filter
attribute [local instance] Bank.part_ne
variable {E : Type} [CommRing E]
variable {S₀ : ℕ} {M : Machines b} {U : Suite M} {q : Part b}

theorem classical_room (D : Layout I) (hs : Planes.Space b L B) (he : e ≤ B)
    (ho : o+storage (total I) ≤ u) (hu : u+e*D.V ≤ a) (ha : a+2*D.V ≤ B) :
    Room (Bank.standard b 0 (Nat.log 2 D.V)) D B L e o u a D.V := by
  have h (j : D.Node) : 2^dim D.pairs j.val ≤ D.V :=
    (Nat.le_add_left ..).trans (D.disjoint_sites j)
  exact ⟨hs,he,fun j => Nat.le_log_of_pow_le (by decide) (h j),Nat.zero_le _,ho,hu,by omega,h⟩

theorem classical_ok [NeZero b] [Algebra (ZMod b) E]
    {X : Coding.Cell I e → V b L} (s : Mem) (p : Bool)
    (hs : Planes.Space b L B) (he : e ≤ B) (ho : o+storage (total I) ≤ u)
    (hu : u+e*D.V ≤ a) (ha : a+2*D.V ≤ B)
    (hl : Ledger D m o) (A : PowerVec (ZMod b) E e) (hx : Packed D m u X) :
    ∃ w, Cmd.Runs m (runRegs s e L 0 o u a p) B
          (charge (Bank.standard b 0 (Nat.log 2 D.V)) D e) w (active (Bank.simple b)) ∧
      Bank.Protect a (2*D.V) u (e*D.V) m w ∧ Ledger D w o ∧
      Packed D w u (action D.pairs A p X) := by
  obtain ⟨w,hw,hk,_,hl',hy⟩ := active_ok (classical_room D hs he ho hu ha)
    (Bank.standard_sound ..) s p trivial hl A hx
  rw [two_mul]
  exact ⟨w,hw,hk,hl',hy⟩

theorem volume_width (hV : D.V ≤ Bank.limit (ell n) S₀) (j : D.Node) :
    dim D.pairs j.val ≤ Bank.width n S₀ :=
  Nat.le_log_of_pow_le (by decide) ((Nat.le_add_left ..).trans ((D.disjoint_sites j).trans hV))

theorem rapid_room (D : Layout I) (hc : Bank.Cache U n S₀ t m)
    (hs : Planes.Space (Part.modulus q) L B) (he : e ≤ B)
    (hV : D.V ≤ Bank.limit (ell n) S₀)
    (ht : t+Bank.length b n S₀ ≤ u) (ho : o+storage (total I) ≤ u)
    (hu : u+e*D.V ≤ a) (ha : a+D.V+3*Bank.wordsUsed n S₀ ≤ B) :
    Room (Bank.optimized U q n S₀ t) D B L e o u a (3*Bank.wordsUsed n S₀) :=
  ⟨hs,he,volume_width hV,ht,ho,hu,ha,fun j => hc.fixedSpace q (volume_width hV j)⟩

theorem rapid_ok [Algebra (ZMod (Part.modulus q)) E]
    {X : Coding.Cell I e → V (Part.modulus q) L} (s : Mem) (p : Bool)
    (hc : Bank.Cache U n S₀ t m) (hs : Planes.Space (Part.modulus q) L B) (he : e ≤ B)
    (hV : D.V ≤ Bank.limit (ell n) S₀)
    (ht : t+Bank.length b n S₀ ≤ u) (ho : o+storage (total I) ≤ u)
    (hu : u+e*D.V ≤ a) (ha : a+D.V+3*Bank.wordsUsed n S₀ ≤ B)
    (hl : Ledger D m o) (A : PowerVec (ZMod (Part.modulus q)) E e) (hx : Packed D m u X) :
    ∃ w, Cmd.Runs m (runRegs s e L t o u a p) B
          (charge (Bank.optimized U q n S₀ t) D e) w (active (Bank.rapid q)) ∧
      Bank.Protect a (D.V+3*Bank.wordsUsed n S₀) u (e*D.V) m w ∧
      Bank.Cache U n S₀ t w ∧ Ledger D w o ∧ Packed D w u (action D.pairs A p X) :=
  active_ok (rapid_room D hc hs he hV ht ho hu ha) (Bank.optimized_sound ..) s p hc hl A hx

end BSV2.Appendix.Gen.Emit.Grid
