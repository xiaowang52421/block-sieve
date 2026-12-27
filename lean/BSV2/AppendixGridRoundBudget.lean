import BSV2.AppendixGridRound

/-! Dynamic setup and replay share a physical memory. The only
projection selected by the caller is the chunk index. -/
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
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score
variable {z₀ : ℕ}
open Cost Filter

theorem ledger_end (g G N : ℕ) :
    cutAt g G N + storage N ≤ g + designSize N G := by
  unfold cutAt maskAt designSize
  have := storage_le N
  omega

def readyWidth (P : Bank.Plan b) (D : Layout I) (R : ℕ) :=
  ∀ j : D.Node, dim D.pairs j.val ≤ P.cap ∧ P.area (dim D.pairs j.val) ≤ R

theorem classical_width (b : ℕ) (D : Layout I) :
    readyWidth (Bank.standard b 0 (Nat.log 2 D.V)) D D.V := by
  intro j
  have h : 2^dim D.pairs j.val ≤ D.V := (Nat.le_add_left ..).trans (D.disjoint_sites j)
  exact ⟨Nat.le_log_of_pow_le (by decide) h,h⟩

theorem rapid_width {b₀ S₀ : ℕ} {M : Machines b₀} {U : Suite M} (q : Part b₀)
    (hc : Bank.Cache U n S₀ t m) (hV : D.V ≤ Bank.limit (ell n) S₀) :
    readyWidth (Bank.optimized U q n S₀ t) D (3*Bank.wordsUsed n S₀) := by
  intro j
  exact ⟨volume_width hV j,hc.fixedSpace q (volume_width hV j)⟩

noncomputable def budget (G N e l : ℕ) (α : ℝ) (V k : ℕ) :=
  designTime N G + 28 + denseCap e l 2 α V k

theorem round_budget [NeZero b] {α : ℝ} {A₀ : ℕ}
    (s : Mem) (p : Bool) (hp : P.Sound) (hr : P.ready m)
    (hx : Alphabet C T m h c) (hy : Alphabet C Q m z₀ c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ g) (hb : ceiling l G ≤ B)
    (ht : P.stop ≤ g) (ho : g+designSize (total I) G ≤ u)
    (hs : Planes.Space b L B) (he : e ≤ B)
    (hw : readyWidth P (target C T Q (chunk G d j) l) R)
    (hu : u+e*(hits (signs T) (chunk G d j) l).card ≤ a)
    (hf : a+(hits (signs T) (chunk G d j) l).card+R ≤ B)
    (A : PowerVec (ZMod b) E e)
    (hi : Packed (target C T Q (chunk G d j) l) m u X)
    (hpay : Bank.Paid P A₀ α) (ha : 0 ≤ α) (hl : A₀+135 ≤ l^2) :
    let J := chunk G d j
    let S := hits (signs T) J l
    ∃ r w, Cmd.Runs m (roundRegs s h z₀ g G d j l (total I) e L P.base u a p) B
        (budget G (total I) e l α S.card (Jᶜ).card) w (round P.driver) ∧
      Keeps g (designSize (total I) G) m r ∧
      Bank.Protect a (S.card+R) u (e*S.card) r w ∧ P.ready w ∧
      Design C T Q J l w g ∧
      Packed (target C T Q J l) w u (selectedAction Q Jᶜ S A p X) := by
  let J := chunk G d j
  let D := target C T Q J l
  have env : Room P D B L e (cutAt g G (total I)) u a R :=
    ⟨hs,he,fun i => (hw i).1,by omega,(ledger_end ..).trans ho,hu,hf,fun i => (hw i).2⟩
  obtain ⟨r,w,hrw,hk,hy'⟩ := round_ok s p hp hr hx hy hd hj hc hb ht ho env A hi
  have hv : charge P D e ≤ 8+denseCap e l 2 α (hits (signs T) J l).card (Jᶜ).card :=
    partial_cap hpay ha hl C Q e (eligible_hits (signs T) J l)
  refine ⟨r,w,hrw.mono ?_,hk,hy'⟩
  dsimp only [D,J] at hv
  unfold roundTime budget
  omega

end Score
end BSV2.Appendix.Gen.Emit.Grid
