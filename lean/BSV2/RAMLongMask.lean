import BSV2.RAMLongMaskRead

/-! Actual exact support generation from the live label tables. The
extra end cell receives dummy writes and is never read as an address. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {j a : X → ℕ}

def Mask (x : Job p d b) (rev : Bool) (j a : ℕ) (m : Mem) :=
  ∀ i : Fin x.P.N, m (a+i.val) = if i ∈ x.support rev j then 1 else 0

def maskTime (x : Job p d b) (j : ℕ) := x.P.N+1+prefixLength x.n j

theorem mask (rev : Bool) (t : Live (frame p d b) Γ f)
    (hj : Frozen Γ j) (he : ∀ z, j z < H (f z).n+3)
    (ha : Frozen Γ a) (hl : ∀ z, block (f z).n 13 ≤ a z)
    (h : ∀ z, Region (f z).n 10 (f z).m (Γ.mem z)) :
    Work Γ (fun z => (f z).maskTime (j z)) (fun z w =>
      Keeps (a z) ((f z).P.N+1) (Γ.mem z) w ∧ (f z).Mask rev (j z) (a z) w) := by
  refine (Work.mark (key:=fun z => (f z).markIndex rev (j z)) ha (shape.cols t)
    (cutoff_fast t hj he) ?_ (fun z i _ => (f z).index_limit rev (j z) i)).post ?_
  · intro Y Δ g v i hi hm hk
    exact key_fast rev (t.trans v) (hj v) hi.num (fun y =>
      (hm y).trans_le (min_le_left ..)) (fun y =>
      (h (g y)).next (Region.of_keeps (hk y) (hl _)) (by decide))
  intro z w hw
  refine ⟨hw.1,fun i => ?_⟩
  have e := hw.2 i.val (Nat.lt_succ_of_lt i.isLt)
  change w (a z+i.val) = if i.val ∈ (f z).hits rev (j z) then 1 else 0 at e
  exact e.trans (if_congr ((f z).hits_iff rev (j z) i) rfl rfl)

theorem Mask.left {x : Job p d b} {m w : Mem} {j a u r : ℕ} {rev : Bool}
    (h : x.Mask rev j a m) (hk : Keeps u r m w) (he : a+x.P.N≤u) :
    x.Mask rev j a w := by
  intro i
  rw [hk _ (Or.inl ((Nat.add_lt_add_left i.isLt _).trans_le he)),h]

end

end BSV2.RAM.Main.Job
