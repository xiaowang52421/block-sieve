import BSV2.RAMLongCharge

/-! Both label families have the same geometric cutoff. This makes
the support exact without scanning the full input once at every level. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {j i : ℕ}

def prefixLength (n j : ℕ) := min n.sqrt (2^(j+1))

def tagAt (x : Job p d b) (rev : Bool) := if rev then x.tagC else x.tagA

def markIndex (x : Job p d b) (rev : Bool) (j i : ℕ) :=
  let a := x.labels rev
  if a.label (i+1)/x.S=j then (a.column x.P (i+1)).val else x.P.N

def hits (x : Job p d b) (rev : Bool) (j : ℕ) :=
  (range (prefixLength x.n j)).image (x.markIndex rev j)

theorem index_limit (x : Job p d b) (rev : Bool) (j i : ℕ) : x.markIndex rev j i ≤ x.P.N := by
  unfold markIndex
  dsimp only
  split
  · exact Fin.isLt _ |>.le
  exact le_rfl

theorem hits_iff (x : Job p d b) (rev : Bool) (j : ℕ) (k : Fin x.P.N) :
    k.val ∈ x.hits rev j ↔ k ∈ x.support rev j := by
  let a := x.labels rev
  constructor
  · intro hk
    obtain ⟨i,hi,he⟩ := mem_image.mp hk
    have hm : i<x.n.sqrt := (mem_range.mp hi).trans_le (min_le_left ..)
    have hg : a.label (i+1)/x.S=j := by
      by_contra h
      have e : x.markIndex rev j i = x.P.N := ite_eq_right h
      exact k.isLt.ne (he.symm.trans e)
    refine mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_initial.mpr ⟨Nat.succ_pos _,hm⟩,hg⟩,?_⟩
    exact Fin.ext ((ite_eq_left hg).symm.trans he)
  intro h
  obtain ⟨i,hj',hk⟩ := mem_image.mp h
  obtain ⟨hi,hj⟩ := mem_filter.mp hj'
  have hg : (x.S:ℝ)*Real.logb 2 i ≤ a.label i := by
    cases rev
    · exact (x.space.labels.errA i hi).1
    · exact x.space.labels.layer_C_lower hi
  obtain ⟨hp',hm⟩ := mem_initial.mp hi
  have he := index_bound hp' a.pos hg hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp'.ne'
  exact mem_image.mpr ⟨i,mem_range.mpr (lt_min hm (by omega)),
    (ite_eq_left hj).trans (congrArg Fin.val hk)⟩

end

end BSV2.RAM.Main.Job
