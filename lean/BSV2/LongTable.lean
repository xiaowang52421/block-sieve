import BSV2.MainScales

/-! The packed length-N transform at a single known support. The actual
costed input/output function uses the original cyclic addresses, not the CRT grid. -/
namespace BSV2.Cost
open Tensor Supply Short SparseCount
open Boundary (chunks lanes)
variable {p ν n S L t b h k K c : ℕ} {α : ℝ}

abbrev LongGrid (N e : ℕ) := Fin N × Fin e

noncomputable def task (D : Design p ν n L S) (mask : Finset (Fin D.layout.N)) :=
  maskedTransform (PowerVec.ofData D.data) D.data.F.forwardMatrix mask

def tasks (b n r : ℕ) := chunks r (lanes b (H n))

def setupPower (t c : ℕ) := generationExponent (costExponent t + 2) 6 c

/-- The actual grouped factorization, so that the preparation charge in the
theorem refers to this program and cannot be chosen independently. -/
structure GridPlan (D : Design p ν n L S) where
  cut : Axis.Partition D.moduliList.length (Axis.count D.moduliList.length)
  pieces : List (Piece (cut.Block D.moduli) (AdjoinRoot D.poly))
  length : pieces.length ≤ ell n^6
  matrix : ∀ x y : Fin D.layout.N, product (chain pieces) (cut.label D.moduli y)
    (cut.label D.moduli x) = D.data.F.forwardMatrix y x

noncomputable def GridPlan.preparation {D : Design p ν n L S} (P : GridPlan D)
    (h t c : ℕ) (α : ℝ) :=
  Tensor.constructCost (PowerVec.ofData D.data) P.pieces (H n) (ell n) h L (costExponent t) c α

theorem long_table (D : Design p ν n L S) (hb : Ready n b t K)
    (hp : p.Prime) (hp' : p ≤ H n) (hl : Smooth n L) (hs : Resolution n S)
    (hn : 2^(3*ell n^8) ≤ D.layout.N) (hE : Sync.Local (AdjoinRoot D.poly))
    (hsh : Kernels (Scalar p ν) (ell n) t α)
    (hα : (1:ℝ)/2 ≤ α) (hα' : α ≤ 1)
    (hh : h ≤ H n) (T : Finset (Fin D.layout.N)) (hT : T.card*2^h ≤ D.layout.N)
    (hk : sparseExponent t ≤ k) (c : ℕ) :
    ∃ (P : GridPlan D) (work : ℕ),
      Feasible (Row.batch (tasks b n D.layout.r) (task D T)) work ∧
      (work:ℝ)*H n ≤ (load n k:ℝ)*D.layout.e*D.layout.r*D.layout.N*profile (H n) α h ∧
      P.preparation h t c α ≤ D.layout.N * perAddress D ^ setupPower t c ∧
      tasks b n D.layout.r * (D.layout.N*D.layout.e) ≤ work := by
  have ht := D.length_ge hl hn
  let A := Axis.groupBy ht
  let G := Axis.count D.moduliList.length
  let I := A.Block D.moduli
  let B := PowerVec.ofData D.data
  let g := A.label D.moduli
  let V := (T.image g)
  have hcard : Fintype.card (Address I) = D.layout.N :=
    (Fintype.card_congr g).symm.trans (Fintype.card_fin _)
  have hV : V.card*2^h ≤ Fintype.card (Address I) := by
    rw [hcard, show V.card = T.card from Finset.card_image_of_injective _ g.injective]
    exact hT
  obtain ⟨ps,hps,hrep⟩ := D.synchronized hl hE ht
  have hlen : ps.length ≤ ell n^6 := hps.le.trans (length_small hb.capacity)
  have env : Environment G p (H n) (ell n) b D.layout.r D.layout.e α :=
    ⟨hp,H_pos n,hα',hα,hb.capacity,height_lt n,D.layout.rankPos,D.manyRows,
      D.count_le hs.2.1 ht,⟨_,rfl⟩,hb.modulus⟩
  obtain ⟨u,hu,hu'⟩ := kernel_pair hsh G
  have hco := mono_budget D hp hl hb.constant t
  have hl' := hb.large _ hlen
  have hlen' : ps.length*ell n^(257+t) ≤ ell n^(costExponent t) := by
    rw [costExponent,pow_add (ell n) 6]
    exact Nat.mul_le_mul_right _ hlen
  have hq : 90 ≤ costExponent t := by unfold costExponent;omega
  have hcr := actual_grid B ps env hq hb.Kmin hco hu hu' hlen' hl' h L V
  have hwork := grid_bound B ps env hq hh hl' (D.small_rank.trans (rank_cap hl)) hl.2.2
    V hV hb.width hlen hk
  have hgen := grid_setup B ps env hq hb.short hp' hb.height hlen h L c
  rw [hcard] at hwork hgen
  refine ⟨⟨A,ps,hlen,hrep⟩,_,reindex_expanded B g (fun i j => hrep j i) T hcr,hwork,hgen,?_⟩
  unfold Tensor.fee transform
  dsimp only
  apply Nat.le_add_right_of_le
  unfold sweep packed tasks
  rw [hcard, one_mul]
  ring_nf
  omega

end BSV2.Cost

