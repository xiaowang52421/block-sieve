import BSV2.GridRunBatch
import BSV2.GridRunSamples

/-! Charge a complete sweep of the sampled intervals. Its command produces the whole batch of responses including the coordinates of the extension ring. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)

variable {F : Kernel (p^(d+1))} {c h : ℕ}
section
open SparseCount (scan denseCap)

theorem floor_span (q : ℕ) {n U N l : ℕ} {α : ℝ} (ha : 0≤α) :
    N*U ≤ denseCap U (ell n) q α N l := by
  apply Nat.le_floor
  rw [Nat.cast_mul,mul_comm (N:ℝ)]
  have a : (1:ℝ) ≤ (ell n:ℝ)^q := one_le_pow₀ (by exact_mod_cast ell_pos n)
  have b : (1:ℝ) ≤ ((l:ℝ)+1)^α := Real.one_le_rpow (by simp) ha
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg U) a)
    (Nat.cast_nonneg N)).trans (le_mul_of_one_le_right (by positivity) b)

variable {q : X → Request} {z : WideJob p d b} {v : Request} {m w : Mem}


def bill (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :=
  z.val.cold h + v.groups * scan (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
    (scores z v) (ell z.val.n) v.width v.band

theorem copies (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    volume z v ≤ bill F h z v := by
  unfold bill scan
  exact (Nat.mul_le_mul_left v.groups ((floor_span (chargeExponent b) (n:=z.val.n) (l:=v.width)
    (F.nonneg z.val.n)).trans (Nat.le_add_right ..))).trans (Nat.le_add_left ..)

theorem cost_ok (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    expense .scan F h z v+volume z v+1 ≤ (bill F h z v+1)*4 := by
  have h₀ := copies F h z v
  have h₁ : z.val.cold h ≤ bill F h z v := Nat.le_add_right ..
  change (z.val.cold h+volume z v)+bill F h z v+volume z v+1 ≤ _
  omega

end

section
variable {q : X → Request} {D : ∀ y, Lot (u y) (q y)} {s : X → ℕ} [Fact (1<p^(d+1))]
variable {out : X → ℕ}

theorem one_scan [Fact p.Prime] (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y))
    (ho : Frozen Γ out) (endOut : ∀ y, out y+volume (u y) (q y)≤(q y).origin) :
    Work Γ (fun y => bill F h (u y) (q y)) (fun y w =>
      Commit (q y).origin (out y) (volume (u y) (q y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (out y) (response .scan (u y) (q y) (D y))) := by
  refine (commit (u:=u) (D:=D) .scan t e ok qc hs bound hd ho endOut).cost (.const 4) ?_
  exact fun y => cost_ok F h (u y) (q y)

end

section
variable {q : X → Request} {z : WideJob p d b} {v : Request}
  {s i : ℕ} {m w : Mem}
variable [Fact (1<p^(d+1))]

def seriesFee (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :=
  ∑ j ∈ range (samples z v), (bill F h z (v.atBand j)+1)

theorem series_run [Fact p.Prime] {loc : X → ℕ} {D : ∀ y, Series (u y) (q y)}
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Span c (u y) (q y) (loc y))
    (qc : ∀ y, Capacity F c h (u y))
    (hs : Frozen Γ loc) (hd : ∀ y, Stack (u y) (q y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => seriesFee F h (u y) (q y)) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ Stack (u y) (q y) (loc y) (answers (u y) (q y) (D y)) w) := by
  let I y := Through (u y) (q y) (loc y) (D y) (Γ.mem y)
  have n : Quick Γ (fun y => samples (u y) (q y)) :=
    (axes_frozen b t).quot e.width.num (fun y => (ok y).pos)
  have init y : I y 0 (Γ.mem y) :=
    ⟨⟨0,.refl _ _ _⟩,fun _ h => (Nat.not_lt_zero _ h).elim,fun j _ => hd y j⟩
  refine (Work.walk (U:=fun y i => bill F h (u y) ((q y).atBand i)) n init ?_).post
    fun _ _ hw => ⟨hw.stable,fun j => hw.done j j.isLt⟩
  intro Y Δ f w i ci hi H
  let y' y := u (f y)
  let j y : Fin (samples (y' y) (q (f y))) := ⟨i y,hi y⟩
  have hk := (hs.scope w).add (ci.mul ((volume_fast (u:=u) t e).scope w))
  have k := one_scan (u:=y') (q:=fun y => (q (f y)).atBand (i y))
    (D:=fun y => D (f y) (j y)) (t.trans w)
    ((e.scope w).atBand (i:=i) ci) (fun y => (ok _).ok (hi y)) (fun y => qc (f y))
    hk (fun y => (ok _).endAt (hi y)) (fun y => (H y).left (j y) le_rfl)
    hk (fun y => (ok _).endAt (hi y))
  exact k.post fun y _ hv => (H y).next (ok _) (hi y) hv.1 hv.2

end

section
open SparseCount (scan denseCap scanWork)


def sumScan (F : Kernel (p^(d+1))) (z : WideJob p d b) (v : Request) :=
  ∑ j ∈ range (samples z v),
    scan (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n)) (scores z v)
      (ell z.val.n) v.width j

theorem series_sum (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    seriesFee F h z v =
      samples z v * (z.val.cold h+1) + v.groups*sumScan F z v := by
  unfold seriesFee sumScan
  have eq : samples z v * (z.val.cold h+1) =
      ∑ _j ∈ range (samples z v), (z.val.cold h+1) := by
    rw [sum_const,card_range,smul_eq_mul]
  rw [eq,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold bill
  rw [Nat.add_right_comm]
  rfl

theorem all_coords (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    SparseCount.extDegree p (samples z v)*seriesFee F h z v =
      SparseCount.extDegree p (samples z v)*(samples z v*(z.val.cold h+1)) +
        v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
          (scores z v) (ell z.val.n) v.width p := by
  rw [series_sum, mul_add, mul_left_comm _ v.groups]
  rfl

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)

variable {z : WideJob p d b} {v : Request}
open SparseCount (scanWork denseCap extDegree)

theorem merged_bill (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    seriesFee F h z (v.expand (extDegree p (samples z v))) =
      samples z v*(z.val.cold h+1) +
        v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
          (scores z v) (ell z.val.n) v.width p := by
  rw [series_sum]
  change _ + (extDegree p (samples z v)*v.groups)*sumScan F z v =
    _ + v.groups*(extDegree p (samples z v)*sumScan F z v)
  rw [mul_comm _ v.groups,mul_assoc]
  rfl

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable [Fact p.Prime]
variable {z : WideJob p d b} {v : Request}
open SparseCount (scanWork denseCap extDegree)


theorem curve_fee (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    seriesFee F h z (v.expand (aux z v)) ≤
      samples z v*(z.val.cold h+1) +
        2*(v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
          (scores z v) (ell z.val.n) v.width p) := by
  rw [series_sum]
  change _ + (aux z v*v.groups)*sumScan F z v ≤
    _ + 2*(v.groups*(extDegree p (samples z v)*sumScan F z v))
  apply Nat.add_le_add_left
  calc
    _ ≤ (2*extDegree p (samples z v)*v.groups)*sumScan F z v :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Curve.rank_le ..))
    _ = _ := by ring


end

end WideJob
end

end BSV2.RAM.GridRun.Job
