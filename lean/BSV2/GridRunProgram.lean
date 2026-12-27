import BSV2.GridRunOutcome
import BSV2.RAMScale

/-! From charged visits to the actual time of a single command. The program, word constant and logarithmic exponent are chosen before the input, its support, or its coefficients. -/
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

/-- The grid, support bitmap and packed data of one legal call. -/
structure Instance (b : Family p d) (rev : Bool) (B : ℕ) where
  z : WideJob p d b
  D : Plate z
  size : B ≤ z.val.n
  valid : inputReady z rev D
  flags : z.val.Mask rev 0 0 z.val.m
  packed : Groups (code z) z.val.m (slotAt z 0) D

def callFrame (b : Family p d) (rev : Bool) (B : ℕ) : Frame (Instance b rev B) :=
  (frame p d b).pull (fun y => y.z.val)

def callLive (b : Family p d) (rev : Bool) (B : ℕ) :
    Live (frame p d b) (callFrame b rev B) (fun y => y.z.val) :=
  ((frame p d b).restrict _).live

def paperTime (α : ℝ) (k : ℕ) (z : WideJob p d b) : ℝ :=
  (ell z.val.n:ℝ)^k * SparseCount.target (rankAt z) z.val.P.r (points z)
    (H z.val.n) α z.val.P.h / (H z.val.n:ℝ)

def Executes (b : Family p d) (rev : Bool) (α : ℝ) : Prop :=
  ∃ (cmd : Cmd) (c B k C : ℕ), 0<c ∧
    (∀ n, Nat.log 2 (n+2) ≤ wordBits n c ∧ wordBits n c ≤ 2*c*Nat.log 2 (n+2)) ∧
    ∀ (z : WideJob p d b) (D : Plate z), B ≤ z.val.n → inputReady z rev D →
      z.val.Mask rev 0 0 z.val.m → Groups (code z) z.val.m (slotAt z 0) D →
      ∃ (T : ℕ) (w : Mem), Cmd.Runs z.val.m z.val.P.regs (2^wordBits z.val.n c-1)
        T w cmd ∧ Outcome z rev D w ∧ (T:ℝ) ≤ C * paperTime α k z

theorem finish_work {rev : Bool} {B k K : ℕ} {α : ℝ} {R : Instance b rev B → ℕ}
    (hr : Work (callFrame b rev B) R (fun y w => Outcome y.z rev y.D w))
    (ht : ∀ y, ((R y+1:ℕ):ℝ) ≤ K * paperTime α k y.z) :
    Executes b rev α := by
  obtain ⟨q,r,hq⟩ := hr.uniform
  refine ⟨q,r+1,B,k,2^r*K,by omega,fun n => word_bits_bounds n (by omega),?_⟩
  intro z D hn hd hm hg
  let y : Instance b rev B := ⟨z,D,hn,hd,hm,hg⟩
  obtain ⟨w,hw,hout⟩ := hq y
  have fit : (z.val.n+2)^r ≤ 2^wordBits z.val.n (r+1)-1 :=
    Nat.le_sub_one_of_lt ((Nat.pow_le_pow_right (by omega : 0<z.val.n+2)
      (Nat.le_succ r)).trans_lt (word_fits _ (Nat.succ_pos r)))
  refine ⟨(R y+1)*2^r,w,hw.expand fit,hout,?_⟩
  rw [Nat.mul_comm (R y+1),Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht y) (by positivity)

theorem quote_layer {z : WideJob p d b} {F : Kernel (p^(d+1))}
    {T j K r : ℕ} (he : 2 ≤ ell z.val.n) (hb : slotBits (p^(d+1)) ≤ ell z.val.n)
    (ht : (T:ℝ) ≤ K*(ell z.val.n:ℝ)^r * layerUnit F z j) :
    (T:ℝ) ≤ K * paperTime F.exponent (r+SparseCount.exponent (chargeExponent b) b.D) z := by
  refine ht.trans ((mul_le_mul_of_nonneg_left (layerUnit_bound F z j _ he hb le_rfl)
    (by positivity)).trans_eq ?_)
  unfold paperTime
  rw [pow_add (ell z.val.n:ℝ) r]
  unfold heightJ Kernel.alpha
  ring

end WideJob
end

end BSV2.RAM.GridRun.Job
