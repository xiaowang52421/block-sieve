import BSV2.RAMSampleLane
import BSV2.LunaSectionList
import BSV2.LunaSectionAbstract

/-! The actual generated program, restricted to any half-open interval.
The matrix products are in execution order. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Gen
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

def intervalFamily (z : WideJob p d b) (a c : ℕ) :=
  Tensor.chain (sectionOf a c ((engine p d b).list z))

def intervalExpanded (z : WideJob p d b) (a c : ℕ) :=
  (ambient z).expandMatrix (Tensor.product (intervalFamily z a c))

def intervalAction (z : WideJob p d b) (rev : Bool) (a c : ℕ) :=
  oriented rev (intervalExpanded z a c)

theorem intervalFamily_join (z : WideJob p d b) {a t c : ℕ}
    (hat : a ≤ t) (htc : t ≤ c) (i) :
    intervalFamily z a c i = intervalFamily z t c i * intervalFamily z a t i := by
  unfold intervalFamily
  rw [section_split_list _ hat htc, Sync.chain_append]

theorem intervalExpanded_join (z : WideJob p d b) {a t c : ℕ}
    (hat : a ≤ t) (htc : t ≤ c) :
    intervalExpanded z a c = intervalExpanded z t c * intervalExpanded z a t := by
  have hf : intervalFamily z a c =
      fun i => intervalFamily z t c i * intervalFamily z a t i :=
    funext (intervalFamily_join z hat htc)
  unfold intervalExpanded
  rw [hf, Tensor.product_mul, PowerVec.expand_mul]

theorem intervalAction_join (z : WideJob p d b) (rev : Bool) {a t c : ℕ}
    (hat : a ≤ t) (htc : t ≤ c) :
    intervalAction z rev a c =
      if rev then intervalAction z rev a t * intervalAction z rev t c
      else intervalAction z rev t c * intervalAction z rev a t := by
  cases rev
  · exact intervalExpanded_join z hat htc
  · change (intervalExpanded z a c).transpose =
      (intervalExpanded z a t).transpose * (intervalExpanded z t c).transpose
    rw [intervalExpanded_join z hat htc, Matrix.transpose_mul]

theorem intervalAction_transpose (z : WideJob p d b) (rev : Bool) (a c : ℕ) :
    intervalAction z (!rev) a c = (intervalAction z rev a c).transpose := by
  cases rev <;> simp [intervalAction, oriented]

theorem intervalFamily_empty (z : WideJob p d b) {a c : ℕ} (h : c ≤ a) :
    intervalFamily z a c = fun _ => 1 := by
  exact section_chain_empty ((engine p d b).list z) h

theorem intervalExpanded_empty (z : WideJob p d b) {a c : ℕ} (h : c ≤ a) :
    intervalExpanded z a c = 1 := by
  exact section_expand_empty (ambient z) ((engine p d b).list z) h

theorem intervalAction_empty (z : WideJob p d b) (rev : Bool) {a c : ℕ} (h : c ≤ a) :
    intervalAction z rev a c = 1 := by
  rw [intervalAction, intervalExpanded_empty z h]
  cases rev <;> simp [oriented]

theorem intervalFamily_single (z : WideJob p d b) (a : ℕ)
    (ha : a < ((engine p d b).list z).length) :
    intervalFamily z a (a+1) = Tensor.factors (((engine p d b).list z)[a]) := by
  exact section_chain_single ((engine p d b).list z) a ha

theorem intervalExpanded_single (z : WideJob p d b) (a : ℕ)
    (ha : a < ((engine p d b).list z).length) :
    intervalExpanded z a (a+1) =
      (ambient z).expandMatrix (Tensor.product (Tensor.factors (((engine p d b).list z)[a]))) := by
  rw [intervalExpanded, intervalFamily_single z a ha]

theorem intervalAction_single (z : WideJob p d b) (rev : Bool) (a : ℕ)
    (ha : a < ((engine p d b).list z).length) :
    intervalAction z rev a (a+1) =
      oriented rev ((ambient z).expandMatrix
        (Tensor.product (Tensor.factors (((engine p d b).list z)[a])))) := by
  rw [intervalAction, intervalExpanded_single z a ha]

theorem intervalFamily_full (z : WideJob p d b) :
    intervalFamily z 0 (2*clockAt z) = (engine p d b).factors z := by
  exact section_chain_full ((engine p d b).list z) (2*clockAt z) (Sync.synchronize_len _ _)

theorem intervalAction_full (z : WideJob p d b) (rev : Bool) :
    intervalAction z rev 0 (2*clockAt z) =
      oriented rev ((ambient z).expandMatrix (Tensor.product ((engine p d b).factors z))) := by
  rw [intervalAction, intervalExpanded, intervalFamily_full]

theorem intervalFamily_request (z : WideJob p d b) (v : Request) :
    intervalFamily z v.lo v.hi = sectionMatrix z v := rfl

theorem intervalAction_request (z : WideJob p d b) (v : Request) :
    intervalAction z v.rev v.lo v.hi = action z v := rfl

end
end BSV2.RAM.Main.Job.WideJob
