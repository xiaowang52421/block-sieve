import BSV2.RAMEmitCompile
import BSV2.LunaSectionChoice
import BSV2.LunaSectionMaps
import BSV2.LunaSectionPlanPoint

/-! At a monomial step only code zero is accepted. Its destination and every expansion coefficient are computed, not stored as advice. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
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
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

open SparseCount (choices codeDecode)
open scoped Classical
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {Ξ : Scope X} [Fact (1<p^(d+1))]

omit [Fact (1<p^(d+1))] in
theorem mono_visit (z : WideJob p d b) (P : AxisPlan z) (h : P.shear = false)
    (β : ℕ) (a : Fin (points z)) (w : Fin (moveCount z β)) :
    visits z P β a w ↔ w.val = 0 :=
  SparseCount.sectionMono_choiceIndex P h ((code z).symm a) w

omit [Fact (1<p^(d+1))] in
theorem mono_moved (z : WideJob p d b) (P : AxisPlan z) (h : P.shear = false)
    (β : ℕ) (a : Fin (points z)) (w : Fin (moveCount z β)) :
    moved z P β a w = P.mono ((code z).symm a) := by
  unfold moved SparseCount.next
  rw [h,ite_eq_right (by decide)]

theorem Query.mono (Q : Query Ξ u r s a w)
    (hs : ∀ i, P i = Tensor.Mono.plan
      (fun j => (((engine p d b).ticks (u i) j (r i))).asMono))
    (hm : ∀ i, M i = (ambient (u i)).expandMatrix (Tensor.product (Tensor.Mono.axes
      (fun j => (((engine p d b).ticks (u i) j (r i))).asMono)))) :
    Answer Ξ u P M s a w := by
  have hn (i : X) : (P i).shear = false := by rw [hs];rfl
  have he i := mono_moved (u i) (P i) (hn i) (s i) (a i) (w i)
  refine ⟨(Q.digit.test (.const 0)).congr (fun i => (mono_visit _ _ (hn i) _ _ _).symm),?_,?_⟩
  · intro _
    have cx := sectionPlanPoint Q.link Q.decode Q.ref Q.tick P hs
    refine (Q.encode cx).congr ?_
    intro i
    exact congrArg (fun y => (code (u i) y).val) (he i).symm
  intro _ j k hj hk
  refine (sectionMapEntry_calc (j:=j) (k:=k) Q.link Q.decode Q.ref Q.tick hj hk P M hs hm).congr ?_
  intro i
  exact congrArg (fun y => (M i (y,j i) ((code (u i)).symm (a i),k i)).val) (he i).symm

end WideJob
end

end BSV2.RAM.Main.Job
