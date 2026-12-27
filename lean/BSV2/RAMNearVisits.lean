import BSV2.RAMNearCount
import BSV2.RAMNearOverhead

/-! Lift one common layer schedule to all three long transforms and the
family of finite-frequency products. The cutoff is uniform over the inputs. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

theorem pull {X Y : Type} {Γ : Frame X} {R : X → ℕ} {P : X → Mem → Prop}
    (r : Work Γ R P) (f : Y → X) :
    Work (Γ.pull f) (fun y => R (f y)) (fun y => P (f y)) := by
  obtain ⟨q,B,K,hB,hK,H⟩ := r
  have e := (Γ.restrict f).live
  exact ⟨q,_,_,e.wide hB,e.short hK,fun y => H (f y)⟩

variable [Fact p.Prime] [NeZero b]

theorem start (N : ℕ) : Work (startFrame p d b four N)
    (fun x => frontCost p d x.val.n) (fun x => x.val.Entered) := by
  apply (pull (depositBoth (p:=p) (d:=d) (b:=b)) (fun x : RunCase p d b four N => x.val)).mono
  intro x
  rw [frontCost,add_mul,one_mul]
  exact Nat.add_le_add_right x.val.span_bound _

theorem visits (s : Schedule p d b) :
    ∃ N T, Fits T ∧ Work (startFrame p d b four N)
      (fun x => T x.val.n) (fun x => x.val.Computed) := by
  obtain ⟨N,T,ht,hf,hr⟩ := s
  obtain ⟨M,hM⟩ := eventually_atTop.1 (mid_eventual p d b)
  let i := fun x : RunCase p d b four (max N M) => x.val
  have t := ((Job.frame p d b).restrict i).live
  have low (x : RunCase p d b four (max N M)) : Allowed four N (i x) :=
    ⟨x.property.1,(le_max_left ..).trans x.property.2⟩
  refine ⟨max N M,Job.visits p d T,ht.visits _ _,?_⟩
  refine (start (p:=p) (d:=d) (b:=b) (max N M)).seq (S:=fun x => T x.val.n+
    (kernelCost p d x.val.n+(T x.val.n+x.val.n.sqrt))) ?_
  intro Y Δ g v hw
  refine (hf (t.trans v) (fun y => low (g y)) hw).seq
    (S:=fun y => kernelCost p d (i (g y)).n+(T (i (g y)).n+(i (g y)).n.sqrt)) ?_
  intro Z Θ l v' hz
  refine (finish ((t.trans v).trans v') hr (fun z => low (g (l z))) hz).mono ?_
  intro z
  let x := g (l z)
  have he := hM x.val.n ((le_max_right N M).trans x.property.2) x.val rfl
  exact Nat.add_le_add_right (he.trans (Nat.mul_le_mul_left _ x.val.ok.resolution.2.1)) _

end

end BSV2.RAM.Main.Near
