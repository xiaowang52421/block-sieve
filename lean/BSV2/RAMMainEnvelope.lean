import BSV2.RAMMainStages

/-! The remaining stage budget may depend on the fixed modulus and
the denominator schedule. No exponent here depends on the input size. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section
open Filter

def kernelCost (p d n : ℕ) := midRate (p^(d+1))*ell n^256*n.sqrt

def visits (p d : ℕ) (T : ℕ → ℕ) (n : ℕ) :=
  frontCost p d n+(T n+(kernelCost p d n+(T n+n.sqrt)))

theorem sqrt_budget (a : ℕ → ℕ) : Budgeted a 0 Nat.sqrt :=
  (Gen.design_budget a).mono (Eventually.of_forall fun _ => Nat.le_add_right ..)

theorem cost_log {a t : ℕ → ℕ} (h : Budgeted a 0 t) (j : ℕ) :
    Budgeted a j (fun n => ell n^j*t n) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [hc] with n hn
  rw [pow_zero,mul_one] at hn
  rw [Nat.mul_comm,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem visits_budget {a T : ℕ → ℕ} {k : ℕ} (h : Budgeted a k T) (p d : ℕ) :
    ∃ j, Budgeted a j (visits p d T) := by
  have h₁ : Budgeted a 0 (frontCost p d) := (sqrt_budget a).scale _
  have h₂ : Budgeted a 256 (kernelCost p d) := by
    apply ((cost_log (sqrt_budget a) 256).scale (midRate (p^(d+1)))).mono
    exact Eventually.of_forall fun _ => (Nat.mul_assoc ..).le
  exact ⟨_,h₁.add (h.add (h₂.add (h.add (sqrt_budget a))))⟩

abbrev RunCase (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (N : ℕ) :=
  {x : Job p d b // Allowed a N x}

def startFrame (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (N : ℕ) :=
  (frame p d b).pull (fun x : RunCase p d b a N => x.val)

theorem fast [NeZero b] {a : ℕ → ℕ} (h : Stages p d b a) :
    ∃ (N k : ℕ) (T : ℕ → ℕ), Budgeted a k T ∧
      Work (startFrame p d b a N) (fun x => T x.val.n) (fun x => x.val.Computed) := by
  obtain ⟨N,k,T,ht,hf,hr⟩ := h
  obtain ⟨j,hj⟩ := visits_budget ht p d
  obtain ⟨M,hM⟩ := eventually_atTop.1 (mid_eventual p d b)
  let i := fun x : RunCase p d b a (max N M) => x.val
  have t := ((frame p d b).restrict i).live
  have low (x : RunCase p d b a (max N M)) : Allowed a N (i x) :=
    ⟨x.property.1,(le_max_left ..).trans x.property.2⟩
  refine ⟨max N M,j,visits p d T,hj,?_⟩
  obtain ⟨c,B,K,hB,hK,H⟩ := depositBoth (p:=p) (d:=d) (b:=b)
  have w : Work (startFrame p d b a (max N M)) (fun x => frontCost p d x.val.n)
      (fun x => x.val.Entered) := by
    have D : Work (startFrame p d b a (max N M)) (fun x => (i x).span+(i x).n.sqrt)
        (fun x => (i x).Entered) :=
      ⟨c,_,_,t.wide hB,t.short hK,fun x => H (i x)⟩
    apply D.mono
    intro x
    rw [frontCost,add_mul,one_mul]
    exact Nat.add_le_add_right (i x).span_bound _
  apply Work.seq (S:=fun x => T x.val.n+(kernelCost p d x.val.n+(T x.val.n+x.val.n.sqrt))) w
  intro Y Δ g v hw
  apply Work.seq (S:=fun y => kernelCost p d (i (g y)).n+(T (i (g y)).n+(i (g y)).n.sqrt))
    (hf (t.trans v) (fun y => low (g y)) hw)
  intro Z Θ l s hz
  apply (finish ((t.trans v).trans s) hr (fun z => low (g (l z))) hz).mono
  intro z
  let x := g (l z)
  have he := hM x.val.n ((le_max_right N M).trans x.property.2) x.val rfl
  exact Nat.add_le_add_right (he.trans (Nat.mul_le_mul_left _ x.val.ok.resolution.2.1)) _

end

end BSV2.RAM.Main.Job
