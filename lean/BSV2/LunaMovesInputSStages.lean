import BSV2.ResolutionContracts
import BSV2.LunaRateInputSBudget
import BSV2.RAMMainEnvelope

/-! The two transform stages, charged at the supplied input resolution. -/
namespace BSV2.RAM.AtResolution
open Main Main.Job Cost Filter Wave Boundary Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine Appendix.Gen.Emit
variable (p d b : ℕ) [hp : Fact p.Prime]

noncomputable section

def Forwards (N : ℕ) (T : ℕ → ℕ → ℕ) :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃f : X → Job p d b⦄, Live (Main.Job.frame p d b) Γ f →
    (∀ x, N≤(f x).n) → (∀ x, (f x).Entered (Γ.mem x)) →
    Work Γ (fun x => T (f x).n (f x).S) (fun x => (f x).Front)

def Backwards (N : ℕ) (T : ℕ → ℕ → ℕ) :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃f : X → Job p d b⦄, Live (Main.Job.frame p d b) Γ f →
    (∀ x, N≤(f x).n) → ∀ ⦃Y : ∀ x, (f x).Band⦄,
    (∀ x, (f x).Single ((f x).asRows (Y x)) (Γ.mem x)) →
    Work Γ (fun x => T (f x).n (f x).S) (fun x => (f x).Back (Y x))

def Stages (α : ℝ) :=
  ∃ (N k : ℕ) (T : ℕ → ℕ → ℕ), Budget α k T ∧ Forwards p d b N T ∧ Backwards p d b N T

variable {p d b} {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
  {f : X → Job p d b} {g : Y → X} {N : ℕ} {T : ℕ → ℕ → ℕ}

theorem finish (t : Live (Main.Job.frame p d b) Γ f) (h : Backwards p d b N T)
    (ha : ∀ x, N≤(f x).n) (hf : ∀ x, (f x).Front (Γ.mem x)) :
    Work Γ (fun x => (f x).midTime+(T (f x).n (f x).S+(f x).n.sqrt))
      (fun x => (f x).Computed) := by
  choose A B hA hB hs using fun x => (hf x).rows
  apply Work.seq (S:=fun x => T (f x).n (f x).S+(f x).n.sqrt) (middle t hs)
  intro Y Δ g v hm
  let y x := (f x).product ((f x).readBand (A x)) ((f x).readBand (B x))
  apply Work.seq (S:=fun z => (f (g z)).n.sqrt)
    (h (t.trans v) (fun z => ha (g z)) (Y:=fun z => y (g z)) hm)
  intro Z Θ k s hr
  apply extract ((t.trans v).trans s)
  intro z
  obtain ⟨C,hc,H⟩ := (hr z).rows
  exact ⟨A _,B _,C,hA _,hB _,hc,H⟩

def visits (p d : ℕ) (T : ℕ → ℕ → ℕ) (n S : ℕ) :=
  frontCost p d n+(T n S+(kernelCost p d n+(T n S+n.sqrt)))

theorem sqrt_budget (α : ℝ) : Budget α 0 (fun n _ => n.sqrt) := by
  apply Budget.linear α 1
  exact Filter.Eventually.of_forall fun n S _ => by omega

theorem cost_log {α : ℝ} {T : ℕ → ℕ → ℕ} (h : Budget α 0 T) (j : ℕ) :
    Budget α j (fun n S => ell n^j*T n S) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [hc] with n hn
  intro S hs
  specialize hn S hs
  rw [pow_zero,mul_one] at hn
  rw [Nat.mul_comm,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem visits_budget {α : ℝ} {T : ℕ → ℕ → ℕ} {k : ℕ} (h : Budget α k T) (p d : ℕ) :
    ∃ j, Budget α j (visits p d T) := by
  have h₁ : Budget α 0 (fun n _ => frontCost p d n) := (sqrt_budget α).scale _
  have h₂ : Budget α 256 (fun n _ => kernelCost p d n) := by
    apply ((cost_log (sqrt_budget α) 256).scale (midRate (p^(d+1)))).mono
    exact Filter.Eventually.of_forall fun n S _ => (Nat.mul_assoc ..).le
  exact ⟨_,h₁.add (h.add (h₂.add (h.add (sqrt_budget α))))⟩

abbrev RunCase (p d b : ℕ) [Fact p.Prime] (N : ℕ) := {x : Job p d b // N≤x.n}

def startFrame (p d b : ℕ) [Fact p.Prime] (N : ℕ) :=
  (Main.Job.frame p d b).pull (fun x : RunCase p d b N => x.val)

theorem fast [NeZero b] {α : ℝ} (h : Stages p d b α) :
    ∃ (N k : ℕ) (T : ℕ → ℕ → ℕ), Budget α k T ∧
      Work (startFrame p d b N) (fun x => T x.val.n x.val.S) (fun x => x.val.Computed) := by
  obtain ⟨N,k,T,ht,hf,hr⟩ := h
  obtain ⟨j,hj⟩ := visits_budget ht p d
  obtain ⟨M,hM⟩ := eventually_atTop.1 (mid_eventual p d b)
  let i := fun x : RunCase p d b (max N M) => x.val
  have t := ((Main.Job.frame p d b).restrict i).live
  have low (x : RunCase p d b (max N M)) : N≤(i x).n :=
    (le_max_left ..).trans x.property
  refine ⟨max N M,j,visits p d T,hj,?_⟩
  obtain ⟨c,B,K,hB,hK,H⟩ := depositBoth (p:=p) (d:=d) (b:=b)
  have w : Work (startFrame p d b (max N M)) (fun x => frontCost p d x.val.n)
      (fun x => x.val.Entered) := by
    have D : Work (startFrame p d b (max N M)) (fun x => (i x).span+(i x).n.sqrt)
        (fun x => (i x).Entered) :=
      ⟨c,_,_,t.wide hB,t.short hK,fun x => H (i x)⟩
    apply D.mono
    intro x
    rw [frontCost,add_mul,one_mul]
    exact Nat.add_le_add_right (i x).span_bound _
  apply Work.seq (S:=fun x => T x.val.n x.val.S+
    (kernelCost p d x.val.n+(T x.val.n x.val.S+x.val.n.sqrt))) w
  intro Y Δ g v hw
  apply Work.seq (S:=fun y => kernelCost p d (i (g y)).n+
    (T (i (g y)).n (i (g y)).S+(i (g y)).n.sqrt))
    (hf (t.trans v) (fun y => low (g y)) hw)
  intro Z Θ l s hz
  apply (finish ((t.trans v).trans s) hr (fun z => low (g (l z))) hz).mono
  intro z
  let x := g (l z)
  have he := hM x.val.n ((le_max_right N M).trans x.property) x.val rfl
  exact Nat.add_le_add_right (he.trans (Nat.mul_le_mul_left _ x.val.ok.resolution.2.1)) _

end
end BSV2.RAM.AtResolution
