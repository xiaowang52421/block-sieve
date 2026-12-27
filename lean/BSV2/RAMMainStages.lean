import BSV2.RAMMainExit

/-! Separate the two long-transform implementations from all local
operations. Both directions must run as fixed commands with explicit costs. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

structure Front (x : Job p d b) (w : Mem) : Prop where
  rows : ∃ A B : x.Rows, x.primal (x.massVector x.F) A ∧ x.primal (x.massVector x.G) B ∧
    x.PairRows A B w

structure Back (x : Job p d b) (T : x.Band) (w : Mem) : Prop where
  rows : ∃ C : x.Rows, x.adjoint T C ∧ x.Single C w

def Allowed (a : ℕ → ℕ) (N : ℕ) (x : Job p d b) :=
  (x.a=a ∧ x.S=resolution x.a x.n) ∧ N≤x.n

def Forwards (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (N : ℕ) (T : ℕ → ℕ) :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃f : X → Job p d b⦄, Live (frame p d b) Γ f →
    (∀ x, Allowed a N (f x)) → (∀ x, (f x).Entered (Γ.mem x)) →
    Work Γ (fun x => T (f x).n) (fun x => (f x).Front)

def Backwards (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (N : ℕ) (T : ℕ → ℕ) :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃f : X → Job p d b⦄, Live (frame p d b) Γ f →
    (∀ x, Allowed a N (f x)) → ∀ ⦃Y : ∀ x, (f x).Band⦄,
    (∀ x, (f x).Single ((f x).asRows (Y x)) (Γ.mem x)) →
    Work Γ (fun x => T (f x).n) (fun x => (f x).Back (Y x))

def Stages (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) :=
  ∃ (N k : ℕ) (T : ℕ → ℕ), Budgeted a k T ∧
    Forwards p d b a N T ∧ Backwards p d b a N T

variable {a₀ T : ℕ → ℕ} {N : ℕ}

theorem finish (t : Live (frame p d b) Γ f) (h : Backwards p d b a₀ N T)
    (ha : ∀ x, Allowed a₀ N (f x)) (hf : ∀ x, (f x).Front (Γ.mem x)) :
    Work Γ (fun x => (f x).midTime+(T (f x).n+(f x).n.sqrt))
      (fun x => (f x).Computed) := by
  choose A B hA hB hs using fun x => (hf x).rows
  apply Work.seq (S:=fun x => T (f x).n+(f x).n.sqrt) (middle t hs)
  intro Y Δ g v hm
  let y x := (f x).product ((f x).readBand (A x)) ((f x).readBand (B x))
  apply Work.seq (S:=fun z => (f (g z)).n.sqrt)
    (h (t.trans v) (fun z => ha (g z)) (Y:=fun z => y (g z)) hm)
  intro Z Θ k s hr
  apply extract ((t.trans v).trans s)
  intro z
  obtain ⟨C,hc,H⟩ := (hr z).rows
  exact ⟨A _,B _,C,hA _,hB _,hc,H⟩

end

end BSV2.RAM.Main.Job
