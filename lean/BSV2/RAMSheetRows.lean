import BSV2.RAMSheetTicket

/-! The rectangular decoder table is indexed by the physical CRT row and a triple of coefficient indices. -/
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
variable [Fact (1<p^(d+1))]

variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def AtScale.entries (e : AtScale z v β i) (a j : ℕ) :=
  if ha : a<z.val.P.N then
    if hj : j<spanSize z v β then
      e.ticket (access z ⟨a,ha⟩) ((placeKey z v β).symm ⟨j,hj⟩)
    else 0
  else 0

theorem AtScale.lookup (e : AtScale z v β i) (a : Fin z.val.P.N) (w : Place z v β) :
    e.entries a.val (placeKey z v β w).val = e.ticket (access z a) w := by
  simp only [entries,a.isLt,(placeKey z v β w).isLt,↓reduceDIte,Fin.eta,Equiv.symm_apply_apply]
  rfl

variable {Ξ : Scope X} {Θ : Scope Y} {q : X → Request} {s l : X → ℕ}
  {R : ∀ y, Fin (u y).val.P.N}

omit [Fact (1<p^(d+1))] in
theorem Survey.span (h : Survey Ξ u q s l) :
    Curve.Ready Ξ (fun y => spanSize (u y) (q y) (s y)) :=
  ⟨h.group_size.count.mul (h.bands_count.count.mul h.extension.count),
    h.group_size.small.mul (h.bands_count.small.mul h.extension.small)⟩

theorem Survey.rows (h : Survey Ξ u q s l) :
    Gen.Rows Ξ (fun y => (u y).val.P.N) (fun y => spanSize (u y) (q y) (s y))
      (fun y => (h.spec y).entries) := by
  intro Y Θ g t i ci hi Z Ω f p j cj hj
  let H := h.scope (t.trans p)
  let w z := (placeKey (u (g (f z))) (q (g (f z))) (s (g (f z)))).symm ⟨j z,hj z⟩
  let K := Book.fin H.group_size.count H.group_size.small
  let J := Book.fin H.bands_count.count H.bands_count.small
  let T := Book.fin H.extension.count H.extension.small
  have c : (K.prod (J.prod T)).Known w := by
    apply Calc.congr cj
    intro z
    exact (congrArg Fin.val ((placeKey (u (g (f z))) (q (g (f z))) (s (g (f z)))).apply_symm_apply ⟨j z,hj z⟩)).symm
  have e := H.ticket_run (R:=fun z => ⟨i (f z),hi (f z)⟩) (ci.scope p) (w:=w)
    c.fst.calc c.snd.fst.calc c.snd.snd.calc
  apply e.congr
  intro z
  simp only [AtScale.entries,hi (f z),hj z,↓reduceDIte]
  rfl

end WideJob
end

end BSV2.RAM.Main.Job
