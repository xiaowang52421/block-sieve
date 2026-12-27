import BSV2.RAMSheetRows

/-! Convert the physical table addresses back to their triple of loop indices at every row. -/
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

def sheetSize (z : WideJob p d b) (v : Request) (β : ℕ) :=
  z.val.P.N*spanSize z v β

def AtScale.lineAt (e : AtScale z v β i) (k : ℕ) :=
  e.entries (k/spanSize z v β) (k%spanSize z v β)

def AtScale.Stored (e : AtScale z v β i) (a : ℕ) (w : Mem) :=
  ∀ (j : Fin z.val.P.N) (k : Place z v β),
    w (a+(j.val*spanSize z v β+(placeKey z v β k).val))=e.ticket (access z j) k

theorem lookup_rect {a M N : ℕ} {w : Mem} {F : ℕ → ℕ → ℕ}
    (h : ArrayAt w a (M*N) (fun k => F (k/N) (k%N))) {j k : ℕ} (hj : j<M) (hk : k<N) :
    w (a+(j*N+k))=F j k := by
  have hp := Nat.zero_lt_of_lt hk
  have bound : j*N+k < M*N := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hj)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hk _
  refine (h _ bound).trans ?_
  change F ((j*N+k)/N) ((j*N+k)%N) = _
  rw [Nat.mul_comm j,Nat.mul_add_div hp,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk,Nat.add_zero]

theorem AtScale.stored {a : ℕ} {w : Mem} (e : AtScale z v β i)
    (h : ArrayAt w a (sheetSize z v β) e.lineAt) : e.Stored a w := by
  intro j k
  exact (lookup_rect (F:=e.entries) (M:=z.val.P.N) (N:=spanSize z v β) h
    j.isLt (placeKey z v β k).isLt).trans (e.lookup j k)

variable {Ξ : Scope X} {Θ : Scope Y} {q : X → Request} {s l : X → ℕ}
  {R : ∀ y, Fin (u y).val.P.N}

theorem Survey.table (h : Survey Ξ u q s l) :
    Table Ξ (fun y => sheetSize (u y) (q y) (s y)) (fun y => (h.spec y).lineAt) :=
  h.rows.table h.span.count

end WideJob
end

end BSV2.RAM.Main.Job
