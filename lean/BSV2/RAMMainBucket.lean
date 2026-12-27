import BSV2.RAMMainPanel

/-! The kernel is used for the mathematical specification only.
The physical implementation is the same fixed RAM program for every size. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

abbrev Band (x : Job p d b) := x.FreqIx → ZMod (p^(d+1))

def kernel (x : Job p d b) : LocalKernel x.basis x.Q := by
  letI : Fact (1<p^(d+1)) := ⟨two p d⟩
  exact (Short.local_kernel x.basis x.rank_pos (radix_choice p) (radix_unit d hp.out) x.Q).choose

def operand (x : Job p d b) (A : x.Band) (r : x.Index) :
    Plane x.Q x.U → V (p^(d+1)) x.lanes := packGroup A r

def product (x : Job p d b) (A B : x.Band) : x.Band := fun z =>
  x.kernel.act (fun i => A (z.1,i)) (fun i => B (z.1,i))
    (fun i => Wave.weights x.design.data x.n (z.1,i)) z.2

def offset (x : Job p d b) (j : ℕ) (r : x.Index) := block x.n j+r.val*x.cells

theorem many_pack {q h e s N : ℕ} {E : Type} [CommRing E] [Algebra (ZMod q) E]
    {W : PowerVec (ZMod q) E e} (K : LocalKernel W s)
    (A B : Fin N × Plane s e → ZMod q) (Z : Fin N × Plane (2*(2*s)) e → ZMod q)
    (r : Wave.Group q h N) :
    K.many (packGroup A r) (packGroup B r) (packGroup Z r) =
      packGroup (fun z : Fin N × Plane s e =>
        K.act (fun i => A (z.1,i)) (fun i => B (z.1,i)) (fun i => Z (z.1,i)) z.2) r := by
  funext i l
  rw [LocalKernel.many_spec]
  by_cases hl : Wave.index r l < N
  · simp only [packGroup,dite_eq_left hl]
  simp only [packGroup,dite_eq_right hl]
  exact act_zero K _ _ _

theorem group_eq (x : Job p d b) (A B : x.Band) (r : x.Index) :
    x.kernel.many (x.operand A r) (x.operand B r) (x.panel r) =
    x.operand (x.product A B) r :=
  many_pack (h:=H x.n) x.kernel A B (Wave.weights x.design.data x.n) r

theorem striped (x : Job p d b) (m : Mem) (j : ℕ) (A : x.Band) :
    Switch.Striped (P:=x.P) (n:=x.n) m (block x.n j) A ↔
    ∀ r : x.Index, Freq.Sheet m (x.offset j r) (x.operand A r) := by
  have e (r : x.Index) (i : Fin x.Q) (k : Fin x.U) :
      block x.n j+(Switch.band (P:=x.P) (n:=x.n) (b:=p^(d+1)) r i k).val =
      x.offset j r+i.val*x.U+k.val := by
    change block x.n j+((r.val*x.Q+i.val)*x.U+k.val) =
      block x.n j+r.val*(x.Q*x.U)+i.val*x.U+k.val
    ring
  constructor
  · intro h r i k
    have := h r i k
    rw [e] at this
    exact this
  intro h r i k
  rw [e r i k]
  exact h r i k

end

end BSV2.RAM.Main.Job
