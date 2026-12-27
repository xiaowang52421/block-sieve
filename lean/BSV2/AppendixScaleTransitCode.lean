import BSV2.AppendixScaleTransitAddress

/-! Calculate the physical full-grid address from a compact word
counter and a single inverse-rank access. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize Back flat_parts flat_lt flat_cover Physical)
variable {b B L G U N k a u r q : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] {D : Grid.Layout I}
  {C : Radix.Letters I}

def regs (s : Mem) (U V N a u r k L : ℕ) := frame s [U,V,N,a,u,r,k*(V*U),L]
def lineE := op .div (reg 0) (reg 1)
def groupE := op .div lineE (reg 2)
def siteE := indexE 6 (op .mod lineE (reg 2))
def coordE := op .mod (reg 0) (reg 1)
def rowE := op .add (op .mul groupE (reg 1)) coordE
def denseE := op .add (reg 4) (op .add (op .mul rowE (reg 3)) siteE)
def localE := op .add (reg 5) (reg 0)
def addressE (side : Bool) := if side then denseE else localE

structure Room (B N V U k r u a : ℕ) : Prop where
  back : r+N≤u
  localEnd : u+k*(V*U)≤a
  denseEnd : a+k*(U*N)≤B

variable (hr : Room B (total I) D.V U k r u a)
include hr

theorem addresses (s : Mem) (L : ℕ) (hb : Back D m r) (x : Point D k U) :
    let g := push (regs s U D.V (total I) a u r k L) (pos D x)
    Runs m g B 24 (addr D a u true x) denseE ∧ Runs m g B 3 (addr D a u false x) localE := by
  let g := push (regs s U D.V (total I) a u r k L) (pos D x)
  have hi := hr.back
  have hu := hr.localEnd
  have ha := hr.denseEnd
  have hV := D.size_le
  have hx := pos_lt x
  have h₁ : (D.index x.2.1).val < D.V := (D.index x.2.1).isLt
  have h₂ := x.2.2.isLt
  have h₃ := x.1.isLt
  have h₄ : D.siteKey x.2.1.val<total I := Fin.isLt _
  have h₅ := flat_lt h₃ h₂
  have h₆ := flat_lt h₅ h₄
  have h₇ := Nat.le_mul_of_pos_left U (Nat.zero_lt_of_lt h₃)
  have h₈ := Nat.le_mul_of_pos_right (k*U) (Nat.zero_lt_of_lt h₄)
  rw [Nat.mul_assoc] at h₆ h₈
  have aᵣ (i y : ℕ) (he : g i=y) (hy : y≤B) := slot_ok m i (s:=g) he hy
  have cq := aᵣ 0 (pos D x) rfl (by omega)
  have cu := aᵣ 1 U rfl (by omega)
  have cv := aᵣ 2 D.V rfl (by omega)
  have cn := aᵣ 3 (total I) rfl (by omega)
  have ca := aᵣ 4 a rfl (by omega)
  have cl := aᵣ 5 u rfl (by omega)
  have cr := aᵣ 6 r rfl (by omega)
  have hdiv := div_ok cq cu (by omega)
  have hmod := mod_ok cq cu (by omega)
  obtain ⟨hrow,hcol⟩ := flat_parts (x.1.val*D.V+(D.index x.2.1).val) x.2.2
  change pos D x/U=_ at hrow
  change pos D x%U=_ at hcol
  rw [hrow] at hdiv
  rw [hcol] at hmod
  have hgroup := div_ok hdiv cv (by omega)
  have hsite := mod_ok hdiv cv (by omega)
  obtain ⟨hf,hs⟩ := flat_parts x.1.val (D.index x.2.1)
  rw [hf] at hgroup
  rw [hs] at hsite
  have read := read_ok (add_ok cr hsite (by omega)) (hb x.2.1) (by omega)
  have row := add_ok (mul_ok hgroup cu (by omega)) hmod (by omega)
  exact ⟨add_ok ca (add_ok (mul_ok row cn (by omega)) read (by omega)) (by omega),
    add_ok cl cq (by omega)⟩

theorem apart (x y : Point D k U) (side : Bool) :
    addr D a u side x≠addr D a u (!side) y := by
  have hu := hr.localEnd
  have hx := pos_lt x
  have hy := pos_lt y
  have hd := (dense_bounds D.letters a x.1 x.2.1.val x.2.2).1
  have he := (dense_bounds D.letters a y.1 y.2.1.val y.2.2).1
  cases side <;> simp only [addr,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem after_back (x : Point D k U) (side : Bool) : r+total I≤addr D a u side x := by
  have hu := hr.localEnd
  have hb := hr.back
  have hd := (dense_bounds D.letters a x.1 x.2.1.val x.2.2).1
  unfold addr
  split <;> omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
