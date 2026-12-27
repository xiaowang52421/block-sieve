import BSV2.AppendixGridJobs

/-! Executing all block calls from compressed descriptors. Each call
gets its actual width and addresses from memory. The argument charge
is 27 steps. The same physical table handles an arbitrary lane count. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}

def blockRegs (s : Mem) (M L t a d o N : ℕ) (p : Bool) :=
  frame s [M,L,t,a,d,p.toNat,widthAt o N,offsetAt o N]

def blockStart := op .add (reg 4) (indexE 8 (reg 0))

def operands : List Expr :=
  [reg 5,reg 2,indexE 7 (reg 0),reg 3,blockStart,blockStart,reg 6]

def dispatch (D : Bank.Driver) := D.batch operands

theorem Inside.lookups [NeZero b] (h : Inside P D B L a d R)
    (hp : P.Sound) (s : Mem) (p : Bool) (z : Address I → V b L)
    (hl : Ledger D m o) (ho : o+storage (total I) ≤ a) :
    Bank.Lookups P B d (jobs D a p z) m
      (blockRegs s D.M L P.base a d o (total I) p) 27 operands := by
  intro i w hw
  let u := push (blockRegs s D.M L P.base a d o (total I) p) i.val
  let j := blocks D i
  have ha := h.data
  have hd := (Nat.le_add_right ..).trans h.fits
  have hh := h.stop
  have hs := hp.header
  have h₂ := h.two
  have hi : i.val < D.M := i.isLt
  have hM := D.blocks_le
  have hN := D.size_le
  have hk : dim D.pairs j.val < 2^dim D.pairs j.val := Nat.lt_two_pow_self
  have he := D.disjoint_sites j
  have h₀ : ∀ j, a ≤ (jobs D a p z j).dst := fun j => Nat.le_add_right ..
  have hc (i : ℕ) (hi : i<a) := hw.before h₀ ((Nat.le_add_right ..).trans ha) hi
  have hl' := hl.transfer (w:=w) (fun j _ hu => hc j (hu.trans_le ho))
  have hw' := hl'.width (blocks D i)
  have ho' := hl'.offset (blocks D i)
  rw [blocks_serial] at hw' ho'
  unfold storage at ho
  have rn := Expr.slot_ok w 0 (s:=u) (x:=i.val) rfl (show i.val ≤ B by omega)
  have rL := Expr.slot_ok w 2 (s:=u) (x:=L) rfl
    (Nat.lt_two_pow_self.le.trans h.space.span)
  have rt := Expr.slot_ok w 3 (s:=u) (x:=P.base) rfl (show P.base ≤ B by omega)
  have ra := Expr.slot_ok w 4 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have rd := Expr.slot_ok w 5 (s:=u) (x:=d) rfl hd
  have rp := Expr.slot_ok w 6 (s:=u) (x:=p.toNat) rfl
    (p.toNat_le.trans (show 1 ≤ B by omega))
  have rw' := Expr.slot_ok w 7 (s:=u) (x:=widthAt o (total I)) rfl
    (show widthAt o (total I) ≤ B by unfold widthAt;omega)
  have ro := Expr.slot_ok w 8 (s:=u) (x:=offsetAt o (total I)) rfl
    (show offsetAt o (total I) ≤ B by unfold offsetAt;omega)
  have hw₁ := Expr.read_ok (add_ok rw' rn (by unfold widthAt;omega)) hw'
    (show dim D.pairs j.val ≤ B by omega)
  have ho₁ := Expr.read_ok (add_ok ro rn (by unfold offsetAt;omega)) ho'
    (show D.offset j.val ≤ B by omega)
  have hs₁ := add_ok ra ho₁ (show a+D.offset j.val ≤ B by omega)
  exact ⟨27,le_rfl,.cons rd (.cons rL (.cons hw₁ (.cons rt
    (.cons hs₁ (.cons hs₁ (.cons rp .nil))))))⟩

def visits (P : Bank.Plan b) (D : Layout I) :=
  3+∑ j ∈ D.tags, P.unitTime (dim D.pairs j)

theorem jobs_cost (P : Bank.Plan b) (D : Layout I) (a : ℕ) (p : Bool)
    (z : Address I → V b L) :
    P.batchTime 27 (jobs D a p z) ≤ visits P D := by
  apply le_trans (b:=P.batchTime 49 (jobs D a p z))
  · unfold Bank.Plan.batchTime
    exact Nat.add_le_add_left (sum_le_sum fun _ _ => by omega) _
  rw [P.dispatchTime,visits,← sum_attach D.tags]
  apply le_of_eq
  congr 1
  exact (blocks D).sum_comp (fun j => P.unitTime (dim D.pairs j.val))

end BSV2.Appendix.Gen.Emit.Grid
