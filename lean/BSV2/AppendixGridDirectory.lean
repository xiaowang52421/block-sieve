import BSV2.AppendixGridRadices

/-! Linear directory generation. At axis i the first i metadata
triples already contain the true arithmetic strides and absolute
table pointers. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}

def Published (I : Fin G → Type) [∀ i, Fintype (I i)] (m : Mem) (h F i : ℕ) :=
  ∀ j : Fin G, j.val < i → Triple m (h+3*j.val) (Radix.sizes I j)
    (Radix.weight (Radix.sizes I) j) (blocksAt h G F j.val)

theorem Published.transfer (hx : Published I m h F i) (hw : ∀ l < h+3*i, w l=m l) :
    Published I w h F i := by
  intro j hj
  obtain ⟨h₁,h₂,h₃⟩ := hx j hj
  exact ⟨(hw _ (by omega)).trans h₁,(hw _ (by omega)).trans h₂,(hw _ (by omega)).trans h₃⟩

theorem Published.directory (hx : Published I m h F G) (hr : Radices I m r F c) :
    Directory I m h (h+extent G F) := by
  refine ⟨by unfold extent;omega,fun i => (hx _ i.isLt).first,
    fun i => (hx _ i.isLt).second,?_⟩
  intro i
  change m (h+3*i.val+2)+3*Radix.sizes I i ≤ _
  rw [(hx _ i.isLt).third,← blocks_end]
  apply le_trans _ (blocks_mono h G F i.isLt)
  rw [blocks_step]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr.bound i)) _

def directoryRegs (s : Mem) (G r F h : ℕ) := frame s [G,r,F,h]
def place := op .add (reg 4) (op .mul (lit 3) (reg 0))
def previous (j : ℕ) := Expr.load (op .sub place (lit j))
def strideE := branch (reg 0) (op .mul (previous 3) (previous 2)) (lit 1)
def pointerE := op .add (op .add (reg 4) (op .mul (lit 3) (reg 1)))
  (op .mul (lit 3) (op .mul (reg 0) (reg 3)))
def headerCode := Cmd.call [place,indexE 2 (reg 0),strideE,pointerE] triple
def headers := Cmd.repeatN (reg 0) headerCode

theorem place_ok (s m : Mem) (i : Fin G) (r F : ℕ) (hh : h+3*G ≤ B) :
    Runs m (push (directoryRegs s G r F h) i.val) B 5 (h+3*i.val) place := by
  let u := push (directoryRegs s G r F h) i.val
  have hi := i.isLt
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=i.val) rfl (show i.val ≤ B by omega)
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  exact add_ok h₄ (mul_ok (lit_ok _ _ (show 3 ≤ B by omega)) h₀ (by omega)) (by omega)

theorem stride_ok (s : Mem) (i : Fin G) (hr : Radices I m r F c) (hh : h+extent G F ≤ B)
    (hp : Published I m h F i.val) (hN : 0<total I) (hn : total I ≤ B) :
    Runs m (push (directoryRegs s G r F h) i.val) B 21
      (Radix.weight (Radix.sizes I) i) strideE := by
  let u := push (directoryRegs s G r F h) i.val
  have hi := i.isLt
  have hf : F ≤ B := by
    unfold extent at hh
    have h₁ : F ≤ G*F := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hh' : h+3*G ≤ B := by unfold extent at hh;omega
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=i.val) rfl (show i.val ≤ B by omega)
  by_cases he : i.val=0
  · rw [initial_weight _ _ he]
    rw [he] at h₀
    exact (no_ok h₀ _ (lit_ok _ _ (show 1 ≤ B by omega))).mono (by decide)
  let j : Fin G := ⟨i.val-1,by omega⟩
  have hj : i.val=j.val+1 := by unfold j;dsimp;omega
  have hy := hp j (by omega)
  have ha := place_ok s m i r F hh'
  have h₁ := sub_ok ha (lit_ok _ _ (show 3 ≤ B by omega))
  have h₂ := sub_ok ha (lit_ok _ _ (show 2 ≤ B by omega))
  rw [show h+3*i.val-3=h+3*j.val by omega] at h₁
  rw [show h+3*i.val-2=h+3*j.val+1 by omega] at h₂
  have h₁' := Expr.read_ok h₁ hy.first ((hr.bound j).trans hf)
  have h₂' := Expr.read_ok h₂ hy.second (stride_le hN hn j)
  have hb := stride_le hN hn i
  rw [next_weight _ _ _ hj] at hb ⊢
  exact yes_ok h₀ he (mul_ok h₁' h₂' hb) _

end BSV2.Appendix.Gen.Emit.Grid.Clock
