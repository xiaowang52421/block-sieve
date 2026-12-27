import BSV2.WaveScatter
import BSV2.RAMScatterRun

/-! Real row memory. The four word indices are level, row group,
transform column and polynomial coordinate. Slots increase the low
row digit without changing the word address. -/
namespace BSV2.RAM.RowMem
open Wave Boundary Planes
variable {n S L b k t : ℕ} {P : Layout S}

def small (n : ℕ) : Fin n.sqrt ≃ BSV2.Small n where
  toFun i := ⟨i.val+1,mem_initial.mpr ⟨Nat.succ_pos _,i.isLt⟩⟩
  invFun i := ⟨i.val-1,by have := mem_initial.mp i.property; omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv i := Subtype.ext (Nat.sub_add_cancel (mem_initial.mp i.property).1)

def digit (x : Fin k) (y : Fin t) : Fin (k*t) :=
  ⟨x.val*t+y.val,by
    have h := Nat.mul_le_mul_right t x.isLt
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left y.isLt _).trans_le h⟩

theorem digit_inj {x x' : Fin k} {y y' : Fin t} :
    digit x y = digit x' y' ↔ x=x' ∧ y=y' := by
  have h (i : Fin k) (j : Fin t) : digit i j = finProdFinEquiv (i,j) :=
    Fin.ext (by change i.val*t+j.val=j.val+t*i.val; ac_rfl)
  rw [h,h,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]

def count (n : ℕ) (P : Layout S) (L : ℕ) := (H n+3)*chunks P.r L*P.N*P.e

def word (j : Level n) (u : WordIx P L) : Fin (count n P L) :=
  digit (digit (digit j u.1) u.2.1) u.2.2

def point (z : Site n P L) : Fin (count n P L) × Fin L := (word z.1 z.2.2,z.2.1)

theorem injective : Function.Injective (point (n:=n) (P:=P) (L:=L)) := by
  rintro ⟨j,l,d,k,a⟩ ⟨j',l',d',k',a'⟩ h
  change (digit (digit (digit j d) k) a,l) = (digit (digit (digit j' d') k') a',l') at h
  simp only [Prod.mk.injEq,digit_inj] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def atLabel (P : Layout S) (A : Tags n S) (hl : 0<L) (i : Fin n.sqrt) :=
  point (site hl (A.address P (small n i)))

def Stored (m : Mem) (a : ℕ) (v : Site n P L → ZMod b) :=
  ∀ (j : Level n) (u : WordIx P L), Rep (fun l => v (j,l,u)) (m (a+(word j u).val))

theorem send_eq (A : Tags n S) (hl : 0<L) (v : BSV2.Small n → ZMod b) (z : Site n P L) :
    deposit (atLabel P A hl) (v ∘ small n) (point z) = send A hl v z := by
  simp only [send,deposit,atLabel,Function.comp_apply,injective.eq_iff]
  exact (small n).sum_comp fun i => if site hl (A.address P i) = z then v i else 0

theorem row_store {m : Mem} {a : ℕ} {A : Tags n S} {hl : 0<L} {v : BSV2.Small n → ZMod b}
    (h : ∀ d, Rep (fun l => deposit (atLabel P A hl) (v ∘ small n) (d,l)) (m (a+d.val))) :
    Stored (P:=P) m a (send A hl v) := by
  intro j u
  have e : (fun l => send (P:=P) A hl v (j,l,u)) =
      (fun l => deposit (atLabel P A hl) (v ∘ small n) (word j u,l)) :=
    funext fun l => (send_eq A hl v (j,l,u)).symm
  rw [e]
  exact h _

end BSV2.RAM.RowMem
