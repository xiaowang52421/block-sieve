import BSV2.RAMSetup
import BSV2.BoundaryMarking

/-! Every multiple crossed out by the initial sieve causes a real store,
including redundant stores. Index zero is a harmless unused sentinel. -/
namespace BSV2.RAM

theorem Keeps.write_at {m : Mem} {d N x : ℕ} (hl : d ≤ x) (hu : x < d+N) (z : ℕ) :
    Keeps d N m (write m x z) := by
  intro i hi
  exact ite_eq_right (show i ≠ x by omega)

namespace Sieve
open Expr Boundary Finset
variable {M B p d i j k z : ℕ} {m s : Mem} {F : Finset ℕ}

def bitmap (m : Mem) (d M : ℕ) (F : Finset ℕ) :=
  ArrayAt m d (M+1) (fun z => if z ∈ F then 1 else 0)

def partialRow (p i : ℕ) : Finset ℕ := (range i).image fun a => (a+2)*p
def rowLength (M p : ℕ) := M/p-1

theorem entire (M p : ℕ) : partialRow p (rowLength M p) = strikes M p := by
  ext z
  simp only [partialRow,rowLength,strikes,mem_image,mem_range,mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i+2,by omega,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t-2,by omega,by rw [Nat.sub_add_cancel ht.1]⟩

theorem partial_succ (p i : ℕ) :
    partialRow p (i+1) = insert ((i+2)*p) (partialRow p i) := by
  rw [partialRow,partialRow,range_add_one,image_insert]

theorem bitmap_set (hm : bitmap m d M F) (z : ℕ) :
    bitmap (write m (d+z) 1) d M (insert z F) := by
  intro i hi
  by_cases h : i = z
  · subst i
    simp [write]
  · simp only [write,Nat.add_right_inj,mem_insert,h,false_or]
    exact hm _ hi

def countE (j k : ℕ) := op .sub (op .div (reg j) (reg k)) (lit 1)
def crossE (i k : ℕ) := op .add (reg (i+1)) (op .mul (op .add (reg 0) (lit 2)) (reg (k+1)))
def mark (i j k : ℕ) : Cmd := .repeatN (countE j k) (.store (crossE i k) (lit 1))

theorem mark_ok (hf : bitmap m d M F) (hw : d+(M+1) ≤ B)
    (hd : s i = d) (hm : s j = M) (hk : s k = p) (hp : 0 < p) (hu : p ≤ M) :
    ∃ w, Cmd.Runs m s B (8+12*rowLength M p) w (mark i j k) ∧
      Keeps d (M+1) m w ∧ bitmap w d M (F ∪ strikes M p) := by
  let I (r : ℕ) (v : Mem) := Keeps d (M+1) m v ∧ bitmap v d M (F ∪ partialRow p r)
  have a := slot_ok m j hm (show M ≤ B by omega)
  have b := slot_ok m k hk (show p ≤ B by omega)
  have c := sub_ok (div_ok a b hp) (lit_ok m s (by omega : 1 ≤ B))
  have base : I 0 m := ⟨Keeps.refl _ _ _,by simpa [partialRow] using hf⟩
  have step (r : ℕ) (hr : r < rowLength M p) (v : Mem) (hv : I r v) :
      ∃ w, Cmd.Runs v (push s r) B 9 w (.store (crossE i k) (lit 1)) ∧ I (r+1) w := by
    have hq : r+2 ≤ M/p := by unfold rowLength at hr; omega
    have hl := hq.trans (Nat.div_le_self ..)
    have hx := (Nat.le_div_iff_mul_le hp).mp hq
    let u := push s r
    have x := slot_ok v 0 (s:=u) (x:=r) rfl (show r ≤ B by omega)
    have y := slot_ok v (k+1) (s:=u) hk (show p ≤ B by omega)
    have z := slot_ok v (i+1) (s:=u) hd (show d ≤ B by omega)
    have l := add_ok x (lit_ok _ _ (show 2 ≤ B by omega)) (by omega)
    have addr := add_ok z (mul_ok l y (hx.trans (by omega))) (by omega)
    refine ⟨_,Cmd.store_ok addr (lit_ok v u (show 1 ≤ B by omega)),
      hv.1.trans (Keeps.write_at (by omega) (by omega) _),?_⟩
    rw [partial_succ,union_insert]
    exact bitmap_set hv.2 _
  obtain ⟨w,hw',hk',hw''⟩ := Cmd.repeat_const c I base step
  rw [← entire]
  change bitmap w d M (F ∪ partialRow p (rowLength M p)) at hw''
  exact ⟨w,hw'.mono (by unfold rowLength; omega),hk',hw''⟩

end Sieve
end BSV2.RAM
