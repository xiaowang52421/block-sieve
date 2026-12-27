import BSV2.AppendixGridPhysical

/-! Read only the selected physical words and write a contiguous
compact batch. Lanes are copied as words and are never unpacked. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Moves
variable {X : Coding.Cell I e → V b L}

def gatherRegs (s : Mem) (N V u d r e : ℕ) := frame s [N,V,u,d,r,e*V]
def sourceRow := op .add (reg 3) (op .mul (op .div (reg 0) (reg 2)) (reg 1))
def site := op .mod (reg 0) (reg 2)
def gatherItem := Expr.load (op .add sourceRow (indexE 5 site))
def gather := stream 3 5 gatherItem
def gatherTime (e V : ℕ) := 3+22*e*V

def collectWord (m : Mem) (N V u r i : ℕ) := m (u+i/V*N+m (r+i%V))

omit [∀ i, DecidableEq (I i)] in
theorem collect_at (hv : Back D m r) (u : ℕ) (j : Fin e) (x : D.Site) :
    collectWord m (total I) D.V u r (j.val*D.V+(D.index x).val) =
      m (u+j.val*total I+D.siteKey x.val) := by
  obtain ⟨h₁,h₂⟩ := flat_parts j.val (D.index x)
  rw [collectWord,h₁,h₂,hv]

omit [∀ i, DecidableEq (I i)] in
theorem gatherItem_ok (s : Mem) (j : Fin e) (x : D.Site) (hv : Back D m r)
    (hs : Planes.Space b L B) (hx : Physical D.letters m u X)
    (hr : r+total I ≤ B) (hu : u+e*total I ≤ B) (d : ℕ) :
    Runs m (push (gatherRegs s (total I) D.V u d r e) (j.val*D.V+(D.index x).val))
      B 15 (m (u+j.val*total I+D.siteKey x.val)) gatherItem := by
  let f := push (gatherRegs s (total I) D.V u d r e) (j.val*D.V+(D.index x).val)
  have hi : (D.index x).val < D.V := Fin.isLt _
  have hv' := D.size_le
  have ht := Nat.mul_le_mul_left e hv'
  have hy := flat_lt j.isLt hi
  have hz : D.siteKey x.val < total I := Fin.isLt _
  have hf := flat_lt j.isLt hz
  have h₀ := Expr.slot_ok m 0 (s:=f) (x:=j.val*D.V+(D.index x).val) rfl
    (show j.val*D.V+(D.index x).val ≤ B by omega)
  have h₁ := Expr.slot_ok m 1 (s:=f) (x:=total I) rfl (show total I ≤ B by omega)
  have h₂ := Expr.slot_ok m 2 (s:=f) (x:=D.V) rfl (show D.V ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 (s:=f) (x:=u) rfl (show u ≤ B by omega)
  have h₅ := Expr.slot_ok m 5 (s:=f) (x:=r) rfl (show r ≤ B by omega)
  have hq := div_ok h₀ h₂ (by omega)
  have hm := mod_ok h₀ h₂ (by omega)
  obtain ⟨h₆,h₇⟩ := flat_parts j.val (D.index x)
  rw [h₆] at hq
  rw [h₇] at hm
  have hg := add_ok h₃ (mul_ok hq h₁ (by omega)) (by omega)
  have hxy := Expr.read_ok (add_ok h₅ hm (by omega)) (hv x) (by omega)
  exact load_ok (add_ok hg hxy (by omega)) ((hx j x.val).1.le.trans hs.fits)

theorem gather_ok (s : Mem) (hv : Back D m r) (hs : Planes.Space b L B)
    (hx : Physical D.letters m u X)
    (hr : r+total I ≤ d) (hu : u+e*total I ≤ B) (hd : d+e*D.V ≤ B)
    (hsep : u+e*total I ≤ d ∨ d+e*D.V ≤ u) :
    ∃ w, Cmd.Runs m (gatherRegs s (total I) D.V u d r e) B (gatherTime e D.V)
        w gather ∧ Keeps d (e*D.V) m w ∧ Packed D w d X := by
  let f := gatherRegs s (total I) D.V u d r e
  let z := collectWord m (total I) D.V u r
  have step (i : ℕ) (hi : i<e*D.V) (w : Mem) (hk : Keeps d i m w) (_ : ArrayAt w d i z) :
      Runs w (push f i) B 15 (z i) gatherItem := by
    obtain ⟨j,x,rfl⟩ := compact_cover D hi
    have hb := hv.transfer (w:=w) (fun i hi => hk i (Or.inl (hi.trans_le hr)))
    have hp := hx.transfer (w:=w) (fun i h => hk _ (by omega))
    have he := gatherItem_ok s j x hb hs hp (by omega) hu d
    have ht := flat_lt j.isLt (show D.siteKey x.val < total I from Fin.isLt _)
    rw [hk _ (by omega),← collect_at hv u j x] at he
    exact he
  obtain ⟨w,hw,hk,hy⟩ := stream_data (s:=f) (i:=3) (j:=5) hd rfl rfl z step
  refine ⟨w,hw.mono (by unfold gatherTime;exact le_of_eq (by ring)),hk,fun j x => ?_⟩
  change Rep (X (x.val,j)) (w (d+j.val*D.V+(D.index x).val))
  rw [Nat.add_assoc,hy _ (flat_lt j.isLt (D.index x).isLt)]
  unfold z
  rw [collect_at hv]
  exact hx j x.val

end Moves
end BSV2.Appendix.Gen.Emit.Grid
