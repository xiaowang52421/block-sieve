import BSV2.AppendixScaleRepeated

/-! During setup the accumulator uses a single packed lane. Extracting
an ordinary residue from it costs a bounded search depending only on b. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}


def probe := op .eq (op .mod (op .shr (reg 1) (reg 0)) (lit 2)) (lit 0)
def unpack (b : ℕ) (e : Expr) := Expr.save e (seek (lit b) probe)
def unpackTime (b : ℕ) := 12+10*b

theorem one_lane [NeZero b] {x : ℕ} {y : ZMod b} (hx : Rep (fun _ : Fin 1 => y) x)
    (hi : i≤y.val) : (x >>> i)%2=0 ↔ i<y.val := by
  have hv := ZMod.val_lt y
  let d : ZMod b := i
  have he : d.val=i := (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have hd := hx.2 d 0
  simp only [mul_one,Fin.val_zero,add_zero,he,Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq] at hd
  have hz : y=d ↔ y.val=i :=
    ⟨fun h => (congrArg ZMod.val h).trans he,fun h => by
      calc
        y = (y.val : ZMod b) := (ZMod.natCast_zmod_val y).symm
        _ = d := by rw [h]⟩
  rw [hz] at hd
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem unpack_ok [Fact (1<b)] {e : Expr} {y : ZMod b}
    (hb : b≤B) (hx : Gets m s B t (fun _ : Fin 1 => y) e) :
    Runs m s B (t+unpackTime b) y.val (unpack b e) := by
  have hb' : 1<b := Fact.out
  have hv := ZMod.val_lt y
  obtain ⟨x,hr,hx⟩ := hx
  have step (i : ℕ) (hi : i≤y.val) :
      Runs m (push (push s x) i) B 7 (if i<y.val then 1 else 0) probe := by
    let f := push (push s x) i
    have h₀ := slot_ok m 0 (s:=f) (x:=i) rfl (show i≤B by omega)
    have h₁ := slot_ok m 1 (s:=f) (x:=x) rfl (result_le hr)
    have ht := mod_ok (right_ok h₁ h₀) (lit_ok m f (show 2≤B by omega)) (by omega)
    simp only [← one_lane hx hi]
    exact eq_ok ht (lit_ok m f (Nat.zero_le B)) (by omega)
  have h := seek_ok (lit_ok m (push s x) hb) hv.le (hv.le.trans hb) step
  exact (save_ok hr h).mono (by unfold unpackTime;omega)

def unroll (b : ℕ) := stream 2 0 (unpack b (indexE 2 (reg 0)))
def unrollTime (b U : ℕ) := 3+U*(11+unpackTime b)

theorem unroll_ok [Fact (1<b)] {C : Fin U → ZMod b} (s : Mem) (hs : Planes.Space b 1 B)
    (hx : Vector m u (spread 1 C)) (hu : u+U≤B) (hh : h+U≤B) (hp : Apart u U h U) :
    ∃ v, Cmd.Runs m (frame s [U,u,h]) B (unrollTime b U) v (unroll b) ∧
      Keeps h U m v ∧ Raw v h C := by
  let g := frame s [U,u,h]
  let P (i x : ℕ) := ∀ hi : i<U, x=(C ⟨i,hi⟩).val
  have step (i : ℕ) (hi : i<U) (v : Mem) (hv : Keeps h i m v) (_ : Filled h i P v) :
      ∃ x, Runs v (push g i) B (4+unpackTime b) x
        (unpack b (indexE 2 (reg 0))) ∧ P i x := by
    let z := push g i
    have h₀ := slot_ok v 0 (s:=z) (x:=i) rfl (show i≤B by omega)
    have h₂ := slot_ok v 2 (s:=z) (x:=u) rfl (show u≤B by omega)
    have hl := (hx.transfer (hv.subset le_rfl (by omega)) hp).access hs hu h₂ ⟨i,hi⟩ h₀
    exact ⟨_,unpack_ok hs.base hl,fun _ => rfl⟩
  obtain ⟨v,hv,hk,hy⟩ := stream_ok (s:=g) (i:=2) (j:=0) hh rfl rfl P step
  exact ⟨v,hv.mono (by unfold unrollTime;exact le_of_eq (by ring)),hk,fun i => hy _ i.isLt i.isLt⟩

end BSV2.Appendix.Product.Machine.Scale
