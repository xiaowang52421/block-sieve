import BSV2.AppendixCubeDriver

/-! A forward or reverse copy of a packed cube. Reversal is a runtime
bit. Each copy costs at most 3+19*size, including loop control. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {p : Bool}

def orient (p : Bool) (x : BoolGrid k → V b L) : BoolGrid k → V b L :=
  if p then x ∘ mirror k else x

def turn (p : Bool) (x : BoolGrid k → V b L) :=
  orient p (transformed (orient p x))

theorem positive (x : BoolGrid k → V b L) : turn false x = transformed x := rfl

theorem negative (x : BoolGrid k → V b L) (y : BoolGrid k) (l : Fin L) :
    turn true x y l = lowerShear (fun i => x i l) y :=
  mirror_shear (fun i => x i l) y

def routed (p : Bool) (N i : ℕ) := if p then N-1-i else i

theorem routed_lt (p : Bool) (hi : i<N) : routed p N i < N := by
  unfold routed
  split <;> omega

theorem orient_at (p : Bool) (hx : Loaded (cubeCode k) m a x) (y : BoolGrid k) :
    Rep (orient p x y) (m (a+routed p (2^k) (cubeCode k y).val)) := by
  cases p with
  | false => exact hx y
  | true =>
    change Rep (x (mirror k y)) (m (a+(2^k-1-(cubeCode k y).val)))
    rw [← mirror_code]
    exact hx _

open Expr

def moveRegs (s : Mem) (p : Bool) (a d N : ℕ) := frame s [d,N,a,p.toNat]
def reverseIndex := op .sub (op .sub (reg 2) (lit 1)) (reg 0)
def moveIndex := branch (reg 4) reverseIndex (reg 0)
def move : Cmd := stream 0 1 (indexE 3 moveIndex)

theorem moveIndex_ok (s m : Mem) (p : Bool) (hi : i<N) (hn : N ≤ B) :
    Runs m (push (moveRegs s p a d N) i) B 9 (routed p N i) moveIndex := by
  let u := push (moveRegs s p a d N) i
  have hf := Expr.slot_ok m 4 (s:=u) (x:=p.toNat) rfl
    (show p.toNat ≤ B by cases p <;> simp;omega)
  have h := Expr.slot_ok m 0 (s:=u) (x:=i) rfl (hi.le.trans hn)
  cases p
  · exact (no_ok hf reverseIndex h).mono (by decide)
  · have hn' := Expr.slot_ok m 2 (s:=u) (x:=N) rfl hn
    exact yes_ok hf (by decide) (sub_ok (sub_ok hn' (lit_ok _ _ (by omega))) h) (reg 0)

theorem move_ok (s : Mem) (p : Bool) (hs : Planes.Space b L B)
    (ha : a+2^k ≤ B) (hd : d+2^k ≤ B)
    (hsep : a+2^k ≤ d ∨ d+2^k ≤ a) (hx : Loaded (cubeCode k) m a x) :
    ∃ w, Cmd.Runs m (moveRegs s p a d (2^k)) B (3+2^k*19) w move ∧
      Keeps d (2^k) m w ∧ Loaded (cubeCode k) w d (orient p x) := by
  let u := moveRegs s p a d (2^k)
  let f := fun i => m (a+routed p (2^k) i)
  have hn : 2^k ≤ B := (Nat.le_add_left _ _).trans hd
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  have step (i : ℕ) (hi : i < 2^k) (v : Mem) (hv : Keeps d i m v) (_ : ArrayAt v d i f) :
      Runs v (push u i) B 12 (f i) (indexE 3 moveIndex) := by
    have h := moveIndex_ok (a:=a) (d:=d) s v p hi hn
    have hr := routed_lt p hi
    have hi' := Expr.slot_ok v 3 (s:=push u i) (x:=a) rfl (show a ≤ B by omega)
    have he := add_ok hi' h (by omega)
    have hp := hx ((cubeCode k).symm ⟨_,hr⟩)
    rw [Equiv.apply_symm_apply] at hp
    exact (Expr.read_ok he (hv _ (by omega)) (hp.1.le.trans hs.fits)).mono (by decide)
  obtain ⟨w,hw,hk,hv⟩ := stream_data (i:=0) (j:=1) (s:=u) hd rfl rfl f step
  refine ⟨w,hw,hk,fun y => ?_⟩
  rw [hv _ (Fin.isLt _)]
  exact orient_at p hx y

end BSV2.Appendix.Gen.Emit.Bank
