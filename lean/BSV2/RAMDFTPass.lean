import BSV2.RAMButterfly

/-! A complete pass and the arguments supplied by the outer loop. -/
namespace BSV2.RAM.DFT
open Expr BSV2.Dyadic
variable {m : Mem} {X M A T B a i j k d : ℕ} {x : ℕ → Ring X}

def pass := stream 0 1 butterflyWord

theorem pass_ok (s : Mem) (h : Fit X B) (hm : 0 < M) (ha : 0 < A)
    (hd : 2*M ∣ 2*X) (he : T=2*M*A) (hb : a+T+T ≤ B)
    (f : ArrayAt m a T (values (layer X M (2*A) x))) :
    ∃ w, Cmd.Runs m (frame s [a+T,T,a,M,A,X,modulus X]) B (3+T*62) w pass ∧
      Keeps (a+T) T m w ∧ ArrayAt w (a+T) T (values (layer X (2*M) A x)) := by
  subst T
  let v := frame s [a+2*M*A,2*M*A,a,M,A,X,modulus X]
  refine stream_data (m:=m) (s:=v) (i:=0) (j:=1) (t:=55) hb rfl rfl _ ?_
  intro i hi w hw _
  exact butterflyWord_ok (s:=push v i) (a:=a) (i:=i)
    ⟨h,hm,ha,hd,hi,by omega,rfl,rfl,rfl,rfl,rfl,rfl⟩ (f.left hw le_rfl)

def stageSize := op .shl (lit 1) (reg 0)
def source := op .add (reg 3) (op .mul (reg 0) (reg 2))
def operands := [op .add source (reg 2),reg 2,source,stageSize,
  op .div (reg 2) (op .mul (lit 2) stageSize),reg 4,reg 5]

def regs (s : Mem) (k T d X : ℕ) := frame s [k,T,d,X,modulus X]

theorem operands_ok (s m : Mem) (h : Fit X B) (ht : 0 < T)
    (hd : 2*2^j ∣ 2*X) (hb : d+j*T+T+T ≤ B) (k : ℕ) :
    Args m (push (regs s k T d X) j) B 32
      [d+j*T+T,T,d+j*T,2^j,T/(2*2^j),X,modulus X] operands := by
  let v := push (regs s k T d X) j
  have hx := h.period
  have hj := Nat.le_of_dvd (show 0 < 2*X from Nat.mul_pos (by decide) h.pos) hd
  have h₀ := Nat.le_mul_of_pos_right j ht
  have R := slot_ok m 0 (s:=v) (x:=j) rfl (by omega : j ≤ B)
  have T₀ := slot_ok m 2 (s:=v) (x:=T) rfl (by omega : T ≤ B)
  have D := slot_ok m 3 (s:=v) (x:=d) rfl (by omega : d ≤ B)
  have X₀ := slot_ok m 4 (s:=v) (x:=X) rfl (by omega : X ≤ B)
  have V := slot_ok m 5 (s:=v) (x:=modulus X) rfl h.arithmetic.base
  have S := add_ok D (mul_ok R T₀ (by omega : j*T ≤ B)) (by omega : d+j*T ≤ B)
  have M := exp_ok R (by omega : 2^j ≤ B)
  have P := div_ok T₀ (mul_ok (lit_ok m v h.two) M (by omega : 2*2^j ≤ B)) (by positivity)
  exact .cons (add_ok S T₀ (by omega)) (.cons T₀ (.cons S (.cons M (.cons P
    (.cons X₀ (.cons V .nil))))))

end BSV2.RAM.DFT
