import BSV2.AppendixRule

/-!
Explicit numerical bounds for one template. Put q=2^t, L=l a,
M=l q^((l-1)a)+1. The low rectangles contribute only a constant times
the number of labels per frequency row. All constants below are natural
number expressions in fixed finite parameters.
-/
namespace BSV2.Appendix
variable {l p ν a t T M b : ℕ}

def degreeWeight (l a : ℕ) := (l-1)*(l*a)^(l-1)

def labelWeight (l a T : ℕ) := (l*a*T).choose a*(l+1)+2

def callWeight (l p ν a T : ℕ) :=
  2*powerExp p l ν * (l*(2*(degreeWeight l a+1))*labelWeight l a T) +
    4*(degreeWeight l a+1)

theorem auxDim_eq (l a t : ℕ) :
    auxDim l (l*a) t = degreeWeight l a * (2^t)^(l-1) := by
  rw [auxDim,mul_pow,degreeWeight,mul_assoc]

theorem groups_ge (hl : 1 ≤ l) (a t : ℕ) :
    (2^t)^((l-1)*a) ≤ groups l a t :=
  (Nat.le_mul_of_pos_left _ hl).trans (Nat.le_succ _)

theorem groups_upper (l a t : ℕ) :
    groups l a t ≤ (l+1)*(2^t)^((l-1)*a) := by
  rw [groups,Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by positivity)) _

theorem groups_labels (hl : 1 ≤ l) (a t : ℕ) :
    (2^t)^a * groups l a t ≤ (l+1)*(2^t)^(l*a) := by
  calc
    _ ≤ (2^t)^a * ((l+1)*(2^t)^((l-1)*a)) := Nat.mul_le_mul_left _ (groups_upper ..)
    _ = _ := by
      rw [mul_left_comm,← pow_add,show a+(l-1)*a=l*a by
        rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hl)]]

theorem width_lower (l a t : ℕ) : groups l a t ≤ blockWidth l a t := by
  unfold blockWidth dimensions frameDim
  omega

theorem width_two (l a t : ℕ) : 2 ≤ blockWidth l a t := by
  have hp := groups_pos l a t
  unfold blockWidth dimensions frameDim
  omega

theorem width_upper (hl : 1 ≤ l) (ha : 1 ≤ a) (t : ℕ) :
    blockWidth l a t ≤ 2*(degreeWeight l a+1)*groups l a t := by
  have h1 : (2^t)^(l-1) ≤ groups l a t :=
    (Nat.pow_le_pow_right (by positivity) (Nat.le_mul_of_pos_right _ ha)).trans
      (groups_ge hl a t)
  rw [blockWidth,dimensions,frameDim,auxDim_eq,mul_assoc 2 _ (groups ..),
    Nat.succ_mul (degreeWeight l a),add_comm (groups l a t)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _)

theorem kernel_width (l a t : ℕ) :
    2*(auxDim l (l*a) t+1) ≤ 2*(degreeWeight l a+1)*(2^t)^(l-1) := by
  rw [auxDim_eq,mul_assoc 2 (degreeWeight l a+1),Nat.succ_mul (degreeWeight l a)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.one_le_pow (l-1) (2^t) (by positivity)) _)

theorem route_le (hl : 1 ≤ l) (a t T J d : ℕ) :
    routeCount l (groups l a t) (l*a) t T a J d ≤
      (J*(2^t)^(l*a))*(l*d*labelWeight l a T*(t+1)^(l*a)) := by
  let L := l*a
  let R := (2^t)^L
  let D := (L*T).choose a
  let P := (t+1)^L
  have h1 : (2^t)^a * groups l a t ≤ (l+1)*R*P :=
    (groups_labels hl a t).trans (Nat.le_mul_of_pos_right _ (by unfold P; positivity))
  rw [routeCount]
  calc
    _ = D*((2^t)^a * groups l a t)*(l*(J*d)) + l*(J*(2*R*P*d)) := by
      unfold D P R L
      ring
    _ ≤ D*((l+1)*R*P)*(l*(J*d)) + l*(J*(2*R*P*d)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) _
    _ = _ := by unfold D P R L labelWeight; ring

theorem checks_times (hM : 1 ≤ M) (l b : ℕ) :
    2*checks l M b*M ≤ rowCount l M b := by
  have hm : M ≤ M^3 := by simpa using Nat.pow_le_pow_right hM (by decide : 1 ≤ 3)
  calc
    _ = checks l M b * (2*M) := by ring
    _ ≤ checks l M b * (2*M^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ ≤ _ := Nat.div_mul_le_self .. 

theorem correction_bound (hl : 1 ≤ l) (ha : 1 ≤ a) (t b : ℕ) :
    4*(checks l (groups l a t) b*(2^t)^(l*a))*blockWidth l a t ≤
      streamCount l (groups l a t) a t b * (4*(degreeWeight l a+1)) := by
  let M := groups l a t
  let R := (2^t)^(l*a)
  let w := degreeWeight l a+1
  calc
    _ ≤ 4*(checks l M b*R)*(2*w*M) := Nat.mul_le_mul_left _ (width_upper hl ha t)
    _ = 2*checks l M b*M * (R*(4*w)) := by ring
    _ ≤ rowCount l M b*(R*(4*w)) :=
      Nat.mul_le_mul_right _ (checks_times (groups_pos l a t) _ _)
    _ = _ := (Nat.mul_assoc ..).symm

theorem blockCalls_upper (hl : 1 ≤ l) (ha : 1 ≤ a) (p ν t T : ℕ) :
    blockCalls l p ν a t T ≤ blockRows l a t *
      (callWeight l p ν a T * period l (groups l a t) * (2^t)^(l-1) * (t+1)^(l*a)) := by
  let M := groups l a t
  let B := period l M
  let J := rowCount l M B
  let R := (2^t)^(l*a)
  let V := (t+1)^(l*a)
  let u := (2^t)^(l-1)
  let Z := degreeWeight l a + 1
  let Y := labelWeight l a T
  let P := powerExp p l ν
  have h1 : routeCount l M (l*a) t T a J (2*(auxDim l (l*a) t+1)) ≤
      J*R*(l*(2*Z*u)*Y*V) := by
    refine (route_le hl a t T J _).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (kernel_width ..))))
  have h2 : 0 < B := by unfold B period; exact Nat.pow_pos hl
  have h3 : 4*(checks l M B*R)*blockWidth l a t ≤ J*R*(4*Z*B*u*V) := by
    refine (correction_bound hl ha t B).trans (Nat.mul_le_mul_left (J*R) ?_)
    exact ((Nat.le_mul_of_pos_right _ h2).trans (Nat.le_mul_of_pos_right _ (by unfold u; positivity))).trans
      (Nat.le_mul_of_pos_right _ (by unfold V; positivity))
  calc
    _ ≤ 2*(B*P)*(J*R*(l*(2*Z*u)*Y*V)) + J*R*(4*Z*B*u*V) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) h3
    _ = J*R*((2*P*(l*(2*Z)*Y)+4*Z)*B*u*V) := by ring
    _ = _ := rfl

theorem logSize_groups (hl : l ≤ 3) (a t : ℕ) :
    logSize (groups l a t) ≤ ((l-1)*a+3)*(t+1) := by
  rw [logSize,Nat.clog_le_iff_le_pow (by decide : 1<2)]
  calc
    _ ≤ 2*((l+1)*(2^t)^((l-1)*a)) := Nat.mul_le_mul_left _ (groups_upper ..)
    _ ≤ 2^3*(2^t)^((l-1)*a) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 2^(3+t*((l-1)*a)) := by rw [pow_add,pow_mul 2 t]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem radius_pos (hm : 1 ≤ M) : 1 ≤ radius M := by
  have ht : 0 < logSize M := Nat.clog_pos (by decide) (by omega)
  rw [radius,Nat.le_sqrt,one_mul]
  exact Nat.mul_pos (by omega) ht

theorem period_squared (hl : 2 ≤ l) (hu : l ≤ 3) (a t : ℕ) :
    period l (groups l a t) ^2 ≤
      (200*l^2*((l-1)*a+3))*groups l a t*(t+1) := by
  let M := groups l a t
  have h1 : span M+1 ≤ 5*radius M := by
    have hp := radius_pos (groups_pos l a t)
    unfold M span
    omega
  have h2 : (radius M)^2 ≤ 8*M*logSize M := by rw [sq]; exact Nat.sqrt_le _
  calc
    _ ≤ (l*(5*radius M))^2 :=
      Nat.pow_le_pow_left ((period_upper hl M).trans (Nat.mul_le_mul_left _ h1)) _
    _ = 25*l^2*(radius M)^2 := by ring
    _ ≤ 25*l^2*(8*M*(((l-1)*a+3)*(t+1))) :=
      Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ (logSize_groups hu _ _)))
    _ = _ := by unfold M; ring

def squareWeight (l p ν a T : ℕ) :=
  (4*callWeight l p ν a T)^2 * (200*l^2*((l-1)*a+3))

theorem calls_squared (hl : 2 ≤ l) (hu : l ≤ 3) (ha : 1 ≤ a) (p ν t T : ℕ) :
    (4*blockCalls l p ν a t T)^2 ≤
      (blockRows l a t)^2 * groups l a t *
        (squareWeight l p ν a T*(t+1)^(2*(l*a)+1)) * (2^t)^(2*(l-1)) := by
  let W := blockRows l a t
  let C := callWeight l p ν a T
  let M := groups l a t
  let b := period l M
  let D := (2^t)^(l-1)
  let P := (t+1)^(l*a)
  calc
    _ ≤ (4*(W*(C*b*D*P)))^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (blockCalls_upper (by omega : 1 ≤ l) ha p ν t T)) _
    _ = (4*W*C*D*P)^2*b^2 := by ring
    _ ≤ (4*W*C*D*P)^2*((200*l^2*((l-1)*a+3))*M*(t+1)) :=
      Nat.mul_le_mul_left _ (period_squared hl hu a t)
    _ = _ := by
      unfold squareWeight W C D P M
      rw [pow_succ (t+1) (2*(l*a)),mul_comm 2 (l*a),pow_mul (t+1),
        mul_comm 2 (l-1),pow_mul (2^t)]
      ring

end BSV2.Appendix
