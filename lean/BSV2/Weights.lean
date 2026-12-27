import BSV2.SpectralMain

/-!
Compress the inverse-transform weights without listing all (k,c) pairs.
The number of possible rows is bounded independently of e,r,N,H.
-/
namespace BSV2.Layout
open Finset
variable {S n T x a u b c d r s j w v : ℕ} {P : Layout S}

/-- Length of the initial segment of c with r*c+u ≤ T, clipped to N. -/
def runLen (N r T u : ℕ) := min N ((T+r-u)/r)

theorem runLen_iff (hr : 0 < r) (N : ℕ) :
    c < runLen N r T u ↔ c < N ∧ r*c+u ≤ T := by
  rw [runLen, lt_min_iff, Nat.lt_div_iff_mul_lt hr, Nat.mul_comm c]
  omega

theorem len_mono (hr : 0 < r) (N T : ℕ) (hu : u ≤ v) :
    runLen N r T v ≤ runLen N r T u := by
  by_contra! h
  have hh := (runLen_iff hr _).mp h
  have hz := (runLen_iff (T:=T) (u:=u) hr N).mpr
    ⟨hh.1,(Nat.add_le_add_left hu _).trans hh.2⟩
  exact Nat.lt_irrefl _ hz

theorem len_diff (hr : 0 < r) (N T : ℕ) (hu : u ≤ 6*r) :
    runLen N r T 0 - runLen N r T u < 7 := by
  by_contra! h
  have h1 : runLen N r T u + 6 < runLen N r T 0 := by omega
  have h2 := (runLen_iff hr _).mp h1
  rw [Nat.mul_add,Nat.mul_comm r 6] at h2
  have hz : runLen N r T u < runLen N r T u :=
    (runLen_iff hr _).mpr ⟨by omega,by omega⟩
  exact Nat.lt_irrefl _ hz

/-- Borrow in the lowest digit when comparing with T. -/
def charge (e T a : ℕ) := (a+e-1-T%e)/e

theorem charge_lt (he : 0 < b) (ha : a < 3*b) : charge b T a < 4 := by
  rw [charge,Nat.div_lt_iff_lt_mul he]
  omega

theorem threshold (hb : 0 < b) :
    a+b*x ≤ T ↔ x+charge b T a ≤ T/b := by
  have ht := Nat.mod_add_div T b
  have hmod := Nat.mod_lt T hb
  have hl : a ≤ T%b + b*charge b T a := by
    have h := Nat.lt_mul_div_succ (a+b-1-T%b) hb
    rw [Nat.mul_add,Nat.mul_one] at h
    unfold charge
    omega
  have hu : T%b + b*charge b T a < a+b := by
    have h := Nat.mul_div_le (a+b-1-T%b) b
    unfold charge
    omega
  constructor
  · intro h
    by_contra! he
    have hx := Nat.mul_le_mul_left b he
    rw [Nat.mul_succ, Nat.mul_add] at hx
    omega
  · intro he
    have hx := Nat.mul_le_mul_left b he
    rw [Nat.mul_add] at hx
    omega

def left (P : Layout S) (n w : ℕ) := (2*H n-w/P.r)*S

/-- The number of inverse coefficients actually selected for a given a. -/
def reach (P : Layout S) (n w a : ℕ) :=
  if w/P.r + 3 ≤ 2*H n then P.N
  else if 2*H n < w/P.r then 0
  else runLen P.N (third P.r) (P.left n w / third P.e)
    (w%P.r + charge (third P.e) (P.left n w) a)

theorem reach_le (P : Layout S) (n w a : ℕ) : P.reach n w a ≤ P.N := by
  unfold reach runLen
  split_ifs <;> omega

theorem reach_iff (P : Layout S) (hs : 0 < S) (hc : c < P.N) :
    c < P.reach n w a ↔ P.accept n w a c := by
  unfold reach accept
  by_cases h0 : w/P.r + 3 ≤ 2*H n
  · simp [h0,hc]
  rw [ite_eq_right h0, or_iff_right h0]
  by_cases h1 : 2*H n < w/P.r
  · have h2 := Nat.mul_lt_mul_of_pos_left h1 hs
    unfold readLabel cutoff
    rw [ite_eq_left h1,Nat.mul_comm (2*H n)]
    omega
  rw [ite_eq_right h1,runLen_iff (third_pos P.lanesPos),and_iff_right hc]
  rw [show third P.r*c+(w%P.r+charge (third P.e) (P.left n w) a) =
    (w%P.r+third P.r*c)+charge (third P.e) (P.left n w) a by omega]
  rw [← threshold (third_pos P.rankPos)]
  unfold readLabel cutoff left
  have hx := Nat.mul_le_mul_left S (not_lt.mp h1)
  rw [Nat.mul_comm (2*H n),Nat.mul_comm (2*H n-w/P.r),Nat.mul_sub,Nat.mul_add,← Nat.mul_assoc]
  omega

def typeOfLayer (n j : ℕ) : Fin 5 :=
  if j+3 ≤ 2*H n then 3 else if 2*H n < j then 4 else ⟨min 2 (2*H n-j),by omega⟩

theorem layer_eq (h : typeOfLayer n j = typeOfLayer n s) :
    (j+3 ≤ 2*H n ∧ s+3 ≤ 2*H n) ∨
      (2*H n < j ∧ 2*H n < s) ∨ j = s := by
  have hh := congrArg Fin.val h
  unfold typeOfLayer at hh
  split_ifs at hh <;> norm_num at hh <;> omega

abbrev WeightKey := Fin 5 × (Fin 4 → Fin 7)

def lenKey (P : Layout S) (T u : ℕ) (hu : u < P.r) (q : Fin 4) : Fin 7 :=
  let R := third P.r
  let z := T / third P.e
  ⟨runLen P.N R z 0 - runLen P.N R z (u+q.val),
    len_diff (third_pos P.lanesPos) _ _ (by
      have h := third_ge P.r
      have hr := third_pos P.lanesPos
      omega)⟩

def key (P : Layout S) (n w : ℕ) : WeightKey :=
  (typeOfLayer n (w/P.r),P.lenKey (P.left n w) (w%P.r) (Nat.mod_lt _ P.lanesPos))

theorem key_reach {P : Layout S} (hk : P.key n w = P.key n v) (ha : a < P.e) :
    P.reach n w a = P.reach n v a := by
  have h1 := layer_eq (show typeOfLayer n (w/P.r) = typeOfLayer n (v/P.r)
    from congrArg Prod.fst hk)
  rcases h1 with h|h|h
  · simp [reach,h.1,h.2]
  · have hw : ¬w/P.r+3 ≤ 2*H n := by omega
    have hv : ¬v/P.r+3 ≤ 2*H n := by omega
    simp [reach,hw,hv,h.1,h.2]
  · have hl : P.left n w = P.left n v := by unfold left; rw [h]
    let q : Fin 4 := ⟨charge (third P.e) (P.left n w) a, charge_lt (third_pos P.rankPos)
        (ha.trans_le (third_ge _))⟩
    have h2 := congrArg (fun z : WeightKey => (z.2 q).val) hk
    simp only [key,lenKey,← hl] at h2
    have hw := len_mono (third_pos P.lanesPos) P.N (P.left n w / third P.e)
      (Nat.zero_le (w%P.r+q.val))
    have hv := len_mono (third_pos P.lanesPos) P.N (P.left n w / third P.e)
      (Nat.zero_le (v%P.r+q.val))
    have he : runLen P.N (third P.r) (P.left n w / third P.e) (w%P.r+q.val) =
        runLen P.N (third P.r) (P.left n w / third P.e) (v%P.r+q.val) := by omega
    unfold reach
    rw [h, ← hl]
    dsimp [q] at he
    rw [he]

theorem keys_bound (P : Layout S) (n : ℕ) (W : Finset ℕ) :
    (W.image (P.key n)).card ≤ 5*7^4 := by
  apply card_le_univ _ |>.trans
  simp [WeightKey]

end BSV2.Layout

