import BSV2.RAMChain

/-! Execute a variable number of steps in the bounded-loop language.
An inactive batch costs only a branch. Only the last live batch can
contain inactive iterations. -/
namespace BSV2.RAM
open Expr Finset
variable {m w y s : Mem} {B t k j i a : ℕ} {c : Cmd}

def pulse (i : ℕ) (c : Cmd) : Cmd :=
  .branch (load (reg (i+2))) (c.rename (fun j => j+2)) .skip

def batch (i : ℕ) (c : Cmd) : Cmd :=
  .branch (load (reg (i+1))) (.repeatN (op .shl (lit 1) (reg 0)) (pulse i c)) .skip

def burst (i : ℕ) (e : Expr) (c : Cmd) : Cmd := .repeatN e (batch i c)

theorem Chain.pulse_ok (h : Chain a s B t c k m w) (ha : s i = a)
    (hb : a ≤ B) (hz : w a = 0) (r z : ℕ) :
    ∃ v, Cmd.Runs m (push (push s r) z) B (t+4) v (pulse i c) ∧
      Chain a s B t c (k-1) v w := by
  have A := slot_ok m (i+2) (s:=push (push s r) z) ha hb
  cases h with
  | nil =>
    have hs : Cmd.Runs m (push (push s r) z) B 1 m .skip := Trace.good_pay _ (Nat.zero_le _) _
    exact ⟨_,(Cmd.no_ok (read_ok A hz (Nat.zero_le _)) _ hs).mono (by omega),.nil _⟩
  | cons hp hl hc ht =>
    have H := Cmd.rebind hc (v:=push (push s r) z) (r:=fun j => j+2) (fun _ => rfl)
    exact ⟨_,(Cmd.yes_ok (load_ok A hl) hp.ne' H _).mono (by omega),ht⟩

def trials (k j : ℕ) := if 2^j ≤ k then 2^j else 0
def batchTime (k t j : ℕ) := 8+trials k j * (t+7)

theorem Chain.batch_ok (h : Chain a s B t c (k-(2^j-1)) m w)
    (ha : s i = a) (hb : a ≤ B) (hz : w a = 0) (hk : k ≤ B) :
    ∃ v, Cmd.Runs m (push s j) B (batchTime k t j) v (batch i c) ∧
      Chain a s B t c (k-(2^(j+1)-1)) v w := by
  have A := slot_ok m (i+1) (s:=push s j) ha hb
  have hp : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
  unfold batch batchTime trials
  by_cases hle : 2^j ≤ k
  · rw [ite_eq_left hle]
    have hen := h.enabled (by omega)
    have J := slot_ok m 0 (s:=push s j) (x:=j) rfl
      (Nat.lt_two_pow_self.le.trans (hle.trans hk))
    let P (z : ℕ) (v : Mem) := Chain a s B t c (k-(2^j-1)-z) v w
    have step (z : ℕ) (_ : z<2^j) (v : Mem) (hv : P z v) :
        ∃ u, Cmd.Runs v (push (push s j) z) B (t+4) u (pulse i c) ∧ P (z+1) u := by
      unfold P
      rw [← Nat.sub_sub]
      exact hv.pulse_ok ha hb hz j z
    obtain ⟨v,hv,hc⟩ := Cmd.repeat_const (exp_ok J (hle.trans hk)) P h step
    refine ⟨v,(Cmd.yes_ok (load_ok A hen.2) hen.1.ne' hv _).mono (by ring_nf; omega),?_⟩
    rw [show k-(2^(j+1)-1) = k-(2^j-1)-2^j by rw [pow_succ]; omega]
    exact hc
  · have he : k-(2^j-1)=0 := by omega
    rw [he] at h
    obtain rfl := h.empty
    rw [ite_eq_right hle,show k-(2^(j+1)-1)=0 by rw [pow_succ]; omega]
    have hs : Cmd.Runs m (push s j) B 1 m .skip := Trace.good_pay _ (Nat.zero_le _) _
    exact ⟨_,(Cmd.no_ok (read_ok A hz (Nat.zero_le _)) _ hs).mono (by omega),.nil _⟩

end BSV2.RAM
