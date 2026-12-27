import BSV2.RAMDFTPass

/-! The number of passes, stride, modulus and block size are computed
data. The same loop runs for every length, including length one. -/
namespace BSV2.RAM.DFT
open Expr BSV2.Dyadic
variable {m : Mem} {X T B k d L N : ℕ} {x : ℕ → Ring X}

def fft : Cmd := .repeatN (reg 0) (.call operands pass)
def fftTime (k T : ℕ) := 3+k*(38+T*62)
def fftSpan (k T : ℕ) := T+k*T

theorem fft_ok (s : Mem) (h : Fit X B) (ht : 0 < T)
    (hd : 2^k ∣ 2*X) (he : 2^k ∣ T) (hb : d+fftSpan k T ≤ B)
    (f : ArrayAt m d T (values x)) :
    ∃ w, Cmd.Runs m (regs s k T d X) B (fftTime k T) w fft ∧
      Keeps (d+T) (k*T) m w ∧ ArrayAt w (d+k*T) T (values (layer X (2^k) (T/2^k) x)) := by
  let I (j : ℕ) (v : Mem) := Keeps (d+T) (j*T) m v ∧
    ArrayAt v (d+j*T) T (values (layer X (2^j) (T/2^j) x))
  have init : I 0 m := by
    refine ⟨Keeps.refl _ _ _,?_⟩
    intro i hi
    simp only [pow_zero,Nat.div_one,Nat.zero_mul,Nat.add_zero,values,layer_zero x hi]
    exact f i hi
  unfold fftSpan at hb
  have step (j : ℕ) (hj : j < k) (v : Mem) (hv : I j v) :
      ∃ w, Cmd.Runs v (push (regs s k T d X) j) B (35+T*62) w (.call operands pass) ∧
        I (j+1) w := by
    have hj' := Nat.mul_le_mul_right T hj
    rw [Nat.succ_mul] at hj'
    have hs : 2*2^j ∣ 2^k := by rw [← pow_succ']; exact pow_dvd_pow _ hj
    have hg := hs.trans he
    have hpos : 0 < 2^j := by positivity
    have ha := Nat.div_pos (Nat.le_of_dvd ht hg) (Nat.mul_pos (by decide) hpos)
    have ee := (Nat.mul_div_cancel' hg).symm
    have ep : T/2^j = 2*(T/(2*2^j)) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [Nat.mul_div_cancel' ((dvd_mul_left _ _).trans hg),← Nat.mul_assoc,Nat.mul_comm (2^j),← ee]
    have hv' := hv.2
    rw [ep] at hv'
    have hb' : d+j*T+T+T ≤ B := by omega
    obtain ⟨w,hw,hout,hf⟩ := pass_ok (push (regs s k T d X) j) h hpos ha (hs.trans hd) ee hb' hv'
    have e := Cmd.call_ok (operands_ok s v h ht (hs.trans hd) hb' k) hw
    refine ⟨w,e.mono (by omega),?_⟩
    unfold I
    rw [Nat.succ_mul,pow_succ',← Nat.add_assoc d]
    refine ⟨(hv.1.subset le_rfl (by omega)).trans (hout.subset (by omega) (by omega)),hf⟩
  have hk := Nat.le_mul_of_pos_right k ht
  have R := slot_ok m 0 (s:=regs s k T d X) (x:=k) rfl (by omega : k ≤ B)
  obtain ⟨w,hw,hout⟩ := Cmd.repeat_const R I init step
  exact ⟨w,hw.mono (le_of_eq (by unfold fftTime; ring)),hout⟩

theorem fft_rows (s : Mem) (h : Fit X B) (hl : 0 < L) (hn : N = 2^k)
    (hd : N ∣ 2*X) (he : T=N*L) (hb : d+fftSpan k T ≤ B)
    (f : ArrayAt m d T (values x)) :
    ∃ w, Cmd.Runs m (regs s k T d X) B (fftTime k T) w fft ∧
      Keeps (d+T) (k*T) m w ∧ ArrayAt w (d+k*T) T (values (layer X N L x)) := by
  subst N
  have ht : 0 < T := by rw [he]; positivity
  have hv : 2^k ∣ T := ⟨L,he⟩
  have eq : T/2^k=L := by rw [he,Nat.mul_div_cancel_left _ (by positivity)]
  simpa only [eq] using fft_ok s h ht hd hv hb f

end BSV2.RAM.DFT
