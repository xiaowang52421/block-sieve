import BSV2.RAMDFT

/-! Zero extension followed by the common transform loop. -/
namespace BSV2.RAM.DFT
open Expr BSV2.Dyadic
variable {m : Mem} {X T B k d a L Q K : ℕ} {x : ℕ → Ring X}

def padding := stream 2 1 (branch (op .lt (reg 0) (reg 6)) (indexE 7 (reg 0)) (lit 0))

def forward : Cmd := .seq padding fft
def forwardTime (k T : ℕ) := 3+T*15+fftTime k T

theorem padding_ok (s : Mem) (h : Fit X B) (ha : a+K ≤ d) (hb : d+T ≤ B)
    (f : ArrayAt m a K (values x)) (k : ℕ) :
    ∃ w, Cmd.Runs m (frame s [k,T,d,X,modulus X,K,a]) B (3+T*15) w padding ∧
      Keeps d T m w ∧ ArrayAt w d T (values (pad K x)) := by
  let v := frame s [k,T,d,X,modulus X,K,a]
  refine stream_data (s:=v) (m:=m) (i:=2) (j:=1) (t:=8) hb rfl rfl _ ?_
  intro i hi w hw _
  have I := slot_ok w 0 (s:=push v i) (x:=i) rfl (by omega : i ≤ B)
  have D := slot_ok w 6 (s:=push v i) (x:=K) rfl (by omega : K ≤ B)
  have C := lt_ok I D ((show 1 ≤ 2 by decide).trans h.two)
  unfold values pad
  by_cases hx : i < K
  · rw [ite_eq_left hx] at C ⊢
    exact yes_ok C one_ne_zero (index_ok (a:=a) (i:=7) (by omega) rfl (f.left hw ha) I hx
      (val_fits h.arithmetic _)) _
  · rw [ite_eq_right hx] at C ⊢
    rw [ZMod.val_zero]
    exact (no_ok C _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)

theorem forward_ok (s : Mem) (h : Fit X B) (hl : 0 < L) (hn : 2*Q = 2^k)
    (hd : 2*Q ∣ 2*X) (he : K=Q*L) (ht : T=2*K) (ha : a+K ≤ d)
    (hb : d+fftSpan k T ≤ B) (f : ArrayAt m a K (values x)) :
    ∃ w, Cmd.Runs m (frame s [k,T,d,X,modulus X,K,a]) B (forwardTime k T) w forward ∧
      Keeps d (fftSpan k T) m w ∧ ArrayAt w (d+k*T) T (values (prepared Q L x)) := by
  subst K
  obtain ⟨v,hv,hk,hf⟩ := padding_ok s h ha (T:=T) (by unfold fftSpan at hb; omega) f k
  obtain ⟨w,hw,hk',hf'⟩ := fft_rows (frame s [Q*L,a]) h hl hn hd
    (show T=2*Q*L by rw [Nat.mul_assoc,ht]) hb hf
  exact ⟨w,Cmd.seq_ok hv hw,hk.adjacent hk',hf'⟩

end BSV2.RAM.DFT
