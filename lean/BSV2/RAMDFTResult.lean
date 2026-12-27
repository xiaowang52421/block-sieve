import BSV2.RAMDFTInverse

/-! Applying the inverse to a buffer of products and returning a flat
buffer of twice the input length. -/
namespace BSV2.RAM.DFT
open Expr BSV2.Dyadic
variable {m : Mem} {X k N T L a u B Q K : ℕ} {x y : ℕ → Ring X}

def finish := stream 0 1 inverseWord

theorem finish_ok (s : Mem) (h : Inverse X k N L T a u B)
    (g : ArrayAt m a (2*T) (values x)) :
    ∃ w, Cmd.Runs m (frame s [u,T,k,N,L,X,modulus X,a]) B (3+T*70) w finish ∧
      Keeps u T m w ∧ ArrayAt w u T (values (unpack N L k x)) := by
  let v := frame s [u,T,k,N,L,X,modulus X,a]
  have h₁ := h.destination
  have h₂ := h.data
  refine stream_data (s:=v) (m:=m) (a:=u) (N:=T) (i:=0) (j:=1) (t:=63)
    (by omega) rfl rfl _ ?_
  intro i hi w hw _
  exact inverseWord_ok (s:=push v i) h hi rfl rfl rfl rfl rfl rfl rfl (g.right hw (by omega))

def finalArgs := [reg 5,reg 6,reg 0,reg 7,reg 8,reg 3,reg 4,op .add (reg 2) (op .mul (reg 0) (reg 1))]
def inverse : Cmd := .seq fft (.call finalArgs finish)
def inverseTime (k T : ℕ) := fftTime k (2*T)+(20+(3+T*70))

theorem finalArgs_ok (s m : Mem) (h : Inverse X k N L T (a+k*(2*T)) u B) :
    Args m (frame s [k,2*T,a,X,modulus X,u,T,N,L]) B 20
      [u,T,k,N,L,X,modulus X,a+k*(2*T)] finalArgs := by
  let v := frame s [k,2*T,a,X,modulus X,u,T,N,L]
  obtain ⟨_,hn,hl,hk,ht⟩ := h.bounds
  have hb := h.data
  have hu := h.destination
  have hx := h.period
  have J := slot_ok m 0 (s:=v) (x:=k) rfl hk
  have W := slot_ok m 1 (s:=v) (x:=2*T) rfl (by omega : 2*T ≤ B)
  have A := slot_ok m 2 (s:=v) (x:=a) rfl (by omega : a ≤ B)
  have R := add_ok A (mul_ok J W (by omega)) (by omega)
  exact .cons (slot_ok _ 5 rfl (by omega : u ≤ B)) (.cons (slot_ok _ 6 rfl ht)
    (.cons J (.cons (slot_ok _ 7 rfl hn) (.cons (slot_ok _ 8 rfl (by omega : L ≤ B))
      (.cons (slot_ok _ 3 rfl (by omega : X ≤ B)) (.cons (slot_ok _ 4 rfl h.arithmetic.base)
        (.cons R .nil)))))))

theorem inverse_ok (s : Mem) (h : Fit X B) (hl : 0 < L) (hn : 2*Q = 2^k)
    (hd : 2*Q ∣ 2*X) (he : K=Q*L) (ht : T=2*K) (hu : u+T ≤ a)
    (hb : a+fftSpan k (2*T) ≤ B)
    (g : ArrayAt m a (2*T) (values (rows L (prepared Q L x) (prepared Q L y)))) :
    ∃ w, Cmd.Runs m (frame s [k,2*T,a,X,modulus X,u,T,2*Q,L]) B (inverseTime k T) w inverse ∧
      Keeps u (a+fftSpan k (2*T)-u) m w ∧ ArrayAt w u T (values (product K x y)) := by
  subst K
  let v := frame s [k,2*T,a,X,modulus X,u,T,2*Q,L]
  have hT : T=2*Q*L := by rw [Nat.mul_assoc,ht]
  obtain ⟨p,hp,hk,hg⟩ := fft_rows (frame s [u,T,2*Q,L]) h (Nat.mul_pos (by decide : 0<2) hl)
    hn hd (show 2*T=2*Q*(2*L) by rw [hT]; ring) hb g
  have h' : Inverse X k (2*Q) L T (a+k*(2*T)) u B :=
    ⟨h,hl,hn,hT,by omega,by unfold fftSpan at hb; omega⟩
  obtain ⟨w,hw,hr,hf⟩ := finish_ok v h' hg
  refine ⟨w,Cmd.seq_ok hp (Cmd.call_ok (finalArgs_ok s p h') hw),?_,?_⟩
  · unfold fftSpan
    exact (hk.subset (by omega) (by omega)).trans (hr.subset le_rfl (by omega))
  · intro i hi
    rw [hf i hi]
    exact congrArg ZMod.val (split_correct x y h.pos hd hn hl (by rwa [← ht]))

end BSV2.RAM.DFT
