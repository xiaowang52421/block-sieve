import BSV2.AppendixProductStrides

/-! Iteration over all Fourier stages. All addresses refer either to
the current sheet or its disjoint successor. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}

def fftTime (b q n c k : ℕ) := 3+k*(47+6*k+q*n*c*passCost b)

namespace Layers
variable (env : Layers b L B q n c l k a)
include env

theorem slots (hi : i<k) :
    Flight b L B q n c (sheet a (q*n*c) i) (sheet a (q*n*c) (i+1)) := by
  have ha := (sheet_mono a (q*n*c) (Nat.succ_le_succ hi)).trans env.output
  rw [sheet_next] at ha
  exact ⟨env.space,env.rank,env.narrow,by rw [← sheet_next];omega,
    ha,Or.inl (sheet_next ..).symm.le⟩

theorem args [NeZero b] (m s : Mem) (hi : i<k) :
    Args m (push (fftRegs s L q n c l k a) i) B (37+6*k)
      [L,q*n,n,c,l,n/l^(i+1),sheet a (q*n*c) i,sheet a (q*n*c) (i+1)] stageArgs := by
  let g := push (fftRegs s L q n c l k a) i
  obtain ⟨_,hl,hk,hq,hc,hM⟩ := env.bound
  have h₁ := env.narrow
  have h₂ := (env.slots hi).input
  unfold sheet at h₂
  have h₀ := slot_ok m 0 (s:=g) (x:=i) rfl (show i≤B by omega)
  have hL := slot_ok m 1 (s:=g) (x:=L) rfl env.space.lanes
  have hr := slot_ok m 2 (s:=g) (x:=q*n) rfl (show q*n≤B by omega)
  have hn := slot_ok m 3 (s:=g) (x:=n) rfl (show n≤B by omega)
  have hd := slot_ok m 4 (s:=g) (x:=c) rfl (show c≤B by omega)
  have he := slot_ok m 5 (s:=g) (x:=l) rfl hl
  have ha := slot_ok m 7 (s:=g) (x:=a) rfl (show a≤B by omega)
  have hsize := mul_ok hr hd hM
  have hx := add_ok ha (mul_ok h₀ hsize (by omega)) (by omega)
  have hy := add_ok hx hsize h₂
  rw [sheet_next,show 37+6*k=2+(2+(2+(2+(2+(6+6*k+1+(8+(12+0))))))) by omega]
  exact .cons hL (.cons hr (.cons hn (.cons hd (.cons he
    (.cons (env.strideCode_ok m s hi) (.cons hx (.cons hy .nil)))))))

theorem fft_ok [NeZero b] (s : Mem) (hx : Stored m a (q*n) c X) :
    ∃ v, Cmd.Runs m (fftRegs s L q n c l k a) B (fftTime b q n c k) v (fft b) ∧
      Keeps a ((k+1)*(q*n*c)) m v ∧ Stored v (sheet a (q*n*c) k) (q*n) c (waves n c l X k) := by
  let g := fftRegs s L q n c l k a
  let N := q*n*c
  let P (i : ℕ) (v : Mem) := Keeps a ((k+1)*N) m v ∧ Stored v (sheet a N i) (q*n) c (waves n c l X i)
  have init : P 0 m := ⟨Keeps.refl _ _ _,by simpa only [sheet,zero_mul,add_zero,waves] using hx⟩
  have step (i : ℕ) (hi : i<k) (v : Mem) (hv : P i v) :
      ∃ w, Cmd.Runs v (push g i) B (44+6*k+N*passCost b)
        w (.call stageArgs (pass b)) ∧ P (i+1) w := by
    obtain ⟨w,hw,hp,hy⟩ := pass_ok (push g i) (env.slots hi) (env.stride hi) hv.2
    refine ⟨w,(Cmd.call_ok (env.args v s hi) hw).mono (by unfold N;omega),
      hv.1.trans (hp.subset (by unfold sheet;omega) ?_),hy⟩
    rw [← sheet_next]
    exact sheet_mono a N (Nat.succ_le_succ hi)
  obtain ⟨_,_,hk,hq,hc,hM⟩ := env.bound
  have h₀ := slot_ok m 5 (s:=g) (x:=k) rfl (show k≤B by omega)
  obtain ⟨v,hv,hx⟩ := Cmd.repeat_const h₀ P init step
  exact ⟨v,hv.mono (le_of_eq (by unfold N fftTime;ring)),hx⟩

theorem time_le : fftTime b q n c k ≤ 3+q*n*c*k*(passCost b+53) := by
  obtain ⟨hp,_,hk,hq,hc,_⟩ := env.bound
  have hs := Nat.mul_le_mul_left k (show 47+6*k≤q*n*c*53 by omega)
  unfold fftTime
  nlinarith only [hs]

end Layers

end BSV2.Appendix.Product.Machine
