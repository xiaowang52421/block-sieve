import BSV2.AppendixProductFeed

/-! Both inputs and all recursive products stay inside the same
arena. Although the sheets are reused, neither current input can
overwrite the other, including its last coefficient. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def forwardTime (b l q u : ℕ) :=
  2*(feedTime l u+advanceTime b q (radix l u) (degree l u) (radixExp l u))
def backwardTime (b l q u : ℕ) :=
  feedTime l u+retreatTime b q u (radix l u) (degree l u) (radixExp l u)

def Inputs (m : Mem) (h Q U q u : ℕ) (X Y : Grid (V b L)) :=
  Stored m (left h Q U) q u X ∧ Stored m (right h Q U) q u Y

namespace Arena
variable (env : Arena b L B Q U l h)
include env

theorem forward [NeZero b] (s : Mem) (ξ : ZMod b) (hs : Slice Q U q u)
    (hb : 32<bits u) (hx : Inputs m h Q U q u X Y) (i : ℕ) :
    ∃ v, Cmd.Runs m (liveRegs s L Q U l h i q u) B (forwardTime b l q u) v (twoCalls ξ l) ∧
      Keeps h (storage Q U) m v ∧
      Inputs v h Q U (q*radix l u) (degree l u) (enter l u X) (enter l u Y) := by
  let g := liveRegs s L Q U l h i q u
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := env.bounds
  have h₆ := (env.capacity hs).2.2.2.2.2
  obtain ⟨hr,hf⟩ := sheets_room env.small hb hs.capacity
  have ha : left h Q U+q*radix l u*degree l u ≤ right h Q U := by
    rw [show q*radix l u*(2*degree l u)=2*(q*radix l u*degree l u) by ring] at hr
    unfold left right area
    omega
  have P := env.work hs hb h₂
  have P' := env.work hs hb (le_rfl (a:=right h Q U))
  have hz := (ZMod.val_lt (ξ^radixExp l u)).le.trans env.space.base
  obtain ⟨v,z,hv,hkv,hkz,hxz⟩ := P.advance_ok g hz hx.1
  have hy := (hx.2.transfer hkv (Or.inl h₆)).transfer hkz (Or.inr ha)
  obtain ⟨v',z',hv',hkv',hkz',hy'⟩ := P'.advance_ok g hz hy
  have he := (hxz.transfer hkv' (Or.inl (ha.trans h₃))).transfer hkz' (Or.inl ha)
  have r₁ := Cmd.call_ok (env.feed_ok (i:=i) (j:=10) s m ξ hs hb h₂ rfl) hv
  have r₂ := Cmd.call_ok (env.feed_ok (i:=i) (j:=11) s z ξ hs hb (le_rfl (a:=right h Q U)) rfl) hv'
  have hp := P'.child_le
  refine ⟨z',(Cmd.seq_ok r₁ r₂).mono (by unfold forwardTime;omega),?_,he,hy'⟩
  exact (hkv.subset (by omega) (by omega)).trans ((hkz.subset h₁ (by omega)).trans
    ((hkv'.subset (by omega) (by omega)).trans (hkz'.subset (by omega) (by omega))))

theorem backward [NeZero b] [Nontrivial (V b L)]
    (s : Mem) (ξ : ZMod b) (hz : ξ*(l:ZMod b)=1)
    (hs : Slice Q U q u) (hb : 32<bits u) (X Y : Grid (V b L))
    (hx : Stored m h (q*radix l u) (2*degree l u)
      (convolve (degree l u) (enter l u X) (enter l u Y))) (i : ℕ) :
    ∃ v, Cmd.Runs m (liveRegs s L Q U l h i q u) B (backwardTime b l q u) v (oneCall ξ l) ∧
      Keeps h (storage Q U) m v ∧ Stored v h q (2*u) (convolve u X Y) := by
  let g := liveRegs s L Q U l h i q u
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := env.bounds
  have h₆ := h₁.trans h₂
  have P := env.work hs hb h₆
  have hh := P.parent
  have hf := (sheets_room env.small hb hs.capacity).2
  obtain ⟨v,z,hv,hkv,hkz,hy⟩ := P.merge_ok g ξ hz (level env.small hs.order) X Y hx
  have r := Cmd.call_ok (env.feed_ok (i:=i) (j:=9) s m ξ hs hb h₆ rfl) hv
  exact ⟨z,r,(hkv.subset (by omega) (by omega)).trans (hkz.subset le_rfl (by omega)),hy⟩

end Arena

end BSV2.Appendix.Product.Machine
