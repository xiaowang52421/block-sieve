import BSV2.AppendixProductLoops

/-! Fixed finite syntax for the entire recursion. The two uniform
traversals meet at the single schoolbook call on the terminal rows. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def bottom (b l : ℕ) := Cmd.call [sizeAt l 2 (reg 7),rowsAt l 1 2 (reg 7)]
  (.call [reg 2,reg 1,reg 0,reg 6,reg 7,reg 5] (school b))
def core (ξ : ZMod b) (l : ℕ) :=
  Cmd.seq (forwardLoop ξ l) (.seq (bottom b l) (backwardLoop ξ l))
def bottomTime (b l Q U : ℕ) :=
  shapeTime U+12+schoolTime b (rows l Q U (bits U)) (size l U (bits U))
def coreTime (b l Q U : ℕ) :=
  travel (forwardTime b l) l Q U+(bottomTime b l Q U+travel (backwardTime b l) l Q U)

namespace Arena
variable [NeZero b] (env : Arena b L B Q U l h)
include env

theorem bottom_ok (s : Mem) (hx : atInput m h l Q U (bits U) X Y) :
    ∃ v, Cmd.Runs m (coreRegs s L Q U h) B (bottomTime b l Q U) v (bottom b l) ∧
      Keeps h (storage Q U) m v ∧ atOutput v h l Q U (bits U) X Y := by
  let u := size l U (bits U)
  let q := Product.rows l Q U (bits U)
  let g := coreRegs s L Q U h
  let f := frame g [u,q]
  have hh := (bits_le env.order).trans (env.capacity env.start).2.1
  have he := slot_ok m 7 (s:=g) (x:=bits U) rfl hh
  have hg := env.shapeArgs (r:=2) (p:=1) rfl rfl (he.mono (by decide : 1≤7)) le_rfl
  have hs := env.layer (bits U)
  have ht := env.capacity hs
  have h₁ := env.school hs
  have h₂ := h₁.input
  have h₃ := h₁.right
  have h₄ := h₁.output
  have ha : Args m f B 12 [L,q,u,left h Q U,right h Q U,h]
      [reg 2,reg 1,reg 0,reg 6,reg 7,reg 5] :=
    .cons (slot_ok m 2 (s:=f) (x:=L) rfl env.space.lanes)
      (.cons (slot_ok m 1 (x:=q) rfl ht.1) (.cons (slot_ok m 0 (x:=u) rfl ht.2.1)
      (.cons (slot_ok m 6 (x:=left h Q U) rfl (by omega))
      (.cons (slot_ok m 7 (x:=right h Q U) rfl (by omega))
      (.cons (slot_ok m 5 (x:=h) rfl (by omega)) .nil)))))
  obtain ⟨v,hv,hk,hy⟩ := school_ok f h₁ hx.1 hx.2
  have hp := (pair_room hs.capacity).2
  exact ⟨v,(Cmd.call_ok hg (Cmd.call_ok ha hv)).mono (by unfold bottomTime;omega),
    hk.subset le_rfl (by unfold storage;omega),hy⟩

theorem core_ok [Nontrivial (V b L)] (s : Mem) (ξ : ZMod b) (hz : ξ*(l:ZMod b)=1)
    (hx : Inputs m h Q U Q U X Y) :
    ∃ v, Cmd.Runs m (coreRegs s L Q U h) B (coreTime b l Q U) v (core ξ l) ∧
      Keeps h (storage Q U) m v ∧ Stored v h Q (2*U) (convolve U X Y) := by
  obtain ⟨v,hv,hkv,hxv⟩ := env.forwardLoop_ok s ξ hx
  obtain ⟨w,hw,hkw,hxw⟩ := env.bottom_ok s hxv
  obtain ⟨z,hr,hkz,hy⟩ := env.backwardLoop_ok s ξ hz hxw
  exact ⟨z,Cmd.seq_ok hv (Cmd.seq_ok hw hr),hkv.trans (hkw.trans hkz),hy⟩

end Arena

end BSV2.Appendix.Product.Machine
