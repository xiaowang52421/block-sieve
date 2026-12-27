import BSV2.AppendixProductReciprocal

/-! A Hankel product is one raw broadcast, one vector reversal
and a short multiplication at the original rank. Both staging rows
are inside the product output region. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}
open Monic
variable {P : Polynomial (ZMod b)}

def reverseCode := stream 2 0 (indexE 2 (mirrorIndex (reg 1) (reg 0)))
def mirrorCode (b l : ℕ) :=
  Cmd.seq (.call [reg 0,reg 1,reg 2,reg 4] spreadCode)
    (.seq (.call [reg 1,reg 3,padAt] reverseCode)
      (.call [reg 0,lit 1,reg 1,reg 4,padAt,reg 4] (multiply b l)))
def mirrorTime (b U : ℕ) := 36+39*U+coefficient b*U*(bits U)^32

theorem reverse_ok (s : Mem) (hs : Space b L B) (hx : Vector m a xs)
    (ha : a+U≤B) (hd : d+U≤B) (hh : Apart a U d U) :
    ∃ v, Cmd.Runs m (frame s [U,a,d]) B (3+U*17) v reverseCode ∧
      Keeps d U m v ∧ Vector v d (Poly.reversed xs) := by
  let g := frame s [U,a,d]
  refine vector_ok (s:=g) (d:=2) (n:=0) (t:=10) hd rfl rfl ?_
  intro i v hv
  have hi := i.isLt
  let f := push g i.val
  have h₀ := slot_ok v 0 (s:=f) (x:=i.val) rfl (show i.val≤B by omega)
  have h₁ := slot_ok v 1 (s:=f) (x:=U) rfl (show U≤B by omega)
  have h₂ := slot_ok v 2 (s:=f) (x:=a) rfl (show a≤B by omega)
  have hj := sub_ok (sub_ok h₁ (lit_ok v f (show 1≤B by omega))) h₀
  exact (hx.transfer hv hh).access hs ha h₂ ⟨U-1-i.val,by omega⟩ hj

theorem squareSources (hU : 0<U) (hh : h+9*U^2≤B) :
    Sources B 1 U h h (h+U) := by
  have h₀ := Nat.le_self_pow (by decide : 2≠0) U
  refine ⟨?_,?_,Or.inl ?_,Or.inl ?_,Or.inl ?_⟩ <;>
    simp only [left,right,area,volume,one_mul] <;> omega

theorem mirror_ok_raw [Fact (1<b)] [NeZero L] (env : Fit b L B l U) (s : Mem)
    (ha : a+U≤h) (hd : d+U≤B) (hh : h+9*U^2≤B)
    (sep : Apart d U h (2*U)) (hc : Raw m a C) (hx : Vector m d xs) :
    ∃ v, Cmd.Runs m (opRegs s L U a d h) B (mirrorTime b U) v (mirrorCode b l) ∧
      Keeps h (9*U^2) m v ∧ Vector v h (mirrorMul (spread L C) xs) := by
  let g := opRegs s L U a d h
  have h₀ := Nat.le_self_pow (by decide : 2≠0) U
  have h₁ := slot_ok m 0 (s:=g) (x:=L) rfl env.space.lanes
  have h₂ := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have h₃ := slot_ok m 2 (s:=g) (x:=a) rfl (show a≤B by omega)
  have h₄ := slot_ok m 4 (s:=g) (x:=h) rfl (show h≤B by omega)
  obtain ⟨v,hv,hkv,hcv⟩ := spread_ok (d:=h) g env.space hc (by omega) (by omega) (Or.inl ha)
  have r₁ := Cmd.call_ok (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))) hv
  unfold Apart at sep
  have hx' := hx.transfer hkv (by unfold Apart;omega)
  obtain ⟨z,hz,hkz,hxz⟩ := reverse_ok (d:=h+U) g env.space hx' hd (by omega) (by unfold Apart;omega)
  have hv₁ := slot_ok v 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hv₃ := slot_ok v 3 (s:=g) (x:=d) rfl (show d≤B by omega)
  have hv₄ := slot_ok v 4 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hv₅ := add_ok hv₄ hv₁ (by omega)
  have r₂ := Cmd.call_ok (.cons hv₁ (.cons hv₃ (.cons hv₅ .nil))) hz
  have hcz := hcv.transfer hkz (Or.inl le_rfl)
  obtain ⟨w,hw,hkw,hy⟩ := (env.arena hh).single g env.unit (squareSources env.order hh) hcz hxz
  have hz₀ := slot_ok z 0 (s:=g) (x:=L) rfl env.space.lanes
  have hz₁ := slot_ok z 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hz₄ := slot_ok z 4 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hz₅ := add_ok hz₄ hz₁ (by omega)
  have ht := lit_ok z g (show 1≤B by have := env.order;omega)
  have r₃ := Cmd.call_ok (.cons hz₀ (.cons ht (.cons hz₁ (.cons hz₄ (.cons hz₅ (.cons hz₄ .nil)))))) hw
  exact ⟨w,(Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃)).mono (by unfold mirrorTime;omega),
    ((hkv.adjacent hkz).subset le_rfl (by omega)).trans hkw,fun i => hy (fst i)⟩


end BSV2.Appendix.Product.Machine
