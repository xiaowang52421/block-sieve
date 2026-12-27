import BSV2.AppendixProductSnapshot

/-! Calling the shared level schedule. Each active visit receives
freshly evaluated radix, rank, chunk size and inverse scale. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def coreRegs (s : Mem) (L Q U h : ℕ) :=
  frame s [L,Q,U,h,left h Q U,right h Q U,temp h Q U,bits U]
def viewRegs (s : Mem) (L Q U h i q u : ℕ) :=
  frame (coreRegs s L Q U h) [u,q,i]
def liveRegs (s : Mem) (L Q U l h i q u : ℕ) :=
  frame (viewRegs s L Q U h i q u) [degree l u,radix l u,radixExp l u]

def feed (ξ : ZMod b) (l j : ℕ) :=
  [reg 6,reg 4,reg 3,reg 1,reg 0,lit l,op .div (op .add (reg 0) (lit 1)) (lit 2),
    reg 2,op .mul (reg 4) (reg 1),reg j,reg 12,normE ξ (reg 2)]

def twoCalls (ξ : ZMod b) (l : ℕ) :=
  Cmd.seq (.call (feed ξ l 10) (advance b)) (.call (feed ξ l 11) (advance b))
def oneCall (ξ : ZMod b) (l : ℕ) := Cmd.call (feed ξ l 9) (retreat b)
def active (l : ℕ) (body : Cmd) :=
  Cmd.branch (small 0) .skip
    (.call [baseE l,exponent l] (.save (degreeE l (reg 0)) body))

def feedTime (l u : ℕ) := 33+8*radixExp l u
def activeTime (U : ℕ) := 12+84*(bits U)^2

namespace Arena
variable (env : Arena b L B Q U l h)
include env

theorem feed_ok [NeZero b] (s m : Mem) (ξ : ZMod b) (hs : Slice Q U q u)
    (hb : 32<bits u) (ha : a≤right h Q U)
    (hj : liveRegs s L Q U l h i q u j = a) :
    Args m (liveRegs s L Q U l h i q u) B (feedTime l u)
      [L,q,u,radix l u,degree l u,l,halfWidth l u,radixExp l u,q*radix l u,
       a,temp h Q U,(ξ^radixExp l u).val] (feed ξ l j) := by
  let g := liveRegs s L Q U l h i q u
  have P := env.work hs hb ha
  obtain ⟨hp,hl,hk,hn,hq,hM⟩ := P.layers.bound
  have h₀ := P.layers.narrow
  have h₁ := P.layers.head_bound
  have h₂ := P.parent
  have h₃ := env.capacity hs
  have h₄ := env.threshold
  have hx := slot_ok m 0 (s:=g) (x:=degree l u) rfl (show degree l u≤B by omega)
  have hy := slot_ok m 1 (s:=g) (x:=radix l u) rfl (show radix l u≤B by omega)
  have hz := slot_ok m 2 (s:=g) (x:=radixExp l u) rfl (show radixExp l u≤B by omega)
  have hu := slot_ok m 3 (s:=g) (x:=u) rfl h₃.2.1
  have hd := slot_ok m 4 (s:=g) (x:=q) rfl h₃.1
  have hw := slot_ok m 6 (s:=g) (x:=L) rfl env.space.lanes
  have ho := slot_ok m j (s:=g) hj (show a≤B by omega)
  have ht := slot_ok m 12 (s:=g) (x:=temp h Q U) rfl (show temp h Q U≤B by omega)
  have hf := div_ok (add_ok hx (lit_ok m g (show 1≤B by omega)) (by omega))
    (lit_ok m g (show 2≤B by omega)) (by decide)
  have hr := mul_ok hd hy (by omega)
  have hv := normE_ok hz env.modulus ξ
  rw [show feedTime l u =
    2+(2+(2+(2+(2+(2+(6+(2+(4+(2+(2+((1+3+8*radixExp l u)+1+0))))))))))) by
      unfold feedTime;omega]
  exact .cons hw (.cons hd (.cons hu (.cons hy (.cons hx (.cons (lit_ok _ _ hl)
    (.cons hf (.cons hz (.cons hr (.cons ho (.cons ht (.cons hv .nil)))))))))))

theorem active_ok (s : Mem) (hs : Slice Q U q u) (hb : 32<bits u)
    {body : Cmd} (ht : Cmd.Runs m (liveRegs s L Q U l h i q u) B t v body) :
    Cmd.Runs m (viewRegs s L Q U h i q u) B (activeTime U+t) v (active l body) := by
  let g := frame (coreRegs s L Q U h) [q,i]
  let f := push g u
  let f' := frame f [radix l u,radixExp l u]
  have h₁ := env.arithmetic
  have h₂ := hs.size
  have h₃ := env.small
  have hr := baseE_ok (B:=B) m g h₃ hb (by omega)
  have hd := exponent_ok (B:=B) m g h₃ hb (by omega)
  have he := small_ok (u:=u) (s:=f) (i:=0) rfl m hs.order env.threshold (by omega)
  rw [ite_eq_right (not_le.mpr hb)] at he
  have hy := slot_ok m 0 (s:=f') rfl (result_le hr)
  have hx := degreeE_ok h₃ (by omega) hy
  have hz := Cmd.call_ok (.cons hr (.cons hd .nil)) (Cmd.save_ok hx ht)
  have hm := Nat.pow_le_pow_left (bits_mono h₂) 2
  exact (Cmd.no_ok he _ hz).mono (by unfold activeTime;omega)

end Arena

end BSV2.Appendix.Product.Machine
