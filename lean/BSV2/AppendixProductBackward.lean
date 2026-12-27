import BSV2.AppendixProductFit

/-! Fixed command for the transposed polynomial product, including
the two auxiliary passes and the doubled-size call. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}

theorem adjoint_ok [Fact (1<b)] [NeZero L] (env : Fit b L B l (2*U)) (s : Mem)
    (ha : a+U≤h+U) (hd : d+2*U≤h+U) (hh : h+adjointSize U≤B)
    (hx : Vector m a xs) (hy : Vector m d zs) :
    ∃ v, Cmd.Runs m (opRegs s L U a d h) B (adjointTime b U) v
        (adjointCode b l) ∧
      Keeps h (adjointSize U) m v ∧ Vector v h (adjoint xs zs) := by
  let g := opRegs s L U a d h
  have hu := env.order
  unfold adjointSize at hh
  have h₁ := slot_ok m 0 (s:=g) (x:=L) rfl env.space.lanes
  have h₂ := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have h₃ := slot_ok m 2 (s:=g) (x:=a) rfl (show a≤B by omega)
  have h₄ := slot_ok m 4 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hp := add_ok h₄ h₂ (by omega)
  obtain ⟨v,hv,hkv,hxv⟩ := reflect_ok g env.space hx (by omega) ha (by omega)
  have hy' := hy.transfer hkv (Or.inl hd)
  have r₁ := Cmd.call_ok (.cons h₁ (.cons h₂ (.cons h₃ (.cons hp .nil)))) hv
  have hlong : longStart h U+9*(2*U)^2≤B := by unfold longStart;omega
  obtain ⟨z,hz,hkz,hyz⟩ := env.single g (by unfold longStart;omega)
    (by unfold longStart;omega) hlong hxv hy'
  have hv₁ := slot_ok v 0 (s:=g) (x:=L) rfl env.space.lanes
  have hv₂ := slot_ok v 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hv₃ := slot_ok v 3 (s:=g) (x:=d) rfl (show d≤B by omega)
  have hv₄ := slot_ok v 4 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hv₅ := add_ok hv₄ hv₂ (by omega)
  have hv₆ := mul_ok (lit_ok v g (show 2≤B by omega)) hv₂ (by omega)
  have hv₇ := add_ok hv₄ (mul_ok (lit_ok v g (show 3≤B by omega)) hv₂ (by omega)) (by omega)
  have r₂ := Cmd.call_ok (.cons hv₁ (.cons (lit_ok v g (show 1≤B by omega))
    (.cons hv₆ (.cons hv₅ (.cons hv₃ (.cons hv₇ .nil)))))) hz
  have hz₂ := slot_ok z 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hz₄ := slot_ok z 4 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hz₇ := add_ok hz₄ (mul_ok (lit_ok z g (show 3≤B by omega)) hz₂ (by omega)) (by omega)
  obtain ⟨w,hw,hkw,hy'⟩ := slice_ok (h:=h) g env.space (by omega) hyz
    (Fit.product_limit hlong) (by unfold longStart;omega)
  have r₃ := Cmd.call_ok (.cons hz₂ (.cons hz₇ (.cons hz₄ .nil))) hw
  refine ⟨w,(Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃)).mono (by unfold adjointTime;omega),
    ?_,fun i => ?_⟩
  · unfold longStart at hkz
    unfold adjointSize
    exact (hkv.subset (by omega) (by omega)).trans ((hkz.subset (by omega) (by omega)).trans
      (hkw.subset le_rfl (by omega)))
  · rw [adjoint_eq]
    exact hy' i

theorem bits_double (hu : 0<U) : bits (2*U) = bits U+1 := by
  unfold bits
  rw [mul_comm 2 U,Nat.log_mul_base (by decide : 1<2) hu.ne']

theorem adjoint_bound (b : ℕ) (hu : 0<U) :
    adjointTime b U ≤ (126+2^33*coefficient b)*U*(bits U)^32 := by
  have h₁ := bits_pos U
  have h₂ : bits (2*U)≤2*bits U := by rw [bits_double hu];omega
  have h₃ := Nat.pow_le_pow_left h₂ 32
  rw [mul_pow] at h₃
  have h₄ := Nat.mul_le_mul_left (coefficient b*(2*U)) h₃
  have h₅ := Nat.le_mul_of_pos_right U (Nat.pow_pos (n:=32) h₁)
  unfold adjointTime
  nlinarith only [hu,h₄,h₅]


end BSV2.Appendix.Product.Machine
