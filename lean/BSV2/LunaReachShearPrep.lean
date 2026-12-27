import BSV2.LunaReachShearFill
import BSV2.LunaRateShear

namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM Tensor Expr Cost Supply
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {n S t B : ℕ}

def prep : Cmd :=
  .save (.save (limitExpr (.reg 1) (.reg 0)) (floorE 0))
    (.seq (.store (.reg 3) (.reg 0))
      (.call [.lit U.tag,.reg 0,.lit U.factor,.op .add (.reg 3) (.lit 1)] U.fill))

theorem prep_ok (s m : Mem) (h : Large n S) (hb : (n+2)^3 ≤ B)
    (ha : t+(1+U.bankWords (width n S)) ≤ B)
    (hw : ceiling (t+1) U.factor (width n S) U.degree ≤ B) :
    ∃ w, Cmd.Runs m (params s t (ell n) S) B (U.prepTime (width n S)) w U.prep ∧
      Keeps t (1+U.bankWords (width n S)) m w ∧ U.Ready t (width n S) w := by
  let K := width n S
  let u := params s t (ell n) S
  let v := push u K
  let a := push u (limit (ell n) S)
  let g := write m t K
  have hn := (scale_small hb).2.2
  have hS := h.S_le
  have he := h.ell_le
  have hpad : 2^(ell n^8) ≤ B :=
    (show 2^(ell n^8) ≤ S from h.padded).trans (by omega)
  have ht : t ≤ B := by omega
  have ht' : t+1 ≤ B := by omega
  have hsize : size U.factor K ≤ B := by
    have hh : t+(1+U.bankWords K) ≤ B := ha
    unfold bankWords at hh
    omega
  have hK : K ≤ B := ((Nat.le_succ K).trans (room_size U.factor K).2.2).trans hsize
  have hf : U.factor ≤ B := (credit_le U.factor K).trans hsize
  have hz : U.tag ≤ B := U.small.trans hf
  have hL : limit (ell n) S ≤ S := Large.limit_le n S
  have rv := RAM.Expr.slot_ok (s:=u) m 1 (x:=ell n) rfl (show ell n ≤ B by omega)
  have rs := RAM.Expr.slot_ok (s:=u) m 0 (x:=S) rfl (show S ≤ B by omega)
  have rn := limit_ok rv rs hpad
  have hLB : 2*(limit (ell n) S+2) ≤ B :=
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (hL.trans hS) 2)).trans (scale_small hb).2.1
  have rk := floor_ok m (s:=a) (i:=0) (x:=limit (ell n) S) rfl h.limit_pos hLB
  have r : RAM.Expr.Runs m u B (19+(8*K+24+1)) K
      (.save (limitExpr (.reg 1) (.reg 0)) (floorE 0)) :=
    (RAM.Expr.save_ok rn rk).mono (by dsimp [K,width,topWidth]; omega)
  have rt := RAM.Expr.slot_ok (s:=v) m 3 (x:=t) rfl ht
  have rK := RAM.Expr.slot_ok (s:=v) m 0 (x:=K) rfl hK
  have first := Cmd.store_ok rt rK
  have rz := RAM.Expr.lit_ok g v hz
  have rk' := RAM.Expr.slot_ok (s:=v) g 0 (x:=K) rfl hK
  have rf := RAM.Expr.lit_ok g v hf
  have rt' := RAM.Expr.slot_ok (s:=v) g 3 (x:=t) rfl ht
  have ra := RAM.Expr.add_ok rt' (RAM.Expr.lit_ok g v (show 1 ≤ B by omega)) ht'
  obtain ⟨w,hc,hkw,hp⟩ := U.fill_ok v g (t:=t+1) (K:=K) (by
    have hh : t+(1+U.bankWords K) ≤ B := ha
    omega) hw
  have call := Cmd.call_ok (.cons rz (.cons rk' (.cons rf (.cons ra .nil)))) hc
  have hg : Keeps t 1 m g := by
    simpa only [Nat.add_zero] using ((Keeps.refl t 0 m).write_next K)
  have hwt : w t = K := by
    rw [hkw t (Or.inl (by omega))]
    simp [g,write]
  exact ⟨w,(Cmd.save_ok r (Cmd.seq_ok first call)).mono (by
    unfold prepTime
    dsimp [K]
    omega),hg.adjacent hkw,⟨hwt,hp⟩⟩

end BSV2.Appendix.Gen.Emit.Bank.UniformShear


