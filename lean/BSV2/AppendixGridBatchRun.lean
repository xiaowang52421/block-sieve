import BSV2.AppendixGridBatchCode

/-! Repeated scans over dense inputs, including r=0. The call cost
has no dependence on the number of inactive letters or axes. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Batch
open Boundary Moves
variable {W : ℕ}
variable {J : Finset (Fin G)} {S : Finset (Address I)} {hs : eligible S Jᶜ}
variable {P : Bank.Plan b} {o₁ o₂ z R : ℕ} {p : Bool} {X Y : Packs I b e r L}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]

theorem run_ok [NeZero b] (env : Room P C Q hs B e r L o₁ o₂ a u z R)
    (hp : P.Sound) (s : Mem) (p : Bool) (hr : P.ready m)
    (hx : Sweep.Stored C Q hs m o₁ o₂ v a) (A : PowerVec (ZMod b) E e) (hi : Stored C m u X) :
    ∃ w, Cmd.Runs m (regs s e r L P.base o₁ o₂ v a u z p) B (cost P C Q hs e r L)
        w (run P.driver) ∧
      Bank.Protect z (e*total I+total I+R) u (span r L e (total I)) m w ∧ P.ready w ∧
      Sweep.Stored C Q hs w o₁ o₂ v a ∧ Stored C w u (outcome Q S A p X) := by
  let g := regs s e r L P.base o₁ o₂ v a u z p
  let f := push g (e*total I)
  let Y := outcome Q S A p X
  let Inv := Through P C Q hs o₁ o₂ v a u z R m Y
  have init : Inv 0 m := Through.start hr hx
  have step (i : ℕ) (hi' : i<chunks r L) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push f i) B (36+Sweep.time P C Q hs e)
        w' (.call args (Sweep.run P.driver)) ∧ Inv (i+1) w' := by
    let j : Pack r L := ⟨i,hi'⟩
    obtain ⟨w',hr',hk,hy,ht,ho⟩ := Sweep.run_ok (env.sweep j) hp (push f i) p
      hw.ready hw.tables A (hw.input env j hi)
    exact ⟨w',Cmd.call_ok (args_ok env hp s p j hw.tables) hr',hw.advance env j hk hy ht ho⟩
  have h₁ := env.first
  have h₂ := env.data
  have h₃ := env.fits
  have he := Expr.slot_ok m 0 (s:=g) (x:=e) rfl env.rank
  have ho := Expr.slot_ok m 4 (s:=g) (x:=o₁) rfl (show o₁ ≤ B by omega)
  have hn := Expr.read_ok ho hx.front.full (by omega)
  have ht := mul_ok he hn (by omega)
  have hL := Nat.lt_two_pow_self.le.trans env.space.span
  have hc := countE_ok m (s:=f) (r:=r) (L:=L) rfl rfl env.lanes env.count hL
  obtain ⟨w,hw,hy⟩ := Cmd.repeat_const hc Inv init step
  refine ⟨w,(Cmd.save_ok ht hw).mono ?_,hy.protect,hy.ready,hy.tables,
    fun j => hy.outputs j j.isLt⟩
  unfold cost
  exact le_of_eq (by ring)

theorem scan_budget {α : ℝ} {A₀ q l : ℕ} (hp : Bank.Paid P A₀ α)
    (ha : 0 ≤ α) (hc : A₀+135+417 ≤ l^q) (he : 0<e) (hN : 0<total I)
    (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i)) (hd : 0 < d) (hj : j < G/d)
    (r L : ℕ) :
    cost P C (Clock.pairs M) (eligible_hits (Score.signs (Clock.pairs T)) (chunk G d j) l) e r L ≤
      17+chunks r L*SparseCount.scan (denseCap e l q α)
        (Score.signs (Clock.pairs T)) l d j := by
  have ht := Clock.scan_cost hp ha hc he hN C T M hd hj
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((Nat.add_le_add_right (by decide : 39 ≤ 272) _).trans ht)) _

end Batch
end BSV2.Appendix.Gen.Emit.Grid
