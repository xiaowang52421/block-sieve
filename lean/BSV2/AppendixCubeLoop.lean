import BSV2.AppendixCubeBatch

/-!
A single charged loop for both arithmetic and table-driven schedules.
Its cost sums the actual width bounds; there is no multiplication of
the number of jobs by the maximum individual duration.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {P : Plan b} {M r : ℕ}
variable {F : Fin M → Job b}
variable {es : List Expr} {c : ℕ}
open Finset

def Driver.batch (D : Driver) (es : List Expr) :=
  Cmd.repeatN (.reg 0) (.call es D.send)

def Plan.batchTime (P : Plan b) (c : ℕ) (F : Fin M → Job b) :=
  3+∑ i : Fin M, (c+P.sendTime (F i).k+3)

def Lookups (P : Plan b) (B d : ℕ) (F : Fin M → Job b)
    (m s : Mem) (c : ℕ) (es : List Expr) :=
  ∀ i : Fin M, ∀ w, Frozen P d F i.val m w →
    ∃ e, e ≤ c ∧ Args w (push s i.val) B e ((F i).args P d) es

theorem Plan.Sound.visit [NeZero b] (hp : P.Sound) (h : Schedule P B d F)
    (hx : ∀ i, (F i).input m) (hc : Lookups P B d F m s c es) (i : Fin M)
    (hw : Progress P d F m i.val w) :
    ∃ w', Cmd.Runs w (push s i.val) B (c+P.sendTime (F i).k) w' (.call es P.driver.send) ∧
      Progress P d F m (i.val+1) w' := by
  obtain ⟨e,he,ha⟩ := hc i w hw.kept
  obtain ⟨v,w',hr,hk,hg,hs,ho⟩ := hp.send (h.valid i) (push s i.val) (F i).reverse
    hw.ready (h.read i hw (hx i))
  exact ⟨w',(Cmd.call_ok ha hr).mono (Nat.add_le_add_right he _),
    hw.next h i hs hk hg ho⟩

theorem Plan.Sound.batch [NeZero b] (hp : P.Sound) (h : Schedule P B d F)
    (hs : s 0 = M) (hM : M ≤ B) (hr : P.ready m) (hx : ∀ i, (F i).input m)
    (hc : Lookups P B d F m s c es) :
    ∃ w, Cmd.Runs m s B (P.batchTime c F) w (P.driver.batch es) ∧
      Frozen P d F M m w ∧ P.ready w ∧ ∀ i, (F i).output w := by
  let T := fun i : ℕ => if h : i<M then c+P.sendTime (F ⟨i,h⟩).k else 0
  have step (i : ℕ) (hi : i<M) (v : Mem) (hv : Progress P d F m i v) :
      ∃ w, Cmd.Runs v (push s i) B (T i) w (.call es P.driver.send) ∧
        Progress P d F m (i+1) w := by
    simp only [T,hi,dite_true]
    exact hp.visit h hx hc ⟨i,hi⟩ hv
  obtain ⟨w,hw,he⟩ := Cmd.repeat_inv (Expr.slot_ok m 0 hs hM)
    (Progress P d F m) T (Progress.start hr) step
  refine ⟨w,hw.mono ?_,he.kept,he.ready,fun i => he.outputs i i.isLt⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [T,Fin.isLt,dite_true,Fin.eta,Plan.batchTime]
  omega

theorem Plan.batch_rate {P : Plan b} {C α : ℝ}
    (ha : 0 ≤ α) (hb : ∀ k, (P.sendTime k:ℝ) ≤ C*(2:ℝ)^k*((k:ℝ)+1)^α)
    (F : Fin M → Job b) (c : ℕ) :
    (P.batchTime c F:ℝ) ≤ 3+(C+c+3)*
      ∑ i : Fin M, (2:ℝ)^(F i).k*(((F i).k:ℝ)+1)^α := by
  unfold batchTime
  push_cast
  rw [Finset.mul_sum]
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  let k := (F i).k
  have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hr := Real.one_le_rpow (by linarith : (1:ℝ) ≤ (k:ℝ)+1) ha
  have hv := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hp hr)
    (by positivity : (0:ℝ) ≤ c+3)
  change (c:ℝ)+P.sendTime k+3 ≤ (C+c+3)*((2:ℝ)^k*((k:ℝ)+1)^α)
  linarith [hb k]

end BSV2.Appendix.Gen.Emit.Bank
