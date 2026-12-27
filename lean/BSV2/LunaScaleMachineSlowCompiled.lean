import BSV2.LunaScaleMachineSlow

/-! This version exposes the source program and the exact fixed compilation
parameters used for the finite-machine certificate. -/
namespace BSV2.RAM.Machine
open Lower Asymptotics Cost Filter

theorem slow_exact_compiled {b : ℕ} (hb : 2 ≤ b) :
    ∃ (c k : ℕ) (q : Cmd) (T j : ℕ → ℕ) (e : Expr),
      let P := compile q
      let K := width b c P
      let R := slots P+1
      CorrectWithin b c T q ∧ Exact b K R P ∧
      (∀ n, worst b K R P n ≤ 40*T n) ∧
      Tendsto j atTop atTop ∧ Denominator (fun n => 2*j n) e ∧
      Budgeted (fun n => 2*j n) k T ∧
      Budgeted (fun n => 2*j n) k (worst b K R P) ∧
      (∀ᶠ n in atTop, 2^(j n) ≤ ell n) ∧
      (∀ᶠ n in atTop, j n ≤ Nat.log 2 (ell n)) ∧
      Tendsto (fun n => (H n:ℝ)^(1/(2*(j n:ℝ)):ℝ)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (worst b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
        (fun n => (worst b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨c,k,T,q,j,e,hq,hj,he,ht,hg,hp,hl⟩ := Main.slow_word_ram_height hb
  have h := program (correctWithin_iff_tablesWithin.mp hq)
  obtain ⟨hc,hm,hw⟩ := h.maximum
  have hd : Tendsto (fun n => 2*j n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by decide : 0<2)) hj
  have ht' := (ht.scale 40).mono (Eventually.of_forall hw)
  refine ⟨c,k,q,T,j,e,hq,⟨hc,hm⟩,hw,hj,he,ht,ht',hp,hl,hg,?_⟩
  intro ε hε
  have hr := ht'.subpower hd hε
  exact ⟨hr,hr.trans_isBigO (goalRate_compare_rev hε)⟩

end BSV2.RAM.Machine
