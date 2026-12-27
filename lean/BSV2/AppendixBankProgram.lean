import BSV2.AppendixBankCombined

/-!
A single executable preparation program for every requested input
resolution. The quantifier over the command precedes all runtime
inputs, word exponents, and requested savings. Correctness and costs
do not require a prime supply hypothesis.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable {S c : ℕ} (D : Suite A) (M : ∀ q, Component A q)
open Cost Filter

theorem checked (h : Large n S) (hv : D.registry.spent 3 ≤ ell n)
    (hl : D.largest ≤ n) (ha : area b n S ≤ S) (ht : t ≤ (n+2)^c)
    (hb : (n+2)^wordPower M (c+2) ≤ B) :
    Checked D M n S t B ∧ (n+2)^3 ≤ B := by
  have hm := wordPower_ge M (c+2)
  have hw : (n+2)^3 ≤ B :=
    (Nat.pow_le_pow_right (by omega) (show 3 ≤ wordPower M (c+2) by omega)).trans hb
  have hn := (scale_small hw).2.2
  have he := ha.trans h.S_le
  have hr : room (ell n) ≤ B := (Nat.pow_le_pow_left
    (Nat.add_le_add_right h.ell_le 2) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by decide : 2≤3)).trans hw)
  have hx : t+area b n S ≤ (n+2)^(c+2) :=
    (Nat.le_add_right _ _).trans (add_room ht he)
  have hz := hx.trans ((Nat.pow_le_pow_right (by omega)
    (show c+2 ≤ wordPower M (c+2) by omega)).trans hb)
  refine ⟨⟨hv,hr,by omega,hz,?_⟩,hw⟩
  intro q
  have hy : base n S t q+wordsUsed n S ≤ t+area b n S := (alloc ..).2
  have hy' : base n S t q ≤ (n+2)^(c+2) := (Nat.le_add_right _ _).trans (hy.trans hx)
  have hw' : wordsUsed n S ≤ n := (Nat.le_mul_of_pos_left _ (Nat.succ_pos b)).trans he
  exact (peak_ok M q h hy' hw' hb).1

theorem precompute (c a : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Resolution n S →
      buildTime D M n S * H n^a ≤ S ∧ area b n S * H n^a ≤ S ∧
      ∀ t B, t ≤ (n+2)^c → (n+2)^wordPower M (c+2) ≤ B → ∀ m s : Mem, ∃ w,
        Cmd.Runs m (params s t (ell n) S) B (buildTime D M n S) w (build D M) ∧
        Keeps t (area b n S) m w ∧ allSaved D n S t w := by
  filter_upwards [combined D M a,ell_to_top.eventually (eventually_ge_atTop (D.registry.spent 3)),
    eventually_ge_atTop D.largest] with n h hv hl
  intro S hs
  obtain ⟨hg,hr,ha⟩ := h S hs
  refine ⟨hr,ha,fun t B ht hb m s => ?_⟩
  have he : area b n S ≤ S := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos n))).trans ha
  obtain ⟨hc,hw⟩ := checked D M hg hv hl he ht hb
  exact build_ok D M hc hg hw s m

theorem compilers (A : Machines b) : Nonempty (∀ q, Component A q) :=
  ⟨fun q => Classical.choice (compiler_exists (A q))⟩

theorem bank_command :
    ∃ (p : Cmd) (T : ℕ → ℕ → ℕ), ∀ c, ∃ e, 0 < e ∧ ∀ a,
      ∀ᶠ n in atTop, ∀ S, Resolution n S →
        T n S * H n^a ≤ S ∧ area b n S * H n^a ≤ S ∧
        ∀ t B, t ≤ (n+2)^c → (n+2)^e ≤ B → ∀ m s : Mem, ∃ w,
          Cmd.Runs m (params s t (ell n) S) B (T n S) w p ∧
          Keeps t (area b n S) m w ∧ allSaved D n S t w := by
  obtain ⟨M⟩ := compilers A
  exact ⟨build D M,buildTime D M,fun c => ⟨wordPower M (c+2),
    (show 0<c+2+5 by omega).trans_le (wordPower_ge _ _),precompute D M c⟩⟩

end BSV2.Appendix.Gen.Emit.Bank
