import BSV2.AppendixBankHeader

/-!
A self-indexing cache. This is a complete program on the input
registers [S, ell n, t]. Every future replay needs only its base t, the
desired width, the number of packed lanes and the data location.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable {S c : ℕ} (D : Suite A) (M : ∀ q, Component A q)
open Cost Filter

theorem total_le (n S : ℕ) : total D M n S ≤ buildTime D M n S*2 := by
  unfold total buildTime
  omega

theorem length_le (b n S : ℕ) : length b n S ≤ area b n S*2 := by
  have h : 4 ≤ area b n S :=
    (room_size _ _).2.1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold length
  omega

theorem twice {d e : ℕ} (he : e ≤ d*2) (hd : d*H n^(a+1) ≤ S) (hh : 2 ≤ H n) :
    e*H n^a ≤ S := by
  rw [pow_succ',← mul_assoc] at hd
  exact (Nat.mul_le_mul_right _ (he.trans (Nat.mul_le_mul_left _ hh))).trans hd

theorem installed (c a : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Resolution n S →
      total D M n S*H n^a ≤ S ∧ length b n S*H n^a ≤ S ∧
      ∀ t B, t ≤ (n+2)^c → (n+2)^wordPower M (c+2+2) ≤ B → ∀ m s : Mem, ∃ w,
        Cmd.Runs m (params s t (ell n) S) B (total D M n S) w (install D M) ∧
        Keeps t (length b n S) m w ∧ Cache D n S t w := by
  filter_upwards [combined D M (a+1),ell_to_top.eventually (eventually_ge_atTop (D.registry.spent 3)),
    eventually_ge_atTop D.largest] with n h hv hl
  intro S hs
  obtain ⟨hg,hr,ha⟩ := h S hs
  have hh : 2 ≤ H n := (by decide : 2 ≤ 100).trans hg.height
  refine ⟨twice (total_le D M n S) hr hh,twice (length_le b n S) ha hh,
    fun t B ht hb m s => ?_⟩
  have he : area b n S ≤ S := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos n))).trans ha
  have ht' : t+2 ≤ (n+2)^(c+2) := by simpa using add_room ht (Nat.zero_le n)
  obtain ⟨hc,hw⟩ := checked D M hg hv hl he ht' hb
  exact install_ok D M hc hg hw s m

theorem cache_command :
    ∃ (p : Cmd) (T : ℕ → ℕ → ℕ), ∀ c, ∃ e, 0 < e ∧ ∀ a,
      ∀ᶠ n in atTop, ∀ S, Resolution n S →
        T n S*H n^a ≤ S ∧ length b n S*H n^a ≤ S ∧
        ∀ t, t ≤ (n+2)^c → ∀ m s : Mem, ∃ w,
          Cmd.Runs m (params s t (ell n) S) (2^wordBits n e-1) (T n S) w p ∧
          Keeps t (length b n S) m w ∧ Cache D n S t w := by
  obtain ⟨M⟩ := compilers A
  refine ⟨install D M,total D M,fun c => ?_⟩
  let e := wordPower M (c+2+2)
  have he : 0 < e := (show 0<c+2+2+5 by omega).trans_le (wordPower_ge _ _)
  refine ⟨e,he,fun a => ?_⟩
  filter_upwards [installed D M c a] with n hn
  intro S hs
  obtain ⟨h₁,h₂,h₃⟩ := hn S hs
  exact ⟨h₁,h₂,fun t ht => h₃ t _ ht (Nat.le_sub_one_of_lt (word_fits n he))⟩

end BSV2.Appendix.Gen.Emit.Bank
