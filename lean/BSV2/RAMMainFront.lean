import BSV2.RAMMainLaunch

/-! The tag and mass interface, including both setup tables and
all addresses, is linear in the number of small arguments. -/
namespace BSV2.RAM
open Cost Filter

theorem Budgeted.scale {a t : ℕ → ℕ} {k : ℕ} (h : Budgeted a k t) (d : ℕ) :
    Budgeted a k (fun n => d*t n) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨d*c,?_⟩
  filter_upwards [hc] with n hn
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc]
  rw [mul_assoc] at hn
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg d)

theorem Budgeted.linear {t : ℕ → ℕ} (a : ℕ → ℕ) (d : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, t n ≤ d*(n.sqrt+2)) :
    Budgeted a 0 t := ((Gen.design_budget a).scale d).mono h

namespace Main.Job
variable {k : ℕ} {a t : ℕ → ℕ}

theorem budget (j : ℕ) (h : Budgeted a k t) :
    Budgeted a k (fun n => total j n (t n)) := by
  have u : Budgeted a 0 RowMem.loadTime := by
    apply Budgeted.linear a 42
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := height_le hn
    have := ell_le_height n
    unfold RowMem.loadTime
    omega
  have z : Budgeted a 0 (fun _ => 1) := (Gen.design_budget a).mono
    (Eventually.of_forall fun _ => by unfold Gen.designTime; omega)
  have v := (Gen.initial_budget a).add (u.add ((h.add z).scale (2^j)))
  simpa only [Nat.max_zero,Nat.zero_max,total,Nat.mul_comm _ (2^j)] using v

def frontCost (p d n : ℕ) := (RowMem.factor (p^(d+1))+1)*n.sqrt

theorem front (p d b : ℕ) [Fact p.Prime] [NeZero b] :
    ∃ (c : Cmd) (k : ℕ),
      Launched p d b k c (fun x => frontCost p d x.n) Entered ∧
        ∀ a, Budgeted a 0 (fun n => total k n (frontCost p d n)) := by
  have w : Work (frame p d b) (fun x => frontCost p d x.n) Entered := by
    apply depositBoth.mono
    intro x
    rw [frontCost,add_mul,one_mul]
    exact Nat.add_le_add_right x.span_bound _
  obtain ⟨c,k,H⟩ := launch w
  exact ⟨c,k,H,fun a => budget k (((Gen.design_budget a).mono
    (u:=Nat.sqrt) (Eventually.of_forall fun _ => Nat.le_add_right ..)).scale _)⟩

end Main.Job
end BSV2.RAM
