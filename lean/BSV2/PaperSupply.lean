import BSV2.DiscoveryMaximal
import BSV2.LambdaSubpower
import BSV2.APRUniform

/-! A single value of L works simultaneously for all prime-power components. It is computed from n alone, with a subpower search cost, before any choice of resolution. -/
namespace BSV2.Paper
open RAM
open Cost Asymptotics Filter Topology
variable {b : ℕ}

open Supply Real RAM.Gen

theorem setup_subpower {ε : ℝ} (hε : 0 < ε) :
    (fun n => (tightSetupTime n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)^ε) := by
  apply LambdaTable.subpower_of_padding _ hε
  filter_upwards [tight_parameter_eventually,H_to_top.eventually (eventually_ge_atTop 2),
    limit_absorb 8] with n hn hh hu
  have hL : tightParameter n ≤ limit n := (Nat.le_succ _).trans hn.2.2
  refine (tight_time_local (by decide : 0<1) hh hn.1).trans (le_trans ?_ hu)
  rw [mul_one,show (8:ℕ)=2*4 from rfl,pow_mul,sq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (limit_height n) hL) 4

def usable_for (n L : ℕ) (i : Part b) : Prop :=
  letI : Fact i.val.Prime := ⟨i.prime⟩
  n.sqrt^3 < goodPrimes i.val L ∧
  Seed.rank i.val L ∣ L * (aux i.val L).totient ∧
  logb 2 ((Seed.rank i.val L:ℝ)+1) ≤ 454*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
  ∀ S, Resolution n S → Seed.Ready i.val n L S

theorem parts (b : ℕ) :
    ∀ᶠ n in atTop, ∀ i : Part b, usable_for n (tightParameter n) i := by
  apply eventually_all.mpr
  intro i
  let : Fact i.val.Prime := ⟨i.prime⟩
  filter_upwards [Primes.uniform_apr i.val,tight_parameter_eventually,Seed.ready i.val]
    with n hn hS hr
  obtain ⟨_,_,hg,hd,_,he,_⟩ := hn
  exact ⟨hg,hd,he,fun S hs => hr _ _ hS hs⟩

theorem common_supply (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, let L := tightParameter n
      0 < L ∧ n.sqrt^4 < allPrimes L ∧
      logb 2 ((L:ℝ)+1) ≤ 224*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      logb 2 (tightSetupTime n:ℝ) ≤ 800*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      (∀ m s : Mem, Expr.Runs m (push s n) (2^wordBits n 3-1) (tightSetupTime n) L
        tightFastDiscover) ∧ ∀ i : Part b, usable_for n L i := by
  filter_upwards [parts b,tight_parameter_sharp,eventually_ge_atTop (1:ℕ)] with n hp he hn
  obtain ⟨hL,hp',hu⟩ := he
  refine ⟨hL,hp',Primes.logb_transfer (sharp_log_bound hu),Primes.setup_log n,?_,hp⟩
  intro m s
  exact tight_fast_discover_ok m s hn (Nat.le_sub_one_of_lt (word_fits _ (by decide)))

end BSV2.Paper
