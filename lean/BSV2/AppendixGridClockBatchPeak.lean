import BSV2.AppendixGridClockShared

/-! A common word exponent also covers the entire family of packs.
Even the setup and control overhead can be repeated a polynomial
number of times in the height. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}
variable {d l : ℕ} {J : Finset (Fin G)}
variable {P : Bank.Plan b} {e L z R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L}
open Boundary
variable {Y : Batch.Packs I b e k L}
open Cost Supply Filter
variable {S p₀ : ℕ}

def sharedSetup (N G F l : ℕ) := setupAll N G F l+43
def sharedScratch (h N G F e k L : ℕ) := dataStart h N G F + Batch.span k L e N

theorem sharedSetup_eq (N G F l : ℕ) :
    sharedSetup N G F l =
      setupSweepTime N G F+315+setupSweepSize N G F+Score.ceiling l G := by
  unfold sharedSetup setupAll overhead
  omega

theorem shared_cheap (r : ℕ) : ∀ᶠ n in atTop, ∀ S, Resolution n S → ∀ G ≤ 2*H n,
    ∀ N ≤ Bank.limit (ell n) S, ∀ F ≤ Bank.limit (ell n) S,
      sharedSetup N G F (ell n)*H n^r ≤ S := by
  filter_upwards [cheapAll (r+1),Bank.large_eventually] with n hn hg
  intro S hs G hG N hN F hF
  have he : 2 ≤ H n := (by decide : 2 ≤ 100).trans (hg S hs).height
  have hx : 43 ≤ setupAll N G F (ell n) := by unfold setupAll overhead;omega
  have hh := hn S hs G hG N hN F hF
  rw [pow_succ',← mul_assoc] at hh
  refine (Nat.mul_le_mul_right _ (show sharedSetup N G F (ell n) ≤
    setupAll N G F (ell n)*H n from ?_)).trans hh
  unfold sharedSetup
  nlinarith only [hx,he]

theorem shared_peak (hn : Bank.Large n S) (hs : sharedSetup N G F (ell n) ≤ S)
    (hh : h ≤ (n+2)^p₀) (hk : k ≤ (n+2)^p₀)
    (hL : 0<L) (hN : 0<N) (he : 0<e) (hsize : e*N ≤ S) (hd : R ≤ S) :
    let B := 2^wordBits n (p₀+2)-1
    sharedScratch h N G F e k L+e*N+N+R+Score.ceiling (ell n) G ≤ B ∧ e ≤ B ∧ k ≤ B := by
  have h₁ := Nat.le_mul_of_pos_right e hN
  have h₂ := Nat.le_mul_of_pos_left N he
  have h₃ := hn.S_le
  have h₄ : 100 ≤ n := hn.height.trans hn.H_le
  have h₅ : 1 ≤ (n+2)^p₀ := Nat.one_le_pow _ _ (by omega)
  have h₆ : chunks k L ≤ k := (chunk_minimal k k hL).mpr (Nat.le_mul_of_pos_right k hL)
  have h₇ : Batch.span k L e N ≤ (n+2)^p₀*n :=
    Nat.mul_le_mul (h₆.trans hk) (hsize.trans h₃)
  have hb : (n+2)^p₀+(n+2)^p₀*n+4*n ≤ (n+2)^(p₀+2) := by
    rw [pow_add]
    have ht : 1+n+4*n ≤ (n+2)^2 := by nlinarith
    have hu := Nat.mul_le_mul_left ((n+2)^p₀) ht
    nlinarith only [hu,h₅,Nat.zero_le n]
  have hw := Nat.le_sub_one_of_lt (hb.trans_lt (word_fits n (by omega : 0<p₀+2)))
  rw [sharedSetup_eq] at hs
  unfold sharedScratch dataStart
  dsimp only
  omega

theorem shared_addresses [NeZero b] (hn : Bank.Large n S)
    (hs : sharedSetup N G F (ell n) ≤ S) (hh : h ≤ (n+2)^p₀) (hk : k ≤ (n+2)^p₀)
    (hL : 0<L) (hN : 0<N) (he : 0<e) (hsize : e*N ≤ S) (hd : R ≤ S)
    (hb : b ≤ p₀+2) (hl : L ≤ lanes b (H n)) (ht : P.stop ≤ h) (hw : capacity P N R) :
    let B := 2^wordBits n (p₀+2)-1
    Score.ceiling (ell n) G ≤ B ∧ Multiple P G F N B e k L h (dataStart h N G F)
      (sharedScratch h N G F e k L) R := by
  obtain ⟨ha,hr,hk'⟩ := shared_peak hn hs hh hk hL hN he hsize hd
  exact ⟨(Nat.le_add_left ..).trans ha,
    all_lanes hn.positive hb hl,hL,hr,hk',ht,le_rfl,le_rfl,(Nat.le_add_right ..).trans ha,hw⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
