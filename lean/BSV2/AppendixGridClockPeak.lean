import BSV2.AppendixGridClockComplete

/-! Amortized setup and one common logarithmic word size for both
scan variants. This covers recursive kernel cache scratch, both
dense/compact copies, all threshold arithmetic and ragged row tables. -/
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
open Cost Supply Filter Boundary
variable {S p : ℕ}

def setupAll (N G F l : ℕ) := overhead N G F+setupSweepSize N G F+Score.ceiling l G

theorem setupAll_le (N G F l : ℕ) : setupAll N G F l ≤ 4*setup N G F l := by
  unfold setupAll overhead setupSweepTime setupSweepSize Sweep.installTime Sweep.onesTime
    Moves.mapTime prepareTime Sweep.reserve setup buildSize extent Score.designSize reserved
  rw [time_exact]
  nlinarith only [Nat.zero_le N,Nat.zero_le G,Nat.zero_le (N*G),Nat.zero_le (G*F),
    Nat.zero_le (Score.ceiling l G)]

theorem cheapAll (r : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Resolution n S → ∀ G ≤ 2*H n,
      ∀ N ≤ Bank.limit (ell n) S, ∀ F ≤ Bank.limit (ell n) S,
        setupAll N G F (ell n)*H n^r ≤ S := by
  filter_upwards [cheap (r+1),Bank.large_eventually] with n hn hg
  intro S hs G hG N hN F hF
  have he : 4 ≤ H n := (by decide : 4 ≤ 100).trans (hg S hs).height
  have hh := hn S hs G hG N hN F hF
  rw [pow_succ',← mul_assoc] at hh
  exact (Nat.mul_le_mul_right _ ((setupAll_le ..).trans
    ((Nat.mul_comm ..).le.trans (Nat.mul_le_mul_left _ he)))).trans hh

theorem fast_memory (hn : Bank.Large n S) (he : 16 ≤ ell n) :
    3*Bank.wordsUsed n S ≤ S := by
  have hh := Bank.absorb (a:=1) hn.size_le he
  rw [pow_one] at hh
  exact (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul_left _
    ((by decide : 3 ≤ 100).trans hn.height)).trans hh)

theorem all_lanes [NeZero b] (hn : 0 < n) (hb : b ≤ p) (hL : L ≤ lanes b (H n)) :
    Planes.Space b L (2^wordBits n p-1) := by
  have h := plane_space hn hb
  exact ⟨h.1,(Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left b hL)).trans h.2⟩

def dataStart (h N G F : ℕ) := h+setupSweepSize N G F
def scratchStart (h N G F e : ℕ) := dataStart h N G F + e*N

theorem word_bound (hn : Bank.Large n S) (hs : setupAll N G F (ell n) ≤ S)
    (hh : h ≤ (n+2)^p) (hN : 0<N) (he : 0<e) (hsize : e*N ≤ S) (hd : R ≤ S) :
    scratchStart h N G F e+e*N+N+R+Score.ceiling (ell n) G ≤ 2^wordBits n (p+2)-1 ∧
      e ≤ 2^wordBits n (p+2)-1 := by
  have h₁ := Nat.le_mul_of_pos_right e hN
  have h₂ := Nat.le_mul_of_pos_left N he
  have h₃ := hn.S_le
  have h₄ : 100 ≤ n := hn.height.trans hn.H_le
  have h₅ : 1 ≤ (n+2)^p := Nat.one_le_pow _ _ (by omega)
  have hb : h+5*n ≤ (n+2)^(p+2) := by
    rw [pow_add]
    have ht : 1+5*n ≤ (n+2)^2 := by nlinarith
    have hu := Nat.mul_le_mul_left ((n+2)^p) ht
    nlinarith only [hu,hh,h₅,Nat.zero_le n]
  have hw := Nat.le_sub_one_of_lt (hb.trans_lt (word_fits n (by omega : 0<p+2)))
  unfold setupAll at hs
  unfold scratchStart dataStart
  omega

theorem at_addresses [NeZero b] (hn : Bank.Large n S) (hs : setupAll N G F (ell n) ≤ S)
    (hh : h ≤ (n+2)^p) (hN : 0<N) (he : 0<e) (hsize : e*N ≤ S) (hd : R ≤ S)
    (hb : b ≤ p+2) (hL : L ≤ lanes b (H n)) (ht : P.stop ≤ h) (hw : capacity P N R) :
    let B := 2^wordBits n (p+2)-1
    Score.ceiling (ell n) G ≤ B ∧ Available P G F N B e L h (dataStart h N G F)
      (scratchStart h N G F e) R := by
  obtain ⟨ha,hr⟩ := word_bound hn hs hh hN he hsize hd
  exact ⟨(Nat.le_add_left ..).trans ha,
    all_lanes hn.positive hb hL,hr,ht,le_rfl,le_rfl,(Nat.le_add_right ..).trans ha,hw⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
