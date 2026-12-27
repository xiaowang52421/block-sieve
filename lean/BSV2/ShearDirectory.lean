import BSV2.ShearSource
import BSV2.DirectoryRun
import BSV2.LunaRateDirectory
import BSV2.LunaSectionDirectoryArgs

/-! Relocate the output page of a bounded generator. Its internal addresses need not be bounded by the running time. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes
variable {b : ℕ} [NeZero b] {α : ℝ}

open RAM.Directory

def relocate (d : ℕ) (q : Cmd) := packArgs d (simulate q)

theorem relocate_ok (d : ℕ) (hd : 8 ≤ d) :
    ∃ D, ∀ (v k t : ℕ) (m s w : Mem) (q : Cmd),
      Cmd.Runs 0 (push 0 k) (virtLimit v k d) (steps v k d) w q →
      ∃ w', Cmd.Runs m (args s t v k 0) (((t+2)*(v+k+2)*2^k)^D)
        (steps v k D) w' (relocate d q) ∧
        Keeps t (steps v k D) m w' ∧ (∀ i < span v k+1, w' (t+i) = w i) := by
  obtain ⟨D,hD⟩ := directory_budget d hd
  refine ⟨D,?_⟩
  intro v k t m s w q hq
  obtain ⟨R,hL,hdP,hg,htime⟩ := hD v k t
  have e : Env 1 (virtWidth v k d) (t+(span v k+1)) (push 0 k) (packed s t v k 0 d) := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · rintro (_|i) hi
      · rfl
      · omega
    · rintro (_|i) hi
      · omega
      · rfl
  obtain ⟨w',hr,hw,hk⟩ := simulate_ok R e rfl rfl hL hg hq m
  have ht := (base_lt_block _ _ _).le.trans R.space
  have hwP := (Nat.le_add_right _ 2).trans R.width
  exact ⟨w',(packArgs_ok hd R.four ht hdP hwP hr).mono htime,hk,hw⟩

theorem uniform_of_zero (v d : ℕ) (hd : 8 ≤ d) (q : Cmd)
    (P : ∀ k, ShearTable (ZMod b) k) (hg : ∀ k, (P k).Good (shearPower k))
    (hc : ∀ k, ((P k).count : ℝ) ≤ v*(2:ℝ)^k*((k:ℝ)+1)^α)
    (generate : ∀ k, ∃ w, Cmd.Runs 0 (push 0 k) (virtLimit v k d) (steps v k d) w q ∧
      Stored (digitEquiv b).symm (cubeCode k) (cubeCode k) (P k) w 0 (span v k)) :
    ∃ U : UniformShear b α, U.table = P ∧ U.factor = v := by
  obtain ⟨D,hD⟩ := relocate_ok d hd
  refine ⟨⟨v,0,D,relocate d q,P,Nat.zero_le _,hg,hc,?_⟩,rfl,rfl⟩
  intro t k m s
  obtain ⟨w,hr,hs⟩ := generate k
  obtain ⟨w',hr',hk,hw⟩ := hD v k t m s w q hr
  refine ⟨w',hr',hk,hs.fit,?_⟩
  intro i hi
  rw [hw i hi]
  simpa only [Nat.zero_add] using hs.cells i hi

end BSV2.Appendix.Gen.Emit.Bank
