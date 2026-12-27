import BSV2.LunaSelectOutliers
import BSV2.RAMSampleCommit
import BSV2.RAMBatchBitmap

/-! Read a coded bitmap at an arbitrary site and preserve it across a commit. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}

theorem flags_commit {z : WideJob p d b} {S : Finset (AddressAt z)}
    {addr loc dst len : ℕ} {m w : Mem}
    (h : Flags m addr (S.map (code z).toEmbedding)) (ha : addr+points z ≤ loc)
    (hd : Separate addr (points z) dst len) (hc : Commit loc dst len m w) :
    Flags w addr (S.map (code z).toEmbedding) := by
  intro i
  refine (hc.read ((Nat.add_lt_add_left i.isLt addr).trans_le ha) ?_).trans (h i)
  have hi : i.val < points z := i.isLt
  unfold Separate at hd
  omega

theorem flags_code_test {addr : X → ℕ} {S : ∀ y, Finset (AddressAt (u y))}
    {x : ∀ y, AddressAt (u y)}
    (ha : Frozen Γ addr) (hx : Frozen Γ (fun y => (code (u y) (x y)).val))
    (h : ∀ y, Flags (Γ.mem y) (addr y) ((S y).map (code (u y)).toEmbedding)) :
    Test Γ (fun y => x y ∈ S y) := by
  have ht := Flags.test (S:=fun y => (S y).map (code (u y)).toEmbedding)
    (i:=fun y => code (u y) (x y)) h ha.num hx.num
  exact ht.congr (fun _ => by simp)

end
end BSV2.RAM.Main.Job.WideJob
