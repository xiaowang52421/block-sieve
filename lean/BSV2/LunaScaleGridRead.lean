import BSV2.LunaScaleGridUpdate
import BSV2.RAMBatchBitmap

/-! Read and preserve the physical bitmap in a grid frame. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X} {u : X → WideJob p d b}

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

theorem point_frozen {a : ∀ y, Fin (points (u y))}
    (h : Frozen Γ (fun i => (a i).val)) :
    Frozen Γ (fun i => (code (u i) ((code (u i)).symm (a i))).val) := by
  simpa only [Equiv.apply_symm_apply] using h

theorem flags_code_test {addr : X → ℕ} {S : ∀ y, Finset (AddressAt (u y))}
    {x : ∀ y, AddressAt (u y)}
    (ha : Frozen Γ addr) (hx : Frozen Γ (fun y => (code (u y) (x y)).val))
    (h : ∀ y, Flags (Γ.mem y) (addr y) ((S y).map (code (u y)).toEmbedding)) :
    Test Γ (fun y => x y ∈ S y) := by
  have ht := Flags.test (S:=fun y => (S y).map (code (u y)).toEmbedding)
    (i:=fun y => code (u y) (x y)) h ha.num hx.num
  exact ht.congr (fun _ => by simp)

end
end BSV2.RAM.GridRun.Job.WideJob
