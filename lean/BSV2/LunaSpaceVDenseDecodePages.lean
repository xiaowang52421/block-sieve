import BSV2.LunaSpaceVDenseDecode

/-! The decoder recovers both fixed-size bank pages and ordinary listings. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape BSV2.Appendix.Gen
noncomputable section
variable {b k t sp : ℕ} [NeZero b] {m : Mem} {P : ShearTable (ZMod b) k}

theorem unpack_stored (h : Stored (digitEquiv b).symm (RAM.Tape.cubeCode k)
    (RAM.Tape.cubeCode k) P m t sp) : unpack b m t (m (t+sp)) k = P :=
  unpack_eq h.count (fun i j hj => h.gate i j hj) h.output

theorem unpack_listing (h : Listing P m) : unpack b m 1 (m 0) k = P := by
  apply unpack_eq h.count
  · intro i j hj
    rw [show 1+4*i.val+j=4*i.val+j+1 by omega]
    exact h.gates i j hj
  · intro o
    rw [show 1+4*P.count+(RAM.Tape.cubeCode k o).val=4*P.count+(RAM.Tape.cubeCode k o).val+1 by omega]
    exact h.outputs o

theorem stored_unique {Q : ShearTable (ZMod b) k}
    (hP : Stored (digitEquiv b).symm (RAM.Tape.cubeCode k) (RAM.Tape.cubeCode k) P m t sp)
    (hQ : Stored (digitEquiv b).symm (RAM.Tape.cubeCode k) (RAM.Tape.cubeCode k) Q m t sp) : P=Q :=
  (unpack_stored hP).symm.trans (unpack_stored hQ)

theorem listing_unique {Q : ShearTable (ZMod b) k} (hP : Listing P m) (hQ : Listing Q m) : P=Q :=
  (unpack_listing hP).symm.trans (unpack_listing hQ)

theorem UniformShear.unpack_present {α : ℝ} (U : UniformShear b α) {K : ℕ}
    (h : U.Present t K k m) :
    unpack b m (address t U.factor K k) (m (address t U.factor K k+span U.factor k)) k = U.table k :=
  unpack_stored h

end
end BSV2.Appendix.Gen.Emit.Bank
