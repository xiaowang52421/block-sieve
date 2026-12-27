import BSV2.ShearListing

/-! Read the four-word gates and output references of an actual shear page. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape Appendix.Gen
noncomputable section

def refOf (c : I ≃ Fin p) (n : ℕ) : Ref I :=
  if h : n < p then some (.inl (c.symm ⟨n,h⟩)) else
    if n = p then none else some (.inr (n-(p+1)))

theorem refOf_offset (c : I ≃ Fin p) (r : Ref I) : refOf c (Tape.offset c r) = r := by
  rcases r with _|(_|j)
  · simp [refOf,Tape.offset]
  · rename_i i
    simp [refOf,Tape.offset,(c i).isLt]
  · simp [refOf,Tape.offset,show ¬ p+1+j < p by omega,show p+1+j ≠ p by omega]

def unpack (b : ℕ) (m : Mem) (base count k : ℕ) : ShearTable (ZMod b) k where
  count := count
  gate i := ⟨(m (base+4*i.val) : ZMod b), refOf (RAM.Tape.cubeCode k) (m (base+4*i.val+2)),
    (m (base+4*i.val+1) : ZMod b), refOf (RAM.Tape.cubeCode k) (m (base+4*i.val+3))⟩
  output o := refOf (RAM.Tape.cubeCode k) (m (base+4*count+(RAM.Tape.cubeCode k o).val))

variable {b k base n : ℕ} [NeZero b] {m : Mem} {P : ShearTable (ZMod b) k}

theorem unpack_eq (hc : n = P.count)
    (hg : ∀ i : Fin P.count, ∀ j < 4, m (base+4*i.val+j) =
      field (digitEquiv b).symm (RAM.Tape.cubeCode k) (P.gate i) j)
    (ho : ∀ o, m (base+4*P.count+(RAM.Tape.cubeCode k o).val) =
      Tape.offset (RAM.Tape.cubeCode k) (P.output o)) : unpack b m base n k = P := by
  subst n
  cases P with
  | mk N g o =>
    change (DAG.mk N _ _) = DAG.mk N g o
    congr 1
    · funext i
      have h0 := hg i 0 (by decide)
      have h1 := hg i 1 (by decide)
      have h2 := hg i 2 (by decide)
      have h3 := hg i 3 (by decide)
      cases hgi : g i with
      | mk a l c r =>
        simp [hgi,field] at h0 h1 h2 h3
        change (⟨(m (base+4*i.val) : ZMod b), refOf (RAM.Tape.cubeCode k) (m (base+4*i.val+2)),
          (m (base+4*i.val+1) : ZMod b), refOf (RAM.Tape.cubeCode k) (m (base+4*i.val+3))⟩ :
            Gate (ZMod b) (BoolGrid k ⊕ ℕ)) = ⟨a,l,c,r⟩
        rw [h0,h1,h2,h3,refOf_offset,refOf_offset]
        change (⟨(a.val : ZMod b), l, (c.val : ZMod b), r⟩ : Gate _ _) = ⟨a,l,c,r⟩
        rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    · funext a
      change refOf (RAM.Tape.cubeCode k) (m (base+4*N+(RAM.Tape.cubeCode k a).val)) = o a
      rw [ho,refOf_offset]

end
end BSV2.Appendix.Gen.Emit.Bank
