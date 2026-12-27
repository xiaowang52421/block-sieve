import BSV2.LunaRateDenseStorageBudget
import BSV2.LunaRateDenseUnitCore

/-! The paper-scale dense writer, executed by one fixed physical program.
The source memory and its actual register prefix are part of the interface. -/
namespace BSV2.RAM.Gen.ListedGrid.DenseStorage

open BSV2.Appendix.Gen.Emit BSV2.Appendix.Gen.Emit.Grid BSV2.Appendix.Gen.Emit.Bank
open BSV2.Appendix.Product.Tape.Fixed BSV2.RAM BSV2.RAM.Machine
open BSV2.RAM.Machine.UnitStep SparseCount Tensor Cost
open Polynomial AdjoinRoot

noncomputable section

variable {b l : ℕ} [Fact (1<b)] {z : ZMod b} {A : Type} {Γ : Scope A}
  {m d n k t s L : A → ℕ} {J : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (J x i)] [∀ x i, DecidableEq (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (m x))} {sel : ∀ x, Fin (d x) ≃ ↥(axes x)} {α : ℝ}

/-- The fixed compiled program realizes the writer on every representable
initial state. The saved representation is unchanged by compilation. -/
theorem builds_physical_layout (W : UniformShear b α)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (v : LocalTables h E ps)
    (cs : SelectsAxes Γ d m (fun x i => (sel x i).val))
    (cd : Calc Γ d) (cn : Calc Γ n) (sn : Short Γ.toFrame n) (ck : Calc Γ k)
    (hk : ∀ x, k x+n x≤(ps x).length)
    (ha : ∀ x i, 0 < Fintype.card (J x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x))))
    (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x) (c a : ℕ)
    (hW : ∀ x, Γ.words x ≤ (s x+2)^c)
    (hR : ∀ x, Γ.control x ≤ LocalBase (s x) (Q x).natDegree (L x)^a) :
    ∃ F : A → ℕ, Calc Γ F ∧ Short Γ.toFrame F ∧ (∀ x i, Fintype.card (J x i) ≤ F x) ∧
    ∃ (q : Cmd) (r c' K R : ℕ), 0<c' ∧ max c' 5 ≤ K ∧ Fixed K R (compile q) ∧
      ∀ x, ∃ w,
        Cmd.Runs (Γ.mem x) (Γ.regs x) (2^wordBits (s x) c'-1)
          (volume (J x) (sel x)*LocalBase (s x) (Q x).natDegree (L x)^r) w q ∧
        Kept (Γ.mem x) (t x) w ∧
        5+sequenceLength W (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x)
          ≤ volume (J x) (sel x)*LocalBase (s x) (Q x).natDegree (L x)^r ∧
        Saved (t x+(5+sequenceLength W (d x) (F x) (volume (J x) (sel x))
            (Q x).natDegree (n x)))
          (fun u => Header (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x) (t x) u ∧
            Slice W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) (F x) (t x+5) u) w ∧
        (∀ u, (∀ i < 5+sequenceLength W (d x) (F x) (volume (J x) (sel x))
            (Q x).natDegree (n x), u i=w (t x+i)) →
          Layout W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) (F x) 0 u) ∧
        (FitsInput (s x) K R (Γ.mem x) (Γ.regs x) →
          PhysicalRun q (s x) K R
            (160*(volume (J x) (sel x)*LocalBase (s x) (Q x).natDegree (L x)^r))
            (Γ.mem x) (Γ.regs x) w) := by
  obtain ⟨F,cf,sf,hf,q,r,c',hc,hq⟩ :=
    builds_paper_layout W hl hz v cs cd cn sn ck hk ha hw ht he c a hW hR
  obtain ⟨K,R,hK,hf',hphys⟩ := physical_command q c'
  refine ⟨F,cf,sf,hf,q,r,c',K,R,hc,hK,hf',fun x => ?_⟩
  obtain ⟨w,hr,hkeep,hlen,hs,hcopy⟩ := hq x
  exact ⟨w,hr,hkeep,hlen,hs,hcopy,fun hi => hphys (s x) _ _ _ _ hi hr⟩

end
end BSV2.RAM.Gen.ListedGrid.DenseStorage
