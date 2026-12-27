import BSV2.LunaSelectVDenseRows
import BSV2.LunaEdgesVDenseLedger
import BSV2.LunaSelectVDenseCall
import BSV2.LunaSectionVDenseStrip

/-! Construct the matching directory and the full-grid ledger in one task. -/
namespace BSV2.RAM.Gen

open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
open BSV2.Appendix.Gen.Emit.Grid
variable {A : Type} {Γ : Scope A}

def denseLen (g F V : ℕ) := g+g*F+DenseLedger.capacity g F V

def densePos (t g F V : ℕ) := DenseLedger.ledgerAt (t+(g+g*F)) g F V

namespace Atlas

variable {m n k F t : A → ℕ} {I : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)} {b : ℕ} {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U}

theorem Visible.ledgerTask (v : h.Visible E n P)
    (hg : Read Γ m) (hV : Read Γ (fun x => Grid.total (I x)))
    (hF : Read Γ F) (ht : Read Γ t) (sF : Short Γ.toFrame F)
    (hf : ∀ x j, Fintype.card (I x j) ≤ F x) (hVpos : ∀ x, 0 < Grid.total (I x))
    (hle : ∀ x, Γ.free x ≤ t x) (ck : Calc Γ k) (hk : ∀ x, k x < n x) :
    Task Γ.toFrame (fun x => Grid.total (I x)) (fun x w =>
      (∀ j < t x, w j = Γ.mem x j) ∧
      ∀ w', (∀ j < t x+denseLen (m x) (F x) (Grid.total (I x)), w' j = w j) →
        Ledger (Layout.full (U x) (Clock.pairs (fun i => (P x i (k x)).combine)))
          w' (densePos (t x) (m x) (F x) (Grid.total (I x)))) := by
  have first := (v.rows hF.calc sF hf ck hk).taskAt ht hle
  have first' : Task Γ.toFrame (fun x => Grid.total (I x))
      (fun x w => Grid.Clock.Rows (U x) (fun j => (P x j (k x)).combine) w
        (t x) (t x+m x) (F x) (t x+(m x+m x*F x)) ∧
        ∀ j < t x, w j = Γ.mem x j) := by
    obtain ⟨q,B,S,hB,⟨d,hd,hs⟩,hq⟩ := first
    have hs' : Short Γ.toFrame S := hd.mono (fun x => by simpa using hs x)
    exact ⟨q,B,S,hB,Budget.short hs' (fun x => hVpos x),hq⟩
  refine first'.chain ?_
  intro Y Δ f live pre
  let Ω : Scope Y := { toFrame := Δ, free := fun y => t (f y), room := live.wide ht.wide }
  have link : Link Γ Ω f :=
    ⟨live,fun y => hle (f y),fun y j hj => (pre y).2 j (hj.trans_le (hle _))⟩
  have gm : Quick Δ (fun y => m (f y)) := (hg.scope link).query
  have gV : Quick Δ (fun y => Grid.total (I (f y))) := (hV.scope link).query
  have gF : Quick Δ (fun y => F (f y)) := (hF.scope link).query
  have gt : Quick Δ (fun y => t (f y)) := (ht.scope link).query
  have ga := gt.add gm
  have gh := gt.add (gm.add (gm.mul gF))
  have gc : Quick Δ (fun y => DenseLedger.capacity (m (f y)) (F (f y)) (Grid.total (I (f y)))) :=
    (((((Quick.const 4).mul gm).add ((Quick.const 3).mul (gm.mul gF))).add gF).add
      ((Quick.const 10).mul gV) |>.add (Quick.const 6)).congr
      (fun y => (DenseLedger.capacity_eq ..).symm)
  have ha : QuickArgs Δ (fun y =>
      [m (f y),t (f y),t (f y)+m (f y),F (f y),
        t (f y)+(m (f y)+m (f y)*F (f y)),Grid.total (I (f y))]) :=
    .cons gm (.cons gt (.cons ga (.cons gF (.cons gh (.cons gV .nil)))))
  have hs : Short Δ (fun y => 1000*(m (f y)+1)*(F (f y)+1)) :=
    ((Bound.const 1000).mul ((live.short h.short).add (.const 1))).mul
      ((live.short sF).add (.const 1))
  have hb : Wide Δ (fun y => t (f y)+(m (f y)+m (f y)*F (f y))+
      DenseLedger.capacity (m (f y)) (F (f y)) (Grid.total (I (f y)))) := (gh.add gc).wide
  have htime : Budget Δ (fun y => Grid.total (I (f y)))
      (fun y => DenseLedger.time (m (f y)) (F (f y)) (Grid.total (I (f y)))) :=
    ((Budget.identity Δ _).mul hs).mono (fun y => by
      calc
        _ ≤ 1000*Grid.total (I (f y))*(m (f y)+1)*(F (f y)+1) :=
          DenseLedger.time_bound _ _ _ (hVpos _)
        _ = _ := by ring)
  refine Task.invoke DenseLedger.program ha (fun y => hVpos _) hb htime ?_
  intro y
  obtain ⟨w,hw,hkeep,hl⟩ := DenseLedger.generate_ok (Δ.regs y) (pre y).1
    le_rfl (hVpos (f y)) le_rfl
  refine ⟨w,hw,?_,?_⟩
  · intro j hj
    exact (hkeep j (Or.inl (by omega))).trans ((pre y).2 j hj)
  · intro w' he
    apply hl.transfer
    intro i hi hi'
    apply he
    have hend := DenseLedger.capacity_end (t (f y)+(m (f y)+m (f y)*F (f y)))
      (m (f y)) (F (f y)) (Grid.total (I (f y)))
    have hsize := Grid.storage_le (Grid.total (I (f y)))
    unfold denseLen
    omega

end Atlas
end BSV2.RAM.Gen

