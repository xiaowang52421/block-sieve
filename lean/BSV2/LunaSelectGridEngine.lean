import BSV2.GridRunFrame

/-! The grid runner uses the family's visible tape without changing the input
   coordinates or choosing another schedule. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Polynomial AdjoinRoot Appendix.Gen.Emit BSV2.RAM.Gen BSV2.Sync BSV2.Tensor
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section

structure Engine (p d : ℕ) (b : Family p d) : Prop where
  atlas : Atlas (wideEnv p d b) (m:=fun z => z.val.P.G)
    (I:=fun z => z.val.P.I) (fun z => z.val.P.keys)
  visible : atlas.Visible (b.field.scope (widen p d b)) (fun z => z.val.P.ticks)
    (fun z => z.val.P.tape)

theorem engine (p d : ℕ) (b : Family p d) : Engine p d b :=
  ⟨b.atlas.scope (widen p d b), b.visible.scope (widen p d b)⟩

namespace Engine
variable {p d : ℕ} {b : Family p d} (E : Engine p d b) (z : WideJob p d b)

abbrev grid (_E : Engine p d b) := z.val.P.I

def keys : Radix.Letters (E.grid z) := z.val.P.keys

def ticks (_E : Engine p d b) := z.val.P.tape

def reference (r : ℕ) (i : Fin z.val.P.G) := (E.ticks z i r).combine

def list := synchronize (E.ticks z) z.val.P.ticks

def slice (a c : ℕ) (i : Fin z.val.P.G) (r : ℕ) := cutTick a c r (E.ticks z i r)

theorem slice_act (a c : ℕ) (i : Fin z.val.P.G) :
    Sync.run (E.slice z a c i) z.val.P.ticks =
      (Tensor.chain (sectionOf a c (E.list z)) i).mulVec :=
  cut_action a c (E.ticks z) _ i

def factors := Tensor.chain (E.list z)

theorem action (i : Fin z.val.P.G) :
    Sync.run (E.ticks z i) z.val.P.ticks = (E.factors z i).mulVec :=
  (synchronized_action (E.ticks z) _ i).symm

theorem entire (i : Fin z.val.P.G) :
    Sync.run (E.slice z 0 (2*z.val.P.ticks) i) z.val.P.ticks = (E.factors z i).mulVec := by
  have len : (E.list z).length = 2*z.val.P.ticks := synchronize_len _ _
  rw [E.slice_act, sectionOf, ← len, List.take_length, List.drop_zero]
  rfl

theorem total : Grid.total (E.grid z) = z.val.P.N := rfl

end Engine
end
end BSV2.RAM.GridRun.Job.WideJob
