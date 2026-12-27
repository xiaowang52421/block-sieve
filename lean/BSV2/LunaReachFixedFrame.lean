import BSV2.PolyFixedBase
import BSV2.LunaEdgesPolyPadInverse
import BSV2.AppendixTask

/-! A fixed monic polynomial supplied by its low coefficients. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen BSV2.Appendix.Gen.Emit RAM
open BSV2.Appendix.Product.Machine BSV2.Appendix.Product.Monic
noncomputable section

structure Job (b : ℕ) where
  U : ℕ
  F : Polynomial (ZMod b)
  mem : Mem
  monic : F.Monic
  pos : 0 < F.natDegree
  lt : F.natDegree < U
  input : Machine.Raw mem 0 (Poly.vector U F)

def domain (b : ℕ) : BSV2.Appendix.Gen.Emit.Frame (Job b) where
  control := ⟨fun j => j.U+2,fun _ => by omega⟩
  words := ⟨fun j => j.U+2,fun _ => by omega⟩
  le _ := le_rfl
  mem j := j.mem
  regs j := RAM.frame 0 [j.U,j.F.natDegree]

def domain_live (b : ℕ) : Live origin (domain b) Job.U := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  exact ⟨(fun i => if i=0 then 0 else i+1),fun j i => by cases i <;> rfl⟩

theorem domain_input {b : ℕ} (j : Job b) :
    Machine.Raw j.mem 0 (forward j.F j.F.natDegree) := by
  intro i
  exact j.input ⟨i.val,i.isLt.trans j.lt⟩

end
end BSV2.Appendix.Product.Tape.Fixed

