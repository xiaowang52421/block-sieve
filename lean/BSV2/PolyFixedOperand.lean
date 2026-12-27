import BSV2.PolyFixedBuild
import BSV2.PolyFixedRead

/-! A single fixed command takes the length in a register and the constant operand in memory. It preserves all other words outside the result interval. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

structure Operand (b : ℕ) where
  U : ℕ
  v : Fin U → ZMod b
  mem : Mem
  input : Machine.Raw mem 0 v

def operandFrame (b : ℕ) : Gen.Emit.Frame (Operand b) :=
  {origin.pull Operand.U with mem := Operand.mem}

def operandLive (b : ℕ) : Live origin (operandFrame b) Operand.U :=
  ⟨fun _ => rfl,fun _ => rfl,(origin.restrict (Operand.U (b:=b))).slots⟩

theorem generate_operand (hl : l=2 ∨ l=3) (z : ZMod b) :
    ∃ (q : Cmd) (d : ℕ), ∀ (u : ℕ) (v : Fin u → ZMod b) (m : Mem),
      Machine.Raw m 0 v → ∃ w, Cmd.Runs m (push 0 u) ((u+2)^d) ((u+2)^d) w q ∧
        Keeps u (room u) m w ∧ Recorded l z w u u v := by
  have h := operandLive b
  have ht := build (v:=Operand.v) hl z h (frozen_U h) (live_brief h).short
    (.const 0) Operand.input (fun x => (Nat.zero_add x.U).le)
  obtain ⟨q,d,hq⟩ := ht.uniform
  refine ⟨q,d,fun u v m hv => ?_⟩
  obtain ⟨w,hr,hk⟩ := hq ⟨u,v,m,hv⟩
  rw [Nat.one_mul] at hr
  exact ⟨w,hr,hk⟩

def GeneratedLinear (b : ℕ) : Prop :=
  ∃ (q : Cmd) (d : ℕ), ∀ (u : ℕ) (v : Fin u → ZMod b) (m : Mem),
    Machine.Raw m 0 v → ∃ w, Cmd.Runs m (push 0 u) ((u+2)^d) ((u+2)^d) w q ∧
      Keeps u (room u) m w ∧ linear b u w u = linearProduct u v ∧
      Feasible (linear b u w u) (gateLimit u)

theorem generate_linear [Nontrivial (ZMod b)] (hl : l=2 ∨ l=3)
    {z : ZMod b} (hz : z*(l:ZMod b)=1) : GeneratedLinear b := by
  obtain ⟨q,d,hq⟩ := generate_operand hl z
  refine ⟨q,d,fun u v m hv => ?_⟩
  obtain ⟨w,hr,hk,hw⟩ := hq u v m hv
  exact ⟨w,hr,hk,hw.compute hl hz,hw.feasible hl hz⟩

end BSV2.Appendix.Product.Tape.Fixed
