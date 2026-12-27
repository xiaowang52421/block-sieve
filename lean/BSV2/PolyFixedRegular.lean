import BSV2.PolyFixedPrepare
import BSV2.PolyFixedRead
import BSV2.LunaReachFixedJointSemantics

/-! Read quotient and remainder from the two physical tables. Only the length, the degree, and the memory image enter the circuit decoder. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

def firstMap (b u : ℕ) (m : Mem) := linear b u m (startAddr u)
def secondMap (b u : ℕ) (m : Mem) := linear b u m (secondAddr u)
def paired (b u d : ℕ) (m : Mem) := jointForm d (firstMap b u m) (secondMap b u m)
def reduction (b u d : ℕ) (m : Mem) := modForm d (firstMap b u m) (secondMap b u m)
def jointLimit (u : ℕ) := 2*gateLimit u+gateLimit u+u
def reduceLimit (u : ℕ) := gateLimit u+gateLimit u+u

variable {u : ℕ} {F : Polynomial (ZMod b)} {z : ZMod b} {m : Mem} [Nontrivial (ZMod b)]

theorem Prepared.pair (h : Prepared l z u F m) (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (hF : F.Monic) (hp : 0<F.natDegree) (hd : F.natDegree<u) :
    paired b u F.natDegree m = (fun x => Sum.elim (Poly.quotient F x) (Poly.remainder F x)) ∧
      Feasible (paired b u F.natDegree m) (jointLimit u) := by
  refine ⟨?_,jointForm_cost F.natDegree (h.1.feasible hl hz) (h.2.feasible hl hz)⟩
  unfold paired firstMap secondMap
  rw [h.1.compute hl hz,h.2.compute hl hz]
  exact jointForm_actual hF hp hd

theorem Prepared.modulo (h : Prepared l z u F m) (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (hF : F.Monic) (hp : 0<F.natDegree) (hd : F.natDegree<u) :
    reduction b u F.natDegree m = Poly.remainder F ∧
      Feasible (reduction b u F.natDegree m) (reduceLimit u) := by
  refine ⟨?_,modForm_cost F.natDegree (h.1.feasible hl hz) (h.2.feasible hl hz)⟩
  unfold reduction firstMap secondMap
  rw [h.1.compute hl hz,h.2.compute hl hz]
  exact modForm_actual hF hp hd

theorem regular (hl : l=2 ∨ l=3) (z : ZMod b) :
    ∃ (q : Cmd) (a : ℕ), ∀ (u : ℕ) (F : Polynomial (ZMod b)) (m : Mem),
      F.Monic → 0<F.natDegree → F.natDegree<u → Machine.Raw m 0 (Poly.vector u F) →
      ∃ w, Cmd.Runs m (RAM.frame 0 [u,F.natDegree]) ((u+2)^a) ((u+2)^a) w q ∧
        Keeps u (scratch u) m w ∧ Prepared l z u F w := by
  obtain ⟨q,a,hq⟩ := (prepare hl z).uniform
  refine ⟨q,a,fun u F m hF hp hd hv => ?_⟩
  obtain ⟨w,hr,hk⟩ := hq ⟨u,F,m,hF,hp,hd,hv⟩
  rw [Nat.one_mul] at hr
  exact ⟨w,hr,hk⟩

end BSV2.Appendix.Product.Tape.Fixed
