import BSV2.PolyFixedInverse

/-! Install both constant products. The second pass can read the original divisor and must preserve the earlier transform. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

noncomputable section

def Prepared (l : ℕ) (z : ZMod b) (u : ℕ) (F : Polynomial (ZMod b)) (m : Mem) :=
  Recorded l z m (startAddr u) u (Poly.part u (Poly.reciprocal F)) ∧
  Recorded l z m (secondAddr u) u (Poly.vector u F)

def scratch (u : ℕ) := 2*u+room u+room u

theorem second_eq (u : ℕ) : u+(2*u+room u)=secondAddr u := by
  rw [← Nat.add_assoc,end_eq,secondAddr]

theorem prepare [Nontrivial (ZMod b)] (hl : l=2 ∨ l=3) (z : ZMod b) :
    Task (domain b) (fun _ => 1) (fun j m =>
      Keeps j.U (scratch j.U) j.mem m ∧ Prepared l z j.U j.F m) := by
  refine (first_task hl z).chain ?_
  intro Y Δ f t hk
  have h := (domain_live b).trans t
  have ha : Frozen Δ (fun y => startAddr (f y).U) := (Frozen.const 3).mul (frozen_U h)
  have hs : Short Δ (fun y => startAddr (f y).U) :=
    (Bound.const 3).mul (live_brief h).short
  have hv (y : Y) : Machine.Raw (Δ.mem y) 0 (Poly.vector (f y).U (f y).F) :=
    (f y).input.transfer (hk y).1 (Or.inl (Nat.zero_add _).le)
  have he (u : ℕ) : 0+u ≤ startAddr u+room u := by
    rw [Nat.zero_add,← end_eq]
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have tr := build (v:=fun y => Poly.vector (f y).U (f y).F) hl z h
    (ha.add (frozen_room h)) (hs.add (brief_room h).short) (.const 0) hv
    (fun y => he (f y).U)
  refine tr.weaken ?_
  intro y m hm
  have hh : Keeps (secondAddr (f y).U) (room (f y).U) (Δ.mem y) m := hm.1
  rw [← second_eq] at hh
  have hr := (hk y).2.left hm.1 (Nat.le_refl _)
  exact ⟨(hk y).1.adjacent hh,hr,hm.2⟩

end

end BSV2.Appendix.Product.Tape.Fixed
