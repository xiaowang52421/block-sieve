import BSV2.RAMVanderPlan

/-! Contiguous coefficient rows and constant-time access for all tags and both orientations. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine Coding.Chirp
variable {b L M u k s : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E] (B : PowerVec (ZMod b) E u) (t : E)

def StoredAt {n : ℕ} (w : Mem) (a N : ℕ) (W : Fin n → ℕ → ZMod b) :=
  ∀ (r : Fin n) (i : ℕ), i<N → w (a+(r.val*N+i))=(W r i).val

def length (u s : ℕ) := u*(u*u)*(2*s)

def bank (s a : ℕ) (w : Mem) :=
  StoredAt w a (2*s) (headCoeff B t) ∧
  StoredAt w (a+length u s) (2*s) (bodyCoeff B t) ∧
  StoredAt w (a+length u s+length u s) (2*s) (endCoeff B t)

def edge (u s a : ℕ) := a+length u s+length u s+length u s

variable {X : Type} {Γ : Frame X} {P : X → Plan b} {cut base : X → ℕ}

theorem fast_read [NeZero b] (W : ∀ x, Fin (P x).tags → ℕ → ZMod b)
    (ha : Frozen Γ base) (ht : Frozen Γ (fun x => (P x).width))
    (before : ∀ x, base x + (P x).tags*(P x).width≤cut x)
    (h : ∀ x, StoredAt (Γ.mem x) (base x) (P x).width (W x)) : Lookup Γ P cut W := by
  intro Y Δ f v H r i cr ci hi
  refine ((ha v).add ((cr.mul (ht v)).add ci)).read ?_
    ((Bound.const b).mono fun _ => (ZMod.val_lt _).le)
  intro y
  exact (H y _ ((Nat.add_lt_add_left (linear_lt (r y).isLt (hi y)) _).trans_le
    (before _))).trans (h _ _ _ (hi y))

end BSV2.RAM.Hankel
