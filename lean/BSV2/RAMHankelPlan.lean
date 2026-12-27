import BSV2.RAMDotRun
import BSV2.AppendixProductVectors

/-! A batch of Hankel products with shared sampling weights. Indices specify input, output and tag routing. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

abbrev Data (b L Q U : ℕ) := Fin Q → Fin U → V b L

structure Plan (b : ℕ) where
  inputs : ℕ
  outputs : ℕ
  tags : ℕ
  terms : ℕ
  span : ℕ
  count : ℕ
  valid : count ≤ span
  atInput : Fin tags → Fin count → Fin inputs
  atOutput : Fin outputs → Fin terms → Fin tags
  shift : Fin outputs → Fin span
  pre : Fin tags → ℕ → ZMod b
  core : Fin tags → ℕ → ZMod b
  post : Fin tags → ℕ → ZMod b

namespace Plan
variable (P : Plan b)

def width := 2*P.span

def size (M : ℕ) := P.tags*M

def first (D : Data b L P.inputs M) : Data b L (P.size M) P.width :=
  fun i j => if hj : j.val < P.count then
    fun l => P.pre i.divNat j.val * D (P.atInput i.divNat ⟨j,hj⟩) i.modNat l else 0

def second (L M : ℕ) : Data b L (P.size M) P.width :=
  fun i j _ => P.core i.divNat (P.width-1-j.val)

def address (j : Fin P.outputs) : Fin (2*P.width) :=
  ⟨P.width-1-(P.shift j).val,by have := (P.shift j).isLt; unfold width; omega⟩

def products (D : Data b L P.inputs M) : Data b L (P.size M) (2*P.width) :=
  fun i => linearProduct P.width (P.first D i) (P.second L M i)

def combine (Z : Data b L (P.size M) (2*P.width)) : Data b L P.outputs M :=
  fun j g => ∑ h : Fin P.terms, ((fun l => P.post (P.atOutput j h) (P.shift j).val *
    Z (digit (P.atOutput j h) g) (P.address j) l) : V b L)

def act (D : Data b L P.inputs M) := P.combine (P.products D)

end Plan

end BSV2.RAM.Hankel
