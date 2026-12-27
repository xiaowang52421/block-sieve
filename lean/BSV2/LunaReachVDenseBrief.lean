import BSV2.PolyFixedPrepare
import BSV2.GenLog

/-! Uniform short calculations for the fixed multiplier layout. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM.Gen BSV2.Appendix.Gen.Emit BSV2.ShortCost
variable {X : Type} {Γ : Scope X} {u t : X → ℕ}

def DenseValue (Γ : Scope X) (u : X → ℕ) : Prop := Calc Γ u ∧ Short Γ.toFrame u

namespace DenseValue

theorem const (n : ℕ) : DenseValue Γ (fun _ => n) := ⟨.const n,.const n⟩

theorem add (a : DenseValue Γ u) (b : DenseValue Γ t) :
    DenseValue Γ (fun x => u x+t x) := ⟨a.1.add b.1,a.2.add b.2⟩

theorem mul (a : DenseValue Γ u) (b : DenseValue Γ t) :
    DenseValue Γ (fun x => u x*t x) := ⟨a.1.mul b.1,a.2.mul b.2⟩

theorem pow (a : DenseValue Γ u) (n : ℕ) :
    DenseValue Γ (fun x => u x^n) := ⟨a.1.pow n,a.2.raised n⟩

theorem congr (a : DenseValue Γ u) {v : X → ℕ} (h : ∀ x, u x=v x) :
    DenseValue Γ v := ⟨a.1.congr h,a.2.congr h⟩

end DenseValue

theorem dense_bits_calc (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    Calc Γ (fun x => bits (u x)) := by
  have c : Calc Γ (fun x => Nat.clog 2 (u x+1)) :=
    (Calc.const 2).clog (fun _ => by decide) (cu.add (.const 1)) (su.add (.const 1))
  apply (c.add (cu.eq (.const 0))).congr
  intro x
  by_cases h : u x=0
  · simp [h, ShortCost.bits]
  · simp only [h,↓reduceIte,add_zero]
    exact (bits_clog (Nat.pos_of_ne_zero h)).symm

theorem dense_bits_short (su : Short Γ.toFrame u) :
    Short Γ.toFrame (fun x => bits (u x)) := by
  apply ((Bound.const 1).add su).mono
  intro x
  have h := Nat.log_le_self 2 (u x)
  dsimp only [ShortCost.bits]
  omega

theorem dense_bits (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => bits (u x)) :=
  ⟨dense_bits_calc cu su,dense_bits_short su⟩

theorem dense_width (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => width (u x)) := by
  have hb := dense_bits cu su
  have hu : DenseValue Γ u := ⟨cu,su⟩
  exact ((DenseValue.const 2).mul
    ((((DenseValue.const (2^32*1)).mul hu).mul (hb.pow 32)))).congr (fun _ => rfl)

theorem dense_depth (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => depth (u x)) := by
  have hb := dense_bits cu su
  exact (hb.mul (hb.add (.const 2))).congr (fun _ => rfl)

theorem dense_bytes (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => bytes (u x)) := by
  exact (((dense_depth cu su).add (.const 1)).mul (dense_width cu su)).congr
    (fun _ => rfl)

theorem dense_page (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => page (u x)) := by
  have hw := dense_width cu su
  have hd := dense_depth cu su
  exact ((DenseValue.const 2).add
    (((((DenseValue.const 3).mul hd).mul hw).mul (.const 6)).mul (.const 2))).add
    ((hw.mul (.const (2^32))).mul (.const 2))

theorem dense_room (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => room (u x)) :=
  ((dense_page cu su).add (dense_bytes cu su)).congr (fun _ => rfl)

theorem dense_scratch (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => scratch (u x)) := by
  have hr := dense_room cu su
  exact ((((DenseValue.const 2).mul ⟨cu,su⟩).add hr).add hr).congr (fun _ => rfl)

theorem dense_secondAddr (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => secondAddr (u x)) := by
  exact (((DenseValue.const 3).mul ⟨cu,su⟩).add (dense_room cu su)).congr
    (fun _ => rfl)

theorem dense_base (ct : Calc Γ t) (st : Short Γ.toFrame t)
    (cu : Calc Γ u) (su : Short Γ.toFrame u) :
    DenseValue Γ (fun x => base (t x) (u x)) := by
  have ha := (show DenseValue Γ t from ⟨ct,st⟩).add (dense_page cu su)
  exact (ha.add ((dense_depth cu su).mul (dense_width cu su))).congr (fun _ => rfl)

end BSV2.Appendix.Product.Tape.Fixed
