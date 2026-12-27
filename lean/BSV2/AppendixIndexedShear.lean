import BSV2.AppendixTwinLayout

/-! An odd width is handled by dropping the high digit on inputs and
setting it on outputs. The original shear table is kept unchanged. -/
namespace BSV2.Appendix.Gen.Emit
open RAM.Tape Tensor
variable {X K : Type} {Γ : Frame X} {q : ℕ} {r : K ≃ Fin q} {t k : X → ℕ}

def consBit (j : ℕ) : Fin 2 × BoolGrid j ≃ BoolGrid (j+1) :=
  Fin.consEquiv (fun _ => Fin 2)

theorem Layout.cons :
    Layout Γ (fun x => prodCode (Equiv.refl (Fin 2)) (cubeCode (k x)))
      (fun x => cubeCode (k x+1)) (fun x => consBit (k x)) := by
  apply Layout.numeric
  intro x i
  change _ = (wordCode (Equiv.refl _) (k x) (Fin.tail (consBit (k x) i))).val +
    2^k x * (consBit (k x) i 0).val
  have he : consBit (k x) i = Fin.cons (α:=fun _ => Fin 2) i.1 i.2 := rfl
  rw [he,Fin.tail_cons,Fin.cons_zero]
  rfl

theorem Indexed.clipDigit {P : ∀ x, ShearTable K (k x+1)}
    (h : Indexed Γ r (fun x => cubeCode (k x+1)) (fun x => cubeCode (k x+1)) P)
    (hn : Quick Γ (fun x => 2^k x)) :
    Indexed Γ r (fun x => cubeCode (k x)) (fun x => cubeCode (k x))
      (fun x => Gen.clipDigit (P x)) := by
  have h1 : Wire Γ (fun x => cubeCode (k x+1)) (fun x => cubeCode (k x))
      (fun x i => ((consBit (k x)).symm i).2) :=
    fun _ _ _ p _ hi => Coded.snd (Layout.cons.inv p hi) (hn.scope p)
  have h2 : Wire Γ (fun x => cubeCode (k x)) (fun x => cubeCode (k x+1))
      (fun x i => consBit (k x) (1,i)) := by
    intro Y Δ f p i hi
    have hc : Coded Δ (fun _ => Equiv.refl (Fin 2)) (fun _ => 1) := Quick.const 1
    exact Layout.cons.fwd p (hc.pair hi (hn.scope p))
  exact (h.input hn h1).post hn h2

namespace Indexed
variable {P : ∀ x, ShearTable K (t x)}

theorem widthEq (h : Indexed Γ r (fun x => cubeCode (t x)) (fun x => cubeCode (t x)) P)
    (he : ∀ x, t x=k x) :
    Indexed Γ r (fun x => cubeCode (k x)) (fun x => cubeCode (k x))
      (fun x => extractWidth (.inl (he x)) (P x)) := by
  have e : t=k := funext he
  subst k
  exact h.congr (fun _ => by simp [extractWidth])

theorem widthOdd (h : Indexed Γ r (fun x => cubeCode (t x)) (fun x => cubeCode (t x)) P)
    (he : ∀ x, t x=k x+1) (hn : Quick Γ (fun x => 2^k x)) :
    Indexed Γ r (fun x => cubeCode (k x)) (fun x => cubeCode (k x))
      (fun x => extractWidth (.inr (he x)) (P x)) := by
  have e : t=fun x => k x+1 := funext he
  subst t
  exact (h.clipDigit hn).congr (fun _ => by simp [extractWidth])

theorem extract (h : Indexed Γ r (fun x => cubeCode (t x)) (fun x => cubeCode (t x)) P)
    (he : ∀ x, t x=k x ∨ t x=k x+1) (ht : Quick Γ t) (hk : Quick Γ k)
    (hn : Quick Γ (fun x => 2^k x)) :
    Indexed Γ r (fun x => cubeCode (k x)) (fun x => cubeCode (k x))
      (fun x => extractWidth (he x) (P x)) := by
  apply Indexed.cases (ht.equal hk)
  · exact fun p e => (h.scope p).widthEq e
  · exact fun p e => (h.scope p).widthOdd (fun y => (he _).resolve_left (e y)) (hn.scope p)

end Indexed

variable {R : Type} [CommRing R] {A : Engine R}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {J : X → Job A}
  {i : X → ℕ}


theorem Parameters.shear (h : Parameters Γ J) (hs : ∀ x, Complete (J x) (Γ.mem x)) :
    Indexed Γ A.coding (fun x => cubeCode (J x).k) (fun x => cubeCode (J x).k)
      (fun x => shearTable A.paired (J x).template (J x).valid.1 (J x).valid.2.1 (J x).k) := by
  have ht := (h.kSmall.add (.const 1)).div (.const 2)
  have hw := h.halfWords (i:=fun x => ((J x).k+1)/2) (fun _ => le_rfl)
  have hp := h.recipe hs A.paired twinCode (.refl Γ) ht (fun _ => le_rfl)
  exact (hp.interleave ht hw).extract (fun _ => by omega)
    (ht.num.add ht.num) h.k.num h.scale.num

end BSV2.Appendix.Gen.Emit
