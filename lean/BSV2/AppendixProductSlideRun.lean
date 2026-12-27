import BSV2.AppendixProductSlide

/-! Checked gap insertion and removal on contiguous planes. -/
namespace BSV2.Appendix.Product.Machine.Freq
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}
open Monic
variable {P : Polynomial (ZMod b)}
variable {D : Fin U → ZMod b}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {W : PowerVec (ZMod b) E U}
variable {R : Type} [CommRing R]
variable {A D₁ : Plane Q U → V b L} {T : Plane (2*Q) U → V b L}
variable {Y₁ : Plane (2*(2*Q)) U → V b L}


def insertTime (Q U : ℕ) := 9+(2*U*Q)*32
def extractTime (Q U : ℕ) := 7+(Q*U)*21

theorem insert_ok [NeZero b] (s : Mem) (hs : Space b L B) (hu : 0<U) (hq : 0<Q)
    (hp : p+Q*U≤h) (hh : h+2*U*Q≤B) (hx : Sheet m p A) :
    ∃ v, Cmd.Runs m (slideRegs s L Q U p h) B (insertTime Q U) v insertCode ∧
      Keeps h (2*U*Q) m v ∧ Vector v h (deposit Kronecker.flat A) := by
  let g := slideRegs s L Q U p h
  let f := push g (2*U*Q)
  have hu' := Nat.le_mul_of_pos_right (2*U) hq
  have hq' := Nat.le_mul_of_pos_left Q (show 0<2*U by omega)
  have h₁ := slot_ok m 1 (s:=g) (x:=Q) rfl (show Q≤B by omega)
  have h₂ := slot_ok m 2 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hm := mul_ok (mul_ok (lit_ok m g (show 2≤B by omega)) h₂ (by omega)) h₁ (by omega)
  have step (i : Fin (2*U*Q)) (v : Mem) (hv : Keeps h (2*U*Q) m v) :
      Gets v (push f i.val) B 25 (deposit Kronecker.flat A i) insertWord := by
    let z := push f i.val
    have h₀ := slot_ok v 0 (s:=z) (x:=i.val) rfl (show i.val≤B by omega)
    have h₄ := slot_ok v 4 (s:=z) (x:=U) rfl (show U≤B by omega)
    have h₅ := slot_ok v 5 (s:=z) (x:=p) rfl (show p≤B by omega)
    have hd := mul_ok (lit_ok v z (show 2≤B by omega)) h₄ (by omega)
    have hr := mod_ok h₀ hd (by omega)
    have ht := lt_ok hr h₄ (by omega)
    rw [deposit_eq A i hu]
    split
    next he =>
      rw [ite_eq_left he] at ht
      let j : Plane Q U :=
        (⟨i.val/(2*U),(Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by rw [Nat.mul_comm Q];exact i.isLt)⟩,⟨i.val%(2*U),he⟩)
      have hl := (hx.transfer hv (Or.inl hp)).access hs (by omega) h₅ j
        (div_ok h₀ hd (by omega)) h₄ hr
      exact (Gets.yes ht one_ne_zero hl (zeroE 2)).mono (by omega)
    next he =>
      rw [ite_eq_right he] at ht
      exact (Gets.no ht _ (zeroE_ok hs (s:=z) (k:=2) rfl v)).mono (by omega)
  obtain ⟨v,hr,hk,hy⟩ := vector_ok (s:=f) (d:=5) (n:=0) hh rfl rfl step
  exact ⟨v,(Cmd.save_ok hm hr).mono (by unfold insertTime;omega),hk,hy⟩

theorem extract_ok (s : Mem) (hs : Space b L B) (hu : 0<U) (hq : 0<Q)
    (hp : p+2*U*Q≤h) (hh : h+Q*U≤B) {x : Fin (2*U*Q) → V b L} (hx : Vector m p x) :
    ∃ v, Cmd.Runs m (slideRegs s L Q U p h) B (extractTime Q U) v extractCode ∧
      Keeps h (Q*U) m v ∧ Sheet v h (fun i : Plane Q U => x (Kronecker.flat i)) := by
  let g := slideRegs s L Q U p h
  let f := push g (Q*U)
  have hu' := Nat.le_mul_of_pos_right (2*U) hq
  have hq' := Nat.le_mul_of_pos_left Q (show 0<2*U by omega)
  have h₁ := slot_ok m 1 (s:=g) (x:=Q) rfl (show Q≤B by omega)
  have h₂ := slot_ok m 2 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hm := mul_ok h₁ h₂ (by omega)
  have step (i : Fin (Q*U)) (v : Mem) (hv : Keeps h (Q*U) m v) :
      Gets v (push f i.val) B 14
        (linear (fun j : Plane Q U => x (Kronecker.flat j)) i) extractWord := by
    let z := push f i.val
    let j : Plane Q U := finProdFinEquiv.symm i
    have h₀ := slot_ok v 0 (s:=z) (x:=i.val) rfl (show i.val≤B by omega)
    have h₄ := slot_ok v 4 (s:=z) (x:=U) rfl (show U≤B by omega)
    have h₅ := slot_ok v 5 (s:=z) (x:=p) rfl (show p≤B by omega)
    have hd := mul_ok (lit_ok v z (show 2≤B by omega)) h₄ (by omega)
    have hr := mod_ok h₀ h₄ hu
    have hi := (Kronecker.flat j).isLt
    change i.val%U+2*U*(i.val/U)<2*U*Q at hi
    have he := add_ok hr (mul_ok hd (div_ok h₀ h₄ hu) (by omega)) (by omega)
    exact (hx.transfer hv (Or.inl hp)).access hs (by omega) h₅ (Kronecker.flat j) he
  obtain ⟨v,hr,hk,hy⟩ := vector_ok (s:=f) (d:=5) (n:=0) hh rfl rfl step
  exact ⟨v,(Cmd.save_ok hm hr).mono (by unfold extractTime;omega),hk,Sheet.unflatten hy⟩

end BSV2.Appendix.Product.Machine.Freq
