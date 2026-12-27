import BSV2.AppendixProductAcrossRun

/-! Address calculations for inserting the zero gaps and extracting
the active half of each Kronecker block. -/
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


theorem flat_iff (i : Fin (2*U*Q)) (j : Plane Q U) :
    Kronecker.flat j=i ↔ i.val/(2*U)=j.1.val ∧ i.val%(2*U)=j.2.val := by
  have hu : 0<2*U := by have := j.2.isLt;omega
  rw [Nat.div_mod_unique hu,Fin.ext_iff]
  exact ⟨fun h => ⟨h,by omega⟩,fun h => h.1⟩

theorem deposit_eq (x : Plane Q U → R) (i : Fin (2*U*Q)) (hu : 0<U) :
    deposit Kronecker.flat x i =
      if h : i.val%(2*U)<U then
        x (⟨i.val/(2*U),(Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by rw [Nat.mul_comm Q];exact i.isLt)⟩,⟨i.val%(2*U),h⟩)
      else 0 := by
  split
  next h =>
    let j : Plane Q U :=
      (⟨i.val/(2*U),(Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by rw [Nat.mul_comm Q];exact i.isLt)⟩,⟨i.val%(2*U),h⟩)
    have he (k : Plane Q U) : Kronecker.flat k=i ↔ k=j := by
      rw [flat_iff,Prod.ext_iff,Fin.ext_iff,Fin.ext_iff]
      exact ⟨fun v => ⟨v.1.symm,v.2.symm⟩,fun v => ⟨v.1.symm,v.2.symm⟩⟩
    simp [deposit,he,j]
  next h =>
    have he (k : Plane Q U) : Kronecker.flat k≠i := by
      rw [Ne,flat_iff]
      omega
    simp [deposit,he]

theorem Sheet.access (hx : Sheet m p A) (hs : Space b L B) (hp : p+Q*U≤B)
    (h₁ : Runs m s B t p e) (i : Plane Q U)
    (h₂ : Runs m s B u i.1.val f) (h₃ : Runs m s B q U g)
    {w : Expr} (h₄ : Runs m s B n i.2.val w) :
    Gets m s B (t+u+q+n+4) (A i)
      (.load (op .add (op .add e (op .mul f g)) w)) := by
  have he := row_end p U i.1.isLt
  have hi := mul_ok h₂ h₃ (by omega)
  have h := add_ok h₁ hi (by omega)
  exact ((hx i.1).access hs (by omega) h i.2 h₄).mono (by omega)

def slideRegs (s : Mem) (L Q U p h : ℕ) := frame s [L,Q,U,p,h]
def divisor := op .mul (lit 2) (reg 4)
def gapQuot := op .div (reg 0) divisor
def gapRem := op .mod (reg 0) divisor
def insertWord := branch (op .lt gapRem (reg 4))
    (.load (op .add (op .add (reg 5) (op .mul gapQuot (reg 4))) gapRem)) (zeroE 2)
def insertCode := Cmd.save (op .mul (op .mul (lit 2) (reg 2)) (reg 1)) (stream 5 0 insertWord)
def extractWord := indexE 5 (op .add (op .mod (reg 0) (reg 4))
  (op .mul divisor (op .div (reg 0) (reg 4))))
def extractCode := Cmd.save (op .mul (reg 1) (reg 2)) (stream 5 0 extractWord)

end BSV2.Appendix.Product.Machine.Freq
