import BSV2.RAMShortSpace

/-! Argument preparation. No loop length, child width or workspace
address is supplied by a table depending on the input size. -/
namespace BSV2.RAM.Short
open Expr BSV2.Dyadic DFT
variable {J : Job} {D z P B : ℕ}

def qE := op .min (reg 1) (reg 2)
def jE := op .add qE (lit 1)
def eE := op .sub (reg 2) qE
def dimensions := [jE,op .shl (lit 1) jE,op .shl (lit 1) eE,eE,op .mul (lit 2) (reg 3),modWord 0]

def offsetE := op .mul (reg 0) (reg 4)
def slabE := op .add (reg 4) offsetE
def pE := op .add (reg 13) slabE
def rE := op .add pE slabE
def layout := [pE,rE,op .add (reg 13) offsetE,op .add pE offsetE,
  op .add rE (op .mul (lit 2) slabE)]

theorem dimensions_ok (s m : Mem) (h : Valid J D P B) :
    Args m (J.regs s) B 44 [J.j,J.N,J.L,J.e,J.T,modulus J.X] dimensions := by
  obtain ⟨_,hh,hk,hK,_,_,_,_,ht⟩ := h.entries
  obtain ⟨hj,hn,hl,_⟩ := h.outer
  have H := slot_ok m 1 (s:=J.regs s) (x:=J.h) rfl hh
  have K := slot_ok m 2 (s:=J.regs s) (x:=J.k) rfl hk
  have W := slot_ok m 3 (s:=J.regs s) (x:=J.K) rfl hK
  have Q : Runs m (J.regs s) B 4 J.q qE := op_ok .min H K ((min_le_left ..).trans hh)
  have E := sub_ok K Q
  have U := add_ok Q (lit_ok _ _ (le_trans (by decide : 1 ≤ 2) h.two)) hj
  have N : Runs m (J.regs s) B 8 J.N (op .shl (lit 1) jE) := by
    rw [J.order] at hn ⊢
    exact exp_ok U hn
  exact .cons U (.cons N (.cons (exp_ok E hl) (.cons E (.cons (mul_ok (lit_ok _ _ h.two) W ht)
    (.cons (modWord_ok _ h.toFit rfl) .nil)))))

theorem layout_ok (s m : Mem) (h : Valid J (D+1) P B) :
    Args m (J.innerRegs s) B 62 [J.p,J.r,J.l₁,J.l₂,J.last] layout := by
  let v := J.innerRegs s
  have he := h.reaches
  have h₀ := J.buffer
  have h₁ := J.pitches
  have hs : J.slab = J.T+J.j*J.T := rfl
  have hp : J.p = J.w+J.slab := rfl
  have hr : J.r = J.p+J.slab := rfl
  have U := slot_ok m 0 (s:=v) (x:=J.j) rfl h.outer.1
  have T := slot_ok m 4 (s:=v) (x:=J.T) rfl (by omega : J.T ≤ B)
  have W := slot_ok m 13 (s:=v) (x:=J.w) rfl (by omega : J.w ≤ B)
  have O := mul_ok U T (by omega)
  have S : Runs m v B 5 J.slab slabE := add_ok T O (by omega)
  have A : Runs m v B 7 J.p pE := add_ok W S (by omega)
  have C : Runs m v B 13 J.r rE := add_ok A S (by omega)
  have G := mul_ok (lit_ok _ _ h.two) S (by omega)
  have Z := add_ok C G (by omega)
  rw [show J.r+2*J.slab=J.last by omega] at Z
  exact .cons A (.cons C (.cons (add_ok W O (by omega)) (.cons (add_ok A O (by omega))
    (.cons Z .nil))))

end BSV2.RAM.Short
