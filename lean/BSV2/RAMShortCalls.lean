import BSV2.RAMShortArgs

/-! The three transform calls and the complete child interface. -/
namespace BSV2.RAM.Short
open Expr BSV2.Dyadic DFT
variable {J : Job} {D z P B : ℕ}

def forwardArgs (i a : ℕ) := [reg 5,reg 9,reg i,reg 11,reg 10,reg 14,reg a]
def inverseArgs := [reg 5,op .mul (lit 2) (reg 9),reg 1,reg 11,reg 10,reg 17,reg 9,reg 6,reg 7]
def sliceE (i : ℕ) := op .add (reg i) (op .mul (reg 0) (reg 8))
def childArgs := [reg 12,reg 13,reg 9,reg 8,sliceE 3,sliceE 4,
  op .add (reg 2) (op .mul (reg 0) (op .mul (lit 2) (reg 8))),reg 5]

theorem forwardArgs_ok (s m : Mem) (h : Valid J (D+1) P B)
    {i a d x : ℕ} (hd : J.outerRegs s i=d) (hx : J.outerRegs s a=x)
    (hm : d ≤ B) (hn : x ≤ B) :
    Args m (J.outerRegs s) B 14 [J.j,J.T,d,J.X,modulus J.X,J.K,x] (forwardArgs i a) := by
  obtain ⟨hX,_,_,hK,_,_,_,_,ht⟩ := h.entries
  exact .cons (slot_ok _ 5 rfl h.outer.1) (.cons (slot_ok _ 9 rfl ht) (.cons (slot_ok _ i hd hm)
    (.cons (slot_ok _ 11 rfl hX) (.cons (slot_ok _ 10 rfl h.arithmetic.base)
      (.cons (slot_ok _ 14 rfl hK) (.cons (slot_ok _ a hx hn) .nil))))))

theorem inverseArgs_ok (s m : Mem) (h : Valid J (D+1) P B) :
    Args m (J.outerRegs s) B 20 [J.j,2*J.T,J.r,J.X,modulus J.X,J.u,J.T,J.N,J.L] inverseArgs := by
  obtain ⟨hX,_,_,_,_,_,hu,_,ht⟩ := h.entries
  obtain ⟨hj,hn,hl,_⟩ := h.outer
  have he := h.reaches
  have hh := J.buffer.2.2.2
  have T := slot_ok m 9 (s:=J.outerRegs s) (x:=J.T) rfl ht
  exact .cons (slot_ok _ 5 rfl hj) (.cons (mul_ok (lit_ok _ _ h.two) T (by omega))
    (.cons (slot_ok _ 1 rfl (by omega : J.r ≤ B)) (.cons (slot_ok _ 11 rfl hX)
      (.cons (slot_ok _ 10 rfl h.arithmetic.base) (.cons (slot_ok _ 17 rfl hu) (.cons T
        (.cons (slot_ok _ 6 rfl hn) (.cons (slot_ok _ 7 rfl hl) .nil))))))))

theorem childArgs_ok (s m : Mem) (h : Valid J (D+1) P B) (hz : z < J.N) :
    Args m (push (J.outerRegs s) z) B 30 [J.X,J.h,J.e,J.L,J.l₁+z*J.L,J.l₂+z*J.L,
      J.r+z*(2*J.L),J.last] childArgs := by
  let v := push (J.outerRegs s) z
  obtain ⟨hX,hh,_⟩ := h.entries
  obtain ⟨_,hn,hl,he⟩ := h.outer
  have hc := h.reaches
  have h₀ := J.buffer
  have h₁ := J.pitches
  obtain ⟨h₂,h₃⟩ := Job.row_le hz h.length
  have Z := slot_ok m 0 (s:=v) (x:=z) rfl (hz.le.trans hn)
  have L := slot_ok m 8 (s:=v) (x:=J.L) rfl hl
  have G := mul_ok Z L (by omega)
  have W := mul_ok Z (mul_ok (lit_ok _ _ h.two) L (by omega)) (by omega)
  have A := slot_ok m 3 (s:=v) (x:=J.l₁) rfl (by omega : J.l₁ ≤ B)
  have C := slot_ok m 4 (s:=v) (x:=J.l₂) rfl (by omega : J.l₂ ≤ B)
  have R := slot_ok m 2 (s:=v) (x:=J.r) rfl (by omega : J.r ≤ B)
  exact .cons (slot_ok _ 12 rfl hX) (.cons (slot_ok _ 13 rfl hh) (.cons (slot_ok _ 9 rfl he)
    (.cons L (.cons (add_ok A G (by omega)) (.cons (add_ok C G (by omega))
      (.cons (add_ok R W (by omega)) (.cons (slot_ok _ 5 rfl hc) .nil)))))))

end BSV2.RAM.Short
