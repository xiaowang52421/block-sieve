import BSV2.AppendixGridLedger

/-! The same input frame is used by four exact setup passes.
Terminals of the prefix arrays feed the three-word replay header.
No live size, block count or runtime selector needs to be guessed. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

def prepareRegs (s : Mem) (h g G v o N : ℕ) := frame s [h,g,G,v,o,N]

def insideRegs (s : Mem) (h g G v o N a d : ℕ) :=
  push (push (prepareRegs s h g G v o N) a) d

def header : Cmd :=
  .seq (.store (reg 6) (reg 7))
    (.seq (.store (op .add (reg 6) (lit 1)) (Expr.load (op .add (reg 0) (reg 7))))
      (.store (op .add (reg 6) (lit 2))
        (Expr.load (op .add (op .add (reg 0) (op .add (reg 7) (lit 1))) (reg 7)))))

theorem header_ok (s : Mem) (ws : Workspace D m v c a d B)
    (ho : o+3 ≤ a) (h g : ℕ) :
    ∃ w, Cmd.Runs m (insideRegs s h g G v o (total I) a d) B 23 w header ∧
      Keeps o 3 m w ∧ w o=total I ∧ w (o+1)=D.V ∧ w (o+2)=D.M := by
  let u := insideRegs s h g G v o (total I) a d
  have ha := ws.middle
  have hd := ws.high
  have hs := ws.counts.ends
  have hv := D.size_le.trans ws.room
  have hm := D.blocks_le.trans hv
  let m₁ := RAM.write m o (total I)
  let m₂ := RAM.write m₁ (o+1) D.V
  let w := RAM.write m₂ (o+2) D.M
  have h₀ (z : Mem) := Expr.slot_ok z 0 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have h₆ (z : Mem) := Expr.slot_ok z 6 (s:=u) (x:=o) rfl (show o ≤ B by omega)
  have h₇ (z : Mem) := Expr.slot_ok z 7 (s:=u) (x:=total I) rfl ws.room
  have hv' : m₁ (d+total I) = D.V := by
    rw [show m₁=RAM.write m o (total I) from rfl,RAM.write,ite_eq_right (by omega),hs.1]
  have hm' : m₂ (d+(total I+1)+total I) = D.M := by
    unfold m₂ m₁
    rw [RAM.write,ite_eq_right (by omega),RAM.write,ite_eq_right (by omega),hs.2]
  have hh := add_ok (h₆ m₁) (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  have hi := add_ok (h₆ m₂) (lit_ok _ _ (show 2 ≤ B by omega)) (by omega)
  have hn := Expr.read_ok (add_ok (h₀ m₁) (h₇ m₁) (by omega)) hv' hv
  have hj := add_ok (h₇ m₂) (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  have he := Expr.read_ok (add_ok (add_ok (h₀ m₂) hj (by omega)) (h₇ m₂) (by omega)) hm' hm
  have run := Cmd.seq_ok (Cmd.store_ok (h₆ m) (h₇ m))
    (Cmd.seq_ok (Cmd.store_ok hh hn) (Cmd.store_ok hi he))
  refine ⟨w,run,fun i h => ?_,?_,?_,?_⟩
  · unfold w m₂ m₁
    rw [RAM.write,ite_eq_right (by omega),RAM.write,ite_eq_right (by omega),
      RAM.write,ite_eq_right (by omega)]
  · simp [w,m₂,m₁,RAM.write]
  · simp [w,m₂,RAM.write]
  · simp [w,RAM.write]

end BSV2.Appendix.Gen.Emit.Grid
