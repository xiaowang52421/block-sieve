import BSV2.RecoverRegisters
import BSV2.RAMPrefixRates

/-! Bridge the actual register file of the preprocessing program to the
fixed layout of the correction program. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Preparation (fullRegs)
variable {n b S B t : ℕ} {m u : Mem} {c : Cmd}

def boardArgs := [reg 10,reg 7,reg 9,save (reg 9) computeEll,reg 8,thresholdE,
    firstE,lastE,reg 4,reg 2,reg 0,lit 0] ++ (List.range 14).map blockE

def loading (n : ℕ) := 334+8*ell n

theorem Space.board_call (z : Space n b S B) (s : Mem)
    (hc : Cmd.Runs m (board (fullRegs s (scratch n) n S) n S) B t u c) :
    Cmd.Runs m (fullRegs s (scratch n) n S) B (loading n+t) u (.call boardArgs c) := by
  let f := fullRegs s (scratch n) n S
  have hh := z.toScale.limits
  have hs := z.upper
  have hm := Nat.sqrt_le_self n
  have hr := before_high n
  have hg := before_blocks n
  have ho := z.addr (by decide : 0≤14)
  have N := slot_ok m 10 (s:=f) (x:=n) rfl (by omega : n≤B)
  have M := slot_ok m 7 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have L := slot_ok m 9 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have E := save_ok L (ell_ok m f z.labels.posN z.toScale.tables.words)
  have Y := slot_ok m 8 (s:=f) (x:=S) rfl (by omega : S≤B)
  have D := slot_ok m 4 (s:=f) (x:=low n) rfl (by omega : low n≤B)
  have P := slot_ok m 2 (s:=f) (x:=high n) rfl (by omega : high n≤B)
  have X := slot_ok m 0 (s:=f) (x:=n-width n S) rfl (by omega : n-width n S≤B)
  have Z := lit_ok m f (Nat.zero_le B)
  obtain ⟨A,C,T⟩ := z.parameters m s
  have V := z.blocks m s (List.range 14) (by decide)
  have R := Cmd.call_ok (.cons N (.cons M (.cons L (.cons E (.cons Y (.cons T
    (.cons A (.cons C (.cons D (.cons P (.cons X (.cons Z V)))))))))))) hc
  exact R.mono (by unfold loading; simp only [List.length_range]; omega)

end BSV2.RAM.Recovery
