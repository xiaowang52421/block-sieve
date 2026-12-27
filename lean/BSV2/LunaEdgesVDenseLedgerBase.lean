import BSV2.AppendixGridHeaders
import BSV2.AppendixGridPrepare

/-! A full-grid ledger built from the physical matching rows. -/
namespace BSV2.Appendix.Gen.Emit.Grid.DenseLedger
open RAM RAM.Expr
variable {G B h F N : ℕ} {m s : Mem}

def gateAt (h G F : ℕ) := h+Clock.extent G F+F
def maskAt (h G F : ℕ) := gateAt h G F+G
def ledgerAt (h G F N : ℕ) := maskAt h G F+N
def capacity (G F N : ℕ) := Clock.extent G F+F+G+N+reserved N

theorem capacity_eq (G F N : ℕ) :
    capacity G F N = 4*G+3*(G*F)+F+10*N+6 := by
  unfold capacity Clock.extent reserved
  omega

theorem capacity_end (h G F N : ℕ) : ledgerAt h G F N+reserved N = h+capacity G F N := by
  unfold ledgerAt maskAt gateAt capacity
  omega

def regs (s : Mem) (G r a F h N : ℕ) := frame s [G,r,a,F,h,N]

def gateE := op .add
  (op .add (reg 4) (op .add (op .mul (lit 3) (reg 0))
    (op .mul (lit 3) (op .mul (reg 0) (reg 3))))) (reg 3)
def maskE := op .add gateE (reg 0)
def ledgerE := op .add maskE (reg 5)

def ones : Cmd := stream 0 1 (lit 1)

theorem ones_ok (s m : Mem) (ha : a+N ≤ B) (hb : 1 ≤ B) :
    ∃ w, Cmd.Runs m (frame s [a,N]) B (3+8*N) w ones ∧
      Keeps a N m w ∧ ArrayAt w a N (fun _ => 1) := by
  obtain ⟨w,hw,hk,he⟩ := stream_data (s:=frame s [a,N]) (i:=0) (j:=1)
    ha rfl rfl (fun _ => 1) (fun _ _ w _ _ => lit_ok w _ hb)
  exact ⟨w,hw.mono (by omega),hk,he⟩

theorem gate_ok (g : Mem) {r a : ℕ}
    (hh : h+capacity G F N ≤ B) :
    Runs m (regs g G r a F h N) B 13 (gateAt h G F) gateE := by
  let u := regs g G r a F h N
  have hb : 3 ≤ B := by unfold capacity reserved at hh; omega
  have h₀ := slot_ok m 0 (s:=u) (x:=G) rfl (show G≤B by
    unfold capacity Clock.extent reserved at hh; omega)
  have h₃ := slot_ok m 3 (s:=u) (x:=F) rfl (show F≤B by
    unfold capacity reserved at hh; omega)
  have h₄ := slot_ok m 4 (s:=u) (x:=h) rfl (show h≤B by unfold capacity at hh; omega)
  have hGF := mul_ok h₀ h₃ (show G*F≤B by
    unfold capacity Clock.extent at hh; omega)
  have hA := mul_ok (lit_ok m u hb) h₀ (show 3*G≤B by
    unfold capacity Clock.extent at hh; omega)
  have hC := mul_ok (lit_ok m u hb) hGF (show 3*(G*F)≤B by
    unfold capacity Clock.extent at hh; omega)
  have hD := add_ok hA hC (show 3*G+3*(G*F)≤B by
    unfold capacity Clock.extent at hh; omega)
  have hE := add_ok h₄ hD (show h+(3*G+3*(G*F))≤B by
    unfold capacity Clock.extent at hh; omega)
  exact add_ok hE h₃ (show h+(3*G+3*(G*F))+F≤B by
    unfold capacity Clock.extent at hh; omega)

theorem mask_ok (g : Mem) {r a : ℕ}
    (hh : h+capacity G F N ≤ B) :
    Runs m (regs g G r a F h N) B 15 (maskAt h G F) maskE := by
  have hG := slot_ok m 0 (s:=regs g G r a F h N) (x:=G) rfl (show G≤B by
    unfold capacity Clock.extent at hh; omega)
  exact add_ok (gate_ok g hh) hG (show gateAt h G F+G≤B by
    unfold gateAt capacity at *; omega)

theorem ledger_ok (g : Mem) {r a : ℕ}
    (hh : h+capacity G F N ≤ B) :
    Runs m (regs g G r a F h N) B 17 (ledgerAt h G F N) ledgerE := by
  have hN := slot_ok m 5 (s:=regs g G r a F h N) (x:=N) rfl (show N≤B by
    unfold capacity at hh; omega)
  exact add_ok (mask_ok g hh) hN (show maskAt h G F+N≤B by
    unfold maskAt gateAt capacity at *; omega)

end BSV2.Appendix.Gen.Emit.Grid.DenseLedger

