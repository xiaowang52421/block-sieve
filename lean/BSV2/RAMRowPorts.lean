import BSV2.RAMRowCost
import BSV2.RAMKernelBound

/-! The hot loop has four additional registers. Load the three
dimensions from the actual design and compute the lane exponent once. -/
namespace BSV2.RAM.RowMem
open Wave Boundary Planes Cost
variable {n S b p d L B : ℕ} {P : Layout S}
open Expr
open Recovery (context block)
variable {m s w : Mem} {c : Cmd} {t : ℕ} {a : ℕ → ℕ}

def laneE (b : ℕ) := save (op .div (reg 2) (lit (8*slotBits b))) (floorE 0)
def loadPorts (b : ℕ) : List Expr :=
  [load (reg 20),load (op .add (reg 20) (lit 1)),load (op .add (reg 20) (lit 2)),laneE b]

def ports (n b : ℕ) (P : Layout S) := [P.e,P.N,P.r,laneExp b (H n)]
def regs (s : Mem) (a : ℕ → ℕ) (n b : ℕ) (P : Layout S) :=
  frame (AtResolution.context s (a n) n S) (ports n b P)

theorem addr {i : ℕ} (s : Mem) (a : ℕ → ℕ) (n b : ℕ) (P : Layout S) (hi : i<14) :
    regs s a n b P (i+16)=block n i :=
  by
    rw [regs,show i+16=i+12+(ports n b P).length from rfl,frame_get]
    change frame (AtResolution.done s (a n) n S) ((List.range 14).map (block n)) i = block n i
    rw [Recovery.frame_at _ _ (by simpa using hi),List.getElem_map,List.getElem_range]

theorem lane_ok (hb : 2 ≤ b) (hh : 8*slotBits b ≤ H n) (hn : H n ≤ n)
    (hB : 2*(n+2) ≤ B) (m : Mem) (hs : s 2=H n) :
    Runs m s B (8*laneExp b (H n)+28) (laneExp b (H n)) (laneE b) := by
  have hd := Nat.mul_pos (by decide : 0<8) (slot_pos hb)
  have h := div_ok (B:=B) (slot_ok m 2 hs (by omega)) (lit_ok _ _ (by omega)) hd
  have hx := Nat.div_pos hh hd
  have hu := Nat.div_le_self (H n) (8*slotBits b)
  have q := floor_ok m (s:=push s (H n/(8*slotBits b))) (i:=0) (x:=H n/(8*slotBits b)) rfl hx (by omega : _≤B)
  exact (save_ok h q).mono (by unfold laneExp; omega)

def loadTime (n : ℕ) := 8*ell n+42

theorem call_at [Fact p.Prime] {h : Seed.Ready p n (parameter n) S}
    (hb : 2 ≤ b) (hh : 8*slotBits b ≤ H n) (hB : (n+2)^50 ≤ B)
    (ht : Gen.Plan h d (block n 8) m)
    (hc : Cmd.Runs m (regs s a n b h.layout) B t w c) :
    Cmd.Runs m (AtResolution.context s (a n) n S) B (loadTime n+t) w (Cmd.call (loadPorts b) c) := by
  have hs := h.resolution.2.1.trans (Nat.sqrt_le_self _)
  have hp : 0<n := by have := h.resolution.1; omega
  have h₁ := (height_le hp).trans (Nat.sqrt_le_self _)
  have h₂ : 33*(n+2) ≤ B := by
    have u := Nat.pow_le_pow_left (show 2≤n+2 by omega) 6
    have v := (Nat.pow_le_pow_right (show 0<n+2 by omega) (by decide : 7≤50)).trans hB
    rw [pow_succ] at v
    exact (Nat.mul_le_mul_right _ ((by decide : 33≤2^6).trans u)).trans v
  have hi : block n 8 + 2 ≤ B :=
    (Nat.add_le_add_left ((by omega : 2≤n+1).trans (Recovery.gap_basic n).1) _).trans
      ((Recovery.block_room n (by decide : 8<14)).trans (Recovery.blocks_fit hB))
  obtain ⟨he,hr,hN⟩ := fields (h.design d).lengthHi
  have hl : 33*S ≤ B := by omega
  have A := slot_ok m 20 (s:=AtResolution.context s (a n) n S) (x:=block n 8) rfl (by omega : block n 8 ≤ B)
  have E := read_ok A ht.1 (he.trans hl)
  have N := read_ok (add_ok A (lit_ok _ _ (by omega : 1≤B)) (by omega)) ht.2.1 (hN.trans hl)
  have R := read_ok (add_ok A (lit_ok _ _ (by omega : 2≤B)) hi) ht.2.2.1 (hr.trans hl)
  have K := lane_ok hb hh h₁ (by omega : 2*(n+2)≤B) m (s:=AtResolution.context s (a n) n S) rfl
  have u := Cmd.call_ok (.cons E (.cons N (.cons R (.cons K .nil)))) hc
  exact u.mono (by have := lane_exp_lt n b; unfold loadTime; omega)

theorem call_ok [Fact p.Prime] {h : Seed.Ready p n (parameter n) (resolution a n)}
    (hb : 2 ≤ b) (hh : 8*slotBits b ≤ H n) (hB : (n+2)^50 ≤ B)
    (ht : Gen.Plan h d (block n 8) m)
    (hc : Cmd.Runs m (regs s a n b h.layout) B t w c) :
    Cmd.Runs m (context s a n) B (loadTime n+t) w (Cmd.call (loadPorts b) c) :=
  call_at (a:=a) hb hh hB ht hc

end BSV2.RAM.RowMem
