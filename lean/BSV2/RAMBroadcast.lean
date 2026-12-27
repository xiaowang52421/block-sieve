import BSV2.RAMPlaneCode
import BSV2.RAMScale
import BSV2.BoundarySizes

/-! Constants, scalar extraction and word bounds for the bit-plane layout. -/
namespace BSV2.RAM.Planes
open Expr Boundary
variable {b L n B k x i t : ℕ} {s m : Mem} {a : Expr} [NeZero b]

def uniform (L : ℕ) (d : ZMod b) := place L d.val (2^L-1)

theorem uniform_rep (L : ℕ) (d : ZMod b) : Rep (fun _ : Fin L => d) (uniform L d) := by
  refine ⟨place_lt (ZMod.val_lt _) _ _,fun c i => ?_⟩
  rw [uniform,place_bit,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,and_iff_left i.isLt]
  constructor
  · intro h
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R:=ZMod b)) h.symm
  · rintro rfl
    rfl

def broadcast (k : ℕ) (a : Expr) :=
  op .shl (op .sub (spanE k) (lit 1)) (op .mul a (reg k))

theorem broadcast_ok (h : Space b L B) (hk : s k = L) {d : ZMod b}
    (ha : Runs m s B t d.val a) :
    Runs m s B (t+9) (uniform L d) (broadcast k a) := by
  have hp : 0 < 2^L := by positivity
  have h1 : 1 ≤ B := hp.trans_le h.span
  have h2 := sub_ok (span_ok h hk m) (lit_ok _ _ h1)
  have h3 := mul_ok ha (slot_ok m k hk h.lanes)
    ((Nat.mul_le_mul_right L (ZMod.val_lt d).le).trans h.total)
  have hb := (uniform_rep L d).1.le.trans h.fits
  unfold uniform place at hb ⊢
  rw [Nat.mod_eq_of_lt (by omega : 2^L-1 < 2^L)] at hb ⊢
  exact (left_ok h2 h3 hb).mono (by omega)

omit [NeZero b] in
theorem plane_at {v : V b L} (hv : Rep v x) (d : ZMod b) (i : Fin L) :
    (plane L d.val x).testBit i.val = true ↔ v i = d := by
  rw [plane_bit,hv.2]

theorem lanes_height (n b : ℕ) : lanes b (H n) ≤ H n := by
  have hp := Cost.H_pos n
  unfold lanes laneExp
  rcases eq_or_ne (H n / (8 * slotBits b)) 0 with h|h
  · simpa [h] using (show 1 ≤ H n from hp)
  exact (Nat.pow_log_le_self _ h).trans (Nat.div_le_self ..)

theorem plane_space (hn : 0 < n) {c : ℕ} (hc : b ≤ c) :
    Space b (lanes b (H n)) (2^wordBits n c-1) := by
  have hp := NeZero.pos b
  have hword := word_fits n (hp.trans_le hc)
  have ha : (n+2)^c ≤ 2^wordBits n c-1 := by omega
  have hheight : 2^H n ≤ n+2 := by
    have hx := Cost.sqrt_lower hn
    have hy := Cost.H_pos n
    have hg : 2^H n = 2*2^(H n-1) := by rw [← pow_succ',Nat.sub_add_cancel hy]
    rw [hg]
    nlinarith [Nat.sqrt_le n]
  constructor
  · refine hc.trans (le_trans ?_ ha)
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  · refine le_trans ?_ ha
    rw [Nat.mul_comm b,pow_mul]
    exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (lanes_height n b)).trans hheight) b).trans (Nat.pow_le_pow_right (by omega) hc)

end BSV2.RAM.Planes
