import BSV2.ResolutionComponent

/-! Concrete in-place CRT accumulation. The previous entry and the
new residue are read before the sole store, with all three arithmetic
operations on words proved safe in the original modulus. -/
namespace BSV2.RAM.AtResolution
open Main Main.Job Main.CRT
open Recovery (block)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

namespace InputCRT
open Expr
open Recovery (fill fill_ok fillTime readVector atIndex keep_current)

def zero : Cmd := fill 19 1 (lit 0)
def update (i : Part b) : Cmd :=
  fill 19 1 (plus b (times b (lit (selector i).val) (readVector 25 0)) (readVector 22 0))

variable {m : Mem} {B : ℕ} {a : ℕ → ℕ}

theorem zero_ok (z : Recovery.Space n b S B) (s : Mem) (m : Mem) :
    ∃ w, Cmd.Runs m (context s 0 n S) B (fillTime n 1) w zero ∧ Region n 7 m w ∧
      Prefix.Input w n (block n 7) (fun _ => (0 : ZMod b)) := by
  obtain ⟨w,hc,hk,hv⟩ := fill_ok (s:=context s 0 n S) (i:=19) (j:=1) (m:=m)
    (e:=lit 0) rfl rfl (z.vec (by decide : 7<14)) (fun _ => (0 : ZMod b))
    (fun _ _ _ _ _ => by rw [ZMod.val_zero]; exact lit_ok _ _ (Nat.zero_le _))
  exact ⟨w,hc,Region.of_keeps hk (Nat.le_add_right ..),hv⟩

theorem update_ok [NeZero b] (z : Recovery.Space n b S B)
    (s : Mem) (i : Part b) {X : ℕ → ZMod b} {Y : ℕ → ZMod i.modulus}
    (hx : Prefix.Input m n (block n 7) X) (hy : Prefix.Input m n (block n 10) Y) :
    ∃ w, Cmd.Runs m (context s 0 n S) B (fillTime n 15) w (update i) ∧ Region n 7 m w ∧
      Prefix.Input w n (block n 7) (fun j => inject i (Y j)+X j) := by
  have h : ∃ w, Cmd.Runs m (context s 0 n S) B (fillTime n 15) w (update i) ∧
      Keeps (block n 7+1) n.sqrt m w ∧
      Prefix.Input w n (block n 7) (fun j => inject i (Y j)+X j) := by
    refine fill_ok (s:=context s 0 n S) (m:=m) (n:=n) (t:=15) (x:=block n 7)
      (e:=plus b (times b (lit (selector i).val) (readVector 25 0)) (readVector 22 0))
      (i:=19) (j:=1) rfl rfl (z.vec (by decide : 7<14))
      (fun j => inject i (Y j)+X j) ?_
    intro k hk u hu _
    let v := atIndex (context s 0 n S) (block n 7) k
    have hv := mem_initial.mpr ⟨Nat.succ_pos k,hk⟩
    have ht := z.vec (by decide : 10<14)
    have hr := Recovery.gap_vec n (by decide : 7<10)
    have A := RAM.pair_ok u (s:=v) (i:=22) (j:=0) (a:=block n 7) (b:=k+1)
      rfl rfl (by omega : block n 7+(k+1)≤B)
    have D := RAM.pair_ok u (s:=v) (i:=25) (j:=0) (a:=block n 10) (b:=k+1)
      rfl rfl (by omega : block n 10+(k+1)≤B)
    have hb := z.toScale.tables.modulus
    have H := read_ok A ((keep_current hu).trans (hx _ hv)) (val_fits hb _)
    let : NeZero i.modulus := ⟨(Main.CRT.part_pos i).ne'⟩
    have hy' : (Y (k+1)).val < b :=
      (ZMod.val_lt _).trans_le (Nat.le_of_dvd (NeZero.pos b) i.modulus_dvd)
    have R := read_ok D ((hy.right hu (by omega) _ hv).trans
      (ZMod.val_natCast_of_lt hy').symm) (val_fits hb _)
    exact plus_ok hb (times_ok hb (lit_ok _ _ (val_fits hb (selector i))) R) H
  obtain ⟨w,hc,hk,hv⟩ := h
  exact ⟨w,hc,Region.of_keeps hk (Nat.le_add_right ..),hv⟩

end InputCRT

end BSV2.RAM.AtResolution



