import BSV2.RAMOutputs

/-! A canonical packed input and a flat serialization of the supplied
instructions. This defines what is stored. The cost of creating this
image must be supplied by a generator when using the replay results. -/
namespace BSV2.RAM
namespace Planes
variable {L b n i : ℕ}

def bits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k+1, f => Nat.bit (f 0) (bits k (fun i => f (i+1)))

theorem bits_lt (n : ℕ) (f : ℕ → Bool) : bits n f < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [bits,Nat.bit_val,pow_succ]
    have := ih (fun i => f (i+1))
    cases f 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem bits_at (f : ℕ → Bool) (hi : i < n) : (bits n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [bits,Nat.testBit_bit_zero]
    | succ i => rw [bits,Nat.testBit_bit_succ]; exact ih _ (by omega)

def encode (v : V b L) := bits (b*L) fun i =>
  if h : i%L < L then decide ((v ⟨i%L,h⟩).val = i/L) else false

theorem encode_rep [NeZero b] (v : V b L) : Rep v (encode v) := by
  refine ⟨bits_lt ..,fun a i => ?_⟩
  have hi := i.isLt
  have hl : 0 < L := by omega
  have h := Nat.mul_le_mul_right L (show a.val+1 ≤ b from ZMod.val_lt a)
  rw [Nat.succ_mul] at h
  have h₁ : (a.val*L+i.val)%L = i.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  have h₂ : (a.val*L+i.val)/L = a.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt hi,Nat.zero_add]
  rw [encode,bits_at _ (by omega)]
  simp only [h₁,h₂,hi,dite_true,Fin.eta,decide_eq_true_eq]
  exact (ZMod.val_injective b).eq_iff

end Planes
namespace Tape
open Appendix.Gen Planes
variable {I O : Type} {p q b L B N : ℕ}

def records (g : Fin N → Row b) (r : ℕ) :=
  if h : r/4 < N then (g ⟨r/4,h⟩).word (r%4) else 0

theorem records_at (g : Fin N → Row b) (i : Fin N) (r : ℕ) (hr : r < 4) :
    records g (4*i.val+r) = (g i).word r := by
  simp only [records,show (4*i.val+r)/4=i.val by omega,show (4*i.val+r)%4=r by omega,
    i.isLt,dite_true,Fin.eta]

def links (e : I ≃ Fin p) (u : O ≃ Fin q) (P : DAG (ZMod b) I O) (r : ℕ) :=
  if h : r < q then offset e (P.output (u.symm ⟨r,h⟩)) else 0

def base (N q : ℕ) := 4*N+q

def image (e : I ≃ Fin p) (u : O ≃ Fin q) (P : DAG (ZMod b) I O) (x : I → V b L) : Mem :=
  fun r => if r < 4*P.count then records (lower e P) r
    else if r < base P.count q then links e u P (r-4*P.count)
    else if h : r-base P.count q < p then
      encode (x (e.symm ⟨r-base P.count q,h⟩)) else 0

variable (e : I ≃ Fin p) (u : O ≃ Fin q) (P : DAG (ZMod b) I O) (x : I → V b L)

theorem image_code : Recorded (image e u P x) 0 (lower e P) := by
  intro i r hr
  have hi := i.isLt
  rw [image,Nat.zero_add,ite_eq_left (by omega),records_at _ _ _ hr]

theorem image_links : Refs e u P (image e u P x) (4*P.count) := by
  intro o
  have h := (u o).isLt
  rw [image,ite_eq_right (by omega),ite_eq_left (by unfold base; omega),
    links,Nat.add_sub_cancel_left,dite_eq_left h,u.symm_apply_apply]

theorem image_input [NeZero b] : Loaded e (image e u P x) (base P.count q) x := by
  intro i
  have h := (e i).isLt
  simp only [image,show ¬ base P.count q+(e i).val < 4*P.count by unfold base; omega,
    show ¬ base P.count q+(e i).val < base P.count q by omega,ite_false,
    Nat.add_sub_cancel_left,h,dite_true,Fin.eta,e.symm_apply_apply]
  exact encode_rep _

def capacity (p q N : ℕ) := 5*N+2*q+p+4

theorem from_image [NeZero b] {f : (I → ZMod b) → O → ZMod b} (s : Mem)
    (h : Space b L B) (hb : capacity p q P.count ≤ B) (hf : P.Good f) :
    ∃ w, Cmd.Runs (image e u P x)
      (callRegs s L 0 (4*P.count) (base P.count q) p q P.count) B
      (duration b P.count q) w (execute b) ∧
      Loaded u w (endAt (base P.count q) p P.count) (fun o l => f (fun i => x i l) o) := by
  unfold capacity at hb
  have hr : Room b L B 0 (base P.count q) (p+1) P.count :=
    ⟨h,by omega,by unfold base; omega,by unfold base; omega⟩
  obtain ⟨w,hw,_,hy⟩ := execute_ok s hr (by unfold endAt base; omega) (by unfold base; omega)
    (a:=4*P.count) (q:=q) (by unfold base; omega) (image_code e u P x) (image_links e u P x)
    (image_input e u P x) hf
  exact ⟨w,hw,hy⟩

end Tape
end BSV2.RAM
