import BSV2.RAMPrimality

/-! Full computation of the prime bitmap, with no external advice. -/
namespace BSV2.RAM.Sieve
open Expr Boundary Finset
variable {M B d : ℕ} {s : Mem}

theorem primes_sum (M : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range M, if (i+1).Prime then f (i+1) else 0) = ∑ p ∈ M.primesLE, f p := by
  have he : M.primesLE = (Ico 1 (M+1)).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE,mem_filter,mem_Ico]
    exact ⟨fun h => ⟨⟨h.2.pos,by omega⟩,h.2⟩,fun h => ⟨by omega,h.2⟩⟩
  rw [he,sum_filter,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm 1]

theorem total_turns (M : ℕ) :
    (∑ r ∈ range M, (turnCost M r+3)) = 26*M+12*initialMarks M := by
  simp only [turnCost,sum_add_distrib,← mul_sum,primes_sum M (fun p => M/p),
    sum_const,card_range,smul_eq_mul,initialMarks]
  ring

def scan : Cmd := .repeatN (reg 1) turn
def wipe : Cmd := .save (nextE 1) (zeros 1 0)
def preSieve : Cmd := .seq wipe scan

theorem scan_ok {m : Mem} (hw : d+(M+1) ≤ B) (hd : s 0 = d) (hm : s 1 = M)
    (hf : ArrayAt m d (M+1) (fun _ => 0)) :
    ∃ w, Cmd.Runs m s B (3+26*M+12*initialMarks M) w scan ∧ Keeps d (M+1) m w ∧
      Primes w d M := by
  let I (r : ℕ) (v : Mem) := Keeps d (M+1) m v ∧ bitmap v d M (flags M r)
  have base : I 0 m := ⟨Keeps.refl _ _ _,by simpa [bitmap,flags] using hf⟩
  have h (r : ℕ) (hr : r < M) (v : Mem) (hv : I r v) :
      ∃ w, Cmd.Runs v (push s r) B (turnCost M r) w turn ∧ I (r+1) w := by
    obtain ⟨w,hc,hk,hl⟩ := turn_ok hv.2 hw hd hm hr
    exact ⟨w,hc,hv.1.trans hk,hl⟩
  obtain ⟨w,hc,hv⟩ := Cmd.repeat_inv (slot_ok m 1 hm (by omega : M ≤ B)) I _ base h
  rw [total_turns] at hc
  exact ⟨w,hc.mono (by omega),hv⟩

theorem pre_sieve (m : Mem) (hw : d+(M+1) ≤ B) (hd : s 0 = d) (hm : s 1 = M) :
    ∃ w, Cmd.Runs m s B (18+34*M+12*initialMarks M) w preSieve ∧
      Keeps d (M+1) m w ∧ Primes w d M := by
  have a := slot_ok m 1 hm (by omega : M ≤ B)
  have x := add_ok a (lit_ok m s (show 1 ≤ B by omega)) (by omega)
  obtain ⟨v,hv,hk,hf⟩ := zeros_ok (s:=push s (M+1)) (N:=M+1) (i:=1) (j:=0) m hd rfl hw
  obtain ⟨w,hc,hk',hg⟩ := scan_ok hw hd hm hf
  exact ⟨w,(Cmd.seq_ok (Cmd.save_ok x hv) hc).mono (by omega),hk.trans hk',hg⟩

theorem pre_sieve_time (n : ℕ) :
    18+34*n.sqrt+12*initialMarks n.sqrt ≤ 18+82*n.sqrt*ell n := by
  have h := initialMarks_le (m:=n.sqrt) (H:=H n) (ell:=ell n) rfl rfl
  have := Nat.le_mul_of_pos_right n.sqrt (Cost.ell_pos n)
  nlinarith

end BSV2.RAM.Sieve
