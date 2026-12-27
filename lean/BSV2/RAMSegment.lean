import BSV2.RAMPageScan

/-! The full RAM factorization routine for an interval. All time bounds
include initialization, scanning the shared bitmap, empty powers, each
individual hit, and the final cofactor test. -/
namespace BSV2.RAM.Factors
open Boundary Sieve
variable {n lo hi t d B : ℕ} {m : Mem}

def factor : Cmd := .seq (pass (empty 0)) (.seq (traverse applyHit) (pass (finish 0 1)))
def duration (n lo hi : ℕ) := 12+(hi-lo)*160+traverseCost 75 n lo hi
def Complete (m : Mem) (d n lo hi : ℕ) := Pages d n lo hi id m

theorem blank (m s : Mem) (h : Space n lo hi t d B) :
    ∃ w, Cmd.Runs m (regs s d n lo hi t) B (6+(hi-lo)*54) w (pass (empty 0)) ∧
      Keeps d (span n) m w ∧ Pages d n lo hi (fun _ => 0) w := by
  refine pass_ok (T:=35) h s none _ (fun _ _ _ _ he => False.elim (by cases he)) ?_
  intro i hi' v u _
  have hb : v ≤ n := by have := h.high; unfold v; omega
  exact empty_ok u rfl v (room h.pages hb)

theorem final_pass (s : Mem) (h : Space n lo hi t d B)
    (hp : Pages d n lo hi (fun _ => n.sqrt) m) :
    ∃ w, Cmd.Runs m (regs s d n lo hi t) B (6+(hi-lo)*106) w (pass (finish 0 1)) ∧
      Keeps d (span n) m w ∧ Complete w d n lo hi := by
  refine pass_ok (T:=87) h s (some (fun _ => n.sqrt)) id ?_ ?_
  · intro v hv hu g he
    cases he
    exact hp v hv hu
  · intro i hi' v u hu
    have hb : v ≤ n := by have := h.high; unfold v; omega
    exact end_ok (n:=n) (v:=v) (hu (fun _ => n.sqrt) rfl) rfl rfl (by unfold v; omega) hb (room h.pages hb)

theorem factor_ok (s : Mem) (h : Space n lo hi t d B) (hf : Primes m t n.sqrt)
    (hh : 2048 ≤ H n) :
    ∃ w, Cmd.Runs m (regs s d n lo hi t) B (duration n lo hi) w factor ∧
      Keeps d (span n) m w ∧ Complete w d n lo hi := by
  obtain ⟨u,hu,hk,hz⟩ := blank m s h
  obtain ⟨v,hv,hk',hp⟩ := prime_pass s h (primes_preserved h hf hk) hh hz
  obtain ⟨w,hw,hk'',hc⟩ := final_pass s h hp
  exact ⟨w,(Cmd.seq_ok hu (Cmd.seq_ok hv hw)).mono
    (le_of_eq (by unfold duration; ring)),(hk.trans hk').trans hk'',hc⟩

theorem duration_le {W : ℕ} (hm : n.sqrt ≤ W) (hh : 2048 ≤ H n) :
    duration n (n-W) n + duration n 0 n.sqrt ≤ 30+3086*W*ell n := by
  have h := both_traversals 75 hm hh
  have hw : n-(n-W) ≤ W := by omega
  have ht := Nat.le_mul_of_pos_right W (Cost.ell_pos n)
  unfold duration
  nlinarith only [h,hw,hm,ht,Nat.sub_le n.sqrt 0]

end BSV2.RAM.Factors
