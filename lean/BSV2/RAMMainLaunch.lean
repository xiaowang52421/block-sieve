import BSV2.RAMMainDeposit

/-! Execute setup and the once-only port loading before a program
in the fast frame. The inputs at the external boundary are just the
memory and registers returned by the correction. -/
namespace BSV2.RAM.Main
open Wave Boundary Cost Appendix.Gen.Emit
open Recovery (context block gap)
variable {b p d i : ℕ} [hp : Fact p.Prime]
open Filter
open Recovery (Finished Area)
namespace Job

def total (k n R : ℕ) := Gen.initialTime n+(RowMem.loadTime n+(R+1)*2^k)

def Launched (p d b k : ℕ) [Fact p.Prime] (c : Cmd)
    (R : Job p d b → ℕ) (P : Job p d b → Mem → Prop) :=
  ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ), Smooth n (parameter n) → Resolution n (resolution a n) →
    ∀ (B : ℕ), (n+2)^(50+k) ≤ B → ∀ z : Recovery.Space n b (resolution a n) B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Finished m z.labels F G →
        ∃ (r : Seed.Ready p n (parameter n) (resolution a n)) (u : Mem)
          (hu : Finished u z.labels F G) (ht : Gen.Tables r d u)
          (hv : RowMem.factor (p^(d+1)) ≤ n) (w : Mem),
          let x : Job p d b := ⟨⟨n,a,u,s,resolution a n,r⟩,B,z,F,G,hu,ht,hv⟩
          Area n 8 m u ∧ Cmd.Runs m (context s a n) B (total k n (R x)) w c ∧ P x w

theorem launch {R : Job p d b → ℕ} {Q : Job p d b → Mem → Prop}
    (h : Work (frame p d b) R Q) :
    ∃ (c : Cmd) (k : ℕ), Launched p d b k c R Q := by
  obtain ⟨q,i,H⟩ := Gen.start p d
  obtain ⟨c,j,C⟩ := h.uniform
  refine ⟨.seq q (.call (RowMem.loadPorts (p^(d+1))) c),max i j,?_⟩
  filter_upwards [H,H_to_top.eventually (eventually_ge_atTop (8*slotBits (p^(d+1)))),
    eventually_ge_atTop (RowMem.factor (p^(d+1)))] with n hn hk hv
  intro a hs hr B hb z F G m s hf
  have hw := (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_add_right 50 (max i j))).trans hb
  have hi := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_left i j) 50)).trans hb
  have hj := (Nat.pow_le_pow_right (by omega : 0<n+2)
    ((le_max_right i j).trans (Nat.le_add_left (max i j) 50))).trans hb
  obtain ⟨r,u,U,hu,ht⟩ := hn a hs hr B hi m s
  have hg : Finished u z.labels F G :=
    ⟨hf.toStock.left z hu (by decide),hu.input hf.bigArgs (by decide),
      hu.input hf.correction (by decide)⟩
  let x : Job p d b := ⟨⟨n,a,u,s,resolution a n,r⟩,B,z,F,G,hg,ht,hv⟩
  obtain ⟨w,W,hw'⟩ := C x
  have e := Nat.mul_le_mul_left (R x+1) (Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_right i j))
  have Z := RowMem.call_ok (s:=s) (two p d) hk hw ht.design ((W.expand hj).mono e)
  exact ⟨r,u,hg,ht,hv,w,hu,Cmd.seq_ok U Z,hw'⟩

end Job
end BSV2.RAM.Main
