import BSV2.ResolutionComponent
import BSV2.ResolutionStages
import BSV2.ResolutionLaunchBudget

/-! Launch a prime-power stage after computing the design and the scalar weights from the received resolution. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

open Main Main.Job
open Appendix.Gen.Emit

theorem Staged.component [NeZero b] {l : Part b} (h : Staged α l) :
    HasComponent α l := by
  let : Fact l.val.Prime := ⟨l.prime⟩
  let p := l.val
  let r := l.exponent
  obtain ⟨N,g,R,hR,hc⟩ := fast (p:=p) (d:=r) (b:=b) (α:=α) h
  obtain ⟨q,i,H⟩ := Gen.start_at p r
  obtain ⟨c,j,C⟩ := hc.uniform
  refine ⟨max i j,g,_,.seq q (.call (RowMem.loadPorts (p^(r+1))) c),
    launch_budget (max i j) hR,?_⟩
  filter_upwards [H,H_to_top.eventually (eventually_ge_atTop (8*Boundary.slotBits (p^(r+1)))),
    eventually_ge_atTop (RowMem.factor (p^(r+1))),eventually_ge_atTop N] with n hn hk hv hN
  intro S hs hr B hb z F G m s hf
  have hw := (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_add_right 50 (max i j))).trans hb
  have hi := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_left i j) 50)).trans hb
  have hj := (Nat.pow_le_pow_right (by omega : 0<n+2)
    ((le_max_right i j).trans (Nat.le_add_left (max i j) 50))).trans hb
  let a : ℕ → ℕ := fun _ => 0
  obtain ⟨seed,u,U,hu,ht⟩ := hn a S hs hr B hi m s
  have hg : Recovery.Finished u z.labels F G :=
    ⟨hf.toStock.left z hu (by decide),hu.input hf.bigArgs (by decide),
      hu.input hf.correction (by decide)⟩
  let x : Job p r b := ⟨⟨n,a,u,s,S,seed⟩,B,z,F,G,hg,ht,hv⟩
  obtain ⟨w,W,hw'⟩ := C ⟨x,hN⟩
  have e := Nat.mul_le_mul_left (R n S+1) (Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_right i j))
  have Z := RowMem.call_at (s:=s) (a:=a) (two p r) hk hw ht.design ((W.expand hj).mono e)
  exact ⟨w,Cmd.seq_ok U Z,(show Region n 8 m u from ⟨_,hu⟩).next hw'.stable (by decide),
    hw'.value⟩

end BSV2.RAM.AtResolution
