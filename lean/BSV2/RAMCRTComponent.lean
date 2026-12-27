import BSV2.RAMCRTSemantics
import BSV2.RAMMainEnvelope

/-! Pay for each arithmetic setup, initialization and complete transform
on the actual register file provided by the correction program. -/
namespace BSV2.RAM.Main
open Job
open Recovery (block context)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

def Staged (a : ℕ → ℕ) (i : Part b) := @Stages i.val i.exponent b ⟨i.prime⟩ a

theorem Staged.component [NeZero b] {a : ℕ → ℕ} {l : Part b} (h : Staged a l) :
    HasComponent a l := by
  let : Fact l.val.Prime := ⟨l.prime⟩
  let p := l.val
  let d := l.exponent
  obtain ⟨N,g,T,hT,hc⟩ := fast (p:=p) (d:=d) (b:=b) (a:=a) h
  obtain ⟨q,i,H⟩ := Gen.start p d
  obtain ⟨c,j,C⟩ := hc.uniform
  refine ⟨max i j,g,_,.seq q (.call (RowMem.loadPorts (p^(d+1))) c),
    Job.budget (max i j) hT,?_⟩
  filter_upwards [H,H_to_top.eventually (eventually_ge_atTop (8*Boundary.slotBits (p^(d+1)))),
    eventually_ge_atTop (RowMem.factor (p^(d+1))),eventually_ge_atTop N] with n hn hk hv hN
  intro hs hr B hb z F G m s hf
  have hw := (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_add_right 50 (max i j))).trans hb
  have hi := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_left i j) 50)).trans hb
  have hj := (Nat.pow_le_pow_right (by omega : 0<n+2)
    ((le_max_right i j).trans (Nat.le_add_left (max i j) 50))).trans hb
  obtain ⟨r,u,U,hu,ht⟩ := hn a hs hr B hi m s
  have hg : Recovery.Finished u z.labels F G :=
    ⟨hf.toStock.left z hu (by decide),hu.input hf.bigArgs (by decide),
      hu.input hf.correction (by decide)⟩
  let x : Job p d b := ⟨⟨n,a,u,s,resolution a n,r⟩,B,z,F,G,hg,ht,hv⟩
  obtain ⟨w,W,hw'⟩ := C ⟨x,⟨rfl,rfl⟩,hN⟩
  have e := Nat.mul_le_mul_left (T n+1) (Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_right i j))
  have Z := RowMem.call_ok (s:=s) (two p d) hk hw ht.design ((W.expand hj).mono e)
  exact ⟨w,Cmd.seq_ok U Z,(show Region n 8 m u from ⟨_,hu⟩).next hw'.stable (by decide),
    hw'.value⟩

end BSV2.RAM.Main
