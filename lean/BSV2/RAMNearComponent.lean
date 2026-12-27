import BSV2.RAMNearVisits

/-! Pay the actual component launcher once. Its syntax and its time bound
are both chosen before the asymptotic slack. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

def Ready (l : Part b) := ∃ k T c, Fits T ∧ Component four l k T c

theorem one [NeZero b] {l : Part b}
    (h : @Schedule l.val l.exponent b ⟨l.prime⟩) : Ready l := by
  let : Fact l.val.Prime := ⟨l.prime⟩
  let p := l.val
  let d := l.exponent
  obtain ⟨N,T,hT,hc⟩ := visits (p:=p) (d:=d) (b:=b) h
  obtain ⟨q,i,H⟩ := Gen.start p d
  obtain ⟨c,j,C⟩ := hc.uniform
  refine ⟨max i j,_,.seq q (.call (RowMem.loadPorts (p^(d+1))) c),
    hT.launch (max i j),?_⟩
  filter_upwards [H,H_to_top.eventually (eventually_ge_atTop (8*Boundary.slotBits (p^(d+1)))),
    eventually_ge_atTop (RowMem.factor (p^(d+1))),eventually_ge_atTop N] with n hn hk hv hN
  intro hs hr B hb z F G m s hf
  have hw := (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_add_right 50 (max i j))).trans hb
  have hi := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_left i j) 50)).trans hb
  have hj := (Nat.pow_le_pow_right (by omega : 0<n+2)
    ((le_max_right i j).trans (Nat.le_add_left (max i j) 50))).trans hb
  obtain ⟨r,u,U,hu,ht⟩ := hn four hs hr B hi m s
  have hg : Recovery.Finished u z.labels F G :=
    ⟨hf.toStock.left z hu (by decide),hu.input hf.bigArgs (by decide),
      hu.input hf.correction (by decide)⟩
  let x : Job p d b := ⟨⟨n,four,u,s,resolution four n,r⟩,B,z,F,G,hg,ht,hv⟩
  obtain ⟨w,W,hw'⟩ := C ⟨x,⟨rfl,rfl⟩,hN⟩
  have e := Nat.mul_le_mul_left (T n+1) (Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_right i j))
  have Z := RowMem.call_ok (s:=s) (two p d) hk hw ht.design ((W.expand hj).mono e)
  exact ⟨w,Cmd.seq_ok U Z,(show Region n 8 m u from ⟨_,hu⟩).next hw'.stable (by decide),
    hw'.value⟩

end

end BSV2.RAM.Main.Near
