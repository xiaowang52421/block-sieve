import BSV2.AppendixGridContributions

/-! Prefixes include the final sentinel at index N. These terminal
words give the live volume and job count without a separate scan. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {p : Counter} {x : Address I}

theorem Mask.extend (hm : Mask D m v c) (hc : c ≤ d) : Mask D m v d :=
  ⟨hm.room.trans hc,hm.atSite⟩

namespace Counter

def regs (s : Mem) (a v d N : ℕ) := frame s [v,a,N,d,N+1]
def scan (p : Counter) := stream 3 4 p.stepCode
def scanTime (N : ℕ) := 3+(N+1)*49

def Scanned (D : Layout I) (m : Mem) (d : ℕ) (p : Counter) :=
  ArrayAt m d (total I+1) (p.value D)

theorem scan_ok (p : Counter) (s : Mem) (hm : Mask D m v d)
    (hr : Raw D m a) (ha : a+3*total I ≤ d) (hd : d+total I+1 ≤ B) :
    ∃ w, Cmd.Runs m (regs s a v d (total I)) B (scanTime (total I)) w p.scan ∧
      Keeps d (total I+1) m w ∧ Scanned D w d p := by
  let u := regs s a v d (total I)
  have step (i : ℕ) (hi : i<total I+1) (w : Mem) (hk : Keeps d i m w)
      (hw : ArrayAt w d i (p.value D)) :
      Runs w (push u i) B 42 (p.value D i) p.stepCode := by
    cases i with
    | zero =>
      rw [p.start]
      have hv := Expr.slot_ok w 0 (s:=push u 0) (x:=0) rfl (Nat.zero_le B)
      exact (no_ok hv _ (lit_ok w _ (Nat.zero_le B))).mono (by decide)
    | succ i =>
      have he : i < total I := Nat.lt_of_succ_lt_succ hi
      obtain ⟨x,hx⟩ := D.code.surjective ⟨i,he⟩
      have hx' : D.siteKey x = i := congrArg Fin.val hx
      subst i
      have h₁ := hm.transfer (w:=w) (fun j hj => hk j (Or.inl hj))
      have h₂ := hr.transfer (w:=w) (fun j hj => hk j (Or.inl (hj.trans_le ha)))
      have hc : Cursor D w (push u (D.siteKey x+1)) B a v d x :=
        ⟨h₁,h₂,ha,hd,rfl,rfl,rfl,rfl,rfl⟩
      exact hc.step_ok p (hw _ (Nat.lt_succ_self _))
  exact stream_data (i:=3) (j:=4) (show d+(total I+1) ≤ B by omega) rfl rfl _ step

def allRegs (s : Mem) (a v d N : ℕ) := frame s [v,a,N,d]

def atScan (p : Counter) (i : ℕ) :=
  let e := op .add (reg 2) (lit 1)
  Cmd.call [reg 0,reg 1,reg 2,op .add (reg 3) (op .mul (lit i) e),e] p.scan

theorem atScan_ok (p : Counter) (s : Mem) (hm : Mask D m v d)
    (hr : Raw D m a) (ha : a+3*total I ≤ d) (hd : d+i*(total I+1)+total I+1 ≤ B)
    (hi : i ≤ B) :
    ∃ w, Cmd.Runs m (allRegs s a v d (total I)) B
        (18+scanTime (total I)) w (atScan p i) ∧
      Keeps (d+i*(total I+1)) (total I+1) m w ∧ Scanned D w (d+i*(total I+1)) p := by
  let u := allRegs s a v d (total I)
  have hv := hm.room
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=v) rfl (show v ≤ B by omega)
  have h₁ := Expr.slot_ok m 1 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have h₂ := Expr.slot_ok m 2 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have he := add_ok h₂ (lit_ok m u (show 1 ≤ B by omega)) (by omega)
  have hh := add_ok h₃ (mul_ok (lit_ok m u hi) he (by omega)) (by omega)
  obtain ⟨w,hw,hk,hp⟩ := scan_ok p u (hm.extend (Nat.le_add_right ..)) hr (by omega) hd
  exact ⟨w,Cmd.call_ok (.cons h₀ (.cons h₁ (.cons h₂ (.cons hh (.cons he .nil))))) hw,hk,hp⟩

end Counter
end BSV2.Appendix.Gen.Emit.Grid
