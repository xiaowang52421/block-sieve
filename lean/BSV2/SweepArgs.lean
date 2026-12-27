import BSV2.SweepPlan

/-! Read the per-product operand if needed and set up one call. -/
namespace BSV2.RAM.Packets.Sweep
open BSV2.Bundle Expr Finset
open Prefix (capacity Account)
variable {P : Sweep} {n b B v W : ℕ} {m : Mem} {mode : Bool}
  {F : ℕ → ℕ → ZMod b} {G : ℕ → ZMod b}

def regs (P : Sweep) (s : Mem) (n : ℕ) :=
  frame s [n,n.sqrt,H n,ell n,P.lo,P.hi,P.d,P.x,P.y,P.a,P.r,P.o,P.w]
def inside (P : Sweep) (s : Mem) (n i v : ℕ) := push (push (P.regs s n) i) v

def sourceE (mode : Bool) :=
  if mode then load (op .add (reg 9) (reg 0)) else reg 9
def args (mode : Bool) :=
  [sourceE mode,reg 0,reg 2,Factors.pageE 8 2 0,reg 3,reg 4,reg 5,reg 10,reg 11,reg 12,reg 14]

theorem Valid.bounds (z : P.Valid mode n b W B) :
    P.d+Factors.span n≤B ∧ P.o+P.hi < P.w ∧ P.w≤B ∧ P.a≤B ∧ P.r≤B ∧ P.y≤B := by
  have h₁ := z.pages
  have h₂ := z.output
  have h₃ := z.work
  have h₄ := z.room
  have h₅ := z.reduce
  have h₆ := z.second
  omega

theorem Valid.source_ok [NeZero b] (z : P.Valid mode n b W B)
    (S : P.Source mode n F G m) (hv : v∈P.interval) (s : Mem) (i : ℕ) :
    Runs m (P.inside s n i v) B 4 (P.value mode m v) (sourceE mode) := by
  let f := P.inside s n i v
  have hl := (mem_Ioc.mp hv).2
  have hb := z.bounds
  have hn := z.scale.limits
  have hx := supplied_le (B:=B) (S.first v hv) z.scale.large (by omega) (by omega)
  cases mode with
  | false => exact (slot_ok m 9 (s:=f) (x:=P.x) rfl hx).mono (by omega)
  | true =>
    have h := z.source rfl
    have X := slot_ok m 9 (s:=f) (x:=P.x) rfl (by omega : P.x≤B)
    have V := slot_ok m 0 (s:=f) (x:=v) rfl (by omega : v≤B)
    exact load_ok (add_ok X V (by omega)) hx

theorem Valid.invoke [NeZero b] (z : P.Valid mode n b W B)
    (S : P.Source mode n F G m) (ha : Account b n P.a m)
    (hv : v∈P.interval) (s : Mem) (i : ℕ) :
    ∃ u, Cmd.Runs m (P.inside s n i v) B (33+pointTime n W v) u
        (.call (args mode) (process mode b)) ∧ Done n v P.a P.w (F v) G m u := by
  let f := P.inside s n i v
  have ht := (mem_Ioc.mp hv).2.trans z.within
  have hb := z.bounds
  have hn := z.scale.limits
  have hm := Nat.sqrt_le_self n
  have X := z.source_ok S hv s i
  have V := slot_ok m 0 (s:=f) (x:=v) rfl (by omega : v≤B)
  have N := slot_ok m 2 (s:=f) (x:=n) rfl (by omega : n≤B)
  have D := Factors.page_ok m (s:=f) (i:=8) (j:=2) (l:=0) rfl rfl rfl ht hb.1
  have M := slot_ok m 3 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have L := slot_ok m 4 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have E := slot_ok m 5 (s:=f) (x:=ell n) rfl (by omega : ell n≤B)
  have Y := slot_ok m 10 (s:=f) (x:=P.y) rfl (by omega : P.y≤B)
  have A := slot_ok m 11 (s:=f) (x:=P.a) rfl (by omega : P.a≤B)
  have R := slot_ok m 12 (s:=f) (x:=P.r) rfl (by omega : P.r≤B)
  have U := slot_ok m 14 (s:=f) (x:=P.w) rfl (by omega : P.w≤B)
  have h : Args m f B 33 [P.value mode m v,v,n,Factors.address P.d n v,n.sqrt,H n,ell n,
      P.y,P.a,P.r,P.w] (args mode) :=
    .cons X (.cons V (.cons N (.cons D (.cons M (.cons L (.cons E
      (.cons Y (.cons A (.cons R (.cons U .nil))))))))))
  obtain ⟨u,H',hu⟩ := (z.site hv).process_ok (S.data z ha hv) (z.region hv) f
  exact ⟨u,Cmd.call_ok h H',hu⟩

end BSV2.RAM.Packets.Sweep
