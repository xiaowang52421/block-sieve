import BSV2.GenLookup

/-! A computed argument can become an actual register before a
generator subroutine is called. Its private workspace remains protected. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

def Link.push (t : Link Γ Δ f) (a : A → ℕ) :
    Link (Γ.push a) (Δ.push (fun y => a (f y))) f where
  time := t.time
  size := t.size
  slots := ⟨fun j => match j with | 0 => 0 | k+1 => t.slots.slot k+1,by
    intro y j
    cases j with
    | zero => rfl
    | succ j => exact t.slots.get _ _⟩
  lower := t.lower
  same := t.same

theorem Read.argument (c : Read Γ n) (h : Calc (Γ.push n) m) : Calc Γ m := by
  refine ⟨h.wide,?_⟩
  intro B Δ f t
  let q := t.trans (Δ.more Δ.free)
  obtain ⟨e,U,R,hu,hr,H⟩ := (c q).realize
  obtain ⟨d,V,S,hv,hs,K⟩ := h.run (q.push n)
  let W y := max (max (U y) (V y)) (Δ.free y)
  let T y := R y+(1+(1+(1+S y)))
  refine ⟨.save e (.save (.reg 1) d),W,T,(hu.max hv).max Δ.room,
    hr.add ((Bound.const 1).add ((Bound.const 1).add ((Bound.const 1).add hs))),fun y => ?_⟩
  obtain ⟨w,hw,k,r⟩ := K y
  have he := (H y).expand (show U y ≤ W y from (le_max_left ..).trans (le_max_left ..))
  have ha := Expr.slot_ok (Δ.mem y) 1 (s:=push (push (Δ.regs y) (Δ.free y)) (n (f y)))
    (x:=Δ.free y) rfl (show Δ.free y ≤ W y from le_max_right ..)
  have hc := hw.expand (show V y ≤ W y from (le_max_right ..).trans (le_max_left ..))
  exact ⟨w,(Cmd.save_ok he (Cmd.save_ok ha hc)).mono (by unfold T; omega),
    k.subset le_rfl (Nat.add_le_add_left (show S y ≤ T y by unfold T; omega) _),r⟩

theorem Calc.argument (c : Calc Γ n) (h : Calc (Γ.push n) m) : Calc Γ m := by
  apply c.bind
  intro B Δ f t r
  exact r.argument (h.scope (t.push n))

theorem Calc.head (c : Wide Γ.toFrame n) : Calc (Γ.push n) n :=
  (Read.reg (Γ:=Γ.push n) 0 c (fun _ => rfl)).calc

end BSV2.RAM.Gen
