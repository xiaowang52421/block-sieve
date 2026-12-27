import BSV2.AppendixAddresses

/-! Register parameters of the generator, stable across arbitrary
stores. Every exponent in these bounds is independent of v,k,t,j. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {R : Type} [CommRing R] {A : Engine R}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {J : X → Job A}
  {i : X → ℕ}

structure Parameters (Γ : Frame X) (J : X → Job A) : Prop where
  time : ∀ x, Γ.control x=(J x).control
  peak : ∀ x, Γ.words x=(J x).words
  t : Frozen Γ (fun x => (J x).t)
  v : Frozen Γ (fun x => (J x).v)
  k : Frozen Γ (fun x => (J x).k)
  z : Frozen Γ (fun x => (J x).code)

namespace Parameters

theorem scope (h : Parameters Γ J) (p : Live Γ Δ f) :
    Parameters Δ (fun y => J (f y)) :=
  ⟨fun y => (p.time y).trans (h.time _),fun y => (p.size y).trans (h.peak _),
    h.t.scope p,h.v.scope p,h.k.scope p,h.z.scope p⟩

theorem control (h : Parameters Γ J) : Short Γ (fun x => (J x).control) :=
  (Bound.identity _).congr h.time

theorem kSmall (h : Parameters Γ J) : Brief Γ (fun x => (J x).k) :=
  ⟨h.k.num,h.control.mono (fun _ => by unfold Job.control;omega)⟩

theorem vSmall (h : Parameters Γ J) : Brief Γ (fun x => (J x).v) :=
  ⟨h.v.num,h.control.mono (fun _ => by unfold Job.control;omega)⟩

theorem widths (h : Parameters Γ J) : Brief Γ (fun x => Emit.widths (J x).k) :=
  ((h.kSmall.add (.const 1)).div (.const 2)).add (.const 1)

theorem scale (h : Parameters Γ J) : Frozen Γ (fun x => (J x).scale) := by
  intro Y Δ f p
  have hs := h.scope p
  exact (Quick.const 2).power hs.kSmall ((Bound.identity Δ.words).mono
    (fun y => (J (f y)).size_le.trans_eq (hs.peak y).symm))

theorem size (h : Parameters Γ J) : Frozen Γ (fun x => (J x).size) := by
  have hn := (Frozen.const 2).mul h.scale
  exact ((Frozen.const 4).mul ((h.v.mul hn).mul (h.k.add (.const 1)))).add hn

theorem page (h : Parameters Γ J) (hi : Frozen Γ i) :
    Frozen Γ (fun x => (J x).addr (i x)) :=
  h.t.add ((hi.add (.const 1)).mul (h.size.add (.const 1)))

theorem pageCost (h : Parameters Γ J) :
    Budget Γ (fun x => (J x).scale) (fun x => (J x).size+1) :=
  ⟨_,h.control.raised 6,fun _ => span_le ..⟩

theorem volume (h : Parameters Γ J) (hi : ∀ x, i x < Emit.widths (J x).k) :
    Wide Γ (fun x => A.radix^i x) :=
  ((Bound.const 2).mul h.scale.num.wide).mono (fun x => (J x).volume _ (hi x))

theorem code (h : Parameters Γ J) : Brief Γ (fun x => (J x).code) :=
  ⟨h.z.num,h.vSmall.short.mono (fun x => (J x).code_lt.le)⟩

theorem available (h : Parameters Γ J) :
    Available Γ A.coding (fun x => (J x).template) :=
  Available.of_code h.code (fun x => (J x).decoded)
    (h.vSmall.short.mono (fun x => (J x).letters_le))

theorem reserve (h : Parameters Γ J) :
    Short Γ (fun x => A.radix^Appendix.reserve (J x).template.width (J x).template.rows) :=
  h.vSmall.short.mono (fun x => (J x).reserve_le)

end Parameters

abbrev State (A : Engine R) := Job A × Mem × Mem

def initial (A : Engine R) : Frame (State A) where
  control := ⟨fun x => x.1.control,fun x => x.1.two⟩
  words := ⟨fun x => x.1.words,fun x => x.1.two.trans x.1.small⟩
  le x := x.1.small
  mem x := x.2.1
  regs x := args x.2.2 x.1.t x.1.v x.1.k x.1.code

theorem initial_ok (A : Engine R) : Parameters (initial A) Prod.fst := by
  have hm := Bound.identity (initial A).words
  have hv : Wide (initial A) (fun x => x.1.v) :=
    hm.mono (fun x => le_trans (show x.1.v ≤ x.1.control by unfold Job.control;omega) x.1.small)
  exact ⟨fun _ => rfl,fun _ => rfl,
    .reg 3 (hm.mono (fun x => x.1.start_le)) (fun _ => rfl),
    .reg 2 hv (fun _ => rfl),
    .reg 1 (hm.mono (fun x =>
      le_trans (show x.1.k ≤ x.1.control by unfold Job.control;omega) x.1.small)) (fun _ => rfl),
    .reg 0 (hv.mono (fun x => x.1.code_lt.le)) (fun _ => rfl)⟩

end BSV2.Appendix.Gen.Emit
