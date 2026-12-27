import BSV2.LunaRateRadixArea

/-! Generate pages in reverse address order. The last page occupies the public output interval starting at word one, even at width zero. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open RAM
variable {K : Type} [CommRing K] [Fintype K] [DecidableEq K] {l j q : ℕ} [NeZero l]
  {r : K ≃ Fin q} {F : Phase K l} {T : Template K l}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {k i : X → ℕ}

def place (l v k i : ℕ) := 1+(k-i)*(area l v k+1)

theorem disjoint (l v k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    place l v k j+(area l v k+1) ≤ place l v k i := by
  have h := Nat.mul_le_mul_right (area l v k+1) (show k-j+1 ≤ k-i by omega)
  rw [Nat.succ_mul] at h
  unfold place
  omega

def initial (l : ℕ) [NeZero l] : Frame ℕ where
  control := ⟨fun k => k+2,fun _ => by omega⟩
  words := ⟨fun k => (k+2)*l^k,fun k =>
    (by omega : 2≤k+2).trans (Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos l) _))⟩
  le _ := Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos l) _)
  mem _ := 0
  regs k := RAM.push 0 k

structure Inputs (Γ : Frame X) (l : ℕ) (k : X → ℕ) : Prop where
  width : Frozen Γ k
  small : Short Γ k
  volume : Wide Γ (fun x => l^k x)

theorem initial_ok (l : ℕ) [NeZero l] : Inputs (initial l) l id := by
  have hs : Short (initial l) id := (Bound.identity _).mono (fun k => Nat.le_add_right k 2)
  exact ⟨Frozen.reg 0 (hs.larger (initial l).le) (fun _ => rfl),hs,
    (Bound.identity _).mono (fun k => Nat.le_mul_of_pos_left (l^k) (by omega : 0<k+2))⟩

namespace Inputs

omit [NeZero l] in
theorem scope (h : Inputs Γ l k) (p : Live Γ Δ f) : Inputs Δ l (fun y => k (f y)) :=
  ⟨h.width.scope p,p.short h.small,p.wide h.volume⟩

omit [NeZero l] in
theorem scale (h : Inputs Γ l k) : Frozen Γ (fun x => l^k x) :=
  fun _ _ _ p => (Quick.const l).power ⟨h.width p,p.short h.small⟩ (p.wide h.volume)

omit [NeZero l] in
theorem size (h : Inputs Γ l k) (v : ℕ) : Frozen Γ (fun x => area l v (k x)) :=
  ((Frozen.const 4).mul (((Frozen.const v).mul h.scale).mul (h.width.add (.const 1)))).add h.scale

omit [NeZero l] in
theorem addr (h : Inputs Γ l k) (v : ℕ) (hi : Frozen Γ i) :
    Frozen Γ (fun x => place l v (k x) (i x)) :=
  fun _ _ _ p => (Quick.const 1).add (((h.width p).sub (hi p)).mul
    (((h.size v) p).add (.const 1)))

theorem cost (h : Inputs Γ l k) (v : ℕ) :
    Budget Γ (fun x => l^k x) (fun x => area l v (k x)+1) :=
  ⟨_,(Bound.const (4*v+2)).mul (h.small.add (.const 1)),fun _ => area_le ..⟩

theorem smaller (h : Inputs Γ l k) (hi : ∀ x, i x ≤ k x) : Wide Γ (fun x => l^i x) :=
  h.volume.mono fun x => Nat.pow_le_pow_right (NeZero.pos l) (hi x)

end Inputs

end BSV2.Appendix.Gen.Emit.Radix
