import BSV2.RAMDotRule
import BSV2.RAMBatchAccess

/-! One word product. Both the scalar and the selected input remain available after earlier output writes. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

open RowMem
variable {K N U G src dst : X → ℕ}
  {S : ∀ x, Finset (Fin (N x))}
  {W : ∀ x, Fin (N x) → Fin (K x) → Fin (R x) → ZMod b}
  {D : ∀ x, Rows b (L x) (R x*G x) (N x) (U x)}

namespace Mixer
variable {B : X → ℕ}

theorem term (ha : Frozen Γ src) (hG : Frozen Γ G) (hU : Frozen Γ U)
    (hN : Frozen Γ N) (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (q : Source Γ dst B N K R S W) (d : ∀ x, PackedRows (Γ.mem x) (src x) (D x))
    (hd : ∀ x, Separate (src x) (R x*G x*(N x*U x)) (dst x) (B x))
    (t : Live Γ Δ f) {i : ∀ y, Fin (K (f y)*G (f y))} {j : ∀ y, Fin (N (f y))}
    {l : ∀ y, Fin (U (f y))} {r : ∀ y, Fin (R (f y))}
    (ci : Quick Δ (fun y => (i y).val)) (cj : Quick Δ (fun y => (j y).val))
    (cl : Quick Δ (fun y => (l y).val)) (cr : Quick Δ (fun y => (r y).val))
    (hj : ∀ y, j y ∈ S (f y))
    (H : ∀ y, Keeps (dst (f y)) (B (f y)) (Γ.mem (f y)) (Δ.mem y)) :
    PackedQuery Δ (fun y e => W (f y) (j y) (i y).divNat (r y) *
      D (f y) (digit (r y) (i y).modNat) (j y,l y) e) := by
  obtain ⟨ck,cg⟩ := ci.splitDigit (i:=i) (hG t)
  have cw := q.value t (j:=j) (k:=fun y => (i y).divNat) (r:=r) cj ck cr hj H
  have cs := PackedQuery.broadcast (hl t) (t.wide hs)
    (r:=fun y => W (f y) (j y) (i y).divNat (r y)) cw
  have cv := PackedRows.read (D:=fun y => D (f y)) (i:=fun y => digit (r y) (i y).modNat)
    (j:=j) (l:=l) (ha t) (hN t) (hU t) (t.wide hs)
    ((cr.mul (hG t)).add cg) cj cl (fun y => (d _).retain ((hd _).keep (H y)))
  exact PackedQuery.binary (hl t) (t.wide hs) (·*·) cs cv

theorem inside {K N U a : ℕ} (i : Fin K) (j : Fin N) (l : Fin U) :
    a+i.val*(N*U)+j.val*U+l.val+1 ≤ a+K*(N*U) := by
  have h := (digit i (digit j l)).isLt
  simp only [digit] at h
  omega

end Mixer

end BSV2.RAM
