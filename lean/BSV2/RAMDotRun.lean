import BSV2.RAMDotTerm

/-! A single uniform machine applies arbitrary sitewise matrices to all packed groups. Only active sites pay the inner product cost. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

open RowMem
variable {K N U G src dst : X → ℕ}
  {S : ∀ x, Finset (Fin (N x))}
  {W : ∀ x, Fin (N x) → Fin (K x) → Fin (R x) → ZMod b}
  {D : ∀ x, Rows b (L x) (R x*G x) (N x) (U x)}

theorem Mixer.run (ha : Frozen Γ src) (hz : Frozen Γ dst)
    (hK : Quick Γ K) (hG : Frozen Γ G) (hU : Frozen Γ U) (hR : Frozen Γ R)
    (hN : Frozen Γ N) (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (q : Source Γ dst (fun x => K x*G x*(N x*U x)) N K R S W)
    (d : ∀ x, PackedRows (Γ.mem x) (src x) (D x))
    (hd : ∀ x, Separate (src x) (R x*G x*(N x*U x)) (dst x) (K x*G x*(N x*U x))) :
    Work Γ (fun x => fee (N x) (K x) (R x) (G x) (U x) (S x).card) (fun x w =>
      Keeps (dst x) (K x*G x*(N x*U x)) (Γ.mem x) w ∧
      PackedRows w (dst x) (mix (S x) (W x) (D x))) := by
  refine (Work.pricedRows (a:=dst) (cost:=fun x j => visits (j∈S x) (R x))
    (D:=fun x => mix (S x) (W x) (D x)) (hK.mul hG.num) hN hU ?_).mono ?_
  · intro Y Δ f t i j l ci cj cl H
    have pos := (((hz.scope t).add (ci.mul ((hN.mul hU).scope t))).add
      (cj.mul (hU.scope t))).add cl
    have active := q.test t (j:=j) cj.num H
    refine Work.guarded (F:=fun y r e => W (f y) (j y) (i y).divNat r *
      D (f y) (digit r (i y).modNat) (j y,l y) e) pos (hR t) active (hl.scope t) (t.wide hs) ?_
    intro Z Θ g u r cr hr T
    refine term ha hG hU hN hl hs q d hd (t.trans u)
      (i:=fun z => i (g z)) (j:=fun z => j (g z)) (l:=fun z => l (g z)) (r:=r)
      (ci u) (cj u) (cl u) cr.num hr ?_
    intro z
    exact (H (g z)).trans ((T z).subset
      (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..))
      (inside (i (g z)) (j (g z)) (l (g z))))
  intro x
  rw [visits_sum]
  exact le_rfl

end BSV2.RAM
