import BSV2.AppendixIndexedPadding

/-!
One bottom-up Fourier compilation step. Every access to an earlier
table is explicit in the previous-table hypothesis. Only a strictly
smaller width can be read.
-/
namespace BSV2.Appendix.Gen.Emit
variable {X K : Type} {Γ : Frame X} {l q : ℕ} [NeZero l] {r : K ≃ Fin q}
  {d k : X → ℕ}

theorem Indexed.recast {P : ∀ x, DFTTable K l (d x)}
    (h : Indexed Γ r (fun x => planeOrder l (d x)) (fun x => planeOrder l (d x)) P)
    (he : ∀ x, d x=k x) :
    Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x))
      (fun x => Gen.recast (he x) (P x)) := by
  have e : d=k := funext he
  subst k
  exact h

variable [CommRing K] [DecidableEq K] [Fintype K] {T : X → Template K l}

namespace Available

omit [Fintype K] in
theorem reserve (h : Available Γ r T) :
    Brief Γ (fun x => Appendix.reserve (T x).width (T x).rows) :=
  ((Brief.const 2).mul h.width).add h.rows

omit [Fintype K] in
theorem shorter (h : Available Γ r T) (hk : Brief Γ k) :
    Brief Γ (fun x => Appendix.shorter (T x).width (T x).rows (k x)) :=
  (hk.sub (h.width.num.add h.rows.num)).div h.width.num

omit [Fintype K] in
theorem spare (h : Available Γ r T) (hk : Brief Γ k) :
    Brief Γ (fun x => Appendix.spare (T x).width (T x).rows (k x)) :=
  hk.sub (h.width.num.mul (h.shorter hk).num)

theorem assemble (F : Phase K l) (h : Available Γ r T) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => l^k x))
    (hs : Short Γ (fun x => l^Appendix.reserve (T x).width (T x).rows))
    (ha : ∀ x, 2 ≤ (T x).width) (hr : ∀ x, 1 ≤ (T x).rows)
    (he : ∀ x, Appendix.reserve (T x).width (T x).rows ≤ k x)
    {P : ∀ x, DFTTable K l (Appendix.shorter (T x).width (T x).rows (k x))}
    (hp : Indexed Γ r
      (fun x => planeOrder l (Appendix.shorter (T x).width (T x).rows (k x)))
      (fun x => planeOrder l (Appendix.shorter (T x).width (T x).rows (k x))) P)
    (hg : ∀ x, (P x).Good (dft F)) :
    Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x))
      (fun x => Gen.assemble F (T x) (ha x) (hr x) (he x) (P x)) := by
  let b := fun x => Appendix.spare (T x).width (T x).rows (k x)
  let n := fun x => Appendix.shorter (T x).width (T x).rows (k x)
  have hn := h.shorter hk
  have hb := h.spare hk
  have hx (x) : b x+(T x).width*n x=k x := (pieces (ha x) (he x)).2.2.2.2.2
  have hu : Short Γ (fun x => l^b x) := hs.mono (fun x =>
    Nat.pow_le_pow_right (NeZero.pos l) (pieces (ha x) (he x)).2.2.2.1.le)
  have hd : Brief Γ (fun x => l^b x) :=
    ⟨(Quick.const l).power hb (hu.larger Γ.le),hu⟩
  have ht : Wide Γ (fun x => l^((T x).width*n x)) :=
    hw.mono fun x => Nat.pow_le_pow_right (NeZero.pos l)
      ((Nat.le_add_left _ (b x)).trans_eq (hx x))
  have hv := (Quick.const l).power (h.width.mul hn) ht
  have hz := Indexed.padRows h.rows.num hd.num hv hr (h.program hn ht hp hg)
  exact (Indexed.joinPass F hb (h.width.mul hn) hd hv hz).recast hx

theorem compile (F : Phase K l) (h : Available Γ r T) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => l^k x))
    (hs : Short Γ (fun x => l^Appendix.reserve (T x).width (T x).rows))
    (ha : ∀ x, 2 ≤ (T x).width) (hr : ∀ x, 1 ≤ (T x).rows)
    (ht : ∀ x, Implements F (T x).code (chars F (Fin (T x).width)))
    (prev : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : Y → ℕ}, Brief Δ i → (∀ y, i y < k (f y)) →
      Indexed Δ r (fun y => planeOrder l (i y)) (fun y => planeOrder l (i y))
        (fun y => Gen.compile F (T (f y)) (ha (f y)) (hr (f y)) (i y))) :
    Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x))
      (fun x => Gen.compile F (T x) (ha x) (hr x) (k x)) := by
  apply Indexed.cases (h.reserve.num.le hk.num)
  · intro Y Δ f t he
    have hn := (h.shorter hk).scope t
    have hp := prev t hn (fun y => (pieces (ha _) (he y)).2.1)
    have hg := (h.scope t).assemble F (hk.scope t) (t.wide hw) (t.short hs)
      (fun y => ha (f y)) (fun y => hr (f y)) he hp
      (fun y => compile_good _ _ (ht (f y)) _)
    exact hg.congr (fun y => by symm;rw [Gen.compile,dite_eq_left (he y)])
  · intro Y Δ f t he
    have hu : Brief Δ (fun y => l^k (f y)) :=
      ⟨((Quick.const l).power hk hw).scope t,(t.short hs).mono (fun y =>
        Nat.pow_le_pow_right (NeZero.pos l) (lt_of_not_ge (he y)).le)⟩
    exact (Indexed.direct F (hk.scope t) hu).congr
      (fun y => by rw [Gen.compile,dite_eq_right (he y)])

end Available
end BSV2.Appendix.Gen.Emit
