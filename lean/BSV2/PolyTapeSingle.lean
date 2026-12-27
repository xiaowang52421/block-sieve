import BSV2.PolyTapeLayout

/-! Correctness of the descent and ascent at a single nonterminal level. The inverse transform is the same butterfly network preceded by cyclotomic reduction. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

theorem descend (hl : l=2 ∨ l=3) (hb : 32 < bits u) (hu : u ≤ U)
    (hw : q*radix l u*(2*degree l u) ≤ W) (hx : Holds W q u x X) :
    Holds W (q*radix l u) (degree l u) (run W (downRound l u) x (segment U))
      (enter l u X) := by
  have he := (radixExp_le_bits hl hb).trans (bits_mono hu)
  have ht : q*radix l u*degree l u ≤ W :=
    (Nat.mul_le_mul_left _ (by omega : degree l u ≤ 2*degree l u)).trans hw
  rw [downRound,ite_eq_left hb]
  exact passes_ok hl (show radix l u=l^radixExp l u from rfl)
    (Nat.add_le_add_right he 2) (enterLayer_ok (radix_pos hl u) ht hx)
    (fun _ h => h.copy)

theorem ascend (hl : l=2 ∨ l=3) (hb : 32 < bits u) (hu : u ≤ U)
    (hw : q*radix l u*(2*degree l u) ≤ W) (hq : q*(2*u) ≤ W) (z : R)
    (hx : Holds W (q*radix l u) (2*degree l u) x X) :
    Holds W q (2*u) (run W (upRound l u z) x (segment U))
      (leave l u z X) := by
  have he := (radixExp_le_bits hl hb).trans (bits_mono hu)
  have ht : q*radix l u*degree l u ≤ W :=
    (Nat.mul_le_mul_left _ (by omega : degree l u ≤ 2*degree l u)).trans hw
  rw [upRound,ite_eq_left hb]
  exact passes_ok hl (show radix l u=l^radixExp l u from rfl)
    (Nat.add_le_add_right he 2) (projectLayer_ok (n:=radix l u) ht hx)
    (fun _ h => leaveLayer_ok (radix_pos hl u) hq (z^radixExp l u) h)

omit [CommRing R] in
theorem Holds.change (hx : Holds W q u x X) (he : ∀ p < q, ∀ d < u, X p d=Y p d) :
    Holds W q u x Y := fun p hp d hd => ⟨(hx p hp d hd).1,
      (hx p hp d hd).2.trans (he p hp d hd)⟩

theorem ascend_product [Nontrivial R] (hl : l=2 ∨ l=3) (hb : 32 < bits u)
    (hu : 0<u) (he : u≤U) (hw : q*radix l u*(2*degree l u) ≤ W) (hq : q*(2*u) ≤ W)
    (z : R) (hz : z*(l:R)=1)
    (hx : Holds W (q*radix l u) (2*degree l u) x
      (convolve (degree l u) (enter l u X) (enter l u Y))) :
    Holds W q (2*u) (run W (upRound l u z) x (segment U)) (convolve u X Y) :=
  (ascend hl hb he hw hq z hx).change (fun p _ _ hd => merge hl hu z hz X Y p hd)

end BSV2.Appendix.Product.Tape
