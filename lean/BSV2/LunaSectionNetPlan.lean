import BSV2.LunaSectionFixedReadBase
import BSV2.LunaRateNetLayers

/-! Route the recorded front, fixed product, and back as an explicit network. -/
namespace BSV2.Appendix.Product.Tape
open Finset
variable {R : Type} [CommRing R]

def pairNet (P : Plan R) (a : ℕ → R) : Net R (Fin P.width) (Fin P.width) :=
  Net.dotRows P.width (2^32)
    (fun o j => source P.width a (P.pairs o.val j).1)
    (fun o j => pairWire P.width (P.pairs o.val j).2)

theorem run_pairNet (P : Plan R) (a : ℕ → R) (x : Fin P.width → R) (o : Fin P.width) :
    (pairNet P a).run x o = dotPairs P.width P.pairs a (clip x) o.val := by
  rw [pairNet, Net.run_dotRows]
  unfold dotPairs
  apply sum_congr rfl
  intro j _
  rw [pairWire_read]
  rfl

def planNet (P : Plan R) (a : ℕ → R) (u : ℕ) : Net R (Fin u) (Fin (2*u)) :=
  if h : 2*u ≤ P.width then
    ((((runNet P.width P.front P.depth).seq (pairNet P a)).seq
      (runNet P.width P.back P.depth)).pre (feed u P.width)).post (Fin.castLE h)
  else .finish (fun _ => none)

theorem planNet_run (P : Plan R) (a : ℕ → R) {u : ℕ} (h : 2*u ≤ P.width)
    (x : Fin u → R) (o : Fin (2*u)) :
    (planNet P a u).run x o = Fixed.applyLinear P a (coefficient u x) o.val := by
  have hx : clip (wires (feed u P.width) x) = coefficient u x := by
    funext i
    by_cases hi : i < u
    · have hi' : i < P.width := by omega
      simp only [clip,hi',dite_true,wires,feed,hi,read,Option.elim_some,coefficient]
    · by_cases hi' : i < P.width
      · simp only [clip,hi',dite_true,wires,feed,hi,dite_false,read,Option.elim_none,coefficient]
      · simp only [clip,hi',dite_false,coefficient,hi]
  have hf : ∀ i < P.width,
      clip ((runNet P.width P.front P.depth).run (wires (feed u P.width) x)) i =
        run P.width P.front (coefficient u x) P.depth i := by
    intro i hi
    simp only [clip,hi,dite_true]
    rw [run_runNet,hx]
  simp only [planNet,h,dite_true,Net.run_post,Function.comp_apply,Net.run_pre,Net.run_seq,run_runNet]
  change run P.width P.back
      (clip ((pairNet P a).run ((runNet P.width P.front P.depth).run
        (wires (feed u P.width) x)))) P.depth o.val =
    run P.width P.back
      (dotPairs P.width P.pairs a (run P.width P.front (coefficient u x) P.depth))
        P.depth o.val
  apply run_agree (n:=P.depth) ?_ o.val (o.isLt.trans_le h)
  intro i hi
  simp only [clip,hi,dite_true]
  rw [run_pairNet]
  exact dotPairs_tables_agree (fun _ _ _ _ => rfl) (fun _ _ => rfl) hf hi

theorem planNet_size (P : Plan R) (a : ℕ → R) (u : ℕ) :
    (planNet P a u).size ≤ P.cost := by
  by_cases h : 2*u ≤ P.width
  · simp only [planNet,h,dite_true,Net.size_post,Net.size_pre,Net.size_seq]
    have hp : (pairNet P a).size = P.width*2^32 := Net.size_dotRows ..
    calc
      _ ≤ P.depth*(P.width*6) + P.width*(2^32) + P.depth*(P.width*6) :=
        Nat.add_le_add (Nat.add_le_add (size_runNet P.width P.front P.depth)
          (le_of_eq hp)) (size_runNet P.width P.back P.depth)
      _ ≤ P.cost := by
        unfold Plan.cost
        calc
          _ = P.width*(2*P.depth*6 + 2^32) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · simp only [planNet,h,dite_false,Net.size,Nat.zero_le]

end BSV2.Appendix.Product.Tape