import BSV2.LunaMovesPolySchool
import BSV2.Route

/-! Realize a rectangular table of pair products by a bilinear network. -/
namespace BSV2.Appendix.Product.Tape
open Finset
variable {R : Type} [CommRing R]

def pairWire (W a : ℕ) : Option (Fin W) :=
  if h : a < W then some ⟨a,h⟩ else none

theorem pairWire_read (W a : ℕ) (x : Fin W → R) :
    read x (pairWire W a) = source W (coefficient W x) a := by
  by_cases h : a < W <;> simp [pairWire, source, coefficient, h]

theorem dotPairs_bilinear (W : ℕ) (P : Pairs) :
    Bilinear (R:=R)
      (fun (x y : Fin W → R) (o : Fin W) =>
        dotPairs W P (coefficient W x) (coefficient W y) o.val)
      (W * (2 * 2^32)) := by
  let K := Fin W × Fin (2^32)
  let L : K → Option (Fin W) := fun z => pairWire W (P z.1.val z.2.val).1
  let G : K → Option (Fin W) := fun z => pairWire W (P z.1.val z.2.val).2
  let s : K → Fin W := Prod.fst
  have h := Bilinear.wires (R:=R) L G (deposit_feasible (R:=R) s)
  have hc : Fintype.card K + Fintype.card K ≤ W * (2 * 2^32) := by
    simp only [K, Fintype.card_prod, Fintype.card_fin]
    ring_nf
    exact le_rfl
  refine (h.mono hc).congr ?_
  intro x y o
  change (∑ z : Fin W × Fin (2^32), if z.1 = o then
    read x (pairWire W (P z.1.val z.2.val).1) *
      read y (pairWire W (P z.1.val z.2.val).2) else 0) = _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem o (mem_univ _)]
  · simp only [ite_true, pairWire_read]
    change (∑ j : Fin (2^32),
      source W (coefficient W x) (P o.val j.val).1 *
        source W (coefficient W y) (P o.val j.val).2) = _
    rw [dotPairs, ← Fin.sum_univ_eq_sum_range]
  · intro i _ hi
    simp [hi]

end BSV2.Appendix.Product.Tape
