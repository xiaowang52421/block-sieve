import BSV2.LunaSectionFixedReadAgree

/-! Read a plan and its pretransformed operand from their physical storage. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM

def readLinear (b : ℕ) (m : Mem) (t : ℕ) (x : ℕ → ZMod b) : ℕ → ZMod b :=
  let Q := reconstructedPlan (b:=b) (fun i => m (t+i))
  let a := fun i => (m (slot (t+Q.length) Q.width Q.depth+i) : ZMod b)
  applyLinear Q a x

theorem readLinear_eq {b : ℕ} [NeZero b] {P : Plan (ZMod b)} {m : Mem} {t : ℕ}
    {a : ℕ → ZMod b} (hm : ArrayAt m t P.length P.datum)
    (hv : VecAt m (slot (t+P.length) P.width P.depth) P.width a) (x : ℕ → ZMod b) :
    ∀ o < P.width, readLinear b m t x o = applyLinear P a x o := by
  let mem := fun i => m (t+i)
  have hm' : ∀ i < P.length, mem i = P.datum i := hm
  let Q := reconstructedPlan (b:=b) mem
  let a' := fun i => (m (slot (t+Q.length) Q.width Q.depth+i) : ZMod b)
  have h0 : mem 0 = P.width := P.read_width hm'
  have h1 : mem 1 = P.depth := P.read_depth hm'
  have hw : Q.width = P.width := P.reconstructed_width hm'
  have hd : Q.depth = P.depth := P.reconstructed_depth hm'
  have hl : Q.length = P.length := P.reconstructed_length hm'
  have ha : ∀ i < P.width, a i = a' i := by
    intro i hi
    dsimp only [a']
    rw [hl, hw, hd, hv i hi, ZMod.natCast_zmod_val]
  have hf : ∀ i < P.depth, ∀ o < P.width, ∀ j < 6, P.front i o j = Q.front i o j := by
    intro i hi o ho j hj
    change P.front i o j = readTap mem (mem 0) i o j
    rw [h0, P.readTap_eq hm' (by omega : i < 3*P.depth) ho hj, P.layer_front hi]
  have hb : ∀ i < P.depth, ∀ o < P.width, ∀ j < 6, P.back i o j = Q.back i o j := by
    intro i hi o ho j hj
    change P.back i o j = readTap mem (mem 0) (2*(mem 1)+i) o j
    rw [h0, h1, P.readTap_eq hm' (by omega : 2*P.depth+i < 3*P.depth) ho hj, P.layer_back]
  have hp : ∀ o < P.width, ∀ j < 2^32, P.pairs o j = Q.pairs o j := by
    intro o ho j hj
    change P.pairs o j = readPair mem (mem 0) (mem 1) o j
    rw [h0, h1, P.readPair_eq hm' ho hj]
  intro o ho
  change applyLinear Q a' x o = applyLinear P a x o
  exact (applyLinear_tables_agree hw.symm hd.symm hf hb hp ha o ho).symm

end BSV2.Appendix.Product.Tape.Fixed