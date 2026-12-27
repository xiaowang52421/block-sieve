import BSV2.AppendixParseGate

/-! The mixed-radix suffix size itself has a finite loop program.
Every intermediate power and product is subject to the same cap test. -/
namespace BSV2.Appendix.Gen
open RAM
variable {X : Type} {s : X → Mem} {v i o n z : X → ℕ}

namespace Can

theorem opWidth (q l : ℕ) (hv : Can s v) :
    Can s (fun x => opCount q (v x) l) := by
  have hh := hv.splitWidth l
  exact (const (q*q)).add ((hv.sparseWidth q).add ((hh.pow hv).mul (hv.pow hh)))

theorem instructionWidth (q l : ℕ) (hv : Can s v) (hi : Can s i) :
    Can s (fun x => instrCount q (v x) l (i x)) := by
  have hh := hi.add (const 1)
  exact (hv.opWidth q l).mul (hh.mul hh)

theorem tape (q l : ℕ) (hv : Can s v) (hi : Can s i) (ho : Can s o) (hn : Can s n) :
    Can s (fun x => tapeWidth q (v x) l (i x) (o x) (n x)) := by
  let f := fun x j => tapeCount q (v x) l (o x) j (i x+n x-j)
  have h0 : Can s (fun x => f x 0) := ((hi.add hn).add (.const 1)).pow ho
  refine (hn.fold f h0 ?_).congr (fun x => by simp [f,tapeWidth])
  intro Y r g p j hj he hc
  have ht := ((hi.add hn).scope p).sub (hj.add (.const 1))
  refine (((hv.scope p).instructionWidth q l ht).mul hc).congr ?_
  intro y
  have hh : i (g y)+n (g y)-j y=i (g y)+n (g y)-(j y+1)+1 := by
    have := he y;omega
  simp only [f,tapeCount,hh]

theorem header (hz : Can s z) :
    Can s (fun x => (fields (z x)).1) ∧ Can s (fun x => (fields (z x)).2.1) ∧
      Can s (fun x => (fields (z x)).2.2.1) ∧ Can s (fun x => (fields (z x)).2.2.2) :=
  ⟨hz.unpair.1,hz.unpair.2.unpair.1,
    hz.unpair.2.unpair.2.unpair.1,hz.unpair.2.unpair.2.unpair.2⟩

end Can
end BSV2.Appendix.Gen
