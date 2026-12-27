import BSV2.AppendixCodedSum

/-! A capped implementation of all suffix and instruction widths used
while generating a large table from an already validated code. -/
namespace BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Frame X} {v i o n z : X → ℕ}

namespace Brief

theorem splitWidth (hv : Brief Γ v) (l : ℕ) : Brief Γ (fun x => v x/l*l) :=
  (hv.div (.const l)).mul (.const l)

theorem sparse (q : ℕ) (hv : Brief Γ v) (hz : Quick Γ z) :
    Clipped Γ z (fun x => sparseWidth q (v x)) :=
  (((hz.clip (.const q)).pow hv hz).pow hv hz).mul
    ((hz.clip hv.num).pow (hv.mul hv) hz) hz

theorem opWidth (q l : ℕ) (hv : Brief Γ v) (hz : Quick Γ z) :
    Clipped Γ z (fun x => opCount q (v x) l) := by
  have hh := hv.splitWidth l
  have ht := ((hz.clip hh.num).pow hv hz).mul ((hz.clip hv.num).pow hh hz) hz
  exact (hz.clip (.const (q*q))).add ((hv.sparse q hz).add ht hz) hz

theorem instructionWidth (q l : ℕ) (hv : Brief Γ v) (hi : Quick Γ i) (hz : Quick Γ z) :
    Clipped Γ z (fun x => instrCount q (v x) l (i x)) := by
  have hh := hi.add (.const 1)
  exact (hv.opWidth q l hz).mul (hz.clip (hh.mul hh)) hz

theorem tape (q l : ℕ) (hv : Brief Γ v) (hi : Quick Γ i) (ho : Brief Γ o)
    (hn : Brief Γ n) (hz : Quick Γ z) :
    Clipped Γ z (fun x => tapeWidth q (v x) l (i x) (o x) (n x)) := by
  let f := fun x j => tapeCount q (v x) l (o x) j (i x+n x-j)
  have h0 : Clipped Γ z (fun x => f x 0) :=
    (hz.clip ((hi.add hn.num).add (.const 1))).pow ho hz
  refine (hn.num.fold hn.short (fun x j => min (z x) (f x j))
    ⟨_,hz.wide,fun _ _ _ => min_le_left _ _⟩ h0 ?_).congr
    (fun x => by simp [f,tapeWidth])
  intro Y Δ g p j hj he hc
  have ht := ((hi.add hn.num).scope p).sub (hj.add (.const 1))
  have hz' := hz.scope p
  have hc' : Clipped Δ (fun y => z (g y)) (fun y => f (g y) (j y)) := hc
  refine (((hv.scope p).instructionWidth q l ht hz').mul hc' hz').congr ?_
  intro y
  have hh : i (g y)+n (g y)-j y=i (g y)+n (g y)-(j y+1)+1 := by
    have := he y;omega
  simp only [f,tapeCount,hh]

end Brief
end BSV2.Appendix.Gen.Emit
