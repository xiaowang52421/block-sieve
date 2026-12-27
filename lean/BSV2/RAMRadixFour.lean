import BSV2.RAMWorkMatrix

/-! Physical addresses shared by row storage and the two transpose
buffers. The same quotient operations recover the four indices. -/
namespace BSV2.RAM.RowMem
variable {m n r e : ℕ}

abbrev Axis4 (m n r e : ℕ) := Fin m × Fin n × Fin r × Fin e

def number (x : Axis4 m n r e) : Fin (m*n*r*e) :=
  digit (digit (digit x.1 x.2.1) x.2.2.1) x.2.2.2

def parts (i : Fin (m*n*r*e)) : Axis4 m n r e :=
  (i.divNat.divNat.divNat,i.divNat.divNat.modNat,i.divNat.modNat,i.modNat)

theorem parts_number (x : Axis4 m n r e) : parts (number x)=x := by
  simp only [number,parts,(digit_split ..).1,(digit_split ..).2]

theorem number_parts (i : Fin (m*n*r*e)) : number (parts i)=i := by
  simp only [number,parts,digit_join]

end BSV2.RAM.RowMem

namespace BSV2.Appendix.Gen.Emit.Quick
open RAM.RowMem
variable {X : Type} {Γ : Frame X} {m n r e : X → ℕ}

theorem parts4 {i : ∀ x, Fin (m x*n x*r x*e x)}
    (hi : Quick Γ (fun x => (i x).val)) (hn : Quick Γ n) (hr : Quick Γ r) (he : Quick Γ e) :
    Quick Γ (fun x => (parts (i x)).1.val) ∧
    Quick Γ (fun x => (parts (i x)).2.1.val) ∧
    Quick Γ (fun x => (parts (i x)).2.2.1.val) ∧
    Quick Γ (fun x => (parts (i x)).2.2.2.val) := by
  obtain ⟨q,a⟩ := hi.splitDigit (i:=i) he
  obtain ⟨p,k⟩ := q.splitDigit (i:=fun x => (i x).divNat) hr
  obtain ⟨j,u⟩ := p.splitDigit (i:=fun x => (i x).divNat.divNat) hn
  exact ⟨j,u,k,a⟩

theorem combine4 {z : ∀ x, Axis4 (m x) (n x) (r x) (e x)}
    (hj : Quick Γ (fun x => (z x).1.val)) (hu : Quick Γ (fun x => (z x).2.1.val))
    (hd : Quick Γ (fun x => (z x).2.2.1.val)) (ha : Quick Γ (fun x => (z x).2.2.2.val))
    (hn : Quick Γ n) (hr : Quick Γ r) (he : Quick Γ e) :
    Quick Γ (fun x => (number (z x)).val) :=
  (((((hj.mul hn).add hu).mul hr).add hd).mul he).add ha

end BSV2.Appendix.Gen.Emit.Quick
