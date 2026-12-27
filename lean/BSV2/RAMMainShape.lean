import BSV2.RAMMainState

/-! All row-loop parameters are available from the actual ports. -/
namespace BSV2.RAM.Main
open Wave Boundary Cost Appendix.Gen.Emit
open Recovery (context block gap)
variable {b p d i : ℕ} [hp : Fact p.Prime]

namespace Job
noncomputable section

theorem size : Wide (frame p d b) (fun x => x.n) :=
  (Bound.identity (frame p d b).words).mono fun _ => Nat.le_add_right ..

theorem bitSpace (c : ℕ) : Wide (frame p d b) (fun x => 2^(c*x.lanes)) := by
  have u : Wide (frame p d b) (fun x => 2^(p^(d+1)*x.lanes)) :=
    (Gen.Case.span p 8 (p^(d+1))).map toCase fun _ => rfl
  have h : Wide (frame p d b) (fun x => 2^x.lanes) :=
    u.mono fun _ => Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) (two p d)))
  exact (h.raised c).congr fun _ => by rw [Nat.mul_comm c,pow_mul]

theorem exponent : Frozen (frame p d b) level := by
  apply Frozen.reg 3 _ (fun _ => rfl)
  apply size.mono
  intro x
  have hl : x.lanes ≤ H x.n := Planes.lanes_height ..
  exact Nat.lt_two_pow_self.le.trans (hl.trans x.height_bound)

theorem width : Frozen (frame p d b) lanes := by
  have h : Wide (frame p d b) lanes :=
    size.mono fun x => (Planes.lanes_height ..).trans x.height_bound
  exact fun _ _ _ t => (exponent t).twoPow (t.wide h)

theorem shape : RowMem.Shape (frame p d b) (fun x => x.n) lanes P := by
  have hs : Wide (frame p d b) (fun x => x.S) := size.mono fun x => x.size_le
  have hw := (Bound.const 33).mul hs
  have e (x : Job p d b) : x.P.e ≤ 33*x.S ∧ x.P.r ≤ 33*x.S ∧ x.P.N ≤ 33*x.S :=
    RowMem.fields (x.ok.design d).lengthHi
  exact ⟨.reg 5 (size.mono fun _ => Nat.sqrt_le_self _) (fun _ => rfl),
    .reg 6 (size.mono height_bound) (fun _ => rfl),.reg 8 hs (fun _ => rfl),width,
    .reg 1 (hw.mono fun x => (e x).2.2) (fun _ => rfl),
    .reg 2 (hw.mono fun x => (e x).2.1) (fun _ => rfl),
    .reg 0 (hw.mono fun x => (e x).1) (fun _ => rfl),fun _ => lanes_pos ..⟩

theorem gapAt (i : ℕ) : Frozen (frame p d b) (atBlock i) := by
  have hg : Frozen (frame p d b) (fun x => gap x.n) := by
    intro Y Δ f t
    have u := address (p:=p) (d:=d) (b:=b) (by decide : 1<14) t
    have v := address (by decide : 0<14) t
    exact (u.sub v).congr fun _ => by simp [atBlock,block]
  have h := (address (p:=p) (d:=d) (b:=b) (by decide : 0<14)).add ((Frozen.const i).mul hg)
  exact fun _ _ _ t => (h t).congr fun _ => by simp [atBlock,block]

end
end Job
end BSV2.RAM.Main
