import BSV2.AppendixIndexedLayer

/-!
Every validated instruction has an efficient query for each gate and
output. The recursive call is a query on a shorter table, supplied by
the memory invariant during generation.
-/
namespace BSV2.Appendix.Gen.Emit
variable {X K : Type} [CommRing K] [Fintype K] [DecidableEq K] {Γ : Frame X}
  {A I : X → Type} [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  {l q : ℕ} [NeZero l] {n k : X → ℕ} {r : K ≃ Fin q}
  {a : ∀ x, A x ≃ Fin (Fintype.card (A x))} {e : ∀ x, I x ≃ Fin (n x)}
  {P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x))}
  {g : ∀ x, Instr K (A x) l (I x)}

namespace Indexed

theorem expand (hg : Operand Γ r a e g) (hn : Quick Γ n)
    (hm : Brief Γ (fun x => Fintype.card (A x))) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => Fintype.card (A x)^k x))
    (h : Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x)) P) :
    Indexed Γ r (fun x => prodCode (e x) (wordCode (a x) (k x)))
      (fun x => wordCode (a x) (k x)) (fun x => expandGate (a x) (P x) (g x)) := by
  have ht := hm.num.power hk hw
  have hb := hn.mul ht
  have hi := Wire.getWire (s:=fun x => wordCode (a x) (k x)) hg.left ht
  apply (hg.op.opTag hm).indexed
  intro Y Δ f p tag
  rcases tag with ⟨z,hz,hc⟩|⟨z,hz,hc⟩|⟨z,hz,hc⟩
  · let G := fun y (i : Columns (k (f y)) (A (f y))) =>
      (⟨(z y).1,getWire (g (f y)).2.1 i,(z y).2,getWire (g (f y)).2.2 i⟩ :
        Gate K (Batch (I (f y)) (A (f y)) (k (f y))))
    refine (Indexed.layer (s:=fun y => wordCode (a (f y)) (k (f y)))
      (hb.scope p) (ht.scope p) G ?_).congr
      (fun y => by simp only [expandGate,hz,G])
    intro Z Ξ u w i h'
    have ha : Scalar Δ r (fun y => (z y).1) := hc.fst (.const q)
    have hb' : Scalar Δ r (fun y => (z y).2) := hc.snd (.const q)
    let j := p.trans w
    exact ⟨ha.scope w,hb'.scope w,hi j h',
      (hg.right.scope j).getWire h' (ht.scope j)⟩
  · have hs := Indexed.sparse (P:=z) hc (hm.scope p) (hk.scope p) (p.wide hw)
    exact (hs.pre (hb.scope p) (hi.scope p)).congr (fun _ => by simp only [expandGate,hz])
  · have hs := Indexed.axis (s:=z) hc (hm.scope p) (hk.scope p) (p.wide hw) (h.scope p)
    exact (hs.pre (hb.scope p) (hi.scope p)).congr (fun _ => by simp only [expandGate,hz])

theorem instruction (hg : Operand Γ r a e g) (hn : Quick Γ n)
    (hm : Brief Γ (fun x => Fintype.card (A x))) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => Fintype.card (A x)^k x))
    (h : Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x)) P) :
    Indexed Γ r (fun x => prodCode (e x) (wordCode (a x) (k x)))
      (fun x => prodCode (optCode (e x)) (wordCode (a x) (k x)))
      (fun x => useGate (a x) (P x) (g x)) := by
  have hs := Indexed.expand hg hn hm hk hw h
  have ht := hs.retain hs.inputs (Wire.identity _).some
  exact ht.post ((hn.add (.const 1)).mul hs.outputs) (Wire.chooseRow hn hs.outputs)

end Indexed
end BSV2.Appendix.Gen.Emit
