import BSV2.AppendixTrailFold

/-! The count of any suffix is queried by adding the instruction
counts in a backward loop. In each step the template code is decoded
by the bounded forward loop. -/
namespace BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Frame X}
  {K : Type} [CommRing K] [DecidableEq K] {l q : ℕ} [NeZero l] {r : K ≃ Fin q}
  {A B : X → Type} [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  {n : X → ℕ} {a : ∀ x, A x ≃ Fin (Fintype.card (A x))} {w : ∀ x, B x ≃ Fin (n x)}
  {S : ∀ x, Trail l r (a x) (w x)}
  {k : X → ℕ} {P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x))} {F : Phase K l}

structure Child (Γ : Frame X) (a : ∀ x, A x ≃ Fin (Fintype.card (A x)))
    (r : K ≃ Fin q) (F : Phase K l) (k : X → ℕ)
    (P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x))) : Prop where
  width : Brief Γ k
  volume : Wide Γ (fun x => Fintype.card (A x)^k x)
  table : Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x)) P
  good : ∀ x, (P x).Good (dft F)

omit [DecidableEq K] [∀ x, DecidableEq (A x)] in
theorem Child.scope {Y : Type} {Δ : Frame Y} {f : Y → X} (h : Child Γ a r F k P) (t : View Γ Δ f) :
    Child Δ (fun y => a (f y)) r F (fun y => k (f y)) (fun y => P (f y)) :=
  ⟨h.width.scope t,t.wide h.volume,h.table.scope t,fun _ => h.good _⟩

namespace OnTrail

theorem chunk (h : OnTrail Γ S) (b : Child Γ a r F k P) :
    Quick Γ (fun x => Fintype.card (A x)^k x) :=
  h.alphabet.num.power b.width b.volume

theorem widthBound (h : OnTrail Γ S) (b : Child Γ a r F k P) :
    Wide Γ (fun x => ((S x).dim+(S x).len) * Fintype.card (A x)^k x) :=
  (h.dim.num.wide.add h.len.num.wide).mul b.volume

theorem countBound (h : OnTrail Γ S) (b : Child Γ a r F k P) :
    Wide Γ (fun x => (S x).len * Fintype.card (A x)^k x * ((P x).count+1)) :=
  (h.len.num.wide.mul b.volume).mul (b.table.count.wide.add (.const 1))

theorem advanceCount (S : ∀ x, Trail l r (a x) (w x)) (P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x)))
    (x : X) (i : ℕ) :
    (((S x).advance i).block (P x)).count ≤
      (S x).len * Fintype.card (A x)^k x * ((P x).count+1) := by
  apply (Trail.block_le ..).trans
  rw [Trail.advance_len]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem finish (h : OnTrail Γ S) (b : Child Γ a r F k P) (hz : ∀ x, (S x).len=0) :
    Indexed Γ r (fun x => (S x).index (k x))
      (fun x => prodCode (w x) (wordCode (a x) (k x))) (fun x => (S x).block (P x)) := by
  let e := fun x => (S x).output (hz x)
  have hu : Coded Γ (fun x => funCode (w x) (optCode (S x).order)) e :=
    h.body.congr (fun x => ((S x).end_code (hz x)).2.symm)
  have ht := h.chunk b
  refine (Indexed.wire (s:=fun x i => getWire (e x i.1) i.2) (h.dim.num.mul ht)
    (h.outputs.num.mul ht) ?_).congr (fun x => ((S x).block_done (P x) (hz x)).symm)
  intro Y Δ f p i hi
  have hy := Coded.fst hi (ht.scope p)
  have hx := (hu.scope p).atArg hy (p.short h.outputs.short) ((h.dim.num.add (.const 1)).scope p)
  exact hx.getWire (Coded.snd hi (ht.scope p)) (ht.scope p)

variable [Fintype K]

theorem instr (h : OnTrail Γ S) (b : Child Γ a r F k P) (hp : ∀ x, 0 < (S x).len) :
    Indexed Γ r (fun x => (S x).index (k x))
      (fun x => ((S x).next (hp x)).index (k x))
      (fun x => (S x).instr (P x) (hp x)) :=
  Indexed.instruction (h.head hp) h.dim.num h.alphabet b.width b.volume b.table

theorem count (h : OnTrail Γ S) (b : Child Γ a r F k P) :
    Quick Γ (fun x => ((S x).block (P x)).count) := by
  refine h.fold (fun x T => (T.block (P x)).count)
    (h.countBound b) (fun x i _ => advanceCount S P x i) ?_ ?_
  · intro Y Δ f p T ht hz
    exact (ht.finish (b.scope p) hz).count
  · intro Y Δ f p T ht hp hv
    have hi := (ht.instr (b.scope p) hp).count
    exact (hi.add hv).congr (fun y => by rw [(T y).block_step _ (hp y)];rfl)

end OnTrail
end BSV2.Appendix.Gen.Emit
