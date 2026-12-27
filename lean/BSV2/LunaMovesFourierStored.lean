import BSV2.AppendixPage
import BSV2.AppendixGenerate

/-! Reindexing changes the names of the wires, preserving every serialized word. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {K I I' O O' : Type} {q p n : ℕ}

def tensorOrder (l k : ℕ) [NeZero l] : (Fin k → Fin l) ≃ Fin (l^k) :=
  (vecEquiv l k).trans (planeOrder l k)

def relabelTable (P : DAG K I O) (u : I' ≃ I) (v : O' ≃ O) : DAG K I' O' :=
  (P.pre (some ∘ u.symm)).post v

theorem offset_relabel (c : I ≃ Fin p) (u : I' ≃ I) (a : Ref I) :
    RAM.Tape.offset (u.trans c) (a.bind (DAG.reroute (some ∘ u.symm))) =
      RAM.Tape.offset c a := by
  rcases a with _|(_|_)
  · rfl
  · simp [RAM.Tape.offset, DAG.reroute, Function.comp_def]
  · rfl

theorem field_relabel (r : K ≃ Fin q) (c : I ≃ Fin p) (u : I' ≃ I)
    (g : Gate K (I ⊕ ℕ)) (j : ℕ) :
    field r (u.trans c) (g.route (DAG.reroute (some ∘ u.symm))) j = field r c g j := by
  simp only [field, Gate.route, offset_relabel]

theorem datum_relabel (r : K ≃ Fin q) (c : I ≃ Fin p) (e : O ≃ Fin n)
    (P : DAG K I O) (u : I' ≃ I) (v : O' ≃ O) (span : ℕ) :
    datum r (u.trans c) (v.trans e) (relabelTable P u v) span = datum r c e P span := by
  funext i
  have hc : (relabelTable P u v).count = P.count := rfl
  simp only [datum, hc]
  by_cases hi : i < 4*P.count
  · simp only [hi, dite_true]
    exact field_relabel r c u _ _
  · simp only [hi, dite_false]
    by_cases ho : i-4*P.count < n
    · have hv (j : Fin n) : v ((v.trans e).symm j) = e.symm j := by simp
      simp only [ho, dite_true]
      change RAM.Tape.offset (u.trans c)
        ((P.output (v ((v.trans e).symm ⟨i-4*P.count,ho⟩))).bind
          (DAG.reroute (some ∘ u.symm))) = _
      simp only [hv, offset_relabel]
    · simp only [ho, dite_false]

theorem Stored.relabel {r : K ≃ Fin q} {c : I ≃ Fin p} {e : O ≃ Fin n}
    {P : DAG K I O} {w : Mem} {t span : ℕ} (h : Stored r c e P w t span)
    (u : I' ≃ I) (v : O' ≃ O) :
    Stored r (u.trans c) (v.trans e) (relabelTable P u v) w t span := by
  refine ⟨h.fit,?_⟩
  rw [datum_relabel]
  exact h.cells

theorem Stored.tensor {l k : ℕ} [NeZero l] [CommRing K] [DecidableEq K] (F : Phase K l) (T : Template K l)
    (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows) (r : K ≃ Fin q) {w : Mem} {t S : ℕ}
    (h : Stored r (planeOrder l k) (planeOrder l k) (compile F T hA hW k) w t S) :
    Stored r (tensorOrder l k) (tensorOrder l k) (tensorTable F T hA hW k) w t S := by
  exact h.relabel (vecEquiv l k) (vecEquiv l k)

end BSV2.Appendix.Gen.Emit





