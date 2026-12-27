import BSV2.AppendixPrediction

/-!
Uniform finite factor lists. Sorting is immaterial for a product of scalars.
Terms whose subset has the wrong cardinality are represented by a single zero.
-/
namespace BSV2.Appendix
open Finset
variable {K X : Type} [CommRing K] {l M b : ℕ}

noncomputable def termList (F : Phase K l) (β : Plane l M) (t : Term l M) :
    List (Plane l M → K) :=
  if t.2.card = t.1.val then
    (fun _ => weight F β t) :: t.2.toList.map (atomValue K β)
  else [fun _ => 0]

theorem termList_length (F : Phase K l) (β : Plane l M) (t : Term l M) :
    (termList F β t).length ≤ span M+1 := by
  unfold termList
  split
  · next he =>
    rw [List.length_cons,List.length_map,length_toList,he]
    exact t.1.isLt
  · simp

theorem termList_prod (F : Phase K l) (β k : Plane l M) (t : Term l M) :
    ((termList F β t).map fun g => g k).prod =
      weight F β t * ∏ a ∈ t.2, atomValue K β a k := by
  unfold termList
  split
  · rw [List.map_cons,List.prod_cons,List.map_map,
        ← List.prod_toFinset _ (nodup_toList t.2),toList_toFinset]
    rfl
  · next he => simp [weight,he]

def paddedFactor (P : List (X → K)) (i : ℕ) : X → K := P[i]?.getD (fun _ => 1)

theorem factor_product (P : List (X → K)) (x : X) (hb : P.length ≤ b) :
    (∏ i ∈ range b, paddedFactor P i x) = (P.map fun g => g x).prod := by
  induction P generalizing b with
  | nil => simp [paddedFactor]
  | cons f P ih =>
    cases b with
    | zero => simp at hb
    | succ b =>
      rw [prod_range_succ',List.map_cons,List.prod_cons,mul_comm]
      have h := ih (b:=b) (Nat.le_of_succ_le_succ hb)
      simp only [paddedFactor,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at h ⊢
      rw [h]

theorem prod_values [NeZero b] (f : ℕ → K) :
    (∏ r : ZMod b, f r.val) = ∏ i ∈ range b, f i := by
  refine prod_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective b h) ?_ (fun _ _ => rfl)
  intro i hi
  exact ⟨i,mem_univ _,ZMod.val_cast_of_lt (mem_range.mp hi)⟩

variable [NeZero l]

theorem termList_affine (F : Phase K l) (hM : 0 < M) (β : Plane l M)
    (t : Term l M) (g : Plane l M → K) (hg : g ∈ termList F β t) :
    Affine F g := by
  unfold termList at hg
  split at hg
  · rcases List.mem_cons.mp hg with rfl|hg
    · exact Affine.const F hM _
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
      exact affine_atom .. 
  · rw [List.mem_singleton.mp hg]
    exact Affine.zero .. 

theorem paddedFactor_affine (F : Phase K l) (hM : 0 < M) (β : Plane l M)
    (t : Term l M) (i : ℕ) :
    Affine F (paddedFactor (termList F β t) i) := by
  unfold paddedFactor
  cases he : (termList F β t)[i]? with
  | none => exact Affine.const F hM _
  | some g => exact termList_affine F hM β t g (List.mem_iff_getElem?.mpr ⟨i,he⟩)

theorem predictor_factors [NeZero b] (F : Phase K l) (hM : 0 < M)
    (hb : span M+1 ≤ b) (β : Plane l M) :
    ∃ A : Term l M → ZMod b → Plane l M → K,
      (∀ t r, Affine F (A t r)) ∧
      ∀ k, (∑ t, ∏ r, A t r k) = predictor F β k := by
  refine ⟨fun t r => paddedFactor (termList F β t) r.val,
    fun t r => paddedFactor_affine F hM β t _,fun k => ?_⟩
  rw [← prediction_terms]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_values (fun i => paddedFactor (termList F β t) i k),
    factor_product _ _ ((termList_length F β t).trans hb),termList_prod]

end BSV2.Appendix
