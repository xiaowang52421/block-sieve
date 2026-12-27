import BSV2.Scatter

/-! Gate-by-gate transposition with a sharp count, independent of fan-out. -/
namespace BSV2
open Finset
variable {R I O : Type} [CommRing R]

namespace Net

def back [DecidableEq I] (g : Gate R I) : Net R (Option I) I :=
  ((bump (g.left.map some) none g.a).seq (bump (g.right.map some) none g.b)).post some

theorem update_pair [Fintype I] [DecidableEq I] (x : I → R) (y : Option I → R)
    (u : Option I) (a : R) :
    pairing x (fun i => (bump (u.map some) none a).run y (some i)) =
    pairing x (fun i => y (some i)) + read x u * (a*y none) := by
  have he (i : I) : u.map some = some (some i) ↔ u=some i := by cases u <;> simp
  simp only [run_bump, he]
  exact pair_bump .. 

theorem back_pair [Fintype I] [DecidableEq I] (g : Gate R I) (x : I → R) (y : Option I → R) :
    pairing (g.next x) y = pairing x ((back g).run y) := by
  have hn : (bump (g.left.map some) none g.a).run y none = y none := by
    rw [run_bump]
    cases g.left <;> simp
  rw [back,run_post,run_seq]
  change _ = pairing x (fun i => (bump _ _ g.b).run _ (some i))
  rw [update_pair,hn,update_pair]
  unfold pairing
  rw [Fintype.sum_option]
  simp only [Gate.next_keep,Gate.next_gate,Gate.run]
  ring

@[simp] theorem size_back [DecidableEq I] (g : Gate R I) : (back g).size = 2 := by
  rw [back,size_post,size_seq]
  rfl

/-- An explicit enumeration avoids the need to generate a Fintype table inside the circuit. -/
def adj {I : Type} [DecidableEq I] [DecidableEq O] (P : Net R I O) (l : List O) :
    Net R O I :=
  match P with
  | .finish s => (scatter s l).post Sum.inl
  | .gate g p => (p.adj l).seq (back g)

theorem adj_size (P : Net R I O) : ∀ [DecidableEq I] [DecidableEq O] (l : List O),
    (P.adj l).size = 2*P.size + l.length := by
  induction P with
  | finish => intros; rw [adj,size_post,size_scatter,size]; omega
  | gate g p ih => intros; rw [adj,size_seq,size_back,ih,size]; omega

theorem adj_pair (P : Net R I O) : ∀ [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (l : List O), l.toFinset = univ → l.Nodup → ∀ (x : I → R) (y : O → R),
    pairing (P.run x) y = pairing x ((P.adj l).run y) := by
  induction P with
  | finish s =>
    intro _ _ _ _ l hu hl x y
    rw [adj,run_post]
    exact (show pairing ((finish s).run x) y = (l.map (fun o => read x (s o)*y o)).sum from
      by rw [← List.sum_toFinset _ hl,hu]; rfl).trans (scatter_left s l x y).symm
  | gate g p ih =>
    intro _ _ _ _ l hu hl x y
    rw [adj,run_seq,run,ih l hu hl,back_pair]

noncomputable def transpose [Fintype O] (P : Net R I O) : Net R O I := by
  classical
  exact P.adj univ.toList

theorem transpose_size [Fintype O] (P : Net R I O) :
    P.transpose.size = 2*P.size + Fintype.card O := by
  classical
  rw [transpose,adj_size,length_toList,card_univ]

theorem transpose_pair [Fintype I] [Fintype O] (P : Net R I O) (x : I → R) (y : O → R) :
    pairing (P.run x) y = pairing x (P.transpose.run y) := by
  classical
  exact P.adj_pair _ (toList_toFinset _) (nodup_toList _) x y

end Net

/-- A bound on actual binary gates. No matrix-rank proxy. -/
def Feasible (f : (I → R) → O → R) (budget : ℕ) : Prop :=
  ∃ P : Net R I O, P.run = f ∧ P.size ≤ budget

theorem pairing_ext [Fintype I] {x y : I → R} (h : ∀ a : I → R, pairing a x = pairing a y) :
    x = y := by
  classical
  funext i
  have hh := h (fun j => if i=j then 1 else 0)
  simpa [pairing,ite_mul] using hh

theorem Feasible.transpose [Fintype I] [Fintype O] {f : (I → R) → O → R}
    {g : (O → R) → I → R} {k : ℕ} (hf : Feasible f k)
    (he : ∀ x y, pairing (f x) y = pairing x (g y)) :
    Feasible g (2*k+Fintype.card O) := by
  obtain ⟨P,hP,hk⟩ := hf
  refine ⟨P.transpose, ?_, by rw [Net.transpose_size]; omega⟩
  funext y
  apply pairing_ext
  intro x
  rw [← Net.transpose_pair,hP,he]

end BSV2

