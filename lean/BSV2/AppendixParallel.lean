import BSV2.AppendixCan

/-! Parallel copies, arbitrary fixed linear mixing, and routing of row arrays. -/
namespace BSV2.Appendix
open Finset Matrix
variable {K E X A D : Type} [CommRing K] [CommRing E] [Algebra K E] {l v c m n : ℕ}
  [NeZero l] {I J O : ℕ → Type}

namespace Can
variable {F : Phase K l} {B : PowerVec K E c}

theorem stack [Fintype A] {g : A → Family I J E} {a : A → ℕ}
    (hg : ∀ j, Can F B v (g j) (a j)) :
    Can F B v (O:=fun f => A × J f)
      (fun f x p => g p.1 f x p.2) (∑ j, a j) := by
  unfold Can at hg
  choose C h using hg
  refine ⟨∑ j, C j,fun f T ht => ?_⟩
  have hu := B.cheap_many (f:=fun j => g j f)
    (a:=fun j => a j*(v^f/l^f)*(c*T) + C j*v^f) (fun j => h j f T ht)
  simp only [sum_add_distrib,← sum_mul] at hu
  exact hu

theorem copies {g : Family I J E} (hg : Can F B v g m) (A : Type) [Fintype A] :
    Can F B v (I:=fun f => A × I f) (O:=fun f => A × J f)
      (fun f x p => g f (fun i => x (p.1,i)) p.2) (Fintype.card A*m) := by
  have h := stack (I:=fun f => A × I f) (J:=J)
    (g:=fun j f x => g f (fun i => x (j,i))) (a:=fun _ => m)
    (fun j => hg.input (fun _ i => (j,i)))
  simpa only [sum_const,card_univ,smul_eq_mul] using h

theorem sum [Fintype A] [∀ f, Fintype (J f)] {g : A → Family I J E} {a : A → ℕ}
    (hs : LinearSize v J) (hg : ∀ j, Can F B v (g j) (a j)) :
    Can F B v (fun f x y => ∑ j, g j f x y) (∑ j, a j) := by
  obtain ⟨D,hd⟩ := hs
  unfold Can at hg
  choose C h using hg
  refine ⟨∑ j, (C j+D*c),fun f T ht => ?_⟩
  have hu := B.cheap_sum (f:=fun j => g j f)
    (a:=fun j => a j*(v^f/l^f)*(c*T) + C j*v^f) (fun j => h j f T ht)
  refine Feasible.mono hu ?_
  rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hd f)) _).trans_eq (by ring)

theorem weighted [∀ f, Fintype (J f)] (F : Phase K l) (B : PowerVec K E c)
    (hs : LinearSize v J) (w : ∀ f, J f → E) (s : ∀ f, J f → Option (I f)) :
    Can F B v (fun f x y => w f y * read x (s f y)) 0 := by
  obtain ⟨D,hd⟩ := hs
  exact zeroRate F B _ (C:=D) fun f =>
    ((Feasible.copy (s f)).mul (w f)).mono (by rw [zero_add]; exact hd f)

theorem scale [∀ f, Fintype (J f)] {g : Family I J E} (hg : Can F B v g m)
    (hs : LinearSize v J) (w : ∀ f, J f → E) :
    Can F B v (fun f x y => w f y * g f x y) m :=
  hg.seq (weighted (I:=J) F B hs w (fun _ y => some y))

theorem add [∀ f, Fintype (J f)] {g h : Family I J E} (hg : Can F B v g m)
    (hh : Can F B v h n) (hs : LinearSize v J) :
    Can F B v (fun f x y => g f x y + h f x y) (m+n) := by
  obtain ⟨D,hd⟩ := hs
  have he : Can F B v (I:=fun f => J f ⊕ J f) (O:=J)
      (fun _ x i => x (.inl i) + x (.inr i)) 0 := by
    refine zeroRate F B _ (C:=D) fun f => ?_
    exact ((Feasible.permute Sum.inl).add (Feasible.permute Sum.inr)).mono
      (by rw [zero_add,zero_add]; exact hd f)
  exact (hg.fork hh).seq he

theorem sub [∀ f, Fintype (J f)] {g h : Family I J E} (hg : Can F B v g m)
    (hh : Can F B v h n) (hs : LinearSize v J) :
    Can F B v (fun f x y => g f x y - h f x y) (m+n) := by
  exact (hg.add (hh.scale hs (fun _ _ => -1)) hs).congr fun _ _ _ => by
    simp only [neg_one_mul,sub_eq_add_neg]

/-- A bounded number of reads per output cell, with arbitrary fixed scalar weights. -/
theorem reads [Fintype A] [∀ f, Fintype (J f)] (F : Phase K l) (B : PowerVec K E c)
    (hs : LinearSize v J) (w : ∀ f, J f → A → E) (s : ∀ f, J f → A → Option (I f)) :
    Can F B v (fun f x y => ∑ a, w f y a * read x (s f y a)) 0 := by
  obtain ⟨D,hd⟩ := hs
  refine zeroRate F B _ (C:=Fintype.card A*D) fun f =>
    (Feasible.sparse_rows (fun _ => univ) (w f) (s f)).mono ?_
  rw [sum_const,card_univ,card_univ,smul_eq_mul,mul_comm (Fintype.card (J f)),mul_assoc]
  exact Nat.mul_le_mul_left _ (hd f)

end Can

def row (x : A × X → E) (j : A) (z : X) := x (j,z)
def column (x : A × X → E) (z : X) (j : A) := x (j,z)

def mix [Fintype A] (M : X → Matrix D A E) (x : A × X → E) (p : D × X) :=
  (M p.2).mulVec (column x p.2) p.1

theorem can_mix [Fintype A] [Fintype D] [Fintype X]
    (F : Phase K l) (B : PowerVec K E c) (M : ∀ f, Columns f X → Matrix D A E) :
    Can F B (Fintype.card X) (I:=Batch A X) (O:=Batch D X) (fun f => mix (M f)) 0 :=
  Can.reads F B (batchSize D X) (fun f p a => M f p.2 p.1 a) (fun _ p a => some (a,p.2))

end BSV2.Appendix
