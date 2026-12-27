import BSV2.Assigned

/-!
Apply a coded k-input circuit to r parallel vectors packed B at a time.
The last batch is zero padded. No change of k forces a repack.
-/
namespace BSV2.Row
open Finset
open Boundary (chunks lanes)
variable {R X Y Z : Type} [CommRing R] {m n r k a b H B : ℕ}

def batch (m : ℕ) (f : (X → R) → Y → R) (x : Fin m × X → R) (p : Fin m × Y) :=
  f (fun j => x (p.1,j)) p.2

omit [CommRing R] in
theorem batch_post (f : (X → R) → Y → R) (g : (Y → R) → Z → R) (m : ℕ) :
    batch m (fun x => g (f x)) = (fun x => batch m g (batch m f x)) := rfl

theorem batch_cost (m : ℕ) {f : (X → R) → Y → R} (h : Feasible f a) :
    Feasible (batch m f) (m*a) := by
  have hh := h.replicate (J:=Fin m)
  rw [Fintype.card_fin] at hh
  exact hh

def partInput (m : ℕ) (p : Fin n × Fin k × X) : Option (Fin m × X) :=
  if h : p.1.val*k+p.2.1.val < m then some (⟨_,h⟩,p.2.2) else none

def partOutput (hk : 0 < k) (hm : m ≤ n*k) (p : Fin m × Y) : Fin n × Fin k × Y :=
  (⟨p.1.val/k,(Nat.div_lt_iff_lt_mul hk).mpr (p.1.isLt.trans_le hm)⟩,
    ⟨p.1.val%k,Nat.mod_lt _ hk⟩,p.2)

theorem batch_pad (hk : 0 < k) (hm : m ≤ n*k) {f : (X → R) → Y → R}
    (h : Feasible (batch k f) a) : Feasible (batch m f) (n*a) := by
  have hg := ((batch_cost n h).pre (partInput m)).post (partOutput hk hm)
  apply hg.congr
  intro x p
  change f _ p.2 = f _ p.2
  congr 1
  funext i
  have he : p.1.val/k*k+p.1.val%k = p.1.val := by rw [Nat.mul_comm,Nat.div_add_mod]
  simp only [wires,partInput,partOutput,he,dite_eq_left p.1.isLt,read_some]

theorem pad_bound (hk : 0 < k) (hB : 0 < B) (r : ℕ) :
    chunks r B ≤ chunks r (k*B)*k := by
  rw [Boundary.chunk_minimal _ _ hB,Nat.mul_assoc]
  exact Boundary.chunk_cover r (Nat.mul_pos hk hB)

theorem packed_cost (hk : 0 < k) {f : (X → R) → Y → R} (h : Feasible (batch k f) a)
    (r b H : ℕ) :
    Feasible (batch (chunks r (lanes b H)) f) (chunks r (k*lanes b H)*a) :=
  batch_pad hk (pad_bound hk (Boundary.lanes_pos b H) r) h

def pick [DecidableEq X] (T : Finset X) (x : X → R) (i : X) := if i ∈ T then x i else 0

theorem pick_net [DecidableEq X] (T : Finset X) : Feasible (R:=R) (pick T) 0 := by
  apply (Feasible.copy (fun i => if i ∈ T then some i else none)).congr
  intro x i
  by_cases h : i ∈ T <;> simp [pick,wires,h]

theorem batch_pick [DecidableEq X] (m : ℕ) (T : Finset X) :
    Feasible (R:=R) (batch m (pick T)) 0 := by simpa using batch_cost m (pick_net (R:=R) T)

theorem pick_split [DecidableEq X] [Fintype X] (T : Finset X) (x : X → R) :
    pick T x + pick Tᶜ x = x := by
  funext i
  by_cases h : i ∈ T <;> simp [pick,h]

theorem pick_cancel [DecidableEq X] (T : Finset X) (x : X → R) :
    pick T (pick T x) = pick T x := by
  funext i
  by_cases h : i ∈ T <;> simp [pick,h]

theorem batch_pair [Fintype X] [Fintype Y] {f : (X → R) → Y → R} {g : (Y → R) → X → R}
    (h : ∀ x y, pairing (f x) y = pairing x (g y)) (x : Fin m × X → R) (y : Fin m × Y → R) :
    pairing (batch m f x) y = pairing x (batch m g y) := by
  rw [pairing,pairing,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  exact h (fun j => x (i,j)) (fun j => y (i,j))

theorem pick_pair [DecidableEq X] [Fintype X] (T : Finset X) (x y : X → R) :
    pairing (pick T x) y = pairing x (pick T y) := by
  unfold pairing
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [pick,hi]

theorem transpose_pair [Fintype X] [Fintype Y] (A : Matrix X Y R) (x : X → R) (y : Y → R) :
    pairing (A.transpose.mulVec x) y = pairing x (A.mulVec y) := by
  rw [Matrix.mulVec_transpose]
  exact (Matrix.dotProduct_mulVec x A y).symm

/-- From requested rows of the transposed operator to arbitrary input on those columns. -/
theorem columns [DecidableEq Y] [Fintype X] [Fintype Y] {A : Matrix X Y R} {T : Finset Y}
    (h : Feasible (batch m (Coding.selected A.transpose T)) a) :
    Feasible (batch m (fun y => A.mulVec (pick T y))) (2*a+m*Fintype.card Y) := by
  have he : m*Fintype.card Y = Fintype.card (Fin m × Y) := by simp
  rw [he]
  apply h.transpose
  refine batch_pair (fun x y => ?_)
  exact (pick_pair T (A.transpose.mulVec x) y).trans (transpose_pair A x (pick T y))

end BSV2.Row

