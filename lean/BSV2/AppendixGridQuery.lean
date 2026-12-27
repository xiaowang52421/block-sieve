import BSV2.AppendixGridProbe

/-!
Each address yields exactly three preprocessing values: origin key,
cube width and internal rank. A radix-one Horner scan computes sums.
-/
namespace BSV2.Appendix.Gen.Emit.Radix
open Finset

theorem sum_digits {G : ℕ} (x : Fin G → ℕ) :
    number (fun _ => 1) x = ∑ i, x i := by
  induction G with
  | zero => simp [number]
  | succ G ih =>
    rw [number,one_mul,Fin.sum_univ_succ]
    exact congrArg (x 0 + ·) (ih (Fin.tail x))

theorem suffix_nonexpanding {G : ℕ} {a : Fin G → ℕ}
    (h : ∀ i, 1 ≤ a i) (x : Fin G → ℕ) (r : ℕ) :
    suffix a x r ≤ number a x := by
  induction G generalizing r with
  | zero => exact le_rfl
  | succ G ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [suffix,number]
      exact (ih (a:=Fin.tail a) (fun i => h i.succ) (Fin.tail x) r).trans
        ((Nat.le_mul_of_pos_left _ (h 0)).trans (Nat.le_add_left ..))

end BSV2.Appendix.Gen.Emit.Radix

namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}

inductive Query where
  | root | width | rank

namespace Query
variable (q : Query) (D : Layout I) (x : Address I)

def radix (i : Fin G) : ℕ :=
  match q with
  | root => Radix.sizes I i
  | width => 1
  | rank => 2^(label D.letters D.pairs i (x i) 1)

def element (i : Fin G) : ℕ :=
  label D.letters D.pairs i (x i) (match q with
    | root => 0
    | width => 1
    | rank => 2)

def value := Radix.number (q.radix D x) (q.element D x)

theorem radix_pos (i : Fin G) : 1 ≤ q.radix D x i := by
  cases q with
  | root => exact Nat.zero_lt_of_lt (D.letters i (x i)).isLt
  | width => exact le_rfl
  | rank => exact Nat.one_le_two_pow

theorem root_key : root.value D x = D.tagKey (cubes D.pairs x).1 := rfl

theorem width_eq : width.value D x = dim D.pairs (cubes D.pairs x).1 :=
  Radix.sum_digits _

theorem rank_eq : rank.value D x = D.inside x := rfl

theorem volume_le : 2^(width.value D x) ≤ total I := by
  rw [width_eq]
  exact Bank.cube_le D.pairs _

theorem key_lt : root.value D x < total I :=
  (D.code (D.originAt (cubes D.pairs x).1)).isLt

theorem rank_lt : rank.value D x < 2^(width.value D x) := by
  rw [width_eq]
  exact (localCode D.pairs (cubes D.pairs x).1 (cubes D.pairs x).2).isLt

theorem value_lt : q.value D x < total I := by
  cases q with
  | root => exact key_lt D x
  | width => exact Nat.lt_two_pow_self.trans_le (volume_le D x)
  | rank => exact (rank_lt D x).trans_le (volume_le D x)

def current (r : ℕ) := Radix.suffix (q.radix D x) (q.element D x) (G-r)

theorem current_lt (r : ℕ) : q.current D x r < total I :=
  (Radix.suffix_nonexpanding (q.radix_pos D x) _ _).trans_lt (q.value_lt D x)

theorem start : q.current D x 0 = 0 := Radix.suffix_end ..

theorem finish : q.current D x G = q.value D x := by
  rw [current,Nat.sub_self,Radix.suffix_zero,value]

theorem next (i : Fin G) :
    q.current D x (i.val+1) =
      q.element D x i.rev + q.radix D x i.rev*q.current D x i.val := by
  have hi := i.isLt
  have h₁ : G-(i.val+1) = i.rev.val := by rw [Fin.val_rev]
  have h₂ : G-i.val = i.rev.val+1 := by rw [Fin.val_rev];omega
  rw [current,current,h₁,h₂,Radix.suffix_step]

end Query
end BSV2.Appendix.Gen.Emit.Grid
