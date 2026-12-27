import BSV2.CodeCost

/-! Simultaneous row selection over R. No assumption that a tensor product of
extension rings is a field. Each scan is performed on individual base coordinates. -/
namespace BSV2.Coding
open Finset Matrix
variable {E R I O : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {k s c u a : ℕ} (B : PowerVec R E c)

def encodeAll (z : Fin s → E) (x : Fin k × I → R) (p : I × Fin s × Fin c) :=
  sampleCode B z (fun j => x (j,p.1)) p.2

theorem encodeAll_cost [Fintype I] {z : Fin s → E} (h : Feasible (sampleCode (k:=k) B z) a) :
    Feasible (I:=Fin k × I) (encodeAll B z) (Fintype.card I*a) := by
  have h' := (h.replicate (J:=I)).input (fun p : I × Fin k => p.swap)
  exact h'

variable [Fintype I]

theorem encode_linear (z : Fin s → E) (M : I → R) (x : Fin k × I → R) (j : Fin s) (r : Fin c) :
    ∑ i, M i * encodeAll B z x (i,j,r) =
    sampleCode B z (fun t => ∑ i, M i * x (t,i)) (j,r) := by
  have he : eval z (algebraMap R E ∘ (fun t => ∑ i, M i * x (t,i))) j =
      ∑ i, algebraMap R E (M i) * eval z (algebraMap R E ∘ (fun t => x (t,i))) j := by
    unfold eval
    simp only [Function.comp_apply,map_sum,map_mul,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  unfold sampleCode PowerVec.pack
  rw [he,B.encode_sum]
  exact sum_congr rfl (fun i _ => (B.encode_scale _ (M i) r).symm)

variable [DecidableEq O]

def selected (M : Matrix O I R) (T : Finset O) (x : I → R) (i : O) :=
  if i ∈ T then M.mulVec x i else 0

abbrev Scans (s c : ℕ) (O : Type) := Fin s × Fin c × O

def scanAll (M : Matrix O I R) (H : Fin s → Finset O)
    (x : I × Fin s × Fin c → R) (p : Scans s c O) :=
  selected M (H p.1) (fun i => x (i,p.1,p.2.1)) p.2.2

theorem scanAll_cost {M : Matrix O I R} {H : Fin s → Finset O} {cost : Fin s → ℕ}
    (h : ∀ j, Feasible (selected M (H j)) (cost j)) :
    Feasible (scanAll (c:=c) M H) (c * ∑ j, cost j) := by
  let f (j : Fin s) (x : I × Fin s × Fin c → R) (p : Fin c × O) :=
    selected M (H j) (fun i => x (i,j,p.1)) p.2
  have hf (j : Fin s) : Feasible (f j) (Fintype.card (Fin c)*cost j) :=
    ((h j).replicate (J:=Fin c)).input (fun v : Fin c × I => (v.2,j,v.1))
  have hg := Feasible.blocks f _ hf
  rw [← mul_sum,Fintype.card_fin] at hg
  exact hg

theorem capture (z : Fin s → E) (M : Matrix O I R) (H : Fin s → Finset O)
    (x : Fin k × I → R) (j : Fin s) (r : Fin c) (o : O) (h : o ∈ H j) :
    scanAll M H (encodeAll B z x) (j,r,o) =
      sampleCode B z (fun t => M.mulVec (fun i => x (t,i)) o) (j,r) := by
  rw [scanAll,selected,ite_eq_left h]
  exact encode_linear B z (M o) x j r

end BSV2.Coding

