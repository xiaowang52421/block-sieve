import BSV2.SeedPolynomial

/-! Process all the required primes, including repeated factors of
the auxiliary order. Products in exponents are only specifications. -/
namespace BSV2.Seed
open Polynomial Supply
variable {p J D L : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]

def factors (p L : ℕ) :=
  List.replicate (Nat.clog (base p) (6*(L+1))) (base p) ++ (usable p L).sort (· ≤ ·)

theorem factors_prod (p L : ℕ) : (factors p L).prod = order p L := by
  rw [factors,List.prod_append,List.prod_replicate,sorted_prod]
  rfl

theorem factors_prime (p L q : ℕ) (h : q ∈ factors p L) : q.Prime ∧ q ≤ L+3 := by
  rcases List.mem_append.mp h with h|h
  · have he := (List.mem_replicate.mp h).2
    subst q
    exact ⟨base_prime _,(base_bounds p).2.trans (by omega)⟩
  · have hh := good ((Finset.mem_sort _).mp h)
    exact ⟨hh.1,hh.2.2.1.trans (by omega)⟩

noncomputable def assemble (p D : ℕ) [Fact p.Prime] : List ℕ → (ZMod p)[X]
  | [] => X-1
  | q::qs => next (assemble p D qs) D qs.prod q

theorem assemble_ok (qs : List ℕ) (hq : ∀ q ∈ qs, q.Prime)
    (hD : 0<D) (hc : Fintype.card K = p^D) (hd : qs.prod ∣ p^D-1) :
    Model K qs.prod (assemble p D qs) ∧ (assemble p D qs).natDegree ≤ D := by
  induction qs with
  | nil =>
    have hm : Model K 1 (X-1 : (ZMod p)[X]) :=
      ⟨by decide,1,IsPrimitiveRoot.one,(minpoly.one _ _).symm⟩
    refine ⟨hm,?_⟩
    rw [assemble,← C_1 (R:=ZMod p),natDegree_X_sub_C]
    exact hD
  | cons q qs ih =>
    rw [List.prod_cons,Nat.mul_comm] at hd
    obtain ⟨h,_⟩ := ih (fun r hr => hq r (.tail q hr)) ((dvd_mul_right ..).trans hd)
    rw [assemble,List.prod_cons,Nat.mul_comm]
    exact h.next_ok (hq _ (.head _)) hD hc hd

noncomputable def seed (p L : ℕ) [Fact p.Prime] :=
  assemble p (degree p L) (factors p L)

theorem seed_ok (hL : 0<L) :
    Model (GaloisField p (degree p L)) (order p L) (seed p L) ∧
      (seed p L).natDegree ≤ degree p L := by
  let _ := Fintype.ofFinite (GaloisField p (degree p L))
  have hD := (degree_bounds p hL).1
  have hc := GaloisField.card p _ hD.ne'
  rw [Nat.card_eq_fintype_card] at hc
  rw [seed,← factors_prod]
  exact assemble_ok _ (fun q h => (factors_prime p L q h).1) hD hc
    (by rw [factors_prod]; exact order_dvd hp.out _)

end BSV2.Seed
