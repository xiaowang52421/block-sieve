import BSV2.LocalBudget

/-! Restrict scalar circuits on a free extension of rank c to a base ring.
Every weighted two-input gate becomes at most 2 c² scalar gates. -/
namespace BSV2.PowerVec
open Finset
variable {R E I O : Type} [CommRing R] [CommRing E] [Algebra R E] {c k : ℕ}

variable (B : PowerVec R E c)

def rho (a : E) (i j : Fin c) := B.encode (a * B.T^j.val) i

theorem rho_apply (a : E) (x : Fin c → R) (i : Fin c) :
    (∑ j, B.rho a i j * x j) = B.encode (a * B.decode x) i := by
  rw [decode,mul_sum, B.encode_sum]
  apply sum_congr rfl
  intro j _
  rw [show a*(algebraMap R E (x j)*B.T^j.val) =
    algebraMap R E (x j)*(a*B.T^j.val) by ac_rfl, B.encode_scale,mul_comm]
  rfl

def lookup (i : Option I) (j : Fin c) := i.map (fun k => (k,j))

theorem get_decoded (i : Option I) (x : I × Fin c → R) :
    B.decode (wires (lookup i) x) = read (B.unpack x) i := by
  cases i with
  | none => simp [wires,lookup,decode]
  | some => rfl

theorem gate_leg (a : E) (i : Option I) :
    Feasible (fun x => B.encode (a * read (B.unpack x) i)) (c*c) := by
  have h := (Feasible.matrix (B.rho a)).pre (lookup i)
  rw [Fintype.card_fin] at h
  apply h.congr
  intro x j
  rw [B.rho_apply, B.get_decoded]

theorem gate_eval (g : Gate E I) :
    Feasible (fun x => B.encode (g.run (B.unpack x))) (2*c^2) := by
  let Q (i : Fin c) := fun j : Fin c ⊕ Fin c => Sum.elim (B.rho g.a i) (B.rho g.b i) j
  let S := Sum.elim (lookup (c:=c) g.left) (lookup g.right)
  have h := (Feasible.matrix Q).pre S
  rw [Fintype.card_sum,Fintype.card_fin] at h
  refine (h.mono (by nlinarith)).congr ?_
  intro x i
  rw [Fintype.sum_sum_type, Gate.run,encode_add]
  change (∑ j, B.rho g.a i j * wires (lookup g.left) x j) +
    (∑ j, B.rho g.b i j * wires (lookup g.right) x j) = _
  rw [B.rho_apply,B.rho_apply,B.get_decoded,B.get_decoded]

theorem gate_next (g : Gate E I) : B.cheap (g.next) (2*c^2) := by
  obtain ⟨P,hP,hk⟩ := B.gate_eval g
  let sel (o : Option I × Fin c) : (I × Fin c) ⊕ Fin c :=
    match o.1 with
    | none => Sum.inr o.2
    | some i => Sum.inl (i,o.2)
  refine ⟨(P.retain some).post sel,?_, by simpa using hk⟩
  funext x o
  rw [Net.run_post,Net.run_retain,hP,Function.comp_apply]
  obtain ⟨(_|i),j⟩ := o
  · rfl
  · exact (congrFun (B.pack_unpack x) (i,j)).symm

theorem wire_cost (s : O → Option I) : B.cheap (wires s) 0 := by
  let v (i : O × Fin c) := lookup (s i.1) i.2
  refine (Feasible.copy v).congr ?_
  intro x i
  change wires (lookup (s i.1)) x i.2 = B.encode (read (B.unpack x) (s i.1)) i.2
  rw [← B.get_decoded,B.encode_decode]

theorem unfold_net (P : Net E I O) : B.cheap P.run (2*c^2*P.size) := by
  induction P with
  | finish s =>
    rw [Net.size,mul_zero]
    exact B.wire_cost s
  | gate g p ih =>
    have h := B.cheap_seq (B.gate_next g) ih
    refine Feasible.mono ?_ (show 2*c^2+2*c^2*p.size ≤ 2*c^2*(p.size+1) by ring_nf;exact le_rfl)
    exact h

theorem expand_net {f : (I → E) → O → E} (h : Feasible f k) : B.cheap f (2*c^2*k) := by
  obtain ⟨P,rfl,hk⟩ := h
  exact Feasible.mono (B.unfold_net P) (Nat.mul_le_mul_left _ hk)

end BSV2.PowerVec

