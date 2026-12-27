import BSV2.AppendixProductProject

/-! Addressing for a Stockham stage. At a split n=A*m the logical
row number is p*n + k*A + a, with m frequencies and A residues. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a : ℕ}
abbrev Grid (R : Type) := ℕ → ℕ → R

def slot (n A p k a : ℕ) := p*n+k*A+a
def freq (n A i : ℕ) := i%n/A
def residue (n A i : ℕ) := i%n%A
def prior (n A l i j : ℕ) :=
  slot n (A*l) (i/n) (freq n A i%(n/(A*l))) (residue n A i+A*j)
def angle (n A i j : ℕ) := A*(freq n A i*j)

variable {A : ℕ}

theorem split_pos (hn : n=A*m) (h : 0<n) : 0<A ∧ 0<m := by
  rw [hn] at h
  exact ⟨Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩

theorem slot_local (hn : n=A*m) (hk : k<m) (ha : a<A) :
    k*A+a < n := by
  have h := Nat.mul_le_mul_left A hk
  rw [Nat.mul_succ,Nat.mul_comm A k] at h
  omega

theorem slot_lt (hn : n=A*m) (hp : p<q) (hk : k<m) (ha : a<A) :
    slot n A p k a < q*n := by
  have h := Nat.mul_le_mul_right n hp
  rw [Nat.succ_mul] at h
  have := slot_local hn hk ha
  unfold slot
  omega

theorem split_slot (p : ℕ) (hn : n=A*m) (hk : k<m) (ha : a<A) :
    slot n A p k a / n = p ∧ freq n A (slot n A p k a)=k ∧
      residue n A (slot n A p k a)=a := by
  have hi := slot_local hn hk ha
  have h := Nat.zero_lt_of_lt hi
  have ha' := Nat.zero_lt_of_lt ha
  unfold slot freq residue
  rw [Nat.add_assoc,Nat.mul_comm p n,Nat.mul_add_div h,Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi,Nat.mul_comm k A,Nat.mul_add_div ha',Nat.div_eq_of_lt ha,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
  exact ⟨rfl,rfl,rfl⟩

theorem slot_split (hn : n=A*m) (h : 0<n) (hi : i<q*n) :
    i/n<q ∧ freq n A i<m ∧ residue n A i<A ∧ slot n A (i/n) (freq n A i) (residue n A i)=i := by
  obtain ⟨hA,_⟩ := split_pos hn h
  have hi' : i%n<m*A := (Nat.mod_lt _ h).trans_eq (by rw [hn,mul_comm])
  refine ⟨(Nat.div_lt_iff_lt_mul h).mpr hi,(Nat.div_lt_iff_lt_mul hA).mpr hi',
    Nat.mod_lt _ hA,?_⟩
  unfold slot freq residue
  rw [Nat.add_assoc,Nat.mul_comm _ A,Nat.div_add_mod,Nat.mul_comm,Nat.div_add_mod]

theorem source_slot (p : ℕ) (hn : n=A*(m*l)) (hk : k<m*l) (ha : a<A) :
    prior n A l (slot n A p k a) j = slot n (A*l) p (k%m) (a+A*j) ∧
      angle n A (slot n A p k a) j = A*(k*j) := by
  obtain ⟨h₁,h₂,h₃⟩ := split_slot p hn hk ha
  have hA := Nat.zero_lt_of_lt ha
  obtain ⟨_,hl⟩ := split_pos rfl (Nat.zero_lt_of_lt hk)
  have h₄ : n/(A*l)=m := by
    rw [show n=m*(A*l) by rw [hn];ring,Nat.mul_div_cancel _ (Nat.mul_pos hA hl)]
  simp only [prior,angle,h₁,h₂,h₃,h₄,and_self]

theorem residue_lt (ha : a<A) (hj : j<l) : a+A*j < A*l := by
  have h := Nat.mul_le_mul_left A hj
  rw [Nat.mul_succ] at h
  omega

theorem prior_lt (hn : n=A*(m*l)) (h : 0<n) (hi : i<q*n) (hj : j<l) :
    prior n A l i j < q*n := by
  obtain ⟨hp,hk,ha,he⟩ := slot_split hn h hi
  conv => lhs;rw [← he,(source_slot _ hn hk ha).1]
  have hm := Nat.zero_lt_of_lt hk
  exact slot_lt (m:=m) (by rw [hn];ring) hp (Nat.mod_lt _ (split_pos rfl hm).1) (residue_lt ha hj)

theorem angle_lt (A : ℕ) (h : 0<n) (i : ℕ) (hj : j<l) :
    angle n A i j < n*l := by
  have hk : A*freq n A i < n :=
    (Nat.mul_div_le _ _).trans_lt (Nat.mod_lt _ h)
  unfold angle
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right j hk.le).trans_lt (Nat.mul_lt_mul_of_pos_left hj h)


end BSV2.Appendix.Product
