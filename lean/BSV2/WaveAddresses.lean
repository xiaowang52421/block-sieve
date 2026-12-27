import BSV2.LongTable

/-! Physical words for the long transforms. The lower row digit splits into a
word number and a slot. All addressed rows, including the last, are in range. -/
namespace BSV2.Wave
open Finset FourierData
open Boundary (chunks)
variable {n S B : ℕ} {P : Layout S}

abbrev Level (n : ℕ) := Fin (H n+3)
abbrev WordIx (P : Layout S) (B : ℕ) := Fin (chunks P.r B) × Fin P.N × Fin P.e
abbrev Site (n : ℕ) (P : Layout S) (B : ℕ) := Level n × Fin B × WordIx P B

def high (w : Fin (P.len n)) : Level n :=
  ⟨w.val/P.r,(Nat.div_lt_iff_lt_mul P.lanesPos).mpr (by rw [Nat.mul_comm]; exact w.isLt)⟩

def low (w : Fin (P.len n)) : Fin P.r := ⟨w.val%P.r,Nat.mod_lt _ P.lanesPos⟩

def slot (hB : 0 < B) (w : Fin (P.len n)) : Fin B := ⟨(low w).val%B,Nat.mod_lt _ hB⟩

def line (hB : 0 < B) (w : Fin (P.len n)) : Fin (chunks P.r B) :=
  ⟨(low w).val/B,(Nat.div_lt_iff_lt_mul hB).mpr
    ((low w).isLt.trans_le (Boundary.chunk_cover _ hB))⟩

def site (hB : 0 < B) (z : Frequencies n P) : Site n P B :=
  (high z.2.1,slot hB z.2.1,line hB z.2.1,z.1,z.2.2)

theorem recover (hB : 0 < B) (w : Fin (P.len n)) :
    (slot hB w).val + B*(line hB w).val + P.r*(high w).val = w.val := by
  change (low w).val%B+B*((low w).val/B)+P.r*(w.val/P.r) = _
  rw [Nat.mod_add_div]
  exact Nat.mod_add_div ..

theorem site_inj (hB : 0 < B) : Function.Injective (site (n:=n) (P:=P) hB) := by
  rintro ⟨k,w,a⟩ ⟨l,v,c⟩ h
  simp only [site,Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,h₃,rfl,rfl⟩ := h
  have hw : w = v := Fin.ext (by
    rw [← recover hB w, h₁,h₂,h₃, recover])
  rw [hw]

structure Tags (n S : ℕ) where
  label : ℕ → ℕ
  pos : 0 < S
  bounded : ∀ i ∈ initial n.sqrt, label i/S ≤ H n + 2
  sparse : ∀ j, (layers n S label j).card ≤ 2^(j+1)

def first (L : Labels n S) : Tags n S :=
  ⟨L.A,L.posS,fun _ h => L.high_A h,L.support_A⟩
def last (L : Labels n S) : Tags n S :=
  ⟨L.C,L.posS,fun _ h => L.high_C h,L.support_C⟩

namespace Tags
variable (A : Tags n S) (P : Layout S)

def column (i : ℕ) : Fin P.N :=
  ⟨P.c (A.label i), by have := P.cs_lt A.pos (A.label i) (A.label i) (A.label i); omega⟩

def entries (j : ℕ) := (layers n S A.label j).image (A.column P)

def address (i : Small n) : Frequencies n P :=
  (A.column P i.val,⟨P.lane (A.label i.val),P.lane_lt (A.bounded _ i.property)⟩,
    ⟨P.a (A.label i.val), by have := P.as_lt (A.label i.val) (A.label i.val) (A.label i.val); omega⟩)

theorem level (i : Small n) :
    (high (A.address P i).2.1).val = A.label i.val/S := by
  change (P.u (A.label i.val) + P.r*(A.label i.val/S))/P.r = _
  rw [Nat.add_mul_div_left _ _ P.lanesPos,Nat.div_eq_of_lt (P.u_small _),Nat.zero_add]

theorem hit (i : Small n) : (A.address P i).1 ∈
    A.entries P (high (A.address P i).2.1).val := by
  rw [A.level]
  exact mem_image_of_mem _ (mem_filter.mpr ⟨i.property,rfl⟩)

theorem thin (j : ℕ) : (A.entries P j).card * 2^(deficit P.N j) ≤ P.N := by
  let I := (A.entries P j).image Fin.val
  have he : I.card = (A.entries P j).card := card_image_of_injective _ Fin.val_injective
  rw [← he]
  exact deficit_bound I (he.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _)))
    (he.le.trans (card_image_le.trans (A.sparse _)))

end Tags
end BSV2.Wave
