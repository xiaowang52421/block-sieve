import BSV2.AppendixFlatten

/-! A concrete batch rule for each admissible choice of fixed parameters. -/
set_option synthInstance.maxSize 2048
namespace BSV2.Appendix
open Finset
variable {K : Type} [CommRing K] {l M b p ν a T t : ℕ}

theorem terms_value (l M : ℕ) : terms l M = (span M+1)*2^(M*l) := by
  rw [terms,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

theorem rowCount_pos (hl : 0 < l) (hb : 0 < b) (M : ℕ) : 0 < rowCount l M b := by
  unfold rowCount
  positivity

theorem streamCount_pos (hl : 0 < l) (hb : 0 < b) (M a t : ℕ) :
    0 < streamCount l M a t b := Nat.mul_pos (rowCount_pos hl hb M) (by positivity)

variable [hlp : Fact l.Prime] [Fact p.Prime]

theorem fixed_rule_given [NeZero b] (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l)
    (P : Lift K (Rows l M b) b)
    (hM : 0 < M) (hm : (M:ZMod l)=1) (hb : span M+1 ≤ b)
    (ht : l*T % p^(ν+1+a) = 1) (t : ℕ) :
    Rule F (dimensions l M a t) (streamCount l M a t b*P.rank) (calls l p ν M a t T b*P.rank) := by
  have h1 : Many F P.basis (Streams l M a t b) (allKernel F M (Ambient l a t))
      (calls l p ν M a t T b) := concrete_kernel F B hl hpl P hM hm hb ht t
  have h2 := (many_full h1).rule
  rw [coords_card,aux_card,streams_card] at h2
  exact h2

theorem fixed_rule (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l)
    (hM : 0 < M) (hm : (M:ZMod l)=1)
    (ht : l*T % p^(ν+1+a) = 1) (t : ℕ) :
    ∃ c : ℕ, 0 < c ∧ Rule F (dimensions l M a t)
      (streamCount l M a t (period l M)*c) (calls l p ν M a t T (period l M)*c) := by
  have hb := period_lower hlp.out.two_le M
  have : NeZero (period l M) := ⟨((Nat.succ_pos _).trans_le hb).ne'⟩
  have := B.nontrivial
  obtain ⟨P⟩ := lift_exists (J:=Rows l M (period l M)) F hl M
  exact ⟨P.rank,P.pos,fixed_rule_given F B hl hpl P hM hm hb ht t⟩

def groups (l a t : ℕ) := l*(2^t)^((l-1)*a)+1

theorem groups_mod (l a t : ℕ) : (groups l a t:ZMod l) = 1 := by
  rw [groups,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]

theorem groups_pos (l a t : ℕ) : 0 < groups l a t := Nat.succ_pos _

def blockWidth (l a t : ℕ) := dimensions l (groups l a t) a t

noncomputable def blockRows (l a t : ℕ) :=
  streamCount l (groups l a t) a t (period l (groups l a t))

noncomputable def blockCalls (l p ν a t T : ℕ) :=
  calls l p ν (groups l a t) a t T (period l (groups l a t))

theorem template_rule (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l)
    (ht : l*T % p^(ν+1+a) = 1) (t : ℕ) :
    ∃ c : ℕ, 0 < c ∧ Rule F (blockWidth l a t)
      (blockRows l a t*c) (blockCalls l p ν a t T*c) :=
  fixed_rule F B hl hpl (groups_pos ..) (groups_mod ..) ht t

end BSV2.Appendix
