import BSV2.AppendixScriptRelabel

/-! Existence of one finite script with a verifiable contraction margin.
Every script gate has coefficients in K. Both the independent row count
and the number of axis calls include the full extension rank. -/
set_option synthInstance.maxSize 2048
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K E X J I : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l n c p ν a t T j M b : ℕ} {F : Phase K l}

theorem flatten [Fintype X] (B : PowerVec K E c) {A : Matrix X X K}
    (h : Built F B (X:=X) (I:=J) (O:=J)
      (fun f => along (Spectrum.extend (algebraMap K E) A f)) n) :
    Applies F (J × Fin c) A (n*c) := by
  refine Has.congr h ?_
  intro f x i z
  rw [expand,Spectrum.extend,power_map]
  exact lift_along B (power A f) (fun y => x (y.1.1,y.2) y.1.2) i.1 z i.2

variable [hlp : Fact l.Prime] [Fintype I] [DecidableEq I] [Fintype J]

theorem paired_script (h : Applies F J (chirp F I 1) n) :
    Applies F J (paired F I) n := by
  let e := Equiv.prodComm (Vec l I) (Vec l I)
  have h0 := h.reindex e (Equiv.refl _)
  rw [undo_chirp]
  rw [Equiv.coe_refl] at h0
  exact (h0.before (thin_diagonal F _)).after (thin_diagonal F _)

theorem full_script (h : Applies F J (allKernel F M I) n) :
    Applies F J (chars F (Coordinates M I)) n := by
  have h' := paired_script (Applies.unwrap h)
  rw [paired_chars] at h'
  exact Applies.unwrap h'

theorem canonical (h : Applies F J (chars F I) n) :
    Applies F (Fin (Fintype.card J)) (chars F (Fin (Fintype.card I))) n := by
  let e := (Fintype.equivFin I).symm
  let u := e.arrowCongr (Equiv.refl (ZMod l))
  have h1 := (h.rows (Fintype.equivFin J).symm).relab u
  have he : (chars F I).submatrix u u = chars F (Fin (Fintype.card I)) := by
    ext y x
    change χ F (dot (u y) (u x)) = χ F (dot y x)
    exact congrArg (χ F) (Equiv.sum_comp e.symm (fun i => y i*x i))
  rwa [he] at h1

variable [hpp : Fact p.Prime]

theorem script_given [NeZero b] (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (P : Lift K (Rows l M b) b)
    (hM : 0 < M) (hm : (M:ZMod l)=1) (hb : span M+1 ≤ b)
    (ht : l*T % p^(ν+1+a) = 1) (t : ℕ) :
    Applies F (Fin (streamCount l M a t b*P.rank)) (chars F (Fin (dimensions l M a t)))
      (calls l p ν M a t T b*P.rank) := by
  have hs := canonical (full_script (flatten P.basis (generate_kernel F B hl hpl P hM hm hb ht t)))
  rw [Fintype.card_prod _ (Fin P.rank),Fintype.card_fin,coords_card,aux_card,streams_card] at hs
  exact hs

theorem script_exists (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (j : ℕ) :
    ∃ A W σ, 2 ≤ A ∧ 1 ≤ W ∧ Saved A W σ j ∧
      Applies F (Fin W) (chars F (Fin A)) σ := by
  let a := 2*j+1
  let T := chooseCopies hpp.out hpl ν a
  let t := chooseBits l p ν T j
  let M := groups l a t
  let b := period l M
  have hb := period_lower hlp.out.two_le M
  have hp : 0 < b := (Nat.succ_pos _).trans_le hb
  have : NeZero b := ⟨hp.ne'⟩
  have := B.nontrivial
  obtain ⟨P⟩ := lift_exists (J:=Rows l M b) F hl M
  have hc := script_given F B hl hpl P (groups_pos ..) (groups_mod ..) hb
    (chooseCopies_ok hpp.out hpl ν a) t
  have hs := template_saves hlp.out.two_le (by omega : l ≤ 3) (chooseBits_ok l p ν T j)
  have hw : 0 < blockRows l a t := streamCount_pos hlp.out.pos hp _ _ _
  exact ⟨_,_,_,width_two ..,Nat.mul_pos hw P.pos,hs.scale P.rank,hc⟩

end BSV2.Appendix.Gen
