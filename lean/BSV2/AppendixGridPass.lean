import BSV2.AppendixGridDispatchRun

/-! A full in-place row transform. Only the selected V words are
moved. All axis-dependent work was confined to preprocessing. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]

def passTime (P : Bank.Plan b) (D : Layout I) :=
  permTime D.V + (16+visits P D+(8+permTime D.V))

theorem passTime_eq (P : Bank.Plan b) (D : Layout I) :
    passTime P D = 33+34*D.V+∑ j ∈ D.tags, P.unitTime (dim D.pairs j) := by
  unfold passTime permTime visits
  ring

theorem pass_ok [NeZero b] (h : Inside P D B L a d R) (hp : P.Sound)
    (s : Mem) (p : Bool) (hl : Ledger D m o)
    (ho : o+storage (total I) ≤ u) (ht : P.stop ≤ u) (hu : u+D.V ≤ a)
    (hr : P.ready m) (A : PowerVec (ZMod b) E e) (x : Coding.Cell I e → V b L) (j : Fin e)
    (hx : Row D false m u (fun y => x (y,j))) :
    ∃ w, Cmd.Runs m (passRegs s D.V D.M L P.base o (total I) u a d p)
        B (passTime P D) w (pass P.driver) ∧
      Bank.Protect a (d-a+R) u D.V m w ∧ P.ready w ∧ Ledger D w o ∧
      Row D false w u (fun y => action D.pairs A p x (y,j)) := by
  let tail := frame s [D.M,L,P.base,d,p.toNat,widthAt o (total I),offsetAt o (total I)]
  let f := passRegs s D.V D.M L P.base o (total I) u a d p
  have ha := h.data
  have hd := h.fits
  have h₀ : o+storage (total I) ≤ a := by omega
  obtain ⟨m₁,h₁,k₁,v₁⟩ := permute_ok tail false hl h.space h₀ (by omega) (by omega)
    (Or.inl hu) hx
  have hr₁ := hp.stable hr k₁ h.stop
  have hl₁ := hl.left k₁ h₀
  obtain ⟨m₂,h₂,k₂,hr₂,hl₂,v₂⟩ := dispatch_ok h hp f p hl₁ h₀ hr₁ A x j v₁
  obtain ⟨w,h₃,k₃,v₃⟩ := permute_ok f true hl₂ h.space ho (by omega) (by omega)
    (Or.inr hu) v₂
  have run₂ := Cmd.call_ok (passArgs h hp s m₁ p ho hu).1 h₂
  have run₃ := Cmd.call_ok (passArgs h hp s m₂ p ho hu).2 h₃
  refine ⟨w,Cmd.seq_ok h₁ (Cmd.seq_ok run₂ run₃),?_,hp.stable hr₂ k₃ ht,hl₂.left k₃ ho,v₃⟩
  intro i hi hj
  rw [k₃ _ hj,k₂ _ (by omega) (by omega),k₁ _ (by omega)]

end BSV2.Appendix.Gen.Emit.Grid
