import BSV2.AppendixGridScoreScan

/-! Source and target layers can use different pairings. Only the
physical alphabet encodings must agree. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score

noncomputable def scored (C : Radix.Letters I) (T : Pairs I) (J : Finset (Fin G)) :=
  Layout.restrictTo C T (eligible_all J)

noncomputable def target (C : Radix.Letters I) (T Q : Pairs I) (J : Finset (Fin G))
    (l : ℕ) := Layout.restrictTo C Q (eligible_hits (signs T) J l)

def ceiling (l G : ℕ) := 4096*(G+1)*(G+l+1)

theorem ceiling_le (l G : ℕ) :
    4096 ≤ ceiling l G ∧ l ≤ ceiling l G ∧ G*G ≤ ceiling l G ∧
    4096*G*(l+1) ≤ ceiling l G := by
  unfold ceiling
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Nat.zero_le G,Nat.zero_le l,
    Nat.zero_le (G*l),Nat.zero_le (G*G)]

theorem safe (d G l : ℕ) (hd : d ≤ G) (hb : ceiling l G ≤ B) :
    4096 ≤ B ∧ l ≤ B ∧ G*G ≤ B ∧ 4096*d ≤ B ∧ threshold l d ≤ B := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ceiling_le l G
  have hm := (Nat.mul_le_mul_right (l+1) (Nat.mul_le_mul_left 4096 hd)).trans (h₄.trans hb)
  unfold threshold
  rw [Nat.mul_add, Nat.mul_one] at hm
  exact ⟨h₁.trans hb,h₂.trans hb,h₃.trans hb,by omega,by omega⟩

def hit := Expr.save (op .sub scan (reg 3)) (op .lt (reg 5) (op .mul (reg 0) (reg 0)))

theorem hit_ok (ha : Axes (scored C T J) m h g c)
    (hc : c ≤ B) (hn : total I ≤ B) (hb : ceiling l G ≤ B)
    (hs : s 0=(scored C T J).siteKey x) (hm : s 1=h) (hu : s 2=g)
    (hg : s 3=G) (hv : s 4=threshold l J.card) :
    Runs m s B (13+G*87) (if x ∈ hits (signs T) J l then 1 else 0) hit := by
  have hgj := (card_le_univ J).trans_eq (Fintype.card_fin _)
  obtain ⟨h₁,_,hh,_,ht⟩ := safe J.card G l hgj hb
  have hG : G ≤ B := (Nat.le_add_left ..).trans (ha.gates.trans hc)
  have hs' := scan_ok ha hc hn hs hm hu hg
  have hd := sub_ok hs' (Expr.slot_ok m 3 hg hG)
  let a := amount (SparseCount.restrict T J) x
  let f := push s a
  have hr := amount_le (SparseCount.restrict T J) x
  have h₀ := Expr.slot_ok m 0 (s:=f) (x:=a) rfl (hr.trans hG)
  have h₅ := Expr.slot_ok m 5 (s:=f) (x:=threshold l J.card) hv ht
  have h₂ := mul_ok h₀ h₀ ((Nat.mul_le_mul hr hr).trans hh)
  have he := lt_ok h₅ h₂ (by omega)
  simp only [a,test_iff] at he
  exact (Expr.save_ok hd he).mono (by omega)

def hitRegs (s : Mem) (h g G b v N : ℕ) := frame s [h,g,G,b,v,N]
def hitFill := stream 4 5 hit
def hitTime (N G : ℕ) := 3+N*(13+G*87+7)

theorem hitFill_ok (Q : Pairs I) (s : Mem) (hx : Axes (scored C T J) m h g c)
    (hc : c ≤ v) (hv : v+total I ≤ B) (hb : ceiling l G ≤ B) :
    ∃ w, Cmd.Runs m (hitRegs s h g G (threshold l J.card) v (total I)) B
        (hitTime (total I) G) w hitFill ∧
      Keeps v (total I) m w ∧ Mask (target C T Q J l) w v (v+total I) := by
  let u := hitRegs s h g G (threshold l J.card) v (total I)
  let f := fun i => if hi : i<total I then
    if (scored C T J).code.symm ⟨i,hi⟩ ∈ hits (signs T) J l then 1 else 0 else 0
  have step (i : ℕ) (hi : i<total I) (z : Mem) (hz : Keeps v i m z) (_ : ArrayAt z v i f) :
      Runs z (push u i) B (13+G*87) (f i) hit := by
    have hw := hx.transfer (w:=z) (fun j hj => hz j (Or.inl (hj.trans_le hc)))
    have he : (scored C T J).siteKey ((scored C T J).code.symm ⟨i,hi⟩) = i := by
      rw [Layout.siteKey,Equiv.apply_symm_apply]
    simp only [f,hi,dite_true]
    exact hit_ok hw (by omega) (by omega) hb he.symm rfl rfl rfl rfl
  obtain ⟨w,hw,hk,hv'⟩ := stream_data (s:=u) (i:=4) (j:=5) hv rfl rfl f step
  refine ⟨w,hw,hk,le_rfl,fun x => ?_⟩
  have hi : (scored C T J).siteKey x < total I := Fin.isLt _
  change w (v+(scored C T J).siteKey x) = if x ∈ hits (signs T) J l then 1 else 0
  rw [hv' _ hi]
  simp only [f,Fin.isLt,dite_true,Layout.siteKey,Fin.eta,Equiv.symm_apply_apply]

end Score
end BSV2.Appendix.Gen.Emit.Grid
