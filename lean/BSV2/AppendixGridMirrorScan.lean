import BSV2.AppendixGridMirrorRows

/-! Build a signed score alphabet and both chunk masks from the original
row table. The distinct target pairing need not be available physically. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G F N B r a t c i j : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)] {d ell h g : ℕ}

def scanRegs (s : Mem) (G r a F t : ℕ) (neg : Bool) (h g d j ell N : ℕ) :=
  frame s [G,r,a,F,t,neg.toNat,h,g,d,j,ell,N]

def scan := Cmd.seq (.call [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5] rows)
  (.seq (.call [reg 0,reg 1,reg 4,reg 3,reg 6] book)
    (.call [reg 6,reg 7,reg 0,reg 8,reg 9,reg 10,reg 11] Score.select))

def scanTime (G F N : ℕ) := 36+time G F+bookTime G F+Score.selectTime N G

def scanSize (G F N : ℕ) := G*F+extent G F+2*G+N

noncomputable def weights (M : ∀ i, Sync.Match (I i)) (neg : Bool) :=
  signed (Score.signs (pairs M)) neg

theorem scan_ok (s : Mem) (neg : Bool) (Q : Pairs I) (hx : Rows C M m r a F c)
    (hd : 0<d) (hj : j<G/d) (hN : 0<total I) (hF : F≤B) (hc : c≤t)
    (ht : t+G*F≤h) (hh : h+extent G F≤g) (hb : Score.ceiling ell G≤B)
    (ho : Score.cutAt g G (total I)≤B) :
    ∃ w, Cmd.Runs m (scanRegs s G r a F t neg h g d j ell (total I))
        B (scanTime G F (total I)) w scan ∧
      Keeps t (Score.cutAt g G (total I)-t) m w ∧ Score.Marks (chunk G d j) w g ∧
      Mask (Layout.restrictTo C Q (eligible_hits (weights M neg) (chunk G d j) ell))
        w (Score.maskAt g G) (Score.cutAt g G (total I)) := by
  let f := scanRegs s G r a F t neg h g d j ell (total I)
  have h₁ := hx.arities.room
  have h₂ := hx.room
  have h₃ := chunk_end hd hj
  have h₄ := hj.trans_le (Nat.div_le_self G d)
  have h₅ := (Score.ceiling_le ell G).2.1.trans hb
  have h₆ := ho
  unfold Score.cutAt Score.maskAt at h₆
  obtain ⟨u,hu,ku,hr⟩ := rows_ok (B:=B) f neg hx hc (by omega)
  obtain ⟨v,hv,kv,ha⟩ := book_ok f hr ht (hh.trans (by omega)) hF hN (by omega)
  obtain ⟨w,hw,kw,hm,hout⟩ := Score.select_ok Q f ha hd hj hh hb ho
  have aᵣ (z : Mem) (i y : ℕ) (he : f i=y) (hy : y≤B) := slot_ok z i (s:=f) he hy
  have cG (z : Mem) := aᵣ z 0 G rfl (by omega)
  have cr (z : Mem) := aᵣ z 1 r rfl (by omega)
  have ct (z : Mem) := aᵣ z 4 t rfl (by omega)
  have ch (z : Mem) := aᵣ z 6 h rfl (by omega)
  have cd : d≤G := by
    have he := Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hj)
    omega
  have args₁ : Args m f B 12 [G,r,a,F,t,neg.toNat] [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5] :=
    .cons (cG m) (.cons (cr m) (.cons (aᵣ m 2 a rfl (by omega))
      (.cons (aᵣ m 3 F rfl hF) (.cons (ct m)
        (.cons (aᵣ m 5 neg.toNat rfl (neg.toNat_le.trans (by omega))) .nil)))))
  have args₂ : Args u f B 10 [G,r,t,F,h] [reg 0,reg 1,reg 4,reg 3,reg 6] :=
    .cons (cG u) (.cons (cr u) (.cons (ct u) (.cons (aᵣ u 3 F rfl hF) (.cons (ch u) .nil))))
  have args₃ : Args v f B 14 [h,g,G,d,j,ell,total I] [reg 6,reg 7,reg 0,reg 8,reg 9,reg 10,reg 11] :=
    .cons (ch v) (.cons (aᵣ v 7 g rfl (by omega)) (.cons (cG v)
      (.cons (aᵣ v 8 d rfl (by omega)) (.cons (aᵣ v 9 j rfl (by omega))
        (.cons (aᵣ v 10 ell rfl h₅) (.cons (aᵣ v 11 (total I) rfl (by omega)) .nil))))))
  refine ⟨w,(Cmd.seq_ok (Cmd.call_ok args₁ hu) (Cmd.seq_ok (Cmd.call_ok args₂ hv)
    (Cmd.call_ok args₃ hw))).mono ?_,?_,hm,?_⟩
  · unfold scanTime
    omega
  · intro i hi
    unfold Score.cutAt Score.maskAt at hi
    rw [kw _ (by omega),kv _ (by omega),ku _ (by omega)]
  · unfold weights
    rw [← signs_orient]
    exact hout

end BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
