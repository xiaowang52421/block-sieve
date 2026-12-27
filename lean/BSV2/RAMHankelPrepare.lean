import BSV2.RAMHankelScope
import BSV2.RAMHankelWrite

/-! Construct both real polynomial input arrays, including zero padding and reversed coefficients. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable {D : ∀ x, Data b (L x) (P x).inputs (M x)}
variable [NeZero b]

theorem first (h : Ready Γ P cut) (ha : Frozen Γ a) (hm : Frozen Γ M)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) (hc : ∀ x, cut x≤a x)
    (hz : Frozen Γ src) (hd : ∀ x, Vectors (Γ.mem x) (src x) (D x))
    (he : ∀ x, src x+(P x).inputs*M x ≤ a x) :
    Work Γ (fun x => (P x).size (M x)*(P x).width)
      (fun x w => Keeps (a x) ((P x).size (M x)*(P x).width) (Γ.mem x) w ∧
        Vectors w (a x) ((P x).first (D x))) := by
  refine write ha (h.size hm).num h.width ?_
  intro Y Δ f t i j ci cj H
  obtain ⟨ct,cg⟩ := ci.splitDigit (i:=i) (hm t)
  have cw := h.pre t (fun y r hr => H y r (.inl (hr.trans_le (hc _))))
    (t:=fun y => (i y).divNat) ct cj (fun y => (j y).isLt)
  refine PackedQuery.casesOn (cj.less (h.count t)) ?_ ?_
  · intro Z Θ g v hj
    let r z : Fin (P (f (g z))).count := ⟨_,hj z⟩
    have tt := t.trans v.live
    have cr := h.fromIdx tt (t:=fun z => (i (g z)).divNat) (i:=r) (ct.scope v) (cj.scope v)
    have cv := read (A:=fun z => D (f (g z)))
      (i:=fun z => (P (f (g z))).atInput (i (g z)).divNat (r z))
      (j:=fun z => (i (g z)).modNat) (hz tt) (hm tt) (tt.wide hs) cr (cg.scope v)
      (fun z => by rw [v.memory]; exact read_below (hd _) (H (g z)) (he _))
    have cs := PackedQuery.broadcast (hl tt) (tt.wide hs)
      (r:=fun z => (P (f (g z))).pre (i (g z)).divNat (j (g z)).val) (cw.scope v)
    exact (PackedQuery.binary (hl tt) (tt.wide hs) (·*·) cs cv).congr
      fun z => by simp only [Plan.first,hj z,↓reduceDIte]; rfl
  intro Z Θ g v hj
  exact (PackedQuery.blank (hl (t.trans v.live)) ((t.trans v.live).wide hs)).congr
    fun z => by simp only [Plan.first,hj z,↓reduceDIte]

theorem second (h : Ready Γ P cut) (ha : Frozen Γ a) (hm : Frozen Γ M)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) (hc : ∀ x, cut x≤a x) :
    Work Γ (fun x => (P x).size (M x)*(P x).width)
      (fun x w => Keeps (a x) ((P x).size (M x)*(P x).width) (Γ.mem x) w ∧
        Vectors w (a x) ((P x).second (L x) (M x))) := by
  refine write ha (h.size hm).num h.width ?_
  intro Y Δ f t i j ci cj H
  have ct := (ci.splitDigit (i:=i) (hm t)).1
  refine PackedQuery.broadcast (hl t) (t.wide hs)
    (r:=fun y => (P (f y)).core (i y).divNat ((P (f y)).width-1-(j y).val)) ?_
  exact h.core t (fun y r hr => H y r (.inl (hr.trans_le (hc _))))
    (t:=fun y => (i y).divNat) ct (((h.width t).sub (.const 1)).sub cj)
    (fun y => by have := (j y).isLt; omega)

end BSV2.RAM.Hankel
