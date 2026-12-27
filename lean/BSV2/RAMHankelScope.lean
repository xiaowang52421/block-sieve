import BSV2.RAMHankelReady

/-! Transfer read-only coefficients and input arrays through writes at higher addresses. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable {D : ∀ x, Data b (L x) (P x).inputs (M x)}

theorem Lookup.scope {W : ∀ x, Fin (P x).tags → ℕ → ZMod b} (h : Lookup Γ P cut W)
    (t : Live Γ Δ f) (h₀ : ∀ y, ∀ i < cut (f y), Δ.mem y i = Γ.mem (f y) i) :
    Lookup Δ (fun y => P (f y)) (fun y => cut (f y)) (fun y => W (f y)) :=
  fun _ _ g s e _ _ ct ci hi => h (t.trans s)
    (fun z i hi => (e z i hi).trans (h₀ (g z) i hi)) ct ci hi

theorem Ready.scope (h : Ready Γ P cut) (t : Live Γ Δ f)
    (h₀ : ∀ y, ∀ i < cut (f y), Δ.mem y i = Γ.mem (f y) i) :
    Ready Δ (fun y => P (f y)) (fun y => cut (f y)) :=
  ⟨h.inputs.scope t,h.outputs.scope t,h.tags.scope t,h.terms.scope t,h.span.scope t,h.count.scope t,
   fun _ _ _ s => h.fromIdx (t.trans s),fun _ _ _ s => h.toIdx (t.trans s),
   fun _ _ _ s => h.idx (t.trans s),h.pre.scope t h₀,h.core.scope t h₀,h.post.scope t h₀⟩

theorem Ready.width (h : Ready Γ P cut) : Frozen Γ (fun x => (P x).width) :=
  fun _ _ _ s => (Quick.const 2).mul (h.span s)

theorem Ready.size (h : Ready Γ P cut) (hm : Frozen Γ M) :
    Frozen Γ (fun x => (P x).size (M x)) := h.tags.mul hm

theorem read_below {q u a L Q U : ℕ} {x : Data b L Q U} (H : Vectors m a (Q:=Q) (U:=U) (b:=b) (L:=L) x)
    (h : Keeps q u m w) (ha : a+Q*U≤q) : Vectors w a x := by
  intro i j
  have r := Nat.add_lt_add_left (linear_lt i.isLt j.isLt) a
  rw [← Nat.add_assoc] at r
  rw [h _ (.inl (r.trans_le ha))]
  exact H i j

end BSV2.RAM.Hankel
