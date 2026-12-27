import BSV2.ListedGridMonoRows

/-! Re-usable verified writers. Every invocation must preserve the entire earlier prefix, and later writes cannot invalidate the returned data. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

def Writes (Γ : Scope A) (R t M : A → ℕ) (p : A → ℕ → Mem → Prop) :=
  Task Γ.toFrame R (fun x w =>
    Kept (Γ.mem x) (t x) w ∧ Saved (t x+M x) (p x (t x)) w)

def Writer (Γ : Scope A) (R M : A → ℕ) (p : A → ℕ → Mem → Prop) :=
  ∀ {Y : Type} {Δ : Scope Y} {f : Y → A}, Link Γ Δ f →
    ∀ {s : Y → ℕ}, Read Δ s → (∀ y, Δ.free y≤s y) →
    Writes Δ (R ∘ f) s (M ∘ f) (p ∘ f)

variable {p r : A → ℕ → Mem → Prop} {Y : Type} {Δ : Scope Y} {f : Y → A}

theorem Writer.start (hp : Writer Γ R M p) (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x) :
    Writes Γ R t M p := hp (.refl Γ) ht he

theorem Writer.scope (hp : Writer Γ R M p) (u : Link Γ Δ f) :
    Writer Δ (R ∘ f) (M ∘ f) (p ∘ f) := by
  intro Z Θ g s t ht he
  exact hp (u.trans s) ht he

theorem Writer.weaken (hp : Writer Γ R M p) (hr : ∀ x a w, p x a w → r x a w) :
    Writer Γ R M r := by
  intro Y Δ f t s hs he
  exact Task.weaken (hp t hs he) (fun y _ h =>
    ⟨h.1,fun w hw => hr _ _ w (h.2 w hw)⟩)

theorem Kept.trans {m v w : Mem} {s t : ℕ} (h : Kept m s v) (g : Kept v t w)
    (hs : s≤t) : Kept m s w :=
  fun i hi => (g i (hi.trans_le hs)).trans (h i hi)

theorem Writes.seq {L : A → ℕ} (hp : Writes Γ R t M p) (hr : Writer Γ R L r)
    (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x) (hm : Read Γ M) :
    Writes Γ R t (fun x => M x+L x) (fun x a w => p x a w ∧ r x (a+M x) w) := by
  refine Task.chain hp ?_
  intro Y Δ f s hs
  let D : Scope Y := ⟨Δ,fun y => Γ.free (f y),s.wide Γ.room⟩
  have u : Link Γ D f := ⟨s,fun _ => le_rfl,fun y j hj => (hs y).1 j (hj.trans_le (he _))⟩
  have q := hr u ((ht.scope u).add (hm.scope u))
    (fun y => (he _).trans (Nat.le_add_right ..))
  refine Task.weaken q ?_
  intro y w hw
  refine ⟨(hs y).1.trans hw.1 (Nat.le_add_right ..),fun m h => ?_⟩
  rw [← Nat.add_assoc] at h
  exact ⟨(hs y).2 m (fun i hi =>
    (h i (hi.trans_le (Nat.le_add_right ..))).trans (hw.1 i hi)),hw.2 m h⟩

end BSV2.RAM.Gen.ListedGrid
