import BSV2.ListedGridMono

/-! The outer loop scans the actual product of the chosen axes once. Each row is protected before the next one is generated. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

def Saved (j : ℕ) (p : Mem → Prop) (m : Mem) :=
  ∀ w, (∀ i<j, w i=m i) → p w

theorem Saved.self {n : ℕ} {p : Mem → Prop} {m : Mem} (h : Saved n p m) : p m :=
  h m (fun _ _ => rfl)

theorem Saved.weaken {n k : ℕ} {p : Mem → Prop} {m w : Mem} (h : Saved n p m)
    (hle : n≤k) (he : ∀ i<n, w i=m i) : Saved k p w :=
  fun v hv => h v (fun i hi => (hv i (hi.trans_le hle)).trans (he i hi))

def Kept (m : Mem) (t : ℕ) (w : Mem) := ∀ i<t, w i=m i

def Certified (n : ℕ) (p : ℕ → Mem → Prop) (a : ℕ) (w : Mem) :=
  ∃ v : ℕ → ℕ, ArrayAt w a n v ∧ ∀ j m, ArrayAt m j n v → p j m

theorem Certified.saved {n t a : ℕ} {w : Mem} {p : ℕ → Mem → Prop}
    (h : Certified n p a w) (he : a+n≤t) : Saved t (p a) w := by
  obtain ⟨v,hv,hp⟩ := h
  exact fun m hm => hp a m (fun j hj => (hm _ (by omega)).trans (hv j hj))

theorem row_end (C : Radix.Letters I) (e a : ℕ) (y : Address I) :
    loc C e a y+stride e ≤ a+monoWords (Fintype.card (Address I)) e := by
  unfold loc monoWords
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Radix.code C y).isLt) _

theorem mono_ready [Fact (1<b)] (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (v : h.Visible E n P) (ck : Calc Γ k) (hk : ∀ x, k x<n x)
    (hv : ∀ x, 0<Fintype.card (Address (J x)))
    (vn : Read Γ (fun x => Fintype.card (Address (J x))))
    (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x)
    (hm : Read Γ (fun x => stride (Q x).natDegree)) :
    Task Γ.toFrame (fun x => Fintype.card (Address (J x))) (fun x w =>
      Kept (Γ.mem x) (t x) w ∧
      Saved (t x+monoWords (Fintype.card (Address (J x))) (Q x).natDegree)
        (MonoList (E.basis x) (U x) (fun i => P x i (k x)) (t x)) w) := by
  let D : Scope A := {Γ with free := t,room := ht.wide}
  let p : Link Γ D id := ⟨.refl _,he,fun _ _ _ => rfl⟩
  let out := fun x (y : Address (J x)) =>
    Certified (stride (Q x).natDegree) (Row (E.basis x) (U x) (fun i => P x i (k x)) y)
  have hr := (h.scope p).fillAddresses (vn p) (ht.scope p) (hm.scope p)
    (fun _ => le_rfl) hv (Budget.identity _ _) out (by
      intro Y Δ f r y hy
      have s := p.trans r
      exact (write_row hl hz (v.scope s) (ck.scope s) (fun y => hk (f y))
        (s.wide vn.wide) hy).capture)
  refine hr.weaken ?_
  intro x w hw
  refine ⟨hw.1,fun m hm y => ?_⟩
  exact Certified.saved (hw.2 y) (row_end (U x) _ _ y) m hm

end BSV2.RAM.Gen.ListedGrid
