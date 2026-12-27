import BSV2.GenMarksSelect
import BSV2.GenSlotsIndex

/-! Generate each real interpolation constant, given only the scored address, the band size and the decoder indices. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

variable {w : A → ℕ → ℤ} {a r j l : A → ℕ} {neg : A → Bool}
variable {β : A → ℕ}
variable {I : ∀ x, Fin (m x) → Type}
  {W : ∀ x i, I x i → ℤ} {Y : ∀ x, Address (I x)}
open Slots Curve
variable {p d : ℕ} [hp : Fact p.Prime] {k : A → ℕ}
  {ok : ∀ x, Enough (k x) (m x / r x) (active (W x) (l x) (r x) (Y x))}

theorem Marks.slots (h : Marks Γ m (fun x => axisValue (W x) (Y x)))
    (cr : Calc Γ r) (cl : Calc Γ l) (hr : ∀ x, 0<r x) :
    Picks Γ k (fun x => m x / r x) (fun x => (ok x).pick) :=
  Enough.run ok (h.hits_list cr cl hr)

theorem Marks.scalar (h : Marks Γ m (fun x => axisValue (W x) (Y x)))
    (cr : Calc Γ r) (cl : Calc Γ l) (hr : ∀ x, 0<r x) (ck : Calc Γ k)
    {u v : ∀ x, Fin (k x)} {t : ∀ x, Fin (Curve.rank p d (m x/r x))}
    (cu : Calc Γ (fun x => (u x).val)) (cv : Calc Γ (fun x => (v x).val))
    (ct : Calc Γ (fun x => (t x).val)) :
    Residue Γ (fun x => Coding.rowMatrix (Curve.basis p d (m x/r x)) (Curve.rank_pos p d _)
      (Curve.point p d (m x/r x)) (ok x).pick (u x) (v x,t x)) := by
  have sm : Curve.Ready Γ (fun x => m x/r x) :=
    ⟨h.count.quot cr hr,h.small.mono fun _ => Nat.div_le_self ..⟩
  have sk : Curve.Ready Γ k := ⟨ck,sm.small.mono fun x => (ok x).many.trans
    ((card_le_card (ok x).bound).trans_eq (card_range _))⟩
  exact (h.slots (ok:=ok) cr cl hr).weight sm sk (fun x => (ok x).injective)
    (a:=u) (i:=v) (r:=t) cu cv ct

end BSV2.RAM.Gen
