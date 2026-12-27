import BSV2.GenOutput

/-! Concatenating dynamically computed tables with a readback
specification at the actual addresses. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {n m : A → ℕ} {F G : A → ℕ → ℕ}

def join (n : ℕ) (F G : ℕ → ℕ) (j : ℕ) := if j<n then F j else G (j-n)

theorem joined {a n m : ℕ} {F G : ℕ → ℕ} {v : Mem} :
    ArrayAt v a (n+m) (join n F G) ↔ ArrayAt v a n F ∧ ArrayAt v (a+n) m G := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [join,ite_eq_left hi] using h i (by omega)
    intro i hi
    simpa only [join,ite_eq_right (show ¬n+i<n by omega),
      Nat.add_sub_cancel_left,Nat.add_assoc] using h (n+i) (by omega)
  rintro ⟨h,k⟩ i hi
  unfold join
  split
  · exact h i (by omega)
  rw [← k (i-n) (by omega)]
  congr 1
  omega

structure Column (Γ : Scope A) (n : A → ℕ) (F : A → ℕ → ℕ) : Prop where
  length : Calc Γ n
  small : Short Γ.toFrame n
  atIndex : Table Γ n F

theorem Calc.single {a : A → ℕ} (ca : Calc Γ a) :
    Column Γ (fun _ => 1) (fun x _ => a x) where
  length := .const 1
  small := .const 1
  atIndex := by
    intro B Δ f t _ _ _
    exact ca.scope t

theorem Seq.column {s : A → List ℕ} (l : Seq Γ s) :
    Column Γ (fun x => (s x).length) (fun x => item (s x)) :=
  ⟨l.length,l.small,l.atIndex⟩

theorem Column.append (h : Column Γ n F) (k : Column Γ m G) :
    Column Γ (fun x => n x+m x) (fun x => join (n x) (F x) (G x)) := by
  refine ⟨h.length.add k.length,h.small.add k.small,?_⟩
  intro B Δ f p i ci hi
  unfold join
  apply (ci.less (h.length.scope p)).branch
  · intro C Θ g q hl
    exact h.atIndex (p.trans q) (ci.scope q) hl
  intro C Θ g q hl
  exact k.atIndex (p.trans q) ((ci.sub (h.length.scope p)).scope q)
    fun z => by
      have h₁ : i (g z)<n (f (g z))+m (f (g z)) := hi (g z)
      have h₂ := hl z
      change i (g z)-n (f (g z)) < m (f (g z))
      omega

theorem Column.output (h : Column Γ n F) :
    Build Γ (fun x w => ArrayAt w (Γ.free x) (n x) (F x)) :=
  h.atIndex.output h.length h.small

theorem Build.implies {P Q : A → Mem → Prop} (h : Build Γ P)
    (he : ∀ x w, P x w → Q x w) : Build Γ Q := by
  obtain ⟨c,B,T,hB,hT,H⟩ := h
  refine ⟨c,B,T,hB,hT,fun x => ?_⟩
  obtain ⟨w,W,hk,hp⟩ := H x
  exact ⟨w,W,hk,he x w hp⟩

end BSV2.RAM.Gen
