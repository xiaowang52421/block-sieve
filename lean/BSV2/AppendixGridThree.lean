import BSV2.AppendixGridMatch

/-! A shared three-word store. Used for letter records and metadata.
All four input expressions are evaluated before any writes. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N : ℕ} {m s w : Mem}
variable {A : Type} [Fintype A] [DecidableEq A] {C : A ≃ Fin N} {M : Sync.Match A} {x y : A}
variable {y₀ y₁ y₂ : ℕ} {q₀ q₁ q₂ q₃ : Expr} {t₀ t₁ t₂ t₃ : ℕ}

def triple : Cmd :=
  .seq (.store (reg 0) (reg 1))
    (.seq (.store (op .add (reg 0) (lit 1)) (reg 2))
      (.store (op .add (reg 0) (lit 2)) (reg 3)))

structure Triple (m : Mem) (a y₀ y₁ y₂ : ℕ) : Prop where
  first : m a=y₀
  second : m (a+1)=y₁
  third : m (a+2)=y₂

theorem Triple.atField (hx : Triple m a y₀ y₁ y₂) (f : Fin 3) :
    m (a+f.val) = ![y₀,y₁,y₂] f := by
  fin_cases f
  · exact hx.first
  · exact hx.second
  · exact hx.third

theorem triple_ok (s m : Mem) (ha : a+3 ≤ B)
    (h₀ : y₀ ≤ B) (h₁ : y₁ ≤ B) (h₂ : y₂ ≤ B) :
    ∃ w, Cmd.Runs m (frame s [a,y₀,y₁,y₂]) B 13 w triple ∧
      Keeps a 3 m w ∧ Triple w a y₀ y₁ y₂ := by
  let u := frame s [a,y₀,y₁,y₂]
  let m₁ := RAM.write m a y₀
  let m₂ := RAM.write m₁ (a+1) y₁
  have he (r : Mem) := Expr.slot_ok r 0 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have h₃ := Expr.slot_ok m 1 (s:=u) (x:=y₀) rfl h₀
  have h₄ := Expr.slot_ok m₁ 2 (s:=u) (x:=y₁) rfl h₁
  have h₅ := Expr.slot_ok m₂ 3 (s:=u) (x:=y₂) rfl h₂
  have r₁ := Cmd.store_ok (he m) h₃
  have r₂ := Cmd.store_ok (add_ok (he m₁) (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)) h₄
  have r₃ := Cmd.store_ok (add_ok (he m₂) (lit_ok _ _ (show 2 ≤ B by omega)) (by omega)) h₅
  refine ⟨_,Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃),fun i hi => ?_,⟨?_,?_,?_⟩⟩
  · simp only [m₂,m₁,RAM.write]
    split_ifs <;> omega
  all_goals simp [m₂,m₁,RAM.write]

theorem call_triple (ha : Runs m s B t₀ a q₀) (he : a+3 ≤ B)
    (h₁ : Runs m s B t₁ y₀ q₁) (h₂ : Runs m s B t₂ y₁ q₂)
    (h₃ : Runs m s B t₃ y₂ q₃) :
    ∃ w, Cmd.Runs m s B (t₀+t₁+t₂+t₃+17) w (.call [q₀,q₁,q₂,q₃] triple) ∧
      Keeps a 3 m w ∧ Triple w a y₀ y₁ y₂ := by
  obtain ⟨w,hw,hk,hv⟩ := triple_ok s m he (result_le h₁) (result_le h₂) (result_le h₃)
  exact ⟨w,(Cmd.call_ok (.cons ha (.cons h₁ (.cons h₂ (.cons h₃ .nil)))) hw).mono
    (by omega),hk,hv⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
