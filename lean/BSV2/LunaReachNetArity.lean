import BSV2.GenGridAtlas
import BSV2.GenLoop
import BSV2.GenArithmetic

/-! Computing a uniform upper bound for the arities of a varying family of axes. -/
namespace BSV2.RAM.Gen
open BSV2.Appendix.Gen.Emit Finset

variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}

private theorem calcMax {X : Type} {Δ : Scope X} {a b : X → ℕ}
    (ca : Calc Δ a) (cb : Calc Δ b) : Calc Δ (fun x => max (a x) (b x)) :=
  (ca.add (cb.sub ca)).congr fun x => by omega

theorem Atlas.maxArity (h : Atlas Γ U) :
    ∃ F : A → ℕ, Calc Γ F ∧ Short Γ.toFrame F ∧
      ∀ x i, Fintype.card (I x i) ≤ F x := by
  obtain ⟨d,hd⟩ := h.request.short
  have hb (x : A) (i : Fin (m x)) : Fintype.card (I x i) ≤ Γ.control x ^ d :=
    hd ⟨x,i⟩
  let F (x : A) (s : ℕ) := ((univ : Finset (Fin (m x))).filter
    (fun i => i.val < s)).sup (fun i => Fintype.card (I x i))
  have hb' (x : A) (s : ℕ) : F x s ≤ Γ.control x ^ d :=
    Finset.sup_le (fun i _ => hb x i)
  have hs : Short Γ.toFrame (fun x => Γ.control x ^ d) :=
    (Bound.identity Γ.control).raised d
  have hc : Calc Γ (fun x => F x (m x)) := by
    apply h.count.loop (F:=F) h.short (hs.larger Γ.le) (fun x s _ => hb' x s)
    · exact (Calc.const 0).congr fun x => by simp [F]
    intro B Δ f t s cs ht acc
    let j (z : B) : Fin (m (f z)) := ⟨s z,ht z⟩
    have cj : Calc Δ (fun z => (j z).val) := cs
    have cm := calcMax acc (h.arity t (j:=j) cj).1
    apply cm.congr
    intro z
    have he : (univ : Finset (Fin (m (f z)))).filter (fun q => q.val < s z+1) =
        insert (j z) (univ.filter (fun q : Fin (m (f z)) => q.val < s z)) := by
      ext q
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      dsimp only [j]
      omega
    dsimp only [F]
    rw [he,sup_insert]
    exact max_comm ..
  refine ⟨fun x => F x (m x),hc,⟨d,fun x => hb' x _⟩,?_⟩
  intro x i
  exact Finset.le_sup (f:=fun i : Fin (m x) => Fintype.card (I x i))
    (mem_filter.mpr ⟨mem_univ i,i.isLt⟩)

end BSV2.RAM.Gen
