import BSV2.ListedGridBind

/-! Write a fixed header using individually calculated words. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit
noncomputable section
variable {X : Type} {Γ : Scope X} {R v : X → ℕ}

theorem word_writer (hr : ∀ x, 1≤R x) (cv : Calc Γ v) :
    Writer Γ R (fun _ => 1) (fun x a w => w a = v x) := by
  intro Y Δ f u t ht he
  apply Task.withCalc (cv.scope u) ht he (fun y => hr (f y))
  intro Z Θ g q rv rt _ hm
  have hs : Task Θ.toFrame (fun _ => 1) (fun z w =>
      Kept (Δ.mem (g z)) (t (g z)) w ∧
      Saved (t (g z)+1) (fun w => w (t (g z)) = v (f (g z))) w) := by
    apply Task.store rt.query rv.query
    intro z
    refine ⟨?_,?_⟩
    · intro i hi
      have hn : i ≠ t (g z) := by omega
      simpa only [write,Function.comp_apply,hn,ite_false] using hm z i hi
    · intro m h
      rw [h _ (by omega)]
      simp only [write,Function.comp_apply,ite_true]
  obtain ⟨c,B,T,hB,⟨K,hK,hT⟩,hc⟩ := hs
  exact ⟨c,B,T,hB,⟨K,hK,fun z => (hT z).trans
    (Nat.mul_le_mul_right _ (hr (f (g z))))⟩,hc⟩

def Header (d F V e n a : ℕ) (w : Mem) :=
  w a=d ∧ w (a+1)=F ∧ w (a+2)=V ∧ w (a+3)=e ∧ w (a+4)=n

theorem header_writer {d F V e n : X → ℕ} (hv : ∀ x, 0 < V x)
    (cd : Calc Γ d) (cf : Calc Γ F) (cv : Calc Γ V) (ce : Calc Γ e) (cn : Calc Γ n) :
    Writer Γ V (fun _ => 5) (fun x => Header (d x) (F x) (V x) (e x) (n x)) := by
  have hr : ∀ x, 1≤V x := hv
  have hd : Writer Γ V (fun _ => 1) (fun x a w => w a = d x) := word_writer hr cd
  have hf : Writer Γ V (fun _ => 1) (fun x a w => w a = F x) := word_writer hr cf
  have hv' : Writer Γ V (fun _ => 1) (fun x a w => w a = V x) := word_writer hr cv
  have he : Writer Γ V (fun _ => 1) (fun x a w => w a = e x) := word_writer hr ce
  have hn : Writer Γ V (fun _ => 1) (fun x a w => w a = n x) := word_writer hr cn
  have hw : Writer Γ V (fun _ => 5) (fun x a w =>
      w a = d x ∧ w (a+1) = F x ∧ w (a+1+1) = V x ∧
      w (a+1+1+1) = e x ∧ w (a+1+1+1+1) = n x) := by
    exact hd.append (hf.append (hv'.append (he.append hn hr (.const 1)) hr (.const 1))
      hr (.const 1)) hr (.const 1)
  intro Y Δ f u t ht hle
  apply Task.weaken (hw u ht hle)
  intro y w h
  refine ⟨h.1,fun m hm => ?_⟩
  have hh := h.2 m hm
  simpa only [Header,Nat.add_assoc,Nat.reduceAdd,Function.comp_apply] using hh

end
end BSV2.RAM.Gen.ListedGrid
