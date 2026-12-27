import BSV2.LunaScaleGenericScore

/-! Extend arbitrary one-axis tables by a constant on the added singleton axes. -/
namespace BSV2.Tensor.Padding
open SparseCount
variable {g G : ℕ} {I : Fin g → Type} {V W : Type}

def padTable (v : V) (t : ∀ i, I i → V) (j : Fin G) : Axis I j → V :=
  if h : j.val < g then fun y => t ⟨j.val,h⟩ (axisEquiv j h y)
  else fun _ => v

theorem table_pad_old (hg : g ≤ G) (v : V) (t : ∀ i, I i → V)
    (y : Address (Axis I : Fin G → Type)) (i : Fin g) :
    padTable v t (Fin.castLE hg i) (y (Fin.castLE hg i)) = t i (lowerPoint hg y i) := by
  simp only [padTable,show (Fin.castLE hg i).val < g from i.isLt,↓reduceDIte,lowerPoint]
  rfl

theorem table_pad_new (v : V) (t : ∀ i, I i → V) (j : Fin G) (h : ¬ j.val < g)
    (y : Axis I j) : padTable v t j y = v := by
  simp only [padTable,h,↓reduceDIte]

theorem table_pad_map (v : V) (t : ∀ i, I i → V) (f : V → W) :
    (fun j x => f (padTable (G:=G) v t j x)) =
      padTable (G:=G) (f v) (fun i x => f (t i x)) := by
  funext j x
  by_cases h : j.val < g <;> simp only [padTable,h,↓reduceDIte]

theorem weights_as_table (w : ∀ i, I i → ℤ) :
    padWeights (G:=G) w = padTable 0 w := rfl

theorem padded_zero : padded 0 = 1 := by decide

theorem padded_is_power (n : ℕ) : ∃ t, padded n = 2^t :=
  ⟨Nat.clog 2 n,rfl⟩

end BSV2.Tensor.Padding
