import BSV2.GenLoop

/-! A variable number of variable-length rows stored consecutively. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {m n i : X → ℕ} {F : X → ℕ → ℕ → ℕ}

def flat (m : X → ℕ) (F : X → ℕ → ℕ → ℕ) (x : X) (i : ℕ) :=
  F x (i/m x) (i%m x)

theorem flat_index {x : X} {i j : ℕ} (h : j<m x) :
    flat m F x (i*m x+j) = F x i j := by
  rw [flat,Nat.mul_comm i,Nat.mul_add_div (Nat.zero_lt_of_lt h),Nat.mul_add_mod,
    Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.add_zero]

theorem Table.row (h : Table Γ n (flat m F)) (cm : Calc Γ m) (ci : Calc Γ i)
    (hi : ∀ x, (i x+1)*m x ≤ n x) : Table Γ m (fun x => F x (i x)) := by
  intro Y Δ f p j cj hj
  apply (h p (((ci.mul cm).scope p).add cj) ?_).congr
  · exact fun y => flat_index (hj y)
  intro y
  apply lt_of_lt_of_le _ (hi (f y))
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (hj y) _

def Rows (Γ : Scope X) (n m : X → ℕ) (F : X → ℕ → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Calc Δ i → (∀ y, i y < n (f y)) →
      Table Δ (fun y => m (f y)) (fun y => F (f y) (i y))

theorem Rows.scope (h : Rows Γ n m F) (p : Link Γ Δ f) :
    Rows Δ (fun y => n (f y)) (fun y => m (f y)) (fun y => F (f y)) :=
  fun _ _ _ q => h (p.trans q)

theorem Rows.get (h : Rows Γ n m F) (ci : Calc Γ i) (hi : ∀ x, i x<n x) :
    Table Γ m (fun x => F x (i x)) := h (.refl Γ) ci hi

theorem Rows.table (h : Rows Γ n m F) (cm : Calc Γ m) :
    Table Γ (fun x => n x*m x) (flat m F) := by
  intro Y Δ f p j cj hj
  have hm y : 0 < m (f y) := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (hj y))
  exact (h p (cj.quot (cm.scope p) hm) (fun y => (Nat.div_lt_iff_lt_mul (hm y)).mpr
    (hj y))).get (cj.rem (cm.scope p) hm) fun y => Nat.mod_lt _ (hm y)

theorem Table.rows (h : Table Γ (fun x => n x*m x) (flat m F)) (cm : Calc Γ m) :
    Rows Γ n m F := by
  intro Y Δ f p i ci hi
  exact Table.row (F:=fun y => F (f y)) (h.scope p) (cm.scope p) ci
    (fun y => Nat.mul_le_mul_right _ (hi y))

end BSV2.RAM.Gen
