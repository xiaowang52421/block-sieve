import BSV2.BundleGroup

/-! Uniform linear cost in the number of occupied table rows.
An invariant is needed at both loop boundaries, with no memory
precondition on unoccupied rows. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle Finset
variable {n b d a L t z v B : ℕ} {s m : Mem} {c : Cmd} {rev : Bool}

def scanTime (t n : ℕ) := 3+48*n.sqrt*ell n*(t+35)

theorem scan_time (l : Large n b) (rev : Bool) (t : ℕ) :
    1+(2+∑ z ∈ range n.sqrt, (localTime t (order rev n.sqrt z)+3)) ≤ scanTime t n := by
  have he := order_sum rev (fun v => localTime t v + 3) n.sqrt
  rw [he,scanTime,← Nat.add_assoc]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ v ∈ initial n.sqrt, (degree v+1)*(t+35) := by
      refine sum_le_sum fun v _ => ?_
      unfold localTime
      nlinarith only [Nat.zero_le (degree v)]
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (rows_count l)

theorem scan_ok (l : Large n b) (h : Walk s n d a B) (rev : Bool)
    (hf : Factors.Complete m d n 0 n.sqrt)
    (I : ℕ → Mem → Prop) (Q : ℕ → ℕ → Mem → Prop) (h₀ : I 0 m)
    (enter : ∀ z < n.sqrt, ∀ w, I z w → Q (order rev n.sqrt z) 0 w)
    (leave : ∀ z < n.sqrt, ∀ w,
      Q (order rev n.sqrt z) (degree (order rev n.sqrt z)+1) w → I (z+1) w)
    (step : ∀ v ∈ initial n.sqrt, ∀ z, ∀ r < degree v+1, ∀ w, Keeps a L m w → Q v r w →
      ∃ u, Cmd.Runs w (rowRegs s d n z v r (order rev (degree v+1) r-1)) B t u c ∧
        Keeps a L w u ∧ Q v (r+1) u) :
    ∃ w, Cmd.Runs m s B (scanTime t n) w (scan rev c) ∧ Keeps a L m w ∧ I n.sqrt w := by
  let F (z : ℕ) (w : Mem) := Keeps a L m w ∧ I z w
  have init : F 0 m := ⟨Keeps.refl _ _ _,h₀⟩
  have ts (z : ℕ) (hz : z<n.sqrt) (w : Mem) (hw : F z w) :
      ∃ u, Cmd.Runs w (push s z) B (localTime t (order rev n.sqrt z)) u (group rev c) ∧
        F (z+1) u := by
    let v := order rev n.sqrt z
    obtain ⟨hp,hu⟩ := order_bounds rev hz
    have hf' := Preparation.complete_left hf (Nat.sqrt_le_self n) hw.1 h.left
    obtain ⟨u,he,hk,hq⟩ := group_ok h hz (rev:=rev) (v:=v) rfl (hf' v hp hu) (Q v)
      (enter z hz w hw.2) (fun r hr p hk => step v (mem_initial.mpr ⟨hp,hu⟩) z r hr p
        (hw.1.trans hk))
    exact ⟨u,he,hw.1.trans hk,leave z hz u hq⟩
  have hh := Factors.room (h.left.trans h.room) (Nat.sqrt_le_self n)
  unfold Factors.line at hh
  have R := slot_ok m _ h.length (by omega : n.sqrt ≤ B)
  obtain ⟨w,hw,hp⟩ := Cmd.repeat_inv R F (fun z => localTime t (order rev n.sqrt z)) init ts
  exact ⟨w,hw.mono (scan_time l rev t),hp⟩

end BSV2.RAM.Prefix
