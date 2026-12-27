import BSV2.RAMNearComponent

/-! CRT insertion preserves simultaneous time bounds for all positive slacks.
The input and correction columns survive every insertion. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

open CRT
variable {I : Finset (Part b)}

def Added (I : Finset (Part b)) := ∃ k T c, Fits T ∧ Accumulates four I k T c

theorem Added.step [NeZero b] {i : Part b} (hi : i ∉ I)
    (h : Added I) (hc : Ready i) : Added (insert i I) := by
  obtain ⟨k,T,c,ht,h⟩ := h
  obtain ⟨d,U,v,hu,hv⟩ := hc
  refine ⟨max k d,_,.seq c (.seq v (update i)),ht.add (hu.add (of_budget (small_cost four 15))),?_⟩
  filter_upwards [h,hv] with n hn h₁
  intro hs hr B hb z F G m s hf
  have h₂ := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_left k d) 50)).trans hb
  have h₃ := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_right k d) 50)).trans hb
  obtain ⟨u,H,hk,hx⟩ := hn hs hr B h₂ z F G m s hf
  obtain ⟨w,W,hw,hy⟩ := h₁ hs hr B h₃ z F G u s (hk.finished z hf)
  obtain ⟨r,R,he,ho⟩ := update_ok z s i (hw.input hx (by decide)) hy
  exact ⟨r,Cmd.seq_ok H (Cmd.seq_ok W R),(hk.next hw (by decide)).trans he,
    ho.congr (fun j _ => (sum_insert i hi _ _ _ j).symm)⟩

theorem collect [NeZero b] (h : ∀ i : Part b, Ready i) (I : Finset (Part b)) :
    Added I := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨k,_,T,c,ht,hc⟩ := CRT.empty_sum four b
    exact ⟨k,T,c,of_budget ht,hc⟩
  | @insert i I hi ih => exact ih.step hi (h i)

theorem main [NeZero b] (h : ∀ i : Part b, Ready i) :
    ∃ d T c, Fits T ∧ Recovery.Implements four b d T c := by
  obtain ⟨d,T,c,ht,hc⟩ := collect h Finset.univ
  refine ⟨d,T,c,ht,?_⟩
  filter_upwards [hc] with n hn
  intro hs hr B hb z F G m s _ hf
  obtain ⟨w,W,hw,hv⟩ := hn hs hr B hb z F G m s hf
  rw [sum_eq] at hv
  exact ⟨w,W,hw.input hf.bigArgs (by decide),hw.input hf.correction (by decide),hv⟩

end

end BSV2.RAM.Main.Near
