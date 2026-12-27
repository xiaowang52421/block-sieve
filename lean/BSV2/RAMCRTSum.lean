import BSV2.RAMCRTPartial
import BSV2.RAMCRTWrite

/-! A finite succession of fixed component programs and constant-time
word operations assembles the answer for an arbitrary fixed modulus. -/
namespace BSV2.RAM.Main
open Job
open Recovery (block context)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

namespace CRT
open Recovery (fillTime)
variable {a : ℕ → ℕ} {I : Finset (Part b)}

theorem empty_sum (a : ℕ → ℕ) (b : ℕ) : ExistsSum a (∅ : Finset (Part b)) := by
  refine ⟨0,0,_,zero,small_cost a 1,Eventually.of_forall ?_⟩
  intro n _ _ B _ z F G m s _
  obtain ⟨w,hc,hk,hv⟩ := zero_ok z s m
  exact ⟨w,hc,hk,hv.congr (by simp [partialSum])⟩

theorem ExistsSum.insert [NeZero b] {i : Part b} (hi : i ∉ I)
    (h : ExistsSum a I) (hc : HasComponent a i) : ExistsSum a (insert i I) := by
  obtain ⟨k,j,T,c,ht,h⟩ := h
  obtain ⟨d,l,U,v,hu,hv⟩ := hc
  refine ⟨max k d,_,_,.seq c (.seq v (update i)),ht.add (hu.add (small_cost a 15)),?_⟩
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

theorem accumulate [NeZero b] (h : ∀ i : Part b, HasComponent a i) (I : Finset (Part b)) :
    ExistsSum a I := by
  induction I using Finset.induction_on with
  | empty => exact empty_sum a b
  | @insert i I hi ih => exact ih.insert hi (h i)

theorem complete [NeZero b] (h : ∀ i : Part b, HasComponent a i) :
    ∃ (d j : ℕ) (T : ℕ → ℕ) (c : Cmd), Budgeted a j T ∧ Recovery.Implements a b d T c := by
  obtain ⟨d,j,T,c,ht,hc⟩ := accumulate h Finset.univ
  refine ⟨d,j,T,c,ht,?_⟩
  filter_upwards [hc] with n hn
  intro hs hr B hb z F G m s _ hf
  obtain ⟨w,W,hw,hv⟩ := hn hs hr B hb z F G m s hf
  rw [sum_eq] at hv
  exact ⟨w,W,hw.input hf.bigArgs (by decide),hw.input hf.correction (by decide),hv⟩

end CRT

end BSV2.RAM.Main
