import BSV2.LunaSelectInputSWrite
import BSV2.RAMCRTPartial
import BSV2.LunaRateInputSBudget

/-! Finite CRT accumulation with a resolution supplied by the caller. -/
namespace BSV2.RAM.AtResolution
open Main Main.Job Main.CRT
open Recovery (block fillTime)
open Appendix.Gen.Emit
open Cost Filter
variable {α : ℝ} {b n S : ℕ}

namespace InputCRT

def Accumulates (I : Finset (Part b)) (k : ℕ) (T : ℕ → ℕ → ℕ) (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Smooth n (parameter n) → Resolution n S →
    ∀ B, (n+2)^(50+k) ≤ B → ∀ z : Recovery.Space n b S B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Recovery.Finished m z.labels F G →
        ∃ w, Cmd.Runs m (context s 0 n S) B (T n S) w c ∧ Region n 7 m w ∧
          Prefix.Input w n (block n 7) (Main.CRT.partialSum I z.labels F G)

def ExistsSum (α : ℝ) (I : Finset (Part b)) :=
  ∃ (k j : ℕ) (T : ℕ → ℕ → ℕ) (c : Cmd), Budget α j T ∧ Accumulates I k T c

theorem small_cost (α : ℝ) (t : ℕ) : Budget α 0 (fun n _ => fillTime n t) := by
  apply Budget.linear α (t+11)
  exact Eventually.of_forall fun n _ _ => by unfold fillTime; nlinarith

theorem empty_sum (α : ℝ) (b : ℕ) : ExistsSum α (∅ : Finset (Part b)) := by
  refine ⟨0,0,_,zero,small_cost α 1,Eventually.of_forall ?_⟩
  intro n S _ _ B _ z F G m s _
  obtain ⟨w,hc,hk,hv⟩ := zero_ok z s m
  exact ⟨w,hc,hk,hv.congr (by simp [Main.CRT.partialSum])⟩

variable {I : Finset (Part b)}

theorem ExistsSum.insert [NeZero b] {i : Part b} (hi : i ∉ I)
    (h : ExistsSum α I) (hc : HasComponent α i) : ExistsSum α (insert i I) := by
  obtain ⟨k,j,T,c,ht,h⟩ := h
  obtain ⟨d,l,U,v,hu,hv⟩ := hc
  refine ⟨max k d,_,_,.seq c (.seq v (update i)),ht.add (hu.add (small_cost α 15)),?_⟩
  filter_upwards [h,hv] with n hn h₁
  intro S hs hr B hb z F G m s hf
  have h₂ := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_left k d) 50)).trans hb
  have h₃ := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.add_le_add_left (le_max_right k d) 50)).trans hb
  obtain ⟨u,H,hk,hx⟩ := hn S hs hr B h₂ z F G m s hf
  obtain ⟨w,W,hw,hy⟩ := h₁ S hs hr B h₃ z F G u s (hk.finished z hf)
  obtain ⟨r,R,he,ho⟩ := update_ok z s i (hw.input hx (by decide)) hy
  exact ⟨r,Cmd.seq_ok H (Cmd.seq_ok W R),(hk.next hw (by decide)).trans he,
    ho.congr (fun j _ => (Main.CRT.sum_insert i hi _ _ _ j).symm)⟩

theorem accumulate [NeZero b] (h : ∀ i : Part b, HasComponent α i)
    (I : Finset (Part b)) : ExistsSum α I := by
  induction I using Finset.induction_on with
  | empty => exact empty_sum α b
  | @insert i I hi ih => exact ih.insert hi (h i)

theorem complete [NeZero b] (h : ∀ i : Part b, HasComponent α i) :
    ∃ (d j : ℕ) (T : ℕ → ℕ → ℕ) (c : Cmd), Budget α j T ∧ Implements b d T c := by
  obtain ⟨d,j,T,c,ht,hc⟩ := accumulate h Finset.univ
  refine ⟨d,j,T,c,ht,?_⟩
  filter_upwards [hc] with n hn
  intro S hs hr B hb z F G m s _ hf
  obtain ⟨w,W,hw,hv⟩ := hn S hs hr B hb z F G m s hf
  rw [Main.CRT.sum_eq] at hv
  exact ⟨w,W,hw.input hf.bigArgs (by decide),hw.input hf.correction (by decide),hv⟩

end InputCRT
end BSV2.RAM.AtResolution

