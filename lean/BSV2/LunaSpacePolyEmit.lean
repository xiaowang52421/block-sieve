import BSV2.PolyTapeBase
import BSV2.AppendixParameters

/-! Materialize a uniformly computable list in consecutive RAM words. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit RAM

def origin : BSV2.Appendix.Gen.Emit.Frame ℕ where
  control := ⟨fun U => U+2,fun _ => by omega⟩
  words := ⟨fun U => U+2,fun _ => by omega⟩
  le _ := le_rfl
  mem _ := 0
  regs U := push 0 U

theorem origin_brief : Brief origin id := by
  have hw : Wide origin id := (Bound.identity origin.words).mono (fun U => by
    change U ≤ U+2
    omega)
  have hs : Short origin id := (Bound.identity origin.control).mono (fun U => by
    change U ≤ U+2
    omega)
  exact ⟨Quick.reg 0 hw,hs⟩

theorem live_brief {Y : Type} {Δ : BSV2.Appendix.Gen.Emit.Frame Y} {f : Y → ℕ}
    (h : Live origin Δ f) :
    Brief Δ f := by
  have hf : Frozen origin id := .reg 0 origin_brief.num.wide (fun _ => rfl)
  exact ⟨hf h,h.short origin_brief.short⟩

def ComputableList (len : ℕ → ℕ) (data : ℕ → ℕ → ℕ) : Prop :=
  Brief origin len ∧
  ∀ {Y : Type} {Δ : BSV2.Appendix.Gen.Emit.Frame Y} {f : Y → ℕ}, Live origin Δ f →
    ∀ {i : Y → ℕ}, Brief Δ i → (∀ y, i y < len (f y)) →
      Quick Δ (fun y => data (f y) (i y))

theorem ComputableList.generate {len : ℕ → ℕ} {data : ℕ → ℕ → ℕ}
    (h : ComputableList len data) : ∃ q : Cmd, ∃ d : ℕ, ∀ U : ℕ, ∃ w,
      Cmd.Runs 0 (push 0 U) ((U+2)^d) ((U+2)^d) w q ∧
        ∀ i < len U, w i = data U i := by
  have ht : Task origin (fun _ => 1) (fun U w => ∀ i < len U, w i = data U i) := by
    have hb : Budget origin (fun _ => 1) len := Budget.short h.1.short (fun _ => le_rfl)
    refine (Task.fill (t:=fun _ => 0) (.const 0) h.1.num (fun _ => le_rfl) hb data ?_).weaken
      (fun U w hw i hi => ?_)
    · intro Y Δ f p i hi hil _
      exact h.2 p ⟨hi,(p.short h.1.short).mono (fun y => (hil y).le)⟩ hil
    · simpa only [Nat.zero_add] using hw.2 i hi
  obtain ⟨q,d,hd⟩ := ht.uniform
  refine ⟨q,d,fun U => ?_⟩
  obtain ⟨w,hw,hv⟩ := hd U
  exact ⟨w,by simpa only [origin,one_mul] using hw,hv⟩

end BSV2.Appendix.Product.Tape
