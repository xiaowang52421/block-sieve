import BSV2.AppendixStreaming

/-! A gate update on the tagged state, including parse failures. -/
namespace BSV2.Appendix.Gen.Streams
open RAM
variable {K X : Type} [CommRing K] [DecidableEq K] {s : X → Mem}
  {D O I : X → Type} [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
  {l q : ℕ} [NeZero l] {o n : X → ℕ} {r : K ≃ Fin q}
  {a : ∀ x, D x ≃ Fin (Fintype.card (D x))} {e : ∀ x, I x ≃ Fin (n x)}
  {w : ∀ x, O x ≃ Fin (o x)} {M : ∀ x, Driver K (D x) l (O x)}
  {k : ∀ x, Fin (instrCount q (Fintype.card (D x)) l (n x))}
  {x₀ : ∀ x, Option ((M x).Data (I x))}

theorem tagged_step (h : Streams s r a w M) (hn : Can s n)
    (hk : Can s (fun x => (k x).val))
    (hu : Can s (fun x => tagged ((x₀ x).map ((M x).encode (e x))))) :
    Can s (fun x => tagged (((x₀ x).bind fun y =>
      (parseGate l r (a x) (e x) (k x)).map (fun g => (M x).step g y)).map
        ((M x).encode (optCode (e x))))) := by
  let P x := parseGate l r (a x) (e x) (k x)
  have hg := check_gate (a:=a) (e:=e) (r:=r) (k:=k) h.alphabet hn hk
  apply (hu.live.and hg).casesOn
  · intro Y t f p hp
    have he (y : Y) : ∃ z, x₀ (f y)=some z := by
      simpa only [Option.isSome_map,Option.isSome_iff_exists] using (hp y).1
    have hf (y : Y) : ∃ g, P (f y)=some g := Option.isSome_iff_exists.mp (hp y).2
    choose z hz using he
    choose g h' using hf
    have hu' := ((hu.scope p).sub (.const 1)).congr
      (b:=fun y => (M (f y)).encode (e (f y)) (z y)) (fun y => by rw [hz];rfl)
    have hG := numeric_gate (r:=r) (a:=fun y => a (f y)) (e:=fun y => e (f y))
      (k:=fun y => k (f y)) (hn.scope p) (hk.scope p) g h'
    have ht := h.update p (u:=z) (hn.scope p) hG hu'
    refine (ht.add (.const 1)).congr ?_
    intro y
    have he' : parseGate l r (a (f y)) (e (f y)) (k (f y))=some (g y) := h' y
    rw [hz,he']
    rfl
  · intro Y t f _ hp
    refine (Can.const 0).congr (fun y => ?_)
    specialize hp y
    cases hu' : x₀ (f y) with
    | none => rfl
    | some z =>
      have hm : parseGate l r (a (f y)) (e (f y)) (k (f y)) = none := by
        simpa [hu'] using hp
      rw [hm];rfl

end BSV2.Appendix.Gen.Streams
