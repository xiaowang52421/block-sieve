import BSV2.RAMScatter
import BSV2.RAMQuickWords
import BSV2.RAMWorkFill

/-! The complete scatter, including initialization. The source may
read any preserved addresses, for example two different label arrays. -/
namespace BSV2.RAM.Scatter
open Appendix.Gen.Emit Planes
variable {X : Type} {Γ : Frame X} {m D L a : X → ℕ} {b : ℕ} [NeZero b]
  {s : ∀ x, Fin (m x) → Fin (D x) × Fin (L x)}
  {v : ∀ x, Fin (m x) → ZMod b}

def Source (Γ : Frame X) (a : X → ℕ) (s : ∀ x, Fin (m x) → Fin (D x) × Fin (L x))
    (v : ∀ x, Fin (m x) → ZMod b) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃i : ∀ y, Fin (m (f y))⦄, Frozen Δ (fun y => (i y).val) →
    (∀ y, Keeps (a (f y)) (D (f y)) (Γ.mem (f y)) (Δ.mem y)) →
    Quick Δ (fun y => (s (f y) (i y)).1.val) ∧
    Quick Δ (fun y => (s (f y) (i y)).2.val) ∧
    Quick Δ (fun y => (v (f y) (i y)).val)

theorem clear (ha : Frozen Γ a) (hd : Quick Γ D) (hl : Frozen Γ L)
    (hs : Wide Γ (fun x => 2^(b*L x))) :
    Work Γ D (fun x w => Keeps (a x) (D x) (Γ.mem x) w ∧ Stored (s x) (v x) (a x) 0 w) := by
  apply Work.fill (F:=fun x j => Rep (accum (s x) (v x) 0 j)) ha hd
  intro Y Δ f p i ci hi hk
  refine ⟨_,(hl p).blank (p.wide hs),fun y => ?_⟩
  rw [zero]
  exact uniform_rep ..

theorem run (ha : Frozen Γ a) (hm : Frozen Γ m) (hd : Quick Γ D) (hl : Frozen Γ L)
    (hs : Wide Γ (fun x => 2^(b*L x))) (src : Source Γ a s v) :
    Work Γ (fun x => D x + m x) (fun x w => Keeps (a x) (D x) (Γ.mem x) w ∧
      ∀ d, Rep (fun l => deposit (s x) (v x) (d,l)) (w (a x+d.val))) := by
  apply Work.seq (clear (s:=s) (v:=v) ha hd hl hs)
  intro Y Δ f p H
  let I y k w := Keeps (a (f y)) (D (f y)) (Γ.mem (f y)) w ∧
    Stored (s (f y)) (v (f y)) (a (f y)) k w
  refine (Work.scan (I:=I) (hm p) H ?_).post ?_
  case refine_2 =>
    intro y w hw
    refine ⟨hw.1,fun d => ?_⟩
    simp only [← done]
    exact hw.2 d
  intro Z Ξ g q i ci hi G
  let j (z : Z) : Fin (m (f (g z))) := ⟨i z,hi z⟩
  have t := p.trans q
  obtain ⟨cd,cl,cv⟩ := src t (i:=j) ci (fun z => (G z).1)
  have ca := (ha t).add cd
  have cw := (hl t).incrementLane cl ca (t.wide hs)
    (fun z => (G z).2 (s (f (g z)) (j z)).1) cv
  apply Work.store ca cw
  intro z
  obtain ⟨hk,hu⟩ := update _ _ (j z) (G z).2
  exact ⟨(G z).1.trans hk,hu⟩

end BSV2.RAM.Scatter
