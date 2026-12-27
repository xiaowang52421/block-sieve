import BSV2.AppendixStaticLayout
import BSV2.AppendixFourierPages

/-!
Uniform execution of any fixed recipe. The induction is on a finite
object fixed with the modulus, never on the runtime stage or width.
It uses only the actual Fourier pages built by the command.
-/
namespace BSV2.Appendix.Gen.Emit
variable {X K D : Type} {Γ : Frame X} {t : X → ℕ}
  {q m : ℕ} {r : K ≃ Fin q} [Fintype D]

theorem Indexed.scaling [CommRing K] [Fintype K] (e : D ≃ Fin m)
    (s : D ≃ Fin (Fintype.card D)) (v : D → K)
    (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x)) :
    Indexed Γ r (fun x => wordCode e (t x)) (fun x => wordCode e (t x))
      (fun x => Gen.scaling s v (t x)) := by
  have hm := (Quick.const (Fintype.card D)).power ht (fixed_width _ hw)
  refine Indexed.recode ?_ ((Quick.const _).power ht (fixed_width _ hw))
    (Layout.alphabet s e (Equiv.refl _) ht hw)
  refine Indexed.layer (s:=fun x => wordCode s (t x)) (e:=fun x => wordCode s (t x)) hm hm (fun _ y => ⟨∏ i, v (y i),some y,0,none⟩) ?_
  intro Y Δ f p u hu
  refine ⟨?_,.const 0,Coded.some hu,Quick.const 0⟩
  refine Scalar.prod (ht.scope p) (fun _ => Equiv.refl _) (fun y i => v (u y i)) ?_
  intro Z Ξ g a i hi
  exact (Wire.fixed s r v).atArg
    ((Coded.scope hu a).letter (ht.scope (p.trans a)) (.const _) (i:=i) hi)

variable {R : Type} [CommRing R] {A : Engine R}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {J : X → Job A}
  {i : X → ℕ}


theorem Parameters.halfWords (h : Parameters Γ J)
    (he : ∀ x, i x ≤ ((J x).k+1)/2) : Wide Γ (fun x => 2^i x) :=
  h.scale.num.wide.mono (fun x => Nat.pow_le_pow_right (by decide)
    (show i x ≤ (J x).k by specialize he x;omega))

theorem Parameters.recipe [DecidableEq D] [Nonempty D] {M : Matrix D D A.E}
    (h : Parameters Γ J) (hs : ∀ x, Complete (J x) (Γ.mem x))
    (P : Recipe A.phase M) (e : D ≃ Fin m) :
    Powers Γ (fun x => ((J x).k+1)/2) A.coding e
      (fun x => P.table (J x).template (J x).valid.1 (J x).valid.2.1) := by
  induction P generalizing m with
  | focal =>
    intro Y Δ f p i hi he
    have hx := h.scope p.live
    have hl := hx.lookup (fun y => by rw [p.memory];exact hs _) hi he
    have hw := hx.halfWords he
    have hv := Layout.vector e hi hw
    have hm := (Quick.const m).power hi (fixed_width _ hw)
    exact (hl.input hm hv.inv).post hm hv.fwd
  | diag s v =>
    intro Y Δ f p i hi he
    exact Indexed.scaling e s v hi ((h.scope p.live).halfWords he)
  | mul _ _ hp hq =>
    intro Y Δ f p i hi he
    exact (hq e p hi he).seq (hp e p hi he)
  | @relabel D E _ _ _ _ _ _ M P u v hp =>
    intro Y Δ f p i hi he
    have hw := (h.scope p.live).halfWords he
    have hm := (Quick.const m).power hi (fixed_width _ hw)
    let s := Fintype.equivFin D
    exact ((hp s p hi he).input hm (Layout.alphabet e s v hi hw).inv).post hm
      (Layout.alphabet e s u hi hw).fwd
  | @pad D _ _ _ M P hp =>
    intro Y Δ f p i hi he
    have hw := (h.scope p.live).halfWords he
    let s := Fintype.equivFin D
    have hx := (((hp s).scope p).restrict he).passive hi hw (fixed_width _ hw)
    exact hx.recode ((Quick.const m).power hi (fixed_width _ hw))
      (Layout.alphabet (optCode s) e (Equiv.refl _) hi hw)

end BSV2.Appendix.Gen.Emit
