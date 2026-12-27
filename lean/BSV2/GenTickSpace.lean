import BSV2.GenTickJoin

/-! Allow arbitrary initial scratch data. The extension and all
placements are computed from numbered short carriers. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {r : ∀ x, I x ↪ J x} {c : A → ℕ}

theorem Tape.embedded [Fact (1<b)] (h : Tape D E n F)
    (hr : D.Sends U (fun x => r x)) :
    Tape U E n (fun x => onEmbed (r x) (F x)) := by
  obtain ⟨L,W,e,he,eq,_⟩ := hr.extend (r:=r)
  apply ((h.join (idle W E n)).transport (e:=e) he).congr
  intro x a i
  obtain ⟨(j|j),rfl⟩ := (e x).surjective i
  · rw [along,Equiv.symm_apply_apply,eq,embed_at]
    change F x (fun k => a (e x (Sum.inl k))) j=_
    simp only [eq]
    rfl
  rw [along,Equiv.symm_apply_apply,embed_off]
  · rfl
  intro j' h'
  cases (e x).injective ((eq x j').trans h')

def Room (D : Book Γ I) (E : Ext Γ Q) (n c : A → ℕ)
    (F : ∀ x, Endo (AdjoinRoot (Q x)) (I x)) :=
  ∀ ⦃J : A → Type⦄ (U : Book Γ J), (∀ x, c x ≤ U.size x) →
    ∀ ⦃r : ∀ x, I x ↪ J x⦄, D.Sends U (fun x => r x) →
      Tape U E n (fun x => onEmbed (r x) (F x))

theorem Tape.inplace [Fact (1<b)] (h : Tape D E n F) (c : A → ℕ) :
    Room D E n c F := fun _ _ _ _ hr => h.embedded hr

namespace Room

theorem congr (h : Room D E n c F) (e : ∀ x a i, F x a i = G x a i) :
    Room D E n c G :=
  (show F=G from funext fun x => funext fun a => funext (e x a)) ▸ h

theorem seq (h : Room D E n c F) (k : Room D E m c G) (cn : Calc Γ n := by exact .const _) :
    Room D E (fun x => n x+m x) c (fun x => G x ∘ F x) := by
  intro J U hu r hr
  apply ((h U hu hr).seq (k U hu hr) cn).congr
  intro x a i
  rw [embed_seq]

theorem grow [Fact (1<b)] (h : Room D E n c F) (le : ∀ x, n x≤m x)
    (cn : Calc Γ n := by exact .const _) : Room D E m c F :=
  fun _ U hu _ hr => (h U hu hr).grow le cn

theorem transport {e : ∀ x, I x ≃ J x} (h : Room D E n c F)
    (he : D.Sends U (fun x => e x)) :
    Room U E n c (fun x => along (e x) (F x)) := by
  intro K V hv r hr
  apply (h V hv (r:=fun x => (e x).toEmbedding.trans (r x)) (he.comp hr)).congr
  intro x a i
  rw [embed_change]

end Room

end BSV2.RAM.Gen
