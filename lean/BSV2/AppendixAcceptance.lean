import BSV2.AppendixCheckedTape

/-! Arithmetic validation of precisely the original template decoder
and its full Accept predicate. No witness for a successful test is
provided to the running program. -/
namespace BSV2.Appendix.Gen
open RAM
variable {K X : Type} [CommRing K] [Fintype K] [DecidableEq K] {s : X → Mem}
  {l q : ℕ} [NeZero l] {j z A W n : X → ℕ} {r : K ≃ Fin q}

theorem Can.plane (l : ℕ) [NeZero l] (hA : Can s A) :
    Can s (fun x => Fintype.card (Plane l (A x))) :=
  ((Can.const l).pow hA).congr (fun _ => (plane_card _ _).symm)

theorem Can.saving {u : X → ℕ} (hA : Can s A) (hW : Can s W) (hu : Can s u)
    (hj : Can s j) : Check s (fun x => Saved (A x) (W x) (u x) (j x)) := by
  have he := (Can.const 2).mul hj
  exact (((Can.const 4).mul hu).pow he).le ((hW.pow he).mul (hA.pow (hj.add (.const 1))))

abbrev shortTape (q l A W n : ℕ) [NeZero l] :=
  Fin (tapeWidth q (Fintype.card (Plane l A)) l W W n)

def readTape (l : ℕ) [NeZero l] (r : K ≃ Fin q) (A W n : ℕ)
    (k : shortTape q l A W n) :=
  parseScript l r (alphabet l A) (Equiv.refl (Fin W)) n (Equiv.refl (Fin W)) k

def allowed (r : K ≃ Fin q) (F : Phase K l) (j A W n : ℕ) (k : shortTape q l A W n) :=
  match readTape l r A W n k with
  | some P => Valid F j (⟨A,W,P⟩ : Template K l)
  | none => False

theorem allowed_check (r : K ≃ Fin q) (F : Phase K l) (hj : Can s j)
    (hA : Can s A) (hW : Can s W) (hn : Can s n) {k : ∀ x, shortTape q l (A x) (W x) (n x)}
    (hk : Can s (fun x => (k x).val)) :
    Check s (fun x => allowed r F (j x) (A x) (W x) (n x) (k x)) := by
  let e := fun x => Equiv.refl (Fin (W x))
  let a := fun x => alphabet l (A x)
  have h := counter_streams (l:=l) r a e (hA.plane l) hW
  have hc := h.traverse (k:=k) e hW hn hk (fun _ => (0:ℕ)) (.const 0)
  have ht : Check s (fun x => (readTape l r (A x) (W x) (n x) (k x)).isSome) :=
    hc.live.congr (fun _ => by rw [Option.isSome_map];rfl)
  apply ht.verify
  · intro Y t f p hp
    choose P hP using (fun y => Option.isSome_iff_exists.mp (hp y))
    have H : Tape t r (fun y => a (f y)) (fun y => e (f y)) P :=
      ⟨fun y => n (f y),fun y => k (f y),hP,(hA.plane l).scope p,hW.scope p,
        hn.scope p,hk.scope p⟩
    have ha := hA.scope p
    have hw := hW.scope p
    have hs := ha.saving hw H.calls (hj.scope p)
    have hv := H.tests F (Entries.chars r F ha)
    refine (((Can.const 2).le ha).and (((Can.const 1).le hw).and (hs.and hv))).congr ?_
    intro y
    rw [allowed,hP]
    rfl
  · intro Y t f p hp
    refine (Check.constant False).congr ?_
    intro y
    have he := Option.not_isSome_iff_eq_none.mp (hp y)
    rw [allowed,he]

theorem accept_check (r : K ≃ Fin q) (F : Phase K l) (hj : Can s j) (hz : Can s z) :
    Check s (fun x => Accept r F (j x) (z x)) := by
  obtain ⟨hA,hW,hn,hk⟩ := hz.header
  have hv := (hA.plane l).tape q l hW hW hn
  apply (hk.less hv).verify
  · intro Y t f p hp
    have h := allowed_check r F (hj.scope p) (hA.scope p) (hW.scope p) (hn.scope p)
      (k:=fun y => ⟨_,hp y⟩) (hk.scope p)
    refine h.congr ?_
    intro y
    simp only [Accept,decodeTemplate,dite_eq_left (hp y),allowed,readTape]
    split <;> rename_i he <;> rw [he] <;> rfl
  · intro Y t f p hp
    refine (Check.constant False).congr ?_
    intro y
    simp only [Accept,decodeTemplate,dite_eq_right (hp y)]

end BSV2.Appendix.Gen
