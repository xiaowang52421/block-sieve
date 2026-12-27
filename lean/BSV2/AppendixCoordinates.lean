import BSV2.AppendixPartial

/-!
The source and target coset labels retain every specified digit. The static
part of the two coordinates and the current digit pair suffice to address
a middle link; the other specified digits are identical at both ends.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {l M : ℕ} [Fact l.Prime] {I : Type} [Fintype I]
  {v w : Vec l I} {H G : Space l I}

namespace Cut

abbrev Base {l : ℕ} [Fact l.Prime] {I : Type} [Fintype I]
    {v : Vec l I} {H : Space l I} (S : Cut v H) (M : ℕ) :=
  Twins (Plane l M) × S.Static

def layout (S : Cut v H) (M : ℕ) : Frame l M I ≃ Base S M × Vec l H.Both :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (((Equiv.refl _).prodCongr S.table).trans (Equiv.prodAssoc ..).symm)

theorem layout_spec (S : Cut v H) (x : Frame l M I) :
    S.layout M x = (((x.1.1,x.2.1),(S.table (x.1.2,x.2.2)).1),
      (S.table (x.1.2,x.2.2)).2) := rfl

def parked (S : Cut v H) (j : Fin M) (u : Base S M) : Twins (Rest l j) :=
  (fun i => u.1.1 i.val,fun i => u.1.2 i.val)

def anchor (S : Cut v H) (j : Fin M) (u : Base S M) : Twins (Axis l I) :=
  (primary v (u.1.1 j,(S.origin u.2).1),secondary v (u.1.2 j,(S.origin u.2).2))

def zeroAnchor (S : Cut v H) (u : S.Static) : Twins (Axis l I) :=
  (primary v (0,(S.origin u).1),secondary v (0,(S.origin u).2))

theorem anchor_primary (S : Cut v H) (j : Fin M) (u : Base S M) :
    (S.anchor j u).1 = (S.zeroAnchor u.2).1 + (u.1.1 j) • direction v :=
  primary_axis .. 

theorem anchor_secondary (S : Cut v H) (j : Fin M) (u : Base S M) :
    (S.anchor j u).2 = (S.zeroAnchor u.2).2 + (u.1.2 j) • direction v :=
  secondary_axis .. 

theorem parked_eq (S : Cut v H) (j : Fin M) (x : Frame l M I) :
    S.parked j (S.layout M x).1 = passive j x := rfl

theorem slices (S : Cut v H) (x : AuxPair l I) :
    x = S.origin (S.table x).1 + H.pull v (S.table x).2 :=
  (S.table.symm_apply_apply x).symm.trans (S.recon _ _)

theorem split_pair (S : Cut v H) (hv : dot v v=0) (ho : avoids v H)
    (j : Fin M) (x : Frame l M I) :
    inPair v j x = S.anchor j (S.layout M x).1 + H.line (S.layout M x).2 := by
  let u := (x.1.2,x.2.2)
  have h1 := congrArg Prod.fst (S.slices u)
  have h2 := congrArg Prod.snd (S.slices u)
  apply Prod.ext
  · change primary v (x.1.1 j,u.1) = primary v (x.1.1 j,(S.origin (S.table u).1).1) +
      (H.line (S.table u).2).1
    rw [← H.pull_primary ho]
    exact congrArg (fun z => primary v (x.1.1 j,z)) h1
  · change secondary v (x.2.1 j,u.2) = secondary v (x.2.1 j,(S.origin (S.table u).1).2) +
      (H.line (S.table u).2).2
    rw [← H.pull_secondary hv ho]
    exact congrArg (fun z => secondary v (x.2.1 j,z)) h2

variable [DecidableEq I]

theorem static_card (S : Cut v H) :
    Fintype.card S.Static*l^(2*H.rank) = l^(2*Fintype.card I) := by
  have h := (Fintype.card_congr S.table).symm
  rw [Fintype.card_prod,Fintype.card_prod,vec_card,Space.both_card,vec_card] at h
  rwa [two_mul (Fintype.card I),pow_add]

theorem joint_card (S : Cut v H) (T : Cut w H.perp) :
    Fintype.card S.Static*l^2*Fintype.card T.Static ≤ l^(2*Fintype.card I) := by
  have hp : 0 < l := (Fact.out : l.Prime).pos
  have hd : 2*Fintype.card I + 2 ≤ 2*H.rank+2*H.perp.rank := by
    have := H.dimension
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2*H.rank+2*H.perp.rank) hp)
  calc
    _ = (Fintype.card S.Static*l^(2*H.rank))*(Fintype.card T.Static*l^(2*H.perp.rank))*l^2 := by
      rw [pow_add]
      ring
    _ = l^(2*Fintype.card I) * l^(2*Fintype.card I+2) := by
      rw [S.static_card,T.static_card,pow_add,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hd)

abbrev Key (S : Cut v H) (T : Cut w G) (M : ℕ) := Base S M × (Twins (ZMod l) × T.Static)

theorem key_card (S : Cut v H) (T : Cut w H.perp) (M : ℕ) :
    Fintype.card (Key S T M) ≤ Fintype.card (Frame l M I) := by
  rw [frame_card,frameDim,mul_add,pow_add]
  simp only [Key,Base,Fintype.card_prod,plane_card,ZMod.card]
  exact le_trans (le_of_eq (by rw [two_mul M,pow_add]; ring :
    l^M*l^M*Fintype.card S.Static*(l*l*Fintype.card T.Static) =
      l^(2*M)*(Fintype.card S.Static*l^2*Fintype.card T.Static)))
    (Nat.mul_le_mul_left _ (S.joint_card T))

end Cut
end BSV2.Appendix
