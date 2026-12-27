import BSV2.Stripe

/-! Reverse the physical row/frequency swap, with a proof for both kinds
of padding. Strips extending past the period may never enter the reverse sum. -/
namespace BSV2.Wave
open Packed FourierData Finset
open Boundary (chunks lanes laneExp lanes_pos)
variable {n S b N h : ℕ} {P : Layout S}

theorem idx_major (d : Group b h N) (i : Lane b h) (hk : index d i < N) :
    major b h (⟨_,hk⟩ : Fin N) = d := by
  apply Fin.ext
  change (d.val*lanes b h+i.val)/lanes b h = d.val
  rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ (lanes_pos ..),
    Nat.div_eq_of_lt i.isLt,Nat.zero_add]

theorem idx_minor (d : Group b h N) (i : Lane b h) (hk : index d i < N) :
    minor b h (⟨_,hk⟩ : Fin N) = i := by
  apply Fin.ext
  change (d.val*lanes b h+i.val)%lanes b h = i.val
  rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

def row (j : Level n) {P : Layout S} (d : Group b (H n) P.r) (s : Lane b (H n))
    (hu : index d s < P.r) : Fin (P.len n) :=
  ⟨index d s + P.r*j.val, by
    have hj := Nat.mul_le_mul_left P.r j.isLt
    rw [Nat.mul_succ] at hj
    unfold Layout.len
    omega⟩

theorem site_row (j : Level n) (d : Group b (H n) P.r) (s : Lane b (H n))
    (hu : index d s < P.r) (k : Fin P.N) (a : Fin P.e) :
    site (lanes_pos b (H n)) (k,row j d s hu,a) = (j,s,d,k,a) := by
  have hh : high (row (P:=P) j d s hu) = j := by
    apply Fin.ext
    change (index d s + P.r*j.val)/P.r = _
    rw [Nat.add_mul_div_left _ _ P.lanesPos,Nat.div_eq_of_lt hu,Nat.zero_add]
  have hl : low (row (P:=P) j d s hu) = (⟨_,hu⟩ : Fin P.r) := by
    apply Fin.ext
    change (index d s + P.r*j.val)%P.r = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
  simp only [site,hh,Prod.mk.injEq,true_and,and_true]
  constructor
  · change minor b (H n) (low (row (P:=P) j d s hu)) = _
    rw [hl,idx_minor]
  · change major b (H n) (low (row (P:=P) j d s hu)) = _
    rw [hl,idx_major]

theorem deposited (x : Frequencies n P → ZMod b) (j : Level n) (d : Group b (H n) P.r)
    (s : Lane b (H n)) (k : Fin P.N) (a : Fin P.e) :
    deposit (site (lanes_pos b (H n))) x (j,s,d,k,a) =
      if hu : index d s < P.r then x (k,row j d s hu,a) else 0 := by
  split
  next hu =>
    rw [← site_row j d s hu k a]
    simp [deposit,(site_inj _).eq_iff]
  next hu =>
    apply sum_eq_zero
    rintro ⟨l,w,c⟩ _
    refine ite_eq_right fun he => hu ?_
    simp only [site,Prod.mk.injEq] at he
    rw [← he.2.1,← he.2.2.1]
    exact (index_eq b (H n) (low w)).trans_lt (low w).isLt

variable [NeZero b]

def restoreIn (x : Strips b (H n) P.N (Slots P n)) (j : Level n) (u : Group b (H n) P.r)
    (d : Group b (H n) P.N) (a : Fin P.e) (s : Lane b (H n)) :=
  if hu : index u s < P.r then x d (row j u s hu,a) else writeVec 0

def restoreOut (x : Strips b (H n) P.N (Slots P n)) (j : Level n)
    (u : Group b (H n) P.r) (d : Group b (H n) P.N) (a : Fin P.e) :=
  sweeps (restoreIn x j u d a) (laneExp b (H n))

def restore (x : Strips b (H n) P.N (Slots P n)) : Rows b n P :=
  fun j z => restoreOut x j z.1 (major b (H n) z.2.1) z.2.2 (minor b (H n) z.2.1)

theorem restore_eq (x : Frequencies n P → ZMod b) :
    restore (stripe (H n) x) = packRows (deposit (site (lanes_pos ..)) x) := by
  funext j ⟨u,k,a⟩
  let v : Lane b (H n) → Vec b (H n) := fun s =>
    if hu : index u s < P.r then packGroup x (major b (H n) k) (row j u s hu,a) else 0
  have ht : restoreIn (stripe (H n) x) j u (major b (H n) k) a = writeVec ∘ v := by
    funext i
    simp only [restoreIn,stripe,Function.comp_apply,v]
    split <;> rfl
  simp only [restore,restoreOut,ht,transpose_vec,packRows]
  apply congrArg writeVec
  funext s
  rw [deposited]
  unfold v
  split
  · simp only [packGroup,index_eq,dite_eq_left k.isLt]
  · rfl

end BSV2.Wave
