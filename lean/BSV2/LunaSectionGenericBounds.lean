import BSV2.LunaReachShearFill
import BSV2.ShearSound

/-! Bounds for a bank filled at a supplied width, independently of the
sieve's padding convention. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM

private theorem genAdd {D u v i : ℕ} (hd : 2 ≤ D) (hu : u ≤ D^i) (hv : v ≤ D^i) :
    u+v ≤ D^(i+1) := by
  calc
    u+v ≤ D^i+D^i := Nat.add_le_add hu hv
    _ = D^i*2 := by ring
    _ ≤ D^i*D := Nat.mul_le_mul_left _ hd
    _ = D^(i+1) := (pow_succ ..).symm

private theorem genCub {D : ℕ} (hd : 2 ≤ D) : 1+D^2 ≤ D^3 := by
  have h : 1 ≤ D^2 := Nat.one_le_pow _ _ (by omega)
  rw [show D^3 = D^2*D by ring]
  exact (Nat.add_le_add_right h _).trans (by
    calc D^2+D^2 = D^2*2 := by ring
         _ ≤ D^2*D := Nat.mul_le_mul_left _ hd)

private theorem generic_aux {v d N D Q g t : ℕ}
    (hd : 2 ≤ D) (hq : 2 ≤ Q) (hDQ : D ≤ Q) (hNQ : N ≤ Q) (htQ : t+2 ≤ Q)
    (hc : v+g+2 ≤ D^2) (hg' : g+1 ≤ D^2) (hp : 2^g ≤ N) (hn : 0 < N) :
    duration v g d ≤ N*D^(2*d+24) ∧
    size v g + steps v g d ≤ N*D^(2*d+24) ∧
    t + (size v g + steps v g d) ≤ Q^(24*d+32) ∧
    ceiling t v g d ≤ Q^(24*d+32) := by
  have hd' : 0 < D := by omega
  have hq' : 0 < Q := by omega
  have hsp : space v g ≤ N*D^14 := by
    calc
      space v g ≤ 2^g*(v+g+2)^7 := space_le ..
      _ ≤ N*(D^2)^7 := Nat.mul_le_mul hp (Nat.pow_le_pow_left hc _)
      _ = N*D^14 := by rw [← pow_mul]
  have hsz : size v g ≤ N*D^16 := by
    calc
      size v g = (g+1)*space v g := rfl
      _ ≤ D^2*(N*D^14) := Nat.mul_le_mul hg' hsp
      _ = N*D^16 := by ring
  have hst : steps v g d ≤ N*D^(2*d) := by
    calc
      steps v g d = 2^g*(v+g+2)^d := rfl
      _ ≤ N*(D^2)^d := Nat.mul_le_mul hp (Nat.pow_le_pow_left hc _)
      _ = N*D^(2*d) := by rw [pow_mul]
  let W := N*D^(2*d)
  have hW : 1 ≤ W := Nat.mul_pos hn (pow_pos hd' _)
  have hD6 : 64 ≤ D^6 := (show 2^6 ≤ D^6 from Nat.pow_le_pow_left hd 6)
  have hdur : duration v g d ≤ W*D^9 := by
    have hs : steps v g d+41 ≤ W*D^6 := by
      calc
        _ ≤ W*42 := by change steps v g d ≤ W at hst; omega
        _ ≤ W*D^6 := Nat.mul_le_mul_left _ (by omega)
    have hw : 5 ≤ W*D^6 := by
      have := Nat.le_mul_of_pos_left (D^6) (by omega : 0 < W)
      omega
    have he : 1+D^2 ≤ D^3 := genCub hd
    calc
      duration v g d = 5+(g+1)*(steps v g d+41) := rfl
      _ ≤ W*D^6+D^2*(W*D^6) := Nat.add_le_add hw (Nat.mul_le_mul hg' hs)
      _ = W*D^6*(1+D^2) := by ring
      _ ≤ W*D^6*D^3 := Nat.mul_le_mul_left _ he
      _ = W*D^9 := by ring
  have hbank : size v g + steps v g d ≤ N*D^(2*d+24) := by
    have hz : size v g ≤ N*D^(2*d+16) :=
      hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd' (by omega)))
    have hs : steps v g d ≤ N*D^(2*d+16) :=
      hst.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd' (by omega)))
    calc
      _ ≤ N*D^(2*d+16)+N*D^(2*d+16) := Nat.add_le_add hz hs
      _ = N*(D^(2*d+16)*2) := by ring
      _ ≤ N*(D^(2*d+16)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
      _ = N*D^(2*d+17) := congrArg (fun z => N*z) (pow_succ D (2*d+16)).symm
      _ ≤ N*D^(2*d+24) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd' (by omega))
  have hdur' : duration v g d ≤ N*D^(2*d+24) := by
    calc
      _ ≤ W*D^9 := hdur
      _ = N*D^(2*d+9) := by dsimp [W]; rw [pow_add,mul_assoc]
      _ ≤ N*D^(2*d+24) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd' (by omega))
  have hpQ : N*D^(2*d+24) ≤ Q^(2*d+25) := by
    calc
      _ ≤ Q*Q^(2*d+24) := Nat.mul_le_mul hNQ (Nat.pow_le_pow_left hDQ _)
      _ = Q^(2*d+25) := by rw [show 2*d+25=(2*d+24)+1 by omega,pow_succ]; ring
  have hwQ : t + (size v g + steps v g d) ≤ Q^(24*d+32) := by
    have ht : t ≤ Q^(2*d+25) :=
      (show t ≤ Q by omega).trans (Nat.le_self_pow (by omega : 2*d+25 ≠ 0) _)
    exact (genAdd hq ht (hbank.trans hpQ)).trans
      (Nat.pow_le_pow_right hq' (by omega))
  have hsQ : size v g ≤ Q^17 := by
    calc
      _ ≤ N*D^16 := hsz
      _ ≤ Q*Q^16 := Nat.mul_le_mul hNQ (Nat.pow_le_pow_left hDQ _)
      _ = Q^17 := by rw [pow_succ]; ring
  have htQ' : t+2 ≤ Q^17 := by
    have ht : t+2 ≤ Q := htQ
    exact ht.trans (Nat.le_self_pow (by decide : 17 ≠ 0) _)
  have hsizeQ : t+size v g+2 ≤ Q^18 := by
    simpa only [show 17+1=18 by decide,add_assoc,add_left_comm,add_comm] using
      (genAdd hq htQ' hsQ)
  have hcQ : v+g+2 ≤ Q^2 := hc.trans (Nat.pow_le_pow_left hDQ _)
  have hpowQ : 2^g ≤ Q := hp.trans hNQ
  have hceil : ceiling t v g d ≤ Q^(24*d+32) := by
    have hbase : (t+size v g+2)*(v+g+2)*2^g ≤ Q^21 := by
      calc
        _ ≤ (Q^18*Q^2)*Q := Nat.mul_le_mul (Nat.mul_le_mul hsizeQ hcQ) hpowQ
        _ = Q^21 := by ring
    unfold ceiling
    calc
      _ ≤ (Q^21)^d := Nat.pow_le_pow_left hbase _
      _ = Q^(21*d) := (pow_mul ..).symm
      _ ≤ Q^(24*d+32) := Nat.pow_le_pow_right hq' (by omega)
  exact ⟨hdur',hbank,hwQ,hceil⟩

theorem generic_bounds {v d N H g t : ℕ} (hv : v ≤ H) (hg : g ≤ 2*H)
    (hp : 2^g ≤ N) :
    duration v g d ≤ N*(H+2)^(2*d+24) ∧
    size v g + steps v g d ≤ N*(H+2)^(2*d+24) ∧
    t + (size v g + steps v g d) ≤ (t+N+H+2)^(24*d+32) ∧
    ceiling t v g d ≤ (t+N+H+2)^(24*d+32) := by
  have hc : v+g+2 ≤ (H+2)^2 := by nlinarith
  have hg' : g+1 ≤ (H+2)^2 := by omega
  exact generic_aux (by omega) (by omega) (by omega) (by omega) (by omega)
    hc hg' hp ((pow_pos (by decide : 0 < (2:ℕ)) _).trans_le hp)
end BSV2.Appendix.Gen.Emit.Bank