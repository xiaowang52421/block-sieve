import BSV2.PowerBasisLift

/-! The unique lift of the residue generator of order J is also a power
basis. The phases in the program are obtained from that lift by taking
powers. This identifies the two constructions without a change of basis
in the algorithm. -/
namespace BSV2.Seed
open Supply Lifting
variable {p L d J D : ℕ} {E K : Type} [CommRing E] [Field K]

private theorem fixed_power {E : Type} [CommRing E] (hp : 0 < p)
    (hJ : J ∣ p^D-1) {z : E} (hz : z^J=1) (t : ℕ) :
    z^(p^(D*t)) = z := by
  have ha : z^(p^D) = z := by
    have hc : z^(p^D-1) = 1 := by
      obtain ⟨i,hi⟩ := hJ
      rw [hi,pow_mul,hz,one_pow]
    have hd : 0 < p^D := Nat.pow_pos hp
    calc
      _ = z^(p^D-1+1) := by rw [Nat.sub_add_cancel hd]
      _ = _ := by rw [pow_succ,hc,one_mul]
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,ha]

private theorem kill_principal (π : E →+* K) (hk : ∀ x, π x = 0 → (p:E) ∣ x)
    (hnil : (p:E)^(d+1) = 0) (hD : 0 < D) {z : E} (hz : π z = 1) :
    z^(p^(D*(d+1))) = 1 := by
  have h : d ≤ D*(d+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hD)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
  rw [ht,pow_add,pow_mul,unit_principal π hk hnil hz,one_pow]

private theorem same_lift (π : E →+* K) (hk : ∀ x, π x = 0 → (p:E) ∣ x)
    (hnil : (p:E)^(d+1) = 0) (hp : 0 < p) (hD : 0 < D)
    (hpos : 0 < J) (hJ : J ∣ p^D-1) {x y : E}
    (hx : x^J = 1) (hy : y^J = 1) (he : π x = π y) : x = y := by
  have hr : y^(J-1)*y = 1 := by rw [← pow_succ,Nat.sub_add_cancel hpos,hy]
  have hz : (x*y^(J-1))^J = 1 := by
    rw [mul_pow,hx,pow_right_comm,hy,one_pow,one_mul]
  have hm : π (x*y^(J-1)) = 1 := by
    rw [map_mul,he,← map_mul,mul_comm,hr,map_one]
  have hs := kill_principal π hk hnil hD hm
  rw [fixed_power hp hJ hz] at hs
  calc
    x = x*(y^(J-1)*y) := by rw [hr,mul_one]
    _ = y := by rw [← mul_assoc,hs,one_mul]

noncomputable def henselRoot (p d L : ℕ) [Fact p.Prime] : RingAt p d L :=
  AdjoinRoot.root (lifted p d L) ^ (p^(degree p L*(d+1)))

theorem primitive_basis (p d : ℕ) [hp : Fact p.Prime] (hL : 0<L) :
    let η := AdjoinRoot.root (lifted p d L)
    let ξ := henselRoot p d L
    IsPrimitiveRoot ξ (order p L) ∧
    (p:RingAt p d L) ∣ ξ-η ∧
    (∀ x : RingAt p d L, x^(order p L) = 1 → (p:RingAt p d L) ∣ x-η → x = ξ) ∧
    (∃ B : PowerBasis (ZMod (p^(d+1))) (RingAt p d L), B.gen = ξ ∧ B.dim = rank p L) ∧
    ∀ N, twist p d L N = (ξ^(p^d))^(order p L/N) := by
  let η := AdjoinRoot.root (lifted p d L)
  let ξ := henselRoot p d L
  obtain ⟨⟨hJ,a,ha,he⟩,_⟩ := seed_ok (p:=p) hL
  obtain ⟨hm,hdegree,hf⟩ := lifted_ok (p:=p) (d:=d) hL
  have h := hf.trans he
  let π := AdjoinRoot.lift _ _ (lifted_eval h)
  have hi : IsIntegral (ZMod p) a := Algebra.IsIntegral.isIntegral _
  have hk : ∀ x, π x = 0 → (p:RingAt p d L) ∣ x := kernel hi hm h
  have hn := nilpotent p d (lifted p d L)
  have hD := (degree_bounds p hL).1
  have hd := order_dvd hp.out L
  have heη : π η = a := AdjoinRoot.lift_root ..
  have heξ : π ξ = a := by
    change π (η^(p^(degree p L*(d+1)))) = a
    rw [map_pow,heη,fixed_power hp.out.pos hd ha.pow_eq_one]
  have hh : π (η^(order p L)) = 1 := by rw [map_pow,heη,ha.pow_eq_one]
  have hξ : ξ^(order p L) = 1 := by
    change (η^(p^(degree p L*(d+1))))^(order p L) = 1
    rw [pow_right_comm]
    exact kill_principal π hk hn hD hh
  refine ⟨⟨hξ,fun k hpow => ha.dvd_of_pow_eq_one k ?_⟩,hk _ ?_,?_,?_,?_⟩
  · rw [← heξ,← map_pow,hpow,map_one]
  · change π (ξ-η) = 0
    rw [map_sub,heξ,heη,sub_self]
  · intro x hx hsub
    refine same_lift π hk hn hp.out.pos hD hJ hd hx hξ ?_
    obtain ⟨z,hz⟩ := hsub
    have hπ : π (p:RingAt p d L) = 0 := by
      rw [map_natCast,CharP.cast_eq_zero]
    have heq : π (x-η) = 0 := by rw [hz,map_mul,hπ,zero_mul]
    rw [map_sub,heη,sub_eq_zero] at heq
    exact heq.trans heξ.symm
  · have hgen : π ξ = π (AdjoinRoot.powerBasis' hm).gen := by
      rw [AdjoinRoot.powerBasis'_gen]
      exact heξ.trans heη.symm
    obtain ⟨B,hb,hb'⟩ := power_basis_lift π hk hn _ hgen
    exact ⟨B,hb,hb'.trans ((AdjoinRoot.powerBasis'_dim _).trans hdegree)⟩
  · intro N
    have hη : (η^(p^d))^(order p L) = 1 := by
      rw [pow_right_comm]
      exact unit_principal π hk hn hh
    have eq : ξ^(p^d) = η^(p^d) := by
      change (η^(p^(degree p L*(d+1))))^(p^d) = _
      rw [pow_right_comm,fixed_power hp.out.pos hd hη]
    exact congrArg (fun z => z^(order p L/N)) eq.symm

end BSV2.Seed
