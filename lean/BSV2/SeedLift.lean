import BSV2.SeedOrders

/-! The monic lift uses the least residues of the computed prime-field
polynomial. The phases and their scalings are specified by formulas. -/
namespace BSV2.Seed
open Polynomial Supply Lifting
variable {p d N L : ℕ} [hp : Fact p.Prime]

noncomputable section

def lifted (p d L : ℕ) [Fact p.Prime] : (ZMod (p^(d+1)))[X] :=
  monicOf (seed p L).natDegree (fun i => ((seed p L).coeff i).val)

theorem lifted_ok (hL : 0<L) :
    (lifted p d L).Monic ∧ (lifted p d L).natDegree=(seed p L).natDegree ∧
    (lifted p d L).map (reduce p d)=seed p L := by
  have : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  let _ := Fintype.ofFinite (GaloisField p (degree p L))
  have hm := (seed_ok (p:=p) hL).1.basic.1
  refine ⟨(monicOf_ok ..).1,(monicOf_ok ..).2,?_⟩
  ext i
  rw [lifted,coeff_map,monicOf_coeff]
  split
  next _ => rw [map_natCast,ZMod.natCast_zmod_val]
  next hi =>
    split
    next he => rw [map_one,he,hm.coeff_natDegree]
    next he => rw [map_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

abbrev RingAt (p d L : ℕ) [Fact p.Prime] := AdjoinRoot (lifted p d L)

def twist (p d L N : ℕ) [Fact p.Prime] : RingAt p d L :=
  (AdjoinRoot.root (lifted p d L)^(p^d))^(order p L/N)

def scale (p d L N : ℕ) [Fact p.Prime] : RingAt p d L :=
  AdjoinRoot.of (lifted p d L) (N : ZMod (p^(d+1)))⁻¹

theorem coprime (hL : 0<L) : p.Coprime (order p L) :=
  coprime_of_divides hp.out (degree_bounds p hL).1 (order_dvd hp.out _)

theorem ring_ok (p d : ℕ) [hp : Fact p.Prime] (hL : 0<L) :
    (∀ z : RingAt p d L, IsUnit z ∨ IsUnit (1+z)) ∧
    ∀ N, 0<N → N ∣ order p L → (twist p d L N)^N = 1 ∧
      ∀ j, 0<j → j<N → IsUnit ((twist p d L N)^j-1) := by
  obtain ⟨⟨hJ,a,ha,he⟩,_⟩ := seed_ok (p:=p) hL
  obtain ⟨hm,_,hf⟩ := lifted_ok (p:=p) (d:=d) hL
  have h := hf.trans he
  let π := AdjoinRoot.lift _ _ (lifted_eval h)
  have hi : IsIntegral (ZMod p) a := Algebra.IsIntegral.isIntegral _
  have hu := @survives (p:=p) (d:=d) _ _ _ _ _ π (kernel hi hm h)
    (nilpotent p d _) hp.out.pos
  constructor
  · intro z
    by_cases hz : π z=0
    · exact Or.inr (hu (by rw [map_add,hz,map_one,add_zero];exact one_ne_zero))
    exact Or.inl (hu hz)
  intro N hN hn
  have hroot : IsPrimitiveRoot (π (AdjoinRoot.root (lifted p d L))) (order p L) := by
    unfold π
    rw [AdjoinRoot.lift_root]
    exact ha
  constructor
  · rw [twist,← pow_mul,Nat.div_mul_cancel hn,← pow_mul,Nat.mul_comm,pow_mul]
    exact unit_principal π (kernel hi hm h) (nilpotent p d _) (by
      rw [map_pow,hroot.pow_eq_one])
  · intro j hj hj'
    apply hu
    rw [map_sub,map_one,map_pow,twist,map_pow,map_pow,sub_ne_zero]
    exact ((hroot.pow_of_coprime _ ((coprime hL).pow_left d)).pow hJ
      (Nat.div_mul_cancel hn).symm).pow_ne_one_of_pos_of_lt hj.ne' hj'

def phase (p d : ℕ) [hp : Fact p.Prime] (hL : 0<L) (hN : 0<N) (hn : N ∣ order p L) :
    Phase (RingAt p d L) N where
  pos := hN
  root := twist p d L N
  inv := scale p d L N
  periodic := ((ring_ok p d hL).2 _ hN hn).1
  sep := ((ring_ok p d hL).2 _ hN hn).2
  scale := by
    have hu := (ZMod.isUnit_iff_coprime N (p^(d+1))).mpr
      (((coprime hL).of_dvd_right hn).symm.pow_right _)
    have he := congrArg (AdjoinRoot.of (lifted p d L)) (ZMod.inv_mul_of_unit _ hu)
    rw [map_mul,map_natCast,map_one] at he
    exact he

end
end BSV2.Seed
