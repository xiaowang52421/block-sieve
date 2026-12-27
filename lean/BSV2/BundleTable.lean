import BSV2.BundleBuild

/-! Linking a full packet request to a single cell of the table. -/
namespace BSV2.Bundle
open Finset Boundary
variable {v P U c n b : ℕ}

theorem tau_mono (hv : 0<v) (hd : P ∣ v) : tau P ≤ tau v :=
  card_le_card fun _ hx => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hx).trans hd,hv.ne'⟩

theorem Ordinary.divides (o : Ordinary n v) (hd : P ∣ v) : Ordinary n P :=
  ⟨Nat.pos_of_dvd_of_pos hd o.pos,(tau_mono o.pos hd).trans o.count,
    (Nat.mul_le_mul_left _ (omega_le (Nat.mem_divisors.mpr ⟨hd,o.pos.ne'⟩))).trans_lt o.gap⟩

theorem Cut.word (h : Cut v P U) [NeZero b] (l : Large n b) (o : Ordinary n v)
    (hp : tau P ≤ cap n) (hc : c ∈ U.divisors) (F : ℕ → ZMod b) :
    stored n F (P*c) (degree P) = prefixWord n P c F := by
  have hd := Nat.dvd_of_mem_divisors hc
  have hh := h.restrict (dvd_refl P) hd
  have hm : P*c ∣ v := h.mul ▸ Nat.mul_dvd_mul_left P hd
  rw [stored,sourceValue,hh.take,hh.drop,Nat.mod_eq_of_lt (prefix_small l (o.divides hm) hh hp F)]

end BSV2.Bundle

namespace BSV2.RAM.Prefix
open BSV2.Bundle
variable {n b a d v P U c i L : ℕ} {m w : Mem} {F : ℕ → ZMod b}

theorem Table.left (t : Table m n a F) (k : Keeps d L m w) (h : a+capacity n ≤ d) :
    Table w n a F := by
  intro u j hu
  rw [k _ (Or.inl ((hu.location a).2.trans_le h)),t u j hu]

theorem requestLegal (h : Cut v P U) (hc : c ∈ U.divisors) (hm : P*c ≤ n.sqrt) :
    Legal n (P*c) (degree P) := by
  have hh := h.restrict (dvd_refl P) (Nat.dvd_of_mem_divisors hc)
  exact ⟨mem_initial.mpr ⟨hh.pos,hm⟩,hh.depth⟩

theorem Table.request [NeZero b] (t : Table m n a F) (l : Large n b)
    (o : Ordinary n v) (h : Cut v P U) (hp : Boundary.tau P ≤ BSV2.Bundle.cap n)
    (hc : c ∈ U.divisors) (hm : P*c ≤ n.sqrt) :
    m (location a n (P*c) (degree P)) = prefixWord n P c F :=
  (t _ _ (requestLegal h hc hm)).trans (h.word l o hp hc F)

end BSV2.RAM.Prefix
