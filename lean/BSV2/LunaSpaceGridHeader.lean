import BSV2.GridRunFrame

/-! Fixed input slots in the cold frame, with their uniform word bounds. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Finset
noncomputable section
variable {p d : ℕ}

namespace Input

def header (x : Input p d) : Fin 12 → ℕ :=
  ![x.n,x.N,x.r,x.U,x.G,x.F,x.ticks,x.h,H x.n,ell x.n,x.lanes,x.packs]

theorem header_reg (x : Input p d) (i : Fin 12) : x.regs i.val = x.header i := by
  fin_cases i <;> rfl

def exponent (C D : ℕ) := max (max C D) 2

namespace Size
variable {x : Input p d} {C D : ℕ} (s : x.Size C D)
include s

theorem positive : 0<x.n := by
  by_contra! h
  have hn : x.n=0 := by omega
  have hs := s.large
  rw [hn] at hs
  exact (by decide : ¬16000≤ell 0) hs

omit s in theorem height_le : H x.n ≤ x.n+2 := by
  have h := (Nat.log_le_self 2 x.n.sqrt).trans (Nat.sqrt_le_self _)
  unfold H
  omega

theorem ell_height : ell x.n ≤ H x.n :=
  (Nat.le_self_pow (by decide : 8≠0) _).trans
    (Boundary.ell_power_le_height rfl (by have := s.large; omega))

theorem pow_height : 2^(H x.n) ≤ x.n+2 := by
  have hx := Cost.sqrt_lower s.positive
  have hy := Cost.H_pos x.n
  rw [show 2^H x.n = 2*2^(H x.n-1) by rw [← pow_succ',Nat.sub_add_cancel hy]]
  nlinarith [Nat.sqrt_le x.n]

omit s in theorem lanes_height : x.lanes ≤ H x.n := Planes.lanes_height ..

theorem rank_bound : x.U ≤ (x.n+2)^2 := by
  have he := s.ell_height
  have hl := s.large
  have h : 7*ell x.n^3 ≤ H x.n := by
    have he': 64≤ell x.n := by omega
    apply le_trans _ (Boundary.ell_power_le_height (ell:=ell x.n) (H:=H x.n) rfl he')
    calc
      _ ≤ ell x.n * ell x.n^3 := Nat.mul_le_mul_right _ (by omega)
      _ = ell x.n^4 := by ring
      _ ≤ ell x.n^8 := Nat.pow_le_pow_right (ell_pos _) (by decide)
  exact s.rank.trans ((Nat.pow_le_pow_right (by decide : 0<2) h).trans
    (s.pow_height.trans (Nat.le_self_pow (by decide : 2≠0) _)))

theorem header_bound (i : Fin 12) : x.header i ≤ (x.n+2)^(exponent C D) := by
  have hz : 2≤exponent C D := le_max_right ..
  have hc : C≤exponent C D := (le_max_left ..).trans (le_max_left ..)
  have hd : D≤exponent C D := (le_max_right ..).trans (le_max_left ..)
  have hbase : 0<x.n+2 := by omega
  have hp : x.n+2≤(x.n+2)^(exponent C D) :=
    Nat.le_self_pow (by omega) _
  have h2 := Nat.pow_le_pow_right hbase hz
  have hC := Nat.pow_le_pow_right hbase hc
  have hD := Nat.pow_le_pow_right hbase hd
  have hh := height_le (x:=x)
  have he := s.ell_height
  have hl := lanes_height (x:=x)
  have hk : x.packs ≤ x.r := Gen.chunks_bound (Boundary.lanes_pos ..)
  have hG : x.G ≤ (x.n+2)^2 := by
    have hg := s.axes
    nlinarith [Nat.zero_le (x.n^2)]
  fin_cases i
  · exact (Nat.le_add_right ..).trans hp
  · exact s.extent.trans hC
  · exact s.groups.trans hC
  · exact s.rank_bound.trans h2
  · exact hG.trans h2
  · exact (s.stride.trans s.extent).trans hC
  · exact ((show x.ticks ≤ 2*x.ticks by omega).trans s.steps).trans
      ((Nat.pow_le_pow_left (he.trans (hh.trans le_rfl)) D).trans hD)
  · exact (s.height.trans hh).trans hp
  · exact hh.trans hp
  · exact (he.trans hh).trans hp
  · exact (hl.trans hh).trans hp
  · exact (hk.trans s.groups).trans hC

end Size
end Input

namespace Family
variable (b : Family p d)

/-- The cold control base is two. The word base and input registers are
unchanged from the domain scope. -/
def coldFrame : Frame b.Index :=
  { b.scope.toFrame with
    control := ⟨fun _ => 2,fun _ => le_rfl⟩
    le := fun _ => Nat.le_add_left .. }

theorem header_wide (i : Fin 12) :
    Wide b.coldFrame (fun x => (b.data x).header i) :=
  ⟨Input.exponent b.C b.D,fun x => (b.size x).header_bound i⟩

theorem header_frozen (i : Fin 12) :
    Frozen b.coldFrame (fun x => (b.data x).header i) :=
  .reg i.val (b.header_wide i) (fun x => (b.data x).header_reg i)

theorem height : Frozen b.coldFrame (fun x => H (b.data x).n) :=
  b.header_frozen 8

theorem lanes_frozen : Frozen b.coldFrame (fun x => (b.data x).lanes) :=
  b.header_frozen 10

theorem lanes_height (x : b.Index) : (b.data x).lanes ≤ H (b.data x).n :=
  Input.Size.lanes_height (x:=b.data x)

theorem bitSpace (c : ℕ) : Wide b.coldFrame (fun x => 2^(c*(b.data x).lanes)) := by
  refine ⟨c,fun x => ?_⟩
  change 2^(c*(b.data x).lanes) ≤ ( (b.data x).n+2)^c
  rw [Nat.mul_comm c, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0<2) (b.lanes_height x)).trans
    (b.size x).pow_height) _

end Family
end
end BSV2.RAM.GridRun


