import BSV2.AppendixScaleFactoryLayout

/-! The reciprocal, mapping, full decks and paired books are charged
once. Only compact replay is multiplied by the number of lane groups. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N V t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {P : Bank.Plan b} {d : Ports} {xs : List (Layer I E)}
  {A₀ ell q k : ℕ} {α : ℝ}

def monoRate (b G U : ℕ) :=
  (G+1)*(Axis.buildRate b*U*(ShortCost.bits U)^32)+37+11*U

def buildCharge (b G N U : ℕ) := 580+N*max (monoRate b G U) (282+423*G)

def setupCharge (b G N U n : ℕ) := 65+inverseTime U+40*N+n*buildCharge b G N U

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [CommRing E] in
theorem layer_charge (x : Layer I E) (hU : 0<U) (hN : 0<N) (hF : F≤N) (hV : V≤N) :
    45+x.time b G F N V U ≤ buildCharge b G N U := by
  have hm := Nat.mul_le_mul_left N (le_max_left (monoRate b G U) (282+423*G))
  have hs := Nat.mul_le_mul_left N (le_max_right (monoRate b G U) (282+423*G))
  cases x with
  | mono M =>
    have hu : installMonoTime b G U N V≤73+N*monoRate b G U := installMono_bound b G N V U hU hV
    simp only [Layer.time,buildCharge]
    omega
  | shear M =>
    have ht := installShear_bound G F N hF hN
    simp only [Layer.time,buildCharge]
    omega

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [CommRing E] in
theorem install_charge (hU : 0<U) (hN : 0<N) (hF : F≤N) (hV : V≤N) :
    installTime b F N V U xs ≤ 3+xs.length*buildCharge b G N U := by
  unfold installTime
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := layer_charge (b:=b) x hU hN hF hV
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

omit [CommRing E] in
theorem full_charge (h : Whole J S) (hp : Bank.Paid P A₀ α) (hα : 0≤α)
    (hU : 0<U) (hN : 0<total I) (hF : F≤total I)
    (hcost : xs.length*adjustedRate b U A₀≤ell^q) :
    fullTime P d F U J S xs k ≤
      setupCharge b G (total I) U xs.length+5+k*(36+denseCap U ell q α S.card J.card) := by
  have hv : S.card≤total I := card_le_univ _
  have hbuild := install_charge (b:=b) (xs:=xs) hU hN hF hv
  have hwalk := active_walk_cap (ts:=tickets d F (total I) S.card U xs) (k:=k)
    (ell:=ell) (q:=q) hp hα
    (eligible_of_whole h) hU (by rw [tickets_length];exact hcost)
  unfold fullTime mappedTime time Grid.Moves.mapTime setupCharge
  omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
