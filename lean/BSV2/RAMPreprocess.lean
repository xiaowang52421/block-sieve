import BSV2.RAMStage
import BSV2.RAMPreSieve

/-! The grid tables and sieve are built in adjacent scratch areas.
The prime table has a fixed upper bound on its offset, for reuse when
the resolution depends on the successful stage. -/
namespace BSV2.RAM.Lookup
open Expr Sieve Cost
variable {d n S B : ℕ} {m : Mem}

def reserved (n : ℕ) := 259*n.sqrt+2
def primeAt (d n : ℕ) := d+reserved n
def total (n : ℕ) := reserved n+(n.sqrt+1)
def primeAddr := op .add (reg 1) (op .add (op .mul (lit 259) (reg 0)) (lit 2))
def makePrimes : Cmd := .save (reg 1) (.save primeAddr preSieve)
def both : Cmd := .seq prepare makePrimes

structure Built (m : Mem) (d n S : ℕ) : Prop where
  tables : Tables m d n S
  tags : Tags m d n S
  primes : Primes m (primeAt d n) n.sqrt

theorem reserved_le (hu : S ≤ n.sqrt) : footprint n S ≤ reserved n := by
  unfold footprint size reserved
  omega

theorem end_eq (d n S : ℕ) : endTags d n S = d+footprint n S := by
  unfold endTags tagsAt sumsAt footprint
  omega

theorem primes_built (s : Mem) (hw : d+total n ≤ B) (hb : 259 ≤ B) :
    ∃ w, Cmd.Runs m (params s d n S) B (28+82*n.sqrt*ell n) w makePrimes ∧
      Keeps (primeAt d n) (n.sqrt+1) m w ∧ Primes w (primeAt d n) n.sqrt := by
  let u := params s d n S
  let v := push u n.sqrt
  have hl : primeAt d n+(n.sqrt+1) ≤ B := by rwa [primeAt,Nat.add_assoc]
  unfold total reserved at hw
  have a := slot_ok m 1 (s:=u) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  have b := slot_ok m 1 (s:=v) (x:=d) rfl (by omega : d ≤ B)
  have c := slot_ok m 0 (s:=v) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  have r := mul_ok (lit_ok m v hb) c (by omega)
  have t := add_ok b (add_ok r (lit_ok m v (by omega : 2 ≤ B)) (by omega)) (by omega)
  obtain ⟨w,hc,hk⟩ := pre_sieve (s:=push v (primeAt d n)) m hl rfl rfl
  have h := pre_sieve_time n
  exact ⟨w,(Cmd.save_ok a (Cmd.save_ok t hc)).mono (by omega),hk⟩

theorem both_ok (m s : Mem) (hn : 0 < n) (hs : 0 < S) (hu : S ≤ n.sqrt)
    (hw : (n+2)^50 ≤ B) (hd : d+total n ≤ B) :
    ∃ w, Cmd.Runs m (params s d n S) B (7400*(n.sqrt+1)*ell n) w both ∧
      Keeps d (total n) m w ∧ Built w d n S := by
  have hl : endTags d n S ≤ primeAt d n := by
    rw [end_eq]
    exact Nat.add_le_add_left (reserved_le hu) d
  have hb : primeAt d n+(n.sqrt+1) ≤ B := by rwa [primeAt,Nat.add_assoc]
  have h : Space d n S B := ⟨hn,hs,(allowance_fits hu).trans hw,by omega⟩
  obtain ⟨v,hv,hk,ht,hg⟩ := prepare_ok h m s hu
  have h259 : 259 ≤ B := by
    have h1 := Nat.sqrt_pos.mpr hn
    unfold total reserved at hd
    omega
  obtain ⟨w,hc,hk',hp⟩ := primes_built (S:=S) (m:=v) s hd h259
  have hframe := hk.subset (le_refl d) (Nat.add_le_add_left (reserved_le hu) d)
  unfold endTags at hl
  refine ⟨w,(Cmd.seq_ok hv hc).mono ?_,hframe.adjacent hk',
    tables_left ht hk' (by omega),⟨hg.1.left hk' (by omega),hg.2.left hk' hl⟩,hp⟩
  nlinarith [ell_pos n]

end BSV2.RAM.Lookup
