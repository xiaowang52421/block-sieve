import BSV2.Size
import BSV2.BoundaryFactors

/-! Fixed-modulus assembly; a bounded exhaustive inverse table is sufficient. -/
namespace BSV2
open Finset

def ordinary (n : ℕ) (v : ℕ) : Bool :=
  decide (v.divisors.card ≤ (H n)^30 ∧ ∀ p ∈ v.primeFactors, v.factorization p ≤ 80*ell n)

def strideOf (n : ℕ) := 8192*(ell n)^2 + 1

theorem ordinary_stride (n S : ℕ) :
    ∀ v ∈ window n S, ordinary n v → 2*ArithmeticFunction.cardFactors v < strideOf n := by
  intro v hv ho
  have hreg : v ∈ Boundary.regular n n.sqrt (width n S) (H n) (ell n) :=
    Boundary.mem_regular.mpr ⟨mem_union_left _ hv,of_decide_eq_true ho⟩
  have he := Boundary.regular_omega_le rfl hreg
  rw [Boundary.bigOmega_eq] at he
  rw [ArithmeticFunction.cardFactors_apply]
  unfold strideOf ell
  omega

abbrev Part (b : ℕ) := {p // p ∈ b.primeFactors}

namespace Part
variable {b : ℕ}

def exponent (p : Part b) := b.factorization p.val - 1

def modulus (p : Part b) := p.val^(exponent p + 1)

theorem prime (p : Part b) : Nat.Prime p.val := Nat.prime_of_mem_primeFactors p.property

theorem modulus_eq (p : Part b) : modulus p = p.val^(b.factorization p.val) := by
  have h : 0 < b.factorization p.val := Boundary.factorization_pos p.property
  rw [modulus, exponent, Nat.sub_add_cancel h]

theorem modulus_dvd (p : Part b) : modulus p ∣ b := by
  rw [modulus_eq]
  exact Nat.ordProj_dvd ..

def project (p : Part b) : ZMod b →+* ZMod (modulus p) := ZMod.castHom (modulus_dvd p) _

theorem joint [NeZero b] {x y : ZMod b}
    (he : ∀ p : Part b, project p x = project p y) : x = y := by
  let z := x-y
  have h : b ∣ z.val := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro r k hr hk
    by_cases h0 : k=0
    · simp [h0]
    have hrb := (dvd_pow_self r h0).trans hk
    let p : Part b := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hrb, NeZero.ne _⟩⟩
    have hz : project p z = 0 := by unfold z; rw [map_sub,he p,sub_self]
    rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff,modulus_eq] at hz
    exact (Nat.pow_dvd_pow _ ((hr.pow_dvd_iff_le_factorization (NeZero.ne b)).mp hk)).trans hz
  have hz : z = 0 := by rw [← ZMod.natCast_zmod_val z, ZMod.natCast_eq_zero_iff]; exact h
  exact sub_eq_zero.mp hz

/-- All searches here have length at most b, independent of n. -/
def reassemble (r : (p : Part b) → ZMod (modulus p)) : ZMod b :=
  (((range b).filter fun (a : ℕ) => ∀ p : Part b, project p (a:ZMod b) = r p).sup id : ℕ)

theorem reassemble_eq [NeZero b] (r : (p : Part b) → ZMod (modulus p))
    (x : ZMod b) (h : ∀ p, r p = project p x) : reassemble r = x := by
  let I := (range b).filter (fun (a : ℕ) => ∀ p : Part b, project p (a:ZMod b) = r p)
  have hx : x.val ∈ I := mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
    fun p => by rw [ZMod.natCast_zmod_val, h p]⟩
  have hs : I.sup id = x.val := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f:=id) hx)
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
    have he : (i:ZMod b) = x := joint (fun p => (hi2 p).trans (h p))
    exact (show i = x.val by rw [← he,ZMod.val_natCast_of_lt (mem_range.mp hi1)]).le
  change (↑(I.sup id) : ZMod b) = x
  rw [hs,ZMod.natCast_zmod_val]

end Part

variable {n b d L S : ℕ}

theorem project_input {F f : ℕ → ZMod b} (hf : OnTable n F (pref f)) (p : Part b) :
    OnTable n (Part.project p ∘ F) (pref (Part.project p ∘ f)) := by
  intro q hq
  simp only [Function.comp_apply,hf q hq,pref,map_sum]

theorem project_output (f g : ℕ → ZMod b) (p : Part b) (q : ℕ) :
    pref (dirMul (Part.project p ∘ f) (Part.project p ∘ g)) q =
      Part.project p (pref (dirMul f g) q) := by
  simp only [pref, dirMul, map_sum,map_mul,Function.comp_apply]

abbrev DesignFamily (b n L S : ℕ) :=
  (p : Part b) → Supply.Design p.val (Part.exponent p) n L S

theorem family_nonempty (hb : 2 ≤ b) (hm : 6*b ≤ n.sqrt) (hs : S ≤ n.sqrt)
    (hl : 0 < L) (hapr : n.sqrt^4 < Supply.allPrimes L)
    (henough : Supply.padding n * (18*(L+1)^2) ≤ S) : Nonempty (DesignFamily b n L S) := by
  have hx (p : Part b) : Nonempty (Supply.Design p.val (Part.exponent p) n L S) := by
    have : Fact p.val.Prime := ⟨Part.prime p⟩
    have hle : p.val ≤ b := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp p.property).2.1
    exact Supply.choose _ _ ((Nat.mul_le_mul_left _ hle).trans hm) hs hl hapr henough
  exact ⟨fun p => Classical.choice (hx p)⟩

noncomputable def parallel (D : DesignFamily b n L S) (T : Labels n S)
    (F G : ℕ → ZMod b) (q : ℕ) :=
  Part.reassemble (fun p : Part b => (D p).data.full T (strideOf n) (ordinary n)
    (Part.project p ∘ F) (Part.project p ∘ G) q)

theorem parallel_exact [NeZero b] (D : DesignFamily b n L S) (T : Labels n S)
    {f g F G : ℕ → ZMod b} (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (parallel D T F G) (pref (dirMul f g)) := by
  intro q hq
  apply Part.reassemble_eq
  intro p
  exact ((D p).data.full_exact T _ _ (ordinary_stride n S)
    (project_input hf p) (project_input hg p) q hq).trans (project_output f g p q)

theorem fixed_correct (hb : 2 ≤ b) (hm : 6*b ≤ n.sqrt) (hS : 32 ≤ S) (hs : S ≤ n.sqrt)
    (hl : 0 < L) (hapr : n.sqrt^4 < Supply.allPrimes L)
    (henough : Supply.padding n * (18*(L+1)^2) ≤ S) :
    ∃ D : DesignFamily b n L S, ∀ (f g F G : ℕ → ZMod b),
      OnTable n F (pref f) → OnTable n G (pref g) →
      OnTable n (parallel D (Grid.labels n S hS hs) F G) (pref (dirMul f g)) := by
  have : NeZero b := ⟨by omega⟩
  obtain ⟨D⟩ := family_nonempty hb hm hs hl hapr henough
  exact ⟨D,fun _ _ _ _ hF hG => parallel_exact D _ hF hG⟩

end BSV2

