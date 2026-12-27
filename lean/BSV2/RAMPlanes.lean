import BSV2.RAMArithmetic

/-! Parallel arithmetic at a fixed modulus via b bit planes in one
word. Position a*L+i is set exactly when lane i contains residue a.
The word length increases by a constant factor depending only on b.
Every binary operation is a fixed Boolean formula on the planes. -/
namespace BSV2.RAM.Planes
variable {b L x y a d : ℕ}

def place (L a z : ℕ) := (z % 2^L) <<< (a*L)
def plane (L a z : ℕ) := (z >>> (a*L)) % 2^L

theorem place_lt (ha : a < b) (L z : ℕ) : place L a z < 2^(b*L) := by
  rw [place,Nat.shiftLeft_eq]
  have h := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt z (show 0 < 2^L by positivity))
    (show 0 < 2^(a*L) by positivity)
  rw [← pow_add, Nat.add_comm, ← Nat.succ_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L ha))

theorem place_bit (z : ℕ) (i : Fin L) :
    (place L a z).testBit (d*L+i.val) = true ↔ d = a ∧ z.testBit i.val = true := by
  have hi := i.isLt
  simp only [place,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
    decide_eq_true_eq]
  rcases lt_trichotomy d a with h|rfl|h
  · have h' := Nat.mul_le_mul_right L (show d+1 ≤ a from h)
    rw [Nat.succ_mul] at h'
    simp only [h.ne,false_and,iff_false]
    omega
  · simp
  · have h' := Nat.mul_le_mul_right L (show a+1 ≤ d from h)
    rw [Nat.succ_mul] at h'
    simp only [h.ne',false_and,iff_false]
    omega

theorem plane_bit (z : ℕ) (i : Fin L) :
    (plane L a z).testBit i.val = z.testBit (a*L+i.val) := by
  simp [plane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,i.isLt]

abbrev V (b L : ℕ) := Fin L → ZMod b

def Rep (v : V b L) (x : ℕ) :=
  x < 2^(b*L) ∧ ∀ (a : ZMod b) (i : Fin L), x.testBit (a.val*L+i.val) = true ↔ v i = a

theorem Rep.determines {v w : V b L} (hv : Rep v x) (hw : Rep w x) : v = w := by
  funext i
  exact (hv.2 _ i).mp ((hw.2 _ i).mpr rfl)

def clause (L : ℕ) (f : ZMod b → ZMod b → ZMod b) (p : ZMod b × ZMod b) (x y : ℕ) :=
  place L (f p.1 p.2).val ((x >>> (p.1.val*L)) &&& (y >>> (p.2.val*L)))

def combine (L : ℕ) (f : ZMod b → ZMod b → ZMod b) (x y : ℕ) : List (ZMod b × ZMod b) → ℕ
  | [] => 0
  | p::ps => clause L f p x y ||| combine L f x y ps

def letters (b : ℕ) : List (ZMod b) := List.ofFn (fun i : Fin b => (i.val : ZMod b))
def pairs (b : ℕ) := (letters b).flatMap (fun a => (letters b).map (a,·))

variable [NeZero b]

theorem mem_letters (a : ZMod b) : a ∈ letters b :=
  List.mem_ofFn.mpr ⟨⟨a.val,ZMod.val_lt a⟩,ZMod.natCast_zmod_val _⟩

theorem mem_pairs (a c : ZMod b) : (a,c) ∈ pairs b :=
  List.mem_flatMap.mpr ⟨a,mem_letters a,List.mem_map.mpr ⟨c,mem_letters c,rfl⟩⟩

variable {v w : V b L} (f : ZMod b → ZMod b → ZMod b)

theorem combine_lt (L x y : ℕ) (ps : List (ZMod b × ZMod b)) :
    combine L f x y ps < 2^(b*L) := by
  induction ps with
  | nil => exact Nat.pow_pos (by decide)
  | cons p ps ih => exact Nat.or_lt_two_pow (place_lt (ZMod.val_lt _) _ _) ih

theorem combine_bit (hv : Rep v x) (hw : Rep w y) (d : ZMod b) (i : Fin L)
    (ps : List (ZMod b × ZMod b)) :
    (combine L f x y ps).testBit (d.val*L+i.val) = true ↔
      (v i,w i) ∈ ps ∧ f (v i) (w i) = d := by
  induction ps with
  | nil => simp [combine]
  | cons p ps ih =>
    have he : d.val = (f p.1 p.2).val ↔ d = f p.1 p.2 :=
      ⟨fun e => by simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R:=ZMod b)) e,
        fun e => congrArg _ e⟩
    simp only [combine,Nat.testBit_or,Bool.or_eq_true,ih,clause,place_bit,he,Nat.testBit_and,
      Bool.and_eq_true,Nat.testBit_shiftRight,hv.2,hw.2,List.mem_cons]
    constructor
    · rintro (⟨rfl,ha,hc⟩|⟨hm,h⟩)
      · exact ⟨Or.inl (Prod.ext ha hc),by rw [ha,hc]⟩
      · exact ⟨Or.inr hm,h⟩
    · rintro ⟨h,rfl⟩
      rcases h with rfl|hm
      · exact Or.inl ⟨rfl,rfl,rfl⟩
      · exact Or.inr ⟨hm,rfl⟩

theorem combine_rep (hv : Rep v x) (hw : Rep w y) :
    Rep (fun i => f (v i) (w i)) (combine L f x y (pairs b)) := by
  refine ⟨combine_lt f _ _ _ _,fun d i => ?_⟩
  rw [combine_bit f hv hw,and_iff_right (mem_pairs _ _)]

end BSV2.RAM.Planes
