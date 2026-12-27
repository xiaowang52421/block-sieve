import BSV2.AppendixScriptOps

/-! A single base-ring script realizing a family of transformations on
extension rows. The extension rank multiplies the number of calls exactly
in the upper bound. Fixed mixing and scalars use no recursive calls. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K E X I J O A : Type} [CommRing K] [CommRing E] [Algebra K E]
  [Fintype X] {l c m n : ℕ} {F : Phase K l} {B : PowerVec K E c}

abbrev BatchMap (E X I O : Type) := Family (Batch I X) (Batch O X) E

def decode (B : PowerVec K E c) {f : ℕ} (x : RowsAt K X (I × Fin c) f) :
    Batch I X f → E := fun z => B.decode (fun i => x (z.1,i) z.2)

def encode (B : PowerVec K E c) {f : ℕ} (x : Batch I X f → E) :
    RowsAt K X (I × Fin c) f := fun j z => B.encode (x (j.1,z)) j.2

omit [Fintype X] in
theorem decode_encode (B : PowerVec K E c) {f : ℕ} (x : Batch I X f → E) :
    decode B (encode B x) = x := by
  funext ⟨i,z⟩
  exact B.decode_encode (x (i,z))

omit [Fintype X] in
theorem encode_decode (B : PowerVec K E c) {f : ℕ} (x : RowsAt K X (I × Fin c) f) :
    encode B (decode B x) = x := by
  funext ⟨i,j⟩ z
  exact congrFun (B.encode_decode (fun a => x (i,a) z)) j

def expand (B : PowerVec K E c) (g : BatchMap E X I O) : MapAt K X (I × Fin c) (O × Fin c) :=
  fun f x => encode B (g f (decode B x))

def Built (F : Phase K l) (B : PowerVec K E c) (g : BatchMap E X I O) (n : ℕ) :=
  Has F (expand B g) (n*c)

namespace Built
variable {g : BatchMap E X I O}

theorem mono (h : Built F B g m) (hm : m ≤ n) : Built F B g n :=
  Has.mono h (Nat.mul_le_mul_right _ hm)

theorem congr (h : Built F B g m) {k : BatchMap E X I O}
    (he : ∀ f x i, g f x i = k f x i) : Built F B k m := by
  have he' : g = k := by funext f x i; exact he f x i
  rwa [← he']

theorem input (h : Built F B g m) (s : I → J) :
    Built F B (X:=X) (I:=J) (O:=O) (fun f x => g f (fun y => x (s y.1,y.2))) m :=
  Has.input h (fun z => (s z.1,z.2))

theorem post (h : Built F B g m) (s : J → O) :
    Built F B (X:=X) (O:=J) (fun f x y => g f x (s y.1,y.2)) m :=
  Has.post h (fun z : J × Fin c => (s z.1,z.2))

theorem copy (F : Phase K l) (B : PowerVec K E c) (X : Type) [Fintype X] (s : O → I) :
    Built F B (X:=X) (I:=I) (O:=O) (fun _ x y => x (s y.1,y.2)) 0 := by
  rw [Built,zero_mul]
  exact (Has.copy F X (fun y : O × Fin c => (s y.1,y.2))).congr fun _ x i j =>
    (congrFun (congrFun (encode_decode B x) (s i.1,i.2)) j).symm

theorem seq (h : Built F B g m) {k : BatchMap E X O J} (hk : Built F B k n) :
    Built F B (X:=X) (O:=J) (fun f x => k f (g f x)) (m+n) := by
  rw [Built,add_mul]
  exact (Has.seq h hk).congr fun _ _ _ _ => by simp only [expand,decode_encode]

theorem fork (h : Built F B g m) {k : BatchMap E X I J} (hk : Built F B k n) :
    Built F B (X:=X) (O:=O ⊕ J)
      (fun f x p => Sum.elim (fun o => g f x (o,p.2)) (fun j => k f x (j,p.2)) p.1)
      (m+n) := by
  rw [Built,add_mul]
  have hr := (Has.fork h hk).post (fun y : (O ⊕ J) × Fin c =>
    Sum.elim (fun o => Sum.inl (o,y.2)) (fun j => Sum.inr (j,y.2)) y.1)
  refine hr.congr ?_
  rintro _ _ ⟨(_|_),_⟩ _ <;> rfl

theorem stack [Fintype A] {p : A → BatchMap E X I O} {a : A → ℕ}
    (h : ∀ i, Built F B (p i) (a i)) :
    Built F B (X:=X) (O:=A × O)
      (fun f x z => p z.1.1 f x (z.1.2,z.2)) (∑ i, a i) := by
  rw [Built,sum_mul]
  exact (Has.stack (p:=fun i => expand B (p i)) (n:=fun i => a i*c) h).post
    (fun y : (A × O) × Fin c => (y.1.1,y.1.2,y.2))

theorem stack_const [Fintype A] (p : A → BatchMap E X I O) (h : ∀ i, Built F B (p i) m) :
    Built F B (X:=X) (O:=A × O)
      (fun f x z => p z.1.1 f x (z.1.2,z.2)) (Fintype.card A*m) := by
  simpa only [sum_const,card_univ,smul_eq_mul] using stack (p:=p) (a:=fun _ => m) h

theorem sum [Fintype O] [Fintype A] {p : A → BatchMap E X I O} {a : A → ℕ}
    (h : ∀ i, Built F B (p i) (a i)) :
    Built F B (X:=X) (O:=O) (fun f x z => ∑ i, p i f x z) (∑ i, a i) := by
  rw [Built,sum_mul]
  exact (Has.sum (p:=fun i => expand B (p i)) (n:=fun i => a i*c) h).congr
    fun _ _ _ _ => (B.encode_sum ..).symm

theorem sum_const [Fintype O] [Fintype A] (p : A → BatchMap E X I O)
    (h : ∀ i, Built F B (p i) m) :
    Built F B (X:=X) (O:=O) (fun f x z => ∑ i, p i f x z) (Fintype.card A*m) := by
  simpa only [Finset.sum_const,card_univ,smul_eq_mul] using sum (p:=p) (a:=fun _ => m) h

theorem sum_free [Fintype O] [Fintype A] (p : A → BatchMap E X I O)
    (h : ∀ i, Built F B (p i) 0) :
    Built F B (X:=X) (O:=O) (fun f x z => ∑ i, p i f x z) 0 := by
  simpa only [mul_zero] using sum_const p h

theorem add [Fintype O] (h : Built F B g m) {k : BatchMap E X I O} (hk : Built F B k n) :
    Built F B (X:=X) (O:=O) (fun f x z => g f x z+k f x z) (m+n) := by
  rw [Built,add_mul]
  exact (Has.add h hk).congr fun _ _ _ _ => (B.encode_add ..).symm

theorem scale [Fintype O] (h : Built F B g m) (s : O → E) :
    Built F B (X:=X) (O:=O) (fun f x z => s z.1*g f x z) m := by
  let r := fun (z : O × Fin c) (i : Fin c) => (z.1,i)
  let w := fun (z : O × Fin c) (i : Fin c) => B.rho (s z.1) z.2 i
  exact (Has.seq h (Has.linear F X r w)).congr fun f x z u => by
    change (∑ i, B.rho (s z.1) z.2 i * B.encode (g f (decode B x) (z.1,u)) i) = _
    rw [B.rho_apply,B.decode_encode]
    rfl

theorem sub [Fintype O] (h : Built F B g m) {k : BatchMap E X I O} (hk : Built F B k n) :
    Built F B (X:=X) (O:=O) (fun f x z => g f x z-k f x z) (m+n) :=
  (h.add (hk.scale (fun _ => -1))).congr fun _ _ _ => by rw [neg_one_mul,sub_eq_add_neg]

theorem iterate {p : BatchMap E X I I} (h : Built F B p m) (t : ℕ) :
    Built F B (X:=X) (I:=I) (O:=I) (fun f => (p f)^[t]) (t*m) := by
  induction t with
  | zero =>
    rw [zero_mul]
    exact copy F B X (id : I → I)
  | succ t ih =>
    rw [Nat.succ_mul]
    exact (ih.seq h).congr fun f x y => congrFun (Function.iterate_succ_apply' (p f) t x).symm y

end Built

theorem along_script [Fintype I] (B : PowerVec K E c) {D : Matrix X X K} (h : Path F n D) :
    Built F B (I:=I) (O:=I) (X:=X)
      (fun f => along (Spectrum.extend (algebraMap K E) D f)) (Fintype.card I*n) := by
  have hm := h.copies (I:=I × Fin c)
  rw [Fintype.card_prod,Fintype.card_fin,mul_right_comm] at hm
  refine hm.congr ?_
  intro f x i z
  rw [expand,Spectrum.extend,power_map]
  exact (lift_along B (power D f) (fun y => x (y.1.1,y.2) y.1.2) i.1 z i.2).symm

end BSV2.Appendix.Gen
