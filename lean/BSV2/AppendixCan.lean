import BSV2.AppendixChars

/-!
Uniform composition of row programs over an extension E. Recursive calls
with base-ring coefficients are charged a factor c, the number of independent
coordinates, whereas fixed nonrecursive row operations may pay 2 c².
-/
namespace BSV2.Appendix
open Finset Matrix
variable {K E X Y : Type} [CommRing K] [CommRing E] [Algebra K E] {l v c m n t : ℕ}

theorem base_lift [Fintype X] (B : PowerVec K E c) (A : Matrix Y X K)
    (x : X × Fin c → K) (y : Y) (i : Fin c) :
    B.lift (A.map (algebraMap K E)).mulVec x (y,i) =
      A.mulVec (fun j => x (j,i)) y := by
  simp only [PowerVec.lift,PowerVec.pack,Matrix.mulVec,dotProduct,Matrix.map_apply,
    B.encode_sum,B.encode_scale]
  exact sum_congr rfl fun j _ =>
    congrArg (A y j * ·) (congrFun (B.pack_unpack x) (j,i))

theorem base_cheap [Fintype X] (B : PowerVec K E c) {A : Matrix Y X K}
    (h : Feasible A.mulVec t) :
    B.cheap (A.map (algebraMap K E)).mulVec (c*t) := by
  have hr := ((Feasible.replicate (J:=Fin c) h).input
    (fun p : Fin c × X => (p.2,p.1))).post (fun p : Y × Fin c => (p.2,p.1))
  rw [Fintype.card_fin] at hr
  exact hr.congr fun x q => (base_lift B A x q.1 q.2).symm

theorem cheap_fork {I J O : Type} (B : PowerVec K E c)
    {g : (I → E) → J → E} {h : (I → E) → O → E}
    (hg : B.cheap g m) (hh : B.cheap h n) :
    B.cheap (fun x => Sum.elim (g x) (h x)) (m+n) := by
  have hw := (Feasible.fork hg hh).post (fun x : (J ⊕ O) × Fin c =>
    Sum.elim (fun j => Sum.inl (j,x.2)) (fun o => Sum.inr (o,x.2)) x.1)
  refine hw.congr ?_
  rintro x ⟨(j|o),i⟩ <;> rfl

abbrev Family (I O : ℕ → Type) (E : Type) := ∀ f, (I f → E) → O f → E
abbrev Batch (J X : Type) (f : ℕ) := J × Columns f X

def LinearSize (v : ℕ) (O : ℕ → Type) [∀ f, Fintype (O f)] :=
  ∃ C : ℕ, ∀ f, Fintype.card (O f) ≤ C*v^f

theorem batchSize (J X : Type) [Fintype J] [Fintype X] :
    LinearSize (Fintype.card X) (Batch J X) := by
  refine ⟨Fintype.card J,fun f => ?_⟩
  rw [Fintype.card_prod,Fintype.card_pi_const]

theorem columnSize (X : Type) [Fintype X] :
    LinearSize (Fintype.card X) (fun f => Columns f X) := by
  exact ⟨1,fun f => by rw [Fintype.card_pi_const,one_mul]⟩

variable [NeZero l] {I J O : ℕ → Type}

def Can (F : Phase K l) (B : PowerVec K E c) (v : ℕ) (g : Family I O E) (m : ℕ) : Prop :=
  ∃ C : ℕ, ∀ f T : ℕ, Feasible (I:=Plane l f) (dft F) T →
    B.cheap (g f) (m*(v^f/l^f)*(c*T)+C*v^f)

theorem Fast.can [Fintype X] {F : Phase K l} {A : Matrix Y X K}
    (h : Fast F v m A) (B : PowerVec K E c) :
    Can F B v (I:=fun f => Columns f X) (O:=fun f => Columns f Y)
      (fun f => (power (A.map (algebraMap K E)) f).mulVec) m := by
  obtain ⟨C,h⟩ := h
  refine ⟨c*C,fun f T hT => ?_⟩
  dsimp only
  rw [power_map]
  exact Feasible.mono (base_cheap B (h f T hT)) (by ring_nf; exact le_rfl)

namespace Can
variable {F : Phase K l} {B : PowerVec K E c} {g : Family I J E}

theorem mono (hg : Can F B v g m) (hm : m ≤ n) : Can F B v g n := by
  obtain ⟨C,h⟩ := hg
  exact ⟨C,fun f T ht => Feasible.mono (h f T ht) (by gcongr)⟩

theorem congr (hg : Can F B v g m) {h : Family I J E}
    (he : ∀ f x y, g f x y = h f x y) : Can F B v h m := by
  rw [← (show g=h from funext fun f => funext fun x => funext (he f x))]
  exact hg

theorem zeroRate (F : Phase K l) (B : PowerVec K E c) (g : Family I J E)
    {C : ℕ} (hg : ∀ f, Feasible (g f) (C*v^f)) :
    Can F B v g 0 := by
  refine ⟨2*c^2*C,fun f T _ => ?_⟩
  exact Feasible.mono (B.expand_net (hg f)) (by simp only [zero_mul,zero_add,mul_assoc]; exact le_rfl)

theorem copy (F : Phase K l) (B : PowerVec K E c) (v : ℕ) (s : ∀ f, J f → I f) :
    Can F B v (fun f x i => x (s f i)) 0 :=
  ⟨0,fun f _ _ => by simp only [zero_mul,zero_add]; exact B.cheap_copy (s f)⟩

theorem input (hg : Can F B v g m) (s : ∀ f, I f → O f) :
    Can F B v (fun f x => g f (x ∘ s f)) m := by
  obtain ⟨C,h⟩ := hg
  exact ⟨C,fun f T ht => B.cheap_pre (h f T ht) (s f)⟩

theorem post (hg : Can F B v g m) (s : ∀ f, O f → J f) :
    Can F B v (fun f x i => g f x (s f i)) m := by
  obtain ⟨C,h⟩ := hg
  exact ⟨C,fun f T ht => B.cheap_post (h f T ht) (s f)⟩

theorem seq (hg : Can F B v g m) {h : Family J O E} (hh : Can F B v h n) :
    Can F B v (fun f x => h f (g f x)) (m+n) := by
  obtain ⟨C,h1⟩ := hg
  obtain ⟨D,h2⟩ := hh
  exact ⟨C+D,fun f T ht => Feasible.mono (B.cheap_seq (h1 f T ht) (h2 f T ht))
    (by ring_nf; exact le_rfl)⟩

theorem fork (hg : Can F B v g m) {h : Family I O E} (hh : Can F B v h n) :
    Can F B v (O:=fun f => J f ⊕ O f)
      (fun f x => Sum.elim (g f x) (h f x)) (m+n) := by
  obtain ⟨C,h1⟩ := hg
  obtain ⟨D,h2⟩ := hh
  exact ⟨C+D,fun f T ht => Feasible.mono (cheap_fork B (h1 f T ht) (h2 f T ht))
    (by ring_nf; exact le_rfl)⟩

end Can
end BSV2.Appendix
