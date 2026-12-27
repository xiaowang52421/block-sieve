import BSV2.AppendixScaleProjection

/-! Change only the arrangement of the packed words. A row-major
V × U slice becomes a coordinate-major U × V slice or vice versa. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid.Moves (flat_lt flat_cover flat_parts)
variable {b B L U H K G a d : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {D : Grid.Layout I}
  {X : D.Site × Fin U → V b L}
  {Y : Address I × Fin U → V b L}

def Slab (m : Mem) (a : ℕ) (X : Fin H → Fin K → V b L) :=
  ∀ i j, Rep (X i j) (m (a+i.val*K+j.val))

def swapRegs (s : Mem) (H K a d : ℕ) := frame s [H,K,a,d]
def remRow := op .mod (reg 0) (reg 2)
def quotCol := op .div (reg 0) (reg 2)
def swapRead := indexE 4 (op .add (op .mul remRow (reg 3)) quotCol)
def swap := Cmd.save (op .mul (reg 0) (reg 1)) (stream 4 0 swapRead)
def swapTime (H K : ℕ) := 7+19*(H*K)

theorem swap_ok (s : Mem) (hs : Planes.Space b L B)
    (ha : a+H*K≤B) (hd : d+H*K≤B) (hp : Apart a (H*K) d (H*K))
    {P : Fin H → Fin K → V b L} (hx : Slab m a P) (hh : H≤B) (hk : K≤B) :
    ∃ v, Cmd.Runs m (swapRegs s H K a d) B (swapTime H K) v swap ∧
      Keeps d (H*K) m v ∧ Slab v d (fun j i => P i j) := by
  let f := swapRegs s H K a d
  let z := push f (H*K)
  let Test := fun q u => ∀ (i : Fin H) (j : Fin K), j.val*H+i.val=q → Rep (P i j) u
  have hstep (q : ℕ) (hq : q<H*K) (v : Mem) (hv : Keeps d q m v) (_ : Filled d q Test v) :
      ∃ u, Runs v (push z q) B 12 u swapRead ∧ Test q u := by
    obtain ⟨j,i,hji⟩ := flat_cover (N:=H) (e:=K) (show q<K*H by rwa [Nat.mul_comm])
    let g := push z q
    have hH := Nat.zero_lt_of_lt i.isLt
    have hi := flat_lt i.isLt j.isLt
    have hsrc : a+i.val*K+j.val<a+H*K := by omega
    have hkeep : v (a+i.val*K+j.val)=m (a+i.val*K+j.val) := by
      unfold Apart at hp
      exact hv _ (by omega)
    have hr := hx i j
    have c₀ := slot_ok v 0 (s:=g) (x:=q) rfl (show q≤B by omega)
    have c₂ := slot_ok v 2 (s:=g) (x:=H) rfl hh
    have c₃ := slot_ok v 3 (s:=g) (x:=K) rfl hk
    have c₄ := slot_ok v 4 (s:=g) (x:=a) rfl (show a≤B by omega)
    obtain ⟨hqdiv,hqmod⟩ := flat_parts j.val i
    rw [hji] at hqdiv hqmod
    have hmod := mod_ok c₀ c₂ hH
    have hdiv := div_ok c₀ c₂ hH
    rw [hqmod] at hmod
    rw [hqdiv] at hdiv
    have hg := add_ok c₄ (add_ok (mul_ok hmod c₃ (by omega)) hdiv (by omega)) (by omega)
    refine ⟨_,read_ok hg (by simpa only [Nat.add_assoc] using hkeep) (hr.1.le.trans hs.fits),?_⟩
    intro i' j' h'
    obtain ⟨h₁,h₂⟩ := flat_parts j'.val i'
    rw [h',hqdiv] at h₁
    rw [h',hqmod] at h₂
    rw [← Fin.ext h₁,← Fin.ext h₂]
    exact hr
  obtain ⟨v,hv,hvk,hvy⟩ := stream_ok (s:=z) (i:=4) (j:=0) hd rfl rfl Test hstep
  have hcount := mul_ok (slot_ok m 0 (s:=f) rfl hh) (slot_ok m 1 (s:=f) rfl hk)
    (show H*K≤B by omega)
  refine ⟨v,(Cmd.save_ok hcount hv).mono (by unfold swapTime;exact le_of_eq (by ring)),hvk,?_⟩
  intro j i
  have hflat : j.val*H+i.val<H*K := by rw [Nat.mul_comm H K];exact flat_lt j.isLt i.isLt
  simpa only [Nat.add_assoc] using hvy _ hflat i j rfl

theorem to_columns (s : Mem) (hs : Planes.Space b L B)
    (ha : a+D.V*U≤B) (hd : d+D.V*U≤B) (hp : Apart a (D.V*U) d (D.V*U))
    (hx : Data (encoding D) m a X) (hV : D.V≤B) (hU : U≤B) :
    ∃ v, Cmd.Runs m (swapRegs s D.V U a d) B (swapTime D.V U) v swap ∧
      Keeps d (D.V*U) m v ∧ Grid.Packed D v d (inflate D X) := by
  let P := fun i j => X ((encoding D).symm i,j)
  have hslab : Slab m a P := by
    intro i j
    simpa only [P,row,Equiv.apply_symm_apply] using hx ((encoding D).symm i) j
  obtain ⟨v,hv,hvk,hvy⟩ := swap_ok s hs ha hd hp hslab hV hU
  refine ⟨v,hv,hvk,?_⟩
  intro j x
  have hh := hvy j (encoding D x)
  change Rep (inflate D X (x.val,j)) (v (d+j.val*D.V+(D.index x).val))
  simp only [inflate,dite_eq_left x.property]
  change Rep (X (x,j)) (v (d+j.val*D.V+(encoding D x).val))
  simpa only [P,Equiv.symm_apply_apply] using hh

theorem to_rows (s : Mem) (hs : Planes.Space b L B)
    (ha : a+U*D.V≤B) (hd : d+U*D.V≤B) (hp : Apart a (U*D.V) d (U*D.V))
    (hx : Grid.Packed D m a Y) (hV : D.V≤B) (hU : U≤B) :
    ∃ v, Cmd.Runs m (swapRegs s U D.V a d) B (swapTime U D.V) v swap ∧
      Keeps d (U*D.V) m v ∧ Data (encoding D) v d (gather D Y) := by
  let P := fun j i => Y (((encoding D).symm i).val,j)
  have hslab : Slab m a P := by
    intro j i
    have hh := hx.atSite j ((encoding D).symm i)
    rw [← encoding_apply,Equiv.apply_symm_apply] at hh
    exact hh
  obtain ⟨v,hv,hvk,hvy⟩ := swap_ok s hs ha hd hp hslab hU hV
  refine ⟨v,hv,hvk,?_⟩
  intro x j
  simpa only [P,Equiv.symm_apply_apply,gather,row] using hvy (encoding D x) j

end BSV2.Appendix.Product.Machine.Scale.Compact
