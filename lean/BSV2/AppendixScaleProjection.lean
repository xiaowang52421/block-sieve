import BSV2.AppendixScaleCompact

/-! Translate each selected source through the rank table and copy its
target coefficient. The inverse rank limits publication to V rows. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize inverseAt)
variable {b B U G a t p q w v : ℕ} {m : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {D : Grid.Layout I} {T : Mono (Address I) E}

def projectRegs (s : Mem) (U V a back t p q w : ℕ) :=
  frame s [U,V,a,back,t,p,q,w]
def physicalKey := indexE 4 (reg 0)
def localKey := indexE 4 (indexE 6 (reg 0))
def localSlot := op .add (reg 8) (reg 1)
def savedCoeff := op .add (reg 7) (op .mul (reg 0) (reg 2))
def localCoeff := op .add (reg 9) (op .mul (reg 1) (reg 2))
def projectRow := Cmd.save physicalKey
  (.seq (.store localSlot localKey) (.call [reg 2,savedCoeff,localCoeff] copyCode))
def project := Cmd.repeatN (reg 1) projectRow
def projectTime (U V : ℕ) := 3+V*(37+11*U)

structure ProjectRoom (b B N V U a t p q w : ℕ) : Prop where
  modulus : b≤B
  ranks : a+mapSize N≤q
  sources : t+N≤q
  coeffs : p+N*U≤q
  localSources : q+V≤w
  localCoeffs : w+V*U≤B

namespace ProjectRoom
variable (env : ProjectRoom b B (total I) D.V U a t p q w)
include env

theorem row_ok [NeZero b] (s : Mem) (x : D.Site)
    (cl : ∀ x, x∈D.selected ↔ T.perm x∈D.selected)
    (hm : Mapping D m v a) (hd : Deck W D.code T m t p) :
    let j := (D.index x).val
    let x' := (narrow D T cl).perm.symm x
    ∃ m₁ m₂, Cmd.Runs m (push (projectRegs s U D.V a (inverseAt a (total I)) t p q w) j)
        B (34+11*U) m₂ projectRow ∧ Keeps (q+j) 1 m m₁ ∧ Keeps (w+j*U) U m₁ m₂ ∧
      m₂ (q+j)=(D.index x').val ∧ Raw m₂ (w+j*U) (W.encode (T.scale x.val)) := by
  let j := (D.index x).val
  let x' := (narrow D T cl).perm.symm x
  let f := push (projectRegs s U D.V a (inverseAt a (total I)) t p q w) j
  let g := push f (D.siteKey x.val)
  have hb := env.localCoeffs
  have hc := env.localSources
  have hs := env.sources
  have hp := env.coeffs
  have hr := env.ranks
  have hV := D.size_le
  have hN : 0<total I := Nat.zero_lt_of_lt (D.code x.val).isLt
  have hU := Nat.le_mul_of_pos_left U hN
  have hj : j<D.V := (D.index x).isLt
  have hj' : (D.index x').val<D.V := (D.index x').isLt
  have hx : D.siteKey x.val<total I := (D.code x.val).isLt
  have hx' : D.siteKey x'.val<total I := (D.code x'.val).isLt
  have hsource : m (t+D.siteKey x.val)=D.siteKey x'.val := hd.source x.val
  have hraw : p+D.siteKey x.val*U+U≤q := (row_end p D.code x.val U).trans hp
  have hdest : w+j*U+U≤B := (row_end w (encoding D) x U).trans hb
  have hback : inverseAt a (total I)+j≤q := by
    unfold inverseAt
    unfold mapSize at hr
    omega
  have e₀ := slot_ok m 0 (s:=f) (x:=j) rfl (show j≤B by omega)
  have e₄ := slot_ok m 4 (s:=f) (x:=inverseAt a (total I)) rfl (show inverseAt a (total I)≤B by omega)
  have readTarget : Runs m f B 4 (D.siteKey x.val) physicalKey :=
    read_ok (add_ok e₄ e₀ (by omega)) (hm.back x) (by omega)
  have c₀ := slot_ok m 0 (s:=g) (x:=D.siteKey x.val) rfl (show D.siteKey x.val≤B by omega)
  have c₁ := slot_ok m 1 (s:=g) (x:=j) rfl (show j≤B by omega)
  have c₄ := slot_ok m 4 (s:=g) (x:=a) rfl (show a≤B by unfold mapSize at hr;omega)
  have c₆ := slot_ok m 6 (s:=g) (x:=t) rfl (show t≤B by omega)
  have c₈ := slot_ok m 8 (s:=g) (x:=q) rfl (show q≤B by omega)
  have he := read_ok (add_ok c₆ c₀ (by omega)) hsource (by omega)
  have hf : Runs m g B 7 (D.index x').val localKey :=
    read_ok (add_ok c₄ he (by unfold mapSize at hr;omega)) (hm.ranks.index x') (by omega)
  have hstore := Cmd.store_ok (add_ok c₈ c₁ (by omega)) hf
  let m₁ := write m (q+j) (D.index x').val
  have hkeep : Keeps (q+j) 1 m m₁ := fun i hi => by
    simp [m₁,write,show i≠q+j by omega]
  have v₀ := slot_ok m₁ 0 (s:=g) (x:=D.siteKey x.val) rfl (show D.siteKey x.val≤B by omega)
  have v₁ := slot_ok m₁ 1 (s:=g) (x:=j) rfl (show j≤B by omega)
  have v₂ := slot_ok m₁ 2 (s:=g) (x:=U) rfl (show U≤B by omega)
  have v₇ := slot_ok m₁ 7 (s:=g) (x:=p) rfl (show p≤B by omega)
  have v₉ := slot_ok m₁ 9 (s:=g) (x:=w) rfl (show w≤B by omega)
  have readCoeff : Runs m₁ g B 5 (p+D.siteKey x.val*U) savedCoeff :=
    add_ok v₇ (mul_ok v₀ v₂ (by omega)) (by omega)
  have writeCoeff : Runs m₁ g B 5 (w+j*U) localCoeff :=
    add_ok v₉ (mul_ok v₁ v₂ (by omega)) (by omega)
  have hcoeff : Raw m₁ (p+D.siteKey x.val*U) (W.encode (T.scale x.val)) :=
    (show Raw m (p+D.siteKey x.val*U) (W.encode (T.scale x.val)) from hd.coeff x.val).transfer
      hkeep (Or.inl (by omega))
  obtain ⟨m₂,hcopy,hframe,hm₂⟩ := raw_copy_ok g env.modulus (by omega) hdest hcoeff
  have hrun := Cmd.save_ok readTarget (Cmd.seq_ok hstore
    (Cmd.call_ok (.cons v₂ (.cons readCoeff (.cons writeCoeff .nil))) hcopy))
  refine ⟨m₁,m₂,hrun.mono (by omega),hkeep,hframe,?_,hm₂⟩
  change m₂ (q+j)=(D.index x').val
  rw [hframe _ (Or.inl (by omega))]
  simp [m₁,write]

theorem project_ok [NeZero b] (s : Mem)
    (cl : ∀ x, x∈D.selected ↔ T.perm x∈D.selected)
    (hm : Mapping D m v a) (hd : Deck W D.code T m t p) :
    ∃ w', Cmd.Runs m (projectRegs s U D.V a (inverseAt a (total I)) t p q w)
        B (projectTime U D.V) w' project ∧ Keeps q (w+D.V*U-q) m w' ∧
      Deck W (encoding D) (narrow D T cl) w' q w := by
  let f := projectRegs s U D.V a (inverseAt a (total I)) t p q w
  let T' := narrow D T cl
  let Inv := fun i m' => Keeps q (w+D.V*U-q) m m' ∧ ∀ x : D.Site, (D.index x).val < i →
    m' (q+(D.index x).val)=(D.index (T'.perm.symm x)).val ∧
      Raw m' (w+(D.index x).val*U) (W.encode (T.scale x.val))
  have hinit : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
  have hr := env.ranks
  have hs := env.sources
  have hp := env.coeffs
  have hq := env.localSources
  have hw := env.localCoeffs
  have hstep (i : ℕ) (hi : i<D.V) (m' : Mem) (hm' : Inv i m') :
      ∃ m₂, Cmd.Runs m' (push f i) B (34+11*U) m₂ projectRow ∧ Inv (i+1) m₂ := by
    obtain ⟨x,hx⟩ := D.index_bijective.2 ⟨i,hi⟩
    have he : (D.index x).val=i := congrArg Fin.val hx
    subst i
    have hix : (D.index x).val<D.V := (D.index x).isLt
    have hmv := hm.transfer (fun j hj => hm'.1 _ (Or.inl (by omega)))
    have hdv := hd.transfer hm'.1 hs hp
    obtain ⟨m₁,m₂,h₂,h₁k,h₂k,hsrc,hcoef⟩ := env.row_ok s x cl hmv hdv
    have hxend : w+(D.index x).val*U+U≤w+D.V*U := row_end w (encoding D) x U
    refine ⟨m₂,h₂,?_,?_⟩
    · intro j hj
      exact (h₂k _ (by omega)).trans ((h₁k _ (by omega)).trans (hm'.1 _ hj))
    · intro y hy
      rcases eq_or_ne y x with he|hne
      · subst y
        exact ⟨hsrc,hcoef⟩
      have hny : (D.index y).val≠(D.index x).val :=
        fun he => hne (D.index_bijective.1 (Fin.ext he))
      have hlt : (D.index y).val<(D.index x).val := by omega
      have hmul := Nat.mul_le_mul_right U (show (D.index y).val+1≤(D.index x).val by omega)
      rw [Nat.succ_mul] at hmul
      obtain ⟨hys,hyc⟩ := hm'.2 y hlt
      exact ⟨(h₂k _ (Or.inl (by omega))).trans ((h₁k _ (Or.inl (by omega))).trans hys),
        (hyc.transfer h₁k (Or.inr (by omega))).transfer h₂k (Or.inl (by omega))⟩
  have hn := slot_ok m 1 (s:=f) (x:=D.V) rfl (show D.V≤B by omega)
  obtain ⟨m₂,h₂,h₂k,h₂v⟩ := Cmd.repeat_const hn Inv hinit hstep
  have htime : 1+(2+D.V*(34+11*U+3))≤projectTime U D.V := by
    unfold projectTime
    exact le_of_eq (by ring)
  refine ⟨m₂,h₂.mono htime,h₂k,?_⟩
  exact ⟨fun x => (h₂v x (D.index x).isLt).1,fun x => (h₂v x (D.index x).isLt).2⟩

end ProjectRoom
end BSV2.Appendix.Product.Machine.Scale.Compact
