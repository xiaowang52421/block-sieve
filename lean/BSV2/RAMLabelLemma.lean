import BSV2.RAMLabelSpace

/-! One sublinear preprocessing command works simultaneously at every admissible resolution. Both lookup expressions use the very same state, and the stated layer bounds apply to their outputs. -/
namespace BSV2.RAM.Lookup
open Grid Cost Filter Asymptotics
variable {n d B : ℕ}

def labelRegs (s : Mem) (x S d n : ℕ) := push (push (push (push s n) d) S) x

def labelBits (n : ℕ) := 2^wordBits n 60-1

theorem label_lemma :
    (fun n => (midHeaderTime n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) ∧
    (fun n => (labelSpace n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) ∧
    ∀ (n d : ℕ), 32 ≤ n.sqrt → d ≤ n+2 → ∀ m s : Mem, ∃ w,
      Cmd.Runs m (push (push s d) n) (labelBits n) (midHeaderTime n) w (midHeader 0 1) ∧
      Keeps d (labelSpace n) m w ∧
      ∀ (S : ℕ) (hs : 32 ≤ S) (hu : S ≤ n.sqrt),
        let L := concreteMidLabels n S hs hu
        (∀ j, (layers n S L.A j).card ≤ 2^(j+1) ∧ (layers n S L.C j).card ≤ 2^(j+1)) ∧
        ∀ x ∈ initial n.sqrt, L.A x / S ≤ H n + 2 ∧ L.C x / S ≤ H n + 2 ∧
          ∀ t : Mem, Expr.Runs w (labelRegs t x S d n) (labelBits n) 274 (L.A x)
            (midInputTagE 0 1 2) ∧
            Expr.Runs w (labelRegs t x S d n) (labelBits n) 555 (L.C x)
              (midOutputTagE 0 1 2 3) := by
  refine ⟨midHeaderTime_little,labelSpace_little,?_⟩
  intro n d hn hd m s
  have hw : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  obtain ⟨hB,ha,hb⟩ := label_room hn hd hw
  have hp : 0<n := by have := Nat.sqrt_le_self n; omega
  have h6 : (midSize n+2)^6 ≤ labelBits n :=
    (Nat.pow_le_pow_right (by omega) (by decide : 6≤30)).trans hb
  obtain ⟨w,hw',hk,hr⟩ := mid_header_ok (s:=push (push s d) n) (i:=0) (j:=1) m
    rfl rfl hp hB ha h6
  refine ⟨w,hw',hk,fun S hs hu => ⟨concreteMidLayers hs hu,?_⟩⟩
  intro x hx
  obtain ⟨hx₀,hx₁⟩ := mem_initial.mp hx
  obtain ⟨hA,hC⟩ := concreteMidHigh hs hu hx
  refine ⟨hA,hC,fun t => ?_⟩
  let u := labelRegs t x S d n
  exact ⟨midInputTag_ok (i:=0) (j:=1) (l:=2) w u hs hu hx₀ hx₁ ha hb hr rfl rfl rfl,
    midOutputTag_ok (i:=0) (j:=1) (l:=2) (v:=3) w u hs hu hx₀ hx₁ ha hb hr rfl rfl rfl rfl⟩

end BSV2.RAM.Lookup
