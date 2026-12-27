import BSV2.LambdaPaper

/-! An independent polynomial-time extension-ring constructor. The list of axis primes, defining polynomial, root and normalization words are all emitted. No iteration over the elements of the extension is assumed. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

variable [Fact p.Prime]

theorem emit_design (p d : ℕ) [Fact p.Prime] :
    ∃ (cmd : Cmd) (k : ℕ), ∀ x : Request p, ∃ w,
      Cmd.Runs 0 (push (registers x.n x.S) 0) ((x.n+2)^k)
        (localSize p x.n ^ (4*k)) w cmd ∧
      Keeps 0 (localSize p x.n ^ (4*k)) 0 w ∧ Plan x.ok d 0 w := by
  obtain ⟨cmd,k,H⟩ := (setup p).uniform d
  refine ⟨cmd,k,fun x => ?_⟩
  obtain ⟨w,hw,hk,hp⟩ := H x
  have he : baseCost x.n ^ k ≤ localSize p x.n ^ (4*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (local_factors x).2.2 k
  exact ⟨w,hw.mono he,hk.subset le_rfl (Nat.add_le_add_left he _),hp⟩

theorem writes_design (p d : ℕ) [Fact p.Prime] {r : Expr} (hr : Root r) :
    ∃ (c k : ℕ) (q : Cmd), 0 < c ∧ ∀ x : Request p, ∃ w,
      Cmd.Runs 0 (input x.n x.S) (2^wordBits x.n c-1)
        (setupTime x.n + localSize p x.n ^ k) w q ∧ Plan x.ok d 0 w := by
  obtain ⟨cmd,k,H⟩ := emit_design p d
  refine ⟨k+3,4*k,start r cmd,by omega,fun x => ?_⟩
  obtain ⟨w,hw,_,hp⟩ := H x
  have hn : 0<x.n := (((by decide : 1≤32).trans x.ok.resolution.1).trans
    x.ok.resolution.2.1).trans (Nat.sqrt_le_self _)
  have hfit (j : ℕ) (hj : j≤k+3) : (x.n+2)^j ≤ 2^wordBits x.n (k+3)-1 :=
    (Nat.pow_le_pow_right (by omega) hj).trans (Nat.le_sub_one_of_lt (word_fits _ (by omega)))
  exact ⟨w,start_ok hr hn (hfit 3 (by omega)) (hw.expand (hfit k (by omega))),hp⟩

theorem construct_extension (p d : ℕ) [Fact p.Prime] :
    ∃ (c k : ℕ) (q : Cmd), 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
        ∃ (h : Seed.Ready p n (parameter n) S) (w : Mem),
          Cmd.Runs 0 (input n S) (2^wordBits n c-1)
            (setupTime n + (H n * Seed.rank p (parameter n) * parameter n)^k) w q ∧
          Plan h d 0 w := by
  obtain ⟨c,k,q,hc,hq⟩ := writes_design p d (r:=fastRoot)
    (fun m s _ _ hn hb => fastRoot_ok m s hn hb)
  refine ⟨c,k,q,hc,?_⟩
  filter_upwards [Seed.ready p,parameter_eventually] with n hn hp
  intro S hs
  have h := hn _ _ hp hs
  exact ⟨h,hq ⟨n,S,h⟩⟩

end BSV2.RAM.Gen.LambdaTable
