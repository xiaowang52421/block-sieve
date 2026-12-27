import BSV2.LunaEdgesPacketDigit

namespace BSV2.RAM.Packets
open BSV2.Bundle Mixed BlockSieve.Digits ArithmeticFunction
variable {n b v D p B a o : ℕ} {m s : Mem} {F : ℕ → ZMod b}

theorem load_rows_read [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (ht : Prefix.Table m n a F) (hf : SmallInput n F) (hd : D+1+4*n+4 ≤ o)
    (ha : a+Prefix.capacity n ≤ o) (ho : o+rows n v ≤ p) :
    ∃ w, Cmd.Runs m (sheet s n v D p a o 0) B (loadTime n v) w loadRows ∧
      Twin o (rows n v) p (room n) m w ∧
      ArrayAt w o (rows n v) (row n v (front n v) F) ∧
      ∀ k < rootCount n v, ∀ d ∈ (front n v).divisors,
        w (o+k) < BSV2.Bundle.limit n ∧
        Radix.atDigit (base n) (w (o+k))
          (cardFactors (root n v k) + slot n (front n v) d) = (F (root n v k*d)).val ∧
        (n.sqrt < root n v k*d →
          Radix.atDigit (base n) (w (o+k))
            (cardFactors (root n v k) + slot n (front n v) d) = 0) := by
  obtain ⟨w,hw,hw',ht'⟩ := load_rows h hp ht hf hd ha ho s
  refine ⟨w,hw,hw',ht',fun k hk d hdk => ?_⟩
  have hkr : k < rows n v := hk.trans_le h.reg.rows_bound.2.1
  rw [ht' k hkr]
  exact ⟨(packet_row_digit h.large h.reg hk hdk F).1,
    (packet_row_digit h.large h.reg hk hdk F).2,
    packet_row_digit_small h.large h.reg hk hdk F hf⟩

end BSV2.RAM.Packets

