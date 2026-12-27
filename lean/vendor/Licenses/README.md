# Analytic number theory dependencies

The following Apache-2.0 sources are included in this distribution. See each project's LICENSE and its licensing notes where provided. The copyright headers in the selected files are retained.

| Source | Files | Edits beyond line endings |
| --- | ---: | ---: |
| [Bombieri–Vinogradov in Lean](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac) | 587 | 297 |
| [PrimeNumberTheoremAnd](https://github.com/kimihiro64/PrimeNumberTheoremAnd/tree/0f15a38c619298b5cd786d39a84dd4bb8997324c) | 83 | 32 |
| [Robin1984](https://github.com/kimihiro64/Robin1984/tree/bfa72aec0c25c8ee29cefe4449d778ff30412bee) | 3 | 1 |

The two analytic endpoints are `BombieriVinogradov.Assembly.SiegelWalfisz.CharacterEstimate.ExceptionalMain` and `BombieriVinogradov.Assembly.VaughanMeanValue.RealEndpoint.Main`. The first supplies `BombieriVinogradov.SiegelWalfisz.characterChebyshevExceptional`. The second supplies `BombieriVinogradov.VaughanMeanValue.vaughanMeanValue` for the sharper bound on the search parameter. Upstream dependencies that are already part of Mathlib 4.36.0 are imported directly from Mathlib.

The adapted files carry a change notice on the first line. Changes for Lean 4.36.0 include replacing predicate application by set membership, updating analytic lemmas, imports, elaboration hints and tactics, replacing a combination tactic with Mathlib tactics, and removing blueprint documentation attributes and the corresponding Architect dependency. The mean-value proof also uses explicit tactic imports, updated real and complex imports, and an explicit symmetry calculation for the Fejér kernel. The linked upstream repositories supply the complete original development and provenance.

`source-map.tsv` gives the relative Lean source paths common to the upstream repository and this vendor directory, the two SHA-256 values after CRLF to LF normalization, and the change flag. The rebuild checks all modules and collects the transitive axioms of every local declaration, including all three imported source trees.
