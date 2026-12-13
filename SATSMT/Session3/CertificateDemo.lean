import Std.Tactic.BVDecide

/-! # Live demo: Lean checks a real SAT solver certificate

`bv_decide` bit-blasts the goal to CNF, asks CaDiCaL (shipped with Lean)
to show that `¬goal` is UNSAT, and then *Lean's own verified LRAT checker*
replays the certificate. Lean never has to trust CaDiCaL.

Teaching order:
1. UNSAT → certificate (saved to disk, human-readable)
2. Replay the certificate with no solver call
3. SAT → the model is a counterexample
4. Preprocessing sometimes closes the goal with no SAT call at all
-/

namespace SATSMT.CertificateDemo

/-! ## 1. Solver says UNSAT → we get a proof

`bv_decide?` proves the goal *and* writes the LRAT certificate next to this file
(`CertificateDemo.lean-clear_low-<line>-<col>.lrat`). `-binaryProofs` makes it plain
text, so you can open it and read it:

```
62 -23 32 0 21 25 0     -- add clause #62 = (¬x23 ∨ x32), by unit propagation from 21, 25
1 d 21 25 0             -- delete clauses 21 and 25
```
Keep the bit-width small (4 bits) so the certificate fits on a slide. -/
theorem clear_low (x : BitVec 4) : (x &&& (x - 1)) &&& x = x &&& (x - 1) := by
  bv_decide? -binaryProofs

/-! ## 2. Replay the certificate: only checking, no solver

The certificate below is committed in this folder. `bv_check` reads it and Lean's
verified LRAT checker replays it. The point to make: *search* is untrusted,
only the *checker* has to be trusted. -/
theorem clear_low' (x : BitVec 4) : (x &&& (x - 1)) &&& x = x &&& (x - 1) := by
  bv_check -binaryProofs "clear_low.lrat"

/-! ## 3. Solver says SAT → the model is a counterexample

For SAT answers the certificate is just the assignment, which is easy to check.

**Observe and Infer:** `x + 1 > x` is true for every natural number `x`. Is it true for every
8-bit word? Uncomment the theorem below (select both lines and press `Ctrl+/`) and read what
`bv_decide` says. Why is its answer a counterexample? Comment it out again afterwards. -/
-- theorem add_one_gt (x : BitVec 8) : x + 1 > x := by
--   bv_decide

/-! ## 4. Some goals never reach the SAT solver

`bv_decide?` here suggests `bv_normalize`: the preprocessing (rewriting) step
closes the goal, so no certificate is produced. -/
theorem demorgan (x y : BitVec 16) : ~~~(x &&& y) = ~~~x ||| ~~~y := by
  bv_normalize

end SATSMT.CertificateDemo
