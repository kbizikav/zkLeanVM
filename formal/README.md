# formal

Lean 4 work towards a proof that zkLeanVM is knowledge sound: the proof system of `leanvm/`
(KoalaBear, Poseidon, LogUp, WHIR), its zero-knowledge masking, its recursion chain, and the
Solidity verifier of `verifier/`. The end goal is that the funds of a contract that trusts these
proofs cannot be taken without a valid execution.

**The soundness theorem is not proved yet.** What is here:

The statement's vocabulary (`ZkStatement/`, Lean's core only, so that a reader of the end
statement reads no library), each part checked against the Rust by running both:

| File | What it defines | Checked against the Rust by |
| --- | --- | --- |
| `Field.lean` | KoalaBear and its degree-5 extension | the rows below |
| `Poseidon.lean` | Poseidon1 on 16 elements | a known answer, by the kernel |
| `Vm.lean` | the VM's instructions, a valid execution | `vm-check`: 3 executions |
| `Encoding.lean` | the bytecode as the verifier reads it | `vm-check`: the same 3 programs |
| `Verifier/*.lean` | the verifier: default parameters, a profile, the hiding opening (`ZkWhir.lean`), a masked proof (`Pads.lean`) | `verify-check`: 5 proofs with the default parameters and one in each of the other three modes; each rejected with an element changed and under another mode |
| `Probability.lean` | the random-permutation model | (ported from leanEthereum/leanVM) |
| `Soundness.lean` | knowledge soundness, as a statement | not proved |

The proofs (`ZkLeanVM/`, on Mathlib, ArkLib, CompPoly, VCVio and Clean at the revisions
`leanEthereum/leanVM`'s `formal/lean_vm` pins; that formalization is of another protocol, on a
binary field, and its generic parts are what can be reused):

| File | What it proves |
| --- | --- |
| `Field.lean` | the statement's field is CompPoly's KoalaBear, operations included |
| `ExtField.lean` | the statement's extension, with its own operations, is a field of `P^5` elements, isomorphic to CompPoly's `KoalaBear[X]/(X^5 + X^2 - 1)`; `EF.pow` and `EF.inv` are the field's power and inverse |
| `Poly.lean` | what the verifier's evaluations compute: a polynomial by its coefficients, a multilinear polynomial by its table (linear in the table, affine in each coordinate, the sum over the cube against `eq`); two different tables have different evaluations unless a coordinate of the point is one bad value |
| `Sumcheck.lean` | sumcheck is sound: a wrong claim of a sum yields a wrong claim of the summand at the challenges, unless a challenge is one of at most `d` bad values fixed by what precedes it (`sumcheck_sound`) |
| `Gkr.lean` | the GKR for a sum of fractions is sound: if its checks pass, no challenge is bad and the two claims it hands on are true, then no denominator is zero and the fractions add up to the value computed (`gkr_sound`) |
| `Run.lean` | the verifier's monadic code makes these checks: whatever the permutation and the proof, a run of `verifySumcheck` or `verifyGkrQuotient` that returns has read and drawn values on which `sumcheckClaim` or `gkrVerify` returns the same (`ret_verifySumcheck`, `ret_verifyGkrQuotient`) |
| `Axioms.lean` | the theorems above depend on Lean's three standard axioms only (the build fails otherwise) |
| `Logup/Numerator.lean` | LogUp's numerator over the common denominator is the zero polynomial exactly when the bus is balanced, and an unbalanced bus passes the numerator check for fewer challenges than it has fractions: the check the zero-knowledge verifier makes needs no condition on the denominators |
| `Logup/Bus.lean` | a bus of tuples, `gamma` drawn before the tuple challenge `beta` as the verifier draws them: if the fractions add up to zero, no denominator is zero and no challenge is bad, the numerators of the fractions with the same tuple add up to zero (`bus_balanced`); an unbalanced bus of `n` fractions, `n^2` below the field's size, has fewer than `n` bad values of `gamma` and of each coordinate of `beta` |

The soundness theorems are about the verifier's checks as functions of what is read and drawn
(`sumcheckClaim`, `gkrVerify`); `Run.lean` ties the verifier's code to them. A challenge is bad
for a set fixed by what precedes it, so the bounds hold against a prover that adapts to the
challenges (round by round). That a challenge drawn from the sponge avoids these sets but with
small probability (Fiat-Shamir) is not proved yet.

Not proved yet, of the argument on committed polynomials: that LogUp's fractions are what
`logupClaims` rebuilds from the column evaluations (the layout of the fractions, the
fingerprints), the AIR's zero check, the column evaluations as statements on the stacked
polynomial, and the masked proof's version of each.

Not covered yet: the terminal proof's modes (grouped LogUp, the second commitment, the Keccak
challenger) and a public memory region.

The WHIR parameters (queries, out-of-domain samples, grinding bits, mask spot checks) are a table
the verifier is given; the Rust derives them in floating point. The vectors come with the table
the Rust derived.

```sh
./check-all.sh lean      # no sorry or axiom, the statement imports only itself, everything builds
./check-all.sh vectors   # the Lean against the Rust's executions and proofs (needs cargo)
```

Lean is `leanprover/lean4:v4.36.0` (`lean-toolchain`).
