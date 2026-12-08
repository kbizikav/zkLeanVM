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
| `Logup/Numerator.lean` | LogUp's numerator over the common denominator is the zero polynomial exactly when the bus is balanced, and an unbalanced bus passes the numerator check for fewer challenges than it has fractions: the check the zero-knowledge verifier makes needs no condition on the denominators |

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
