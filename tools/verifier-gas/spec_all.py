# Phases of the grouped terminal verifier, for probe.py. A label names the phase that ends at
# its probe. The verifier runs in four contracts and probe.py reports each one's phases apart:
# a phase with a call in it includes what the called contract spends.
V = "src/leanvm/LeanVmGroupedTerminalVerifier.sol"
E = "src/leanvm/LeanVmGroupedExecution.sol"
W = "src/leanvm/LeanVmWhir.sol"
PROBES = [
    (V, "verify", "Program memory program = pinned;", "enter", None),
    (V, "verify", "Grouped.Claimed memory claimed = EXECUTION_CLAIMS.claim(", "T1 program+publicinfo", None),
    (V, "verify", "Grouped.open(", "T2 claim (in LeanVmExecutionClaims)", None),
    (E, "open", "Whir.TwoCommitmentInitial memory initial =", "T3 build-statements", None),
    (E, "open", "Whir.Reduced memory reduced = rounds.verify(", "T4 validate-statements+initialize(batch,ood)", None),
    (E, "open", "Whir.finishThreeCommitments(initial, groups, reduced);", "T5 rounds (in LeanVmWhirRounds)", None),
    (V, "verify", "return keccak256(abi.encode(program));", "T6 initial-weights", None),
    (E, "claim", "require(publicMemory.length != 0", "enter claim", None),
    (E, "claim", "Transcript.State memory state = Transcript.initialize(config.capacity);", "E0 validate", None),
    (E, "claim", "claimed.roots[0] = Transcript.digest(state.readBase(transcript, 8));", "E1 transcript-init+observe-public", None),
    (E, "claim", "(uint256[] memory point, uint256 value) =", "E2 roots+challenges", None),
    (E, "claim", "Grouped.Claims memory claims;", "E3 air-sumcheck", None),
    (E, "claim", "require(\n            constraints.evaluate(l, claims, challenges, point) == value", "E4 read-claims", None),
    (E, "claim", "uint256[] memory publicValues = new uint256[](8);", "E5 air-evaluate (in LeanVmConstraints)", None),
    (E, "claim", "claimed.state = state;", "E6 public-statements", None),
    (W, "threeCommitmentRounds", "Constraints[] memory constraints = new Constraints[](config.rounds.length);", "enter rounds", None),
    (W, "threeCommitmentRounds", "Commitment memory commitment;", "W2 first-sumcheck", None),
    (W, "threeCommitmentRounds", "Queries memory queried;", "W3 parse-commitment+ood", None),
    (W, "threeCommitmentRounds", "(constraints[i], target) =", "W4 fold-leaves", None),
    (W, "threeCommitmentRounds", "(folding[i + 1], target) =", "W5 combine-continuation", None),
    (W, "threeCommitmentRounds", "commitment = nextCommitment;", "W6 round-sumcheck", None),
    (W, "threeCommitmentRounds", "Queries memory finalQueries = stirWithCodec(", "W7 read-final-coeffs", None),
    (W, "threeCommitmentRounds", "require(\n            Poly.hornerBaseAllEqual(", "W4 fold-leaves", None),
    (W, "threeCommitmentRounds", "(folding[folding.length - 1], reduced.target) =", "W9 final-poly-check", None),
    (W, "threeCommitmentRounds", "state.finish(transcript);", "W10 final-sumcheck", None),
    (W, "threeCommitmentRounds", "reduced.finalValue =", "W12 continuation-weights", None),
    (W, "stirThreeCommitments", "uint256 weightsPtr;", "S0 pow+indices", None),
    (W, "stirThreeCommitments", "uint256 primaryOffset = cursor.offset;", "S1 prepare-fold-weights", None),
    (W, "stirThreeCommitments", "uint256 secondaryOffset = primaryOffset + batchBytes;", "S2 merkle", None),
    (W, "stirWithCodec", "queries.points = powBaseMany(params.generator, height, indices);", "S0 pow+indices", None),
    (W, "stirWithCodec", "if (batchCodec) {", "S1 prepare-fold-weights", None),
    (W, "stirWithCodec", "for (uint256 i; i < indices.length; ++i) {\n                queries.values[i] =", "S2 merkle", None),
]
