# formal

Lean 4 work towards a proof that zkLeanVM is knowledge sound: the proof system of `leanvm/`
(KoalaBear, Poseidon, LogUp, WHIR), its zero-knowledge masking, its recursion chain, and the
Solidity verifier of `verifier/`. The end goal is that the funds of a contract that trusts these
proofs cannot be taken without a valid execution.

**The soundness theorem is proved from assumptions**, under every profile (`knowledge_soundness`; `ks_plain`, `ks_plain_hiding` and `ks_zk` by profile): the opening's soundness round by round, hidden or not (`Assumptions`: `WhirSound`, `ZkWhirSound`). **Both are proved** (`whirSound`, `zkWhirSound`; `knowledge_soundness_params` is the theorem without them), from numeric conditions on each configuration of the parameters' table (`Params`, and `ZkParams` for the hidden opening) and the Reed–Solomon code's list size and mutual correlated agreement up to the Johnson radius, taken from ArkLib (`roundCode_domPt`, `colCode_domPt`). The calls an accepting verifier makes and the length of the proof it accepts are counted on the verifier's code (`verifier_size`), from a bound of an opening's calls over the parameters' table. What is here:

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
| `Layout.lean` | a table laid out in sections: the evaluation of the whole is the sum of each section's, a section aligned to its size being its own evaluation times the `eq` of its index; the evaluations of the tables of a constant, of the indices, of zeros then ones, and of a fingerprint of columns row by row |
| `Logup/Claims.lean` | what `logupClaims` computes, on values and on forms over the pads alike: its loops over the tables, their buses and their lookups return the closed forms `claimsNum` and `claimsDen` of the evaluations read (`ret_logupClaims`) |
| `Logup/Fractions.lean` | the witness's fractions (`allNums`, `allDens`: the memory, the bytecode, each table's precompile bus and lookups, tallest table first, padded with `0/1`), and that the closed forms are their evaluations at the GKR's point when the evaluations read are the witness's (`claims_eq_fractions`); the layout `logupClaims` computes has the sizes this takes (`layoutOk_of`) |
| `Logup/Verify.lean` | the LogUp verifier's code: if `verifyLogup` returns, it read a GKR transcript whose checks pass on the closed forms (`ret_verifyLogup`); the evaluations handed on being the witness's and no challenge of the GKR bad, no denominator is zero and the fractions add up to zero (`fractions_sound`, `verifyLogup_sound`) |
| `ZeroCheck.lean` | a table is its multilinear extension's values; a function affine in each coordinate that does not vanish everywhere does not vanish at a point whose coordinates are drawn in any order, none of them bad (`drawAvoids_ne`), a coordinate having at most one bad value (`card_drawBad_le`); sums over the cube of a reversed point and of a product of the first coordinates |
| `Air.lean` | the AIR's sumcheck is sound: `airInitialSum` and `airFinalValue` are the claims and the summand; if the checks pass, the column evaluations read are the witness's and neither a sumcheck challenge nor `alpha` is bad, each table's two LogUp claims are the extensions of its precompile bus's columns and every constraint's extension vanishes at LogUp's point (`air_sound`, `claimed_eq_actual`); then the constraint vanishes on every row, no coordinate of the point being bad (`constraint_rows`) |
| `Logup/Cells.lean` | each fraction is a numerator over `gamma` less a tuple's fingerprint, or the padding `0/1`; a fingerprint is the extension at `beta` of the tuple padded to 16 entries (`fingerPrint_eq`); so fractions that add up to zero are a balanced bus, no challenge being bad (`fractions_balanced`) |
| `Piop.lean` | **the argument on committed polynomials is sound** (`piop_sound`): if `verifyLogup` returns, the AIR sumcheck's checks pass and the evaluations handed on to the opening are the witness's (`WitnessOk`), then, no challenge being bad, every constraint of every table vanishes on every row and the bus is balanced (`PiopSound`) |
| `Tables.lean` | the three tables meet what `piop_sound` asks of a table: their shapes (`tables_shape`, `tables_nodup`), their constraints are polynomials of the table's degree, at most 10, in a coordinate the column evaluations are affine in (`tables_airDeg`), and their first two constraints are the precompile bus's multiplicity and the fingerprint of a tuple that does not depend on the challenges (`tables_bus`, `tables_tuple`) |
| `Stacked.lean` | what a statement says of the stacked polynomial (`Statement.Holds`: each value is the evaluation at the point of a block, or of the block's next rows); `globalStatements` without its loops; if every statement holds, the evaluations handed on are those of the witness read from the polynomial, the public input's is that of its first cells, and the execution table's program counter starts at 0 and ends at the bytecode's last address (`statements_sound`); so **the argument on the stacked polynomial is sound** (`piop_sound_stacked`), with no hypothesis left on the tables or the witness |
| `Pads.lean` | the forms over the pads a masked proof has where the plain one has values (`padEval`), and its three devices: `finish` (if the one claim it leaves holds of the pads and `eta` is not bad, every check of the ledger holds: `finish_sound`), a check opened on a line (`line_sound`; a line of degree `d` has at most `d` bad challenges: `card_lineBad_le`), and the masked sumcheck (a wrong claim yields a wrong unmasked last value, unless a challenge is bad for the masked summand: `zk_sumcheck_sound`) |
| `PadsRun.lean` | the masked verifier's monad: what `readSealed`, `line`, `zkSumcheck` and `finish` read, draw, return and add to the ledger when they return (`retZ_readSealed`, `retZ_line`, `retZ_zkSumcheck`, `retZ_finish`) |
| `GkrZk.lean` | the masked GKR is sound: the top layer's 32 fractions are opened on a line and the numerator of their sum is checked to be zero, each layer is a masked sumcheck and a line; if these checks hold on the pads, no challenge is bad and the two claims handed on are true, the numerator of the sum of all the fractions over the product of the denominators is zero (`zk_gkr_sound`), and that numerator is the bus's sum (`numer_eq_busSum`); `verifyGkrQuotientZk`'s code makes these checks (`retZ_verifyGkrQuotientZk`) |
| `PiopZk.lean` | **the masked argument is sound**, on committed polynomials (`piop_sound_zk`) and on the stacked polynomial (`piop_sound_stacked_zk`): what `verifyLogupZk`'s code does (`retZ_verifyLogupZk`), the AIR's masked sumcheck and line (`air_sound_zk`), a balanced bus from the numerator alone (`fractions_balanced_of_numer`), how many challenges of each line are bad (`card_layerLineBad_le`, `card_topLineBad_le`, `card_airLineBad_le`), and the statements read through what their forms stand for (`globalStatements_sem`, `stacked_witnessOk_sem`) |
| `Vm/Balance.lean`, `Vm/Rows.lean`, `Vm/Bus.lean` | a balanced bus counted row by row: for a set of tuples no cell of the memory or of the bytecode has, each table's row pulls as many of them as it pushes (`bus_count`), stated of the three tables' rows (`vm_count`), whose tuples and lookups are named (`exec_looks`, `ext_looks`, `pos_looks`) |
| `Vm/Trace.lean`, `Vm/Columns.lean`, `Vm/Legit.lean` | a trace over the base field (`Trace`, `Trace.Ok`); an instruction's columns (`columns_add`, ..., `bytecodeTuple_program`); the counts give that every execution row holds an instruction of the program and that every lookup of the execution and extension tables, and of a Poseidon row that answers a call, is a cell of the memory (`Trace.Ok.legit`) |
| `Vm/Step.lean`, `Vm/Match.lean` | an execution row is a step of the VM for an addition, a multiplication, a dereference and a jump (`RowOk.step_add`, ...); a precompile's call is answered by a row of its table, whose flags are the instruction's (`Trace.Ok.match_poseidon`, `Trace.Ok.match_ext`), the program being well formed (`Program.WellFormed`) |
| `Vm/PoseidonStep.lean`, `Vm/ExtStep.lean` | a Poseidon call's row is a step, given that the Poseidon table's constraints compute the permutation (`PoseidonAirComputes`; `poseidon_step`); an extension operation's row is a step: the table's constraints on coordinates are the extension's operations (`quinticMul_coords`), and a group's first accumulator is the operation's value (`ext_group`, `ext_step`) |
| `Vm/PoseidonRounds.lean`, `Vm/PoseidonSym.lean`, `Vm/PoseidonComputes.lean` | **the Poseidon table's constraints compute the permutation** (`poseidonAirComputes`): the constraints without their loops (`Pos.constraints_eq`); the table's partial rounds, on sparse factors of the MDS matrix, are the permutation's: both are run on linear forms in the state before them and the twenty cubes, and the kernel checks that the forms agree (`PSym.check_init`, by `decide +kernel`; `Pos.sp_head`, `Pos.sp_last`); the rounds over the extension are the rounds over the base field (`Pos.fullRound_cast`, `Pos.dn_cast`) |
| `Vm/Valid.lean`, `Vm/Link.lean` | the rows are a run of the program (`Trace.Ok.run`), so a trace is a valid execution (`Trace.Ok.valid`); **what the argument gives of a stacked polynomial over the base field is a valid execution** (`stacked_valid`): the witness's trace (`traceOf_ok`), a table's columns starting at a multiple of its height (`tableOffset_dvd`) |
| `Sound.lean` | **the verifier accepts, the opening binds a polynomial over the base field, no challenge is bad: the program has a valid execution**, of the statement's `verifier` over any permutation that returns 16 elements, for a proof that is not masked (`verifier_valid`) and for a masked one (`verifier_valid_zk`): the verifier's code from the public input on (`plainTail`, `zkTail`; `ret_verifyExecution_plain`, `ret_verifyExecution_zk`) makes the argument's checks at sizes it checks and hands the statements to the opening's verifier (`Opened`; for a masked proof, with the claim on the pads `finish` leaves); the challenges that are bad for a polynomial (`Good`, `GoodZk`); the argument, the statements and the VM as one statement (`run_valid`, `run_valid_zk`) |
| `Fs/Coins.lean`, `Fs/States.lean` | the model's probabilities as means (`Ex`); a game against the lazily sampled permutation, by a potential of its edges: if a fresh `π x` or `π⁻¹ y` raises it in the mean by at most `δ`, an event on which there are at most `N` edges and the potential is one has probability at most `N δ` (`pr_le_of_potential`); a fresh state's mean is at most the sum over all states over the states left (`ex_freshState_le_sum`) |
| `Fs/Log.lean`, `Fs/Chain.lean`, `Fs/Tree.lean` | a log without accident (`NoFail`): a fresh `π x` gives halves no edge has and that are no initial capacity, a fresh `π⁻¹ y` gives a point whose halves no edge has, but with small probability (`ex_fwd_fail`, `ex_inv_fail`); a chain of edges, each fed a half of the one before (`Chain`): the newest edge is only a chain's last (`chain_cons`), and a point has one chain (`chain_det_left`); a Merkle path is a chain (`PathIn`), a root holds one leaf at an index (`pathIn_unique`) and the same ones once it is referred to (`pathIn_cons`): the word a root holds (`wordIn`) |
| `Fs/Prog.lean`, `Fs/Interactive.lean` | the verifier as a tree of the transcript's operations (`VP`), read as the statement's code (`VP.run`) and as a public-coin protocol (`Reach`): a move of the prover is doomed if each of its messages is followed by a group of challenges that escapes, to a bad acceptance or to a move that is not doomed, with probability at most `ε` (`esc`, `Doomed`): a program whose first group is doomed is sound round by round |
| `Fs/Machine.lean`, `Fs/Role.lean` | the program edge by edge (`settle`, `advance`); a family of sessions, each a seed chain, a program whose first group is doomed and its bad acceptances (`Family`); the run an edge of the log is in (`Role`): at most one (`role_unique'`), the same once the edge is in the log (`role_cons`) |
| `Fs/Potential.lean` | **the random-permutation bound** (`fs_bound`): the potential is the escape probabilities of the groups begun doomed, at the last edge of each; a fresh `π x` moves one of them along or begins one (`ex_fwd`), a fresh `π⁻¹ y` is in no run (`ex_inv`), and a log in which a session's run accepts on a bad history has potential one (`one_le_total`); when a verifier runs after an adversary, the roots of the adversary's proof keep their words but for the probability that a fresh state makes one of them (`Moved`, `fs_bound_two`) |
| `Fs/Sim.lean` | the verifier's run is a run in the log: a Merkle path the statement's code accepts is a path in the log (`ret_merkleVerifyPath`), a message read chunk by chunk moves the run (`sim_read`), and a run of a session's program that accepts, from the seed's sponge, is an accepting run in the log, on a history whose roots are chunks of the proof (`RootOf`) holding the words they hold in the log (`accepts_of_run`) |
| `Fs/Seed.lean` | a session is a bytecode and a public input; its seed is the chain of the bytecode's hash, the domain separator, the profile, the modes and the public input (`seedIv`, `seedC`, `seedSteps`), and two sessions' seeds followed by sponge steps are equal only if the sessions are (`seed_sep`) |
| `Fs/Experiment.lean` | **knowledge soundness from a family of sessions** (`ks_of_family`): the experiment's run is the verifier's over a permutation answering from the last log (`runs_mayIn`, `permIn_oracle`); the bound is `Q + QV` edges times the mean rise (`fsBound`); **the extractor reads the adversary's log** (`logExtractor`): the log shows the adversary's edges (`edgesOf`, `runs_record`), each root holds a word in them, and the extractor returns a valid execution read off one of those words; an acceptance is bad when no committed word gives a valid execution |
| `Fs/Code.lean`, `Fs/Reify.lean`, `Fs/Verify.lean` | the statement's verifier is such a tree: the verifier written again, operation for operation, in the monad of trees (`verifyWhirP`, `verifyLogupP`, `verifyZkWhirP`, `plainBodyP`), and a computation and a tree built alike, from the transcript's operations by sequencing, tests, matches and loops, are one: the tree's reading is the computation (`Reified`, by the tactic `reify`), and the tree opens roots it has read as commitments alone (`VP.wp`, `opens_of_wp`); this for the opening's verifiers, the buses' and the verification of a proof that is not masked from the proof's first element on (`Reified.plainBody`); before that, the verification runs the session's seed in the log (`ret_seed_plain`), so the verifier accepting is the session's program accepting from the seed (`plainProg`, `verifier_plain`, `plainProg_opens`) |
| `Weights.lean` | the weight the opening's verifier gives a value of a statement (`weightAt`, `roundWeights_eq`) and what a statement says in these weights, a sum over the cube of the weight times the polynomial (`Statement.HoldsW`); **the weights mean what the statement says of the stacked polynomial** (`holdsW_iff`), for a selector within the polynomial: the selector's weight picks a block (`cubeSum_eqAtIndex`), `eq` evaluates it at the point, and `nextMle` evaluates the block moved up by one row (`cubeSum_nextMle`) |
| `Range.lean` | a selector past the polynomial would mean another block to the verifier's weights, which read its last bits alone; **the statements the verifier opens select blocks within the polynomial** (`globalStatements_inRange`): the columns the LogUp verifier read are columns of lookups (`Found`), a table's columns lie within the layout (`tableOffset_le`), and the polynomial has at least as many cells as the layout (`stackedSize`); so of these statements the weights mean what the statement says (`holdsW_iff_of_inRange`); the statements have at most `maxValues` values (`globalStatements_valueCount`) |
| `Fs/Escape.lean`, `Fs/Uniform.lean`, `Fs/Rounds.lean` | what escapes a part of the tree, as a function of what escapes after it (`E`, `esc_eq`, `E_bind`): a message of the prover escapes nothing if each group after it escapes with at most `ε`, a challenge outside a set of `k` elements leaves what the rest escapes, plus `k / |EF|` (`avg_le_of_efOf`); the elements drawn from the sponge are uniform, several extension elements one after the other (`Eavg_sampleEFsP_seq`); a part that only reads (`E_quiet`); the sumcheck, the GKR and the LogUp verifier walked with an invariant of the challenges so far (`E_verifySumcheckP`, `E_verifyGkrQuotientP`, `E_verifyLogupP`) |
| `Fs/Kept.lean`, `Fs/Cand.lean` | no challenge drawn so far is bad, for each soundness theorem's condition: it holds of none drawn, a challenge outside a set of few elements keeps it, and of all it is the theorem's hypothesis (`SumcheckKept`, `MleKept`, `BusKept`, `DrawKept`, `GkrKept`, `LayerKept`); for a polynomial fixed at the commitment, the bus's cells do not depend on the challenges (`candReal_eq`), and the invariants of a whole run give `Good` (`good_of_kept`) |
| `Fs/Plain.lean` | **the verifier of a proof that is not masked is sound round by round** (`plain_root`): given that the opening is (`WhirSound`, an assumption about the configurations of the parameters' table and a commitment read as the verifier reads it: each committed word is close to at most `L` polynomials over the base field, and if none satisfies the statements, in the verifier's weights, the opening escapes with at most `κ`), the first group of the session's program is doomed, the bad challenges of each group counted over the `L` polynomials (`E_plainTail`); an acceptance is bad when no execution read off a committed word, the one a polynomial close to it holds (`execOf`, `plainCand`), is valid; **knowledge soundness of a proof that is not masked** (`ks_plain`): the sessions of the sizes the verifier checks are a family (`plainFamily`), so the statement's `KnowledgeSoundness` holds with the bound `fsBound ε QV T`, for the extractor that reads the adversary's log, given `WhirSound` and that an accepting verifier makes at most `QV` new calls on a proof of at most `8 T` elements (`hsize`) |
| `Fs/CodeZk.lean`, `Fs/ReifyZk.lean`, `Fs/VerifyZk.lean` | the masked proof's verifier as a tree with a ledger (`ZkP`, `zkBodyP`): the masked LogUp, sumcheck, line and `finish` written again in the monad of trees, and the tree's reading is the statement's code (`verifier_zk`); it opens roots it has read as commitments alone (`zkProg_opens`) |
| `Local.lean`, `Fs/RoundsZk.lean`, `Fs/KeptZk.lean` | a form the masked verifier holds reads pads the ledger has counted (`Local`), so the checks are about the pads spent and no pad is cut off; the masked sumcheck, line, GKR and LogUp walked with an invariant of the challenges so far (`E_zkSumcheckP`, `E_lineP`, `E_verifyGkrQuotientZkP`, `E_verifyLogupZkP`, `E_finishP`), leaving the checks as a function of what was read and drawn (`LogupOkZk`); the invariants of the masked GKR, on pads (`GkrKeptZ`, `LayerKeptZ`, `LineKeptZ`), and of a whole masked run give `GoodZk` (`good_of_kept_zk`) |
| `Fs/Zk.lean` | **the verifier of a masked proof is sound round by round** (`zk_root`): given that the hiding opening is (`ZkWhirSound`, an assumption: each committed word is close to at most `L` polynomials over the base field, and if none satisfies the statement and the pads' claim, in the verifier's weights (`ZkHoldsW`), the opening escapes with at most `κ`). A polynomial holds its pads, pad `j` being the weight the opening gives it summed against the polynomial (`padAt`); what the opening establishes gives the statements on the values the forms stand for and the pads' claim (`holds_of_zkHoldsW`: a form of the statements hides behind at most one pad, `globalStatements_all`), and the claim gives every check of the ledger for a batching challenge that is not bad (`finish_sound_local`); the bad challenges of each group are counted over the `L` polynomials (`E_zkTail`); **knowledge soundness of a masked proof** (`ks_zk`), for the same extractor and bound as `ks_plain`, given `ZkWhirSound` and `hsize` (a profile the verifier allows that masks the proof hides the opening, `zkWhir_of_valid`); the same of a proof that is not masked whose opening hides (`ks_plain_hiding`, from `ZkWhirSound.opening_plain`); **knowledge soundness under any profile** (`knowledge_soundness`), from `Assumptions` (`WhirSound`, `ZkWhirSound`, an out-of-domain sample) and `hsize` |
| `Fs/Cost.lean`, `Fs/CostPlain.lean`, `Fs/CostZk.lean`, `Fs/Size.lean` | **what an accepting verifier spends** (`verifier_size`): a tree's cost counts an absorption as a call, a read as a call by chunk of 8 and a Merkle opening as a call by chunk of the leaf and one by level (`VP.costs`), and bounds the edges a run on the model adds and, eight times, the elements it reads (`run_costs`), since every chunk read is absorbed and the verifier checks that the proof is read to its end (`Closes`); the bound of each part follows its shape (`Spends`, by the tactic `costed`): the sumcheck, the GKR, the buses, the opening hidden or not (`whirCalls`, `zkWhirCalls`), the masked argument (`zkArgumentCalls`) and the two bodies (`closes_plainBodyP`, `closes_zkBodyP`); the seed costs a call by chunk of the bytecode and at most six (`runsV_seed_plain`, `runsV_seed_zk`); with these sizes, **`knowledge_soundness`** asks of the parameters' table a bound of an opening's calls alone |
| `Fs/Grind.lean`, `Fs/Queries.lean` | a proof of work before a challenge: the group after the nonce escapes with what the rest does, times the fraction of the elements that pass (`powFrac`, `E_checkPow`, `E_verifySumcheckPow`); the queries' indices, low bits of elements of the sponge: `n` indices all fall in a set of `A` with at most `idxFrac bits A ^ n` (`Eavg_sampleInRangeP_le`) |
| `Whir/Uni.lean`, `Whir/Leaf.lean` | a table's univariate polynomial, whose value at `x` is the table's extension at `x`'s powers (`uni`, `eval_uni`, `unInv`), so two tables agree at fewer than `2^m` points (`card_agree_le`); a polynomial's leaf at a point (`encLeaf`), folding a leaf binds the polynomial's first variable (`bindFirst_encLeaf`); where a tree holds a polynomial's leaves (`Agr`), a polynomial close to a tree (`Close`), and **what the opening's soundness asks of a round's code** (`RoundCode`): a tree is close to at most `ℓ` polynomials, and outside `e` challenges a polynomial close to the tree folded is the fold of one close to the tree |
| `Whir/Sums.lean`, `Whir/Steps.lean`, `Whir/Round.lean` | the verifier's weights are affine in each coordinate (`Aff`, `roundWeights_aff`); a combination challenge outside few values keeps a false claim false (`gamma_bad`, `gamma_all`); the folding sumcheck keeps it (`fold_claim`, `FoldKept`, `fold_step`, `next_clause`); the out-of-domain points separate the next list but for the pairs' agreements (`sepSet`, `avgList_pairwise_le`, `E_parseP_good`); the queries all miss a far polynomial's disagreements with at most `idxFrac ^ q` (`missSet`, `query_holds_iff`, `Eavg_whirQueriesP_le`); the last round's coefficients and weights (`final_check_iff`, `weights_forIn`) |
| `Whir/Sound.lean` | **the opening is sound round by round** (`opening_sound`): for a configuration with parameters (`Params`: each round's agreement, list size and exceptions, with `RoundCode` and each group's bad challenges few against `ε`), a committed word and statements of at most `M` values, if no polynomial close to the word satisfies the statements, the opening's first group escapes with at most `ℓ₀ (ood + M - 1) / \|EF\|`; the invariant carried round by round is `Inv` |
| `Whir/Ark.lean`, `Whir/Base.lean` | **a round's code, from ArkLib**: the list from the count of sets with small pairwise intersections (`list_of_pairwise`, `Code.pairwiseJohnsonListBound`), the fold from ArkLib's level witness (`level_of_witness`, `TensorMCA.FullSetLevelWitness`), which holds up to the Johnson radius with twice the Johnson count of exceptions (`fullSetLevelWitness_johnson`, `roundCode_johnson`); the points of a tree's indices are distinct, the generator having order `2^24` (`domPt_inj`, `roundCode_domPt`); a polynomial close to a word of the base field is of the base field, the Frobenius map fixing the word (`base_of_close`) |
| `Whir/Open.lean` | **H1 from the configurations' parameters** (`whirSound`: a `WhirSound`, the polynomials a word is close to being those close to its tree at the first round), and **knowledge soundness of a proof that is not masked with H1 proved** (`ks_plain_params`) |
| `Whir/Cols.lean`, `Whir/ColsArk.lean` | columns of polynomials as candidates: a tree's rows are close to columns of degree below `D` (`CClose`), **what the hiding opening's soundness asks of a code** (`ColCode`: a list, a fold, hence a line, `ColCode.line`), the table of columns (`colTable`), and the code from ArkLib up to the Johnson radius (`colCode_domPt`); columns close to a word of the base field are of the base field (`base_of_cclose`) |
| `Whir/ZkRel.lean`, `Whir/ZkSwitch.lean`, `Whir/ZkBase.lean`, `Whir/ZkStart.lean` | the hiding opening's relation without the transcript (`RelAt`: the target is the terms' sum against the polynomial plus the masks' covectors on what the mask trees hold): a batch keeps a false relation false outside few challenges (`batch_clause`), a code switch (`switch_bad`), the base case's `gamma` and claim (`base_gamma`, `base_claim`, `comb_bad`), and the first challenge on the statement's values and the pads' claim (`start_bad_plain`, `start_bad_pads`) |
| `Whir/ZkSteps.lean`, `Whir/ZkSound.lean` | the hiding verifier as a first challenge, a loop of code switches and a base case (`verifyZkWhirP_eq`), the rows read off the committed words (`zkTable`, `TreesOf`), and **the hiding opening is sound round by round** (`zk_opening_sound`): for a configuration with parameters (`ZkParams`: each oracle's agreement, list size and exceptions, the mask code's, with `ColCode` and each group's bad challenges few against `ε`), a committed word and a statement of at most `M` values, with or without a pads' claim, if no columns close to the word's tree satisfy them, the opening's first challenge escapes with at most `ℓ₀ M / \|EF\|`; the invariant carried is `ZInv` |
| `Whir/ZkOpen.lean` | **H2 from the configurations' parameters** (`zkWhirSound`: a `ZkWhirSound`, the polynomials a word is close to being the tables of the columns close to its tree at the first oracle), and **knowledge soundness under every profile with H1 and H2 proved** (`knowledge_soundness_params`) |
| `Guest/Logic.lean`, `Guest/Attr.lean` | **what a valid execution's run asks of the memory, read from the bytecode** (`Sem`, `sem_of_after`): the memory is never written, so each instruction a run to the end passes asks a fact of it (`Holds`, `step_eq_some`); `Sem` follows the code through jumps to a constant and stops at a call or a return with the steps left (`After`), which a function's contract and an induction on a loop's rounds read; **`loop_of`**: a function that either returns or is later at its first instruction again, to return where it would, returns after some turns, what holds of a turn holding of each and what holds on leaving of the last (the run being finite); `sem_simp` unfolds it by the simp set `guest_code` |
| `Guest/Chunks.lean` | **a program of a real size, read without a lemma by instruction**: the program as the concatenation of chunks of 256 instructions (`ofChunks`, `ofChunks_get`), the simp set `guest_code` reading the instruction at a numeral by a simproc that takes it from its chunk's definition (`readCode`), the kernel checking it there, and a jump's target as a number by another (`readVal`); an address is given one form, a cell or the frame and a number, by three more (`addLit`, `swapLit`, `natToFLit`). `tools/gen_program.py --chunks` writes a program so, opaque to the kernel too (unfolded, a check by reduction runs through its instructions) |
| `Guest/Precompile.lean` | **what a Poseidon call and an extension operation ask of the memory** (`holds_poseidon`, `Pos`; `holds_ext`, `extVal`), which `Guest.Holds` leaves as the statement's step; the guest's hash of a slice from its Poseidon calls (`sliceHash`, `sliceHash_pos`), and chunks absorbed into a half state, some then more (`absorbHalf`, `HalfAbsorbed`, `HalfAbsorbed.append`, `sliceHash_eq`); that a function returns to its caller (`Returns`); the guest's sponge from its Poseidon calls: chunks of the transcript absorbed (`absorb`, `Absorbs`, `Received`), rates sampled with a duplex between two (`duplex`, `rates`, `Samples`, `Sampled`), the proof of work (`Ground`), a commitment read with its points out of the domain (`Committed`); and `sem_split`, which takes what `sem_simp` leaves apart, an equation by instruction (`sem_split_mem` keeps that an address read through is in the memory) |
| `Guest/Bits.lean` | **the guest's range checks**: it has no comparison, so `a < k` is that `a` and `k - 1 - a` are both addresses of the memory, which has at most `2^26` cells (`lt_of_in`); a value is its two chunks of twelve bits and its seven top bits, a hint checked this way with `2^24 · 127 = -1` (`val_chunks`); a small value by its bits, each checked to be one (`Dec`, `Dec.lt`: at most thirty bits do not wrap), and a logarithm, a hint checked by them (`log2_ceil_of`, `Log2Ceil`) |
| `ZkGuest/` (its own library, not a default target) | **the guest programs as the Rust compiled them.** `./check-all.sh guest` writes the terminal node's, the lift's and the two steps' programs of the vectors (`ZkGuest/*/Code*.lean`, not in the repository: `2^17` instructions and 9 MB each; the Rust test `dump_node_vector_for_lean` writes them) and builds what is proved of them. `Chain.lean` defines `VerifiedAt`, `ReducedAt` and `StatedAt` using `After`, which witnesses a suffix from a specified frame to the end. Reachability from the start is a separate question. `ReadsInfo` requires all 136 cells to be readable and is invariant under changes outside the memory (`readsInfo_congr`). `Node/Main.lean`: **the node's `main` does what `Programs.Spec.node` asks** (`node_spec`), read off its 257 instructions and those of the four straight functions it calls; of `recursion` and the two reductions it uses only that they return to their caller in the run, hypotheses here (`Guest.Returns`, of one run: of all it could be false, a reduction jumping by the count of claims it is given) that `Programs.lean` shows. `Lift/Main.lean`: **the lift's `main` does what `Programs.Spec.lift` asks** (`lift_spec`), the same way, the returns of `zk_recursion` and of the reduction hypotheses here. `Step0/Main.lean` (copied for the second step program, which differs by one constant): **a step's `main` does what `Programs.Spec.step` asks** (`step_spec`): the loop over its children is a function that calls itself, read by induction (`children`), the count of the children is at most two by a check that it and what it lacks of two are addresses of the memory (`le_two_of_in`), and the rule is the rule's function being called with what the children state and where the step's statement is (the vectors' rule asks nothing more). `Programs.lean`: **the four programs are a chain's** (`programs`, `spec`: `Programs.Spec`, of every valid execution: the functions the `main`s call are read to their returns), the node's two claims are the ones its region has (`Node.region`), its instructions are well formed (`node_wellFormed`, by the kernel), and **`terminal_chain_programs`** gives `NodeWitness` for these programs in the terminal random-oracle experiment. `*/Gen*.lean` (written by `tools/gen_guest.py` from the same programs, not in the repository): **the functions the compiler specializes by a constant, proved one by value from their instructions**, a theorem by member, starting with the recursive verifier's transcript: `Receive` (`fs_receive_chunks`, by the count of chunks: `Guest.Received`), `Sample` (`fs_sample_chunks`, 65 counts: `Guest.Sampled`), `Trailing` (`assert_trailing_bits_are_zeros`, 31 counts: the value's low bits are zero), `Grinding` (`fs_grinding`: `Guest.Ground`, its call from a table by the count of bits, which is assumed to be one the table has), `Sumcheck` (`sumcheck_verify_reversed_helper_const`, the rounds unrolled, by count and degree, and the function that calls them from a table by the count of rounds, assumed to be one it has: `Rounds`), `Commit` (`parse_whir_commitment_const`, by the count of points out of the domain: `Guest.Committed`), `Powers` (`powers_const`), `Expand` (`expand_from_univariate_base_const` and `_ext_const`, and the table that calls the latter), `Decompose` (`checked_decompose_bits_small_value_const`: `Guest.Dec`), `Log2` (`log2_ceil_runtime`, whose hint the guest checks to be one its table has: `Guest.Log2Ceil`), `EqMle` (`compute_eq_mle_extension`, the tree of tables level by level), `NextMle` (`next_mle_const`: its three passes, the pointers its facts are of resolved, against the statement's `nextMle`; and `next_mle`, the table that calls them), `Absorb` (`absorb_n_hashes_const`, 64 counts: `Guest.HalfAbsorbed`), `Eq` (`product_first_n`, `poly_eq_base_extension_or_one`, `poly_eq_extension_dynamic_ret`: tables of one precompile each, `eqProd`). **The other functions are read by one generic proof each** (`fn`, `loop`): the run with its branches, its calls by their theorems, its tables of calls by an index that a lemma shows to be one the table has, and at each end a lemma written by hand, which is given every fact on the way and concludes the function's `Spec`; a loop (a function that returns or calls itself to return where it would) by `Guest.loop_of`, since the run is finite: a lemma for the side that leaves (`Exit`), one for a turn (`Body`), and one from the turns together to `Spec` (`tools/lemma_skel.py` prints what a lemma is given, from Lean's state where it is used). So far `Hashing`: `slice_hash_range` and `slice_hash_runtime`, the sponge over a slice whose count of chunks is the caller's (`Hashing.lean`: the digest is `Guest.sliceHash` of the chunks, the count being what the loop made, bounded by the memory or by the guest's own range checks; `Loop.lean`: what is said of every loop's turns); and `Merkle`: `decompose_and_verify_merkle_batch_const`, by height and count of a leaf's chunks, with its loop of queries and the function that takes one of two counts (`Merkle.lean`, `Batch`: each query's sampled value has its low `height` bits as the index, the split into nibbles being of the value itself (`val_nibbles`: the guest checks the nibbles, what is above them, and that they are zero if that is `127`); the leaf hashes from its last chunk, `Leaf`; the digest climbs to the root by the index's bits, `Climbed`, with `level` as the statement's `merkleVerifyPath` folds; and the point is the power of the height's generator by the index); and `Dot`: `dot_product_ee_dynamic`, a dot product whose count is the caller's (512, or one a table of 399 has: the guest asserts that only where it is debugged, so it is the theorem's hypothesis), and the two loops that fold a round's leaves by it, of base or of extension elements (`Dot.lean`, `Fold.Spec`; a loop that needs something of its frame to go on keeps it, `Guest.loop_of_inv`); and `Stir`: `sample_stir_indexes_and_fold`, a round's queries (`Stir.lean`, `Stir.Spec`: after the proof of work, as many chunks are squeezed as the count of queries asks, `(nq + 7) / 8`, which the guest computes from the count's nine bits; each query is opened at the height the folded domain has, one of the program's (`Merkle.heights`) or the guest fails; and its leaf is folded by the table of `eq` at the folding randomness; the bits of the proof of work, the count of variables folded and the count of a leaf's elements being ones the callees' tables have are the theorem's hypotheses); and `Sumloop`: the sumchecks of degree two whose count of rounds is the caller's, `sumcheck_verify` with its helper and `sumcheck_verify_with_grinding`, each a loop (`Sumloop.lean`, `Summed`: the states and targets go from round to round through an array, the rounds being `Round`, or `GRound` with a proof of work between the polynomial and its challenge); and `Whir`: `whir_round`, a round of the opening (`Whir.lean`, `WhirRound.Spec`: the sumcheck that folds, the next commitment by `parse_commitment`, the queries, the duplex, the powers of its rate by a table the guest checks its index is in, and the claim the answers and the folds leave; that the counts are ones the callees' tables have is one hypothesis, `WhirRound.Asks`); `Params`: `div_ceil_dynamic` and a round's parameters, lists the program has by rate and count of variables (`Params.lean`, `Listed`); `ReceiveEf`: `fs_receive_ef`, extension elements read from the transcript; `Final`: the final polynomial's values, `univariate_eval_on_base` and `eval_multilinear_coeffs_rev` (`Final.lean`: `UniEval`, `CoeffEval`); and `Open`: `whir_open`, the opening, and its loops (`Open.lean`: `Shape`, the parameters; `WhirRounds.RoundAt`, `whir_round` on the round's parameters and the arrays' cells; `Fill`, the list of the counts of variables folded; `Finals`, the final polynomial at the last queries; `Copy`, `Concat` and `Last`, the sumchecks' challenges laid in one row; `Oods`, `RoundOods` and `RoundQueries`, the weights of the points out of the domain and of the queries (`Weight`, `WeightB`); `Carry.At`, a round's claims against the final value; a loop that counts is closed by `counts_spec`, `Count.lean`; what a call asks of its frame is shown by a lemma written by hand, `asks`; `Opens`, a program's parameters are the ones its code has for its rate and count of variables, shown by `decide` in what is generated, `shape_opens`; `Open.Spec`, what `whir_open` leaves: the frames it calls its parts on, each with what the part is asked and what it leaves, and the arrays between them, not yet in the statement's terms); `Gkr` (the terminal node's program only: the others verify the masked protocol): `verify_gkr_quotient` (`Gkr.lean`: `GkrStep.Spec`, a layer's sumcheck and the two claims it hands on; `GkrLayers.Layer`, a layer on the arrays' cells; `Gkr.Spec`, the 32 fractions sent whole, each quotient by its inverse (`Quot`), and the layers after them); and `Piop`: what `recursion` calls besides (`Piop.lean`: `rec_of`, a function that calls itself returns, the run being finite; `Observe`, a slice observed; `Bits`, `checked_decompose_bits`, the 31 bits of a value, which are its bits in `ℕ` (`val_of`); `Zeros` and `ZerosPow2`, the extensions of zeros then ones, by their loops' turns (`ZerosLoop.Turn`, `Pow2Loop.Turn`); `MleIota`, the extension of `0, 1, 2, ..`, the guest's recursion (`iota`); `Prefix`, `multilinear_location_prefix`, and `Columns`, `compute_column_prefixes` (`Prods`, `lowVal`): an offset's bits and their `eq` with a point; `Fingerprint`, `fingerprint_2`; `Sumcheck11`, `sumcheck_verify_reversed`); `Air` (`Air.lean`): **the guest's evaluators of the three tables' constraints compute the statement's** (`table_0`, `table_1`, `table_2`: of the columns' values at a point, the powers and the bus's weights, the value returned is `Verifier.dotProduct` of the powers with `Table.constraints`, `Air.Eval`; the execution's and the extension operations' by writing both sides out and `ring`; Poseidon's, some 4,500 facts, by stage: each round's state is the frame's cells, the cubes by `cube_of`, the matrix by the guest's circuit as linear forms over the base field, `Air.lin`, checked against `mdsColumn` by `decide +kernel`, the partial rounds by `spStep_of`, and the sum over the statement's `Vm.Pos.constraints_eq`), and `evaluate`, `evaluate_air_constraints`, the one of a table by its number (which the code asserts is a table's in debug builds only: the caller's to show); and `Recursion` (the terminal node's program only): `recursion`, the verifier of the proof system, one long run in one frame, read in parts, each from where the last ends to where a call returns some hundred and fifty instructions on (`part1` to `part21`: from the function's first instruction to its return; `part17` goes through the table of `powers_const` by the count of the opening's claims, which is the code's given the one answer out of the domain at the commitment, `hood`, a fact of `part1`'s, `Rec1.hood`), and **`recursion`, the parts one after the other: the function returns to its caller, having done what they do** (`Rec.Spec`, on a memory of at most `2^26` cells with `main`'s ones and constants). What a part leaves is what the run knows there, as it is: the facts of its instructions and what its calls say, of the frame's cells (`Recursion.lean`: `Rec1.Post` to `Rec21.Post`, written from the run by `tools/lemma_skel.py --post`; the memory is written once, so they all hold where the function returns; what the opening leaves is by the program's parameters, and its part's `Post` takes it as `opened`). The correspondence with the statement's verifier extends through the first commitment. There the generator chains what a member has some count of (the leaf's chunks, the levels, the tables of a nibble's sixteen values, read inline) before the lemma; sides of an `if` that meet are not gone through one by one (a lemma by way there gives what holds where they meet, `Met`: the sides may call and branch), and a side that is an `assert False` is closed by its fact. Every theorem with a step count it does not give says the count is no earlier (`d ≤ d'`): a loop's turns are counted by it. `Arith.lean`: what the arithmetic leaves lay in the memory (`Powers`, `Squares`, `SquaresE`, and `EqTable`: the table of `eq(point, ·)` from the last coordinate, `eqTable`, not yet shown to be the statement's `evalEq`; `NextMle`, `next_fold`: the guest's prefixes, suffixes and sum of carries are the statement's one fold; `extVal_ones_eq`: an `eq` over the ones `main` lays is a product; `eqProd`: `eq` of two points as the precompile takes it). `Sumcheck.lean`: a round of sumcheck as the guest checks it (`Round`, `round_of`: the coefficients read from the transcript, the values at zero and one by a dot product with the ones `main` lays down, the challenge the rate of the state after them, the next target by Horner's rule, `HornerAt`), in the statement's terms (`Verifier.sum`, `evalUnivariate`), and the rounds a function unrolls (`Rounds`). A family's proof reads a run twelve instructions at a time, calls by their functions' theorems, and forgets the facts it has used. **The functions the `main`s call return** (`Programs.lean`, in a valid execution, on the constants `main` lays, `start`): the node's reader of a proof (`node_recursion_returns`: `recursion` read to its return), the lift's and the steps' reader of a masked proof (`lift_recursion_returns`, `step0_recursion_returns`, `step1_recursion_returns`; the family `Zk` reads `zk_recursion` and the functions under it that no other family reads, some forty with their loops, to their returns and retains the transcript header of the top call. It reads the long ones in parts of some hundred and fifty instructions, each function with one hypothesis, of the memory's size and the constants `main` lays, if its proof names it; their counts are the code's, and the six tables of `fs_sample_queries` are gone through at the one entry the count gives, `chunks_const`) and the reductions on the claims the `main`s give them, two for the node and the lift, two or four for a step (`node_reductions_return`, `lift_reduction_returns`, `step0_reduction_returns`, `step1_reduction_returns`). `ClaimReduction.lean` and `*/GenReduce.lean` prove the seed, the initial and final weighted sums and the output of the quadratic sumcheck. `Receipt.lean`, `Reader.lean` and `Commitment.lean` cover the bounded prefix. `Replay.lean` checks logged permutation calls. The complete recursive proof readers still need to be connected to the logged verifiers. |
| `Evm/Yul.lean`, `ZkEvm/` (its own library, not a default target) | **the Solidity verifier's contracts as the compiler wrote them, and a model of what they do**: only their field arithmetic is proved so far (the next row). `Evm/Yul.lean` is the part of Yul and of the EVM the four deployed contracts use (words of 256 bits, a memory of bytes, the call's data, static calls of contracts whose code is known, Keccak-256; arguments from the last to the first; no gas: an execution the model ends may run out of gas on a chain, not the other way), a run taking fuel (`run`); it is assumed, as the compiler's assembly of the Yul is. `./check-all.sh evm` writes the optimized Yul of the deployable build as Lean (`ZkEvm/Code.lean`, not in the repository; `tools/gen_yul.py`: some 65 functions a contract, 173 in all with the ones several contracts have written once, every declaration its own variable) and runs the model on the node's proof (`evm-check`): `verify` returns the program's identifier, and reverts with a bit of the call changed, at each of twelve places. |
| `Evm/Logic.lean`, `Evm/Memory.lean`, `ZkEvm/Field.lean`, `ZkEvm/Challenger.lean`, `ZkEvm/Transcript.lean`, `ZkEvm/Stream.lean`, `ZkEvm/Array.lean`, `ZkEvm/Reader.lean`, `ZkEvm/Observe.lean`, `ZkEvm/Extension.lean`, `ZkEvm/Eq.lean`, `ZkEvm/Merkle.lean`, `ZkEvm/Path.lean`, `ZkEvm/Sorted.lean`, `ZkEvm/Walk3.lean`, `ZkEvm/Util.lean`, `ZkEvm/Pow.lean`, `ZkEvm/Fold.lean`, `ZkEvm/Dot.lean`, `ZkEvm/Leaf.lean`, `ZkEvm/Stir.lean`, `ZkEvm/Sumcheck.lean`, `ZkEvm/Table.lean`, `ZkEvm/Parts.lean`, `ZkEvm/Quintic.lean`, `ZkEvm/Statement.lean`, `ZkEvm/Selector.lean`, `ZkEvm/Shared.lean`, `ZkEvm/Alloc.lean`, `ZkEvm/Fractions.lean` | **rules to read the contracts' code by, the contracts' field arithmetic, and the contracts' draws**. `Evm/Logic.lean`: what holds of an execution that ends with a result or returns data, and nothing of one that reverts or lacks fuel (`Spec`), so that what is proved is of the calls a contract accepts; the model's rules one step at a time with the fuel gone (`SEval1`, `SExecs`, `SCall`, a loop by what its turns keep, `STurns.inv`), all proved from the model; `yul_run` applies them. `ZkEvm/Field.lean`: an extension element is held in a word, five coefficients of 32 bits from the top (`packed`); the code of `mulPacked`, `addLanes`, `subLanes`, `mulBase`, `squarePacked` computes a word function (`fun_mulPacked_spec` and the like), and that function is the statement's operation on `EF` (`mulW_packed`, `addW_packed`, `subW_packed`, `scalarW_packed`, `squareW_packed`), with the versions of them the compiler specialized to a constant argument; a word `validatePacked` passes holds an element (`validW_packed`). `Evm/Memory.lean`: a write changes the bytes written and no others (`byteAt_writeBytes`), a word stored is the word read back and leaves the words that do not meet it (`Machine.load_store`, `load_store_ne`). `ZkEvm/Challenger.lean`: what the memory holds when the transcript's state at a pointer is of given absorbed bytes and digest (`Chal`: the state's four words, its buffer below the free memory pointer and apart from the state), and what its functions leave of the rest of the memory (`Step`: the bytes below the free pointer but for the state, its buffer and the free pointer; transitive, so a caller keeps what it holds over any number of calls). `_ensureCapacity` leaves the state as it is read, in a buffer of the size asked (`fun_ensureCapacity_spec`; for a size up to `2^40`, which a caller has from the write that follows). `sampleUint32` reads four bytes off the digest, and with none left hashes the bytes absorbed, the digest then being what is read and what is absorbed, in a new buffer if the old is too small (`fun_sampleUint32_spec`). `ZkEvm/Transcript.lean`: `KRel` reads the Lean terminal verifier's transcript state off the memory, and the contracts' draws are that verifier's run with Keccak-256: `sampleUint32` is `drawU32` (`sampleUint32_run`), `sampleBitsUnchecked` its low bits, drawing nothing for no bits (`fun_sampleBitsUnchecked_spec`), `sampleBase` is `drawBaseFuel` (`fun_sampleBase_spec`), and `observeBase` is `absorb` of one element, its four bytes the least significant first (`fun_observeBase_spec`). One difference is left open there: the contract draws an element until it has one and the Lean verifier gives up after `2^20` draws that are none, so `sampleBase` is the Lean draw with some fuel, not with that one (the contract's loop is bounded by gas, which the model does not have). `ZkEvm/Stream.lean`, the transcript library that holds a pointer to the challenger: what a caller holds apart from the challenger it keeps over the challenger's functions (`Held`), `sample` is five elements drawn one after the other, an extension element in the contracts' form (`fun_sample_spec`), and `duplex` is `absorbZeros` (`fun_duplex_spec`). The four contracts are compiled apart, and a function the compiler inlined differently in them has two forms in the code: `sampleBase` with the draw of four bytes inlined, `sample` and `duplex` calling that one, are proved too (`fun_sampleBase_b_spec`, `fun_sample_b_spec`, `fun_duplex_b_spec`; the draw's three ways are lemmas on the memory the code leaves, `branch_keep`, `branch_flush`, `branch_alloc`, that both forms use). Arrays in the memory are in `ZkEvm/Array.lean`: a `uint256[]` (`Arr`), its allocation zeroed (`allocate_zero_spec`, which assumes the calldata shorter than `2^256` bytes, as the zeros are copied from past its end), the transcript's state read the same from a memory written elsewhere (`KRel.frame`, `Held.store`), and with them `sampleMany` as `5 n` elements drawn into a new array of `n` extension elements (`fun_sampleMany_spec`). The proof is read in `ZkEvm/Reader.lean`: its transcript is in the calldata, four bytes an element (`Tr`), the transcript library's state is the pointer to the challenger and how far the proof is read (`TRel`, `TStep`), and `readBase` (thirty-two bytes: `n` elements checked to be in range, zeros after them, copied to a new array and absorbed) is the Lean verifier's `readBase n` (`readBaseCode_spec`; the contracts have it for eight elements and for one, `fun_readBase_spec` and `fun_readBase_b_spec`, read once by the number). The challenger's functions leave the proof, how far it is read and the openings (`Same`, `TRel.keep`), and `checkPow` is the Lean verifier's (`fun_sampleBits_spec`, `fun_checkPow_spec`). What else is absorbed is in `ZkEvm/Observe.lean`: bytes of the calldata and of an array in memory (`fun_observeBytesCalldata_spec`, `fun_observeBytes_spec`), the eight elements of a digest (`fun_observeDigest_spec`), and the elements of an array, checked to be in range (`fun_observe_spec`, the Lean verifier's `absorb`). `ZkEvm/Extension.lean` has `readExtension`: twenty bytes an element, turned within a word into the five lanes of an element as the contracts hold it (`swapW`, its bits followed one by one in `swapW_eq`), with the coefficients checked as `validatePacked` checks them (`swap_valid`); it is the Lean verifier's `readEFs` (`fun_readExtension_spec`). `ZkEvm/Eq.lean` has the field layer's `eq`: `eqW` is what the code computes (`fun_eq_spec`) and it is `x y + (1 - x)(1 - y)` in the extension (`eqW_packed`). Not yet: `eq`, the other absorbing functions (`observe` of an array or of bytes), reading the proof from the calldata, and everything above the transcript (the Merkle paths, the polynomials, WHIR, the lookups, `verify`): each contract's entry is 64 to 110 KB of Yul with 27 to 54 loops. The names of the specialized functions carry the compiler's numbers, which change when the Solidity sources do. `ZkEvm/Axioms.lean` guards the axioms. `ZkEvm/Merkle.lean`: the contracts open many leaves of a tree with one proof, where the Lean verifier takes a path for each leaf. A digest is a word with sixteen zero bits at the bottom (`dmask`, `leafW`, `nodeW`); a level of the frontier is paired where two neighbours are both there and takes a sibling from the proof where not (`level`); if the levels end at the root alone, every node of the frontier has a path of siblings to the root (`levels_opens`), which is what the Lean verifier asks of an opening. The code of `walk` does the levels on a frontier in the memory (`usr_walk_spec`), and `hashRows` puts the leaves' digests there and returns zero only if every element of every row is below the prime (`usr_hashRows_spec`, with the eight-at-a-time check `chk8`). `ZkEvm/Path.lean`: the Lean verifier holds a digest's first 30 bytes in eight limbs (`limbs`); its digest of a leaf and of two children are the contracts' (`runK_leafDigest`, `runK_nodeDigest`), so a path of words that climbs to the root is an opening its `verifyPath` takes (`runK_verifyPath`), and a row `hashRows` passed is the bytes of field elements (`rowOk_scalars`). `ZkEvm/Sorted.lean`: `_sortedUnique` gives a new list of indices and, for each index asked, a place in it that holds that index (`fun_sortedUnique_spec`); that the list is sorted and without repeats is not needed and not proved. `ZkEvm/Walk3.lean`: the walk of three trees of one shape together (`levels3`), each tree's part of which is the walk of one tree (`levels3_proj`), is what `walk3` computes (`usr_walk3_spec`). `ZkEvm/Util.lean`: the compiler's helpers, each of which reverts or does what its name says: an element's place with the bound checked, the checked difference, product, successor and predecessor, the free memory pointer moved (`checked_mul_spec` and the like). `ZkEvm/Pow.lean`: `log2` takes only a power of two and gives its exponent (`fun_log2_spec`); `powBaseMany` gives the base's power in the field for each exponent, from a table of four-bit windows, and refuses an exponent the table does not reach (`fun_powBaseMany_spec`). `ZkEvm/Fold.lean`: the folding's weights, so far only as words: `_computeDim4EqWeights` writes the sixteen weights of a point (`dim4W`), and `_prepareRowWeights`, `_prepareBaseRadix80` lay them out for the dot product (`fun_prepareRowWeights_spec`, `fun_prepareBaseRadix80_spec`). `ZkEvm/Dot.lean`: the dot product, `fold16`. A row of base-field elements: which word it returns (`fun_fold16_base_spec`), and that this word holds the extension element `∑ ofBase sⱼ * wⱼ` when the memory holds the weights' layout (`baseOut_packed`). A row of extension elements: which word it returns, as three sums of products by the modulus `2^255 + 2^102 - 1` (`fun_fold16_ext_spec`), and that this word holds `∑ vⱼ * wⱼ` (`fold16_ext_packed`): with `X = 2^51` the modulus is `X^5 + X^2 - 1`, the digits do not carry (`acc_digits`), and the constants cancel modulo the prime. `ZkEvm/Leaf.lean`: the dot product is the Lean verifier's fold: the weights the contracts compute are the point's (`dim4W_packed`), a table of sixteen values at a point is its dot product with them (`eval16`), so `fold16` returns `evalMultilinearByEvals` of the row at the point (`fold16_base_eval`, `fold16_ext_eval`); and a table in two halves goes by its first coordinate between the halves (`eval_append`). And the code that calls it: `foldLeaf` of sixteen and of thirty-two values read from the call's data returns the Lean verifier's fold of that row at the point (`fun_foldLeaf_base16`, `fun_foldLeaf_ext16`, `fun_foldLeaf_base32`, `fun_foldLeaf_ext32`), given the point's weights in the memory (`RadW`, `RowW`). For any other width it copies the row into a new array and folds it by one coordinate after another, and returns the same fold, with the memory below the free pointer as it was (`fun_foldLeaf_base`, `fun_foldLeaf_ext`, `fun_foldLeaf_40869_base`; `eval_foldTop`); a base-field row with a number that is not an element makes it revert, and for an extension row the theorem asks that the numbers are elements, which the Merkle decoder checks. The weights are in the memory after `computeDim4EqWeights` and `prepareRowWeights` or `prepareBaseRadix80` (`rowW_of`, `radW_of`), so for extension rows the three cases are one theorem (`fun_foldLeaf_ext_any`). `ZkEvm/Stir.lean`: the two allocations `stirWithCodec` makes that had no statement. `stirWithCodec` is being proved part by part (`SExecs.append`): its first part, the dimensions checked, the proof of work and the indices drawn, is `stir_indices` (when the tree's height is 0 the contract draws nothing from the transcript, where the Rust verifier draws: the theorem says both cases apart); its second part, the points, the values' array and the weights of the fold point, is `stir_points`; its last part, every opened row folded and the folds put in the values, is `stir_folds`. Not yet: its third part (the Merkle batch) and their sum. `ZkEvm/Sumcheck.lean`: `hornerFrom` is the Lean verifier's `evalUnivariate` (`fun_hornerFrom_b_spec`; from a start value, `fun_hornerFrom_spec`), and the three `sumcheck` functions (the rounds' contract's with and without a proof of work, the claims' contract's of twelve coefficients) run the rounds of the Lean verifier's `sumcheck` (`fun_sumcheck_40851_spec`, `fun_sumcheck_b_spec`, `fun_sumcheck_spec`), said as a relation `SumRun` in which the fuel of each challenge's draws is left open (the contract's rejection sampling has no bound, the Lean verifier's has one). `ZkEvm/Table.lean`: `eqTable` fills a new array with the Lean verifier's `evalEq` of the point's first coordinates and leaves the memory below it (`fun_eqTable_spec`); `evaluateBaseHypercube` (the public values at a point) is the inner product of the values with the point's `eq` table, and reverts unless each value is below the prime (`fun_evaluateBaseHypercube_spec`). `ZkEvm/Parts.lean`: small parts: the tables' constants (`fun_groups_spec`, `fun_columns_spec`), `storeForm`, the list the AIR's constraints are put in (`Evl`; `fun_zero_spec`, `fun_bus_spec`, `fun_finish_spec`), LogUp's fingerprint (`fun_fingerprint_spec`), the digest of eight limbs (`fun_digest_spec`); the arrays the statements are built of: `fun_consecutive_spec`, `fun_single_spec`, `fun_slice_spec`, an element's five coefficients put in an array (`fun_appendExtension_spec`) or matched against one (`fun_matchPublicMemoryExtension_spec`), a claim's point and value as base-field values (`fun_flattenClaim_spec`). `ZkEvm/Quintic.lean`: `_quinticProduct` (the extension-operation table's product modulo `X^5 + X^2 - 1` of elements given by five coordinates) is the Lean verifier's `quinticMul` (`quintic_eq`, `fun_quinticProduct_spec`). `ZkEvm/Statement.lean`: `statementCommon`, the factor of a statement's weight that its values share, is the Lean verifier's `eqPoly` of the statement's point and the end of the folding point, or `nextMle` there (`fun_statementCommon_spec`); `Stat` is a statement in the memory, `dense` makes one of a single value (`fun_dense_spec`), and `validInitialStatements` gives a nonzero word only for a nonempty list of statements of the right shape (`fun_validInitialStatements_spec`), and `interleavedSelectors` only for the sixteen selectors `f, f + 8, f + 1, f + 9, …` with `f` a multiple of sixteen (`fun_interleavedSelectors_spec`). `ZkEvm/Selector.lean`: `selector`, with its cache of products (a heap, `SelCache`), is the Lean verifier's `eqAtIndex`, and it leaves the cache right (`fun_selector_spec`). `ZkEvm/Shared.lean`: `sharedCommon`, which keeps `statementCommon`'s value by the statement's point, returns that value and keeps its context right (`Shared`, `fun_sharedCommon_spec`); an entry not yet in use must have its flags zero. `ZkEvm/Alloc.lean`: the fields of a new `Cache`, `Constraints`, `Commitment`, `Reduced`, `TwoCommitmentInitial` and `Statement`. `ZkEvm/Fractions.lean`: `fractions` of the memory and of the bytecode gives the 8 numerators and denominators of the Lean verifier's `Section.fractions` (`fun_fractions_low_spec`, for a height of at most 252); of a table it gives the bus fraction and the lookups' fractions as the contract writes them (`fun_fractions_high_spec`, with `busNum`, `busFp`, `lookupFp`), not yet shown equal to `Section.fractions` of the table. `ZkEvm/Abi.lean`: the decoders of the calldata the compiler wrote (arrays, fixed arrays, a `Round`). `ZkEvm/Evaluate.lean`: the start of the Constraints contract's `evaluate`: the layout, the claims, the challenges and the point are decoded into the memory (`ConsStart`, `cons_pre`). `ZkEvm/Air.lean`: the code that evaluates a table's constraints run by a tactic (`air_go`: a rule chosen by the goal's form, a statement at a time, the turns of a counted loop one by one, each value put in its field form as it is computed; `AirSt` is the memory meanwhile); for the execution table the array it makes holds the Lean verifier's `executionConstraints` of the claimed values (`air_exec`). The rest of `evaluate` (the other two tables, the fractions' use, the loop and the end) is not yet proved. |
| `Guest/Tiny/` | a small compiled program read this way (`Tiny.sound`: a valid execution has an array of four cells whose sum is ten, none of them five): a call, a return, a loop as a function calling itself, a test for zero by a hinted inverse, a panic. `Code.lean` is written by `tools/gen_program.py` from what the Rust test `dump_program_for_lean` writes of a compiled program |
| `Terminal/` | **the verifier of a proof in the terminal form** (`verifyTerminal`), and the soundness of its one sumcheck: Keccak-256 (`Keccak.lean`), the transcript as a chain of hashes and the Merkle trees of 240-bit digests (`Transcript.lean`), the opening of several commitments by one WHIR (`Whir.lean`: `verifyWhirMany`), and grouped LogUp over the memory, the bytecode and the tables with the public region and the fixed commitment (`Grouped.lean`). `cli/TerminalCheck.lean` runs it on the proofs the Rust test `dump_grouped_vectors_for_lean` writes: accepted, and rejected with an element changed. **`grouped_sound`** (`Piop.lean`): if the sumcheck passes on a claim of zero, the evaluations read are the witness's and no challenge is bad (a sumcheck challenge, the balance's weight: 1 value, `weightBad`; the batching challenge: `coeffsBad`; a coordinate of the zero-check's point), then at every row of every section the table's own constraints hold, no fraction's denominator is zero, and all the fractions add up to zero. From `finalEvaluation_eq` (`Summand.lean`: the summand is two of the AIR's, a section's constraints and its balance each a table), `consTable_airDeg`, `tables_deg` (`Degree.lean`: degree at most 10, each table's precompile bus of degree at most 2) and `group_sound` (`Fractions.lean`: a group's helper is the inverse of its fractions' common denominator). **`grouped_balanced`**, **`grouped_air`** (`Witness.lean`): with the witness the sections read from the three polynomials (`groupedWitness`: the execution's, laid out as the plain proof's stacked polynomial, the fixed one's program and the helpers), these fractions are, in another order, those of the plain proof's bus (`grouped_cells`, from `memory_fractions`, `bytecode_fractions`, `table_fractions` in `Cells.lean` and `layout_core`), so the bus is balanced and the tables' constraints hold: the two hypotheses of `stacked_valid`. **`terminal_valid_for`** (`Sound.lean`): if the sumcheck's checks pass, the statements of the opening (`groupedStatements`) are true of three polynomials, the execution's over the base field, and no challenge is bad (`GoodT`: the above, `gamma` and `beta` for the bus, a coordinate of the public input's point or of the region's), then the program the fixed polynomial holds at its offset has a valid execution on the public input, with the region's values in its memory. From `grouped_trueAt` (`Statements.lean`: the statements give the sections' evaluations), `program_slices` and `region_cells`. **`terminal_valid`**: if `verifyTerminal` accepts, whatever the hash, then the opening's verifier (`verifyWhirMany`) returned on these statements, on the roots the proof gives for the execution and the helpers and on the fixed root, and the above holds of the values the run read and drew (`Run.lean`: `ret_sumcheck`, `ret_mapM`, the lengths of what is read and drawn). The opening's first batch, the transcript apart (`Batch.lean`): a polynomial that fails a statement of its group fails the group's combination outside fewer values of `γ` than the group has values (`gamma_step`); a wrong row of sums stays wrong on the polynomials' combination outside fewer values of `λ` than there are polynomials (`lambda_step`); then the claim the verifier computes is not what the combination gives the weights it computes, outside fewer values of `θ` than out-of-domain answers and groups (`batch_theta`); and **`batch_johnson`**, from ArkLib's exact agreement on curves and its transfer to interleaved codes: outside `2ℓ` times the Johnson count of values of `λ`, every polynomial close to `ℓ + 1` trees' leaves combined with the powers of `λ` is the combination of polynomials each close to its tree. The Fiat–Shamir engine over the Keccak chain, in the random-oracle model (`Rom.lean`: a fresh string is answered by 32 uniform bytes, a log's size counts the bytes hashed; `pr_le_of_hpotential`, `pr_two_phase_h`): the verifier as a tree of the transcript's operations and its reading as a public-coin protocol (`Prog.lean`: `KP`, `kesc`, `KDoomed`); the encodings' injectivity (`Bytes.lean`); a log without accident and the trees in it (`Trees.lean`: `NoAcc`, `Opens`, `opens_unique`, `wordIn_cons`), an accident's probability at most four times the log's size over `256^30` (`Accident.lean`: `ex_not_fresh`); the program read against the bytes one hash holds (`Feed.lean`), the runs in the log (`Role.lean`: `KFamily`, `KRole`, `krole_unique`, `krole_cons`), and the potential (`Potential.lean`): **`kfs_bound`**, a game ends in a log of size at most `N` in which a session's run accepts on a bad history with probability at most `N (ε + 4N/256^30)`, and **`kfs_bound_two`**, the verifier after the adversary, with `T/256^30` more for the proof's `T` roots. The program's run as the code follows the log (`Sim.lean`: a Merkle path accepted is a path in the log, `ret_verifyPath`; **`kaccepts_of_run`**), and the experiment (`Experiment.lean`): the adversary's hashes recorded, then the verifier; **`ks_of_kfamily`**, for a family of sessions sound round by round whose program the verifier runs from the session's seed, an adversary hashing `Q` bytes is accepted while the words of its log are not good with probability at most `N (ε + 4N/256^30 + T/256^30)`, `N = Q + QV`. The terminal verifier as such a program (`Code.lean`; `Reify.lean`: **`KReified.terminalBody`**, the verifier's code after its seed is the program's reading, for every monad and hash, and the program opens roots it has read). The doom of a group in means over uniform bytes (`Mean.lean`: `mE`, **`kdoomed_iff_mean`**), in which the challenges are uniform (`Draws.lean`: four bytes a number below `2^32`, a field element by rejection, `mE_drawEFsP_le`; indices, `mE_drawIndicesP_le`; a proof of work passes with probability `2^-bits`, `mE_checkPowP`); **the opening is sound round by round** (`Rounds.lean`: a sumcheck with a property its bad challenges are few for keeps it, `mE_sumcheckP`; `Steps.lean`: a root read, a commitment whose out-of-domain points separate a list, queries that miss a set, leaves opened against the word under a root; `Opening.lean`: for parameters of the rounds' codes `MParams` (list sizes, the exceptions of correlated agreement and of the trees' combination, as hypotheses), `opening_many_sound`: if no polynomials, each close to its tree's word, satisfy each its group's statements, the opening's first challenge escapes with at most the tuples of close polynomials times a group's values, over the field); **the verifier is sound round by round** (`Kept.lean`: the properties each group's challenges keep but for few, by tuples of polynomials, `goodT_of_kept`; `Root.lean`: the groups after the helpers' commitment `mE_tMidP`, the last group `mE_tOpenP`, and `terminal_root_of`: the verifier's first group escapes with at most `ε`, an acceptance being bad when no polynomial close to a word under the fixed root gives, for each well-formed program it holds, a valid execution with the region in its memory (`TConcl`, `terminalB`); the statements' numbers of values are hypotheses there (`hM`, `Mf`)). **the theorem in the random-oracle model** (`Final.lean`, `terminal_sound`): the sessions as a family (`terminalFamily`; a session is the capacity, the public input, the region and the fixed commitment, less its bindings), the seed being one session's with what the verifier reads up to its first challenge (`tSeed_inj`, `feed_head`: the sizes are absorbed as field elements, so the theorem is for inputs of sizes below `2^30`, `TInput.Small`), an accepting verifier having run the session's program from its seed (`tVerify_run`); an adversary hashing at most `Q` is accepted on an input that is not good (`TGood`: more than `Mf` values in the fixed statements, or a polynomial close to the word its log holds under the fixed root that gives, for each well-formed program whose instructions it holds, a valid execution on the public input with the region in its memory) with probability at most `N (ε + 4N/256^30 + T/256^30)`, `N = Q + QV`. The groups' statements have at most `tValues Mf` values (`Values.lean`, `grouped_values`). Hypotheses: the rounds' codes' parameters (`MParams`), the verifier's cost (`hsize`, on a log whose digests are of 32 bytes, as the oracle's are: on others no bound holds; asked on the inputs not good, so on a node's inputs alone in `Chain/`), and each group's bad challenges few against `ε`. `Cost.lean`, `Size.lean`: **what an accepting verifier spends** (`terminal_size`): bytes are counted along the program (`KP.costs`: 4 by element absorbed or read, 33 by byte drawn, a leaf and 66 bytes by level of an opening), a run on the oracle adds to the log's size and to what is held to be hashed at most the count (`krun_costs`), and the verifier's count is at most what it absorbs of its input plus `tbodyCost 26 CW`, `CW` a bound of an opening's count (`kwhirCost`) over the parameters' table; the proof has a quarter of that count of elements at most. The count is for the worst case, a field element drawn counted for the `2^20` draws the rejection sampling allows. `Params.lean`: what `MParams` asks of the three trees combined, up to the Johnson radius from ArkLib (`batch_domPt`; a round's code is `Whir.roundCode_domPt`). `terminal_sound_fixed`: for a given fixed polynomial, when the adversary's log opens its leaves under the fixed root (`FixedIn`), an accepted input's statements on the fixed commitment hold of that polynomial, and each well-formed program it holds where the verifier looks has a valid execution on the public input with the region in its memory (`TConcl`) — a tree that holds a polynomial's leaves is close to no other (`eq_of_close_codeword`). `Check.lean`: **the numbers, checked on a configuration**: given for each round a slack over the Johnson radius, an agreement and bounds of the multiplicity, the degree and the height the exceptions are counted with (`RoundCert`), the conditions are inequalities of natural numbers (`cfgOk`, the square root and the ceilings bounded by squares: `johnson_of_squares`), and a configuration that passes has its `MParams` at `ε = 1 / 2 ^ k` (`MParams.ofOk`); `termOk`, the four conditions on a bound of the first lists. The node's table of the vectors (`terminal/src/lean_vector.rs`: rate 1/64, 28 bits of grinding, 12 to 23 variables) passes at 102 bits (`Chain/Table.lean`), the bound then `N` times that; `tools/params-estimate.py` estimates the same in floating point, about 102.7 bits. On an input whose statements are not bounded the verifier absorbs, and so hashes, as much as it is given: `hsize` holds with a bound that means something only where the input's form is fixed (`Chain/Size.lean`). That a log in which the fixed commitment was computed opens those leaves is `Chain/Commit.lean` |
| `Chain/` | **a chain of proofs, down from the terminal node**. `Claims.lean` proves soundness of the algebraic reduction outside bad challenges. `Tree.lean` derives both statements under `Programs.Spec` and `Programs.Ideal` for a family containing the node execution. `Node.lean` proves **`terminal_chain_sound`**, with a bound on accepted node inputs lacking a `NodeWitness`. This witness includes a valid execution, the submitted region, both true claims and `Chained`. The latter quantifies over ideal families containing the execution and gives no existence guarantee. The fixed polynomial must contain the programs' tables, both claims must come from the node's region and the adversary's log must open the fixed commitment. `Commit.lean`: the condition on the adversary's log is what an adversary has who is given the root of the tree computed over the fixed polynomial's leaves (`treeDigest`, `treeDigest_opens`, `may_committed`), so the theorem holds of such an adversary, returning inputs with that root, with no condition on its log (`terminal_chain_committed`, the tree's hashes counted in the adversary's). `Tables.lean`: the fixed polynomial as the three programs' tables one after another (`fixedTable`), a claim true by its value on a program's table (`trueOf`), so the hypotheses on the polynomial's blocks hold, the leaves of its code are of the base field (`baseLeaf_map`, by the Frobenius map), and the theorem is of the tree computed over them (`terminal_chain_tables`). `Size.lean`: a node's input has two statements of `N` variables and a region of the two claims, the capacity and the public input, so the verifier's cost on it is bounded (`node_size`) and the theorem holds with `QV = nodeQV` and `T = nodeT`, no cost assumed (**`terminal_chain`**). `TableData.lean`, `Table.lean`: the node's parameter table with the numbers it is checked against (written by `tools/params-cert.py` from the node's vector; `./check-all.sh vectors` compares), checked by the kernel (`nodeEntries_ok`, `node_termOk`, `nodeEntries_cost`). **`terminal_chain_node`** uses these parameter checks with `ε = 1 / 2 ^ 102`, a first list of at most 937 and at most `nodeCW` bytes per opening. `half_true` supplies `Programs.Spec.half` for `pairProgram`. `Input.lean` has the definitions `terminal-check` compares with the Rust's |

The soundness theorems are about the verifier's checks as functions of what is read and drawn
(`sumcheckClaim`, `gkrVerify`); `Run.lean` ties the verifier's code to them. A challenge is bad
for a set fixed by what precedes it, so the bounds hold against a prover that adapts to the
challenges (round by round). That a challenge drawn from the sponge avoids these sets but with
small probability (Fiat-Shamir) is proved for a verifier given as a tree of the transcript's
operations whose first group of challenges is doomed (`Fs/`, `ks_of_family`), in the random-permutation model, the
one permutation being the sponge's and the Merkle trees', with `π⁻¹` queries. The statement's
verifier is such a tree, for a proof that is not masked (`verifier_plain`), and the argument
dooms it if the opening is sound round by round (`plain_root`, from the assumption `WhirSound`),
which gives the statement's `KnowledgeSoundness` for a proof that is not masked (`ks_plain`).
Its hypotheses: `WhirSound`, the opening's soundness round by round over the at most
`L` polynomials a committed word is close to; that the parameters' table gives at least one
out-of-domain sample (`hood`); and that an accepting verifier makes few calls (`hsize`), which
`verifier_size` proves. `WhirSound` is proved (`whirSound`, `ks_plain_params`) for a table each
of whose configurations has parameters (`Params`): for each round an agreement, a list size and
a number of exceptions for which the round's code is as `RoundCode` says, which holds up to the
Johnson radius (`roundCode_domPt`, from ArkLib, in terms of its `johnsonAgreement` and
`johnsonExceptionCount`), and for which each group's bad challenges are few against `ε`
(`hfold`, `hood`, `hquery`, `hlast`, `hfinal`). These conditions are stated of the table; they
are not checked here against the table the Rust derives. In floating point
(`tools/params-estimate.py`, an estimate and no proof) the tables of the vectors meet them, and
`ZkParams`' below, at about the level the Rust derives them for: 100 bits for the profiles'
tables at 100, hidden or not, and 123 for the default table at 124.
`WhirSound` is about the verifier's weights alone (`Statement.HoldsW`): that they mean what a
statement says of the stacked polynomial is proved (`holdsW_iff_of_inRange`,
`globalStatements_inRange`). For a masked proof the same holds (`verifier_zk`, `zk_root`,
`ks_zk`), from `ZkWhirSound`: `ZkWhirSound` is about the verifier's weights on the
statement's public values, their corrections and the pads' claim (`ZkHoldsW`), and that these
mean the statements on the values the forms stand for, on the pads the polynomial holds, is
proved (`holds_of_zkHoldsW`). `ZkWhirSound` is proved too (`zkWhirSound`), for a table each of
whose configurations has parameters (`ZkParams`): for each oracle and for the mask code an
agreement, a list size and a number of exceptions for which the code is as `ColCode` says
(`colCode_domPt`, from ArkLib), and for which each group's bad challenges are few against `ε`
(`heps`, `hfold`, `hood`, `hquery`, `hgamma`, `hbase`, `hfinal`); like `Params`, these are not
checked here against the table the Rust derives. A proof that is not masked whose opening hides is `ks_plain_hiding`,
and `knowledge_soundness` is the three together, with the sizes `verifier_size` gives
(`verifierCalls`, `proofChunks`, functions of a bound `CW` of the calls an opening of the
parameters' table makes, `openCalls`); a profile that masks the proof but not the opening is one
the verifier rejects.

The bound, against `leanvm/SECURITY_ACCOUNTING.md`. For an adversary of `Q` queries,
`knowledge_soundness` gives `N (ε + failF N + 2 failI N + N / (|S| - N) + 2 T p^8 / (|S| - N))`,
`N = Q + verifierCalls CW`, `T = proofChunks CW`, `|S| = p^16` (`fsBound`): the document's
`Qstar * E + HashOther(Qstar)`, with `E = ε` the largest escape of a group of challenges (its
maximum over transitions) and the hash terms proved. The groups, numerators over `|EF|` and times
the list's size `L`:

| Group | Here | The document |
| --- | --- | --- |
| LogUp's `gamma`, then `beta` | `5 * 2^30` (`hε₁`): the bus has at most `2^30` cells, counted for `gamma` and for each of `beta`'s four coordinates | `4(N - 1) + 4N`: the rational identity and the zero denominators, `N` the stack's length |
| a group of LogUp's GKR | `6 (3 + 145)`, masked `6 (32 + 145)` (`hε₂`), one bound for all its groups | 10, `3(n - 5)` and `3 sum(5..n-1)`, summed over the rounds |
| `alpha` | 145, the constraints (`hε₃`) | 1023, a ceiling |
| a round of the AIR's sumcheck | 11 (`hε₄`) | `11n`, summed over the rounds, and `11n` for the random evaluation: here the zero check's point is the GKR's |
| the public input's point, then the opening | `κ + 3`, masked `κ + 57` (`hε₅`) | 3; the opening's events and the batching of its statements are in `κ`: not hidden, `κ` is the first list times the values batched (`whirSound`) and the opening's later groups are `Params`' conditions; hidden, `κ` is the first list times the values (`zkWhirSound`) and the later groups are `ZkParams`' conditions |

Where the document sums the rounds of a part, here each round is a group and the bound is the
largest, round by round, as `Qstar * E` asks. The document has no table of the masked proof. At
`ε = 2^-90` the hypotheses ask `L ≤ 2^32.6` (`hε₁`; the others `L ≤ 2^54` at least) and
`κ ≤ 2^-90 - 57 L / |EF|`; the hash terms are about `N^2 / 2^242.8`, below `N / 2^90` up to
`N = 2^152`.

`piop_sound_stacked` is about the proof that is not masked. Its hypotheses are that `verifyLogup`
returns, the checks of the AIR's sumcheck as functions (`sumcheckClaim`, `airInitialSum`,
`airFinalValue`), which `verifyExecutionM` makes inline, sizes the verifier checks, and that
every statement of `globalStatements` holds of the polynomial, which is what the opening is to
give. `Statement.Holds` is the meaning the weights of `roundWeights` have, for a selector
within the polynomial (`holdsW_iff`).

`piop_sound_stacked_zk` is the masked proof's version. A masked proof has forms over committed
pads where the plain one has values, and its checks are forms that must vanish on the pads. The
theorem is about any values `pad` of the pads on which the checks hold, and its conclusion is
about the witness the polynomial holds, as the plain one's is: the pads are not part of what is
extracted. Its hypotheses are that `verifyLogupZk` returns, that the checks it left in the ledger
hold on `pad`, the two checks of the AIR's masked sumcheck and line as equations on `pad`
(`verifyExecutionM` adds them to the ledger inline; `retZ_zkSumcheck` and `retZ_line` say in what
form), sizes, that LogUp has at least 5 variables (the masked GKR opens a top layer of 32
fractions), and that every statement holds of the polynomial once each form is replaced by its
value on `pad`. `finish_sound` gives all the ledger's checks from the one claim `finish` leaves,
`eta` not being bad. That the opening gives that claim and the statements (each corrected by its
one pad, as `statementCorrections` says) is what is to be assumed of the hiding WHIR; it is not
stated yet.

`verifier_valid` is the plain proof's chain as one statement: the statement's `verifier` returns
`true` in a mode without `zkPiop`; then the opening's verifier returned on the statements of
`globalStatements`, and for every polynomial over the base field (`IsBase`) of which they hold
(`Statement.Holds`) and for which no challenge of the run is bad (`Good`: the sets of the table
below, and a coordinate of the public input's point, one bad value each), the well-formed
program has a valid execution on the public input. What is left between it and
`KnowledgeSoundness` is the opening (that an accepted opening binds such a polynomial, to be
assumed of WHIR, with the meaning of its weights) and Fiat-Shamir (that the sponge's challenges
are bad but with small probability, and that the GKR's transcript, which is under an existential
here, is the one read).

`verifier_valid_zk` is the masked proof's: in a mode with `zkPiop`, the hiding opening's verifier
returned on the statements' constants and a `PadClaim` whose covector and target are `finish`'s
(`finishOut`) and whose corrections are `statementCorrections`'; and for all pads `pad` (zero
past those the ledger counts) and every polynomial over the base field such that the claim on
the pads holds (`padDot`), the statements hold read through the pads (`stmtSem`), `eta` is not
bad for the ledger's checks and no challenge is bad (`GoodZk`), the program has a valid
execution. What is to be assumed of the hiding WHIR is that an accepted opening binds such pads
and such a polynomial: a pad being the extension at `zeta` of its cells of the polynomial, as
`PadClaim` says.

`stacked_valid` takes what `piop_sound_stacked` and `piop_sound_stacked_zk` conclude, every
constraint vanishing on every row and the bus balanced, and what `statements_sound` gives of the
execution table's program counter, and gives `ValidExecution`. Its other hypotheses:

- the polynomial is over the base field (`IsBase`). The opening is to give it: the codeword's
  leaves are of the base field. It is not stated of the opening yet.
- the memory's first cells are the public input. The verifier checks their extension at a drawn
  point, which gives the cells but for a bad coordinate of the point (`run_valid`).
- the program is well formed (`Program.WellFormed`): a Poseidon call's hard-coded offset is below
  `2^26` and an extension operation's size below `2^24`. The Rust reduces a call's domain
  separator modulo `p`, and all buses share one fingerprint, so a call whose separator is 1 or 2,
  or another precompile's, would be answered by the memory, the bytecode or that precompile's
  table; the VM does not run such an instruction. `ZkStatement/Soundness.lean` states soundness
  of well-formed programs, and the Rust's encoder refuses any other.
- sizes the verifier checks: the memory's logarithm between 16 and 26, the tables' heights at
  most 26, 22 and 22 and at most the memory's, the bytecode a power of two.

The bad challenges of the masked proof, each in a set fixed by what precedes it:

| Challenge | Bad values, at most | |
| --- | --- | --- |
| a round of a masked sumcheck | the summand's degree: 3 in a GKR layer, the tables' degree plus one in the AIR | `card_sumcheckBad_le` |
| a GKR layer's `alpha`, its line's challenge, its `beta` | 1, 2, 1 | `card_affineBad_le`, `card_layerLineBad_le`, `card_gkrBetaBad_le` |
| the top layer: a coordinate of its point, its line's challenge | 1, 32 | `card_bindFirstBad_le`, `card_topLineBad_le` |
| the AIR's line's challenge, its `alpha` | the tables' degree, the number of constraints less one | `card_airLineBad_le`, `card_coeffsBad_le` |
| a coordinate of LogUp's point, for a constraint | 1 | `card_drawBad_le` |
| `gamma`, a coordinate of the tuple challenge | the number of fractions less one | `card_busGammaBad_le`, `card_busBetaBad_le` |
| `eta` of `finish` | the number of checks less one | `card_coeffsBad_le` |

The plain proof's are these without the lines and `eta`, and with a condition that no
denominator is zero in place of the numerator's check. That the masks hide the witness (zero
knowledge) is not in scope.

The terminal proof's form (a Keccak transcript, grouped LogUp, three commitments opened together,
a public memory region) is not in the statement yet. Its verifier is written in
`ZkLeanVM/Terminal/` and accepts the Rust's proofs (`./check-all.sh vectors`): two small ones,
and a terminal node's over the chains of two step programs, whose input is compared with
`Chain.NodeInput`. The Solidity verifier (`verifier/`) is run on that node's proof too
(`terminal/src/lean_vector.rs` writes the one proof for both, `verifier/test/LeanVector.t.sol`):
the two accept the same proof, which is a test and proves nothing of the Solidity; and the
contracts' compiled Yul, run by a model of it in Lean, accepts that proof too (`./check-all.sh evm`,
the row of `Evm/Yul.lean` above). It is sound in the random-oracle model (`terminal_sound`,
`terminal_sound_fixed`). The rows of `Terminal/` and `Chain/` above list the hypotheses.

## From the terminal node to two execution trees

`NodeEvidence C e st` says that the same execution is valid, both its table claims
are true, and `Chained C e st` holds. The last clause is conditional. `Covered C st`
also requires an ideal family **containing that execution**.
`Chain.pr_not_derived` charges a separate term for evidence without coverage.

The terminal theorem retains a `NodeWitness` for the submitted input `b`.
It includes `NodeEvidence` for `b.publicInput`, the two claims used in
`b.fixed.statements` and equality of the memory cells with `b.region`.
For the compiled node, `Node.Witness.claims_eq` identifies the claims for
any presentation of that input. `Node.Witness.read_region` proves that
the VM can read exactly the submitted 256 cells at address 4096.

### The compiled programs with fixed Poseidon

`ZkGuest/Records.lean` identifies the records and reader outputs by their
addresses in the caller. The step loop follows the next frame pointer and
visits only the children counted by the step. The proofs of the four
`main` functions establish these addresses. `programs.Reads` and
`programs.ReadsLeaf` require the corresponding role and record.
`ProofSite` fixes the caller, reader entry point, frame, mode and arguments.
The node keeps two frame pointers and the lift keeps one. `Step.calls`
pairs each child and returned claim with the pointer from that loop iteration.
`ReductionSite.computed` fixes the state address and initial capacity of
each reduction. A readable window or a possible suffix of an execution
alone is insufficient.

The four `*_reader` proofs follow the compiled calls through their returns.
`Reader.Started` keeps the frame that supplies both the returned claim and
the header. The Poseidon instructions require the input cells of each
chunk to be in memory. `Reader.Header.read_slice` combines those checks
into a single VM read of the proof prefix.

| Proof being read | Reader | Header fields before padding | First commitment | Cells consumed |
| --- | --- | --- | --- | --- |
| Lift | Node | 4, 19, 18, 17, 14 | Root and one padded evaluation | 24 |
| Step | Lift or step | 1, 20, 19, 18, 15 | Root alone | 16 |

For the same initial capacity and public input, `Reader.Read.verifier`
matches the two mode observations where present, the public input and
the five dimensions padded to eight cells. `Reader.Read.first_commit`
checks that the verifier program for the selected row reaches the first
commitment on these dimensions and a bytecode of length `2^21`.
`Reader.Header.verifier` uses the verifier's `WhirCommitment.parse`.
`verified_prefix` combines these checks for any call in `programs.Verified`.
For every suffix of the proof, the root, any evaluation point and
answer, sponge and next read position agree with the guest's frame.

`Reader.continuation` decomposes the statement's `verifyExecutionM` at
the dimensions and the first commitment. If the capacity supplied by
the caller is the one computed from the program and its profile,
`Reader.Header.resume` lets the verifier resume at that commitment
and sponge state. Running the continuation gives the same result as
starting verification from the beginning, including on a rejected suffix.

`Reader.capacityFor_eq` reduces the capacity condition to a computation
independent of the proof. Each instruction yields two sponge chunks
(`Reader.codeChunks_eq`). `Reader.CapacitiesMatch` groups the three
equalities for a lift and two steps. `verified_resume` takes their
instance for these programs, `ZkGuest.CapacitiesMatch`, as an explicit
hypothesis. `./check-all.sh guest` runs `cli/CapacityCheck.lean` against
the compiled node's constants. This test supplies no kernel proof or axiom.

The node passes the fixed lift capacity. For a masked read, the caller
still has to pass the capacity of the selected child. That depends on the
records of the execution.

`verified_logup` takes the same three equalities. It advances the
comparison to the entry of LogUp. The masked reader draws three pad
challenges from two rates. Both readers draw gamma from one rate and
four beta coordinates from three rates. `ProofSite.zeros` checks all
eight zero cells used for duplexing. `Reader.Draws.run` matches these
draws, the updated sponge and its freshness flag. No transcript cell
or opening is consumed during this interval.

`Reader.Header.at_logup` proves the equality of the two runs for
every completion of the frame's 16- or 24-cell prefix.
`Reader.AtLogUp.stalled_iff` proves that a stall at this state is
equivalent to the absence of an accepting proof extending the prefix.

For a true unmasked claim, `Reader.Started.buses` continues to the first
bus read. The prefix now contains 6,608 cells. The commitment uses 24,
the 32 initial numerators and denominators use 320, and the 18 GKR
layers use 6,264. `Reader.prefix_slice` derives the bounds of the entire
slice from the header, the next receipt and the VM memory limit.
`Reader.plain_quotient` checks the sum is zero and identifies the point,
numerator and denominator handed to the bus checks. The verifier resumes
at the same position and sponge state for every suffix and every choice
of auxiliary openings.

`Reader.returned` identifies the 21 coordinates of the claim in the
caller with the last 17 coordinates of the GKR point followed by the
four beta coordinates. Given the truth of that claim, `Reader.code_binding`
recovers the bytecode fingerprint in `logupClaims` at that point. The
remaining bus checks, AIR and opening have yet to be matched to the VM.

For a masked proof, `ProofSite.at_line` matches the first line opening
through offset 496. Starting at 16, both readers absorb 32 extension
coefficients, draw the scalar from the resulting rate and absorb 64
extension values. Both reads are bounds checked. This identifies the
values used to construct the affine forms. The subsequent masked
sumchecks, pad constraints and opening are still outstanding.

`ExecutionTree N b` requires a single terminal witness for that input
and table size, two matching lift executions, and finite trees of valid step
executions following the recorded children. All intermediate claims must
be true. `ExecutionTree.derived` recovers both rule derivations.

`ZkGuest.Node.fixed_bound` works in the original terminal random-oracle
experiment, with the fixed guest permutation. For an accepted input of
the required node form it bounds a **joint** probability.

```text
Pr[accepted and no ExecutionTree]
  ≤ nodeError(N, 17, 8, Q) + Pr[accepted and Obstructed]
```

`Obstructed` requires a terminal witness and an obstruction for **every**
witness matching that input. Starting at each such execution, follow verified
calls with true claims to possible valid executions on their public inputs.
`Recursion.tree_or_obstruction` proves the following alternatives suffice
to cover all failures of extraction.

* A reader leaves a true claim, yet its input has no valid child execution.
* A reduction hides a false input at an exceptional challenge.
* Two different step records or two different lift records have the same digest.
* A nonempty sequence of child steps returns to the same complete record.
  An infinite sequence repeats an eight-field public input, so it yields
  either a collision or such a cycle.

These are mathematical witnesses. The proof gives no efficient way to
find one. With `N = 23` and
`Q = 2^40`, including fixed-tree hashing, `nodeError_40` places the
terminal term alone strictly between `2^(-62)` and `2^(-61)`.
`Node.fixed_40` specializes the joint bound to this profile, retaining
the probability of acceptance with an obstruction.
The budget counts input bytes plus one per hash. For `nodeTable 6 23`,
`setupCost_node` reserves 3,288,334,270 for the fixed tree.
`setup_budget` shows that a proposal costing at most 1,096,223,293,506
for each possible root then fits in the total budget of `2^40`.

### Why the original δ can charge successful extractions

`ZkGuest/Delta.lean` names the joint probability above `Node.delta`.
An alternative execution on a digest is reachable even when the
prover has never looked for it. Consequently a small bound on δ would
also have to rule out many successes of the sample programs.

* `Fixture.Base.leaf` runs the 214 instructions of each sample step's
  zero-child path on a constructed memory. Every record with a
  21-coordinate point, a value, an eight-cell capacity and an eight-cell
  statement has a valid execution on its own digest.
* `Fixture.unique_of_clear` shows why this matters. For an unobstructed
  witness each of the two step records requested by its lifts must be
  the **only** sized record hashing to that digest. The programs have
  different capacities, so each such public input needs two distinct
  digests, neither available to any other input.
* `Fixture.majority` proves that **more than half** of the `P^8` public
  inputs force every matching witness to be obstructed. This holds
  across all terminal inputs and sizes. For each such statement `s`,
  `Fixture.point_delta_40` gives
  `δ > Pr[accepted and publicInput = s] - 2^(-61)` for the vector profile.
  `Fixture.completeness_barrier` thus rules out a uniformly small δ
  **if** every statement admits a prover with high acceptance within
  budget. It does not establish completeness, estimate any concrete
  prover's acceptance, or exhibit an attack.

`Fixture.delta_split` proves an exact identity on the same terminal coins.

```text
δ = Pr[accepted and a matching witness exists and no ExecutionTree]
  + Pr[accepted and Obstructed and an ExecutionTree exists].
```

The first summand is `Fixture.extractionError`. `ZkGuest/Selection.lean`
prefers a matching lift and closes each sample step with a real
zero-child execution. These two sample-specific arguments do not apply
to an arbitrary application.

### Bounds on the original terminal coins

A bounded log can display a fault. `ZkGuest/Calls.lean` needs 17
permutation calls for a record and at most 99 for a reduction. The
sample's selected check uses at most 396 calls when both required
lifts are valid. A successful standalone lift proof can be displayed
in at most 279,249 calls (`Recursion.lift_size`). A masked step uses at
most 343,179 (`Recursion.step_size`). `Fs.verifier_size_for` charges the
bytecode's actual 2^18 chunks. The WHIR count pays for the final
polynomial at its dimension after folding and charges the commitment
parse and opening together once. `Fixed.verifier_run`
proves existence of a run with the fixed permutation. This is a support
statement with no lower bound on its probability.

`Recursion.Obstruction.isolate` reduces the original event to a
bounded fault or a true lift request with neither a valid execution nor
an accepting verifier proof. With the one unmasked capacity equality,
`Node.unresolved_suffix` ties this last case to the actual frame. Every
completion fails both at the 24-cell cut after the draws and at the
6,608-cell cut before the bus checks. The other two capacity equalities
remain explicit in `verified_resume`.

`Node.delta_le` and `Fixture.extraction_le` give bounds of the form

```text
error ≤ ideal cost(q) + drift of the selected log
                      + Pr[accepted with a witness and all witnesses missing a lift].
```

Here `q` bounds the distinct permutation calls displayed, independently
of the terminal budget `Q`. It does not account for the work of finding
the evidence. `Trace.excess` sums positive differences in expected
potential between the actual next edge and a fresh output at the same
prefix and input. It averages over the terminal coins at each index
before taking the positive part. Both the fixed permutation and any
selection after seeing the outcome can contribute. The log existence
lemmas give **no** small bound on this term.

For the vector profile with `Q = 2^40`, the following are **conditional**
bounds. The residual in each row is the corresponding drift plus the
missing-lift probability. The last column bounds the joint probability of
acceptance without a tree, including the terminal cost.

| Theorem | Display limit | Required residual | Joint bound |
| --- | ---: | ---: | ---: |
| `Node.delta_40` | 2^40 | ≤ 2^(-60) | < 2^(-58) |
| `Node.delta_36` | 2^36 | ≤ 2^(-64) | < 2^(-61) |
| `Node.delta_compact` | 279,249 | ≤ 2^(-63) | < 2^(-61) |
| `Fixture.tree_40` | 279,249 | ≤ 2^(-63) | < 2^(-61) |

The original event tests reductions against all four tables at all four
initial states. Its 16 keys and cycle test give an ideal cost below
`2^(-81)` at the compact limit. The selected sample uses four intended
keys and no cycle test. Its ideal cost is also below `2^(-81)`.
`Fixture.success_40` shows that for the original event the drift alone
can be forced large by successful trees on the inputs of the counting
argument. None of these numerical costs alone is a security level for a
fixed implementation.

### Selecting executions for arbitrary rules

`Protocol.Selection.derived` in `Chain/Selection.lean` works for both
rules of any `Programs.Spec` with the actual table truth predicate and
21-variable steps. A selected family contains a matching terminal node
and closes under its true reader calls. Disagreements must exhibit the
two hashes, invalid reads must supply verifier evidence and relevant
reductions must be logged. No height bound is assumed.

`Reduction.Key.Checked.rank_lt` orders carried claims by the first
occurrence of the first coordinate in the permutation inputs. On an
ordered log the rank strictly decreases toward a child. The extra
timing cost for forward and inverse queries together is
`q^2 P^11 / (P^16 - q)`, below `2^(-74)` at `q = 2^40`.
`Recursion.descent` and `Protocol.order_witness` reduce a repeated
coordinate on an arbitrarily long path to a violation on at most three
edges from a shortest supporting log.

`Protocol.pr_breach_average` in `Chain/Average.lean` gives another way
to evaluate the concrete error. Add the two reader potentials, the
potentials for the intended reduction keys and the timing indicator,
then cap the score at one. Every breach has score one. Choose a uniform
index independently of the terminal coins (`Trace.average_coin`).
Let β be the expected score after the actual next call minus its
expected score with a fresh unused output on the same prefix and input.
Positions past the end contribute zero. For a log of length at most
`q < P^16` the probability of a breach is at most
`recursionError(q) + q · β`. This comparison allows cancellation across
indices. The score is a mathematical function without an efficiency
guarantee. Selecting a log after seeing the outcome can make β large.

`Protocol.pr_breach_on` sharpens the ideal term to
`Pr[active] · recursionError(q)` if the log is empty outside an event
`active`. The average β still includes the inactive outcomes. When
every active log shows a breach and the ideal cost is at most `r < 1`,
this gives `Pr[active] ≤ q · β / (1 - r)`. In particular, recording
only failures forces the mean gap to account for almost their entire
probability after multiplication by q.

`Trace.difference_zero` and `Trace.joint_zero` in `Chain/Online.lean`
prove the reference value β = 0 for the complete log of an adaptive
forward-only game against the lazily sampled permutation. This holds
at each index for any score, even with repeated calls, early stopping
and a terminal prover chosen using the log. Inverse calls can specify
the output and need the separate two-direction argument in
`Protocol.pr_breach`. Neither result bounds β on fixed, selected logs.

`Protocol.Breach.of_sublist` lets one charge the comparison to a
longer trace. A failed verification, reduction or hash check on a
subsequence remains a failure on the full log. So does an order
violation if the subsequence preserves chronology. In the ideal game
`Protocol.pr_sublist` permits choosing the evidence after all the calls
without a union bound over subsequences. The game pays for every call.

`Node.delta_recorded` applies this to the original fixed-permutation
event. For a full log of at most `2^36` edges, it suffices to bound β
on that log by `2^(-101)` and the probability of a missing lift or
failure to find the displayed evidence in order by `2^(-65)`. The
result includes the terminal term at `Q = 2^40` and is below `2^(-61)`.
Neither the existence of a short display nor the Keccak budget
guarantees these hypotheses. Calls from alternative executions may
be absent from the prover's log.

`Protocol.pr_selection_36` gives a joint bound below `2^(-61)` for
acceptance without both derivations when the terminal bound above
holds, the log has at most `2^36` edges, both layer errors are at most
`2^(-100)` and there are at most 16 keys. Its remaining hypothesis
bounds the drift plus the accepted mass with a witness but no selection
on that log by `2^(-64)`. The meaning of a rule derivation must still
be proved for each application.

### What the permutation experiment proves

The permutation experiment in `Chain/Probability.lean` samples a log first.
The terminal prover can depend on the entire result, including the log.
For a fixed protocol and at most `q` permutation queries in either direction,
`Protocol.pr_not_derived` proves

```text
Pr[accepted and at least one derivation fails]
  ≤ terminalError + logError(q) + Pr[accepted and Missing]
logError(q) = q · (fsDelta(εlift, q) + fsDelta(εstep, q)
                   + numberOfKeys · fsDelta(3 / |EF|, q)).
```

Here `Missing` means the log is good and evidence exists, but no such execution
has a replay of the required calls. A replay supplies `Programs.Spec` for the
relations restricted by `Protocol.observed`. This lets the witnesses select the
calls and hash domains they use. It avoids requiring a hash of every readable
memory window or a query for every possible suffix of a run.

* `Chain/Layer.lean` extracts each child from a strictly earlier log.
  `Chain/Composition.lean` ranks an execution by its shortest visited log.
* `Chain/Binding.lean` proves injectivity on logged records. `Chain/Log.lean`
  transports the bound through a change of capacity, including inverse queries.
* `Chain/Reduction.lean` and `Chain/Transcript.lean` handle batches of at most
  four claims. Reversing the summand aligns the order of the challenges with
  the guest. The last check is a product equality, including when the weight is zero.
* `ZkGuest/ClaimReduction.lean` connects both compiled reductions to that
  check. The count, incremented capacity, padded claims, two dot products and
  output point come from the instructions.
* `ZkGuest.reduction_bad` works directly on the fixed guest's memory. If a
  false claim is reduced to a true one, the batching draw hits one of at
  most three roots or an actual sumcheck draw hits one of at most two roots
  for that round. This identifies an event. Its probability depends on the
  distribution of the draws.

For the compiled programs, `Recursion.LoggedCalls.tree` extracts an
`ExecutionTree` on a good log. Four reduction keys suffice. The node
supplies the lift and pair keys, and each step's capacity is inherited
through its lift and descendants. `LoggedCalls` still requires matching
verifier transcripts and commitments at each visited log cut, the
seventeen logged calls of each record, and the logged seed and sumcheck
calls of each reduction. A proof reader returning to its caller does
not establish this correspondence.

### Fixed guest hashes and a separate random permutation

Even one replay requires a logged leaf with the digest a fixed function assigns
to its record. `Chain/Fixed.lean` bounds the probability of such a match even
when the record is chosen after seeing the log. `Protocol.fixed_replay_40`
gives `Pr[Replayed] < 2^(-163)` for at most `2^40` permutation calls.
Thus this experiment cannot justify discarding the missing-replay term.

For example, `Protocol.missing_40` gives
`Pr[accepted and Missing] > Pr[accepted] - 2^(-58)` assuming the terminal
error is at most `nodeError 23 17 8 (2^40)`, at most `2^40` permutation calls,
layer errors at most `2^(-100)` and `2^(-99)`, and at most 16 fixed keys.
The terminal cost includes building the fixed tree. For the compiled
programs `ZkGuest.Node.recursion_bounds` gives the upper bound for failure
of `ExecutionTree` with `Recursion.Missing` defined using `LoggedCalls`
on witnesses for the submitted input.
`Node.replay_40` proves both numerical replay bounds with the four keys.
`ZkGuest/Parameters.lean` checks the 24-variable lift row and 25-variable
masked step row of the vectors. `liftLayer` and `stepLayer` each have
`ε = 2^(-100)`. These tables reject every other row. This is a parameter
in the per-round bound, before charging for queries.
`Node.checked_replay_40` uses those rows and the terminal profile of the
vectors. It proves the same upper bound on a match and
`Pr[accepted and both sample statements derivable and Missing] >
Pr[accepted] - 5 / 2^61`. This is a joint event in the separate
permutation experiment.
These results limit this particular replay argument. They give no lower
bound on the probability of a false statement or of `Obstructed`.

### Scope of the sample rules

For the two test programs, `ZkGuest.Fixture.derivable_iff` characterizes
derivability exactly as having eight field elements. A childless call can
return any such statement. `Fixture.pr_not_derived` proves the probability
of acceptance without both derivations is zero for these rules, using only
the verifier's length check. The conclusion carries no application semantics.
The validity of the node and the truth of its claims still require the
terminal soundness theorem.

## Checking the development

The WHIR parameters (queries, out-of-domain samples, grinding bits, mask spot checks) are a table
the verifier is given; the Rust derives them in floating point. The vectors come with the table
the Rust derived.

```sh
./check-all.sh lean      # no sorry or axiom, the statement imports only itself, everything builds
./check-all.sh vectors   # the Lean against the Rust's executions and proofs (needs cargo, forge)
./check-all.sh guest     # the compiled guest programs, execution proofs and three capacity checks
./check-all.sh evm       # the compiled contracts, run by the model of Yul (needs forge)
```

Lean is `leanprover/lean4:v4.36.0` (`lean-toolchain`).
