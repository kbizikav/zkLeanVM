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
| `Guest/Logic.lean`, `Guest/Attr.lean` | **what a valid execution's run asks of the memory, read from the bytecode** (`Sem`, `sem_of_after`): the memory is never written, so each instruction a run to the end passes asks a fact of it (`Holds`, `step_eq_some`); `Sem` follows the code through jumps to a constant and stops at a call or a return with the steps left (`After`), which a function's contract and an induction on a loop's rounds read; `sem_simp` unfolds it by the simp set `guest_code` |
| `Guest/Tiny/` | a small compiled program read this way (`Tiny.sound`: a valid execution has an array of four cells whose sum is ten, none of them five): a call, a return, a loop as a function calling itself, a test for zero by a hinted inverse, a panic. `Code.lean` is written by `tools/gen_program.py` from what the Rust test `dump_program_for_lean` writes of a compiled program |
| `Terminal/` | **the verifier of a proof in the terminal form** (`verifyTerminal`), and the soundness of its one sumcheck: Keccak-256 (`Keccak.lean`), the transcript as a chain of hashes and the Merkle trees of 240-bit digests (`Transcript.lean`), the opening of several commitments by one WHIR (`Whir.lean`: `verifyWhirMany`), and grouped LogUp over the memory, the bytecode and the tables with the public region and the fixed commitment (`Grouped.lean`). `cli/TerminalCheck.lean` runs it on the proofs the Rust test `dump_grouped_vectors_for_lean` writes: accepted, and rejected with an element changed. **`grouped_sound`** (`Piop.lean`): if the sumcheck passes on a claim of zero, the evaluations read are the witness's and no challenge is bad (a sumcheck challenge, the balance's weight: 1 value, `weightBad`; the batching challenge: `coeffsBad`; a coordinate of the zero-check's point), then at every row of every section the table's own constraints hold, no fraction's denominator is zero, and all the fractions add up to zero. From `finalEvaluation_eq` (`Summand.lean`: the summand is two of the AIR's, a section's constraints and its balance each a table), `consTable_airDeg`, `tables_deg` (`Degree.lean`: degree at most 10, each table's precompile bus of degree at most 2) and `group_sound` (`Fractions.lean`: a group's helper is the inverse of its fractions' common denominator). **`grouped_balanced`**, **`grouped_air`** (`Witness.lean`): with the witness the sections read from the three polynomials (`groupedWitness`: the execution's, laid out as the plain proof's stacked polynomial, the fixed one's program and the helpers), these fractions are, in another order, those of the plain proof's bus (`grouped_cells`, from `memory_fractions`, `bytecode_fractions`, `table_fractions` in `Cells.lean` and `layout_core`), so the bus is balanced and the tables' constraints hold: the two hypotheses of `stacked_valid`. **`terminal_valid_for`** (`Sound.lean`): if the sumcheck's checks pass, the statements of the opening (`groupedStatements`) are true of three polynomials, the execution's over the base field, and no challenge is bad (`GoodT`: the above, `gamma` and `beta` for the bus, a coordinate of the public input's point or of the region's), then the program the fixed polynomial holds at its offset has a valid execution on the public input, with the region's values in its memory. From `grouped_trueAt` (`Statements.lean`: the statements give the sections' evaluations), `program_slices` and `region_cells`. **`terminal_valid`**: if `verifyTerminal` accepts, whatever the hash, then the opening's verifier (`verifyWhirMany`) returned on these statements, on the roots the proof gives for the execution and the helpers and on the fixed root, and the above holds of the values the run read and drew (`Run.lean`: `ret_sumcheck`, `ret_mapM`, the lengths of what is read and drawn). The opening's first batch, the transcript apart (`Batch.lean`): a polynomial that fails a statement of its group fails the group's combination outside fewer values of `γ` than the group has values (`gamma_step`); a wrong row of sums stays wrong on the polynomials' combination outside fewer values of `λ` than there are polynomials (`lambda_step`); then the claim the verifier computes is not what the combination gives the weights it computes, outside fewer values of `θ` than out-of-domain answers and groups (`batch_theta`); and **`batch_johnson`**, from ArkLib's exact agreement on curves and its transfer to interleaved codes: outside `2ℓ` times the Johnson count of values of `λ`, every polynomial close to `ℓ + 1` trees' leaves combined with the powers of `λ` is the combination of polynomials each close to its tree. The Fiat–Shamir engine over the Keccak chain, in the random-oracle model (`Rom.lean`: a fresh string is answered by 32 uniform bytes, a log's size counts the bytes hashed; `pr_le_of_hpotential`, `pr_two_phase_h`): the verifier as a tree of the transcript's operations and its reading as a public-coin protocol (`Prog.lean`: `KP`, `kesc`, `KDoomed`); the encodings' injectivity (`Bytes.lean`); a log without accident and the trees in it (`Trees.lean`: `NoAcc`, `Opens`, `opens_unique`, `wordIn_cons`), an accident's probability at most four times the log's size over `256^30` (`Accident.lean`: `ex_not_fresh`); the program read against the bytes one hash holds (`Feed.lean`), the runs in the log (`Role.lean`: `KFamily`, `KRole`, `krole_unique`, `krole_cons`), and the potential (`Potential.lean`): **`kfs_bound`**, a game ends in a log of size at most `N` in which a session's run accepts on a bad history with probability at most `N (ε + 4N/256^30)`, and **`kfs_bound_two`**, the verifier after the adversary, with `T/256^30` more for the proof's `T` roots. Not yet: the terminal verifier as such a program and the family's doom (round by round, with the rest of the openings': that `verifyWhirMany` returning binds three polynomials), and the experiment |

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
`ZkLeanVM/Terminal/` and accepts the Rust's proofs (`./check-all.sh vectors`); of it only the
argument's soundness is proved, of the verifier's code (`terminal_valid`: accepted, polynomials
the opening's statements hold of, no bad challenge, so a valid execution with the region in its
memory): not yet the transcript's soundness nor the openings'.

The WHIR parameters (queries, out-of-domain samples, grinding bits, mask spot checks) are a table
the verifier is given; the Rust derives them in floating point. The vectors come with the table
the Rust derived.

```sh
./check-all.sh lean      # no sorry or axiom, the statement imports only itself, everything builds
./check-all.sh vectors   # the Lean against the Rust's executions and proofs (needs cargo)
```

Lean is `leanprover/lean4:v4.36.0` (`lean-toolchain`).
