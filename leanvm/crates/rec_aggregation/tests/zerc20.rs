// zERC20 (zkdsl_implem/zerc20.py). Transfers with any number of inputs and outputs: three
// deposits, a transfer that spends them in two steps and makes three notes, a transfer that
// spends those three in two steps, withdraws and keeps change, and one that withdraws the
// change. Then the history of the chain, link by link as the contract hashes it (SHA-256), an
// exit that hands the two withdrawals to the contract, and its lift. Along the way, steps the
// rules must refuse.
// The environment sets SHAPE (log memory, then the table log heights, default "20,19,18,15").
//   cargo test --release -p rec_aggregation --test zerc20 -- --nocapture
use backend::PrimeCharacteristicRing;
use lean_prover::WhirExecutionProfile;
use lean_vm::F;
use rec_aggregation::zerc20::*;
use rec_aggregation::{
    RecursiveChildShape, RecursiveVerifierOptions, StepProgram, StepProof, verify_lifted_execution_proof_with_profiles,
};

fn digest(seed: usize) -> Digest {
    std::array::from_fn(|i| F::from_usize(1000 * seed + i))
}

/// A nullifier as the chain holds it (there, the hash of a key), and as proofs do.
fn key(seed: usize) -> Bytes32 {
    std::array::from_fn(|i| (seed + 7 * i) as u8)
}

fn held(seed: usize) -> Digest {
    nullifier(&key(seed))
}

fn deposit(seed: usize) -> Event {
    Event::Deposit {
        value: 1,
        commitment: digest(seed),
    }
}

#[test]
fn transfers_spend_and_make_any_number_of_notes() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            // prover/profiles/upstream_100_zk.json, "direct"
            let profile = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 22,
                first_folding_factor: 6,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 2,
                max_num_variables_to_send_coeffs: 5,
                log_inv_rate: 1,
                zk_whir: true,
                zk_piop: true,
            };
            let options = RecursiveVerifierOptions {
                horner_evaluation: true,
                fft_poseidon_mds: true,
                extension_subtractions: true,
            };
            let shape = std::env::var("SHAPE").unwrap_or_else(|_| "20,19,18,15".into());
            let shape: Vec<usize> = shape.split(',').map(|part| part.parse().unwrap()).collect();
            let shape = RecursiveChildShape {
                log_memory: shape[0],
                table_log_heights: shape[1..].try_into().unwrap(),
            };
            let program = StepProgram::compile(profile, options, shape, 2, "zerc20", &CONSTANTS);
            println!(
                "step program: bytecode {} (2^{})",
                program.bytecode.unpadded_size(),
                program.bytecode.log_size()
            );
            let mut history = History::default();
            let timed = |what: &str, step: &Step<'_>| {
                let start = std::time::Instant::now();
                let spending = prove_step(&program, step).unwrap_or_else(|error| panic!("{what}: {error:?}"));
                let cycles = spending
                    .proof
                    .proof
                    .metadata
                    .as_ref()
                    .map_or(0, |metadata| metadata.cycles);
                println!("{what}: {cycles} cycles, {:.1} s", start.elapsed().as_secs_f64());
                spending
            };

            // Alice deposits three notes.
            let alice: Vec<Spent> = [5, 7, 100]
                .into_iter()
                .enumerate()
                .map(|(i, value)| {
                    let (secret, nullifier, salt) = (digest(10 + i), held(20 + i), digest(30 + i));
                    let note = Note {
                        to: address(&secret, &nullifier),
                        value,
                        salt,
                    };
                    let index = history.push(note.deposit());
                    (secret, nullifier, value, salt, index)
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|(secret, nullifier, value, salt, index)| Spent {
                    secret,
                    nullifier,
                    value,
                    salt,
                    event: history.event(index),
                    made_by: None,
                })
                .collect();

            // She sends them to Bob as three notes, in two steps.
            let bob: Vec<_> = (0..3).map(|i| (digest(40 + i), held(50 + i), digest(60 + i))).collect();
            let values = [10, 2, 100];
            let outputs: Vec<Note> = bob
                .iter()
                .zip(values)
                .map(|((secret, nullifier, salt), value)| Note {
                    to: address(secret, nullifier),
                    value,
                    salt: *salt,
                })
                .collect();
            let root = history.root();
            let first = timed(
                "2 deposits",
                &Step {
                    root,
                    previous: None,
                    inputs: &alice[..2],
                    last: None,
                },
            );
            let sent = timed(
                "previous step + 1 deposit, 3 outputs",
                &Step {
                    root,
                    previous: Some(&first),
                    inputs: &alice[2..],
                    last: Some((&outputs, 0)),
                },
            );
            // What Bob checks, with the transaction and the chain's root in hand.
            let nullifiers = chain_nullifiers(digest(0).map(|_| F::ZERO), alice.iter().map(|note| &note.nullifier));
            assert_eq!(sent.nullifiers, nullifiers);
            assert_eq!(
                sent.proof.statement,
                transfer_statement(&root, &nullifiers, &out_root(&outputs), 0)
            );
            program.verify(&sent.proof).unwrap();
            let transfer = history.push(Event::Spend {
                nullifiers: (20..23).map(key).collect(),
                out_root: out_root(&outputs),
            });
            history.push(deposit(99)); // the chain moves on

            // Bob spends the three notes: each needs the proof of Alice's transfer.
            let bob: Vec<Spent> = bob
                .into_iter()
                .zip(values)
                .enumerate()
                .map(|(i, ((secret, nullifier, salt), value))| Spent {
                    secret,
                    nullifier,
                    value,
                    salt,
                    event: history.event(transfer),
                    made_by: Some(MadeBy {
                        proof: sent.proof.clone(),
                        root,
                        nullifiers,
                        withdrawn: 0,
                        output: out_path(&outputs, i),
                        past: history.past(&root).unwrap(),
                    }),
                })
                .collect();
            let root = history.root();
            let change = [Note {
                to: address(&digest(70), &held(72)),
                value: 12,
                salt: digest(71),
            }];
            let first = timed(
                "2 notes of a transfer",
                &Step {
                    root,
                    previous: None,
                    inputs: &bob[..2],
                    last: None,
                },
            );
            let last = Step {
                root,
                previous: Some(&first),
                inputs: &bob[2..],
                last: Some((&change, 100)),
            };
            let withdrawn = timed("previous step + 1 note of a transfer, 1 output, a withdrawal", &last);
            let nullifiers = chain_nullifiers(digest(0).map(|_| F::ZERO), bob.iter().map(|note| &note.nullifier));
            assert_eq!(
                withdrawn.proof.statement,
                transfer_statement(&root, &nullifiers, &out_root(&change), 100)
            );
            program.verify(&withdrawn.proof).unwrap();
            println!(
                "proof: {} KB",
                withdrawn.proof.proof.proof.proof_size_fe() * 31 / 8 / 1024
            );

            // What the rule refuses fails before any proving.
            let refused = |what: &str, step: &Step<'_>| assert!(prove_step(&program, step).is_err(), "{what}");
            let first_transfer = transfer;
            // The change of the withdrawal is a note like any other.
            let transfer = history.push(Event::Spend {
                nullifiers: (50..53).map(key).collect(),
                out_root: out_root(&change),
            });
            let kept = Spent {
                secret: digest(70),
                nullifier: held(72),
                value: 12,
                salt: digest(71),
                event: history.event(transfer),
                made_by: Some(MadeBy {
                    proof: withdrawn.proof.clone(),
                    root,
                    nullifiers,
                    withdrawn: 100,
                    output: out_path(&change, 0),
                    past: history.past(&root).unwrap(),
                }),
            };
            // Notes of two transfers in one step: what an agent paid in notes does to withdraw
            // them in one go.
            let mut other = bob[0].clone();
            other.event = history.event(first_transfer);
            let made_by = other.made_by.as_mut().unwrap();
            made_by.past = history.past(&made_by.root).unwrap();
            timed(
                "2 notes of two transfers, withdrawn",
                &Step {
                    root: history.root(),
                    previous: None,
                    inputs: &[other, kept.clone()],
                    last: Some((&[], 22)),
                },
            );
            let mut lied = kept.clone();
            lied.made_by.as_mut().unwrap().withdrawn = 0;
            let step = Step {
                root: history.root(),
                previous: None,
                inputs: &[kept],
                last: Some((&[], 12)),
            };
            let second = timed("the change of a withdrawal, withdrawn with no output", &step);
            // The two withdrawals as the contract is handed them: each is an event of the chain.
            let second_event = history.push(Event::Spend {
                nullifiers: vec![key(72)],
                out_root: out_root(&[]),
            });
            let withdrawals = [
                Withdrawal {
                    proof: withdrawn.proof.clone(),
                    root,
                    nullifiers,
                    out_root: out_root(&change),
                    withdrawn: 100,
                    index: transfer,
                },
                Withdrawal {
                    proof: second.proof.clone(),
                    root: step.root,
                    nullifiers: second.nullifiers,
                    out_root: out_root(&[]),
                    withdrawn: 12,
                    index: second_event,
                },
            ];
            let (count, links) = (history.count(), history.n_links());
            refused(
                "a transfer that withdrew, as if it had not",
                &Step {
                    inputs: &[lied],
                    ..step
                },
            );
            refused(
                "more out than in",
                &Step {
                    last: Some((&change, 101)),
                    ..last
                },
            );
            let more = [
                change[0].clone(),
                Note {
                    value: u64::MAX,
                    ..change[0].clone()
                },
            ];
            refused(
                "a sum past 2^64",
                &Step {
                    last: Some((&more, 101)),
                    ..last
                },
            );
            let mut theirs = bob[2].clone();
            theirs.secret = digest(1);
            refused(
                "a note of someone else",
                &Step {
                    inputs: &[theirs],
                    ..last
                },
            );
            // A deposit is worth what the chain took, whatever its owner says.
            let mut deposited = alice[0].clone();
            deposited.value += 1;
            refused(
                "a deposit worth more than was deposited",
                &Step {
                    root,
                    previous: None,
                    inputs: &[deposited],
                    last: None,
                },
            );
            let mut richer = bob[2].clone();
            richer.value += 1;
            refused(
                "a note worth more than it is",
                &Step {
                    inputs: &[richer],
                    last: Some((&change, 101)),
                    ..last
                },
            );
            let mut forged = bob[2].clone();
            forged.made_by.as_mut().unwrap().root = digest(2);
            refused(
                "a transfer under a root the chain never had",
                &Step {
                    inputs: &[forged],
                    ..last
                },
            );
            let mut unproved = bob[2].clone();
            unproved.made_by = None;
            refused(
                "a note of a transfer, as if deposited",
                &Step {
                    inputs: &[unproved],
                    ..last
                },
            );
            refused(
                "another root than the previous step's",
                &Step {
                    root: digest(3),
                    ..last
                },
            );
            // A transfer the chain holds, proved under a root it never had: nothing on chain
            // checks a proof, so only this step can refuse the notes it makes.
            let mut fake = History::default();
            let minted = Note {
                to: address(&digest(80), &held(81)),
                value: 1 << 40,
                salt: digest(82),
            };
            let index = fake.push(minted.deposit());
            let input = Spent {
                secret: digest(80),
                nullifier: held(81),
                value: minted.value,
                salt: minted.salt,
                event: fake.event(index),
                made_by: None,
            };
            let loot = [Note {
                to: address(&digest(83), &held(84)),
                value: minted.value,
                salt: digest(85),
            }];
            let fake_root = fake.root();
            let step = Step {
                root: fake_root,
                previous: None,
                inputs: &[input],
                last: Some((&loot, 0)),
            };
            let proved = timed("a transfer under a made-up root", &step);
            program.verify(&proved.proof).unwrap();
            fake.push(deposit(98));
            let transfer = history.push(Event::Spend {
                nullifiers: vec![key(81)],
                out_root: out_root(&loot),
            });
            let stolen = Spent {
                secret: digest(83),
                nullifier: held(84),
                value: minted.value,
                salt: digest(85),
                event: history.event(transfer),
                made_by: Some(MadeBy {
                    proof: proved.proof.clone(),
                    root: fake_root,
                    nullifiers: proved.nullifiers,
                    withdrawn: 0,
                    output: out_path(&loot, 0),
                    past: fake.past(&fake_root).unwrap(),
                }),
            };
            assert!(history.past(&fake_root).is_none());
            let step = Step {
                root: history.root(),
                previous: None,
                inputs: &[stolen],
                last: Some((&loot, 0)),
            };
            refused("a note of a transfer proved under a made-up root", &step);
            // the previous step again, in place of the proof of the transfer
            let mut swapped = bob[2].clone();
            swapped.made_by.as_mut().unwrap().proof = first.proof.clone();
            refused(
                "a child that is not the transfer",
                &Step {
                    inputs: &[swapped],
                    ..last
                },
            );

            // The history of the chain (the root-transition proof): the first step follows two
            // links, each later one the previous step and one link.
            let show = |what: &str, start: std::time::Instant, proof: &StepProof| {
                let cycles = proof.proof.metadata.as_ref().map_or(0, |metadata| metadata.cycles);
                println!("{what}: {cycles} cycles, {:.1} s", start.elapsed().as_secs_f64());
            };
            let start = std::time::Instant::now();
            let early = prove_history(&program, &history, None, 2).unwrap();
            show("history: 2 links", start, &early.proof);
            let mut rtp = early.clone();
            for link in 3..=links {
                let start = std::time::Instant::now();
                rtp = prove_history(&program, &history, Some(&rtp), link).unwrap();
                show(&format!("history: previous step + link {link}"), start, &rtp.proof);
            }
            let then = history.prefix(count);
            assert_eq!(
                rtp.proof.statement,
                history_statement(&then.chain(), &then.root(), count, &[F::ZERO; 8])
            );
            program.verify(&rtp.proof).unwrap();

            // An exit: the first withdrawal is under a root of the past, the second under a
            // later one. Each is read, then folded into the digest the contract computes.
            let start = std::time::Instant::now();
            let first_exit = prove_exit(&program, &history, &rtp, None, &withdrawals[0]).unwrap();
            show("exit: history + a transfer", start, &first_exit.proof);
            let start = std::time::Instant::now();
            let folded = prove_fold(&program, &rtp, &first_exit, false).unwrap();
            show("exit: fold", start, &folded.proof);
            let start = std::time::Instant::now();
            let second_exit = prove_exit(&program, &history, &rtp, Some(&folded), &withdrawals[1]).unwrap();
            show("exit: previous step + a transfer", start, &second_exit.proof);
            let start = std::time::Instant::now();
            let exit = prove_fold(&program, &rtp, &second_exit, true).unwrap();
            show("exit: last fold", start, &exit.proof);
            let paid = withdrawals.iter().fold(then.chain(), |digest, withdrawal| {
                pay(&digest, withdrawal.index, withdrawal.withdrawn)
            });
            assert_eq!(exit.proof.statement, packed(&paid));
            program.verify(&exit.proof).unwrap();

            let refused = |what: &str, previous: &Exit, withdrawal: &Withdrawal| {
                assert!(
                    prove_exit(&program, &history, &rtp, Some(previous), withdrawal).is_err(),
                    "{what}"
                );
            };
            let mut more = withdrawals[1].clone();
            more.withdrawn = 13;
            refused("a withdrawal of more than the transfer withdraws", &folded, &more);
            let mut elsewhere = withdrawals[1].clone();
            elsewhere.index = 0;
            refused("a transfer that is not the event it is said to be", &folded, &elsewhere);
            refused("a transfer before the last one is folded", &first_exit, &withdrawals[1]);
            let made_up = Withdrawal {
                proof: proved.proof.clone(),
                root: fake_root,
                nullifiers: proved.nullifiers,
                out_root: out_root(&loot),
                withdrawn: 0,
                index: transfer,
            };
            refused("a transfer under a root the chain never had", &folded, &made_up);
            fake.push(deposit(97));
            assert!(
                prove_history(&program, &fake, Some(&early), 3).is_err(),
                "links after the history of another chain"
            );

            // The lift of the exit: what the terminal node reads, and the contract after it.
            let lift_profile = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 24,
                first_folding_factor: 5,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 1,
                max_num_variables_to_send_coeffs: 3,
                log_inv_rate: 4,
                zk_whir: false,
                zk_piop: false,
            };
            let lift_code = program.compile_lift(options);
            let start = std::time::Instant::now();
            let lifted = program.lift(&lift_code, &exit.proof, &lift_profile).unwrap();
            show(
                "lift of the exit",
                start,
                &StepProof {
                    proof: lifted.proof.clone(),
                    ..exit.proof.clone()
                },
            );
            assert_eq!(lifted.info.application_digest, exit.proof.statement);
            verify_lifted_execution_proof_with_profiles(
                &program.bytecode,
                &lift_code,
                &lifted,
                &program.profile,
                &lift_profile,
            )
            .unwrap();
        })
        .unwrap()
        .join()
        .unwrap();
}
