//! usage: cargo run --release --example conjectured -- <profiles.json> <direct vars> <lift vars> <node vars>
//! For each layer, the highest security level whose WHIR parameters under another soundness
//! assumption are no larger than the ones the profile already uses (derived under the Johnson
//! bound). The variable counts are the "stacked 2^n" values the prover prints.
use backend::{SecurityAssumption, WhirConfig};
use lean_prover::WhirExecutionProfile;
use lean_vm::EF;

/// The numbers a verifier checks: OOD samples, proof-of-work bits and queries of every round.
fn costs(config: &WhirConfig<EF>) -> Vec<usize> {
    let rounds = config.round_parameters.iter();
    [config.commitment_ood_samples, config.starting_folding_pow_bits, config.final_queries, config.final_query_pow_bits]
        .into_iter()
        .chain(rounds.flat_map(|r| [r.num_queries, r.ood_samples, r.query_pow_bits, r.folding_pow_bits]))
        .collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    std::panic::set_hook(Box::new(|_| {}));
    let profiles: std::collections::BTreeMap<String, serde_json::Value> =
        serde_json::from_slice(&std::fs::read(&args[1]).unwrap()).unwrap();
    for (layer, variables) in ["direct", "lift", "node"].into_iter().zip(&args[2..]) {
        let profile: WhirExecutionProfile = serde_json::from_value(profiles[layer].clone()).unwrap();
        let variables = variables.parse().unwrap();
        let used = costs(&WhirConfig::<EF>::new(&profile.whir_config(), variables));
        for assumption in [SecurityAssumption::JohnsonBound, SecurityAssumption::CapacityBound] {
            let fits = |bits: &usize| {
                let mut builder = profile.whir_config();
                (builder.soundness_type, builder.security_level) = (assumption, *bits);
                // The constructor asserts that a level is reachable at all.
                std::panic::catch_unwind(|| costs(&WhirConfig::<EF>::new(&builder, variables)))
                    .is_ok_and(|needed| needed.iter().zip(&used).all(|(needed, used)| needed <= used))
            };
            let bits = (1..200).filter(fits).last().unwrap_or(0);
            println!("{layer} (2^{variables}), {assumption:?}: {bits} bits");
            // What the same target would need if the parameters were derived under this assumption.
            let mut builder = profile.whir_config();
            builder.soundness_type = assumption;
            let config = WhirConfig::<EF>::new(&builder, variables);
            let rounds: Vec<_> = config
                .round_parameters
                .iter()
                .map(|r| (r.num_queries, r.ood_samples, r.query_pow_bits, r.folding_pow_bits))
                .collect();
            println!(
                "  derived for {} bits: commitment ood {}, first folding pow {}, rounds (queries, ood, query pow, folding pow) {rounds:?}, final ({}, {})",
                profile.security_bits,
                config.commitment_ood_samples,
                config.starting_folding_pow_bits,
                config.final_queries,
                config.final_query_pow_bits
            );
        }
    }
}
