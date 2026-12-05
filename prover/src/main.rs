//! usage: xmss-terminal <signatures> <profiles.json> [verifier project dir]
//! With a verifier project directory, also writes the Solidity contract and calldata there.
use xmss_terminal::{Profiles, demo_signatures, prove};

fn run() {
    let args: Vec<String> = std::env::args().collect();
    let count: usize = args[1].parse().unwrap();
    let profiles: Profiles = serde_json::from_slice(&std::fs::read(&args[2]).unwrap()).unwrap();
    if std::env::var_os("TRACE").is_some() {
        backend::init_tracing();
    }
    lean_multisig::setup_prover_without_arena();
    let message = std::array::from_fn(|i| i as u8);
    let output = prove(demo_signatures(count, &message, 111), message, 111, &profiles, &|line| println!("{line}"));
    if let Some(verifier) = args.get(3) {
        let data = format!("{verifier}/testdata/xmss_terminal");
        std::fs::create_dir_all(&data).unwrap();
        std::fs::write(format!("{data}/calldata.bin"), &output.calldata).unwrap();
        std::fs::write(format!("{verifier}/src/leanvm/generated/XmssTerminal.sol"), output.contract).unwrap();
        println!("wrote XmssTerminal.sol and {} bytes of calldata", output.calldata.len());
    }
}

fn main() {
    // The prover and the zkDSL compiler recurse deeply.
    std::thread::Builder::new().stack_size(512 << 20).spawn(run).unwrap().join().unwrap();
}
