//! usage: xmss-terminal <signatures> <profiles.json> [verifier project dir]
//!        xmss-terminal wrap <application proof> <profiles.json> [verifier project dir]
//!        xmss-terminal zerc20 <step shape, as 20,19,18,15> <profiles.json> [verifier project dir]
//!        xmss-terminal wallet <step shape> <profiles.json>
//! With a verifier project directory, also writes the calldata there, for its tests.
//! `zerc20` proves a zERC20 withdrawal from the deposits to the terminal node, and also writes
//! what happened on chain, for the contract's test to replay.
//! `wallet` proves and checks what a zERC20 wallet does, and only logs what it costs.
//! `wrap` takes the application layer's proof from a file (`prove_application` of the wasm
//! build writes one) and proves the other layers.
use xmss_terminal::{Profiles, demo_signatures, prove, wrap, zerc20_exit, zerc20_wallet};

fn run() {
    let mut args: Vec<String> = std::env::args().collect();
    let (wrapping, zerc20, wallet) = (args[1] == "wrap", args[1] == "zerc20", args[1] == "wallet");
    if wrapping || zerc20 || wallet {
        args.remove(1);
    }
    let profiles: Profiles = serde_json::from_slice(&std::fs::read(&args[2]).unwrap()).unwrap();
    if std::env::var_os("TRACE").is_some() {
        backend::init_tracing();
    }
    lean_multisig::setup_prover_without_arena();
    let log = |line: &str| println!("{line}");
    if wallet {
        let shape: Vec<usize> = args[1].split(',').map(|part| part.parse().unwrap()).collect();
        return zerc20_wallet(&profiles, &shape, &log);
    }
    let mut name = "xmss_terminal";
    let mut scenario = vec![];
    let calldata = if zerc20 {
        name = "zerc20_exit";
        let shape: Vec<usize> = args[1].split(',').map(|part| part.parse().unwrap()).collect();
        let calldata;
        (calldata, scenario) = zerc20_exit(&profiles, &shape, &log);
        calldata
    } else if wrapping {
        // The proof is someone else's: refuse it in words, not with a panic.
        let refuse = |reason: &str| -> ! {
            println!("failed: {reason}");
            std::process::exit(1)
        };
        let Ok(application) = postcard::from_bytes(&std::fs::read(&args[1]).unwrap()) else {
            refuse("not an application proof")
        };
        wrap(&application, &profiles, &log).unwrap_or_else(|reason| refuse(reason))
    } else {
        let message = std::array::from_fn(|i| i as u8);
        prove(demo_signatures(args[1].parse().unwrap(), &message, 111), message, 111, &profiles, &log)
    };
    if let Some(verifier) = args.get(3) {
        let data = format!("{verifier}/testdata/{name}");
        std::fs::create_dir_all(&data).unwrap();
        std::fs::write(format!("{data}/calldata.bin"), &calldata).unwrap();
        if !scenario.is_empty() {
            // what happened on chain, for the contract's test to replay
            std::fs::write(format!("{data}/scenario.abi"), &scenario).unwrap();
        }
        println!("wrote {} bytes of calldata", calldata.len());
    }
}

fn main() {
    // The prover and the zkDSL compiler recurse deeply.
    std::thread::Builder::new().stack_size(512 << 20).spawn(run).unwrap().join().unwrap();
}
