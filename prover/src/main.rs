//! usage: xmss-terminal <signatures> <profiles.json> [verifier project dir]
//!        xmss-terminal wrap <application proof> <profiles.json> [verifier project dir]
//!        xmss-terminal zerc20 <step shape, as 20,19,18,15> <profiles.json> [verifier project dir]
//! With a verifier project directory, also writes the calldata there, for its tests.
//! `zerc20` proves a zERC20 withdrawal from the deposits to the terminal node.
//! `wrap` takes the application layer's proof from a file (`prove_application` of the wasm
//! build writes one) and proves the other layers.
use backend::PrimeField32;
use xmss_terminal::{Profiles, demo_signatures, prove, wrap, zerc20_exit};

fn run() {
    let mut args: Vec<String> = std::env::args().collect();
    let (wrapping, zerc20) = (args[1] == "wrap", args[1] == "zerc20");
    if wrapping || zerc20 {
        args.remove(1);
    }
    let profiles: Profiles = serde_json::from_slice(&std::fs::read(&args[2]).unwrap()).unwrap();
    if std::env::var_os("TRACE").is_some() {
        backend::init_tracing();
    }
    lean_multisig::setup_prover_without_arena();
    let log = |line: &str| println!("{line}");
    let mut name = "xmss_terminal";
    let mut application_root = vec![];
    let calldata = if zerc20 {
        name = "zerc20_exit";
        let shape: Vec<usize> = args[1].split(',').map(|part| part.parse().unwrap()).collect();
        let (calldata, statement) = zerc20_exit(&profiles, &shape, &log);
        // what the proof's applicationRoot must be, for the verifier's test
        let root = rec_aggregation::binary_application_root(&statement, &statement);
        application_root = root.iter().flat_map(|value| [vec![0; 28], value.as_canonical_u32().to_be_bytes().to_vec()].concat()).collect();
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
        if !application_root.is_empty() {
            std::fs::write(format!("{data}/application_root.abi"), &application_root).unwrap();
        }
        println!("wrote {} bytes of calldata", calldata.len());
    }
}

fn main() {
    // The prover and the zkDSL compiler recurse deeply.
    std::thread::Builder::new().stack_size(512 << 20).spawn(run).unwrap().join().unwrap();
}
