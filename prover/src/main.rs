//! usage: xmss-terminal <signatures> <profiles.json> [verifier project dir]
//!        xmss-terminal wrap <application proof> <profiles.json> [verifier project dir]
//! With a verifier project directory, also writes the calldata there, for its tests.
//! `wrap` takes the application layer's proof from a file (`prove_application` of the wasm
//! build writes one) and proves the other layers.
use terminal::Profiles;
use xmss_terminal::{demo_signatures, prove, wrap};

fn run() {
    let mut args: Vec<String> = std::env::args().collect();
    let wrapping = args[1] == "wrap";
    if wrapping {
        args.remove(1);
    }
    let profiles: Profiles = serde_json::from_slice(&std::fs::read(&args[2]).unwrap()).unwrap();
    if std::env::var_os("TRACE").is_some() {
        backend::init_tracing();
    }
    lean_multisig::setup_prover_without_arena();
    let log = |line: &str| println!("{line}");
    let calldata = if wrapping {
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
        let data = format!("{verifier}/testdata/xmss_terminal");
        std::fs::create_dir_all(&data).unwrap();
        std::fs::write(format!("{data}/calldata.bin"), &calldata).unwrap();
        println!("wrote {} bytes of calldata", calldata.len());
    }
}

fn main() {
    // The prover and the zkDSL compiler recurse deeply.
    std::thread::Builder::new().stack_size(512 << 20).spawn(run).unwrap().join().unwrap();
}
