//! What the limits of cvc5/ethos#296 and #297 cost: Ethos's two
//! regressions of `eo::concat` at and past `2^32 - 1` bits, run by the
//! binary in little memory and time. `(eo::to_bin 4294967295 0)` is a
//! binary of 2^32 - 1 bits that takes a few bytes; anything that writes its
//! digits (printing it, as an error message once did) takes 4 GiB or more.
//! On Linux the run gets an address space of 1 GiB, so such an allocation
//! fails there as it does on Windows, where memory is committed when it is
//! allocated; macOS does not limit the address space, and the time bound
//! catches it there.

use std::path::PathBuf;
use std::process::{Command, Output};
use std::time::{Duration, Instant};

/// Runs `pathos-eo` on the signature `input` (with `--parse-signature`,
/// as Ethos's tests/CMakeLists.txt runs a *.eo file since cvc5/ethos#319),
/// with an address space of at most 1 GiB where `ulimit -v` can set one.
fn run(name: &str, input: &str) -> (Output, Duration) {
    let dir = std::env::temp_dir().join(format!("pathos-limits-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file: PathBuf = dir.join(name);
    std::fs::write(&file, input).unwrap();
    let bin = env!("CARGO_BIN_EXE_pathos-eo");
    let start = Instant::now();
    let out = if cfg!(unix) {
        Command::new("sh")
            .arg("-c")
            .arg("ulimit -v 1048576 2>/dev/null; exec \"$0\" --parse-signature \"$1\"")
            .arg(bin)
            .arg(&file)
            .output()
    } else {
        Command::new(bin)
            .arg("--parse-signature")
            .arg(&file)
            .output()
    }
    .unwrap();
    let elapsed = start.elapsed();
    let _ = std::fs::remove_file(&file);
    (out, elapsed)
}

const BOUND: Duration = Duration::from_secs(10);

/// The text of an output stream, with Windows's line ends as `\n`.
fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace("\r\n", "\n")
}

/// tests/concat-width-max.eo of Ethos: a width of 2^32 - 1 is still one.
#[test]
fn concatenating_to_the_widest_binary_is_cheap() {
    let (out, elapsed) = run(
        "concat-width-max.eo",
        "(declare-const a (eo::requires (eo::len (eo::concat (eo::to_bin 4294967294 0) \
         (eo::to_bin 1 0))) 4294967295 Bool))\n",
    );
    assert_eq!(text(&out.stdout), "correct\n");
    assert_eq!(text(&out.stderr), "");
    assert!(out.status.success());
    assert!(elapsed < BOUND, "{elapsed:?}");
}

/// tests/concat-width-limit-fail.eo of Ethos: past it, the error, and
/// nothing of what the command would still do (here, a type error whose
/// message prints the 2^32 - 1 bits).
#[test]
fn concatenating_past_the_widest_binary_fails_cheaply() {
    let (out, elapsed) = run(
        "concat-width-limit-fail.eo",
        "(declare-const a (eo::requires (eo::len (eo::concat (eo::to_bin 4294967295 0) \
         (eo::to_bin 1 0))) 0 Bool))\n",
    );
    assert_eq!(
        text(&out.stderr),
        "eo::concat of binaries whose widths add up to 4294967296, more than 4294967295\n"
    );
    assert_eq!(out.status.code(), Some(1));
    assert!(elapsed < BOUND, "{elapsed:?}");
}
