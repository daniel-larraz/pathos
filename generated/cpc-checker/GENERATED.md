# generated/cpc-checker

Generated code. Do not edit it: change what it is generated from and run
`scripts/generate-cpc`, which wrote every file here, this one included.

It is the crate `pathos-compiled-checker`: the checker for CPC that the
`rust-meta` stage of `ethos-eoc` (cvc5/ethos#274) compiles from
logos's signature. `crates/pathos` builds its input and calls it.

| Generated from | |
| --- | --- |
| Ethos (`ethos-eoc`, `tools/eoc/driver.py rust`, the runtime in `plugins/rust_meta/runtime`) | `6a4c7d13147de9268138c301781c0d45238313fa` |
| logos (`install/defs/Cpc.cached.eo`, with `Cpc.eos` as `--semantics` and `smt.eos` as `--smt-semantics`) | `94cf461e7a9ee0d52af8b94941c333a072740f14` |

`Cpc.cached.eo` is a copy of that signature: `crates/pathos` builds it in
and reads proofs against it, so that the names it gives the checker are the
names the checker was compiled with.

It is a workspace of its own (see its `Cargo.toml`), outside pathos's
workspace, so pathos's lints, formatting and tests do not apply to it.
