# History

pathos began, in November 2026, as a memory-safe Rust replacement for the
Ethos proof checker; since 2026-12-03 it is a verified proof checker for
CPC, and no longer aims to replace Ethos. The documents here describe the
earlier goal and how the work got to the present one. They are kept as
the record and not updated: their figures, plans and instructions are of
their time. For what pathos is now, read the [README](../../README.md) and
[trust.md](../trust.md).

| Document | What it is |
| --- | --- |
| [brief.md](brief.md) | The milestone plan: the goals of the Ethos replacement, its design decisions, and milestones 1 to 16 and 26 to 32 (17 to 25 were the Verus work, archived under tags `archive/verus` and `archive/m17` to `archive/m25-*`) |
| [reviews/](reviews/) | Reviews of milestones 1, 2 and 10 to 16, of gates 6 and 7, and of the first fuzzing run |
| [evidence.md](evidence.md) | The case for replacing Ethos, for the Ethos developers: memory safety, the comparisons with Ethos, the platforms. Its sections on keeping up with Ethos and logos continue in [maintaining.md](../maintaining.md) |
| [handoff-m32.md](handoff-m32.md) | A handoff of 2026-11-21, during the proofs |
| [proofs-journal.md](proofs-journal.md) | The milestone journal of the proofs, split from [proofs.md](../proofs.md): what was proved when, the counts and estimates of each stage, the logos revisions whose proofs did not build |
