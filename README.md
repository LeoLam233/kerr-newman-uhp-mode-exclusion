# Upper-half-plane radiative mode exclusion for subextremal Kerr–Newman

The accompanying paper develops an analytic upper-half-plane exclusion argument for the radiative linearized Einstein–Maxwell modes of strictly subextremal Kerr–Newman black holes. The Lean 4 project formalizes the complete exclusion chain from the **explicitly stated published physical necessary-data interface**, including the charged, nonseparated angular/PDE argument and the separate Kerr spin-reversal branch.

## Start Here — Reader-Friendly Proof

**[Read the latest complete proof online](C002_READABLE.md)** · **[Download the latest reader-edition PDF](manuscript/C002_READABLE.pdf)** · [Reader-edition TeX source](manuscript/C002_READABLE.tex)

The readable edition presents the full C002 argument with a proof roadmap, clearer headings and transitions, and all original equations and derivations. The [proof-correspondence map](docs/C002_PROOF_CORRESPONDENCE.md) locates each substantive step in both editions.

Alternative entry points: **[Current C002 manuscript PDF](manuscript/C002_v1.0.pdf)** · **[Lean formalization](KN.lean)** · [Lean source modules](KN/).

## Contents

- [`manuscript/C002_v1.0.pdf`](manuscript/C002_v1.0.pdf) — governing mathematical manuscript and its [TeX source](manuscript/C002_v1.0.tex).
- [`KN/`](KN/) — Lean proof development; [`KN.lean`](KN.lean) and [`AuditKN.lean`](AuditKN.lean) provide entry points and strict theorem/axiom queries.
- [`EXTERNAL_INTERFACES.md`](EXTERNAL_INTERFACES.md) — exact external mathematical facts and physical-entry contracts.
- [`COVERAGE.md`](COVERAGE.md) with [`docs/COVERAGE_CORRECTION_APPENDIX.md`](docs/COVERAGE_CORRECTION_APPENDIX.md) — manuscript correspondence and corrections to legacy reachability labels.
- [`docs/AUDIT_AND_PROVENANCE.md`](https://github.com/LeoLam233/kerr-newman-uhp-mode-exclusion/blob/c002-v1.0-leanc001/docs/AUDIT_AND_PROVENANCE.md) — tagged release identity and external audit status.
- [`docs/REPRODUCTION.md`](https://github.com/LeoLam233/kerr-newman-uhp-mode-exclusion/blob/c002-v1.0-leanc001/docs/REPRODUCTION.md) — build and kernel-replay instructions for the tagged release.

## Formal endpoints

- `KN.Physics.radiative_mode_exclusion` — vanishing of the four specified radiative curvature–Maxwell invariants for full-domain supplied necessary data;
- `KN.Physics.physical_mode_exclusion` — composition with a supplied published physical-entry mapping and admissibility proof;
- `KN.Angular.original_source_exclusion` — both original charged source systems;
- `KN.Kerr.kerr_full_field_exclusion` — the full Kerr spin ±1, ±2 branch, not merely a separated scalar candidate.

Parameters cover every real `M > 0` with `a² + Q² < M²`, both signs of `Q`, every integer azimuthal number, and every complex frequency with positive imaginary part. The outgoing/axis/horizon requirements are those of the manuscript. The conclusion is about the specified **radiative invariants**; it is not a classification of all gauge/parameter modes.

## Physical-entry boundary

The formal physical theorem requires `PublishedEinsteinMaxwellEntry` and `entry.smoothOutgoingMode p`; the more direct radiative theorem requires `PublishedPhysicalNecessaryData`. These arguments contain the published necessary equations, normalization and physical boundary data. They do **not** contain a radiative-vanishing or mode-exclusion premise. The project has not constructed a complete tensor-level Einstein–Maxwell perturbation theory instance; the classical one-way necessity bridge is documented and separately audited. There are 23 custom classical interfaces; 22 are reachable from the physical roots. See [`EXTERNAL_INTERFACES.md`](EXTERNAL_INTERFACES.md).

## Reproduction

Use the pinned Lean toolchain (`lean-toolchain`) and exact dependency lock (`lake-manifest.json`):

```sh
lake build KN AuditKN
lake env lean -j1 -DwarningAsError=true AuditKN.lean
lake env leanchecker --fresh --verbose KN
```

The author controls are in `validation/controls_*`. Run `python3 validation/run_controls.py --project . --lean-bin-dir /path/to/lean/bin --results /path/to/new/results`. The release version corrects an auxiliary negative-control diagnostic filter; neither the Lean proof declarations nor mathematical manuscript was modified. See the version delta and test receipt in `release_checks/`.

## CI and release acceptance

Changes to the current manuscripts trigger **C002 manuscript checks**, which compiles the LaTeX and checks the PDFs. Lean sources, dependency pins, toolchain and verifier changes trigger **C002 Lean verification**, which builds the Lean project, checks the audited theorem types and axioms, replays the fresh kernel and checks the author controls. General README and metadata edits require neither workflow.

Run **C002 Lean verification** manually in Actions to repeat the full Lean check. For a future formal release, run **C002 release acceptance** on `main`. It runs both checks and records the tested commit and artifacts in Actions. Publish separately in GitHub Releases using the exact accepted commit. The [original publication workflow](https://github.com/LeoLam233/kerr-newman-uhp-mode-exclusion/blob/c002-v1.0-leanc001/.github/workflows/c002-release.yml) and its byte-level provenance checks are tied to the tagged C002 release.

## Identity and publication

Original math/Lean audit source identity: `dd09e7f6962f7e09b083a46d942083773b4c734821e9d8012dca8387d6c665ff` (342 manifested files). The [tagged C002 release](https://github.com/LeoLam233/kerr-newman-uhp-mode-exclusion/releases/tag/c002-v1.0-leanc001) is the documented derivative with its own identity and byte-level verification records. The current manuscripts linked above include the generative AI use declaration. Use the tagged release for its original PDF, checksums and verification receipts.

The original C002 paper, Dot internal three audits and independent Codex/Pro mathematical–Lean audits are covered in the provenance notes. The original Pro reproducibility ZIP was lost after successful archival verification; its report and verification receipt were retained. No replacement ZIP is claimed to be that lost archive.

No authorship, institutional affiliation or open-source license has been invented for this release. Bibliographic and licensing decisions should be made explicitly by the repository owner.
