# Copyright and licenses

Original Lean source and project-specific Lean checks copyright © 2026 Haibo Lu, licensed under the [Apache License 2.0](LICENSE). Haibo Lu is the author and responsible maintainer. The [article and supplement](../PAPER-LICENSE.md), including LaTeX, remain CC BY 4.0. Their verification programs are not relicensed by this notice.

The Lean source depends on Lean 4 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). Their source is not incorporated into this repository; the exact dependency revisions are locked in [lake-manifest.json](lake-manifest.json). Existing dependency notices are reproduced for convenience: [Lean Apache 2.0](licenses/lean4.txt), [Lean bundled third-party notices](licenses/lean4-third-party.txt), [Mathlib Apache 2.0](licenses/mathlib4.txt), [inherited Apache 2.0 Lean dependencies](licenses/lean-packages.txt), and [Lean CLI MIT license](licenses/lean4-cli.txt). The original [article license scope](licenses/article-source.md) is preserved.

The standalone Challenge module is a statement comparison input, kept separate from the proved Solution. No Challenge proof placeholder is imported into the Solution's proof closure. No external research proof is imported.
