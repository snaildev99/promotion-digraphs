# Promotion digraphs: the first n steps determine the first n + 1 labels

Fill a rectangle with numbers from 1 to q so that rows and columns increase. Then "promote" it q times: take out the label 1, slide the others into the gap, put 1 back at the end, and go on with 2, 3 and so on. Write down only which labels move up from one row to the next in each step. Patrias, Pechenik and Striker [conjectured](https://arxiv.org/abs/2508.10969) that this record determines the whole filling.

**Qnia28 proved the conjecture first**, in Lean, on 31 December 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2508.10969-c2.lean)). This repository proves a sharper version:

> Take two increasing fillings with the same number of rows, at least two. If their records agree in steps 1 to n, then the labels 1 to n are in the same rows of both. So is n + 1, if both fillings use it.

For n = q this is the conjecture. The label n + 2 need not be determined, so the statement cannot be improved in this way.

- [Paper](paper/paper.pdf): a proof by hand, with examples
- [Lean 4 proof](lean/PromotionDigraphs.lean) of the sharper version (`prefix_rows`) and of the conjecture (`main`)

> Status: formally proved in Lean, but the paper is **not peer reviewed** and no human expert has read it. The proof, code and text were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). We found the argument independently, but its main idea is essentially that of Qnia28's proof, which gives the sharper version after small changes. Corrections are welcome as issues.

## Check it

`python -I check.py` needs Python 3.9 or newer and takes about a second. It tests the statement on every filling of some small shapes and should report `violations 0` on each line.

`python -I checks/check_lemmas.py` takes about ten seconds and also tests each lemma of the paper. `checks/full.c` is a second program for much larger tests. Its largest run covered all 113,272,792 fillings with 2 to 12 rows and labels up to 13, and found no failure. The commands are at the top of the file.

The Lean file was checked as a single file with Lean 4.37.1 and Mathlib v4.37.1, and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. To repeat this you need [elan](https://github.com/leanprover/elan) and about 10 GB for Lean and Mathlib:

```sh
cd lean
lake exe cache get
lake env lean PromotionDigraphs.lean
```

It should print the axioms of both theorems and no errors.

## Credit

- **Rebecca Patrias, Oliver Pechenik and Jessica Striker** introduced promotion digraphs and made the conjecture.
- **Qnia28** gave the first proof, and wrote the formal statement whose definitions our Lean file copies.
- **jswiergo** pointed out that an earlier formal statement was wrong for one-row fillings.

## Licence

MIT, except the definitions and the statement of `main` in `lean/PromotionDigraphs.lean`. These come from [open-math-agents](https://github.com/lefttosolve2/open-math-agents) (Copyright 2026 Guillaume Baud and the Left to Solve contributors, statement by Qnia28) under the [Apache License 2.0](lean/LICENSE-APACHE). They were copied unchanged into a longer file.
