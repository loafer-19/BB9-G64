# A nine-state Turing machine that halts with more than Graham's number of ones

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [中文项目说明](README.zh.md) · [中文证明](docs/PROOF_CONCISE.md)

Starting in state A on an all-zero, two-way infinite tape, the binary machine below halts in state I reading a one. Its step count and final number of ones both strictly exceed $G_{3\uparrow\uparrow\uparrow3}$, where $G_0=4$ and $G_{i+1}=3\uparrow^{G_i}3$. This gives explicit lower bounds for the nine-state busy beaver functions $S(9)$ and $\Sigma(9)$.

```text
1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---
```

The seven-state core uses the transition rules of [champ_231](https://github.com/jeff87654/busy-beaver/tree/main/BB7) after interchanging A and B. The new blank-tape entry and two additional states lead to a sequence of list-clearing rounds. The final round is determined by the power of three dividing a shifted list length.

## Reproduce the proof

With the pinned Lean 4.16.0 toolchain available, run from a fresh checkout:

```sh
cd lean4
lake build
```

[Main.lean](lean4/BB9/Main.lean) states the result on an integer-indexed tape. [BB9.lean](lean4/BB9.lean) prints the axiom audits. The serialized transition table uses no axioms. The two main theorems report only `propext`, `Classical.choice` and `Quot.sound`. A [clean build transcript](verify/lean-build.txt) accompanies this version.

The [supplementary scripts](verify/) exercise local transitions and arithmetic examples. The original Chinese technical notes are under [docs/](docs/); historical filenames in those notes refer to the development process. The main theorem and build instructions above apply to the machine printed here.

## Rebuild the manuscript

Run `tectonic paper/main.tex` from the repository root, or compile the source with a standard LaTeX distribution. The source includes its bibliography.
