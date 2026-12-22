# Five-cliques in four triangle-free colours

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 5 pages)](paper/four-colours.pdf) · [LaTeX source](paper/four-colours.tex) · [Lean proof](lean/README.md)

Colour the edges of an $n$-vertex graph with four colours so that no triangle has all its edges in one colour. The paper proves that some set of at least $\frac16 n^{1/3}$ vertices contains no $K_5$.

Liu, Luo and Ouyang ([arXiv:2509.12044](https://arxiv.org/abs/2509.12044)) proved this with exponent $20/61$, and with an upper bound of $n^{1/3+o(1)}$. So the exponent is $1/3$. They had suggested that four colours might be settled before three, for which the exponent is still open.

**What is new.** The method is theirs, and so is the key lemma on three vertices of a five-clique (their Claim 4.8). The new step is that the edges of a graph in three such colours can be oriented so that the squares of the out-degrees have a small sum, whatever the number of vertices.

**Formal proof.** Lean checks the whole of Theorem 1, constant included. The upper bound is cited and is not formalized.

| Paper | Lean |
| --- | --- |
| Theorem 1 | `FourColours.four_colours` in [Main.lean](lean/FourColours/Main.lean) |
| Corollary 2 | not formalized: it combines Theorem 1 with the cited upper bound |

To rebuild the proof, with [Elan](https://github.com/leanprover/elan) installed:

```sh
cd lean && lake exe cache get && lake build && lake env lean FourColours/Audit.lean
```

The last command prints the theorem and the axioms it uses, as in [audit.txt](lean/audit.txt). They should be `propext`, `Classical.choice` and `Quot.sound` and nothing else.

**Provenance.** AI systems (Anthropic Claude and OpenAI Codex) found the proof, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the argument. The literature search found no earlier proof but was not exhaustive.

`make pdf` rebuilds the paper. Licences: [CC BY 4.0](paper/LICENSE) for the paper, [MIT](lean/LICENSE) for the Lean code.
