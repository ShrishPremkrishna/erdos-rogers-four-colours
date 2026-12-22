# Lean proof of Theorem 1

Lean 4.37.0-rc2 with mathlib v4.37.0-rc2. The whole of Theorem 1 of the [paper](../paper/four-colours.pdf) is proved, constant included:

```lean
theorem four_colours {V : Type*} [Fintype V] (G : SimpleGraph V) (colour : Sym2 V → Fin 4)
    (h : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ¬(colour s(x, y) = colour s(y, z) ∧ colour s(y, z) = colour s(x, z))) :
    ∃ S : Finset V,
      (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) / 6 ≤ S.card ∧ (G.induce (S : Set V)).CliqueFree 5
```

`G` is any finite graph and `colour` gives each unordered pair of vertices one of four colours. If no triangle of `G` has its three edges in one colour, then some set `S` of at least `|V|^(1/3) / 6` vertices contains no five pairwise adjacent vertices. Everything in the statement is from mathlib.

- The statement was fixed in [Statement.lean](FourColours/Statement.lean) before any proof was written and has not changed. The last theorem in [Main.lean](FourColours/Main.lean) proves it.
- The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` and nothing else. There is no `sorry`, no added axiom and no `native_decide`.
- **Not formalized:** the matching upper bound `n^(1/3+o(1))`, which is Theorem 1.1 of Liu, Luo and Ouyang ([arXiv:2509.12044](https://arxiv.org/abs/2509.12044)). The paper cites it.

## Where each step is

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 | `four_colours`, from `Host.card_le` (`n ≤ 216 K³`) | `Main` |
| Lemma 3 (sets with few colours) | `card_le_of_one`, `card_le_of_two`, `degree_le` | `Host` |
| Lemma 4 (sampling and deleting) | `alteration` | `Alteration` |
| Lemma 5 (Liu–Luo–Ouyang, Claim 4.8 for `K₅`) | `exists_triple` | `Patterns` |
| Lemma 6 (a vertex of low degree) | `exists_low_degree` | `Low` |
| Lemma 7 (the orientation) | `exists_orientation` | `Orient` |
| Lemma 8 (two kinds of five-cliques) | `order_of_three`, `pentagon_of_two` | `Patterns` |
| Lemmas 9 and 10 (the two counts) | `card_others_le` with `mem_others`, `card_pentagons_le` with `mem_pentagons` | `Count` |

`Host` is a structure used only inside the proof. It holds the coloured graph and the number `K`.

## Check

With [Elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get        # prebuilt mathlib, several GB
lake build
lake env lean FourColours/Audit.lean
```

The last command should print `audit.txt`. With a prebuilt mathlib elsewhere, this does a clean build with warnings as errors and compares the audit:

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

AI systems wrote this proof. No person has checked it.
