import Mathlib

/-!
# The statement

This file was committed before any proof. It says what the formalization has to show.

`G` is a finite graph on the vertex set `V`, and `colour` gives each unordered pair of vertices one
of four colours. Only the colours of the edges of `G` matter. The hypothesis is that no triangle
`x, y, z` of `G` has all three edges of the same colour. The conclusion is that some set `S` of at
least `|V|^(1/3) / 6` vertices contains no five pairwise adjacent vertices.

`FourColours/Main.lean` proves this and writes the statement out again in full.
-/

/-- Theorem 1 of the paper. -/
def FourColours.Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (colour : Sym2 V → Fin 4),
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ¬(colour s(x, y) = colour s(y, z) ∧ colour s(y, z) = colour s(x, z))) →
    ∃ S : Finset V,
      (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) / 6 ≤ S.card ∧ (G.induce (S : Set V)).CliqueFree 5
