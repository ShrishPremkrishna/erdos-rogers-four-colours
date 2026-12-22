import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# The coloured graph, and sets with few colours

`Host` collects the standing assumptions: a graph whose edges have four colours, without a
one-coloured triangle, and a number `K ≥ 1` such that every `K₅`-free set has at most `K` vertices.
-/

open Finset

namespace FourColours

/-- The standing assumptions of the proof. -/
structure Host (V : Type*) where
  /-- the graph -/
  G : SimpleGraph V
  /-- the colour of a pair -/
  c : V → V → Fin 4
  symm : ∀ x y, c x y = c y x
  tri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ¬(c x y = c y z ∧ c y z = c x z)
  /-- an upper bound for the order of a `K₅`-free set -/
  K : ℕ
  pos : 1 ≤ K
  small : ∀ S : Finset V, (∀ T ⊆ S, ¬ G.IsNClique 5 T) → #S ≤ K

namespace Host

open Classical

variable {V : Type*} (H : Host V)

/-- No edge inside `S` has colour `i`. -/
def Avoids (S : Finset V) (i : Fin 4) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, H.G.Adj x y → H.c x y ≠ i

/-- No edge at all lies inside `S`. -/
def Independent (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ H.G.Adj x y

variable {H}

lemma Avoids.mono {S T : Finset V} {i : Fin 4} (h : H.Avoids T i) (hS : S ⊆ T) : H.Avoids S i :=
  fun x hx y hy => h x (hS hx) y (hS hy)

/-- A neighbourhood in one colour spans no edge of that colour. -/
lemma avoids_of_nbhd {S : Finset V} {i : Fin 4} (u : V)
    (h : ∀ x ∈ S, H.G.Adj u x ∧ H.c u x = i) : H.Avoids S i := by
  intro x hx y hy hxy hc
  obtain ⟨h1, h2⟩ := h x hx
  obtain ⟨h3, h4⟩ := h y hy
  exact H.tri u x y h1 hxy h3 ⟨by rw [h2, hc], by rw [hc, h4]⟩

/-- A set whose edges have one colour has at most `K` vertices. -/
lemma card_le_of_one {S : Finset V} {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : H.Avoids S i) (hj : H.Avoids S j) (hk : H.Avoids S k) : #S ≤ H.K := by
  refine H.small S fun T hT hcl => ?_
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (by rw [hcl.card_eq]; omega : 2 < #T)
  have same : ∀ i j k a b : Fin 4, i ≠ j → i ≠ k → j ≠ k → a ≠ i → a ≠ j → a ≠ k → b ≠ i → b ≠ j →
      b ≠ k → a = b := by decide
  have ne : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → H.G.Adj u v ∧ H.c u v ≠ i ∧ H.c u v ≠ j ∧ H.c u v ≠ k := by
    intro u hu v hv huv
    have h := hcl.isClique hu hv huv
    exact ⟨h, hi u (hT hu) v (hT hv) h, hj u (hT hu) v (hT hv) h, hk u (hT hu) v (hT hv) h⟩
  obtain ⟨a1, a2, a3, a4⟩ := ne x hx y hy hxy
  obtain ⟨b1, b2, b3, b4⟩ := ne y hy z hz hyz
  obtain ⟨d1, d2, d3, d4⟩ := ne x hx z hz hxz
  exact H.tri x y z a1 b1 d1
    ⟨same i j k _ _ hij hik hjk a2 a3 a4 b2 b3 b4, same i j k _ _ hij hik hjk b2 b3 b4 d2 d3 d4⟩

/-- A set whose edges have two colours has at most `3 K²` vertices. -/
lemma card_le_of_two {S : Finset V} {i j : Fin 4} (hij : i ≠ j)
    (hi : H.Avoids S i) (hj : H.Avoids S j) : #S ≤ 3 * H.K ^ 2 := by
  -- a largest independent subset `I`
  obtain ⟨I, hI, hmax⟩ := exists_max_image (S.powerset.filter H.Independent) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset S, fun x hx => absurd hx (notMem_empty x)⟩⟩
  have hIS : I ⊆ S := mem_powerset.1 (mem_filter.1 hI).1
  have hind := (mem_filter.1 hI).2
  obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 4, ∃ k : Fin 4, i ≠ k ∧ j ≠ k) i j
  have hIK : #I ≤ H.K := card_le_of_one hij hik hjk (hi.mono hIS) (hj.mono hIS)
    fun x hx y hy hxy => absurd hxy (hind x hx y hy)
  -- each vertex of `S` is in `I` or has a neighbour in `I`
  have cover : S ⊆ I ∪ I.biUnion fun u => (univ.filter fun k => k ≠ i ∧ k ≠ j).biUnion
      fun k => S.filter fun x => H.G.Adj u x ∧ H.c u x = k := by
    intro x hx
    by_cases hxI : x ∈ I
    · exact mem_union_left _ hxI
    refine mem_union_right _ ?_
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ I, H.G.Adj u x := by
      by_contra! h
      have : insert x I ∈ S.powerset.filter H.Independent := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hIS), fun a ha b hb => ?_⟩
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · rw [ha', hb']; exact H.G.irrefl
        · rw [ha']; exact fun h' => h b hb' h'.symm
        · rw [hb']; exact h a ha'
        · exact hind a ha' b hb'
      have := hmax _ this
      rw [card_insert_of_notMem hxI] at this
      omega
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨u, hu, H.c u x, ⟨hi u (hIS hu) x hx hux, hj u (hIS hu) x hx hux⟩, hx, hux, rfl⟩
  have two : ∀ i j : Fin 4, i ≠ j → #(univ.filter fun k => k ≠ i ∧ k ≠ j) = 2 := by decide
  have hdeg : #(I.biUnion fun u => (univ.filter fun k => k ≠ i ∧ k ≠ j).biUnion
      fun k => S.filter fun x => H.G.Adj u x ∧ H.c u x = k) ≤ #I * (2 * H.K) := by
    refine card_biUnion_le_card_mul _ _ _ fun u _ => ?_
    rw [← two i j hij]
    refine card_biUnion_le_card_mul _ _ _ fun k hk => ?_
    rw [mem_filter] at hk
    exact card_le_of_one hij hk.2.1.symm hk.2.2.symm (hi.mono (filter_subset _ _))
      (hj.mono (filter_subset _ _)) (avoids_of_nbhd u fun x hx => (mem_filter.1 hx).2)
  have h1 := (card_le_card cover).trans (card_union_le _ _)
  have h2 : #I * (2 * H.K) ≤ H.K * (2 * H.K) := Nat.mul_le_mul_right _ hIK
  have h3 := H.pos
  nlinarith

/-- In a set with three colours all degrees are at most `9 K²`. -/
lemma degree_le {S : Finset V} {l : Fin 4} (hl : H.Avoids S l) {v : V} (hv : v ∈ S) :
    #(S.filter fun x => H.G.Adj v x) ≤ 9 * H.K ^ 2 := by
  have cover : S.filter (fun x => H.G.Adj v x) ⊆ (univ.filter fun k => k ≠ l).biUnion
      fun k => S.filter fun x => H.G.Adj v x ∧ H.c v x = k := by
    intro x hx
    rw [mem_filter] at hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨H.c v x, hl v hv x hx.1 hx.2, hx.1, hx.2, rfl⟩
  have three : ∀ l : Fin 4, #(univ.filter fun k => k ≠ l) = 3 := by decide
  calc _ ≤ _ := card_le_card cover
    _ ≤ #(univ.filter fun k => k ≠ l) * (3 * H.K ^ 2) :=
      card_biUnion_le_card_mul _ _ _ fun k hk =>
        card_le_of_two (mem_filter.1 hk).2.symm (hl.mono (filter_subset _ _))
          (avoids_of_nbhd v fun x hx => (mem_filter.1 hx).2)
    _ = 9 * H.K ^ 2 := by rw [three]; ring

/-- In a set with three colours, at most `6 K` vertices see `p` and `q` in different colours. -/
lemma card_two_le {S : Finset V} {l : Fin 4} (hl : H.Avoids S l) {p q : V} (hp : p ∈ S)
    (hq : q ∈ S) :
    #(S.filter fun x => H.G.Adj x p ∧ H.G.Adj x q ∧ H.c x p ≠ H.c x q) ≤ 6 * H.K := by
  have cover : S.filter (fun x => H.G.Adj x p ∧ H.G.Adj x q ∧ H.c x p ≠ H.c x q) ⊆
      (univ.filter fun t : Fin 4 × Fin 4 => t.1 ≠ l ∧ t.2 ≠ l ∧ t.1 ≠ t.2).biUnion fun t =>
        S.filter fun x => (H.G.Adj p x ∧ H.c p x = t.1) ∧ (H.G.Adj q x ∧ H.c q x = t.2) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxS, h1, h2, h3⟩ := hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨(H.c x p, H.c x q), ⟨hl x hxS p hp h1, hl x hxS q hq h2, h3⟩, hxS,
      ⟨h1.symm, H.symm _ _⟩, h2.symm, H.symm _ _⟩
  have six : ∀ l : Fin 4,
      #(univ.filter fun t : Fin 4 × Fin 4 => t.1 ≠ l ∧ t.2 ≠ l ∧ t.1 ≠ t.2) = 6 := by decide
  refine (card_le_card cover).trans ?_
  rw [← six l]
  refine card_biUnion_le_card_mul _ _ _ fun t ht => ?_
  simp only [mem_filter, mem_univ, true_and] at ht
  exact card_le_of_one ht.1.symm ht.2.1.symm ht.2.2 (hl.mono (filter_subset _ _))
    (avoids_of_nbhd p fun x hx => (mem_filter.1 hx).2.1)
    (avoids_of_nbhd q fun x hx => (mem_filter.1 hx).2.2)

variable [Fintype V]

variable (H) in
/-- The vertices that see `p` and `q` in different colours. -/
noncomputable def two (p q : V) : Finset V :=
  univ.filter fun x => H.G.Adj x p ∧ H.G.Adj x q ∧ H.c x p ≠ H.c x q

variable (H) in
/-- The vertices that see `p`, `q` and `r` in three different colours. -/
noncomputable def three (p q r : V) : Finset V :=
  univ.filter fun x => H.G.Adj x p ∧ H.G.Adj x q ∧ H.G.Adj x r ∧
    H.c x p ≠ H.c x q ∧ H.c x p ≠ H.c x r ∧ H.c x q ≠ H.c x r

variable (H) in
/-- The common neighbours of `p` in colour `i` and `q` in colour `j`. -/
noncomputable def common (i j : Fin 4) (p q : V) : Finset V :=
  univ.filter fun x => (H.G.Adj p x ∧ H.c p x = i) ∧ (H.G.Adj q x ∧ H.c q x = j)

lemma card_common_le {i j : Fin 4} (hij : i ≠ j) (p q : V) :
    #(H.common i j p q) ≤ 3 * H.K ^ 2 :=
  card_le_of_two hij (avoids_of_nbhd p fun _ hx => (mem_filter.1 hx).2.1)
    (avoids_of_nbhd q fun _ hx => (mem_filter.1 hx).2.2)

lemma card_two_univ_le (p q : V) : #(H.two p q) ≤ 36 * H.K ^ 2 := by
  have cover : H.two p q ⊆ (univ.filter fun t : Fin 4 × Fin 4 => t.1 ≠ t.2).biUnion
      fun t => H.common t.1 t.2 p q := by
    intro x hx
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hx
    simp only [common, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨(H.c x p, H.c x q), h3, ⟨h1.symm, H.symm _ _⟩, h2.symm, H.symm _ _⟩
  have twelve : #(univ.filter fun t : Fin 4 × Fin 4 => t.1 ≠ t.2) = 12 := by decide
  calc _ ≤ _ := card_le_card cover
    _ ≤ 12 * (3 * H.K ^ 2) := by
      rw [← twelve]
      exact card_biUnion_le_card_mul _ _ _ fun t ht => by
        exact card_common_le (mem_filter.1 ht).2 p q
    _ = 36 * H.K ^ 2 := by ring

lemma card_three_le (p q r : V) : #(H.three p q r) ≤ 24 * H.K := by
  have cover : H.three p q r ⊆ (univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2).biUnion fun t =>
        univ.filter fun x => (H.G.Adj p x ∧ H.c p x = t.1) ∧ (H.G.Adj q x ∧ H.c q x = t.2.1) ∧
          (H.G.Adj r x ∧ H.c r x = t.2.2) := by
    intro x hx
    obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨(H.c x p, H.c x q, H.c x r), h4, ⟨h1.symm, H.symm _ _⟩, ⟨h2.symm, H.symm _ _⟩,
      h3.symm, H.symm _ _⟩
  have num : #(univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) = 24 := by decide
  refine (card_le_card cover).trans ?_
  rw [← num]
  refine card_biUnion_le_card_mul _ _ _ fun t ht => ?_
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 ht
  exact card_le_of_one h1 h2 h3 (avoids_of_nbhd p fun x hx => (mem_filter.1 hx).2.1)
    (avoids_of_nbhd q fun x hx => (mem_filter.1 hx).2.2.1)
    (avoids_of_nbhd r fun x hx => (mem_filter.1 hx).2.2.2)

end Host

end FourColours
