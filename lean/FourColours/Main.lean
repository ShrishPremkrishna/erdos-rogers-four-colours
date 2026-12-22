import FourColours.Count
import FourColours.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The theorem
-/

open Finset

namespace FourColours

open Classical in
/-- `n ≤ 216 K³`. -/
theorem Host.card_le {V : Type*} [Fintype V] (H : Host V) : Fintype.card V ≤ 216 * H.K ^ 3 := by
  have hK := H.pos
  set n := Fintype.card V with hn
  have hK3 : H.K ≤ H.K ^ 3 := Nat.le_self_pow (by norm_num) _
  rcases lt_or_ge (2 * n) (3 * H.K) with hlt | hge
  · omega
  have hn0 : 0 < n := by omega
  have hK' : (0 : ℝ) < H.K := by exact_mod_cast hK
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  -- sampling with probability `3 K / (2 n)`
  have key := alteration (univ : Finset V) (univ.filter fun T : Finset V => H.G.IsNClique 5 T) id 5
    (by norm_num) (fun T _ => subset_univ T) (fun T hT => (mem_filter.1 hT).2.card_eq) H.K
    (fun S _ h => Nat.cast_le.2 (H.small S fun T hT hcl =>
      h T (mem_filter.2 ⟨mem_univ _, hcl⟩) hT))
    (3 * H.K / (2 * n)) (by positivity)
    (by rw [div_le_one (by positivity)]; exact_mod_cast hge)
  set N := #(univ.filter fun T : Finset V => H.G.IsNClique 5 T) with hN
  have hNle : (N : ℝ) ≤ 314928 * n * H.K ^ 8 + 373248 * n ^ 2 * H.K ^ 5 := by
    exact_mod_cast H.card_cliques_le
  rw [card_univ, ← hn] at key
  have e1 : (3 * H.K / (2 * n) : ℝ) * n = 3 / 2 * H.K := by field_simp
  have e2 : (N : ℝ) * (3 * H.K / (2 * n)) ^ 5 = 243 / 32 * N * H.K ^ 5 / n ^ 5 := by
    field_simp; ring
  rw [e1, e2] at key
  have k1 : (H.K : ℝ) / 2 ≤ 243 / 32 * N * H.K ^ 5 / n ^ 5 := by linarith
  rw [le_div_iff₀ (by positivity)] at k1
  have k2 : (16 : ℝ) * n ^ 5 ≤ 243 * H.K ^ 4 * N := by
    have : (H.K : ℝ) * (16 * n ^ 5) ≤ H.K * (243 * H.K ^ 4 * N) := by nlinarith
    exact le_of_mul_le_mul_left this hK'
  set q : ℝ := (H.K : ℝ) ^ 3 with hq
  have hq0 : 0 < q := by positivity
  have k3 : (16 : ℝ) * n ^ 4 ≤ 243 * (314928 * q ^ 4 + 373248 * n * q ^ 3) := by
    have : (n : ℝ) * (16 * n ^ 4) ≤ n * (243 * (314928 * q ^ 4 + 373248 * n * q ^ 3)) := by
      calc (n : ℝ) * (16 * n ^ 4) = 16 * (n : ℝ) ^ 5 := by ring
        _ ≤ 243 * (H.K : ℝ) ^ 4 * N := k2
        _ ≤ 243 * (H.K : ℝ) ^ 4 * (314928 * n * H.K ^ 8 + 373248 * n ^ 2 * H.K ^ 5) := by gcongr
        _ = (n : ℝ) * (243 * (314928 * q ^ 4 + 373248 * n * q ^ 3)) := by rw [hq]; ring
    exact le_of_mul_le_mul_left this hn'
  have : (n : ℝ) ≤ 216 * q := by
    by_contra! h
    have h3 : (216 * q) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
    have h4 : (216 * q) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
    have h5 : (n : ℝ) * (216 * q) ^ 3 ≤ n * n ^ 3 := by gcongr
    have h6 : (0 : ℝ) < n ^ 4 := by positivity
    nlinarith
  rw [hq] at this
  exact_mod_cast this

/-- **Theorem 1.** Let `G` be a finite graph whose edges have four colours, and suppose that no
triangle has all three edges of the same colour. Then some set of at least `|V|^(1/3) / 6` vertices
contains no five pairwise adjacent vertices. -/
theorem four_colours {V : Type*} [Fintype V] (G : SimpleGraph V) (colour : Sym2 V → Fin 4)
    (h : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ¬(colour s(x, y) = colour s(y, z) ∧ colour s(y, z) = colour s(x, z))) :
    ∃ S : Finset V,
      (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) / 6 ≤ S.card ∧ (G.induce (S : Set V)).CliqueFree 5 := by
  classical
  -- a largest set `S` without a five-clique
  obtain ⟨S, hS, hmax⟩ := exists_max_image
    (univ.filter fun S : Finset V => ∀ T ⊆ S, ¬ G.IsNClique 5 T) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun T hT hcl => by
      have := hcl.card_eq
      rw [subset_empty.1 hT] at this
      simp at this⟩⟩
  have hfree := (mem_filter.1 hS).2
  refine ⟨S, ?_, ?_⟩
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · rw [Fintype.card_eq_zero]
      norm_num
    have pos : 1 ≤ #S := by
      rw [← card_singleton v]
      refine hmax _ (mem_filter.2 ⟨mem_univ _, fun T hT hcl => ?_⟩)
      have := card_le_card hT
      rw [hcl.card_eq, card_singleton] at this
      omega
    let H : Host V :=
      { G := G
        c := fun x y => colour s(x, y)
        symm := fun x y => by rw [Sym2.eq_swap]
        tri := h
        K := #S
        pos := pos
        small := fun T hT => hmax T (mem_filter.2 ⟨mem_univ _, hT⟩) }
    have hn : Fintype.card V ≤ 216 * #S ^ 3 := H.card_le
    have hn' : (Fintype.card V : ℝ) ≤ (6 * #S) ^ 3 := by
      calc (Fintype.card V : ℝ) ≤ 216 * (#S : ℝ) ^ 3 := by exact_mod_cast hn
        _ = (6 * (#S : ℝ)) ^ 3 := by ring
    have : (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) ≤ 6 * #S := by
      calc (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) ≤ ((6 * #S : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by gcongr
        _ = 6 * (#S : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    linarith
  · intro T hT
    refine hfree (T.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_
    · intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.1 hx
      exact y.2
    · exact hT.map.mono (SimpleGraph.map_comap_le _ G)

/-- The statement fixed in `Statement.lean`. -/
theorem statement : Statement := fun _ _ G colour h => four_colours G colour h

end FourColours
