import FourColours.Low

/-!
# Orienting the edges of a set with three colours

Remove a vertex of least degree repeatedly, and direct each edge from the vertex removed first.
The sum of the squares of the out-degrees is at most `13122 K⁶`, whatever the size of the set.
-/

open Finset

namespace FourColours

namespace Host

open Classical

variable {V : Type*} {H : Host V}

/-- The bound for a set of `m` vertices: `a² m` up to `m = b / a`, then `2 a b - b² / m`, with
`a = 9 K²` and `b = 729 K⁴`. -/
noncomputable def budget (K m : ℕ) : ℝ :=
  if m ≤ 81 * K ^ 2 then 81 * K ^ 4 * m else 13122 * K ^ 6 - (729 * K ^ 4) ^ 2 / m

lemma budget_le {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : budget K m ≤ 13122 * K ^ 6 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  unfold budget
  split_ifs with h
  · have : (m : ℝ) ≤ 81 * K ^ 2 := by exact_mod_cast h
    calc (81 : ℝ) * K ^ 4 * m ≤ 81 * (K : ℝ) ^ 4 * (81 * K ^ 2) := by gcongr
      _ = 6561 * (K : ℝ) ^ 6 := by ring
      _ ≤ 13122 * (K : ℝ) ^ 6 := by nlinarith [pow_pos hK' 6]
  · have : (0 : ℝ) ≤ (729 * K ^ 4) ^ 2 / m := by positivity
    linarith

/-- One more vertex of degree `d` fits into the budget. -/
lemma budget_step {K : ℕ} (hK : 1 ≤ K) (m d : ℕ) (h1 : d ≤ 9 * K ^ 2)
    (h2 : d * (m + 1) ≤ 729 * K ^ 4) : budget K m + (d : ℝ) ^ 2 ≤ budget K (m + 1) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1' : (d : ℝ) ≤ 9 * K ^ 2 := by exact_mod_cast h1
  have h2' : (d : ℝ) * (m + 1) ≤ 729 * K ^ 4 := by exact_mod_cast h2
  have hsq : (d : ℝ) ^ 2 ≤ 81 * K ^ 4 := by
    calc (d : ℝ) ^ 2 ≤ (9 * (K : ℝ) ^ 2) ^ 2 := by gcongr
      _ = 81 * (K : ℝ) ^ 4 := by ring
  -- for `m ≥ b / a` the step costs at most `b² / m - b² / (m + 1)`
  have tail : ∀ m : ℝ, 0 < m → (d : ℝ) * (m + 1) ≤ 729 * K ^ 4 →
      (d : ℝ) ^ 2 ≤ (729 * K ^ 4) ^ 2 / m - (729 * K ^ 4) ^ 2 / (m + 1) := by
    intro m hm h
    rw [div_sub_div _ _ hm.ne' (by positivity), le_div_iff₀ (by positivity)]
    have : ((d : ℝ) * (m + 1)) ^ 2 ≤ (729 * K ^ 4) ^ 2 := by gcongr
    nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (by positivity : (0 : ℝ) ≤ m + 1)]
  unfold budget
  push_cast
  split_ifs with a b b
  · nlinarith
  · have hm : m = 81 * K ^ 2 := by omega
    have hm' : (m : ℝ) = 81 * K ^ 2 := by exact_mod_cast hm
    have hpos : (0 : ℝ) < m := by rw [hm']; positivity
    have := tail m hpos h2'
    have e : (729 * (K : ℝ) ^ 4) ^ 2 / m = 6561 * K ^ 6 := by
      rw [hm']; field_simp; ring
    have e' : 81 * (K : ℝ) ^ 4 * m = 6561 * K ^ 6 := by rw [hm']; ring
    linarith
  · omega
  · have hpos : (0 : ℝ) < m := by
      have : 0 < m := by omega
      exact_mod_cast this
    have := tail m hpos h2'
    linarith

lemma exists_orientation_aux {l : Fin 4} (n : ℕ) : ∀ S : Finset V, #S = n → H.Avoids S l →
    ∃ out : V → Finset V, (∀ u ∈ S, ∀ v ∈ S, H.G.Adj u v → v ∈ out u ∨ u ∈ out v) ∧
      ∑ u ∈ S, (#(out u) : ℝ) ^ 2 ≤ budget H.K n := by
  induction n with
  | zero =>
    intro S hS _
    rw [card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => ∅, by simp, by simp [budget]⟩
  | succ m ih =>
    intro S hS hl
    obtain ⟨v, hv, hdeg⟩ := exists_low_degree hl (card_pos.1 (by omega))
    obtain ⟨out, h1, h2⟩ := ih (S.erase v) (by rw [card_erase_of_mem hv, hS]; rfl)
      (hl.mono (erase_subset _ _))
    refine ⟨Function.update out v (S.filter fun x => H.G.Adj v x), ?_, ?_⟩
    · intro a ha b hb hab
      by_cases hav : a = v
      · subst hav
        left
        rw [Function.update_self]
        exact mem_filter.2 ⟨hb, hab⟩
      by_cases hbv : b = v
      · subst hbv
        right
        rw [Function.update_self]
        exact mem_filter.2 ⟨ha, hab.symm⟩
      rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact h1 a (mem_erase.2 ⟨hav, ha⟩) b (mem_erase.2 ⟨hbv, hb⟩) hab
    · rw [← sum_erase_add S _ hv, Function.update_self]
      have e : ∑ u ∈ S.erase v,
          (#(Function.update out v (S.filter fun x => H.G.Adj v x) u) : ℝ) ^ 2 =
          ∑ u ∈ S.erase v, (#(out u) : ℝ) ^ 2 :=
        sum_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.1 hu).1]
      rw [e]
      have := budget_step H.pos m _ (degree_le hl hv) (by rw [← hS]; exact hdeg)
      linarith

/-- The edges in a set `S` with three colours can be oriented so that the squares of the
out-degrees add up to at most `13122 K⁶`. Here `out u` contains the heads of the edges that
leave `u`. -/
theorem exists_orientation {S : Finset V} {l : Fin 4} (hl : H.Avoids S l) :
    ∃ out : V → Finset V, (∀ u ∈ S, ∀ v ∈ S, H.G.Adj u v → v ∈ out u ∨ u ∈ out v) ∧
      ∑ u ∈ S, #(out u) ^ 2 ≤ 13122 * H.K ^ 6 := by
  obtain ⟨out, h1, h2⟩ := exists_orientation_aux #S S rfl hl
  exact ⟨out, h1, by exact_mod_cast h2.trans (budget_le H.pos _)⟩

end Host

end FourColours
