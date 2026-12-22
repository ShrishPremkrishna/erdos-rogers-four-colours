import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Random sampling with deletions

The expectation over a random subset is written as a sum over all subsets, weighted by
`p ^ |S| * (1 - p) ^ |A \ S|`.
-/

open Finset

namespace FourColours

variable {V ι : Type*} [DecidableEq V]

/-- A random subset of `A` contains a given set `E ⊆ A` with probability `p ^ |E|`. -/
lemma sum_weight_superset (p : ℝ) (A E : Finset V) (hE : E ⊆ A) :
    ∑ S ∈ A.powerset, (if E ⊆ S then p ^ #S * (1 - p) ^ #(A \ S) else 0) = p ^ #E := by
  have h := Finset.prod_add (fun _ : V => p) (fun v => if v ∈ E then (0 : ℝ) else 1 - p) A
  have hl : ∏ i ∈ A, (p + if i ∈ E then (0 : ℝ) else 1 - p) = p ^ #E := by
    have : ∀ i ∈ A, (p + if i ∈ E then (0 : ℝ) else 1 - p) = if i ∈ E then p else 1 := by
      intro i _
      by_cases hi : i ∈ E <;> simp [hi]
    rw [prod_congr rfl this, prod_ite_mem, inter_eq_right.2 hE, prod_const]
  rw [← hl, h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const]
  split_ifs with hES
  · congr 1
    rw [prod_congr rfl (g := fun _ => 1 - p), prod_const]
    intro v hv
    have : v ∉ E := fun hvE => (mem_sdiff.1 hv).2 (hES hvE)
    simp [this]
  · obtain ⟨v, hvE, hvS⟩ := not_subset.1 hES
    rw [prod_eq_zero (i := v) (mem_sdiff.2 ⟨hE hvE, hvS⟩) (by simp [hvE]), mul_zero]

/-- **Alteration.** Let `R` index `k`-subsets of `A`, and suppose that every subset of `A`
containing none of them has at most `K` elements. Then `p |A| ≤ K + |R| p ^ k`. -/
theorem alteration (A : Finset V) (R : Finset ι) (e : ι → Finset V) (k : ℕ) (hk : 0 < k)
    (hsub : ∀ r ∈ R, e r ⊆ A) (hcard : ∀ r ∈ R, #(e r) = k) (K : ℝ)
    (hK : ∀ S ⊆ A, (∀ r ∈ R, ¬ e r ⊆ S) → (#S : ℝ) ≤ K)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : p * #A ≤ K + #R * p ^ k := by
  classical
  set w : Finset V → ℝ := fun S => p ^ #S * (1 - p) ^ #(A \ S) with hw
  have w0 : ∀ S, 0 ≤ w S := fun S => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have total : ∑ S ∈ A.powerset, w S = 1 := by
    simpa [hw] using sum_weight_superset p A ∅ (empty_subset _)
  have size : ∑ S ∈ A.powerset, w S * #S = p * #A := by
    have h : ∀ S ∈ A.powerset, w S * #S = ∑ v ∈ A, (if {v} ⊆ S then w S else 0) := by
      intro S hS
      simp only [singleton_subset_iff]
      rw [sum_ite_mem, inter_eq_right.2 (mem_powerset.1 hS), sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl h, sum_comm,
      sum_congr rfl fun v hv => sum_weight_superset p A {v} (singleton_subset_iff.2 hv)]
    simp [mul_comm]
  have bad : ∑ S ∈ A.powerset, w S * #{r ∈ R | e r ⊆ S} = #R * p ^ k := by
    have h : ∀ S ∈ A.powerset, w S * #{r ∈ R | e r ⊆ S} =
        ∑ r ∈ R, (if e r ⊆ S then w S else 0) := by
      intro S _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl h, sum_comm,
      sum_congr rfl fun r hr => (sum_weight_superset p A (e r) (hsub r hr)).trans
        (by rw [hcard r hr]), sum_const, nsmul_eq_mul]
  -- Delete one element of each `e r` contained in `S`.
  have key : ∀ S ∈ A.powerset, (#S : ℝ) ≤ K + #{r ∈ R | e r ⊆ S} := by
    intro S hS
    have ne : ∀ r ∈ R, (e r).Nonempty := fun r hr => card_pos.1 (by rw [hcard r hr]; exact hk)
    rcases isEmpty_or_nonempty V with hV | hV
    · have := hK S (mem_powerset.1 hS) fun r hr => hV.elim (ne r hr).choose
      have : (0 : ℝ) ≤ #{r ∈ R | e r ⊆ S} := by positivity
      linarith
    choose! g hg using ne
    set D := {r ∈ R | e r ⊆ S}.image g with hD
    have h1 : (#(S \ D) : ℝ) ≤ K := by
      refine hK _ (sdiff_subset.trans (mem_powerset.1 hS)) fun r hr h => ?_
      have hrS : e r ⊆ S := h.trans sdiff_subset
      exact (mem_sdiff.1 (h (hg r hr))).2 (mem_image_of_mem g (mem_filter.2 ⟨hr, hrS⟩))
    have h2 : (#S : ℝ) ≤ #(S \ D) + #D := by exact_mod_cast card_le_card_sdiff_add_card
    have h3 : (#D : ℝ) ≤ #{r ∈ R | e r ⊆ S} := by exact_mod_cast card_image_le
    linarith
  calc p * #A = ∑ S ∈ A.powerset, w S * #S := size.symm
    _ ≤ ∑ S ∈ A.powerset, (w S * K + w S * #{r ∈ R | e r ⊆ S}) :=
        sum_le_sum fun S hS => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (key S hS) (w0 S)
    _ = K + #R * p ^ k := by rw [sum_add_distrib, ← sum_mul, total, one_mul, bad]

end FourColours
