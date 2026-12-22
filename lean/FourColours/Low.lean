import FourColours.Alteration
import FourColours.Patterns
import FourColours.Host

/-!
# A vertex of low degree in every set with three colours
-/

open Finset

namespace FourColours

namespace Host

open Classical

variable {V : Type*} {H : Host V}

/-- A five-clique has no one-coloured triangle. -/
lemma noTriangle {T : Finset V} (hT : H.G.IsNClique 5 T) : NoTriangle H.c T :=
  fun x hx y hy z hz hxy hyz hxz =>
    H.tri x y z (hT.isClique hx hy hxy) (hT.isClique hy hz hyz) (hT.isClique hx hz hxz)

/-- If the edges inside `S` have three colours, then some vertex of `S` has at most
`729 K⁴ / |S|` neighbours in `S`. -/
theorem exists_low_degree {S : Finset V} {l : Fin 4} (hl : H.Avoids S l) (hS : S.Nonempty) :
    ∃ v ∈ S, #(S.filter fun x => H.G.Adj v x) * #S ≤ 729 * H.K ^ 4 := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun v => #(S.filter fun x => H.G.Adj v x)) hS
  refine ⟨v, hv, ?_⟩
  set D := #(S.filter fun x => H.G.Adj v x) with hD
  -- the preferred colour of `x` is one of largest degree
  have hpref : ∀ x, ∃ i, ∀ k, #(S.filter fun y => H.G.Adj x y ∧ H.c x y = k) ≤
      #(S.filter fun y => H.G.Adj x y ∧ H.c x y = i) := fun x => by
    obtain ⟨i, -, hi⟩ := exists_max_image univ
      (fun k => #(S.filter fun y => H.G.Adj x y ∧ H.c x y = k)) univ_nonempty
    exact ⟨i, fun k => hi k (mem_univ k)⟩
  choose pref hpref using hpref
  set A : V → Finset V := fun x => S.filter fun y => H.G.Adj x y ∧ H.c x y = pref x with hA
  set B : V → Finset V := fun x => S.filter fun y => H.G.Adj x y ∧ H.c x y ≠ pref x with hB
  have hAD : ∀ x ∈ S, D ≤ 3 * #(A x) := by
    intro x hx
    refine (hmin x hx).trans ?_
    have cover : S.filter (fun y => H.G.Adj x y) ⊆ (univ.filter fun k => k ≠ l).biUnion
        fun k => S.filter fun y => H.G.Adj x y ∧ H.c x y = k := by
      intro y hy
      rw [mem_filter] at hy
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨H.c x y, hl x hx y hy.1 hy.2, hy.1, hy.2, rfl⟩
    have three : ∀ l : Fin 4, #(univ.filter fun k => k ≠ l) = 3 := by decide
    calc _ ≤ _ := card_le_card cover
      _ ≤ #(univ.filter fun k => k ≠ l) * #(A x) :=
        card_biUnion_le_card_mul _ _ _ fun k _ => hpref x k
      _ = 3 * #(A x) := by rw [three]
  -- `x` with a preferred and a nonpreferred neighbour, counted in two ways
  have wedge : ∑ x ∈ S, #(A x) * #(B x) ≤ #S * #S * (6 * H.K) := by
    calc ∑ x ∈ S, #(A x) * #(B x)
        = ∑ x ∈ S, #((S ×ˢ S).filter fun q => q.1 ∈ A x ∧ q.2 ∈ B x) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← card_product]
          congr 1
          ext ⟨p, q⟩
          simp only [hA, hB, mem_product, mem_filter]
          tauto
      _ = ∑ q ∈ S ×ˢ S, #(S.filter fun x => q.1 ∈ A x ∧ q.2 ∈ B x) := by
          simp_rw [card_filter]
          exact sum_comm
      _ ≤ ∑ q ∈ S ×ˢ S, 6 * H.K := by
          refine sum_le_sum fun q hq => ?_
          rw [mem_product] at hq
          refine (card_le_card fun x hx => ?_).trans (card_two_le hl hq.1 hq.2)
          simp only [hA, hB, mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1.2.1, hx.2.2.2.1, fun h => hx.2.2.2.2 (h ▸ hx.2.1.2.2)⟩
      _ = #S * #S * (6 * H.K) := by rw [sum_const, card_product, smul_eq_mul]
  have pairs : D * ∑ x ∈ S, #(B x) ≤ 3 * (#S * #S * (6 * H.K)) := by
    calc D * ∑ x ∈ S, #(B x) = ∑ x ∈ S, D * #(B x) := mul_sum _ _ _
      _ ≤ ∑ x ∈ S, 3 * (#(A x) * #(B x)) := sum_le_sum fun x hx => by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (hAD x hx)
      _ = 3 * ∑ x ∈ S, #(A x) * #(B x) := (mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ wedge
  -- the triples that hit every five-clique
  set R : Finset (V × V × V) := (S ×ˢ S ×ˢ S).filter fun t =>
    t.2.1 ∈ B t.1 ∧ H.G.Adj t.2.2 t.1 ∧ H.G.Adj t.2.2 t.2.1 ∧ H.c t.2.2 t.1 ≠ H.c t.2.2 t.2.1 with hR
  have hRcard : #R ≤ (∑ x ∈ S, #(B x)) * (6 * H.K) := by
    have : R ⊆ S.biUnion fun x => (B x).biUnion fun y =>
        (S.filter fun z => H.G.Adj z x ∧ H.G.Adj z y ∧ H.c z x ≠ H.c z y).image fun z => (x, y, z) := by
      rintro ⟨x, y, z⟩ ht
      simp only [hR, mem_filter, mem_product] at ht
      simp only [mem_biUnion, mem_image, mem_filter]
      exact ⟨x, ht.1.1, y, ht.2.1, z, ⟨ht.1.2.2, ht.2.2⟩, rfl⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    rw [sum_mul]
    refine sum_le_sum fun x hx => card_biUnion_le_card_mul _ _ _ fun y hy => ?_
    exact card_image_le.trans (card_two_le hl hx (mem_filter.1 hy).1)
  have hDR : D * #R ≤ 108 * #S ^ 2 * H.K ^ 2 := by
    calc D * #R ≤ D * ((∑ x ∈ S, #(B x)) * (6 * H.K)) := Nat.mul_le_mul_left _ hRcard
      _ = D * (∑ x ∈ S, #(B x)) * (6 * H.K) := by ring
      _ ≤ 3 * (#S * #S * (6 * H.K)) * (6 * H.K) := Nat.mul_le_mul_right _ pairs
      _ = 108 * #S ^ 2 * H.K ^ 2 := by ring
  have hDm : D ≤ #S := card_filter_le _ _
  have hK := H.pos
  have hm : 0 < #S := hS.card_pos
  rcases lt_or_ge (2 * #S) (3 * H.K) with hlt | hge
  · -- a small set
    have h1 : D * #S ≤ #S * #S := Nat.mul_le_mul_right _ hDm
    have h2 : 4 * (#S * #S) ≤ 9 * H.K ^ 2 := by nlinarith
    have h3 : H.K ^ 2 ≤ H.K ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
    omega
  -- sampling with probability `3 K / (2 |S|)`
  have key := alteration S R (fun t => {t.1, t.2.1, t.2.2}) 3 (by norm_num)
    (by
      rintro ⟨x, y, z⟩ ht
      simp only [hR, mem_filter, mem_product] at ht
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ht.1)
    (by
      rintro ⟨x, y, z⟩ ht
      simp only [hR, hB, mem_filter, mem_product] at ht
      exact card_eq_three.2 ⟨x, y, z, ht.2.1.2.1.ne, ht.2.2.1.ne.symm, ht.2.2.2.1.ne.symm, rfl⟩)
    H.K
    (by
      intro T hT hfree
      refine Nat.cast_le.2 (H.small T fun U hU hcl => ?_)
      obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, h1, h2⟩ :=
        exists_triple H.c H.symm pref U hcl.card_eq (noTriangle hcl)
      refine hfree (x, y, z) ?_ ?_
      · simp only [hR, hB, mem_filter, mem_product]
        exact ⟨⟨hT (hU hx), hT (hU hy), hT (hU hz)⟩,
          ⟨hT (hU hy), hcl.isClique hx hy hxy, h1⟩, hcl.isClique hz hx hzx,
          hcl.isClique hz hy hzy, h2⟩
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hU hx, hU hy, hU hz⟩)
    (3 * H.K / (2 * #S)) (by positivity)
    (by
      rw [div_le_one (by positivity)]
      exact_mod_cast hge)
  have hm' : (0 : ℝ) < #S := by exact_mod_cast hm
  have hK' : (0 : ℝ) < H.K := by exact_mod_cast hK
  have hDR' : (D : ℝ) * #R ≤ 108 * #S ^ 2 * H.K ^ 2 := by exact_mod_cast hDR
  have e1 : (3 * H.K / (2 * #S) : ℝ) * #S = 3 / 2 * H.K := by field_simp
  have e2 : (#R : ℝ) * (3 * H.K / (2 * #S)) ^ 3 = 27 / 8 * #R * H.K ^ 3 / #S ^ 3 := by
    field_simp; ring
  rw [e1, e2] at key
  have k1 : (H.K : ℝ) / 2 ≤ 27 / 8 * #R * H.K ^ 3 / #S ^ 3 := by linarith
  rw [le_div_iff₀ (by positivity)] at k1
  have k2 : (4 : ℝ) * #S ^ 3 ≤ 27 * #R * H.K ^ 2 := by
    have : (H.K : ℝ) * (4 * #S ^ 3) ≤ H.K * (27 * #R * H.K ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hK'
  have k3 : (4 : ℝ) * #S ^ 2 * (D * #S) ≤ 4 * #S ^ 2 * (729 * H.K ^ 4) := by
    have a1 := mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg (α := ℝ) D)
    have a2 := mul_le_mul_of_nonneg_left hDR' (by positivity : (0 : ℝ) ≤ 27 * (H.K : ℝ) ^ 2)
    linarith
  exact_mod_cast le_of_mul_le_mul_left k3 (by positivity)

end Host

end FourColours
