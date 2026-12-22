import FourColours.Orient

/-!
# The number of five-cliques

There are at most `314928 n K⁸` five-cliques that consist of two complementary pentagons, and at
most `373248 n² K⁵` others.
-/

open Finset

namespace FourColours

namespace Host

open Classical

variable {V : Type*} [Fintype V] {H : Host V}

omit [Fintype V] in
/-- Reading a pentagon from the same vertex in the other direction. -/
lemma reverse_set (x y a b z : V) : ({x, y, a, b, z} : Finset V) = {x, z, b, a, y} := by
  ext t; simp only [mem_insert, mem_singleton]; tauto

omit [Fintype V] in
/-- Reading a pentagon from the next vertex, in the other direction. -/
lemma turn_set (x y a b z : V) : ({x, y, a, b, z} : Finset V) = {y, x, z, b, a} := by
  ext t; simp only [mem_insert, mem_singleton]; tauto

omit [Fintype V] in
lemma distinct_of_card {x y a b z : V} (h : #({x, y, a, b, z} : Finset V) = 5) :
    (x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ z) ∧ (y ≠ a ∧ y ≠ b ∧ y ≠ z) ∧ (a ≠ b ∧ a ≠ z) ∧ b ≠ z := by
  have : (x ::ₘ y ::ₘ a ::ₘ b ::ₘ {z} : Multiset V).Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.1 (by simpa using h)
  simpa [and_assoc] using this

variable (H) in
/-- The neighbourhood of `x` in colour `i`. -/
noncomputable def nbhd (i : Fin 4) (x : V) : Finset V :=
  univ.filter fun y => H.G.Adj x y ∧ H.c x y = i

variable (H) in
/-- The vertex sets `{x, y, a, b, z}` for fixed `x, y, a`, where `z` leaves `y` in the orientation
at `x`, provided `y` has out-degree at most `d` there. -/
noncomputable def finish (out : Fin 4 → V → V → Finset V) (i : Fin 4) (d : ℕ) (x y a : V) :
    Finset (Finset V) :=
  (if #(out i x y) ≤ d then out i x y else ∅).biUnion fun z =>
    (if i ≠ H.c x a then H.common i (H.c x a) z x else ∅).image fun b => {x, y, a, b, z}

lemma card_finish_le (out : Fin 4 → V → V → Finset V) (i : Fin 4) (d : ℕ) (x y a : V) :
    #(H.finish out i d x y a) ≤ d * (3 * H.K ^ 2) := by
  unfold finish
  refine (card_biUnion_le_card_mul _ _ (3 * H.K ^ 2) fun z _ => ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · refine card_image_le.trans ?_
    split_ifs with h
    · exact card_common_le h z x
    · simp
  · split_ifs with h
    · exact h
    · simp

variable (H) in
/-- A family that contains every five-clique made of two pentagons. -/
noncomputable def pentagons (out : Fin 4 → V → V → Finset V) : Finset (Finset V) :=
  univ.biUnion fun i => univ.biUnion fun y => (H.nbhd i y).biUnion fun u =>
    (out i y u).biUnion fun w =>
      H.finish out i #(out i y u) u y w ∪ H.finish out i #(out i y u) w y u

lemma card_pentagons_le (out : Fin 4 → V → V → Finset V)
    (hout : ∀ i y, ∑ u ∈ H.nbhd i y, #(out i y u) ^ 2 ≤ 13122 * H.K ^ 6) :
    #(H.pentagons out) ≤ 314928 * Fintype.card V * H.K ^ 8 := by
  have h1 : ∀ i y, #((H.nbhd i y).biUnion fun u => (out i y u).biUnion fun w =>
      H.finish out i #(out i y u) u y w ∪ H.finish out i #(out i y u) w y u) ≤
      78732 * H.K ^ 8 := by
    intro i y
    calc _ ≤ ∑ u ∈ H.nbhd i y, #((out i y u).biUnion fun w =>
          H.finish out i #(out i y u) u y w ∪ H.finish out i #(out i y u) w y u) := card_biUnion_le
      _ ≤ ∑ u ∈ H.nbhd i y, 6 * H.K ^ 2 * #(out i y u) ^ 2 := by
          refine sum_le_sum fun u _ => ?_
          refine (card_biUnion_le_card_mul _ _ (2 * (#(out i y u) * (3 * H.K ^ 2)))
            fun w _ => ?_).trans (le_of_eq (by ring))
          refine (card_union_le _ _).trans ?_
          have := card_finish_le (H := H) out i #(out i y u) u y w
          have := card_finish_le (H := H) out i #(out i y u) w y u
          omega
      _ = 6 * H.K ^ 2 * ∑ u ∈ H.nbhd i y, #(out i y u) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ 6 * H.K ^ 2 * (13122 * H.K ^ 6) := Nat.mul_le_mul_left _ (hout i y)
      _ = 78732 * H.K ^ 8 := by ring
  unfold pentagons
  calc _ ≤ #(univ : Finset (Fin 4)) * (#(univ : Finset V) * (78732 * H.K ^ 8)) :=
        card_biUnion_le_card_mul _ _ _ fun i _ => card_biUnion_le_card_mul _ _ _ fun y _ => h1 i y
    _ = 314928 * Fintype.card V * H.K ^ 8 := by
        rw [card_univ, card_univ, Fintype.card_fin]; ring

/-- Start at the corner of least weight in the pentagon of colour `i`. -/
lemma mem_pentagons (out : Fin 4 → V → V → Finset V)
    (hout : ∀ i x, ∀ u ∈ H.nbhd i x, ∀ v ∈ H.nbhd i x, H.G.Adj u v →
      v ∈ out i x u ∨ u ∈ out i x v)
    {T : Finset V} (hT : H.G.IsNClique 5 T) {i j : Fin 4} (hij : i ≠ j) {x y a b z : V}
    (hTe : T = {x, y, a, b, z}) (hP : Pentagon H.c i j x y a b z) : T ∈ H.pentagons out := by
  -- the pentagons on `T` in which `z` leaves `y` at `x`
  let good : V × V × V × V × V → Prop := fun t =>
    T = {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2} ∧
      Pentagon H.c i j t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧ t.2.2.2.2 ∈ out i t.1 t.2.1
  have adj : ∀ {x y a b z : V}, T = {x, y, a, b, z} →
      (H.G.Adj x y ∧ H.G.Adj x a ∧ H.G.Adj x b ∧ H.G.Adj x z) ∧
        (H.G.Adj y a ∧ H.G.Adj y b ∧ H.G.Adj y z) ∧ (H.G.Adj a b ∧ H.G.Adj a z) ∧
          H.G.Adj b z := by
    intro x y a b z h
    obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ :=
      distinct_of_card (h ▸ hT.card_eq : #({x, y, a, b, z} : Finset V) = 5)
    have cl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → H.G.Adj u v := fun u hu v hv huv => hT.isClique hu hv huv
    have mx : x ∈ T := by simp [h]
    have my : y ∈ T := by simp [h]
    have ma : a ∈ T := by simp [h]
    have mb : b ∈ T := by simp [h]
    have mz : z ∈ T := by simp [h]
    exact ⟨⟨cl _ mx _ my h1, cl _ mx _ ma h2, cl _ mx _ mb h3, cl _ mx _ mz h4⟩,
      ⟨cl _ my _ ma h5, cl _ my _ mb h6, cl _ my _ mz h7⟩, ⟨cl _ ma _ mb h8, cl _ ma _ mz h9⟩,
      cl _ mb _ mz h10⟩
  -- the corner at `x` of a pentagon can be read in one of two directions
  have step : ∀ {x y a b z : V}, T = {x, y, a, b, z} → Pentagon H.c i j x y a b z →
      (z ∈ out i x y ∧ good (x, y, a, b, z)) ∨ (y ∈ out i x z ∧ good (x, z, b, a, y)) := by
    intro x y a b z h P
    obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := adj h
    have my : y ∈ H.nbhd i x := mem_filter.2 ⟨mem_univ _, h1, P.xy⟩
    have mz : z ∈ H.nbhd i x := mem_filter.2 ⟨mem_univ _, h4, by rw [H.symm]; exact P.zx⟩
    rcases hout i x y my z mz h7 with h' | h'
    · exact Or.inl ⟨h', h, P, h'⟩
    · refine Or.inr ⟨h', h.trans (reverse_set x y a b z), ?_, h'⟩
      have s := H.symm
      constructor
      · rw [s]; exact P.zx
      · rw [s]; exact P.bz
      · rw [s]; exact P.ab
      · rw [s]; exact P.ya
      · rw [s]; exact P.xy
      · rw [s]; exact P.bx
      · rw [s]; exact P.yb
      · rw [s]; exact P.zy
      · rw [s]; exact P.az
      · rw [s]; exact P.xa
  have ne : {t | good t}.Nonempty := by
    rcases step hTe hP with h | h
    · exact ⟨_, h.2⟩
    · exact ⟨_, h.2⟩
  obtain ⟨⟨x, y, a, b, z⟩, ⟨h, P, hz⟩, hmin⟩ :=
    (measure fun t : V × V × V × V × V => #(out i t.1 t.2.1)).wf.has_min _ ne
  simp only [] at h P hz
  have hmin' : ∀ t, good t → #(out i x y) ≤ #(out i t.1 t.2.1) := fun t ht =>
    not_lt.1 (hmin t ht)
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := adj h
  have s := H.symm
  have hxa : H.c x a = j := P.xa
  -- the corner at `y`
  have P' : Pentagon H.c i j y x z b a := by
    constructor
    · rw [s]; exact P.xy
    · rw [s]; exact P.zx
    · rw [s]; exact P.bz
    · rw [s]; exact P.ab
    · rw [s]; exact P.ya
    · rw [s]; exact P.zy
    · rw [s]; exact P.az
    · rw [s]; exact P.xa
    · rw [s]; exact P.bx
    · rw [s]; exact P.yb
  have hb : b ∈ if i ≠ H.c x a then H.common i (H.c x a) z x else ∅ := by
    rw [ite_eq_left (by rw [hxa]; exact hij)]
    refine mem_filter.2 ⟨mem_univ _, ⟨h10.symm, by rw [s]; exact P.bz⟩, h3, ?_⟩
    rw [hxa, s]; exact P.bx
  simp only [pentagons, mem_biUnion, mem_univ, true_and]
  rcases step (h.trans (turn_set x y a b z)) P' with ⟨ha, g⟩ | ⟨hx, g⟩
  · refine ⟨i, y, x, mem_filter.2 ⟨mem_univ _, h1.symm, P'.xy⟩, a, ha, mem_union_left _ ?_⟩
    refine mem_biUnion.2 ⟨z, ?_, mem_image.2 ⟨b, hb, h.symm⟩⟩
    rw [ite_eq_left (hmin' _ g)]
    exact hz
  · refine ⟨i, y, a, mem_filter.2 ⟨mem_univ _, h5, P.ya⟩, x, hx, mem_union_right _ ?_⟩
    refine mem_biUnion.2 ⟨z, ?_, mem_image.2 ⟨b, hb, h.symm⟩⟩
    rw [ite_eq_left (hmin' _ g)]
    exact hz

variable (H) in
/-- A family that contains every five-clique in which some vertex sees three colours. -/
noncomputable def others : Finset (Finset V) :=
  univ.biUnion fun v₁ => univ.biUnion fun v₂ => (H.two v₁ v₂).biUnion fun v₃ =>
    (H.two v₁ v₂ ∪ H.two v₁ v₃ ∪ H.two v₂ v₃).biUnion fun v₄ =>
      (H.three v₁ v₂ v₃ ∪ H.three v₁ v₂ v₄ ∪ H.three v₁ v₃ v₄ ∪ H.three v₂ v₃ v₄).image
        fun v₅ => {v₁, v₂, v₃, v₄, v₅}

lemma card_others_le : #H.others ≤ 373248 * Fintype.card V ^ 2 * H.K ^ 5 := by
  have h4 : ∀ v₁ v₂ v₃, #(H.two v₁ v₂ ∪ H.two v₁ v₃ ∪ H.two v₂ v₃) ≤ 108 * H.K ^ 2 := by
    intro v₁ v₂ v₃
    have := card_union_le (H.two v₁ v₂ ∪ H.two v₁ v₃) (H.two v₂ v₃)
    have := card_union_le (H.two v₁ v₂) (H.two v₁ v₃)
    have := card_two_univ_le (H := H) v₁ v₂
    have := card_two_univ_le (H := H) v₁ v₃
    have := card_two_univ_le (H := H) v₂ v₃
    omega
  have h5 : ∀ v₁ v₂ v₃ v₄,
      #(H.three v₁ v₂ v₃ ∪ H.three v₁ v₂ v₄ ∪ H.three v₁ v₃ v₄ ∪ H.three v₂ v₃ v₄) ≤
        96 * H.K := by
    intro v₁ v₂ v₃ v₄
    have := card_union_le (H.three v₁ v₂ v₃ ∪ H.three v₁ v₂ v₄ ∪ H.three v₁ v₃ v₄) (H.three v₂ v₃ v₄)
    have := card_union_le (H.three v₁ v₂ v₃ ∪ H.three v₁ v₂ v₄) (H.three v₁ v₃ v₄)
    have := card_union_le (H.three v₁ v₂ v₃) (H.three v₁ v₂ v₄)
    have := card_three_le (H := H) v₁ v₂ v₃
    have := card_three_le (H := H) v₁ v₂ v₄
    have := card_three_le (H := H) v₁ v₃ v₄
    have := card_three_le (H := H) v₂ v₃ v₄
    omega
  unfold others
  calc _ ≤ #(univ : Finset V) * (#(univ : Finset V) *
        (36 * H.K ^ 2 * (108 * H.K ^ 2 * (96 * H.K)))) := by
        refine card_biUnion_le_card_mul _ _ _ fun v₁ _ => card_biUnion_le_card_mul _ _ _ fun v₂ _ => ?_
        refine (card_biUnion_le_card_mul _ _ _ fun v₃ _ => ?_).trans
          (Nat.mul_le_mul_right _ (card_two_univ_le v₁ v₂))
        refine (card_biUnion_le_card_mul _ _ _ fun v₄ _ => ?_).trans
          (Nat.mul_le_mul_right _ (h4 v₁ v₂ v₃))
        exact card_image_le.trans (h5 v₁ v₂ v₃ v₄)
    _ = 373248 * Fintype.card V ^ 2 * H.K ^ 5 := by rw [card_univ]; ring

lemma mem_others {T : Finset V} (hT : H.G.IsNClique 5 T)
    (three : ∃ v ∈ T, ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      Three H.c v p q r) : T ∈ H.others := by
  obtain ⟨v₁, v₂, v₃, v₄, v₅, h, h3, h4, h5⟩ :=
    order_of_three H.c H.symm T hT.card_eq (noTriangle hT) three
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7⟩, ⟨d8, d9⟩, d10⟩ :=
    distinct_of_card (h ▸ hT.card_eq : #({v₁, v₂, v₃, v₄, v₅} : Finset V) = 5)
  have cl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → H.G.Adj u v := fun u hu v hv huv => hT.isClique hu hv huv
  have m1 : v₁ ∈ T := by simp [h]
  have m2 : v₂ ∈ T := by simp [h]
  have m3 : v₃ ∈ T := by simp [h]
  have m4 : v₄ ∈ T := by simp [h]
  have m5 : v₅ ∈ T := by simp [h]
  have a31 := cl _ m3 _ m1 d2.symm
  have a32 := cl _ m3 _ m2 d5.symm
  have a41 := cl _ m4 _ m1 d3.symm
  have a42 := cl _ m4 _ m2 d6.symm
  have a43 := cl _ m4 _ m3 d8.symm
  have a51 := cl _ m5 _ m1 d4.symm
  have a52 := cl _ m5 _ m2 d7.symm
  have a53 := cl _ m5 _ m3 d9.symm
  have a54 := cl _ m5 _ m4 d10.symm
  have mk2 : ∀ {v p q : V}, H.G.Adj v p → H.G.Adj v q → Two H.c v p q → v ∈ H.two p q :=
    fun a b h => mem_filter.2 ⟨mem_univ _, a, b, h⟩
  have mk3 : ∀ {v p q r : V}, H.G.Adj v p → H.G.Adj v q → H.G.Adj v r → Three H.c v p q r →
      v ∈ H.three p q r := fun a b d h => mem_filter.2 ⟨mem_univ _, a, b, d, h⟩
  refine mem_biUnion.2 ⟨v₁, mem_univ _, mem_biUnion.2 ⟨v₂, mem_univ _, mem_biUnion.2
    ⟨v₃, mk2 a31 a32 h3, mem_biUnion.2 ⟨v₄, ?_, mem_image.2 ⟨v₅, ?_, h.symm⟩⟩⟩⟩⟩
  · rcases h4 with h4 | h4 | h4
    · exact mem_union_left _ (mem_union_left _ (mk2 a41 a42 h4))
    · exact mem_union_left _ (mem_union_right _ (mk2 a41 a43 h4))
    · exact mem_union_right _ (mk2 a42 a43 h4)
  · rcases h5 with h5 | h5 | h5 | h5
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mk3 a51 a52 a53 h5)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mk3 a51 a52 a54 h5)))
    · exact mem_union_left _ (mem_union_right _ (mk3 a51 a53 a54 h5))
    · exact mem_union_right _ (mk3 a52 a53 a54 h5)

variable (H) in
/-- **The count.** There are at most `314928 n K⁸ + 373248 n² K⁵` five-cliques. -/
theorem card_cliques_le :
    #(univ.filter fun T : Finset V => H.G.IsNClique 5 T) ≤
      314928 * Fintype.card V * H.K ^ 8 + 373248 * Fintype.card V ^ 2 * H.K ^ 5 := by
  have orient : ∀ i x, ∃ out : V → Finset V,
      (∀ u ∈ H.nbhd i x, ∀ v ∈ H.nbhd i x, H.G.Adj u v → v ∈ out u ∨ u ∈ out v) ∧
        ∑ u ∈ H.nbhd i x, #(out u) ^ 2 ≤ 13122 * H.K ^ 6 := fun i x =>
    exists_orientation (avoids_of_nbhd x fun _ hy => (mem_filter.1 hy).2)
  choose out h1 h2 using orient
  have cover : (univ.filter fun T : Finset V => H.G.IsNClique 5 T) ⊆ H.pentagons out ∪ H.others := by
    intro T hT
    have hT := (mem_filter.1 hT).2
    by_cases h3 : ∃ v ∈ T, ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ p ≠ q ∧ p ≠ r ∧
        q ≠ r ∧ Three H.c v p q r
    · exact mem_union_right _ (mem_others hT h3)
    · obtain ⟨i, j, x, y, a, b, z, hij, hTe, P⟩ :=
        pentagon_of_two H.c H.symm T hT.card_eq (noTriangle hT) (by
          intro v hv p hp q hq r hr hvp hvq hvr hpq hpr hqr
          by_contra! h
          exact h3 ⟨v, hv, p, hp, q, hq, r, hr, hvp, hvq, hvr, hpq, hpr, hqr, h.1, h.2.1, h.2.2⟩)
      exact mem_union_left _ (mem_pentagons out h1 hT hij hTe P)
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (add_le_add (card_pentagons_le out h2) card_others_le)

end Host

end FourColours
