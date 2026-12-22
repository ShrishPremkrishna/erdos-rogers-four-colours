import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Colourings of a five-clique without a one-coloured triangle

`c x y` is the colour of the pair `x, y`. Nothing here depends on the number of colours.
-/

open Finset

namespace FourColours

variable {V κ : Type*}

/-- `x, y, a, b, z` is a cycle in colour `i` whose five diagonals have colour `j`. -/
structure Pentagon (c : V → V → κ) (i j : κ) (x y a b z : V) : Prop where
  xy : c x y = i
  ya : c y a = i
  ab : c a b = i
  bz : c b z = i
  zx : c z x = i
  xa : c x a = j
  az : c a z = j
  zy : c z y = j
  yb : c y b = j
  bx : c b x = j

variable [DecidableEq V]

/-- There is no triangle of one colour in `T`. -/
def NoTriangle (c : V → V → κ) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → y ≠ z → x ≠ z → ¬(c x y = c y z ∧ c y z = c x z)

/-- The case of five vertices of Claim 4.8 of Liu, Luo and Ouyang. Here `pref` is arbitrary. -/
theorem exists_triple (c : V → V → κ) (symm : ∀ x y, c x y = c y x) (pref : V → κ)
    (T : Finset V) (hT : #T = 5) (tri : NoTriangle c T) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ c x y ≠ pref x ∧ c z x ≠ c z y := by
  by_contra! H
  -- Some edge does not have the preferred colour of one of its ends.
  obtain ⟨x, hx, y, hy, hxy, hp⟩ : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ c x y ≠ pref x := by
    by_contra! h
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (by omega : 2 < #T)
    have := tri x hx y hy z hz hxy hyz hxz
    have := h x hx y hy hxy
    have := h x hx z hz hxz
    have := h y hy x hx hxy.symm
    have := h y hy z hz hyz
    grind
  have hc : #((T.erase x).erase y) = 3 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hT]
  obtain ⟨u, v, w, huv, huw, hvw, hE⟩ := card_eq_three.1 hc
  have mem : ∀ t, t = u ∨ t = v ∨ t = w → t ∈ T ∧ t ≠ x ∧ t ≠ y := by
    intro t ht
    have : t ∈ (T.erase x).erase y := by rw [hE]; simpa using ht
    simp only [mem_erase] at this
    tauto
  -- Each further vertex sends one colour to `x` and `y`, and it is its preferred colour.
  have e : ∀ t, t = u ∨ t = v ∨ t = w → c t x = c t y ∧ c t x = pref t := by
    intro t ht
    obtain ⟨hT, htx, hty⟩ := mem t ht
    have h1 := H x hx y hy t hT hxy htx hty hp
    refine ⟨h1, by_contra fun h2 => ?_⟩
    have h3 := H t hT x hx y hy htx (Ne.symm hty) hxy.symm h2
    have h4 := tri x hx y hy t hT hxy (Ne.symm hty) (Ne.symm htx)
    grind
  -- For two of them these colours agree.
  have same : ∀ s t, (s = u ∨ s = v ∨ s = w) → (t = u ∨ t = v ∨ t = w) → s ≠ t →
      pref s = pref t := by
    intro s t hs ht hst
    obtain ⟨hsT, hsx, hsy⟩ := mem s hs
    obtain ⟨htT, htx, hty⟩ := mem t ht
    have := e s hs
    have := e t ht
    by_contra hne
    by_cases h : c s t = pref s
    · have := H t htT s hsT x hx hst.symm htx.symm hsx.symm (by rw [symm]; grind)
      have := symm x s
      have := symm x t
      grind
    · have := H s hsT t htT x hx hst hsx.symm htx.symm h
      have := symm x s
      have := symm x t
      grind
  have big : ∀ s t r, (s = u ∨ s = v ∨ s = w) → (t = u ∨ t = v ∨ t = w) →
      (r = u ∨ r = v ∨ r = w) → s ≠ t → r ≠ s → r ≠ t → c r s = c r t := by
    intro s t r hs ht hr hst hrs hrt
    obtain ⟨hsT, hsx, hsy⟩ := mem s hs
    obtain ⟨htT, htx, hty⟩ := mem t ht
    obtain ⟨hrT, hrx, hry⟩ := mem r hr
    refine H s hsT t htT r hrT hst hrs hrt fun h => ?_
    have := e s hs
    have := e t ht
    have := same s t hs ht hst
    have := tri s hsT t htT x hx hst htx hsx
    grind
  have h1 := big u v w (by simp) (by simp) (by simp) huv huw.symm hvw.symm
  have h2 := big v w u (by simp) (by simp) (by simp) hvw huv huw
  have h3 := tri u (mem u (by simp)).1 v (mem v (by simp)).1 w (mem w (by simp)).1 huv hvw huw
  have := symm w u
  have := symm w v
  grind

/-- The colours of the ten edges, when every vertex sends each of two colours to two others. -/
lemma pentagon_colours {xy xz xa xb yz ya yb za zb ab : κ} (h1 : xy = xz) (h2 : xa = xb)
    (h3 : xy ≠ xa) (t1 : ¬(xy = yz ∧ yz = xz)) (t2 : ¬(xa = ab ∧ ab = xb))
    (sy : (xy = yz ∧ ya = yb ∧ xy ≠ ya) ∨ (xy = ya ∧ yz = yb ∧ xy ≠ yz) ∨
      (xy = yb ∧ yz = ya ∧ xy ≠ yz))
    (sz : (xz = yz ∧ za = zb ∧ xz ≠ za) ∨ (xz = za ∧ yz = zb ∧ xz ≠ yz) ∨
      (xz = zb ∧ yz = za ∧ xz ≠ yz))
    (sa : (xa = ya ∧ za = ab ∧ xa ≠ za) ∨ (xa = za ∧ ya = ab ∧ xa ≠ ya) ∨
      (xa = ab ∧ ya = za ∧ xa ≠ ya)) :
    (ya = xy ∧ ab = xy ∧ zb = xy ∧ za = xa ∧ yz = xa ∧ yb = xa) ∨
      (yb = xy ∧ ab = xy ∧ za = xy ∧ zb = xa ∧ yz = xa ∧ ya = xa) := by
  subst h1 h2
  rcases sy with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases sz with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rcases sa with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> grind

/-- If no vertex sees three colours, then the colouring is a pair of complementary pentagons. -/
theorem pentagon_of_two (c : V → V → κ) (symm : ∀ x y, c x y = c y x)
    (T : Finset V) (hT : #T = 5) (tri : NoTriangle c T)
    (two : ∀ v ∈ T, ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, v ≠ p → v ≠ q → v ≠ r → p ≠ q → p ≠ r → q ≠ r →
      c v p = c v q ∨ c v p = c v r ∨ c v q = c v r) :
    ∃ i j x y a b z, i ≠ j ∧ T = {x, y, a, b, z} ∧ Pentagon c i j x y a b z := by
  -- No vertex sends one colour to three others.
  have no3 : ∀ v ∈ T, ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, v ≠ p → v ≠ q → v ≠ r → p ≠ q → p ≠ r → q ≠ r →
      ¬(c v p = c v q ∧ c v q = c v r) := by
    intro v hv p hp q hq r hr hvp hvq hvr hpq hpr hqr h
    have h1 := tri v hv p hp q hq hvp hpq hvq
    have h2 := tri v hv p hp r hr hvp hpr hvr
    have h3 := tri v hv q hq r hr hvq hqr hvr
    have h4 := tri p hp q hq r hr hpq hqr hpr
    have h5 := two p hp v hv q hq r hr hvp.symm hpq hpr hvq hvr hqr
    have h6 := two q hq v hv p hp r hr hvq.symm hpq.symm hqr hvp hvr hpr
    have := symm p v
    have := symm q v
    have := symm q p
    grind
  -- So each vertex sends two colours, each to two others.
  have split : ∀ v ∈ T, ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, ∀ s ∈ T, v ≠ p → v ≠ q → v ≠ r → v ≠ s →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      (c v p = c v q ∧ c v r = c v s ∧ c v p ≠ c v r) ∨
      (c v p = c v r ∧ c v q = c v s ∧ c v p ≠ c v q) ∨
      (c v p = c v s ∧ c v q = c v r ∧ c v p ≠ c v q) := by
    intro v hv p hp q hq r hr s hs hvp hvq hvr hvs hpq hpr hps hqr hqs hrs
    have := two v hv p hp q hq r hr hvp hvq hvr hpq hpr hqr
    have := two v hv p hp q hq s hs hvp hvq hvs hpq hps hqs
    have := two v hv p hp r hr s hs hvp hvr hvs hpr hps hrs
    have := no3 v hv p hp q hq r hr hvp hvq hvr hpq hpr hqr
    have := no3 v hv p hp q hq s hs hvp hvq hvs hpq hps hqs
    have := no3 v hv p hp r hr s hs hvp hvr hvs hpr hps hrs
    have := no3 v hv q hq r hr s hs hvq hvr hvs hqr hqs hrs
    grind
  obtain ⟨x, hx⟩ : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hE⟩ :=
    card_eq_four.1 (by rw [card_erase_of_mem hx, hT] : #(T.erase x) = 4)
  have hTe : T = {x, p, q, r, s} := by rw [← insert_erase hx, hE]
  have mem : ∀ t, t = p ∨ t = q ∨ t = r ∨ t = s → t ∈ T ∧ x ≠ t := by
    intro t ht
    have : t ∈ T.erase x := by rw [hE]; simpa using ht
    exact ⟨(mem_erase.1 this).2, (mem_erase.1 this).1.symm⟩
  -- The main step, from a known split at `x`.
  have main : ∀ y ∈ T, ∀ z ∈ T, ∀ a ∈ T, ∀ b ∈ T, x ≠ y → x ≠ z → x ≠ a → x ≠ b → y ≠ z → y ≠ a →
      y ≠ b → z ≠ a → z ≠ b → a ≠ b → c x y = c x z → c x a = c x b → c x y ≠ c x a →
      Pentagon c (c x y) (c x a) x y a b z ∨ Pentagon c (c x y) (c x a) x y b a z := by
    intro y hy z hz a ha b hb hxy hxz hxa hxb hyz hya hyb hza hzb hab h1 h2 h3
    have sy := split y hy x hx z hz a ha b hb hxy.symm hyz hya hyb hxz hxa hxb hza hzb hab
    have sz := split z hz x hx y hy a ha b hb hxz.symm hyz.symm hza hzb hxy hxa hxb hya hyb hab
    have sa := split a ha x hx y hy z hz b hb hxa.symm hya.symm hza.symm hab hxy hxz hxb hyz hyb hzb
    have t1 := tri x hx y hy z hz hxy hyz hxz
    have t2 := tri x hx a ha b hb hxa hab hxb
    have s := symm
    rw [s y x] at sy
    rw [s z x, s z y] at sz
    rw [s a x, s a y, s a z] at sa
    rcases pentagon_colours h1 h2 h3 t1 t2 sy sz sa with ⟨e1, e2, e3, e4, e5, e6⟩ |
      ⟨e1, e2, e3, e4, e5, e6⟩
    · left
      exact ⟨rfl, e1, e2, (s b z).trans e3, (s z x).trans h1.symm, rfl, (s a z).trans e4,
        (s z y).trans e5, e6, (s b x).trans h2.symm⟩
    · right
      exact ⟨rfl, e1, (s b a).trans e2, (s a z).trans e3, (s z x).trans h1.symm, h2.symm,
        (s b z).trans e4, (s z y).trans e5, e6, s a x⟩
  obtain ⟨hp, xp⟩ := mem p (by simp)
  obtain ⟨hq, xq⟩ := mem q (by simp)
  obtain ⟨hr, xr⟩ := mem r (by simp)
  obtain ⟨hs, xs⟩ := mem s (by simp)
  rcases split x hx p hp q hq r hr s hs xp xq xr xs hpq hpr hps hqr hqs hrs with h | h | h
  · rcases main p hp q hq r hr s hs xp xq xr xs hpq hpr hps hqr hqs hrs h.1 h.2.1 h.2.2 with P | P
    · exact ⟨_, _, _, _, _, _, _, h.2.2, by rw [hTe]; ext t; simp only [mem_insert, mem_singleton]; tauto, P⟩
    · exact ⟨_, _, _, _, _, _, _, h.2.2, by rw [hTe]; ext t; simp only [mem_insert, mem_singleton]; tauto, P⟩
  · rcases main p hp r hr q hq s hs xp xr xq xs hpr hpq hps hqr.symm hrs hqs h.1 h.2.1 h.2.2
      with P | P
    · exact ⟨_, _, _, _, _, _, _, h.2.2, by rw [hTe]; ext t; simp only [mem_insert, mem_singleton]; tauto, P⟩
    · exact ⟨_, _, _, _, _, _, _, h.2.2, by rw [hTe]; ext t; simp only [mem_insert, mem_singleton]; tauto, P⟩
  · rcases main p hp s hs q hq r hr xp xs xq xr hps hpq hpr hqs.symm hrs.symm hqr h.1 h.2.1 h.2.2
      with P | P
    · exact ⟨_, _, _, _, _, _, _, h.2.2, hTe, P⟩
    · exact ⟨_, _, _, _, _, _, _, h.2.2, by rw [hTe]; ext t; simp only [mem_insert, mem_singleton]; tauto, P⟩

/-- `v` sends different colours to `p` and `q`. -/
def Two (c : V → V → κ) (v p q : V) : Prop := c v p ≠ c v q

/-- `v` sends three different colours to `p`, `q` and `r`. -/
def Three (c : V → V → κ) (v p q r : V) : Prop :=
  c v p ≠ c v q ∧ c v p ≠ c v r ∧ c v q ≠ c v r

omit [DecidableEq V] in
/-- In a triangle some vertex sees two colours. -/
lemma NoTriangle.two {c : V → V → κ} (symm : ∀ x y, c x y = c y x) {T : Finset V}
    (tri : NoTriangle c T) {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) : Two c x y z ∨ Two c y x z ∨ Two c z x y := by
  have h := tri x hx y hy z hz hxy hyz hxz
  by_contra! h'
  obtain ⟨h1, h2, h3⟩ := h'
  unfold Two at h1 h2
  push Not at h1 h2
  exact h ⟨(symm x y).trans h2, (h2.symm.trans (symm y x)).trans h1⟩

/-- The conclusion of `order_of_three`. -/
def Ordered (c : V → V → κ) (T : Finset V) : Prop :=
  ∃ v₁ v₂ v₃ v₄ v₅, T = {v₁, v₂, v₃, v₄, v₅} ∧ Two c v₃ v₁ v₂ ∧
    (Two c v₄ v₁ v₂ ∨ Two c v₄ v₁ v₃ ∨ Two c v₄ v₂ v₃) ∧
    (Three c v₅ v₁ v₂ v₃ ∨ Three c v₅ v₁ v₂ v₄ ∨ Three c v₅ v₁ v₃ v₄ ∨ Three c v₅ v₂ v₃ v₄)

/-- Here `w` is fourth and `v` is last, and the triangle `x, y, z` provides the third. -/
lemma ordered_of_fourth {c : V → V → κ} {T : Finset V} {x y z w v : V}
    (hT : T = {x, y, z, w, v}) (h3 : Two c x y z ∨ Two c y x z ∨ Two c z x y)
    (h4 : Two c w x y) (h5 : Three c v x y w) : Ordered c T := by
  obtain ⟨a, b, d⟩ := h5
  rcases h3 with h | h | h
  · exact ⟨y, z, x, w, v, by rw [hT, insert_comm x y, insert_comm x z], h,
      Or.inr (Or.inl (Ne.symm h4)), Or.inr (Or.inr (Or.inl ⟨a.symm, d, b⟩))⟩
  · exact ⟨x, z, y, w, v, by rw [hT, insert_comm y z], h, Or.inr (Or.inl h4),
      Or.inr (Or.inr (Or.inl ⟨a, b, d⟩))⟩
  · exact ⟨x, y, z, w, v, hT, h, Or.inl h4, Or.inr (Or.inl ⟨a, b, d⟩)⟩

/-- If some vertex sees three colours, the vertices can be ordered so that it comes last, and the
third and the fourth see two colours among their predecessors. -/
theorem order_of_three (c : V → V → κ) (symm : ∀ x y, c x y = c y x)
    (T : Finset V) (hT : #T = 5) (tri : NoTriangle c T)
    (three : ∃ v ∈ T, ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      Three c v p q r) : Ordered c T := by
  obtain ⟨v, hv, p, hp, q, hq, r, hr, hvp, hvq, hvr, hpq, hpr, hqr, a, b, d⟩ := three
  have e1 := card_erase_of_mem hv
  have e2 := card_erase_of_mem (mem_erase.2 ⟨hvp.symm, hp⟩)
  have e3 := card_erase_of_mem (mem_erase.2 ⟨hpq.symm, mem_erase.2 ⟨hvq.symm, hq⟩⟩)
  have e4 := card_erase_of_mem
    (mem_erase.2 ⟨hqr.symm, mem_erase.2 ⟨hpr.symm, mem_erase.2 ⟨hvr.symm, hr⟩⟩⟩)
  obtain ⟨s, hs⟩ := card_eq_one.1 (by omega : #((((T.erase v).erase p).erase q).erase r) = 1)
  have hs' : s ∈ (((T.erase v).erase p).erase q).erase r := by rw [hs]; exact mem_singleton_self s
  obtain ⟨hsr, hsq, hsp, hsv, hsT⟩ := by simpa only [mem_erase] using hs'
  have hTe : T = {p, q, r, s, v} := by
    ext t
    have : t ∈ (((T.erase v).erase p).erase q).erase r ↔ t = s := by rw [hs, mem_singleton]
    simp only [mem_erase] at this
    simp only [mem_insert, mem_singleton]
    constructor
    · intro ht
      by_cases h1 : t = p
      · exact Or.inl h1
      by_cases h2 : t = q
      · exact Or.inr (Or.inl h2)
      by_cases h3 : t = r
      · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h5 : t = v
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
      exact Or.inr (Or.inr (Or.inr (Or.inl (this.1 ⟨h3, h2, h1, h5, ht⟩))))
    · rintro (h | h | h | h | h) <;> rw [h] <;> assumption
  rcases tri.two symm hp hq hr hpq hqr hpr with h | h | h
  · exact ordered_of_fourth (x := q) (y := r) (z := s) (w := p) (v := v)
      (by rw [hTe, insert_comm p q, insert_comm p r, insert_comm p s])
      (tri.two symm hq hr hsT hqr hsr.symm hsq.symm) h ⟨d, a.symm, b.symm⟩
  · exact ordered_of_fourth (x := p) (y := r) (z := s) (w := q) (v := v)
      (by rw [hTe, insert_comm q r, insert_comm q s])
      (tri.two symm hp hr hsT hpr hsr.symm hsp.symm) h ⟨b, a, d.symm⟩
  · exact ordered_of_fourth (x := p) (y := q) (z := s) (w := r) (v := v)
      (by rw [hTe, insert_comm r s])
      (tri.two symm hp hq hsT hpq hsq.symm hsp.symm) h ⟨a, b, d⟩

end FourColours
