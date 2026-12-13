module

public import KPW2003.CaseOne

@[expose] public section

namespace KPW2003.Census

-- The two endpoint inequalities in Case II(a), with denominators cleared.
set_option maxHeartbeats 1800000 in
theorem endpoint_contradiction {m z l C h θ n₁ n₂ : ℚ}
    (hm : 0 < m) (hz : 3 ≤ z) (hl : 2 * l + 1 ≤ 3 * z)
    (hn : n₁ + n₂ ≤ l)
    (hs : 3 * l ≤ C + 2 * n₁ + n₂) (hb : z + 1 + n₂ ≤ m)
    (hh : 3 ≤ h) (hh' : h ≤ m) (ht : θ ≤ 2 * l - z - 2)
    (ineq : m * (2 * (z - 1) + C) + (m + h - 1) * n₁ + (h - 4) * n₂ ≤
      (2 * m + h) * θ) : False := by
  have hfrac : n₁ + 4 * n₂ < 4 * m := by linarith
  by_cases he : 0 ≤ θ - n₁ - n₂
  · have hmax : 3 * θ - 2 * n₁ - n₂ + 4 ≤ 2 * (z - 1) + C := by linarith
    linarith only [ineq, hfrac, mul_le_mul_of_nonneg_right hh' he,
      mul_le_mul_of_nonneg_left hmax hm.le]
  have hmax : 2 * θ - n₁ + 4 ≤ 2 * (z - 1) + C := by linarith
  have hzero := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h by linarith) (le_of_not_ge he)
  linarith only [ineq, hfrac, hzero, mul_le_mul_of_nonneg_left hmax hm.le]

set_option maxHeartbeats 1800000 in
theorem case_two_a {m b z l C h θ n₁ n₂ M : ℚ}
    (hm : 0 < m) (hz : 3 ≤ z) (hl : 2 * l + 1 ≤ 3 * z)
    (hn : n₁ + n₂ ≤ l)
    (hs : 3 * l ≤ C + 2 * n₁ + n₂) (hb : z + 1 + n₂ ≤ m)
    (hh : 3 ≤ h) (hh' : h ≤ m) (ht : θ ≤ 2 * l - z - 2)
    (h2 : 0 ≤ n₂) (hmb : m ≤ b) (hM : 0 ≤ M) (halt : b = m ∨ b ≤ M)
    (hcase : b = m ∨ θ ≤ m)
    (ineq : m * (2 * (z - 1) + M + C) + (m + h - 1) * n₁ +
      max 0 (b + m + h - 2 * (b + 2)) * n₂ ≤ (b + m + h) * θ) : False := by
  apply endpoint_contradiction hm hz hl hn hs hb hh hh' ht
  by_cases he : b = m
  · subst b
    have hh2 : h - 4 ≤ max 0 (m + m + h - 2 * (m + 2)) :=
      le_trans (by linarith) (le_max_right ..)
    linarith only [ineq, mul_nonneg hm.le hM, mul_le_mul_of_nonneg_right hh2 h2]
  have ht' := hcase.resolve_left he
  have hM' := halt.resolve_left he
  have h3 : (h - 4) * n₂ ≤ m * m := by
    calc
      _ ≤ m * n₂ := mul_le_mul_of_nonneg_right (by linarith) h2
      _ ≤ m * m := mul_le_mul_of_nonneg_left (by linarith) hm.le
  have hn2 := mul_nonneg (le_max_left 0 (b + m + h - 2 * (b + 2))) h2
  linarith only [ineq, h3, hn2, mul_le_mul_of_nonneg_left hM' hm.le,
    mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hmb)]

-- The capacity-dependent root bound is needed here, before replacing s by 3.
set_option maxHeartbeats 1800000 in
theorem case_two_b {m b z l C h η q n₁ M s v : ℚ}
    (hm : 0 < m) (hs : 3 ≤ s) (hz : 3 ≤ z)
    (hv : 0 ≤ v) (h1 : 0 < n₁) (hn : 2 * l ≤ C + n₁)
    (hh : 3 ≤ h) (hh' : h ≤ m) (hη : η + 2 ≤ l)
    (hq : q + z + v + 1 ≤ η) (he : m + q = 2 * η - z - v + 1)
    (hr : l * (s - 1) + 1 ≤ z * s) (hb : b ≤ M)
    (ineq : m * (2 * (z - 1) + M + C) + (m + h - 1) * n₁ ≤
      (b + m + h) * m + m * s * q) : False := by
  have hlow : 2 * z - 2 + 2 * l < m + h + s * q := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [ineq, mul_pos (show 0 < h - 1 by linarith) h1,
      mul_le_mul_of_nonneg_left hb hm.le, mul_le_mul_of_nonneg_left hn hm.le]
  have hup : m + h + s * q ≤ (s + 2) * η - s * z - s * v + 4 - s := by
    linarith only [he, hh', mul_le_mul_of_nonneg_left hq (show 0 ≤ s - 2 by linarith)]
  have hsmall : l ≤ 2 * z := by
    by_contra! ht
    linarith only [hr, ht, hz, mul_le_mul_of_nonneg_right hs (show 0 ≤ l - z by linarith)]
  linarith only [hlow, hup, hr, hsmall, hs, mul_nonneg (show 0 ≤ s by linarith) hv,
    mul_le_mul_of_nonneg_left hη (show 0 ≤ s + 2 by linarith)]

end KPW2003.Census
