module

public import Mathlib

@[expose] public section

namespace KPW2003.Shortfall

-- In (56) q only measures a possible excess. It never selects a class
-- or changes a full-class price.
set_option maxHeartbeats 1800000 in
theorem excess_bounds {m s z L h n₁ X η v g ι : ℚ}
    (hs : 3 ≤ s) (hz : 3 ≤ z) (hh : h ≤ m) (hn : 0 ≤ n₁)
    (he : η + m + 1 = X + v + z) (heh : η + 2 ≤ h) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hx : X + v + g + z + 1 ≤ m + L) (hbudget : g + z + 1 ≤ m)
    (hi : ι = 0 ∨ ι = 1 ∧ m ≤ 2 * g + 1)
    (hl : 2 * L + 1 ≤ 3 * z) (hr : L * (s - 1) + 1 ≤ z * s)
    (hb : z + 1 + L ≤ m + n₁) :
    let θ := X + η + (ι - 1) * m
    let q := max 0 (θ - m)
    θ ≤ 2 * L - z - 2 ∧ q ≤ n₁ ∧ (s - 1) * q ≤ z - 1 := by
  let θ := X + η + (ι - 1) * m
  have ht : θ ≤ 2 * L - z - 2 := by
    unfold θ
    rcases hi with h0 | ⟨h1, hbig⟩
    · rw [h0]
      linarith only [he, hv, hg, hx]
    rw [h1]
    linarith only [he, hv, hx, hbig]
  have hq1 : max 0 (θ - m) ≤ n₁ := max_le hn (by linarith only [ht, hl, hb, hz])
  refine ⟨ht, hq1, ?_⟩
  change (s - 1) * max 0 (θ - m) ≤ z - 1
  rcases le_or_gt θ m with hsmall | hlarge
  · rw [max_eq_left (sub_nonpos.mpr hsmall), mul_zero]
    linarith only [hz]
  have h0 : ι = 0 := by
    rcases hi with hi | ⟨_, hbig⟩
    · exact hi
    linarith only [hlarge, ht, hl, hbudget, hbig]
  have hq : θ - m ≤ L - z := by
    unfold θ
    rw [h0]
    linarith only [he, heh, hh, hv, hg, hx]
  rw [max_eq_right (sub_nonneg.mpr hlarge.le)]
  linarith only [hr, mul_le_mul_of_nonneg_left hq (show 0 ≤ s - 1 by linarith only [hs])]

-- The gain b - min b (ms) from a single edge pays for the unbounded
-- part of b. The omission term then pays for all the two-edge stars.
set_option maxHeartbeats 1800000 in
theorem eliminate {m b s z h n₁ n₂ M θ : ℚ}
    (hm : 0 < m) (hh : h ≤ m) (h1 : 0 ≤ n₁) (h2 : 0 ≤ n₂)
    (hmb : m ≤ b) (hM : 0 ≤ M) (halt : b = m ∨ b ≤ M)
    (hb : z + 1 + n₂ ≤ m)
    (hq : max 0 (θ - m) ≤ n₁) (hqz : (s - 1) * max 0 (θ - m) ≤ z - 1) :
    let P := b + m + h
    P * θ - (P - (1 + min b (m * s))) * n₁ -
        (if b = m then 2 * max 0 (P - 2 * (b + 2)) * n₂ else 0) - m * M ≤
      (2 * m + h) * θ - (m + h - 1) * n₁ - (h - 4) * n₂ := by
  dsimp only
  by_cases he : b = m
  · rw [ite_eq_left he]
    subst b
    have hstar : h - 4 ≤ 2 * max 0 (m + m + h - 2 * (m + 2)) := by
      linarith only [le_max_left (0 : ℚ) (m + m + h - 2 * (m + 2)),
        le_max_right (0 : ℚ) (m + m + h - 2 * (m + 2))]
    linarith only [mul_le_mul_of_nonneg_right hstar h2, mul_nonneg hm.le hM,
      mul_le_mul_of_nonneg_right (min_le_left m (m * s)) h1]
  rw [ite_eq_right he]
  let q := max 0 (θ - m)
  change q ≤ n₁ at hq
  change (s - 1) * q ≤ z - 1 at hqz
  let extra := b - min b (m * s)
  have hx : 0 ≤ extra := sub_nonneg.mpr (min_le_left ..)
  have hprice : b - m ≤ m * (s - 1) + extra := by
    unfold extra
    linarith only [min_le_right b (m * s)]
  have hfirst : (b - m) * θ - extra * n₁ - m * M ≤
      -m * m + (b - m) * q - extra * n₁ := by
    have ht : θ ≤ m + q := by linarith only [show θ - m ≤ q from le_max_right ..]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hmb),
      mul_le_mul_of_nonneg_left (halt.resolve_left he) hm.le]
  have hsecond : (b - m) * q - extra * n₁ ≤ m * ((s - 1) * q) := by
    linarith only [mul_le_mul_of_nonneg_right hprice (show 0 ≤ q from le_max_left ..),
      mul_le_mul_of_nonneg_left hq hx]
  have hlast : (b - m) * θ - extra * n₁ - m * M ≤ -m * n₂ := by
    linarith only [hfirst, hsecond, mul_le_mul_of_nonneg_left hqz hm.le,
      mul_le_mul_of_nonneg_left hb hm.le, hm.le]
  unfold extra at hlast
  linarith only [hlast, mul_le_mul_of_nonneg_right (show h - 4 ≤ m by linarith only [hh]) h2]

-- The final count, with weights h and m-h instead of h/m and 1-h/m.
set_option maxHeartbeats 1800000 in
theorem final_count {m z L c h n₁ n₂ θ : ℚ}
    (hm : 0 < m) (hz : 3 ≤ z) (hl : 2 * L + 1 ≤ 3 * z)
    (hn : n₁ + n₂ ≤ L) (h2 : 0 ≤ n₂)
    (hs : 3 * L ≤ c + 2 * n₁ + n₂) (hb : z + 1 + n₂ ≤ m)
    (hh : 3 ≤ h) (hh' : h ≤ m) (ht : θ ≤ 2 * L - z - 2) :
    (2 * m + h) * θ - (m + h - 1) * n₁ - (h - 4) * n₂ < m * (2 * (z - 1) + c) := by
  have hs' : 2 * L ≤ c + n₁ := by linarith only [hs, hn]
  have hmix : (2 * m + h) * L ≤ m * c + (m + h) * n₁ + h * n₂ := by
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ h by linarith only [hh]),
      mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hh')]
  have hfrac : n₁ + 4 * n₂ < 4 * m := by linarith only [hn, h2, hl, hb, hz]
  by_contra! hi
  have hgap : m * (2 * z - 6) < (2 * m + h) * (θ - L) := by
    linarith only [hi, hmix, hfrac]
  have hpos : 0 < θ - L := by
    by_contra! hn'
    have hleft := mul_nonneg hm.le (show 0 ≤ 2 * z - 6 by linarith only [hz])
    exact hgap.not_ge ((mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * m + h by linarith only [hm, hh]) hn').trans hleft)
  have hstrict : 2 * z - 6 < 3 * (θ - L) := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [hgap, mul_le_mul_of_nonneg_right hh' hpos.le]
  linarith only [hstrict, ht, hl, hz]

theorem bound :
  ∀ (m b s z L c h n₁ n₂ M X η v g ι : ℚ),
    0 < m → 3 ≤ s → 3 ≤ z → h ≤ m → 0 ≤ n₁ → 0 ≤ n₂ →
    m ≤ b → 0 ≤ M → (b = m ∨ b ≤ M) →
    1 ≤ η → η + m + 1 = X + v + z → η + 2 ≤ h → 0 ≤ v → 0 ≤ g →
    X + v + g + z + 1 ≤ m + L → g + z + 1 ≤ m → (ι = 0 ∨ ι = 1 ∧ m ≤ 2 * g + 1) →
    2 * L + 1 ≤ 3 * z → L * (s - 1) + 1 ≤ z * s →
    n₁ + n₂ ≤ L → 3 * L ≤ c + 2 * n₁ + n₂ → z + 1 + L ≤ m + n₁ →
    let θ := X + η + (ι - 1) * m
    let q := max 0 (θ - m)
    let P := b + m + h
    let saving₁ := (P - (1 + min b (m * s))) * n₁
    let saving₂ := if b = m then 2 * max 0 (P - 2 * (b + 2)) * n₂ else 0
    let common := (2 * m + h) * θ - (m + h - 1) * n₁ - (h - 4) * n₂
    θ ≤ 2 * L - z - 2 ∧ q ≤ n₁ ∧ (s - 1) * q ≤ z - 1 ∧
      P * θ - saving₁ - saving₂ - m * M ≤ common ∧ common < m * (2 * (z - 1) + c) := by
  intro m b s z L c h n₁ n₂ M X η v g ι hm hs hz hh' h1 h2 hmb hM halt
    hη he heh hv hg hx hbudget hi hl hr hn hnodes hb
  have hh : 3 ≤ h := by linarith only [hη, heh]
  have hb' : z + 1 + n₂ ≤ m := by linarith only [hb, hn]
  obtain ⟨ht, hq, hqz⟩ := excess_bounds hs hz hh' h1 he heh hv hg hx hbudget hi hl hr hb
  exact ⟨ht, hq, hqz, eliminate hm hh' h1 h2 hmb hM halt hb' hq hqz,
    final_count hm hz hl hn h2 hnodes hb' hh hh' ht⟩

end KPW2003.Shortfall
