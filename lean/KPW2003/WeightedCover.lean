module

public import KPW2003.SpecGate
public import KPW2003.Payers

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Cover

-- The counting argument uses only the local output of the solo exchanges.
-- Keeping it separate from Critical also permits the numerical application.
structure Diagram (V C : Type) where
  G : SimpleGraph V
  H : Finset V
  A : Finset C
  E : Finset C
  par : C → C
  wit : C → V
  R : C → Finset V
  hit : V → Finset C
  a : ℕ
  m : ℕ
  s : ℕ
  c : ℕ
  p : ℕ

variable {V C : Type}

def Feasible (G : SimpleGraph V) (H : Finset V) (w : V → ℚ) : Prop :=
  (∀ y ∈ H, 0 ≤ w y) ∧
  (∀ T ⊆ H, (∀ y ∈ T, ∀ z ∈ T, y ≠ z → G.Adj y z) → (∑ y ∈ T, w y) ≤ 1) ∧
  (H.card : ℚ) ≤ ∑ y ∈ H, w y * (1 + (deg G H y : ℚ))

noncomputable def reciprocal (G : SimpleGraph V) (H : Finset V) (y : V) : ℚ :=
  1 / (1 + (deg G H y : ℚ))

theorem reciprocal_feasible (G : SimpleGraph V) (H : Finset V) :
    Feasible G H (reciprocal G H) := by
  have pos : ∀ y, 0 < 1 + (deg G H y : ℚ) := fun _ => by positivity
  refine ⟨fun y _ => div_nonneg zero_le_one (pos y).le, ?_, ?_⟩
  · intro T hT hcl
    rcases T.eq_empty_or_nonempty with he | hn
    · rw [he, sum_empty]
      exact zero_le_one
    have ht : (0 : ℚ) < T.card := by exact_mod_cast card_pos.mpr hn
    have hb : ∀ y ∈ T, reciprocal G H y ≤ 1 / (T.card : ℚ) := by
      intro y hy
      have hs : T.erase y ⊆ neighbors G H y := by
        intro z hz
        obtain ⟨hne, hz⟩ := mem_erase.mp hz
        exact mem_neighbors.mpr ⟨hT hz, hcl y hy z hz hne.symm⟩
      have hd : T.card ≤ 1 + deg G H y := by
        have hc : (T.erase y).card ≤ deg G H y := card_le_card hs
        have := card_erase_add_one hy
        omega
      unfold reciprocal
      exact one_div_le_one_div_of_le ht (by exact_mod_cast hd)
    apply (sum_le_sum hb).trans
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ ht.ne']
  have he : ∀ y ∈ H, reciprocal G H y * (1 + (deg G H y : ℚ)) = 1 :=
    fun y _ => div_mul_cancel₀ _ (pos y).ne'
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one]

theorem weighted_exchange (H : Finset V) (A : Finset C) (w : V → ℚ)
    (T : V → C → Prop) [DecidableRel T] :
    (∑ y ∈ H, w y * ((A.filter (T y)).card : ℚ)) =
      ∑ i ∈ A, ∑ y ∈ H.filter (fun y => T y i), w y := by
  calc
    _ = ∑ y ∈ H, ∑ i ∈ A, if T y i then w y else 0 := by
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_filter]

namespace Diagram

variable [DecidableEq C] (D : Diagram V C)

noncomputable def unmarked (y : V) := (D.hit y).filter fun i =>
  ¬ ∃ e ∈ D.E, D.par e = i ∧ D.G.Adj y (D.wit e)

noncomputable def residual (Ω : Finset C) (y : V) :=
  D.E.filter fun e => e ∉ Ω ∧ D.par e ∉ Ω ∧ D.G.Adj y (D.wit e)

noncomputable def δ (y : V) := (D.m : ℚ) - (1 + (deg D.G D.H y : ℚ))

structure Valid (D : Diagram V C) : Prop where
  order : D.H.card = D.m * D.s + 1
  capacity : (∑ i ∈ D.A, (D.R i).card) + D.c + 1 + D.p = D.a * D.s
  ends : ∀ i ∈ D.E ∪ D.E.image D.par, i ∈ D.A ∧ (D.R i).card + 1 = D.s
  payer : ∀ y ∈ D.H, D.hit y ⊆ D.A ∧
    D.a + (1 + deg D.G D.H y) ≤ D.m + (D.hit y).card ∧
    1 + deg D.G D.H y + (D.residual ∅ y).card ≤ D.m ∧
    (∀ e ∈ D.E, D.G.Adj y (D.wit e) → e ∉ D.hit y)
  receive : ∀ y ∈ D.H, ∀ i ∈ D.unmarked y, ∃ v ∈ D.R i, D.G.Adj y v
  exchange : ∀ i ∈ D.A, ∀ v ∈ D.R i, ∀ y ∈ D.H, ∀ z ∈ D.H,
    i ∈ D.unmarked y → i ∈ D.unmarked z → D.G.Adj y v → D.G.Adj z v → y ≠ z → D.G.Adj y z

variable {D} (h : D.Valid) {w : V → ℚ} (hw : Feasible D.G D.H w)

include h in
theorem loss (Ω : Finset C) {y : V} (hy : y ∈ D.H) :
    (D.hit y).card ≤ (D.unmarked y \ Ω).card + Ω.card + (D.residual Ω y).card := by
  let Z := (Ω ∩ D.hit y) ∪ (Ω \ D.hit y).image D.par
  have hz : Z.card ≤ Ω.card := by
    have hcard := (card_union_le (Ω ∩ D.hit y) ((Ω \ D.hit y).image D.par)).trans
      (Nat.add_le_add_left card_image_le _)
    rw [card_inter_add_card_sdiff] at hcard
    exact hcard
  have sub : D.hit y ⊆ ((D.unmarked y \ Ω) ∪ Z) ∪ (D.residual Ω y).image D.par := by
    intro i hi
    by_cases hiΩ : i ∈ Ω
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hiΩ, hi⟩)))
    by_cases hm : ∃ e ∈ D.E, D.par e = i ∧ D.G.Adj y (D.wit e)
    · obtain ⟨e, he, hp, ha⟩ := hm
      by_cases heΩ : e ∈ Ω
      · have hn := (h.payer y hy).2.2.2 e he ha
        exact mem_union_left _ (mem_union_right _ (mem_union_right _
          (mem_image.mpr ⟨e, mem_sdiff.mpr ⟨heΩ, hn⟩, hp⟩)))
      have hpar : D.par e ∉ Ω := fun k => hiΩ (hp ▸ k)
      exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heΩ, hpar, ha⟩, hp⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi, hm⟩, hiΩ⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left hz _)) card_image_le))

include h hw in
theorem class_bound {i : C} (hi : i ∈ D.A) :
    (∑ y ∈ D.H.filter (fun y => i ∈ D.unmarked y), w y) ≤ ((D.R i).card : ℚ) := by
  let T := D.H.filter fun y => i ∈ D.unmarked y
  have hrow : ∀ y ∈ T, w y ≤ w y * (((D.R i).filter (D.G.Adj y)).card : ℚ) := by
    intro y hy
    obtain ⟨hyH, hc⟩ := mem_filter.mp hy
    have hn : ((D.R i).filter (D.G.Adj y)).Nonempty :=
      filter_nonempty_iff.mpr (h.receive y hyH i hc)
    exact le_mul_of_one_le_right (hw.1 y hyH) (by exact_mod_cast one_le_card.mpr hn)
  apply (sum_le_sum hrow).trans
  rw [weighted_exchange T (D.R i) w D.G.Adj]
  have hcol : ∀ v ∈ D.R i, (∑ y ∈ T.filter (fun y => D.G.Adj y v), w y) ≤ 1 := by
    intro v hv
    apply hw.2.1 _ ((filter_subset ..).trans (filter_subset ..))
    intro y hy z hz hne
    obtain ⟨hyT, hey⟩ := mem_filter.mp hy
    obtain ⟨hzT, hez⟩ := mem_filter.mp hz
    obtain ⟨hyH, hyc⟩ := mem_filter.mp hyT
    obtain ⟨hzH, hzc⟩ := mem_filter.mp hzT
    exact h.exchange i hi v hv y hyH z hzH hyc hzc hey hez hne
  apply (sum_le_sum hcol).trans
  rw [sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 1800000 in
include h hw in
theorem outside {Ω : Finset C} (hΩ : Ω ⊆ D.E ∪ D.E.image D.par) :
    (∑ y ∈ D.H, w y * ((D.unmarked y \ Ω).card : ℚ)) + Ω.card * ((D.s : ℚ) - 1) +
      D.c + 1 + D.p ≤ (D.a : ℚ) * D.s := by
  have hs : Ω ⊆ D.A := fun _ hi => (h.ends _ (hΩ hi)).1
  have he : ∀ y ∈ D.H, D.unmarked y \ Ω = (D.A \ Ω).filter fun i => i ∈ D.unmarked y := by
    intro y hy
    ext i
    rw [mem_filter, mem_sdiff, mem_sdiff]
    exact ⟨fun k => ⟨⟨(h.payer y hy).1 (mem_filter.mp k.1).1, k.2⟩, k.1⟩,
      fun k => ⟨k.2, k.1.2⟩⟩
  have hb : (∑ y ∈ D.H, w y * ((D.unmarked y \ Ω).card : ℚ)) ≤
      ∑ i ∈ D.A \ Ω, ((D.R i).card : ℚ) := by
    calc
      _ = ∑ y ∈ D.H, w y * (((D.A \ Ω).filter fun i => i ∈ D.unmarked y).card : ℚ) := by
        exact sum_congr rfl fun y hy => by rw [he y hy]
      _ ≤ _ := by
        rw [weighted_exchange D.H (D.A \ Ω) w (fun y i => i ∈ D.unmarked y)]
        exact sum_le_sum fun _ hi => class_bound h hw (mem_sdiff.mp hi).1
  have hsum := sum_sdiff hs (f := fun i => ((D.R i).card : ℚ))
  have hr : ∀ i ∈ Ω, ((D.R i).card : ℚ) = (D.s : ℚ) - 1 := by
    intro i hi
    exact eq_sub_of_add_eq (by exact_mod_cast (h.ends i (hΩ hi)).2)
  rw [sum_congr rfl hr, sum_const, nsmul_eq_mul] at hsum
  have hc : (∑ i ∈ D.A, ((D.R i).card : ℚ)) + D.c + 1 + D.p = (D.a : ℚ) * D.s := by
    exact_mod_cast h.capacity
  linarith only [hb, hsum, hc]

include h hw in
theorem slack :
    (∑ y ∈ D.H, w y * ((D.residual ∅ y).card : ℚ)) ≤ ∑ y ∈ D.H, w y * D.δ y := by
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hw.1 y hy)
  have hd : 1 + (deg D.G D.H y : ℚ) + (D.residual ∅ y).card ≤ (D.m : ℚ) := by
    exact_mod_cast (h.payer y hy).2.2.1
  unfold δ
  linarith only [hd]

set_option maxHeartbeats 1800000 in
include h hw in
theorem cover_budget :
    0 < (∑ y ∈ D.H, w y) - D.s ∧
    (∑ y ∈ D.H, w y * D.δ y) ≤ D.m * ((∑ y ∈ D.H, w y) - D.s) - 1 := by
  have hc : (D.H.card : ℚ) = (D.m : ℚ) * D.s + 1 := by exact_mod_cast h.order
  have hb : (∑ y ∈ D.H, w y * D.δ y) ≤ D.m * ((∑ y ∈ D.H, w y) - D.s) - 1 := by
    simp only [δ, mul_sub, sum_sub_distrib, ← sum_mul]
    linarith only [hc, hw.2.2]
  have h0 : 0 ≤ ∑ y ∈ D.H, w y * D.δ y := by
    apply le_trans _ (slack h hw)
    exact sum_nonneg fun y hy => mul_nonneg (hw.1 y hy) (Nat.cast_nonneg _)
  refine ⟨?_, hb⟩
  by_contra! hn
  linarith only [hb, h0, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) D.m) hn]

-- Equation (7), including the unused capacity p. No cover assumption on Ω.
set_option maxHeartbeats 1800000 in
include h hw in
theorem partial_bound {Ω : Finset C} (hΩ : Ω ⊆ D.E ∪ D.E.image D.par) :
    ((D.a : ℚ) - D.m - Ω.card) * ((∑ y ∈ D.H, w y) - D.s) + D.c - Ω.card + 2 + D.p ≤
      ∑ y ∈ D.H, w y * ((D.residual Ω y).card : ℚ) := by
  have hr : ∀ y ∈ D.H, w y * ((D.a : ℚ) - Ω.card) ≤
      w y * ((D.unmarked y \ Ω).card : ℚ) + w y * D.δ y +
        w y * ((D.residual Ω y).card : ℚ) := by
    intro y hy
    have hh : D.a + (1 + deg D.G D.H y) ≤
        D.m + ((D.unmarked y \ Ω).card + Ω.card + (D.residual Ω y).card) :=
      (h.payer y hy).2.1.trans (Nat.add_le_add_left (loss h Ω hy) _)
    have hh' : (D.a : ℚ) + (1 + (deg D.G D.H y : ℚ)) ≤
        (D.m : ℚ) + (((D.unmarked y \ Ω).card : ℚ) + Ω.card + (D.residual Ω y).card) := by
      exact_mod_cast hh
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw.1 y hy)
    unfold δ
    linarith only [hh']
  have hs := sum_le_sum hr
  rw [← sum_mul, sum_add_distrib, sum_add_distrib] at hs
  linarith only [hs, outside h hw hΩ, (cover_budget h hw).2]

set_option maxHeartbeats 1800000 in
include h hw in
theorem consequences (hc : D.E.card ≤ D.c) (rank : C → ℕ)
    (down : ∀ e ∈ D.E, rank (D.par e) < rank e) :
    D.a + 1 ≤ 2 * D.m ∧
    ∃ M, Forest.Matching D.par D.E M ∧ D.a + 1 ≤ D.m + M.card := by
  obtain ⟨hx, hδ⟩ := cover_budget h hw
  have hp := Nat.cast_nonneg (α := ℚ) D.p
  constructor
  · have he := partial_bound h hw (empty_subset _)
    rw [card_empty, Nat.cast_zero, sub_zero, sub_zero] at he
    by_contra! hn
    have ha : 2 * (D.m : ℚ) ≤ (D.a : ℚ) := by exact_mod_cast (show 2 * D.m ≤ D.a by omega)
    linarith only [he, (slack h hw).trans hδ, hp, Nat.cast_nonneg (α := ℚ) D.c,
      mul_le_mul_of_nonneg_right ha hx.le]
  obtain ⟨M, Ω, hm, hcover, heq, hsub⟩ := Forest.matching_cover D.par D.E rank down
  refine ⟨M, hm, ?_⟩
  have hz : ∀ y, D.residual Ω y = ∅ := by
    intro y
    apply Subset.antisymm _ (empty_subset _)
    intro e he
    obtain ⟨he, h1, h2, _⟩ := mem_filter.mp he
    exact (h2 ((hcover e he).resolve_left h1)).elim
  have he := partial_bound h hw (hsub.trans subset_union_right)
  simp only [hz, card_empty, Nat.cast_zero, mul_zero, sum_const_zero] at he
  have hu : (Ω.card : ℚ) ≤ D.c := by exact_mod_cast heq.symm.trans_le ((card_le_card hm.1).trans hc)
  by_contra! hn
  have ha : (D.m : ℚ) + Ω.card ≤ D.a := by exact_mod_cast (show D.m + Ω.card ≤ D.a by omega)
  linarith only [he, hp, hu, mul_le_mul_of_nonneg_right ha hx.le]

end Diagram

set_option maxHeartbeats 1800000 in
theorem build : SpecGate.weighted_partial_cover_bound := by
  intro V C _ G H A E par rank wit R hit a m s c p
  dsimp only
  intro hH hR hend hpay hrec hex hc hd w hw hcl hmass
  let D : Diagram V C := ⟨G, H, A, E, par, wit, R, hit, a, m, s, c, p⟩
  have h : D.Valid := ⟨hH, hR, hend, hpay, hrec, hex⟩
  have hf : Feasible D.G D.H w := ⟨hw, hcl, hmass⟩
  exact ⟨(Diagram.cover_budget h hf).1, fun _ hΩ => Diagram.partial_bound h hf hΩ,
    Diagram.consequences h hf hc rank hd⟩

end KPW2003.Cover
