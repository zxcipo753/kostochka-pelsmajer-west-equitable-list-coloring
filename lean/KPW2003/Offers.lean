module

public import KPW2003.LocalTree

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)
  {i t : C} {w : C → Weight} {p : ℚ}

noncomputable def score (p : ℚ) (w : C → Weight) (i : C) :=
  F.m * F.net w i - p * (F.m * F.price w i)

-- The same multiplier p must be used in every component.
structure Local (F : Frame V C) (t : C) (w : C → Weight) : Prop where
  legal : ∀ i ∈ F.block t, F.Legal w i
  zero : t ∈ F.D → (w t).l = 0 ∧ (w t).r = 0

def Offer (t : C) (p j s : ℚ) : Prop :=
  ∃ w, F.Local t w ∧ (∑ i ∈ F.block t, (w i).r) = j ∧ s ≤ ∑ i ∈ F.block t, F.score p w i

theorem weaken_offer {j s s' : ℚ} (h : F.Offer t p j s) (hl : s' ≤ s) : F.Offer t p j s' := by
  obtain ⟨w, hw, he, hs⟩ := h
  exact ⟨w, hw, he, hl.trans hs⟩

set_option maxHeartbeats 1800000 in
theorem local_congr (ht : t ∈ F.roots) (hw : F.Local t w) {u : C → Weight}
    (he : ∀ i ∈ F.block t, u i = w i) : F.Local t u := by
  have hzero : t ∈ F.block t → t ∈ F.D → (u t).l = 0 ∧ (u t).r = 0 := by
    intro ht hd
    rw [he _ ht]
    exact hw.zero hd
  have fixed := F.in_block ht
  refine ⟨?_, hzero fixed⟩
  intro i hi
  have h := hw.legal i hi
  have he' := he i hi
  refine ⟨by rw [he']; exact h.l0, by rw [he']; exact h.l1, by rw [he']; exact h.r0,
    by rw [he']; exact h.r1, by rw [he']; exact h.u0, by rw [he']; exact h.u1,
    by rw [he']; exact h.err, ?_, ?_, ?_, ?_⟩
  · rw [he']
    exact h.unit
  · rw [he']
    exact h.short
  · intro hd v hv
    have herr : (∑ j ∈ F.moves i v, chargeError (fun a => (u a).l) (fun a => (u a).r) i j) =
        ∑ j ∈ F.moves i v, chargeError (fun a => (w a).l) (fun a => (w a).r) i j := by
      apply sum_congr rfl
      intro j hj
      unfold chargeError
      by_cases hne : i = t
      · subst i
        obtain ⟨hl, hr⟩ := hw.zero hd
        simp [he', hl, hr]
      dsimp only
      rw [he', he j (F.move_block (mem_erase.mpr ⟨hne, hi⟩) hv hj)]
    rw [he', herr]
    exact h.moves hd v hv
  intro hg
  have hp := F.block_up hi (F.par_needed _)
  rw [F.genuine_parent hg] at hp
  rw [he', he _ hp]
  exact h.edge hg

set_option maxHeartbeats 1800000 in
theorem combine (p : ℚ) (j s : C → ℚ) (hoff : ∀ t ∈ F.roots, F.Offer t p (j t) (s t))
    (hp : p = F.γ + (∑ t ∈ F.roots, j t) + 2)
    (hmin : (F.a : ℚ) ≤ 1 + F.m + ∑ t ∈ F.roots, j t) :
    (F.m : ℚ) * (2 * (F.z - (1 : ℚ)) + F.miss + p) + (∑ t ∈ F.roots, s t) ≤ 0 := by
  have ex : ∀ t, ∃ u : C → Weight, t ∈ F.roots → F.Local t u ∧
      (∑ i ∈ F.block t, (u i).r) = j t ∧ s t ≤ ∑ i ∈ F.block t, F.score p u i := by
    intro t
    by_cases ht : t ∈ F.roots
    · obtain ⟨u, hu⟩ := hoff t ht
      exact ⟨u, fun _ => hu⟩
    exact ⟨fun _ => ⟨0, 0, 0, 0, 0⟩, fun h => (ht h).elim⟩
  choose u hu using ex
  let w := fun i => u (F.source i) i
  have eq : ∀ t, ∀ i ∈ F.block t, w i = u t i := by
    intro t i hi
    unfold w
    rw [(mem_filter.mp hi).2]
  have loc : ∀ t ∈ F.roots, F.Local t w :=
    fun t ht => F.local_congr ht (hu t ht).1 (eq t)
  have law : ∀ i ∈ F.A, F.Legal w i := fun i hi =>
    (loc _ (F.root_mem hi)).legal i (mem_filter.mpr ⟨hi, rfl⟩)
  have hj : F.reverseMass w = ∑ t ∈ F.roots, j t := by
    rw [reverseMass, ← F.sum_blocks]
    apply sum_congr rfl
    intro t ht
    rw [← (hu t ht).2.1]
    exact sum_congr rfl fun i hi => congrArg Weight.r (eq t i hi)
  have hs : (∑ t ∈ F.roots, s t) ≤ ∑ i ∈ F.A, F.score p w i := by
    rw [← F.sum_blocks]
    apply sum_le_sum
    intro t ht
    apply (hu t ht).2.2.trans_eq
    apply sum_congr rfl
    intro i hi
    unfold score net price gain
    rw [eq t i hi]
  have hm := F.master law (by rw [hj]; exact hmin)
  rw [hj, ← hp] at hm
  unfold score at hs
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  unfold prices at hm
  linarith only [hs, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℚ) F.m)]

set_option maxHeartbeats 1800000 in
theorem ignored (ht : t ∈ F.roots) (ha : t ∈ F.D ∨ 0 < F.n t)
    (p : ℚ) (j : ℕ) (hj : j ≤ F.n t) :
    F.Offer t p j (if t ∈ F.D then 0 else F.m * ((F.m : ℚ) + 1 - p)) := by
  obtain ⟨Z, hz, hc⟩ := exists_subset_card_eq (s := F.kids t) hj
  let w : C → Weight := fun i => ⟨0, if i ∈ Z then 1 else 0, 0, 0, 0⟩
  have hn : t ∉ Z := fun h => (mem_erase.mp (hz h)).1 rfl
  have hw : F.Local t w := by
    refine ⟨?_, fun _ => ⟨rfl, ite_eq_right hn⟩⟩
    intro i hi
    have hr : 0 ≤ (w i).r ∧ (w i).r ≤ 1 := by
      by_cases hiZ : i ∈ Z <;> simp [w, hiZ]
    refine ⟨le_rfl, zero_le_one, hr.1, hr.2, le_rfl, le_rfl, le_rfl,
      fun _ h => (h rfl).elim, ?_, ?_, ?_⟩
    · intro h
      have he : i = t := by
        by_contra hne
        exact h (F.in_kids (mem_erase.mpr ⟨hne, hi⟩)).1
      subst i
      exact ⟨ite_eq_right hn, rfl, .inr (F.root_sized ht h (card_pos.mp (ha.resolve_left h)))⟩
    · intro _ v _
      simp [chargeError, w]
    intro _
    simp [w]
  refine ⟨w, hw, ?_, ?_⟩
  · have hs : Z ⊆ F.block t := hz.trans (erase_subset ..)
    change (∑ i ∈ F.block t, if i ∈ Z then (1 : ℚ) else 0) = _
    rw [← sum_filter, filter_mem_eq_of_subset hs, sum_const, nsmul_eq_mul, mul_one, hc]
  have he : ∀ i ∈ F.kids t, F.score p w i = F.m * (2 - F.E i) := by
    intro i hi
    simp [score, net, price, gain, w, (F.in_kids hi).1]
  rw [← F.block_split ht, sum_congr rfl he, ← mul_sum]
  by_cases hd : t ∈ F.D
  · rw [ite_eq_left hd]
    have h1 : 0 ≤ ∑ i ∈ F.kids t, (2 - F.E i) :=
      sum_nonneg fun _ hi => sub_nonneg.mpr (F.full_cap (F.in_kids hi).1)
    have h2 : 0 ≤ F.score p w t := by
      simpa [score, net, price, gain, w, hd] using
        mul_nonneg (Nat.cast_nonneg (α := ℚ) F.m) (sub_nonneg.mpr (F.full_cap hd))
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) h2
  have hs := F.deepest ht (card_pos.mp (ha.resolve_left hd))
  rw [ite_eq_right hd]
  have ht' : F.score p w t = -(p * F.m) := by simp [score, net, price, gain, w, hd]
  rw [ht']
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) F.m)]

theorem isolated (ht : t ∈ F.roots) (hs : t ∉ F.D) (hn : F.n t = 0) (p : ℚ) :
    F.Offer t p 0 0 := by
  have he : F.kids t = ∅ := card_eq_zero.mp hn
  have hb : F.block t = {t} := by
    have h := insert_erase (F.in_block ht)
    change insert t (F.kids t) = _ at h
    rw [he] at h
    exact h.symm
  let w : C → Weight := fun _ => ⟨1, 0, 1, 0, 0⟩
  refine ⟨w, ⟨?_, fun h => (hs h).elim⟩, ?_, ?_⟩
  · intro i hi
    rw [hb, mem_singleton] at hi
    subst i
    refine ⟨zero_le_one, le_rfl, le_rfl, zero_le_one, zero_le_one, le_rfl, le_rfl,
      fun _ _ => rfl, fun _ => ⟨rfl, rfl, Or.inl rfl⟩, fun h => (hs h).elim, ?_⟩
    intro hg
    exact (hs (F.child_data (F.marked_in hg)).1).elim
  · simp [hb, w]
  simp [hb, w, score, net, gain, price, hs]

end KPW2003.Frame
