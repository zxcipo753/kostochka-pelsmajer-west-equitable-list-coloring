module

public import KPW2003.Nontrivial

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

structure Weight where
  l : ℚ
  r : ℚ
  u : ℚ
  err : ℚ
  loss : ℚ

namespace Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)

noncomputable def price (w : C → Weight) (i : C) : ℚ :=
  if i ∈ F.D then 0 else 1 - (w i).l

noncomputable def gain (w : C → Weight) (i : C) : ℚ :=
  if i ∈ F.D then (if (w i).l = 0 then 2 - F.E i else 1) else 0

noncomputable def net (w : C → Weight) (i : C) :=
  F.gain w i - (w i).err * F.N i - (w i).loss * F.outgoing i

noncomputable def reverseMass (w : C → Weight) : ℚ := ∑ i ∈ F.A, (w i).r
noncomputable def prices (w : C → Weight) : ℚ := ∑ i ∈ F.A, F.price w i
noncomputable def deficit (w : C → Weight) : ℚ := ∑ i ∈ F.A, (1 - (w i).l)

structure Legal (F : Frame V C) (w : C → Weight) (i : C) : Prop where
  l0 : 0 ≤ (w i).l
  l1 : (w i).l ≤ 1
  r0 : 0 ≤ (w i).r
  r1 : (w i).r ≤ 1
  u0 : 0 ≤ (w i).u
  u1 : (w i).u ≤ (w i).l
  err : 0 ≤ (w i).err
  unit : i ∈ F.D → (w i).l ≠ 0 → (w i).l = 1
  short : i ∉ F.D → (w i).r = 0 ∧ (w i).u = (w i).l ∧
    ((w i).l = 1 ∨ F.size i + 1 = F.d)
  moves : i ∈ F.D → ∀ v ∈ F.P i,
    (∑ j ∈ F.moves i v, chargeError (fun a => (w a).l) (fun a => (w a).r) i j) ≤
      F.m * (w i).u + (w i).err
  edge : i ∈ F.f.genuine → (w (F.f.parent i)).u + (w i).u ≤
    (w i).l + (w (F.f.parent i)).loss

variable {w : C → Weight}

set_option maxHeartbeats 1800000 in
theorem reverse_class (hw : ∀ i ∈ F.A, F.Legal w i)
    (hmin : (F.a : ℚ) ≤ 1 + F.m + F.reverseMass w) (i : C) (hi : i ∈ F.A) :
    (w i).l * F.T i +
      (∑ v ∈ F.P i, (w i).l * F.weighted (fun j => (w j).r) v) -
      (∑ v ∈ F.P i, (w i).r * F.weighted (fun j => (w j).l) v) ≤
      F.reverseMass w * ((w i).l * F.size i) -
      (F.a - F.deficit w) * ((w i).r * F.size i) +
      (F.m * (w i).u + (w i).err) * F.N i := by
  let l := fun j => (w j).l
  let r := fun j => (w j).r
  have hl : F.UnitWeights l := fun j hj => ⟨(hw j hj).l0, (hw j hj).l1⟩
  have hr : F.UnitWeights r := fun j hj => ⟨(hw j hj).r0, (hw j hj).r1⟩
  have hloc : ∀ v ∈ F.P i,
      l i * F.τ v + l i * F.weighted r v - r i * F.weighted l v ≤
      l i * F.reverseMass w - r i * (F.a - F.deficit w) +
        (if v ∈ F.bad i then F.m * (w i).u + (w i).err else 0) := by
    intro v hv
    by_cases hg : F.Good i v
    · have hh := F.reverse_vertex l r hl hr hi hv
      rw [F.moves_empty hi hv hg, sum_empty] at hh
      rw [ite_eq_right (show v ∉ F.bad i from fun h => (mem_filter.mp h).2 hg)]
      exact hh
    rw [ite_eq_left (show v ∈ F.bad i from mem_filter.mpr ⟨hv, hg⟩)]
    by_cases hd : i ∈ F.D
    · exact (F.reverse_vertex l r hl hr hi hv).trans
        (add_le_add le_rfl ((hw i hi).moves hd v hv))
    obtain ⟨hz, he, _⟩ := (hw i hi).short hd
    rw [he]
    exact (F.short_vertex l r hl hr hmin hz hi v).trans
      (add_le_add le_rfl (le_add_of_nonneg_right (hw i hi).err))
  have hh := sum_le_sum hloc
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const,
    ← sum_filter, filter_mem_eq_of_subset (show F.bad i ⊆ F.P i from filter_subset ..),
    sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
  unfold l r at hh
  unfold T N size
  linarith only [hh]

theorem mass_bound (hw : ∀ i ∈ F.A, F.Legal w i) :
    (∑ i ∈ F.A, (w i).l * F.size i) ≤
      (F.a - F.deficit w) * F.d - 1 + F.prices w := by
  have h : ∀ i ∈ F.A, (w i).l * F.size i ≤
      (F.size i : ℚ) - (1 - (w i).l) * F.d + F.price w i := by
    intro i hi
    by_cases hd : i ∈ F.D
    · rw [price, ite_eq_left hd, F.full hd]
      exact le_of_eq (by ring)
    rw [price, ite_eq_right hd]
    rcases ((hw i hi).short hd).2.2 with h | h
    · rw [h]
      exact le_of_eq (by ring)
    have hh : (F.size i : ℚ) + 1 = F.d := by exact_mod_cast h
    rw [← hh]
    exact le_of_eq (by ring)
  have hs := sum_le_sum h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul] at hs
  have ht : (∑ i ∈ F.A, (F.size i : ℚ)) + 1 ≤ (F.a : ℚ) * F.d := by
    exact_mod_cast F.S_bound
  unfold deficit prices
  linarith only [hs, ht]

theorem reverse_count (hw : ∀ i ∈ F.A, F.Legal w i)
    (hmin : (F.a : ℚ) ≤ 1 + F.m + F.reverseMass w) :
    (∑ i ∈ F.A, (w i).l * F.T i) ≤ F.reverseMass w * (F.prices w - 1) +
      ∑ i ∈ F.A, (F.m * (w i).u + (w i).err) * F.N i := by
  have h := sum_le_sum (F.reverse_class hw hmin)
  rw [sum_sub_distrib, sum_add_distrib, F.sym_count (fun i => (w i).l) (fun i => (w i).r),
    add_sub_cancel_right, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  have hr : (∑ i ∈ F.A, (w i).r * F.size i) = F.reverseMass w * F.d := by
    rw [reverseMass, sum_mul]
    apply sum_congr rfl
    intro i hi
    by_cases hd : i ∈ F.D
    · rw [F.full hd]
    rw [((hw i hi).short hd).1, zero_mul, zero_mul]
  rw [hr] at h
  have hp : 0 ≤ F.reverseMass w := sum_nonneg fun i hi => (hw i hi).r0
  linarith only [h, mul_le_mul_of_nonneg_left (F.mass_bound hw) hp]

theorem transfer_cancel (hw : ∀ i ∈ F.A, F.Legal w i) :
    (∑ i ∈ F.A, ((w i).u - (w i).loss) * F.outgoing i) ≤
      ∑ i ∈ F.A, ((w i).l - (w i).u) * F.incoming i := by
  rw [F.transfer_sum (fun i => (w i).u - (w i).loss)]
  have sub : F.f.genuine ⊆ F.A := filter_subset ..
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun i => ((w i).l - (w i).u) * F.incoming i)
    (fun i hi _ => mul_nonneg (sub_nonneg.mpr (hw i hi).u1) (Nat.cast_nonneg _)))
  refine sum_le_sum ?_
  intro i hi
  exact mul_le_mul_of_nonneg_right (by linarith only [(hw i (sub hi)).edge hi])
    (Nat.cast_nonneg _)

set_option maxHeartbeats 1800000 in
theorem charge_class (hw : ∀ i ∈ F.A, F.Legal w i) (i : C) (hi : i ∈ F.A) :
    F.E i + F.net w i ≤ (if i ∈ F.D then (2 : ℚ) else 0) +
      (F.γ + 2) * F.price w i + (w i).l * F.T i -
      (F.m * (w i).u + (w i).err) * F.N i +
      ((w i).u - (w i).loss) * F.outgoing i -
      ((w i).l - (w i).u) * F.incoming i := by
  have h := hw i hi
  unfold net gain price
  by_cases hd : i ∈ F.D
  · rw [ite_eq_left hd, ite_eq_left hd, ite_eq_left hd]
    by_cases hz : (w i).l = 0
    · have hu : (w i).u = 0 := le_antisymm (h.u1.trans_eq hz) h.u0
      rw [ite_eq_left hz, hz, hu]
      exact le_of_eq (by ring)
    rw [ite_eq_right hz]
    -- The gain of one is charged only for full classes of weight one.
    have hl := h.unit hd hz
    have hh := F.mix hd h.u0 (h.u1.trans_eq hl)
    rw [hl]
    linarith only [hh, h.u0]
  rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right hd]
  obtain ⟨_, he, hs⟩ := h.short hd
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left (F.outgoing_bound hi) h.l0
  rcases hs with h | hs
  · rw [h] at h1 ⊢
    linarith only [h1]
  have hc : (F.size i : ℚ) + 1 = F.d := by exact_mod_cast hs
  have h2 := F.cap hi
  rw [← hc] at h2
  linarith only [h1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h.l1)]

theorem master (hw : ∀ i ∈ F.A, F.Legal w i)
    (hmin : (F.a : ℚ) ≤ 1 + F.m + F.reverseMass w) :
    2 * ((F.z : ℚ) - 1) + F.miss + (∑ i ∈ F.A, F.net w i) ≤
      (F.γ + F.reverseMass w + 2) * (F.prices w - 1) := by
  have hc := sum_le_sum (F.charge_class hw)
  have hd : (∑ i ∈ F.A, if i ∈ F.D then (2 : ℚ) else 0) = 2 * (F.c : ℚ) := by
    unfold c
    rw [← sum_filter, filter_mem_eq_of_subset F.D_sub, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    sum_add_distrib, sum_add_distrib, hd, ← mul_sum] at hc
  have ha : (F.a : ℚ) = F.c + (F.z : ℚ) := by exact_mod_cast F.a_eq
  have hr := F.reverse_count hw hmin
  have ht := F.transfer_cancel hw
  unfold prices at *
  linarith only [hc, hr, ht, F.total_charge, ha]

end Frame
end KPW2003
