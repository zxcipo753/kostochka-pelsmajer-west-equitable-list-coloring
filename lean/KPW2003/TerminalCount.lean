module

public import KPW2003.Exchange

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {S U W : Finset V} {K A : Finset C}
  {P : C → Finset V} {lo d b : ℕ} {x : V}

omit [DecidableEq V] in
theorem deg_exchange (G : SimpleGraph V) (S U : Finset V) :
    ∑ v ∈ S, deg G U v = ∑ w ∈ U, deg G S w := by
  simp_rw [deg_as_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v w]

theorem card_exchange {α β : Type} (S : Finset α) (U : Finset β) (R : α → β → Prop)
    [DecidableRel R] :
    ∑ v ∈ S, (U.filter (R v)).card = ∑ w ∈ U, (S.filter fun v => R v w).card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

-- Each sender pays one unit along every edge and one extra unit if alone.
theorem terminal_double_count (meet : ∀ y ∈ U, 0 < deg G W y)
    (bound : ∀ w ∈ W, deg G U w ≤ 2 * b)
    (single : ∀ y ∈ U, deg G W y = 1 → ∀ w ∈ W, G.Adj y w → deg G U w ≤ b) :
    U.card ≤ W.card * b := by
  let J := U.filter fun y => deg G W y = 1
  have hl : U.card * 2 ≤ ∑ y ∈ U, (deg G W y + if y ∈ J then 1 else 0) := by
    apply sum_lower
    intro y hy
    have hm := meet y hy
    by_cases he : deg G W y = 1
    · rewrite [ite_eq_left (show y ∈ J from mem_filter.mpr ⟨hy, he⟩), he]
      decide
    rw [ite_eq_right (show y ∉ J from fun h => he (mem_filter.mp h).2)]
    omega
  have hj : ∑ y ∈ J, deg G W y = J.card := by
    rw [sum_const_nat (s := J) (f := deg G W) (m := 1) (fun _ hy => (mem_filter.mp hy).2), mul_one]
  have hu : ∑ w ∈ W, (deg G U w + deg G J w) ≤ W.card * (2 * b) := by
    apply sum_upper
    intro w hw
    by_cases he : 0 < deg G J w
    · obtain ⟨y, hy, ey⟩ := deg_pos.mp he
      obtain ⟨hy, hs⟩ := mem_filter.mp hy
      have hb := single y hy hs w hw ey.symm
      have hm := deg_mono G (show J ⊆ U from filter_subset ..) w
      omega
    have := bound w hw
    omega
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset (show J ⊆ U from filter_subset ..),
    sum_const, Nat.nsmul_eq_mul, mul_one] at hl
  rw [sum_add_distrib, deg_exchange G W U, deg_exchange G W J, hj] at hu
  nlinarith only [hl, hu]

def Free (_v : V) (_i : C) : Prop := True

namespace Peak

variable (e : Peak G Free S K A P lo d x)
  (bound : ∀ v ∈ S, deg G S v < K.card)
  (del : ∀ y ∈ outside S P A, Deletable G Free S K A P lo d y)

include e bound in
theorem outside_degree (y : V) (hy : y ∈ outside S P A) :
    deg G (outside S P A) y < (K \ A).card := by
  have h := e.hole.pack.degree_bound (erase_subset x S) e.sub (Subset.rfl : A ⊆ A) y
  have hm : A.card * 1 ≤ ∑ i ∈ A, deg G (P i) y :=
    sum_lower fun _ hi => e.meets hy hi trivial
  have hb := bound y (outside_sub _ _ _ hy)
  have he := card_sdiff_add_card_eq_card e.sub
  omega

set_option maxHeartbeats 1800000 in
include e bound del in
theorem terminal_lower (ha : A.Nonempty) :
    (K \ A).card ≤ (terminals G Free P d A).card := by
  by_contra! hsmall
  let U := outside S P A
  obtain ⟨i, hit, B, hb, _, hc, hn⟩ := e.ready.terminal ha
  have hi := (mem_filter.mp hit).1
  have hak := card_sdiff_add_card_eq_card e.sub
  have hdeg : ∀ w ∈ P i, ∀ D ⊆ A, (∀ j ∈ D, ¬ Fits G Free P w j) →
      deg G U w + D.card < K.card := by
    intro w hw D hd hmiss
    have hh := e.hole.pack.degree_bound (erase_subset x S) e.sub hd w
    have hm : D.card * 1 ≤ ∑ j ∈ D, deg G (P j) w := by
      apply sum_lower
      intro j hj
      by_contra! h
      exact hmiss j hj ⟨trivial, fun v hv he => (deg_pos.mpr ⟨v, hv, he⟩).not_ge
        (by omega)⟩
    have hws := (mem_erase.mp (e.hole.pack.sub i (e.sub hi) hw)).2
    have := bound w hws
    change deg G (outside S P A) w + D.card < K.card
    omega
  have hwide : ∀ w ∈ P i, deg G U w ≤ 2 * (K \ A).card := by
    intro w hw
    have := hdeg w hw B hb (fun j hj => hn j hj w hw)
    omega
  have hsolo : ∀ y ∈ U, deg G (P i) y = 1 →
      ∀ w ∈ P i, G.Adj y w → deg G U w ≤ (K \ A).card := by
    intro y hy he w hw hyw
    have hs : Solo G Free P y i w := solo_of_one trivial hw hyw he
    obtain ⟨Q, hq⟩ := (del y hy).replace e.sub hi hs
    have hr := e.terminal_survives hq hit
    have hh := hdeg w hw (A.erase i) (erase_subset ..) (fun _ hj => e.no_move_after hq hr hj)
    have := card_erase_add_one hi
    omega
  have hcount := terminal_double_count (fun y hy => e.meets hy hi trivial) hwide hsolo
  change (outside S P A).card ≤ _ at hcount
  rw [e.outside_card, Nat.mul_comm (P i).card] at hcount
  exact (Nat.not_succ_le_self _)
    (hcount.trans (Nat.mul_le_mul_left _ (e.hole.pack.size i (e.sub hi)).2))

set_option maxHeartbeats 1800000 in
include e bound del in
theorem terminal_contradiction (ha : A.Nonempty) : False := by
  let U := outside S P A
  let T := terminals G Free P d A
  let b := (K \ A).card
  have htb : b ≤ T.card := e.terminal_lower bound del ha
  have ht : T ⊆ A := filter_subset ..
  obtain ⟨J, hju, hs, hcov⟩ := independent_cover G U
  have hmass : U.card = b * d + 1 := e.outside_card
  have hsum : ∑ y ∈ J, (1 + deg G U y) ≤ J.card * b := by
    apply sum_upper
    intro y hy
    have hh : deg G U y < b := e.outside_degree bound y (hju hy)
    omega
  have hj : d < J.card := by
    by_contra! hh
    have := (hcov.trans hsum).trans (Nat.mul_le_mul_right b hh)
    rw [Nat.mul_comm d b] at this
    omega
  have hlo : ∑ y ∈ J, ((T.card - b) + (1 + deg G U y)) ≤
      ∑ y ∈ J, (solos G P T y).card := by
    apply sum_le_sum
    intro y hy
    have hyu := hju hy
    have hh := solo_lower e.hole.pack e.sub ht y
      (fun _ hi => e.meets hyu hi trivial) (bound y (outside_sub _ _ _ hyu))
    change T.card + 1 + deg G U y ≤ b + _ at hh
    omega
  have hhi : ∑ y ∈ J, (solos G P T y).card ≤ T.card * d := by
    unfold solos
    rw [card_exchange J T (fun y i => deg G (P i) y = 1)]
    apply sum_upper
    intro i hi
    refine solo_upper e.hole.pack (e.sub (ht hi)) ?_
    intro y hy z hz v hv ey oy ez oz
    by_contra hne
    have h1 : Solo G Free P y i v := solo_of_one trivial hv ey oy
    have h2 : Solo G Free P z i v := solo_of_one trivial hv ez oz
    obtain ⟨Q, hQ⟩ := (del y (hju hy)).replace e.sub (ht hi) h1
    exact hs z hz y hy (e.other_payer hQ (e.terminal_survives hQ hi) (ht hi)
      (hju hz) h2 (fun h => hne h.symm))
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at hlo
  have hle := (Nat.add_le_add (Nat.mul_le_mul_right (T.card - b) hj.le) hcov).trans
    (hlo.trans hhi)
  rw [hmass] at hle
  have he : d * (T.card - b) + b * d = T.card * d := by
    rw [Nat.mul_comm d, ← Nat.add_mul, Nat.sub_add_cancel htb]
  omega

end Peak
end KPW2003
