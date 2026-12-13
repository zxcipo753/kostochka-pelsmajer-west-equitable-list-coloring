module

public import KPW2003.TerminalCount

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K : Finset C}
  {P : C → Finset V} {l d : ℕ}

omit [DecidableEq C] in
theorem Pack.balanced_upper (h : Pack G L S K P l (l + 1))
    (hs : S.card ≤ K.card * d) (i : C) (hi : i ∈ K) : (P i).card ≤ d := by
  by_contra! hn
  have hlow : ∀ j ∈ K, d ≤ (P j).card := by
    intro j hj
    have := h.size i hi
    have := h.size j hj
    omega
  have hh := sum_lt_sum hlow ⟨i, hi, hn⟩
  rw [h.total, sum_const, Nat.nsmul_eq_mul] at hh
  exact hh.not_ge hs

omit [DecidableEq C] in
theorem Pack.balanced_exact (h : Pack G L S K P l (l + 1))
    (hs : S.card = K.card * d) (i : C) (hi : i ∈ K) : (P i).card = d := by
  have hb := h.balanced_upper hs.le
  refine le_antisymm (hb i hi) (le_of_not_gt ?_)
  intro hn
  have hh := sum_lt_sum hb ⟨i, hi, hn⟩
  rw [h.total, sum_const, Nat.nsmul_eq_mul, hs] at hh
  exact lt_irrefl _ hh

-- The exchange induction uses arbitrary names, including names of empty
-- classes. The uncolored vertex is counted on the inaccessible side.
set_option maxHeartbeats 1800000 in
theorem balanced_partition (G : SimpleGraph V) (S : Finset V) (K : Finset C)
    (hk : K.Nonempty) (bound : ∀ v ∈ S, deg G S v < K.card) :
    ∃ P l, Pack G Free S K P l (l + 1) := by
  induction S using Finset.strongInductionOn generalizing K with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · subst S
      exact ⟨fun _ => ∅, 0, by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
        · simp [Stable]
        · simp
        simp⟩
    obtain ⟨P, l, hp⟩ := ih (S.erase x) (erase_ssubset hx) K hk
      (fun v hv => (deg_mono G (erase_subset x S) v).trans_lt
        (bound v (mem_erase.mp hv).2))
    obtain ⟨i, hi, hmin⟩ := exists_min_image K (fun i => (P i).card) hk
    let a := (P i).card
    have hh : Hole G Free S K P a (a + 1) x := by
      refine ⟨hx, hp.changeBounds ?_⟩
      intro j hj
      exact ⟨hmin j hj, (hp.size j hj).2.trans (Nat.add_le_add_right (hp.size i hi).1 1)⟩
    suffices h : ∃ R, Pack G Free S K R a (a + 1) by
      obtain ⟨R, hR⟩ := h
      exact ⟨R, a, hR⟩
    by_contra bad
    have hr : Ready G Free P (a + 1) {i} :=
      Ready.nil.add (notMem_empty _) (.inl (Nat.lt_succ_self a))
    obtain ⟨Q, y, A, e, ha⟩ := peak_exists hh hr (singleton_subset_iff.mpr hi) bad
    have hne : A.Nonempty := card_pos.mp (lt_of_lt_of_le (by simp) ha)
    refine e.terminal_contradiction bound ?_ hne
    intro z hz
    let U := outside S Q A
    let B := K \ A
    have hdeg : ∀ w ∈ U, deg G U w < B.card := e.outside_degree bound
    have hb : B.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (hdeg z hz))
    have hlt : U.erase z ⊂ S := by
      refine ⟨(erase_subset ..).trans (outside_sub ..), ?_⟩
      exact fun k => notMem_erase z U (k (outside_sub _ _ _ hz))
    obtain ⟨R, j, hR⟩ := ih (U.erase z) hlt B hb
      (fun w hw => (deg_mono G (erase_subset z U) w).trans_lt
        (hdeg w (mem_erase.mp hw).2))
    have hcard : (U.erase z).card = B.card * (a + 1) :=
      Nat.add_right_cancel ((card_erase_add_one hz).trans e.outside_card)
    apply e.reassemble hz (Q := R)
    apply hR.changeBounds
    intro w hw
    rw [hR.balanced_exact hcard w hw]
    exact ⟨Nat.le_succ _, le_rfl⟩

theorem hs : SpecGate.hajnal_szemeredi_theorem := by
  intro h hh W _ G _ hg
  have hk : (univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, mem_univ _⟩
  have hb : ∀ v ∈ (univ : Finset W), deg G univ v < (univ : Finset (Fin h)).card := by
    intro v _
    rw [deg_univ, card_univ, Fintype.card_fin]
    have := (G.degree_le_maxDegree v).trans hg
    omega
  obtain ⟨P, l, hp⟩ := balanced_partition G univ univ hk hb
  obtain ⟨f, _, proper, he, _⟩ := hp.toFunction
  refine ⟨f, proper, ?_⟩
  intro i j
  rw [he i (mem_univ _), he j (mem_univ _)]
  exact (hp.size i (mem_univ _)).2.trans (Nat.add_le_add_right (hp.size j (mem_univ _)).1 1)

end KPW2003
