module

public import KPW2003.Small
public import KPW2003.Deletion

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K A : Finset C}
  {P : C → Finset V} {k d : ℕ} {i j : C} {v x : V}

omit [DecidableEq C] in
theorem Pack.remove (h : Pack G L S K P 0 d) (hv : v ∈ S) :
    Hole G L S K (fun i => (P i).erase v) 0 d v := by
  refine ⟨hv, ?_⟩
  constructor
  · exact fun _ hi => erase_subset_erase _ (h.sub _ hi)
  · intro w hw
    obtain ⟨i, hi, hm⟩ := h.covers _ (mem_erase.mp hw).2
    exact ⟨i, hi, mem_erase.mpr ⟨(mem_erase.mp hw).1, hm⟩⟩
  · exact fun _ hi _ hj _ hw hz =>
      h.sep _ hi _ hj _ (mem_erase.mp hw).2 (mem_erase.mp hz).2
  · exact fun _ hi _ hw _ hz => h.stable _ hi _ (mem_erase.mp hw).2 _ (mem_erase.mp hz).2
  · exact fun _ hi _ hw => h.listed _ hi _ (mem_erase.mp hw).2
  exact fun _ hi => ⟨Nat.zero_le _, card_erase_le.trans (h.size _ hi).2⟩

-- A transfer into a short class which stays short is forbidden whenever
-- it creates a new nonempty short class and does not destroy the source.
set_option maxHeartbeats 1800000 in
theorem no_split (h : Hole G L S K P 0 d x)
    (best : ∀ Q y, Hole G L S K Q 0 d y → (short K Q d).card ≤ (short K P d).card)
    (hi : i ∈ K) (hj : j ∈ K) (hbig : 2 ≤ (P i).card)
    (hnew : (P i).card = d ∨ (P j).card = 0)
    (hs : (P j).card + 1 < d) (hv : v ∈ P i) (hf : Fits G L P v j) : False := by
  have hn : i ≠ j := by rintro rfl; omega
  have hvj : v ∉ P j := fun hh => hn (h.pack.sep _ hi _ hj v hv hh)
  let R := fun a => (P a).erase v
  have hr : R j = P j := erase_eq_of_notMem hvj
  have hx := h.pack.remove (h.pack.sub i hi hv)
  have hfit : Fits G L R v j := by unfold Fits; rw [hr]; exact hf
  let Q := Function.update R j (insert v (R j))
  have hQ : Hole G L S K Q 0 d x :=
    ⟨h.mem, hx.fill hj (show (R j).card < d by rw [hr]; omega) hfit⟩
  have hiq : i ∈ short K Q d := by
    refine mem_filter.mpr ⟨hi, ?_⟩
    unfold Q R
    rw [Function.update_of_ne hn]
    have := card_erase_add_one hv
    have := (h.pack.size i hi).2
    omega
  have hjq : j ∈ short K Q d := by
    refine mem_filter.mpr ⟨hj, ?_⟩
    unfold Q
    rw [Function.update_self, hr, card_insert_of_notMem hvj]
    exact ⟨hs, Nat.succ_pos _⟩
  have hsub : short K P d ⊆ short K Q d := by
    intro a ha
    by_cases hai : a = i
    · exact hai.symm ▸ hiq
    by_cases haj : a = j
    · exact haj.symm ▸ hjq
    obtain ⟨hak, hs'⟩ := mem_filter.mp ha
    have hn' : v ∉ P a := fun k => hai (h.pack.sep _ hak _ hi _ k hv)
    refine mem_filter.mpr ⟨hak, ?_⟩
    unfold Q R
    rw [Function.update_of_ne haj, erase_eq_of_notMem hn']
    exact hs'
  have hstrict : short K P d ⊂ short K Q d := by
    refine ⟨hsub, ?_⟩
    intro rev
    have h1 := (mem_filter.mp (rev hiq)).2.1
    have h2 := (mem_filter.mp (rev hjq)).2.2
    omega
  exact (card_lt_card hstrict).not_ge (best Q x hQ)

theorem root_saturated (h : Hole G L S K P 0 d x)
    (best : ∀ Q y, Hole G L S K Q 0 d y → (short K Q d).card ≤ (short K P d).card)
    (hd : 3 ≤ d) (hi : i ∈ K) (hj : j ∈ K) (hfull : (P i).card = d)
    (hshort : (P j).card < d) (hv : v ∈ P i) (hf : Fits G L P v j) :
    (P j).card + 1 = d := by
  by_contra he
  exact no_split h best hi hj (by omega) (Or.inl hfull) (by omega) hv hf

-- Empty names are also retained when testing accessibility.
structure Instance (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V)
    (K : Finset C) (k d : ℕ) : Prop where
  positive : 0 < k
  capacity : 3 ≤ d
  order : S.card ≤ k * d
  degree : ∀ v ∈ S, deg G S v < k
  lists : ∀ v ∈ S, (K.filter (L v)).card = k

structure Critical (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V)
    (K : Finset C) (k d : ℕ) (A : Finset C) (P : C → Finset V) (x : V) : Prop where
  data : Instance G L S K k d
  peak : Peak G L S K A P 0 d x
  first : ∀ Q y, Hole G L S K Q 0 d y → (short K Q d).card ≤ (short K P d).card

theorem Critical.unused (e : Critical G L S K k d A P x) (hv : v ∈ S)
    (hj : j ∈ K) (hempty : P j = ∅) (hl : L v j) :
    ∃ i ∈ A, v ∈ P i ∧ (P i).card = 1 := by
  have hd := e.data.capacity
  have hf : Fits G L P v j := ⟨hl, by rw [hempty]; simp⟩
  have hs : (P j).card = 0 := card_eq_zero.mpr hempty
  have hja : j ∈ A := by
    by_contra hn
    have := e.peak.full (mem_sdiff.mpr ⟨hj, hn⟩)
    omega
  have hm : v ∈ A.biUnion P := by
    by_contra hn
    obtain ⟨w, hw, _⟩ := deg_pos.mp (e.peak.meets (mem_sdiff.mpr ⟨hv, hn⟩) hja hl)
    exact notMem_empty w (hempty ▸ hw)
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hm
  refine ⟨i, hi, hvi, ?_⟩
  have hp := card_pos.mpr (show (P i).Nonempty from ⟨_, hvi⟩)
  by_contra he
  exact no_split e.peak.hole e.first (e.peak.sub hi) hj (by omega)
    (Or.inr hs) (by omega) hvi hf

-- At the hole a listed name not used by a neighbor must be inaccessible
-- and full. Inserting the hole there realizes the unique excess of one.
theorem Critical.excess (e : Critical G L S K k d A P x) :
    ∃ i ∈ K \ A, Fits G L P x i ∧ (insert x (P i)).card = d + 1 := by
  let J := K.filter (L x)
  have hx := e.peak.hole.mem
  have hc : J.card = k := e.data.lists x hx
  have hsub : J ⊆ K := filter_subset ..
  have hmiss : ∃ i ∈ J, Fits G L P x i := by
    by_contra hn
    have hh : J.card * 1 ≤ ∑ i ∈ J, deg G (P i) x := by
      apply sum_lower
      intro i hi
      by_contra h
      exact hn ⟨i, hi, (mem_filter.mp hi).2, fun w hw he => h (deg_pos.mpr ⟨w, hw, he⟩)⟩
    have hd := e.peak.hole.pack.degree_bound (erase_subset x S) hsub Subset.rfl x
    have := e.data.degree x hx
    omega
  obtain ⟨i, hi, hf⟩ := hmiss
  have hn : i ∉ A := fun h => e.peak.impossible
    (e.peak.ready.augment e.peak.sub e.peak.hole h hf)
  have hb : i ∈ K \ A := mem_sdiff.mpr ⟨hsub hi, hn⟩
  exact ⟨i, hb, hf, by rw [card_insert_of_notMem (e.peak.hole.out (hsub hi)), e.peak.full hb]⟩

theorem pack_edgeless (h : Instance G L S K k d) (hn : ∀ u v, ¬ G.Adj u v) :
    ∃ P, Pack G L S K P 0 d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · subst S
      refine ⟨fun _ => ∅, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp
      · simp
      · simp
      · simp [Stable]
      · simp
      simp
    have h' : Instance G L (S.erase v) K k d :=
      ⟨h.positive, h.capacity, card_erase_le.trans h.order,
        fun w hw => (deg_mono _ (erase_subset ..) _).trans_lt (h.degree w (mem_erase.mp hw).2),
        fun w hw => h.lists w (mem_erase.mp hw).2⟩
    obtain ⟨P, hp⟩ := ih _ (erase_ssubset hv) h'
    have hh : Hole G L S K P 0 d v := ⟨hv, hp⟩
    let J := K.filter (L v)
    have hc : J.card = k := h.lists v hv
    have hs : J ⊆ K := filter_subset ..
    by_contra bad
    have hlow : J.card * d ≤ ∑ i ∈ J, (P i).card := by
      apply sum_lower
      intro i hi
      exact le_of_not_gt fun ht => bad ⟨_, hh.fill (hs hi) ht
        ⟨(mem_filter.mp hi).2, fun w _ => hn v w⟩⟩
    have hu := hlow.trans (sum_le_sum_of_subset (f := fun i => (P i).card) hs)
    rw [hc, hp.total] at hu
    have := card_erase_add_one hv
    have := h.order
    omega

-- Minimize the edge count with vertex set and lists fixed. Removing an
-- endpoint from the coloring of H minus one edge gives the one-hole state.
set_option maxHeartbeats 1800000 in
theorem reduce_to_critical [Fintype V] (h : Instance G L univ K k d)
    (bad : ¬ ∃ P, Pack G L univ K P 0 d) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∃ A P x, Critical H L univ K k d A P x := by
  let D := univ.filter fun H : SimpleGraph V => H ≤ G ∧ ¬ ∃ P, Pack H L univ K P 0 d
  have hg : G ∈ D := mem_filter.mpr ⟨mem_univ _, le_rfl, bad⟩
  let edges := fun R : SimpleGraph V => (univ : Finset (Sym2 V)).filter fun e => e ∈ R.edgeSet
  obtain ⟨H, hH, hmin⟩ := exists_min_image D (fun R => (edges R).card) ⟨G, hg⟩
  obtain ⟨_, hle, hbad⟩ := mem_filter.mp hH
  have hh : Instance H L univ K k d := by
    refine ⟨h.positive, h.capacity, h.order, ?_, h.lists⟩
    intro v hv
    apply lt_of_le_of_lt _ (h.degree v hv)
    unfold deg
    apply card_le_card
    intro w hw
    exact mem_neighbors.mpr ⟨mem_univ _, hle (mem_neighbors.mp hw).2⟩
  have hex : ∃ u v, H.Adj u v := by
    by_contra hn
    exact hbad (pack_edgeless hh fun u v he => hn ⟨u, v, he⟩)
  obtain ⟨u, v, huv⟩ := hex
  let J := H.deleteEdges {s(u, v)}
  have hj : J < H := by
    refine lt_of_le_not_ge (H.deleteEdges_le _) ?_
    intro hr
    exact (SimpleGraph.deleteEdges_adj.mp (hr huv)).2 (Set.mem_singleton _)
  have good : ∃ P, Pack J L univ K P 0 d := by
    by_contra hn
    have hjD : J ∈ D := mem_filter.mpr ⟨mem_univ _, hj.le.trans hle, hn⟩
    have hlt : edges J ⊂ edges H := by
      have hss := SimpleGraph.edgeSet_strict_mono hj
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => ?_, fun heq => ?_⟩
      · simp only [edges, mem_filter, mem_univ, true_and] at he ⊢
        exact hss.1 he
      · apply hss.2
        intro e he
        have h1 : e ∈ edges H := by simp [edges, he]
        rw [← heq] at h1
        simpa [edges] using h1
    exact (card_lt_card hlt).not_ge (hmin J hjD)
  obtain ⟨P, hp⟩ := good
  have hr := (hp.remove (v := u) (mem_univ _)).pack
  have hole : Hole H L univ K (fun i => (P i).erase u) 0 d u := by
    refine ⟨mem_univ _, hr.sub, hr.covers, hr.sep, ?_, hr.listed, hr.size⟩
    intro i hi a ha b hb hab
    apply hr.stable i hi a ha b hb
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hab, ?_⟩
    intro hmem
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with h' | h'
    · exact (mem_erase.mp ha).1 h'.1
    exact (mem_erase.mp hb).1 h'.2
  obtain ⟨Q, x, A, hq, best⟩ := lex_peak hole hbad
  exact ⟨H, hle, A, Q, x, hh, hq, best⟩

theorem main_of_critical
    (close : ∀ (W D : Type) [DecidableEq W] [DecidableEq D]
      (F : SimpleGraph W) (M : W → D → Prop) (T : Finset W) (J : Finset D)
      (k d : ℕ) (B : Finset D) (Q : D → Finset W) (w : W),
      Critical F M T J k d B Q w → False) :
    SpecGate.kpw_equitable_list_coloring := by
  intro r k hk W D _ _ F _ hF M hM
  by_cases h : Fintype.card W ≤ 2 * k
  · exact small r k hk W D F hF h M hM
  have hk' : 0 < k := by omega
  let d := (Fintype.card W + k - 1) / k
  have hd : 3 ≤ d := by
    have h' : ¬d ≤ 2 := fun hh => h ((capacity_le_iff _ _ _ hk').mp hh)
    omega
  obtain ⟨N, hn, he⟩ := trim_lists M hM
  let K := univ.biUnion N
  let L := fun v c => c ∈ N v
  have hi : Instance F L univ K k d := by
    refine ⟨hk', hd, ?_, ?_, ?_⟩
    · rw [card_univ, Nat.mul_comm]
      exact (capacity_le_iff _ _ _ hk').mp le_rfl
    · intro v _
      rw [deg_univ]
      exact ((F.degree_le_maxDegree v).trans hF).trans_lt hk
    intro v _
    rw [← he v]
    congr 1
    ext c
    simp only [mem_filter, L, K]
    exact ⟨fun hc => hc.2, fun hc => ⟨mem_biUnion.mpr ⟨v, mem_univ _, hc⟩, hc⟩⟩
  have hp : ∃ P, Pack F L univ K P 0 d := by
    by_contra bad
    obtain ⟨H, _, A, P, x, e⟩ := reduce_to_critical hi bad
    exact close W D H L univ K k d A P x e
  obtain ⟨P, hp⟩ := hp
  obtain ⟨f, hl, hf, _, hc⟩ := hp.toFunction
  exact ⟨f, fun v => hn v (hl v), hf, hc⟩

end KPW2003
