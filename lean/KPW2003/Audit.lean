module

public import KPW2003.Main

@[expose] public section

open scoped Classical BigOperators

namespace KPW2003.Audit

theorem spec_gate_kpw_equitable_list_coloring :
    SpecGate.kpw_equitable_list_coloring =
    (
      ∀ (r k : ℕ), r + 1 ≤ k →
        ∀ (V C : Type) [Fintype V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ r → ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) →
            ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v) ∧
              ∀ ξ : C, (Finset.univ.filter fun v => f v = ξ).card ≤
                (Fintype.card V + k - 1) / k) := rfl

theorem spec_gate_hajnal_szemeredi_theorem :
    SpecGate.hajnal_szemeredi_theorem =
    (
      ∀ (h : ℕ), 1 ≤ h →
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ h - 1 →
            ∃ f : V → Fin h, (∀ u v, G.Adj u v → f u ≠ f v) ∧
              ∀ i j : Fin h, (Finset.univ.filter fun v => f v = i).card ≤
                (Finset.univ.filter fun v => f v = j).card + 1) := rfl

theorem spec_gate_hall_marriage_theorem :
    SpecGate.hall_marriage_theorem =
    (
      ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y] (N : X → Finset Y),
        (∀ S : Finset X, S.card ≤ (S.biUnion N).card) ↔
          ∃ f : X → Y, Function.Injective f ∧ ∀ x, f x ∈ N x) := rfl

theorem spec_gate_small_capacities_theorem :
    SpecGate.small_capacities_theorem =
    (
      ∀ (r k : ℕ), r + 1 ≤ k →
        ∀ (V C : Type) [Fintype V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ r → Fintype.card V ≤ 2 * k →
            ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) →
              ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v) ∧
                ∀ ξ : C, (Finset.univ.filter fun v => f v = ξ).card ≤
                  (Fintype.card V + k - 1) / k) := rfl

theorem spec_gate_dominator_forest_theorem :
    SpecGate.dominator_forest_theorem =
    (
      ∀ (V : Type) [Fintype V] (E : V → V → Prop) (r : V),
        (∀ y, ¬ E r y) → (∀ x, Relation.ReflTransGen E x r) →
          ∃! p : V → V, p r = r ∧ (∀ x, ∃ n : ℕ, p^[n] x = r) ∧
            ∀ x y, x ≠ y → ((∃ n : ℕ, p^[n] x = y) ↔
              ¬ (r ≠ y ∧ Relation.ReflTransGen (fun u v => E u v ∧ u ≠ y) x r))) := rfl

theorem spec_gate_prefix_tail_decomposition_theorem :
    SpecGate.prefix_tail_decomposition_theorem =
    (
      ∀ (V : Type) [Fintype V] [DecidableEq V] (r : V) (p : V → V),
        p r = r → (∀ x, ∃ n : ℕ, p^[n] x = r) →
        let U := Finset.univ.erase r
        let D := fun y => U.filter fun x => x ≠ y ∧ ∃ n : ℕ, p^[n] x = y
        let matching := fun M : Finset V =>
          M ⊆ U ∧ Set.InjOn p (↑M : Set V) ∧ Disjoint M (M.image p)
        let cost := fun (ρ : V → ℚ) (w : V) =>
          ∑ q ∈ (insert (p w) (D (p w))).erase w, (1 + ρ w - ρ q)
        ∀ (M : Finset V), matching M → (∀ N, matching N → N.card ≤ M.card) →
          let ℓ := U.card - M.card
          ∀ (m : ℕ), U.card + 1 ≤ m → 2 * ℓ + 1 ≤ m →
            ∃ X Y : Finset V, X ∪ Y = U ∧ Disjoint X Y ∧
              (∀ x ∈ X, ∀ n : ℕ, p^[n] x ≠ r → p^[n] x ∈ X) ∧
              X.card ≤ ℓ + 1 ∧
              (let ρ := fun w => if w ∈ Y then (1 : ℚ) else 0
               let α := fun w => cost ρ w / m
               (∀ w ∈ U, 0 ≤ α w ∧ α w ≤ 1) ∧
               (∀ v ∈ U, p v ≠ r → α (p v) + α v ≤ 1) ∧
               (∀ w ∈ U, p w = r → α w = (X.card : ℚ) / m)) ∧
              (X.card = ℓ + 1 → U.card + 2 ≤ m →
                ∃ ρ α : V → ℚ, ρ r = 0 ∧ (∀ w, 0 ≤ ρ w ∧ ρ w ≤ 1) ∧
                  (∑ w ∈ U, ρ w) = (Y.card : ℚ) + 1 ∧
                  (∀ w ∈ U, 0 ≤ α w ∧ α w ≤ 1 ∧ cost ρ w ≤ m * α w) ∧
                  (∀ v ∈ U, p v ≠ r → α (p v) + α v ≤ 1) ∧
                  (∀ w ∈ U, p w = r → α w = ((X.card : ℚ) + 1) / m))) := rfl

theorem spec_gate_weighted_partial_cover_bound :
    SpecGate.weighted_partial_cover_bound =
    (
      ∀ (V C : Type) [DecidableEq C] (G : SimpleGraph V) (H : Finset V) (A E : Finset C)
        (par : C → C) (rank : C → ℕ) (wit : C → V) (R : C → Finset V)
        (hit : V → Finset C) (a m s c p : ℕ),
        let d := fun y => (H.filter (G.Adj y)).card
        let unmarked := fun y => (hit y).filter fun i =>
          ¬ ∃ e ∈ E, par e = i ∧ G.Adj y (wit e)
        let b := fun (Ω : Finset C) (y : V) =>
          (E.filter fun e => e ∉ Ω ∧ par e ∉ Ω ∧ G.Adj y (wit e)).card
        H.card = m * s + 1 → (∑ i ∈ A, (R i).card) + c + 1 + p = a * s →
        (∀ i ∈ E ∪ E.image par, i ∈ A ∧ (R i).card + 1 = s) →
        (∀ y ∈ H, hit y ⊆ A ∧ a + (1 + d y) ≤ m + (hit y).card ∧
          1 + d y + b ∅ y ≤ m ∧ (∀ e ∈ E, G.Adj y (wit e) → e ∉ hit y)) →
        (∀ y ∈ H, ∀ i ∈ unmarked y, ∃ v ∈ R i, G.Adj y v) →
        (∀ i ∈ A, ∀ v ∈ R i, ∀ y ∈ H, ∀ z ∈ H, i ∈ unmarked y → i ∈ unmarked z →
          G.Adj y v → G.Adj z v → y ≠ z → G.Adj y z) →
        E.card ≤ c → (∀ e ∈ E, rank (par e) < rank e) →
        ∀ w : V → ℚ, (∀ y ∈ H, 0 ≤ w y) →
          (∀ T ⊆ H, (∀ y ∈ T, ∀ z ∈ T, y ≠ z → G.Adj y z) → (∑ y ∈ T, w y) ≤ 1) →
          (H.card : ℚ) ≤ (∑ y ∈ H, w y * (1 + (d y : ℚ))) →
          let x := (∑ y ∈ H, w y) - s
          0 < x ∧
          (∀ Ω ⊆ E ∪ E.image par,
            ((a : ℚ) - m - Ω.card) * x + c - Ω.card + 2 + p ≤
              ∑ y ∈ H, w y * b Ω y) ∧
          a + 1 ≤ 2 * m ∧
          ∃ M : Finset C, (M ⊆ E ∧ Set.InjOn par (↑M : Set C) ∧ Disjoint M (M.image par)) ∧
            a + 1 ≤ m + M.card) := rfl

theorem spec_gate_unified_shortfall_closure :
    SpecGate.unified_shortfall_closure =
    (
      (∀ (m b s z L c h n₁ n₂ M X η v g ι : ℚ),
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
          P * θ - saving₁ - saving₂ - m * M ≤ common ∧ common < m * (2 * (z - 1) + c)) ∧
      ∀ (r k : ℕ), r + 1 ≤ k →
        ∀ (V C : Type) [Fintype V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ r → ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) →
            ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v) ∧
              ∀ ξ : C, (Finset.univ.filter fun v => f v = ξ).card ≤
                (Fintype.card V + k - 1) / k) := rfl

theorem spec_gate_section7_obstructions :
    SpecGate.section7_obstructions =
    (
      let r : ℕ := 4031
      let k : ℕ := 4032
      let s : ℕ := 3000
      let b : ℕ := 4000
      let m : ℕ := 18
      let a := k - b
      let c : ℕ := 29
      let z := a - c
      let cut := fun d : ℕ => ((Finset.range d).filter fun i =>
        i = 0 ∨ m ≤ (d - i) + (d - i - 1)).card
      let ρ := fun (d i : ℕ) => if i ≤ cut d then 0 else 1
      let cost := fun (d i : ℕ) => ∑ q ∈ Finset.range (d + 1),
        if i ≤ q ∧ q ≠ i + 1 then 1 + ρ d (i + 1) - ρ d q else 0
      let legal := fun d : ℕ =>
        d + 1 ≤ m ∧ 2 * (d - (d + 1) / 2) + 1 ≤ m ∧ cost d 0 = cut d ∧
        (∑ i ∈ Finset.range d, ρ d (i + 1)) = d - cut d ∧
        ∀ i ∈ Finset.range d, cost d i ≤ m ∧ (0 < i → cost d (i - 1) + cost d i ≤ m)
      let X := cut 13 + cut 13 + cut 3
      let j := (13 - cut 13) + (13 - cut 13) + (3 - cut 3)
      let F := (X : ℚ) / m
      let γ := (b : ℚ) + m
      let span := fun i : ℕ => if i < 13 then 13 - i else if i < 26 then 26 - i else 29 - i
      (r + 1 = k ∧ a = 32 ∧ z = 3 ∧ a - m - 1 = 13 ∧ a - m + 1 = 15 ∧
        13 + 13 + 3 = c ∧ legal 13 ∧ legal 3 ∧ cut 13 = 4 ∧ cut 3 = 1 ∧
        X = 9 ∧ j = 20 ∧ a - m - 1 ≤ j ∧ F = 1 / 2 ∧
        2 * ((z : ℚ) - 1) + c = 33 ∧ (γ + j + 2) * (F - 1) = -2020 ∧
        (∀ total M σ T N D : ℚ, 0 ≤ M + σ → 0 ≤ N → 2 * (a : ℚ) + γ + M ≤ total →
          (legal 13 → legal 3 → total ≤ (c : ℚ) - σ + (γ + 2) * F + T - m * N - D) →
          T ≤ j * (F - 1) + ((a : ℚ) - 1 - j) * N + D → (33 : ℚ) ≤ -2020) ∧ ¬ (33 : ℚ) ≤ -2020) ∧
      116188 < (116899 : ℕ) ∧ 116899 < (378279 : ℕ) ∧
      ∀ (V C : Type) [DecidableEq V] [DecidableEq C] (G : SimpleGraph V)
        (H : Finset V) (E : Finset C) (wit : C → V),
        let d := fun v => (H.filter (G.Adj v)).card
        let w := fun y => 1 / (1 + (d y : ℚ))
        let hits := fun y => (E.filter fun e => G.Adj y (wit e)).card
        let W := ∑ e ∈ E, d (wit e)
        let degreeBound := E.card ≤ c ∧ ∀ e ∈ E, d (wit e) ≤ r
        let threePaths := ∃ slot : C → ℕ, Set.InjOn slot (↑E : Set C) ∧
          ∀ e ∈ E, slot e < c ∧ ∃ (dA : ℕ) (moves : Finset ℕ),
            d (wit e) + dA ≤ r ∧ a ≤ 1 + dA + moves.card ∧ moves ⊆ Finset.range (span (slot e))
        W = (∑ y ∈ H, hits y) ∧
        (degreeBound → W ≤ 116899) ∧ (threePaths → W ≤ 116188) ∧
        ∀ N T : Finset V, H = N ∪ T → Disjoint N T → N.card = 5999 * 9 → T.card = 10 →
          (∀ y ∈ N, d y = 8) → (∀ y ∈ T, d y = 9) →
          H.card = m * s + 1 ∧ (∑ y ∈ H, w y) = 6000 ∧
          ∀ (A : Finset C) (par : C → C) (R : C → Finset V) (hit : V → Finset C),
            let unmarked := fun y => (hit y).filter fun i =>
              ¬ ∃ e ∈ E, par e = i ∧ G.Adj y (wit e)
            (∑ i ∈ A, (R i).card) + c + 1 = a * s →
            (∀ i ∈ E ∪ E.image par, i ∈ A ∧ (R i).card + 1 = s) →
            (∀ y ∈ H, hit y ⊆ A ∧ a + (1 + d y) ≤ m + (hit y).card ∧
              1 + d y + hits y ≤ m ∧ (∀ e ∈ E, G.Adj y (wit e) → e ∉ hit y)) →
            (∀ y ∈ H, ∀ i ∈ unmarked y, ∃ v ∈ R i, G.Adj y v) →
            (∀ i ∈ A, ∀ v ∈ R i, ∀ y ∈ H, ∀ u ∈ H, i ∈ unmarked y → i ∈ unmarked u →
              G.Adj y v → G.Adj u v → y ≠ u → G.Adj y u) →
            42031 ≤ (∑ y ∈ H, w y * hits y) ∧ 378279 ≤ W ∧ ¬ (degreeBound ∨ threePaths)) := rfl

theorem verified_bundle :
    SpecGate.kpw_equitable_list_coloring ∧
    SpecGate.hajnal_szemeredi_theorem ∧
    SpecGate.hall_marriage_theorem ∧
    SpecGate.small_capacities_theorem ∧
    SpecGate.dominator_forest_theorem ∧
    SpecGate.prefix_tail_decomposition_theorem ∧
    SpecGate.weighted_partial_cover_bound ∧
    SpecGate.unified_shortfall_closure ∧
    SpecGate.section7_obstructions :=
  ⟨kpw_equitable_list_coloring,
    hajnal_szemeredi_theorem,
    hall_marriage_theorem,
    small_capacities_theorem,
    dominator_forest_theorem,
    prefix_tail_decomposition_theorem,
    weighted_partial_cover_bound,
    unified_shortfall_closure,
    section7_obstructions⟩

end KPW2003.Audit

#print axioms KPW2003.kpw_equitable_list_coloring
#print axioms KPW2003.hajnal_szemeredi_theorem
#print axioms KPW2003.hall_marriage_theorem
#print axioms KPW2003.small_capacities_theorem
#print axioms KPW2003.dominator_forest_theorem
#print axioms KPW2003.prefix_tail_decomposition_theorem
#print axioms KPW2003.weighted_partial_cover_bound
#print axioms KPW2003.unified_shortfall_closure
#print axioms KPW2003.section7_obstructions
#print axioms KPW2003.Audit.spec_gate_kpw_equitable_list_coloring
#print axioms KPW2003.Audit.spec_gate_hajnal_szemeredi_theorem
#print axioms KPW2003.Audit.spec_gate_hall_marriage_theorem
#print axioms KPW2003.Audit.spec_gate_small_capacities_theorem
#print axioms KPW2003.Audit.spec_gate_dominator_forest_theorem
#print axioms KPW2003.Audit.spec_gate_prefix_tail_decomposition_theorem
#print axioms KPW2003.Audit.spec_gate_weighted_partial_cover_bound
#print axioms KPW2003.Audit.spec_gate_unified_shortfall_closure
#print axioms KPW2003.Audit.spec_gate_section7_obstructions
#print axioms KPW2003.Audit.verified_bundle
