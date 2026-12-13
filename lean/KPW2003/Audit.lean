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

theorem verified_bundle :
    SpecGate.kpw_equitable_list_coloring ∧
    SpecGate.hajnal_szemeredi_theorem ∧
    SpecGate.hall_marriage_theorem ∧
    SpecGate.small_capacities_theorem ∧
    SpecGate.dominator_forest_theorem ∧
    SpecGate.prefix_tail_decomposition_theorem :=
  ⟨kpw_equitable_list_coloring,
    hajnal_szemeredi_theorem,
    hall_marriage_theorem,
    small_capacities_theorem,
    dominator_forest_theorem,
    prefix_tail_decomposition_theorem⟩

end KPW2003.Audit

#print axioms KPW2003.kpw_equitable_list_coloring
#print axioms KPW2003.hajnal_szemeredi_theorem
#print axioms KPW2003.hall_marriage_theorem
#print axioms KPW2003.small_capacities_theorem
#print axioms KPW2003.dominator_forest_theorem
#print axioms KPW2003.prefix_tail_decomposition_theorem
#print axioms KPW2003.Audit.spec_gate_kpw_equitable_list_coloring
#print axioms KPW2003.Audit.spec_gate_hajnal_szemeredi_theorem
#print axioms KPW2003.Audit.spec_gate_hall_marriage_theorem
#print axioms KPW2003.Audit.spec_gate_small_capacities_theorem
#print axioms KPW2003.Audit.spec_gate_dominator_forest_theorem
#print axioms KPW2003.Audit.spec_gate_prefix_tail_decomposition_theorem
#print axioms KPW2003.Audit.verified_bundle
