module

public import Mathlib

@[expose] public section

open scoped Classical BigOperators

namespace KPW2003.SpecGate

def kpw_equitable_list_coloring : Prop :=
  ∀ (r k : ℕ), r + 1 ≤ k →
    ∀ (V C : Type) [Fintype V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ r → ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) →
        ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v) ∧
          ∀ ξ : C, (Finset.univ.filter fun v => f v = ξ).card ≤
            (Fintype.card V + k - 1) / k

def hajnal_szemeredi_theorem : Prop :=
  ∀ (h : ℕ), 1 ≤ h →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ h - 1 →
        ∃ f : V → Fin h, (∀ u v, G.Adj u v → f u ≠ f v) ∧
          ∀ i j : Fin h, (Finset.univ.filter fun v => f v = i).card ≤
            (Finset.univ.filter fun v => f v = j).card + 1

def hall_marriage_theorem : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y] (N : X → Finset Y),
    (∀ S : Finset X, S.card ≤ (S.biUnion N).card) ↔
      ∃ f : X → Y, Function.Injective f ∧ ∀ x, f x ∈ N x

def small_capacities_theorem : Prop :=
  ∀ (r k : ℕ), r + 1 ≤ k →
    ∀ (V C : Type) [Fintype V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ r → Fintype.card V ≤ 2 * k →
        ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) →
          ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v) ∧
            ∀ ξ : C, (Finset.univ.filter fun v => f v = ξ).card ≤
              (Fintype.card V + k - 1) / k

-- Avoiding y requires avoiding it at the start of every edge and at the final vertex.
def dominator_forest_theorem : Prop :=
  ∀ (V : Type) [Fintype V] (E : V → V → Prop) (r : V),
    (∀ y, ¬ E r y) → (∀ x, Relation.ReflTransGen E x r) →
      ∃! p : V → V, p r = r ∧ (∀ x, ∃ n : ℕ, p^[n] x = r) ∧
        ∀ x y, x ≠ y → ((∃ n : ℕ, p^[n] x = y) ↔
          ¬ (r ≠ y ∧ Relation.ReflTransGen (fun u v => E u v ∧ u ≠ y) x r))

-- A matching is recorded by its child endpoints. Distinct parents and disjoint
-- endpoint sets are precisely the two extra conditions on this representation.
def prefix_tail_decomposition_theorem : Prop :=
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
              (∀ w ∈ U, p w = r → α w = ((X.card : ℚ) + 1) / m))

end KPW2003.SpecGate
