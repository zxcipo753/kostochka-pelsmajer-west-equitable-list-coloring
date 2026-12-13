module

public import KPW2003.SpecGates

@[expose] public section

open scoped Classical

namespace KPW2003

variable {V : Type} {r : V} {p : V → V} {x y z : V}

def Above (p : V → V) (x y : V) : Prop := ∃ n : ℕ, p^[n] x = y

theorem Above.refl (p : V → V) (x : V) : Above p x x := ⟨0, rfl⟩

theorem Above.step (p : V → V) (x : V) : Above p x (p x) := ⟨1, rfl⟩

theorem Above.trans (h : Above p x y) (k : Above p y z) : Above p x z := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

theorem Above.tail (h : Above p x y) (hne : x ≠ y) : Above p (p x) y := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact (hne hn).elim
  | succ n => exact ⟨n, hn⟩

theorem Above.compare (h : Above p x y) (k : Above p x z) :
    Above p y z ∨ Above p z y := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := k
  rcases le_total i j with hij | hji
  · exact .inl ⟨j - i, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]⟩
  · exact .inr ⟨i - j, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hji]⟩

structure Rooted (p : V → V) (r : V) : Prop where
  fixed : p r = r
  reaches : ∀ x, Above p x r

namespace Rooted

variable (t : Rooted p r)

noncomputable def depth (t : Rooted p r) (x : V) : ℕ := Nat.find (t.reaches x)

include t in
theorem parent_lt (hx : x ≠ r) : t.depth (p x) < t.depth x := by
  have hh : p^[t.depth x] x = r := Nat.find_spec (t.reaches x)
  cases he : t.depth x with
  | zero =>
    rw [he] at hh
    exact (hx hh).elim
  | succ n =>
    rw [he] at hh
    exact Nat.lt_succ_of_le (Nat.find_min' (t.reaches (p x)) (show p^[n] (p x) = r from hh))

include t in
theorem parent_ne (hx : x ≠ r) : p x ≠ x := by
  intro he
  have hl := t.parent_lt hx
  rw [he] at hl
  exact (lt_irrefl _ hl)

include t in
theorem depth_le (h : Above p x y) : t.depth y ≤ t.depth x := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    by_cases he : p^[n] x = r
    · rw [he, t.fixed]
    exact (t.parent_lt he).le

include t in
theorem depth_lt (h : Above p x y) (hne : x ≠ y) : t.depth y < t.depth x := by
  have hx : x ≠ r := by
    rintro rfl
    obtain ⟨n, hn⟩ := h
    exact hne ((Function.iterate_fixed t.fixed n).symm.trans hn)
  exact (t.depth_le (h.tail hne)).trans_lt (t.parent_lt hx)

include t in
theorem antisymm (h : Above p x y) (k : Above p y x) : x = y := by
  by_contra hn
  exact (t.depth_lt h hn).not_ge (t.depth_le k)

end Rooted
end KPW2003
