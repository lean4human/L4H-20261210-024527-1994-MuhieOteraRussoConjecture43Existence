import Mathlib

noncomputable def muhieOteraRussoRootCount (G : Type) [Group G] (d : ℕ) : ℕ :=
  Nat.card {x : G // x ^ d = 1}

noncomputable def muhieOteraRussoLocalBreadth (G : Type) [Group G] (d : ℕ) : ℕ :=
  muhieOteraRussoRootCount G d / d

noncomputable def muhieOteraRussoGlobalBreadth (G : Type) [Group G] : ℕ :=
  (Nat.card G).divisors.sup (muhieOteraRussoLocalBreadth G)

def muhieOteraRussoHasNontrivialPartition (G : Type) [Group G] : Prop :=
  ∃ P : Set (Subgroup G),
    (∀ H ∈ P, H ≠ ⊥) ∧
    (∃ H ∈ P, ∃ K ∈ P, H ≠ K) ∧
    ∀ x : G, x ≠ 1 → ∃! H, H ∈ P ∧ x ∈ H

def wishpool_target_prop : Prop :=
  (∃ (G : Type) (_ : Group G) (_ : Finite G),
    IsSimpleGroup G ∧ ¬ muhieOteraRussoHasNontrivialPartition G ∧
      Nat.card G ≤ muhieOteraRussoGlobalBreadth G * (muhieOteraRussoGlobalBreadth G + 1)) ∧
  (∃ (G : Type) (_ : Group G) (_ : Finite G),
    ¬ IsSimpleGroup G ∧ ¬ muhieOteraRussoHasNontrivialPartition G ∧
      Nat.card G ≤ muhieOteraRussoGlobalBreadth G * (muhieOteraRussoGlobalBreadth G + 1))
