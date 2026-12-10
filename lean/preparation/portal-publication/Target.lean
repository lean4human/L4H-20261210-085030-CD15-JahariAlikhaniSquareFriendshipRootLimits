import Mathlib

open scoped BigOperators

/-- Each petal runs from the hub through positions 0, 1, 2 and back to the hub. -/
def squareFriendshipGraph (n : ℕ) : SimpleGraph (Option (Fin n × Fin 3)) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some (_, a) | some (_, a), none => a ≠ 1
    | some (i, a), some (j, b) =>
      i = j ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)
  symm.symm := by
    rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
  loopless.irrefl := by
    rintro (_ | ⟨i, a⟩) h
    · exact h
    · rcases h.2 with h | h <;> omega

noncomputable def squareFriendshipDominationEval (n : ℕ) (z : ℂ) : ℂ := by
  classical
  let vertexSubsets := (Finset.univ : Finset (Option (Fin n × Fin 3))).powerset
  let dominatingSets := vertexSubsets.filter fun S =>
    ∀ v : Option (Fin n × Fin 3), v ∉ S →
      ∃ u ∈ S, (squareFriendshipGraph n).Adj v u
  exact ∑ S ∈ dominatingSets, z ^ S.card

def squareFriendshipRootLimit (z : ℂ) : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, 1 ≤ n → N ≤ n → squareFriendshipDominationEval n z = 0) ∨
  (∀ ε : ℝ, 0 < ε → ∃ w : ℂ, w ≠ z ∧ dist w z < ε ∧
    ∃ n : ℕ, 1 ≤ n ∧ squareFriendshipDominationEval n w = 0)

/-- Jahari and Alikhani, arXiv:1501.05856v1, Conjecture 2 and Definition 1. -/
def wishpool_target_prop : Prop :=
  ∃ (center rotation : ℂ) (a b : ℝ), ‖rotation‖ = 1 ∧ 0 < a ∧ 0 < b ∧
    ∀ z : ℂ,
      let w := rotation * (z - center)
      squareFriendshipRootLimit z ↔ (w.re / a) ^ 2 - (w.im / b) ^ 2 = 1
