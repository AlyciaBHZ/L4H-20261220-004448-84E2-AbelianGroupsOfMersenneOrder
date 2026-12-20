import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

def wishpool_target_prop : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = 2 ^ p - 1 →
      ∀ x y : G, x * y = y * x
