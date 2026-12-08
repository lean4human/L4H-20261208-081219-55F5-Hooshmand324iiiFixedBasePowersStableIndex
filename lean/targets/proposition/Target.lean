import Mathlib.Basic.Denumerable
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Minimal

/-- The powers of the fixed base k, including exponent zero. -/
def Hooshmand324iii.powers (k : ℕ) : Set ℤ :=
  Set.range fun n : ℕ => (k : ℤ) ^ n

/-- The translates A + b with b in B are pairwise disjoint. -/
def Hooshmand324iii.packing (A B : Set ℤ) : Prop :=
  B.PairwiseDisjoint fun b => (fun a : ℤ => a + b) '' A

/-- Hooshmand, arXiv:2604.08724v1, Problem 3.24(iii), p. 24. -/
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ B : Set ℤ,
    Maximal (Hooshmand324iii.packing (Hooshmand324iii.powers k)) B →
      Nonempty (B ≃ ℕ)
