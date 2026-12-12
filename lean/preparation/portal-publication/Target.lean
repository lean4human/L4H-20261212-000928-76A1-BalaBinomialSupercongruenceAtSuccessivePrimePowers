import Mathlib

def wishpool_target_prop : Prop :=
  let a (n : ℕ) : ℤ :=
    Finset.sum (Finset.range (n + 1)) (fun k =>
      Ring.choose (-(n : ℤ)) k * Ring.choose (-(3 * (n : ℤ))) k)
  ∀ (p r : ℕ), Nat.Prime p → 5 ≤ p → 2 ≤ r →
    (p : ℤ) ^ (3 * r + 3) ∣ a (p ^ r) - a (p ^ (r - 1))
