import Mathlib

def wishpool_target_prop : Prop :=
  let weight (ell : ℕ) (a : ℕ →₀ ℕ) : ℕ := a.sum (fun i d => d * ell ^ i)
  let partitions (k ell n : ℕ) := {a : ℕ →₀ ℕ // (∀ i, a i ≤ k) ∧ weight ell a = n}
  let count (k ell n : ℕ) : ℕ := Nat.card (partitions k ell n)
  let readout (k ell n : ℕ) : ℝ := Real.log (count k ell n) / Real.log n
  let lowerExponent (k ell : ℕ) : EReal :=
    ⨆ (N : ℕ) (_ : 2 ≤ N), ⨅ (n : ℕ) (_ : N ≤ n), (readout k ell n : EReal)
  ∀ ell : ℕ, 2 ≤ ell → ∀ k : ℕ, ell - 1 ≤ k →
    lowerExponent k ell < lowerExponent (k + 1) ell
