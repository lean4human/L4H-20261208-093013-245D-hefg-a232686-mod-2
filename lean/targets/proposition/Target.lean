import Mathlib.RingTheory.PowerSeries.Derivative

open PowerSeries

def hannaA232686IsGF (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 1 ∧
    derivative (R := ℚ) A = (A.subst (X * derivative (R := ℚ) A)) ^ 2

def wishpool_target_prop : Prop :=
  (∃! A : PowerSeries ℚ, hannaA232686IsGF A) ∧
    ∀ A : PowerSeries ℚ, hannaA232686IsGF A →
      ∃ a : ℕ → ℤ,
        (∀ n : ℕ, (n.factorial : ℚ) * coeff n A = (a n : ℚ)) ∧
          ∀ n : ℕ, 2 ≤ n → (2 : ℤ) ∣ a n
