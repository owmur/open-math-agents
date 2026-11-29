import Mathlib

/-!
# Algebra used in the paper draft on rare distances

The first theorem supplies the integer parametrization used in the equal-length
count. The second verifies the inequality that controls the width of the set of
starting points for a fixed displacement.
-/

namespace RareDistances

private theorem perpendicular_integer_multiples (a b x y : ℤ)
    (primitive : a.gcd b = 1) (orthogonal : a * x + b * y = 0) :
    ∃ h : ℤ, x = -b * h ∧ y = a * h := by
  have bezout := Int.gcd_eq_gcd_ab a b
  rw [primitive, Nat.cast_one] at bezout
  let r := Int.gcdA a b
  let s := Int.gcdB a b
  change 1 = a * r + b * s at bezout
  refine ⟨r * y - s * x, ?_, ?_⟩
  · linear_combination x * bezout + r * orthogonal
  · linear_combination y * bezout + s * orthogonal

/-- Distinct integer vectors of equal length factor into a primitive direction
and two integer coefficients, with a product identity for the squared lengths. -/
theorem equal_length_integer_factorization
    (x₁ y₁ x₂ y₂ : ℤ) (different : x₁ ≠ x₂ ∨ y₁ ≠ y₂)
    (sameLength : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2) :
    ∃ (a b : ℤ) (g : ℕ) (h : ℤ),
      0 < g ∧ a.gcd b = 1 ∧
      2 * x₁ = a * g - b * h ∧ 2 * y₁ = b * g + a * h ∧
      2 * x₂ = -(a * g) - b * h ∧ 2 * y₂ = -(b * g) + a * h ∧
      4 * (x₁ ^ 2 + y₁ ^ 2) = (a ^ 2 + b ^ 2) * ((g : ℤ) ^ 2 + h ^ 2) := by
  have positiveGcd : 0 < (x₁ - x₂).gcd (y₁ - y₂) := by
    by_contra! notPositive
    have gcdZero : (x₁ - x₂).gcd (y₁ - y₂) = 0 := by omega
    have dividesX := Int.gcd_dvd_left (x₁ - x₂) (y₁ - y₂)
    have dividesY := Int.gcd_dvd_right (x₁ - x₂) (y₁ - y₂)
    rw [gcdZero, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at dividesX dividesY
    exact different.elim (fun h => h dividesX) (fun h => h dividesY)
  obtain ⟨g, a, b, hg, hab, hx, hy⟩ := Int.exists_gcd_one' positiveGcd
  have nonzero : (g : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg
  have horthogonal : a * (x₁ + x₂) + b * (y₁ + y₂) = 0 := by
    apply mul_left_cancel₀ nonzero
    calc
      (g : ℤ) * (a * (x₁ + x₂) + b * (y₁ + y₂)) =
        (a * g) * (x₁ + x₂) + (b * g) * (y₁ + y₂) := by ring
      _ = (g : ℤ) * 0 := by
        rw [← hx, ← hy]
        linear_combination sameLength
  obtain ⟨h, hsx, hsy⟩ :=
    perpendicular_integer_multiples a b (x₁ + x₂) (y₁ + y₂) hab horthogonal
  have hx₁ : 2 * x₁ = a * g - b * h := by linear_combination hx + hsx
  have hy₁ : 2 * y₁ = b * g + a * h := by linear_combination hy + hsy
  have hx₂ : 2 * x₂ = -(a * g) - b * h := by linear_combination hsx - hx
  have hy₂ : 2 * y₂ = -(b * g) + a * h := by linear_combination hsy - hy
  refine ⟨a, b, g, h, hg, hab, hx₁, hy₁, hx₂, hy₂, ?_⟩
  linear_combination (2 * x₁ + (a * g - b * h)) * hx₁ +
    (2 * y₁ + (b * g + a * h)) * hy₁

/-- If both cross displacements have length at most D, then the sum of the
squared lengths of the displacement and starting-point separation is at most D². -/
theorem cross_displacement_bound (w₁ w₂ e₁ e₂ D : ℝ)
    (plus : (w₁ + e₁)^2 + (w₂ + e₂)^2 ≤ D^2)
    (minus : (w₁ - e₁)^2 + (w₂ - e₂)^2 ≤ D^2) :
    w₁^2 + w₂^2 + (e₁^2 + e₂^2) ≤ D^2 := by
  nlinarith only [plus, minus]

end RareDistances

#print axioms RareDistances.equal_length_integer_factorization
#print axioms RareDistances.cross_displacement_bound
