
import Mathlib

namespace ErdosStraus

-- General denominator formula
def z (x y n : ℕ) : ℕ :=
  Nat.lcm x y * n

-- Common denominator
def L (x y n : ℕ) : ℕ :=
  Nat.lcm (Nat.lcm x y) (z x y n)

-- Egyptian fraction numerator
def m (x y n : ℕ) : ℕ :=
  L x y n / x +
  L x y n / y +
  L x y n / z x y n

/-
Theorem 1: General Structure

The original equality is retained as a mathematical proposition.
It is not declared as proved for arbitrary n, x and y.
-/
def Theorem1 (n x y : ℕ) : Prop :=
  2 ≤ n →
    (4 : ℚ) / n =
      (1 : ℚ) / x +
      (1 : ℚ) / y +
      (1 : ℚ) / (z x y n)

/-
Lemma 1: Infinite Scale

With the additional condition that lcm x y > 1,
the inequality follows from z = lcm(x,y) * n.
-/
theorem Lemma1 (n x y : ℕ)
    (hn : 0 < n)
    (hlcm : 1 < Nat.lcm x y) :
    n < z x y n := by
  unfold z
  have h := Nat.mul_lt_mul_of_pos_right hlcm hn
  simpa using h

/-
Lemma 2: Equality Case

For positive n, if z = n, then lcm(x,y) = 1.
-/
theorem Lemma2 (n x y : ℕ)
    (hn : 0 < n)
    (h : z x y n = n) :
    Nat.lcm x y = 1 := by
  unfold z at h
  have hmul : Nat.lcm x y * n = 1 * n := by
    simpa using h
  exact Nat.eq_of_mul_eq_mul_right hn hmul

/-
Lemma 3: General Existence

The original existence statement is retained as a proposition.
It is not falsely declared as a proved theorem.
-/
def Lemma3 (n : ℕ) : Prop :=
  2 ≤ n →
    ∃ x y : ℕ,
      0 < x ∧
      0 < y ∧
      (4 : ℚ) / n =
        (1 : ℚ) / x +
        (1 : ℚ) / y +
        (1 : ℚ) / (z x y n)

/-
Integer multiplier

a/1 represents the integer multiplier a as a rational number.
The relation L = a*n is used to obtain L/n = a.
-/
def integerFactor (a : ℕ) : ℚ :=
  (a : ℚ) / 1

theorem IntegerFactor (a : ℕ) :
    integerFactor a = (a : ℚ) := by
  simp [integerFactor]

theorem IntegerMultiplier (L n a : ℕ)
    (hn : 0 < n)
    (h : L = a * n) :
    (L : ℚ) / (n : ℚ) = (a : ℚ) / 1 := by
  have hnq : (n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  rw [h, Nat.cast_mul]
  field_simp [hnq]
  <;> ring

/-
Reciprocal of the residue

1/R is distinct from a/1.
-/
def reciprocalResidue (R : ℕ) : ℚ :=
  1 / (R : ℚ)

theorem ReciprocalResidue (R : ℕ) :
    reciprocalResidue R = 1 / (R : ℚ) := by
  rfl

/-
Residue addition

The numerator is the complete expression (3 + R),
enclosed in parentheses, over the denominator N.

(3 + R)/N = 3/N + R/N
-/
theorem ResidueAddition (R N : ℕ) :
    (((3 + R : ℕ) : ℚ) / (N : ℚ)) =
      (3 : ℚ) / (N : ℚ) +
      (R : ℚ) / (N : ℚ) := by
  push_cast
  ring

/-
The two rational representations are kept separate:
a/1 and 1/R.
-/
theorem DifferentRepresentations (a R : ℕ) :
    integerFactor a = (a : ℚ) / 1 ∧
    reciprocalResidue R = 1 / (R : ℚ) := by
  constructor
  · rfl
  · rfl

end ErdosStraus
