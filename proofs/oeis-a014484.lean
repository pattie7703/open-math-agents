import OMAStatements.S_oeis_a014484
import Mathlib

-- Problem: OEIS A014484, a(n) = (n+2)! * (2n+3) * 2^n / 6. Mathar's recurrence
-- a(n) - (2n+9) a(n-1) + 6 (n+1) a(n-2) = 0 for n >= 2.
-- Proof. The division by 6 is exact, so 6 a(n) = (n+2)! (2n+3) 2^n; substituting and dividing
-- by n! 2^(n-2) leaves a polynomial identity.

open OMA.S_oeis_a014484

lemma OMA.six_mul (m : ℕ) : 6 * a m = (m + 2).factorial * (2 * m + 3) * 2 ^ m := by
  unfold a
  apply Nat.mul_div_cancel'
  rcases m with _ | m
  · decide
  · have h : Nat.factorial 3 ∣ (m + 1 + 2).factorial := Nat.factorial_dvd_factorial (by omega)
    have h6 : Nat.factorial 3 = 6 := rfl
    rw [h6] at h
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _

theorem OMA.solution : type_of% @OMA.S_oeis_a014484.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e0 : m + 2 - 1 = m + 1 := rfl
  have e1 : m + 2 - 2 = m := rfl
  rw [e0, e1]
  have h2 : (6 : ℤ) * (a (m + 2) : ℤ)
      = ((m + 2 + 2).factorial : ℤ) * (2 * ((m : ℤ) + 2) + 3) * 2 ^ (m + 2) := by
    exact_mod_cast OMA.six_mul (m + 2)
  have h1 : (6 : ℤ) * (a (m + 1) : ℤ)
      = ((m + 1 + 2).factorial : ℤ) * (2 * ((m : ℤ) + 1) + 3) * 2 ^ (m + 1) := by
    exact_mod_cast OMA.six_mul (m + 1)
  have h0 : (6 : ℤ) * (a m : ℤ) = ((m + 2).factorial : ℤ) * (2 * (m : ℤ) + 3) * 2 ^ m := by
    exact_mod_cast OMA.six_mul m
  have f2 : ((m + 2 + 2).factorial : ℤ) = ((m : ℤ) + 4) * (((m : ℤ) + 3) * ((m + 2).factorial : ℤ)) := by
    have h : (m + 2 + 2).factorial = (m + 4) * ((m + 3) * (m + 2).factorial) := by
      rw [show m + 2 + 2 = (m + 3) + 1 by ring, Nat.factorial_succ,
        show m + 3 = (m + 2) + 1 by ring, Nat.factorial_succ]
    exact_mod_cast h
  have f1 : ((m + 1 + 2).factorial : ℤ) = ((m : ℤ) + 3) * ((m + 2).factorial : ℤ) := by
    have h : (m + 1 + 2).factorial = (m + 3) * (m + 2).factorial := by
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.factorial_succ]
    exact_mod_cast h
  rw [f2] at h2
  rw [f1] at h1
  push_cast
  have key : (6 : ℤ) * ((a (m + 2) : ℤ) + (-2 * ((m : ℤ) + 2) - 9) * (a (m + 1) : ℤ)
      + 6 * ((m : ℤ) + 2 + 1) * (a m : ℤ)) = 0 := by
    rw [pow_succ, pow_succ] at h2
    rw [pow_succ] at h1
    linear_combination h2 + (-2 * ((m : ℤ) + 2) - 9) * h1 + 6 * ((m : ℤ) + 2 + 1) * h0
  have h6 : (6 : ℤ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp key).resolve_left h6
