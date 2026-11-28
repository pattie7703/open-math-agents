import OMAStatements.S_oeis_a213421

-- Problem: OEIS A213421, a(n) = real part of Q^n for the quaternion Q = 2 + i + j + k.
-- Mathar's conjectures: the generating function is (1 - 2x) / (1 - 4x + 7x^2), and
-- a(n) = A168175(n) - 2 * A168175(n-1).
-- Proof. Q satisfies its characteristic equation Q^2 = 4 Q - 7 (trace 4, norm 7), hence
-- a(n+2) = 4 a(n+1) - 7 a(n) with a(0) = 1, a(1) = 2. Comparing coefficients gives
-- (1 - 4x + 7x^2) * A(x) = 1 - 2x. Multiplying by the inverse series B of 1 - 4x + 7x^2
-- gives A = (1 - 2x) * B, which is the second claim coefficientwise.

open OMA.S_oeis_a213421 PowerSeries Quaternion

lemma OMA.coeff_int_mul (z : ℤ) (g : ℤ⟦X⟧) (n : ℕ) :
    coeff n ((z : ℤ⟦X⟧) * g) = z * coeff n g := by
  rw [← eq_intCast (C : ℤ →+* ℤ⟦X⟧) z, coeff_C_mul]

lemma OMA.QQ : Q * Q = (4 : ℤ) • Q - (7 : ℤ) • (1 : Quaternion ℤ) := by
  ext
  · rw [Quaternion.re_mul, Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_smul]
    rfl
  · rw [Quaternion.imI_mul, Quaternion.imI_sub, Quaternion.imI_smul, Quaternion.imI_smul]
    rfl
  · rw [Quaternion.imJ_mul, Quaternion.imJ_sub, Quaternion.imJ_smul, Quaternion.imJ_smul]
    rfl
  · rw [Quaternion.imK_mul, Quaternion.imK_sub, Quaternion.imK_smul, Quaternion.imK_smul]
    rfl

lemma OMA.a_zero : a 0 = 1 := by
  unfold a
  rw [pow_zero]
  rfl

lemma OMA.a_one : a 1 = 2 := by
  unfold a
  rw [pow_one]
  rfl

lemma OMA.a_rec (n : ℕ) : a (n + 2) = 4 * a (n + 1) - 7 * a n := by
  have h : Q ^ (n + 2) = (4 : ℤ) • Q ^ (n + 1) - (7 : ℤ) • Q ^ n := by
    rw [pow_add, pow_two, OMA.QQ, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, pow_succ]
  unfold a
  rw [h, Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_smul, smul_eq_mul, smul_eq_mul]

lemma OMA.gf : (1 - 4 * X + 7 * X ^ 2 : ℤ⟦X⟧) * mk a = 1 + ((-2 : ℤ) : ℤ⟦X⟧) * X := by
  have hL : (1 - 4 * X + 7 * X ^ 2 : ℤ⟦X⟧) * mk a
      = mk a + ((-4 : ℤ) : ℤ⟦X⟧) * (X * mk a) + ((7 : ℤ) : ℤ⟦X⟧) * (X * (X * mk a)) := by
    push_cast
    ring
  rw [hL]
  ext n
  rcases n with _ | _ | n
  · rw [map_add, map_add, map_add, OMA.coeff_int_mul, OMA.coeff_int_mul, OMA.coeff_int_mul,
      coeff_zero_X_mul, coeff_zero_X_mul, coeff_mk, coeff_one, coeff_zero_X, OMA.a_zero]
    simp
  · have e1 : coeff (0 + 1) (X * mk a : ℤ⟦X⟧) = coeff 0 (mk a : ℤ⟦X⟧) := coeff_succ_X_mul 0 _
    have e2 : coeff (0 + 1) (X * (X * mk a) : ℤ⟦X⟧) = coeff 0 (X * mk a : ℤ⟦X⟧) :=
      coeff_succ_X_mul 0 _
    rw [map_add, map_add, map_add, OMA.coeff_int_mul, OMA.coeff_int_mul, OMA.coeff_int_mul,
      e1, e2, coeff_zero_X_mul, coeff_mk, coeff_mk, coeff_one, coeff_X, OMA.a_zero, OMA.a_one]
    simp
  · have e1 : coeff (n + 1 + 1) (X * mk a : ℤ⟦X⟧) = coeff (n + 1) (mk a : ℤ⟦X⟧) :=
      coeff_succ_X_mul (n + 1) _
    have e2 : coeff (n + 1 + 1) (X * (X * mk a) : ℤ⟦X⟧) = coeff n (mk a : ℤ⟦X⟧) := by
      rw [coeff_succ_X_mul, coeff_succ_X_mul]
    rw [map_add, map_add, map_add, OMA.coeff_int_mul, OMA.coeff_int_mul, OMA.coeff_int_mul,
      e1, e2, coeff_mk, coeff_mk, coeff_mk, coeff_one, coeff_X, OMA.a_rec n]
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a213421.main := by
  have hR : (1 - 2 * X : ℤ⟦X⟧) = 1 + ((-2 : ℤ) : ℤ⟦X⟧) * X := by
    push_cast
    ring
  refine ⟨by rw [hR]; exact OMA.gf, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : m + 1 - 1 = m := rfl
  have hB : (1 - 4 * X + 7 * X ^ 2 : ℤ⟦X⟧) * invOfUnit (1 - 4 * X + 7 * X ^ 2 : ℤ⟦X⟧) 1 = 1 := by
    apply mul_invOfUnit
    simp
  unfold A168175
  rw [hc]
  generalize invOfUnit (1 - 4 * X + 7 * X ^ 2 : ℤ⟦X⟧) 1 = B at hB ⊢
  have hmk : (mk a : ℤ⟦X⟧) = B + ((-2 : ℤ) : ℤ⟦X⟧) * (X * B) := by
    calc (mk a : ℤ⟦X⟧) = ((1 - 4 * X + 7 * X ^ 2 : ℤ⟦X⟧) * B) * mk a := by rw [hB, one_mul]
      _ = ((1 - 4 * X + 7 * X ^ 2 : ℤ⟦X⟧) * mk a) * B := by ring
      _ = B + ((-2 : ℤ) : ℤ⟦X⟧) * (X * B) := by rw [OMA.gf]; ring
  have h1 : a (m + 1) = coeff (m + 1) (mk a : ℤ⟦X⟧) := by rw [coeff_mk]
  rw [h1, hmk, map_add, OMA.coeff_int_mul, coeff_succ_X_mul]
  ring
