import Target

open PowerSeries

private theorem coeff_dvd_iff_series (q : ℕ) (A : PowerSeries ℤ) :
    (q : PowerSeries ℤ) ∣ A ↔ ∀ n, (q : ℤ) ∣ coeff n A := by
  constructor
  · rintro ⟨B, rfl⟩ n
    exact ⟨coeff n B, coeff_natCast_mul⟩
  · intro h
    choose b hb using h
    refine ⟨PowerSeries.mk b, ?_⟩
    ext n
    rw [coeff_natCast_mul, coeff_mk, hb n]

private theorem expand_congruence (U : PowerSeries ℤ) (p : ℕ) (hp : p.Prime) :
    (p : PowerSeries ℤ) ∣ U ^ p - expand p hp.ne_zero U := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  let red : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hfrob : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext x
    exact ZMod.pow_card x
  have h := map_frobenius_expand (f := PowerSeries.map red U) p hp.ne_zero
  rw [hfrob, PowerSeries.map_id, id_eq] at h
  have hred : PowerSeries.map red (U ^ p - expand p hp.ne_zero U) = 0 := by
    rw [map_sub, map_pow, map_expand, h, sub_self]
  apply (coeff_dvd_iff_series p _).mpr
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change red (coeff n _) = 0
  rw [← coeff_map, hred, map_zero]

/-- The two coefficient congruences in Ma and Zhang's coefficient lemma. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro U n k p _ hp
  constructor
  · cases k with
    | zero => simp
    | succ k =>
      have h := congrArg (coeff k) (derivative_pow U n)
      rw [coeff_derivative, mul_assoc, coeff_natCast_mul] at h
      refine ⟨coeff k (U ^ (n - 1) * derivative U), ?_⟩
      rw [Nat.cast_succ, mul_comm ((k : ℤ) + 1)]
      exact h
  · let a := padicValNat p n
    let E := expand (R := ℤ) p hp.ne_zero
    obtain ⟨j, hnj⟩ := (pow_padicValNat_dvd : p ^ a ∣ n)
    have h := dvd_sub_pow_of_dvd_sub (expand_congruence U p hp) a
    have hPow := h.trans (sub_dvd_pow_sub_pow _ _ j)
    have hSeries : (p : PowerSeries ℤ) ^ (a + 1) ∣ U ^ (p * n) - E (U ^ n) := by
      rw [map_pow, hnj]
      simpa [← pow_mul, ← mul_assoc] using hPow
    rw [← Nat.cast_pow] at hSeries
    have hCoeff := (coeff_dvd_iff_series (p ^ (a + 1)) _).mp hSeries (p * k)
    simp only [Nat.cast_pow, map_sub, coeff_expand_mul, E] at hCoeff
    exact Int.modEq_iff_dvd.mpr (by simpa only [dvd_neg, neg_sub] using dvd_neg.mpr hCoeff)
