import Mathlib

-- Lemma (lem:coeff): for U ∈ ℤ[[t]], c(n,k) = [t^k] U^n, n ≥ 1, k ≥ 0, p prime:
--   n ∣ k c(n,k)   and   c(pn,pk) ≡ c(n,k) (mod p^{v_p(n)+1}).
def wishpool_target_prop : Prop :=
  ∀ U : PowerSeries ℤ, ∀ n k p : ℕ, 1 ≤ n → p.Prime →
    (n : ℤ) ∣ (k : ℤ) * PowerSeries.coeff k (U ^ n) ∧
    PowerSeries.coeff (p * k) (U ^ (p * n)) ≡ PowerSeries.coeff k (U ^ n)
      [ZMOD (p : ℤ) ^ (padicValNat p n + 1)]
