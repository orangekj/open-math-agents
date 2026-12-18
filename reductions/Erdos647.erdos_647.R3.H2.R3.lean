import OMAReductions.R_Erdos647_erdos_647_R3

/- A compactness criterion for the list-of-primes test.

Finding a survivor separately for each finite list of offsets allows the
survivors to drift to infinity. Instead, require finite sets of survivors
whose sums of reciprocals are bounded below uniformly over prefix lengths.
No upper bound on the members of the sets is imposed. H1 bounds the mass
which can escape, using only the first eight comparisons. For a solution
of the original problem the same singleton works at every length. -/
namespace OMA.R_Erdos647_erdos_647_R3_H2_R3
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ j : ℕ, 16 ≤ j → ∀ S : Finset ℕ,
    (∀ n ∈ S, 2^(2^(6*j)) ≤ n ∧ ∀ k : ℕ, 0 < k → k ≤ 8 → σ 0 (n-k) ≤ k+2) →
    (2:ℝ)^(2*j) * (∑ n ∈ S, (n:ℝ)⁻¹) ≤ 2^32

def H2 : Prop :=
  ∃ t : ℕ, ∀ K : ℕ, 8 ≤ K → ∃ S : Finset ℕ,
    (∀ n ∈ S, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n → k ≤ K →
      (k ≤ 8 ∨ ¬ ∃ (u : ℕ) (L : List ℕ), 0 < u ∧ (∀ p ∈ L, p.Prime) ∧
        n-k = u * L.prod ∧ 2^L.length * (u+2) ≤ 2*(k+2)) →
      σ 0 (n-k) ≤ k+2) ∧
    1 ≤ (t:ℝ) * (∑ n ∈ S, (n:ℝ)⁻¹)

private theorem mass_conflict {t : ℕ} {m : ℝ} (paid : 1 ≤ (t:ℝ)*m)
    (upper : (2:ℝ)^(2*(t+16))*m ≤ 2^32) : False := by
  have price : (t:ℝ)*2^32 < 2^(2*(t+16)) := by
    have h : t < 2^(2*t) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 2*(t+16)=2*t+32 by omega, pow_add]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity)
  have lb := mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ (2:ℝ)^(2*(t+16)))
  have ub := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg t)
  linarith only [lb,ub,price]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R3.H2 := by
  rintro tail ⟨t, many⟩
  let K := max 8 (2^(2^(6*(t+16))))
  have kl : 8 ≤ K := le_max_left ..
  obtain ⟨S, ok, paid⟩ := many K kl
  have near : ∃ n ∈ S, n ≤ K := by
    by_contra! far
    have upper := tail (t+16) (by omega) S (by
      intro n nm
      obtain ⟨large, test⟩ := ok n nm
      exact ⟨(le_max_right _ _).trans (far n nm).le,
        fun k kp ks => test k kp (by omega) (ks.trans kl) (Or.inl ks)⟩)
    exact mass_conflict paid upper
  obtain ⟨n,nm,small⟩ := near
  obtain ⟨big, test⟩ := ok n nm
  exact ⟨n,big,fun k kp kn other => test k kp kn (kn.le.trans small) (Or.inr other)⟩

end OMA.R_Erdos647_erdos_647_R3_H2_R3
