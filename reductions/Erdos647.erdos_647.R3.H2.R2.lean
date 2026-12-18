import OMAReductions.R_Erdos647_erdos_647_R3

/-! A test using the number of divisors up to a short threshold T.
For m ≤ T^r one can split m into r blocks at most T and at most r−1
extra primes. A divisor of m is specified by the extra choices and
a multiset of r small divisors. Their order does not matter.

A single threshold can serve many shifts. For example the small
divisors of n−k up to T can be counted by visiting k ≡ n mod d
for each d ≤ T. The test needs no prime factorization of n−k. -/
namespace OMA.R_Erdos647_erdos_647_R3_H2_R2
open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m T r : ℕ, 0 < m → 0 < T → 0 < r → m ≤ T^r →
    σ 0 m ≤ 2^(r-1) * (((m.divisors.filter (fun d => d ≤ T)).card + r - 1).choose r)

def H2 : Prop :=
  ∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
    (¬ ∃ (u : ℕ) (L : List ℕ), 0 < u ∧ (∀ p ∈ L, p.Prime) ∧
      n-k = u * L.prod ∧ 2^L.length * (u+2) ≤ 2*(k+2)) →
    (∀ T r : ℕ, 0 < T → 2 ≤ r → T^2 ≤ n-k → n-k ≤ T^r →
      k+3 ≤ 2^(r-1) * ((((n-k).divisors.filter (fun d => d ≤ T)).card + r - 1).choose r)) →
    σ 0 (n-k) ≤ k+2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R3.H2 := by
  rintro bound ⟨n,hn,test⟩
  refine ⟨n,hn,?_⟩
  intro k kp kn other
  by_contra! bad
  apply bad.not_ge
  apply test k kp kn other
  intro T r tp rp _ fits
  exact bad.trans_le (bound (n-k) T r (by omega) tp (by omega) fits)
end OMA.R_Erdos647_erdos_647_R3_H2_R2
