import OMAReductions.R_Erdos647_erdos_647_R4

/-! A sparse set of shifts for the R4 certificate problem. Choose a
pool P of 2rJ primes between 16 and 2^(r−1). If a predecessor misses
at least half the pool, adjoining the missing primes shrinks the
required search horizon by 2^J. The exceptions are covered by one
residue class per large subset. Their total size includes the cost
of incomplete periods. -/
namespace OMA.R_Erdos647_erdos_647_R4_H2_R2
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  let W (n T r J : ℕ) (P : Finset ℕ) :=
    Icc 1 (T / 2^J) ∪ (P.powerset.filter (fun Q => r*J < Q.card)).biUnion
      (fun Q => (Icc 1 T).filter (fun k => k % (∏ p ∈ Q, p) = n % (∏ p ∈ Q, p)))
  ∀ (n T r J : ℕ) (P : Finset ℕ), 0 < n → 0 < r → 2^(4*r*J) ≤ T →
    P.card = 2*r*J → (∀ p ∈ P, p.Prime ∧ 16 ≤ p ∧ p ≤ 2^(r-1)) →
    (∀ d ∈ ((2^r).factorial^(2^r)).divisors, d.divisors.card^r * n ≤ T^r * d) →
    2^J * (W n T r J P).card ≤ 3*T ∧
      ∀ k : ℕ, 0 < k → k < n → k+2 < σ 0 (n-k) → k ∈ W n T r J P

def H2 : Prop :=
  let W (n T r J : ℕ) (P : Finset ℕ) :=
    Icc 1 (T / 2^J) ∪ (P.powerset.filter (fun Q => r*J < Q.card)).biUnion
      (fun Q => (Icc 1 T).filter (fun k => k % (∏ p ∈ Q, p) = n % (∏ p ∈ Q, p)))
  ∃ (n T r J : ℕ) (P : Finset ℕ), 24 < n ∧ 0 < r ∧ 2 ≤ J ∧ 2^(4*r*J) ≤ T ∧
    P.card = 2*r*J ∧ (∀ p ∈ P, p.Prime ∧ 16 ≤ p ∧ p ≤ 2^(r-1)) ∧
    (∀ d ∈ ((2^r).factorial^(2^r)).divisors, d.divisors.card^r * n ≤ T^r * d) ∧
    ∀ k ∈ W n T r J P, 0 < k → k < n → σ 0 (n-k) ≤ k+2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R4.H2 := by
  rintro sparse ⟨n,T,r,J,P,large,rp,_,wide,size,pool,cap,pass⟩
  obtain ⟨_,cover⟩ := sparse n T r J P (by omega) rp wide size pool cap
  apply OMA.R_Erdos647_erdos_647_R4.certificates_of_solution
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  refine ⟨n,large,ciSup_le (fun m => ?_)⟩
  have lt := m.isLt
  change m.val + σ 0 m.val ≤ n+2
  by_cases zero : m.val=0
  · simp [zero]
  by_contra! bad
  have kp : 0 < n-m.val := by omega
  have kn : n-m.val < n := by omega
  have high : n-m.val+2 < σ 0 (n-(n-m.val)) := by rw [Nat.sub_sub_self lt.le];omega
  exact high.not_ge (pass _ (cover _ kp kn high) kp kn)
end OMA.R_Erdos647_erdos_647_R4_H2_R2
