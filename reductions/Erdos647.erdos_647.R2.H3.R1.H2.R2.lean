import OMAReductions.R_Erdos647_erdos_647_R2_H3_R1

/-! A list of shifts that can be prepared before choosing t.

Write M = 720720, n = Mt and let J be the fourteen prescribed offsets.
For k > 24 in the eighth-power window put g = gcd(k,M). The quotient
(n-k)/g avoids all primes in

    E = (M/g) ∏_{j ∈ J} ((k-j)/gcd(k,j)).

Indeed, the primes in n-j = j pⱼ are large enough that pⱼ cannot
divide k-j. On the support of E we thus know the complete part C
of n-k, using just k. Write n-k = Cu and D = gcd(W,E^8), where W
is the sixth-power maximizer from the parent reduction. A failure
forces τ(u) ≥ floor((k+2)/τ(C))+1. Apply the sixth-power bound to uD.
The resulting list uses only k and an upper endpoint X. -/
namespace OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R2
open ArithmeticFunction.sigma

def H1 : Prop :=
  let J : Finset ℕ := {1,2,3,4,5,6,8,9,10,12,16,18,20,24}
  let W : ℕ := 780296143507862696557498656000
  ∀ t : ℕ, 0 < t → (∀ j ∈ J, Nat.Prime ((720720 / j) * t - 1)) →
    ∀ k : ℕ, 24 < k → k ≤ 720720*t →
      (k+3)^8 ≤ 45197^8 * (720720*t-k) → k+2 < σ 0 (720720*t-k) →
      let g := k.gcd 720720
      let E := (720720/g) * ∏ j ∈ J, ((k-j)/(k.gcd j))
      let C := g.gcd (E^8)
      let D := W.gcd (E^8)
      (((k+2)/σ 0 C + 1) * σ 0 D)^6 * W * C ≤ (σ 0 W)^6 * ((720720*t-k)*D)

def H2 : Prop :=
  let J : Finset ℕ := {1,2,3,4,5,6,8,9,10,12,16,18,20,24}
  let W : ℕ := 780296143507862696557498656000
  ∃ X t : ℕ, 0 < t ∧ 720720*t ≤ X ∧ (∀ j ∈ J, Nat.Prime ((720720 / j) * t - 1)) ∧
    ∀ k : ℕ, 0 < k → k ≤ X → k ∉ J → (k+3)^8 ≤ 45197^8 * (X-k) →
      (24 < k →
        let g := k.gcd 720720
        let E := (720720/g) * ∏ j ∈ J, ((k-j)/(k.gcd j))
        let C := g.gcd (E^8)
        let D := W.gcd (E^8)
        (((k+2)/σ 0 C + 1) * σ 0 D)^6 * W * C ≤ (σ 0 W)^6 * ((X-k)*D)) →
      σ 0 (720720*t-k) ≤ k+2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R2_H3_R1.H2 := by
  intro necessary
  rintro ⟨X,t,tp,hi,primes,check⟩
  apply OMA.R_Erdos647_erdos_647_R2_H3_R1.exactSearch.mpr
  refine ⟨t,tp,primes,?_⟩
  intro k kp kn out raw
  have le := Nat.sub_le_sub_right hi k
  by_contra! bad
  apply bad.not_ge
  apply check k kp (kn.trans hi) out (raw.trans (Nat.mul_le_mul_left _ le))
  intro gt
  exact (necessary t tp primes k gt kn raw bad).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))

theorem exactList (bound : H1) : H2 ↔ OMA.R_Erdos647_erdos_647_R2_H3_R1.H2 := by
  refine ⟨main bound, ?_⟩
  intro h
  obtain ⟨t,tp,primes,check⟩ := OMA.R_Erdos647_erdos_647_R2_H3_R1.exactSearch.mp h
  exact ⟨720720*t,t,tp,le_rfl,primes,fun k kp kn out raw _ => check k kp kn out raw⟩
end OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R2
