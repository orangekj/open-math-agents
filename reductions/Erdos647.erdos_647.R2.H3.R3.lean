import OMAReductions.R_Erdos647_erdos_647_R2

/-! The prescribed progression has 23 more positions at which the
residual factor must be a prime power or have just two prime factors.
For m = n−k, remove a = gcd(m,gcd(k,720720)^6). The remaining u is
nonsquare for local reasons. The divisor budget guarantees that a
removed all the small primes. The allowed exponents then give exact
costs of 2, 4 or 6. This step leaves the fourteen prime tests intact. -/
namespace OMA.R_Erdos647_erdos_647_R2_H3_R3
open ArithmeticFunction.sigma

def H1 : Prop :=
  let K : List ℕ := [7,11,13,14,15,21,22,26,28,30,32,36,40,42,44,45,48,56,60,72,84,90,120]
  ∀ n k : ℕ, 720720 ∣ n → k < n → k ∈ K →
    let a := (n-k).gcd ((k.gcd 720720)^6)
    let u := (n-k)/a
    σ 0 (n-k) ≤ k+2 ↔ u.Coprime 720720 ∧ ∃ c : ℕ,
      ((∃ p e : ℕ, p.Prime ∧ e ∈ ([1,3,5] : List ℕ) ∧ u=p^e ∧ c=e+1) ∨
       (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧
         (i,j) ∈ ([(1,1),(2,1),(1,2)] : List (ℕ×ℕ)) ∧ u=p^i*q^j ∧ c=(i+1)*(j+1))) ∧
      σ 0 a * c ≤ k+2

def H2 : Prop :=
  let K : List ℕ := [7,11,13,14,15,21,22,26,28,30,32,36,40,42,44,45,48,56,60,72,84,90,120]
  let J : Finset ℕ := {1,2,3,4,5,6,8,9,10,12,16,18,20,24}
  ∃ t : ℕ, 0 < t ∧ (∀ k ∈ J, Nat.Prime ((720720 / k) * t - 1)) ∧
    (∀ k ∈ K,
      let a := (720720*t-k).gcd ((k.gcd 720720)^6)
      let u := (720720*t-k)/a
      u.Coprime 720720 ∧ ∃ c : ℕ,
        ((∃ p e : ℕ, p.Prime ∧ e ∈ ([1,3,5] : List ℕ) ∧ u=p^e ∧ c=e+1) ∨
         (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧
           (i,j) ∈ ([(1,1),(2,1),(1,2)] : List (ℕ×ℕ)) ∧ u=p^i*q^j ∧ c=(i+1)*(j+1))) ∧
        σ 0 a * c ≤ k+2) ∧
    ∀ k : ℕ, 0 < k → k ≤ 720720*t → k ∉ J → k ∉ K →
      (k+3)^8 ≤ 45197^8 * (720720*t-k) → σ 0 (720720*t-k) ≤ k+2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R2.H3 := by
  rintro price ⟨t,tp,primes,more,rest⟩
  refine ⟨t,tp,primes,?_⟩
  intro k kp kn out raw
  by_cases eq : k=720720*t
  · simp [eq]
  by_cases mem : k ∈ ([7,11,13,14,15,21,22,26,28,30,32,36,40,42,44,45,48,56,60,72,84,90,120] : List ℕ)
  · exact (price _ _ (dvd_mul_right 720720 t) (lt_of_le_of_ne kn eq) mem).mpr (more k mem)
  · exact rest k kp kn out mem raw

theorem exactSearch (price : H1) : H2 ↔ OMA.R_Erdos647_erdos_647_R2.H3 := by
  refine ⟨main price,?_⟩
  rintro ⟨t,tp,primes,rest⟩
  refine ⟨t,tp,primes,?_,fun k kp kn out _ => rest k kp kn out⟩
  intro k mem
  have tab : ([7,11,13,14,15,21,22,26,28,30,32,36,40,42,44,45,48,56,60,72,84,90,120] : List ℕ).all
      (fun j => decide (0 < j ∧ j ≤ 120 ∧ j ∉ ({1,2,3,4,5,6,8,9,10,12,16,18,20,24} : Finset ℕ)))=true := by
    decide +kernel
  obtain ⟨kp,kl,out⟩ := of_decide_eq_true (List.all_eq_true.mp tab k mem)
  have kn : k < 720720*t := by omega
  apply (price _ _ (dvd_mul_right 720720 t) kn mem).mp
  exact rest k kp kn.le out ((Nat.pow_le_pow_left (by omega : k+3 ≤ 45197) 8).trans
    (Nat.le_mul_of_pos_right _ (by omega)))
end OMA.R_Erdos647_erdos_647_R2_H3_R3
