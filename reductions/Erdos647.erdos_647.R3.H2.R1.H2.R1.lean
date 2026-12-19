import OMAReductions.R_Erdos647_erdos_647_R3_H2_R1

/- Keep @ordinarybob's tests on m = n-k. Only the budget changes.
On the two indicated classes a failure must cost at least 4τ(k).
This raises the minimum cost of a failure at exactly eleven offsets.
The first hypothesis characterizes every multiplier for which this
argument works. Outside the two classes the old test is unchanged. -/
namespace OMA.R_Erdos647_erdos_647_R3_H2_R1_H2_R1
open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ M : ℕ, (∀ n : ℕ, 24 < n → (M ∣ n ∨ n%576 = 504) →
    ∀ k : ℕ, 0 < k → k < n → k+2 < σ 0 (n-k) → 4*σ 0 k ≤ σ 0 (n-k)) ↔ 144 ∣ M

def H2 : Prop :=
  ∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
    let m := n-k
    let j := if 144 ∣ n ∨ n%576 = 504 then max k (4*σ 0 k-3) else k
    j+2 < 2*m.sqrt → 35*(j+2)^3 < 1536*m →
    (¬ ∃ (u : ℕ) (L : List ℕ), 0 < u ∧ (∀ p ∈ L, p.Prime) ∧
      m = u*L.prod ∧ 2^L.length*(u+2) ≤ 2*(j+2)) →
    (¬ ∃ s r b a : ℕ, s ≤ j ∧ 0 < r ∧ m = s*r ∧ 2 ≤ b ∧
      (∀ p : ℕ, p.Prime → p ∣ r → b ≤ p) ∧ r < b^(a+1) ∧ s.divisors.card*2^a ≤ j+2) →
    (¬ ∃ h : ℕ, 0 < h ∧ ∀ d ∈ (((2:ℕ)^h).factorial^(2^h)).divisors,
      d.divisors.card^h*m ≤ (j+2)^h*d) →
    (¬ ∃ d p : ℕ, p.Prime ∧ m = d*p ∧ 2*d.divisors.card ≤ j+2) →
    σ 0 m ≤ j+2

theorem list_bound (u : ℕ) (L : List ℕ) (pr : ∀ p ∈ L, p.Prime) :
    (u*L.prod).divisors.card ≤ 2^L.length*u.divisors.card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ac : a.divisors.card = 2 := by
      have ap := pr a List.mem_cons_self
      rw [ap.divisors,Finset.card_pair ap.one_lt.ne]
    rw [List.prod_cons, List.length_cons, pow_succ', mul_assoc (2:ℕ)]
    rw [show u*(a*L.prod) = a*(u*L.prod) by ring]
    have h := OMA.R_Erdos647_erdos_647_R3_H2_R1.divisors_submultiplicative a (u*L.prod)
    rw [ac] at h
    exact h.trans (Nat.mul_le_mul_left _ (ih (fun p pm => pr p (List.mem_cons_of_mem _ pm))))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R3_H2_R1.H2 := by
  rintro gap ⟨n,big,test⟩
  refine ⟨n,big,?_⟩
  intro k kp kn _ _ _ _ _ _
  by_contra! bad
  let j := if 144 ∣ n ∨ n%576 = 504 then max k (4*σ 0 k-3) else k
  have high : j+2 < σ 0 (n-k) := by
    unfold j
    split
    · rename_i phase
      have price := (gap 144).mpr (dvd_refl _) n big phase k kp kn bad
      omega
    exact bad
  have excess : j+2 < (n-k).divisors.card := by
    rwa [ArithmeticFunction.sigma_zero_apply] at high
  apply high.not_ge
  apply test k kp kn
  · exact excess.trans_le (OMA.R_Erdos647_erdos_647_R3_H2_R1.divisor_count_le_twice_sqrt _)
  · exact lt_of_not_ge fun low =>
      excess.not_ge (OMA.R_Erdos647_erdos_647_R3_H2_R1.cubic_tail low)
  · rintro ⟨u,L,up,pr,eq,price⟩
    have lim := Nat.mul_le_mul_left (2^L.length)
      (OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le up)
    rw [mul_left_comm] at lim
    rw [eq] at excess
    have low := (list_bound u L pr)
    change 2^L.length*(u+2) ≤ 2*(j+2) at price
    omega
  · exact fun cert => excess.not_ge (OMA.R_Erdos647_erdos_647_R3_H2_R1.rough_certificate_sound _ _ cert)
  · exact fun cert => excess.not_ge (OMA.R_Erdos647_erdos_647_R3_H2_R1.finite_envelope_sound cert)
  · exact fun cert => excess.not_ge (OMA.R_Erdos647_erdos_647_R3_H2_R1.prime_split_sound cert)
end OMA.R_Erdos647_erdos_647_R3_H2_R1_H2_R1
