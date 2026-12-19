import OMAReductions.R_Erdos647_erdos_647_R5
import Mathlib

/- In the fourth-power window, use just the divisors through T for
any m ≤ T^(r+1). The bound has degree r in a weighted sum of short
divisors. The weight of d depends only on its own factorization.
Once computed for d it can be used for every k ≡ n mod d. -/
namespace OMA.R_Erdos647_erdos_647_R5_H2_R1
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  let weight := fun (r d : ℕ) =>
    ∏ p ∈ d.primeFactors, ∏ j ∈ range (d.factorization p), (1/(r:ℝ)+j)/(j+1:ℝ)
  ∀ m r T : ℕ, 0 < m → 0 < r → m ≤ T^(r+1) →
    (↑(σ 0 m):ℝ) ≤ ((2*r).choose r:ℝ) *
      (∑ d ∈ m.divisors with d ≤ T, weight r d)^r

def H2 : Prop :=
  let weight := fun (r d : ℕ) =>
    ∏ p ∈ d.primeFactors, ∏ j ∈ range (d.factorization p), (1/(r:ℝ)+j)/(j+1:ℝ)
  ∃ t : ℕ, 2 ≤ t ∧ ∀ k : ℕ, 0 < k → k < 120*t →
    (k+3)^4 ≤ 9^4*(120*t-k) →
    (∀ r T : ℕ, 0 < r → 120*t-k ≤ T^(r+1) →
      (k:ℝ)+3 ≤ ((2*r).choose r:ℝ) *
        (∑ d ∈ (120*t-k).divisors with d ≤ T, weight r d)^r) →
    σ 0 (120*t-k) ≤ k+2

theorem preserve (w : OMA.R_Erdos647_erdos_647_R5.H2) : H2 := by
  obtain ⟨t,large,all⟩ := w
  exact ⟨t,large,fun k kp kn cut _ => all k kp kn cut⟩

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R5.H2 := by
  rintro estimate ⟨t,large,all⟩
  refine ⟨t,large,?_⟩
  intro k kp kn cut
  by_contra! fail
  have need : (k:ℝ)+3 ≤ (↑(σ 0 (120*t-k)):ℝ) := by
    exact_mod_cast (by omega : k+3 ≤ σ 0 (120*t-k))
  exact fail.not_ge (all k kp kn cut (fun r T rp size =>
    need.trans (estimate _ r T (Nat.sub_pos_of_lt kn) rp size)))
end OMA.R_Erdos647_erdos_647_R5_H2_R1
