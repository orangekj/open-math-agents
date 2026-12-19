import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1
import Mathlib

/- The long-shift charge in the parent can be bounded without
enumerating the predecessors. Use a real divisor moment q and
the tangent to x^q at t=q(T+3)/(q-1). The free rational a/b
majorizes 2^q-1. For example q=2, a=3, b=1 gives the bound
U harmonic(U)^3 / (4(T+3)). The prefix still needs a strict surplus. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R3
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (U T a b : ℕ) (q t : ℝ), 1 < q → 0 < t → (q-1)*t = q*(T+3) →
    0 < b → (b:ℝ)*(2^q-1) ≤ a →
    ((↑(∑ m ∈ range (U+1), (σ 0 m - (T+3))) : ℝ) * (q*t^(q-1)))^b ≤
      (U:ℝ)^b * (harmonic (U^b):ℝ)^a

def H2 : Prop :=
  ∃ (L U T : ℕ) (S : Finset ℕ) (a b : ℕ) (q t : ℝ),
    24 < L ∧ S ⊆ Icc L U ∧
    (∀ n ∈ S, ∀ k : ℕ, 0 < k → k ≤ n → k ≤ T →
      (k+3)^6 ≤ 139^6*(n-k) → σ 0 (n-k) ≤ k+2) ∧
    1 < q ∧ 0 < t ∧ (q-1)*t = q*(T+3) ∧ 0 < b ∧ (b:ℝ)*(2^q-1) ≤ a ∧
    (U:ℝ)^b * (harmonic (U^b):ℝ)^a < ((S.card:ℝ) * (q*t^(q-1)))^b

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1_H2_R1.H2 := by
  rintro charge ⟨L,U,T,S,a,b,q,t,large,inside,short,qh,tp,touch,bp,cost,margin⟩
  refine ⟨L,U,T,S,large,inside,short,?_⟩
  have bound := charge U T a b q t qh tp touch bp cost
  let D := ∑ m ∈ range (U+1),(σ 0 m-(T+3))
  have cmp : (∑ m ∈ range (U+1),
      (min U (m+σ 0 m-3)+1 - max L (m+T+1))) ≤ D := by
    apply sum_le_sum
    intro m _
    omega
  apply cmp.trans_lt
  by_contra! le
  have cr : (S.card:ℝ) ≤ D := by exact_mod_cast le
  have qp : 0 < q := by linarith
  have small := mul_le_mul_of_nonneg_right cr
    (by positivity : 0 ≤ q*t^(q-1))
  exact margin.not_ge ((pow_le_pow_left₀ (by positivity) small b).trans bound)
end OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R3
