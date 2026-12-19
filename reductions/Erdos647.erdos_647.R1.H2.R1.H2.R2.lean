import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

/- All positive predecessors arising in the short tests across [L,U]
lie in one block. A single binomial coefficient supplies the large
prime-power data for every position in that block. Each recovered
divisor count removes an interval of possible centers. Count the
union exactly and retain the long-shift charge from the parent. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R2
open ArithmeticFunction.sigma Finset

def H1 : Prop :=
  let price := fun (U H j : ℕ) =>
    let B := (U-1).choose H
    let M := Nat.lcmUpto H
    let D := H.choose (j-1) * (H-j+1)
    ∏ p ∈ B.primeFactors ∪ M.primeFactors,
      ((if U % (p^(Nat.log p H+1)) = j then B.factorization p + D.factorization p
        else ((M + U%M - j).gcd M).factorization p) + 1)
  ∀ U H j : ℕ, 0 < j → j ≤ H → H < U → price U H j = σ 0 (U-j)

def H2 : Prop :=
  let price := fun (U H j : ℕ) =>
    let B := (U-1).choose H
    let M := Nat.lcmUpto H
    let D := H.choose (j-1) * (H-j+1)
    ∏ p ∈ B.primeFactors ∪ M.primeFactors,
      ((if U % (p^(Nat.log p H+1)) = j then B.factorization p + D.factorization p
        else ((M + U%M - j).gcd M).factorization p) + 1)
  ∃ L U T : ℕ, 24 < L ∧
    let H := min (U-1) (U-L+T)
    let blocked := (Icc 1 H).biUnion fun j =>
      let m := U-j
      Icc (m+1) (min (m+T) (m+price U H j-3))
    (∑ m ∈ range (U-T),
      (min U (m+σ 0 m-3) + 1 - max L (m+T+1))) <
        ((Icc L U) \ blocked).card

theorem truncate (L U T : ℕ) :
    (∑ m ∈ range (U+1), (min U (m+σ 0 m-3) + 1 - max L (m+T+1))) =
    ∑ m ∈ range (U-T), (min U (m+σ 0 m-3) + 1 - max L (m+T+1)) := by
  symm
  apply sum_subset (range_mono (by omega : U-T ≤ U+1))
  intro m _ outside
  rw [mem_range] at outside
  omega

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1_H2_R1.H2 := by
  let price := fun (U H j : ℕ) =>
    let B := (U-1).choose H
    let M := Nat.lcmUpto H
    let D := H.choose (j-1) * (H-j+1)
    ∏ p ∈ B.primeFactors ∪ M.primeFactors,
      ((if U % (p^(Nat.log p H+1)) = j then B.factorization p + D.factorization p
        else ((M + U%M - j).gcd M).factorization p) + 1)
  rintro lookup ⟨L,U,T,lo,count⟩
  let H := min (U-1) (U-L+T)
  let blocked := (Icc 1 H).biUnion fun j =>
    let m := U-j
    Icc (m+1) (min (m+T) (m+price U H j-3))
  let S := (Icc L U) \ blocked
  refine ⟨L,U,T,S,lo,sdiff_subset,?_,?_⟩
  · intro n nm k kp kn kt _
    obtain ⟨ni,free⟩ := mem_sdiff.mp nm
    obtain ⟨nl,nu⟩ := mem_Icc.mp ni
    rcases kn.eq_or_lt with eq|lt
    · simp [eq]
    let j := U-n+k
    have jp : 0 < j := by unfold j; omega
    have ju : j ≤ H := by unfold j H; omega
    have hu : H < U := by unfold H; omega
    have eq : U-j=n-k := by unfold j; omega
    by_contra! bad
    apply free
    refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨jp,ju⟩,?_⟩
    change n ∈ Icc (U-j+1) (min (U-j+T) (U-j+price U H j-3))
    rw [show price U H j = σ 0 (U-j) from lookup U H j jp ju hu,eq]
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [truncate]
    exact count

end OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R2
