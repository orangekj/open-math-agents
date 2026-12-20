import OMAReductions.R_Erdos647_erdos_647_R5
import Mathlib

/-!
A finite subfamily criterion for the fourth-power window.

In a block of length N starting anywhere, first apply all the tests
through 2^(4w^2) that are in the parent window. H1 bounds the number
of remaining centers independently of the location of the block.

H2 allows a different center for each small family of later offsets.
If no center works for the entire window, choose one violating offset
per remaining center. H1 makes their union small enough to use in H2.
A parent witness gives the converse by working for every subfamily.
-/
namespace OMA.R_Erdos647_erdos_647_R5_H2_R3
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ u w A N : ℕ,200000 ≤ u → u ≤ w^2 → 2^(2^64*w^5*(2^u)^2) ≤ N →
    ∀ S : Finset ℕ,(∀ n ∈ S,A ≤ n ∧ n < A+N ∧
      ∀ k : ℕ,0 < k → k < n → k ≤ 2^(4*w^2) →
        (k+3)^4 ≤ 9^4*(n-k) → σ 0 (n-k) ≤ k+2) →
    2^(2^u)*S.card ≤ 6*N

def H2 : Prop :=
  ∃ u w A N : ℕ,200000 ≤ u ∧ u ≤ w^2 ∧ 2^(2^64*w^5*(2^u)^2) ≤ N ∧
    ∀ F : Finset ℕ,(∀ k ∈ F,2^(4*w^2) < k) → 2^(2^u)*F.card ≤ 6*N →
      ∃ t : ℕ,2 ≤ t ∧ A ≤ 120*t ∧ 120*t < A+N ∧
        ∀ k : ℕ,0 < k → k < 120*t → (k ≤ 2^(4*w^2) ∨ k ∈ F) →
          (k+3)^4 ≤ 9^4*(120*t-k) → σ 0 (120*t-k) ≤ k+2

theorem preserve (witness : OMA.R_Erdos647_erdos_647_R5.H2) : H2 := by
  obtain ⟨t,lo,yes⟩ := witness
  let u : ℕ := 200000
  let N : ℕ := 2^(2^64*u^5*(2^u)^2)
  have pos : 0 < N := Nat.pow_pos (by decide)
  refine ⟨u,u,120*t,N,le_rfl,by unfold u;decide,le_rfl,?_⟩
  exact fun _ _ _ => ⟨t,lo,le_rfl,Nat.lt_add_of_pos_right pos,fun k kp kn _ => yes k kp kn⟩

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R5.H2 := by
  classical
  rintro count ⟨u,w,A,N,up,uw,size,pass⟩
  let H := 2^(4*w^2)
  let T := fun n : ℕ => ∀ k : ℕ,0 < k → k < n → k ≤ H →
    (k+3)^4 ≤ 9^4*(n-k) → σ 0 (n-k) ≤ k+2
  let S := (Ico A (A+N)).filter fun n => (∃ t : ℕ,2 ≤ t ∧ n=120*t) ∧ T n
  have bound : 2^(2^u)*S.card ≤ 6*N := by
    apply count u w A N up uw size S
    intro n nm
    obtain ⟨seg,_,test⟩ := mem_filter.mp nm
    exact ⟨(mem_Ico.mp seg).1,(mem_Ico.mp seg).2,test⟩
  by_contra none
  have bad (n : ℕ) (nm : n ∈ S) :
      ∃ k : ℕ,H < k ∧ k < n ∧ (k+3)^4 ≤ 9^4*(n-k) ∧ k+2 < σ 0 (n-k) := by
    obtain ⟨_,⟨t,lo,rfl⟩,test⟩ := mem_filter.mp nm
    by_contra! no
    apply none
    refine ⟨t,lo,?_⟩
    intro k kp kn cut
    rcases le_or_gt k H with l|l
    · exact test k kp kn l cut
    exact no k l kn cut
  choose! pick hit using bad
  let F := S.image pick
  have high : ∀ k ∈ F,H < k := by
    intro k km
    obtain ⟨n,nm,rfl⟩ := mem_image.mp km
    exact (hit n nm).1
  have fits : 2^(2^u)*F.card ≤ 6*N :=
    (Nat.mul_le_mul_left _ (card_image_le (s:=S) (f:=pick))).trans bound
  obtain ⟨t,lo,lb,ub,all⟩ := pass F high fits
  have inside : 120*t ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨lb,ub⟩,
    ⟨t,lo,rfl⟩,fun k kp kn kh => all k kp kn (Or.inl kh)⟩
  obtain ⟨above,less,window,fail⟩ := hit (120*t) inside
  exact fail.not_ge (all _ (lt_of_le_of_lt (Nat.zero_le _) above) less
    (Or.inr (mem_image_of_mem pick inside)) window)

end OMA.R_Erdos647_erdos_647_R5_H2_R3
