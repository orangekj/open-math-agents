import OMAReductions.R_Erdos647_erdos_647_R3_H2_R1

/- Use the tests of @ordinarybob at just one boundary per predecessor.
Group predecessors m under representatives j ≤ m. For a prefix survivor n,
the interval j+K < n ≤ u(j) is charged in full, but only once across
all representatives. H1 computes the exact charge from ranks in S.
Beyond u(j), the first uncharged test for m suffices for every later one.
Singleton blocks with u(m) = m + τ(m) - 3 give a lossless choice. -/
namespace OMA.R_Erdos647_erdos_647_R3_H2_R1_H2_R2
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (S J : Finset ℕ) (K : ℕ) (u : ℕ → ℕ),
    let F := fun x => (S.filter (fun n => n ≤ x)).card
    (∑ j ∈ J, (F (u j) - F (max (j+K) ((J.filter (· < j)).sup u)))) =
      (S.filter (fun n => ∃ j ∈ J, j+K < n ∧ n ≤ u j)).card

def H2 : Prop :=
  ∃ (X B K : ℕ) (S J : Finset ℕ) (u : ℕ → ℕ),
    1536*X ≤ 35*(B+3)^3 ∧
    (∀ n ∈ S, 24 < n ∧ n ≤ X ∧ ∀ k, 0 < k → k < n → k ≤ K → σ 0 (n-k) ≤ k+2) ∧
    (∀ m ∈ S.biUnion (fun n => Ico (max 1 (n-B)) (n-K)), ∃ j ∈ J, j ≤ m ∧
      let i := max K (u j - m) + 1
      i+2 < 2*m.sqrt → 35*(i+2)^3 < 1536*m →
      (¬ ∃ (a : ℕ) (L : List ℕ), 0 < a ∧ (∀ p ∈ L, p.Prime) ∧
        m = a*L.prod ∧ 2^L.length*(a+2) ≤ 2*(i+2)) →
      (¬ ∃ s r b e : ℕ, s ≤ i ∧ 0 < r ∧ m = s*r ∧ 2 ≤ b ∧
        (∀ p : ℕ, p.Prime → p ∣ r → b ≤ p) ∧ r < b^(e+1) ∧ s.divisors.card*2^e ≤ i+2) →
      (¬ ∃ h : ℕ, 0 < h ∧ ∀ d ∈ (((2:ℕ)^h).factorial^(2^h)).divisors,
        d.divisors.card^h*m ≤ (i+2)^h*d) →
      (¬ ∃ a p : ℕ, p.Prime ∧ m = a*p ∧ 2*a.divisors.card ≤ i+2) →
      σ 0 m ≤ i+2) ∧
    (let F := fun x => (S.filter (fun n => n ≤ x)).card
     (∑ j ∈ J, (F (u j) - F (max (j+K) ((J.filter (· < j)).sup u)))) < S.card)

theorem singleton_blocks (charge : H1) (X B K : ℕ) (S : Finset ℕ)
    (size : 1536*X ≤ 35*(B+3)^3)
    (prefixPass : ∀ n ∈ S, 24 < n ∧ n ≤ X ∧ ∀ k, 0 < k → k < n → k ≤ K → σ 0 (n-k) ≤ k+2)
    (winner : ∃ n ∈ S, ∀ m < n, m + σ 0 m ≤ n+2) : H2 := by
  let J := S.biUnion (fun n => Ico (max 1 (n-B)) (n-K))
  let u := fun m : ℕ => m + σ 0 m - 3
  refine ⟨X,B,K,S,J,u,size,prefixPass,?_,?_⟩
  · intro m hm
    refine ⟨m,hm,le_rfl,?_⟩
    dsimp only [u]
    intro _ _ _ _ _ _
    omega
  · obtain ⟨n,ns,win⟩ := winner
    have h := charge S J K u
    dsimp only at h ⊢
    rw [h]
    apply lt_of_le_of_lt _ (card_erase_lt_of_mem ns)
    apply card_le_card
    intro x hx
    obtain ⟨xs,m,_,low,high⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_,xs⟩
    rintro rfl
    have := win m (by omega)
    unfold u at high
    omega

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R3_H2_R1.H2 := by
  rintro charge ⟨X,B,K,S,J,u,size,short,edges,margin⟩
  have h := charge S J K u
  dsimp only at h margin
  rw [h] at margin
  obtain ⟨n,ns,out⟩ := exists_mem_notMem_of_card_lt_card margin
  obtain ⟨large,nx,pref⟩ := short n ns
  refine ⟨n,large,?_⟩
  intro k kp kn sq cube noList noRough noEnv noPrime
  by_cases first : k ≤ K
  · exact pref k kp kn first
  have kb : k ≤ B := by
    by_contra! bigger
    have grow := Nat.mul_le_mul_left 35 (Nat.pow_le_pow_left (by omega : B+3 ≤ k+2) 3)
    omega
  have mem : n-k ∈ S.biUnion (fun x => Ico (max 1 (x-B)) (x-K)) :=
    mem_biUnion.mpr ⟨n,ns,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨j,jm,le,test⟩ := edges (n-k) mem
  have small : u j < n := by
    by_contra! bad
    exact out (mem_filter.mpr ⟨ns,j,jm,by omega,bad⟩)
  let i := max K (u j - (n-k)) + 1
  have ik : i ≤ k := by unfold i; omega
  have step : i+2 ≤ k+2 := by omega
  apply le_trans _ step
  refine test (step.trans_lt sq) ((Nat.mul_le_mul_left 35 (Nat.pow_le_pow_left step 3)).trans_lt cube)
    ?_ ?_ ?_ ?_
  · rintro ⟨a,L,ap,pr,eq,cost⟩
    exact noList ⟨a,L,ap,pr,eq,cost.trans (Nat.mul_le_mul_left 2 step)⟩
  · rintro ⟨s,r,b,e,si,rp,eq,bp,rough,smallR,cost⟩
    exact noRough ⟨s,r,b,e,si.trans ik,rp,eq,bp,rough,smallR,cost.trans step⟩
  · rintro ⟨e,ep,all⟩
    exact noEnv ⟨e,ep,fun d dm =>
      (all d dm).trans (Nat.mul_le_mul_right d (Nat.pow_le_pow_left step e))⟩
  · rintro ⟨a,p,prime,eq,cost⟩
    exact noPrime ⟨a,p,prime,eq,cost.trans step⟩
end OMA.R_Erdos647_erdos_647_R3_H2_R1_H2_R2
