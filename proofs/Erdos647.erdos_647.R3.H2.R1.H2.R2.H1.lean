import OMAReductions.R_Erdos647_erdos_647_R3_H2_R1_H2_R2

/- Count newly covered prefix survivors by a difference of ranks.
Assign a covered integer to the least representative covering it.
All previous left endpoints are smaller, even if the right endpoints
are in arbitrary order. -/
namespace RankSweep647
open Finset

theorem ranks (S : Finset ℕ) (a b : ℕ) :
    (S.filter (fun n => n ≤ b)).card - (S.filter (fun n => n ≤ a)).card =
      (S.filter (fun n => a < n ∧ n ≤ b)).card := by
  rcases le_total a b with h|h
  · have sub : S.filter (fun n => n ≤ a) ⊆ S.filter (fun n => n ≤ b) := by
      intro n hn
      obtain ⟨ns,le⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨ns,le.trans h⟩
    rw [←card_sdiff_of_subset sub]
    congr 1
    ext n
    simp only [mem_sdiff,mem_filter]
    constructor
    · rintro ⟨⟨ns,nb⟩,outside⟩
      exact ⟨ns,lt_of_not_ge (fun na => outside ⟨ns,na⟩),nb⟩
    · rintro ⟨ns,an,nb⟩
      exact ⟨⟨ns,nb⟩,fun inside => an.not_ge inside.2⟩
  · have sub : S.filter (fun n => n ≤ b) ⊆ S.filter (fun n => n ≤ a) := by
      intro n hn
      obtain ⟨ns,le⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨ns,le.trans h⟩
    rw [Nat.sub_eq_zero_of_le (card_le_card sub),eq_comm,card_eq_zero]
    ext n
    simp only [mem_filter,notMem_empty,iff_false]
    omega

def front (J : Finset ℕ) (K : ℕ) (u : ℕ → ℕ) (j : ℕ) :=
  max (j+K) ((J.filter (· < j)).sup u)
def layer (S J : Finset ℕ) (K : ℕ) (u : ℕ → ℕ) (j : ℕ) :=
  S.filter (fun n => front J K u j < n ∧ n ≤ u j)

theorem separate {S J : Finset ℕ} {K : ℕ} {u : ℕ → ℕ} {i j : ℕ}
    (im : i ∈ J) (lt : i < j) : Disjoint (layer S J K u i) (layer S J K u j) := by
  have le : u i ≤ front J K u j :=
    le_max_of_le_right (le_sup (f:=u) (mem_filter.mpr ⟨im,lt⟩))
  apply disjoint_left.mpr
  intro n x y
  exact (not_lt_of_ge ((mem_filter.mp x).2.2.trans le)) (mem_filter.mp y).2.1

theorem cover (S J : Finset ℕ) (K : ℕ) (u : ℕ → ℕ) :
    J.biUnion (layer S J K u) =
      S.filter (fun n => ∃ j ∈ J, j+K < n ∧ n ≤ u j) := by
  ext n
  constructor
  · intro nm
    obtain ⟨j,jm,hit⟩ := mem_biUnion.mp nm
    obtain ⟨ns,lo,hi⟩ := mem_filter.mp hit
    exact mem_filter.mpr ⟨ns,j,jm,(max_lt_iff.mp lo).1,hi⟩
  · intro nm
    obtain ⟨ns,j,jm,lo,hi⟩ := mem_filter.mp nm
    let A := J.filter (fun i => i+K < n ∧ n ≤ u i)
    have ne : A.Nonempty := ⟨j,mem_filter.mpr ⟨jm,lo,hi⟩⟩
    let t := A.min' ne
    obtain ⟨tm,low,high⟩ := mem_filter.mp (show t ∈ A from A.min'_mem ne)
    apply mem_biUnion.mpr
    refine ⟨t,tm,mem_filter.mpr ⟨ns,max_lt_iff.mpr ⟨low,?_⟩,high⟩⟩
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < n by change 0 < n; omega)).mpr
    intro i im
    obtain ⟨ij,it⟩ := mem_filter.mp im
    by_contra! big
    have ia : i ∈ A := mem_filter.mpr ⟨ij,by omega,big⟩
    exact (not_lt_of_ge (A.min'_le i ia)) it

end RankSweep647

open Finset RankSweep647 in
theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3_H2_R1_H2_R2.H1 := by
  intro S J K u
  dsimp only
  rw [←cover,Finset.card_biUnion]
  · exact sum_congr rfl fun j _ => ranks S (front J K u j) (u j)
  · intro i im j jm ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact separate im h
    · exact (separate jm h).symm
