import OMAReductions.R_Erdos647_erdos_647_R5
import Mathlib

/-!
Index the multiples 120t that pass both genuine divisor tests at 17 and 19,
starting at t=2. H1 gives a lower count of order X/(log X)^2 in the bands
X=2^(12039m). In particular the sequence has an entry at every rank.
H2 searches these ranks and requires only the remaining fourth-power tests.

The auxiliary residue class in the sieve proof is used only to lower-bound
the population. The ranked sequence contains every parent witness, even
one below the sieve threshold or outside this class.
-/
namespace OMA.R_Erdos647_erdos_647_R5_H2_R2
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ,C ≤ m →
    let X : ℕ := 2^(12039*m)
    X ≤ C*(m+1)^2*((Ico X (X+X)).filter fun n =>
      120 ∣ n ∧ σ 0 (n-17) ≤ 19 ∧ σ 0 (n-19) ≤ 21).card

def H2 : Prop :=
  let selected := fun u : ℕ => σ 0 (120*u-17) ≤ 19 ∧ σ 0 (120*u-19) ≤ 21
  ∃ r : ℕ,∀ t : ℕ,2 ≤ t → selected t → ((Ico 2 t).filter selected).card = r →
    ∀ k : ℕ,0 < k → k < 120*t → k ≠ 17 → k ≠ 19 →
      (k+3)^4 ≤ 9^4*(120*t-k) → σ 0 (120*t-k) ≤ k+2

theorem rank_lt (P : ℕ → Prop) [DecidablePred P] {u t : ℕ}
    (lo : 2 ≤ u) (ut : u < t) (pu : P u) :
    ((Ico 2 u).filter P).card < ((Ico 2 t).filter P).card := by
  apply card_lt_card
  constructor
  · intro i im
    obtain ⟨seg,p⟩ := mem_filter.mp im
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp seg).1,(mem_Ico.mp seg).2.trans ut⟩,p⟩
  intro back
  have h := back (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,ut⟩,pu⟩)
  exact (lt_irrefl u) (mem_Ico.mp (mem_filter.mp h).1).2

theorem rank_exists (P : ℕ → Prop) [DecidablePred P] (many : ∀ B : ℕ,∃ t>B,P t) (r : ℕ) :
    ∃ t : ℕ,2 ≤ t ∧ P t ∧ ((Ico 2 t).filter P).card = r := by
  induction r with
  | zero =>
    have ex := many 1
    obtain ⟨l,p⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex,l,p,card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)⟩
    intro i im
    obtain ⟨seg,ip⟩ := mem_filter.mp im
    exact Nat.find_min ex (mem_Ico.mp seg).2 ⟨(mem_Ico.mp seg).1,ip⟩
  | succ r ih =>
    obtain ⟨v,lo,pv,vr⟩ := ih
    have ex := many v
    obtain ⟨l,p⟩ := Nat.find_spec ex
    have eq : (Ico 2 (Nat.find ex)).filter P = insert v ((Ico 2 v).filter P) := by
      ext i
      simp only [mem_filter,mem_Ico,mem_insert]
      constructor
      · rintro ⟨⟨a,b⟩,pi⟩
        have le : i ≤ v := le_of_not_gt fun z => Nat.find_min ex b ⟨z,pi⟩
        exact le.eq_or_lt.imp_right fun h => ⟨⟨a,h⟩,pi⟩
      rintro (rfl|⟨⟨a,b⟩,pi⟩)
      · exact ⟨⟨lo,l⟩,pv⟩
      exact ⟨⟨a,b.trans l⟩,pi⟩
    refine ⟨Nat.find ex,lo.trans l.le,p,?_⟩
    rw [eq,card_insert_of_notMem (by simp),vr]

theorem preserve (w : OMA.R_Erdos647_erdos_647_R5.H2) : H2 := by
  obtain ⟨u,lo,all⟩ := w
  let P := fun t : ℕ => σ 0 (120*t-17) ≤ 19 ∧ σ 0 (120*t-19) ≤ 21
  have pu : P u := ⟨all 17 (by decide) (by omega) (by norm_num;omega),
    all 19 (by decide) (by omega) (by norm_num;omega)⟩
  refine ⟨((Ico 2 u).filter P).card,?_⟩
  intro t tlo pt rank
  change ((Ico 2 t).filter P).card = _ at rank
  have equal : t=u := by
    rcases lt_trichotomy t u with l|e|h
    · exact False.elim ((rank_lt P tlo l pt).ne rank)
    · exact e
    · exact False.elim ((rank_lt P lo h pu).ne rank.symm)
  subst t
  exact fun k kp kn _ _ => all k kp kn

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R5.H2 := by
  rintro ⟨C,cp,dense⟩ ⟨r,other⟩
  let P := fun t : ℕ => σ 0 (120*t-17) ≤ 19 ∧ σ 0 (120*t-19) ≤ 21
  have many (B : ℕ) : ∃ t>B,P t := by
    let m := C+120*B
    let X : ℕ := 2^(12039*m)
    let A := (Ico X (X+X)).filter fun n =>
      120 ∣ n ∧ σ 0 (n-17) ≤ 19 ∧ σ 0 (n-19) ≤ 21
    have bnd : X ≤ C*(m+1)^2*A.card := dense m (by unfold m;omega)
    have pos : 0 < X := by unfold X;positivity
    have ne : A.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun z => by
      rw [z,mul_zero] at bnd;omega)
    obtain ⟨n,nm⟩ := ne
    obtain ⟨seg,⟨t,eq⟩,i,j⟩ := mem_filter.mp nm
    have high : 120*B < X := lt_trans (by unfold m;omega : 120*B < 12039*m)
      (12039*m).lt_two_pow_self
    have h := high.trans_le (mem_Ico.mp seg).1
    subst n
    exact ⟨t,by omega,i,j⟩
  obtain ⟨t,lo,pt,rank⟩ := rank_exists P many r
  refine ⟨t,lo,?_⟩
  intro k kp kn cut
  by_cases i : k=17
  · subst k;exact pt.1
  by_cases j : k=19
  · subst k;exact pt.2
  exact other t lo pt rank k kp kn i j cut

end OMA.R_Erdos647_erdos_647_R5_H2_R2
