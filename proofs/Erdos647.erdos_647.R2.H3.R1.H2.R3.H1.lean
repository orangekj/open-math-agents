import OMAReductions.R_Erdos647_erdos_647_R2_H3_R1_H2_R3
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Int.CardIntervalMod

/- Compare N, N-1, ..., N-w+1 to w, w-1, ..., 1. Fix a prime p.
At height i each term divisible by p^i contributes a multiplier
(i+1)/i to the product of the divisor counts. There is exactly
one extra multiple of p^i in the first block when adding w and N-w
has a carry at this height. Otherwise the counts agree.

If there are c carries, the extra multipliers have product at most
2/1 · 3/2 · ... · (c+1)/c = c+1, since carry number j occurs at
height at least j. Kummer identifies c with the exponent of p
in the binomial coefficient. We cross multiply in the naturals. -/

namespace CarryProduct647
open Finset

def levels (N H p b : ℕ) :=
  ((Icc 1 b).filter (fun i => N%p^i < H%p^i)).card

def column (N H p b : ℕ) :=
  ∏ j ∈ range H, (min ((N-j).factorization p) b+1)

theorem residue {N H u : ℕ} (nh : H ≤ N) (up : 0 < u) :
    N%u < H%u ↔ u ≤ H%u+(N-H)%u := by
  have eq : N%u = (H%u+(N-H)%u)%u := by rw [←Nat.add_mod, Nat.add_sub_of_le nh]
  have hi := Nat.mod_lt H up
  have lo := Nat.mod_lt (N-H) up
  by_cases carry:u ≤ H%u+(N-H)%u
  · rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega : H%u+(N-H)%u-u < u)] at eq
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge carry)] at eq
    omega

theorem ticks {N H u : ℕ} (nh : H ≤ N) (up : 0 < u) :
    ((range H).filter (fun j => u ∣ N-j)).card = H/u + if N%u < H%u then 1 else 0 := by
  rw [←Nat.count_modEq_card H up N, Nat.count_eq_card_filter_range]
  congr 1
  apply filter_congr
  intro j jm
  exact (Nat.modEq_iff_dvd' ((mem_range.mp jm).le.trans nh)).symm

theorem top_levels {N H p : ℕ} (nh : H ≤ N) (pr : p.Prime) :
    levels N H p (Nat.log p N) = (N.choose H).factorization p := by
  rw [Nat.factorization_choose pr nh (Nat.lt_succ_self _), Nat.succ_eq_add_one,
    Ico_add_one_right_eq_Icc]
  unfold levels
  congr 1
  exact filter_congr (fun i _ => residue nh (pow_pos pr.pos i))

theorem increment (N H p b : ℕ) :
    levels N H p (b+1) = levels N H p b+(if N%p^(b+1) < H%p^(b+1) then 1 else 0) := by
  have eq : Icc 1 (b+1) = insert (b+1) (Icc 1 b) := by ext i;simp only [mem_Icc, mem_insert];omega
  have no : b+1∉(Icc 1 b).filter (fun i => N%p^i < H%p^i) := by simp
  unfold levels
  rw [eq, filter_insert]
  split <;> simp [no]

theorem upper_index (N H p b : ℕ) : levels N H p b ≤ b := by
  have sub := card_le_card (show (Icc 1 b).filter (fun i => N%p^i < H%p^i)⊆Icc 1 b from filter_subset _ _)
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at sub

theorem column_pos (N H p b : ℕ) : 0 < column N H p b := prod_pos (fun j _ => by omega)

set_option maxHeartbeats 900000 in
theorem update {N H p : ℕ} (nh : H ≤ N) (pr : p.Prime) (b : ℕ) :
    let c := H/p^(b+1)+if N%p^(b+1) < H%p^(b+1) then 1 else 0
    column N H p (b+1)*(b+1)^c = column N H p b*(b+2)^c := by
  dsimp only
  rw [←ticks nh (pow_pos pr.pos _)]
  have expand (t : ℕ) :
      t^((range H).filter (fun j => p^(b+1) ∣ N-j)).card =
        ∏ j ∈ range H, (if p^(b+1) ∣ N-j then t else 1) := by
    rw [prod_ite];simp
  unfold column
  rw [expand, expand, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro j jm
  have pos : N-j≠0 := by have := mem_range.mp jm;omega
  simp only [pr.pow_dvd_iff_le_factorization pos]
  split
  · rename_i h
    rw [min_eq_right h, min_eq_right (show b ≤ (N-j).factorization p by omega)]
    exact mul_comm _ _
  · rename_i h
    rw [min_eq_left (by omega : (N-j).factorization p ≤ b+1),
      min_eq_left (by omega : (N-j).factorization p ≤ b)]

end CarryProduct647

namespace CarryProduct647
open Finset

private theorem cancel {x y u v i c e : ℕ} (ip : 0 < i)
    (left : u*i^(c+e) = x*(i+1)^(c+e))
    (right : v*i^c = y*(i+1)^c) : u*y*i^e = x*v*(i+1)^e := by
  rw [pow_add, pow_add] at left
  apply Nat.eq_of_mul_eq_mul_left (pow_pos ip c)
  calc
    _ = y*(u*(i^c*i^e)) := by ring
    _ = x*(y*(i+1)^c)*(i+1)^e := by rw [left];ring
    _ = _ := by rw [←right];ring

theorem change_ratio {N H p : ℕ} (nh : H ≤ N) (pr : p.Prime) (b : ℕ) :
    let e : ℕ := if N%p^(b+1) < H%p^(b+1) then 1 else 0
    column N H p (b+1)*column H H p b*(b+1)^e =
      column N H p b*column H H p (b+1)*(b+2)^e := by
  have other := update (le_rfl : H ≤ H) pr b
  simp only [lt_self_iff_false, if_false, Nat.add_zero] at other
  exact cancel (by omega : 0 < b+1) (update nh pr b) other

set_option maxHeartbeats 900000 in
theorem upper {N H p : ℕ} (nh : H ≤ N) (pr : p.Prime) (b : ℕ) :
    column N H p b ≤ (levels N H p b+1)*column H H p b := by
  induction b with
  | zero => simp [column, levels]
  | succ b ih =>
    let e : ℕ := if N%p^(b+1) < H%p^(b+1) then 1 else 0
    let j := levels N H p b
    have dec : (j+1)*(b+2)^e ≤ (j+e+1)*(b+1)^e := by
      unfold e
      split
      · have h : j ≤ b := upper_index N H p b
        simp only [pow_one]
        nlinarith
      · simp
    rw [increment]
    let v := column H H p (b+1)
    let y := column H H p b
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (column_pos H H p b) (by positivity : 0 < (b+1)^e))
    calc
      _ = column N H p b*v*(b+2)^e := by rw [←mul_assoc];exact change_ratio nh pr b
      _ ≤ (j+1)*y*v*(b+2)^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = ((j+1)*(b+2)^e)*(y*v) := by ring
      _ ≤ ((j+e+1)*(b+1)^e)*(y*v) := Nat.mul_le_mul_right _ dec
      _ = (j+e+1)*v*(y*(b+1)^e) := by ring

end CarryProduct647

namespace CarryProduct647
open Finset ArithmeticFunction.sigma

def block (N H : ℕ) := ∏ j ∈ range H, σ 0 (N-j)
def alphabet (N : ℕ) := (range (N+1)).filter Nat.Prime

theorem mem {p N : ℕ} : p ∈ alphabet N ↔ p.Prime ∧ p ≤ N := by
  simp only [alphabet, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

theorem count {m N : ℕ} (mp : 0 < m) (sub : m.primeFactors⊆alphabet N) :
    σ 0 m = ∏ p ∈ alphabet N, (m.factorization p+1) := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors mp.ne']
  apply prod_subset sub
  intro p pm no
  have not_dvd : ¬p ∣ m := fun h => no (Nat.mem_primeFactors.mpr ⟨(mem.mp pm).1, h, mp.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd not_dvd, zero_add]

set_option maxHeartbeats 900000 in
theorem regroup {M H N : ℕ} (hm : H ≤ M) (mn : M ≤ N) :
    block M H = ∏ p ∈ alphabet N, column M H p (Nat.log p N) := by
  unfold block column
  rw [prod_comm (s := alphabet N)]
  apply prod_congr rfl
  intro j jm
  have jp := mem_range.mp jm
  have mp : 0 < M-j := by omega
  have sub:(M-j).primeFactors⊆alphabet N := by
    intro p pm
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp pm
    exact mem.mpr ⟨pr, (Nat.le_of_dvd mp dv).trans (by omega)⟩
  rw [count mp sub]
  apply prod_congr rfl
  intro p pm
  have ub : p^((M-j).factorization p) ≤ N :=
    (Nat.le_of_dvd mp (Nat.ordProj_dvd ..)).trans (by omega)
  have val := (Nat.le_log_iff_pow_le (mem.mp pm).1.one_lt (by omega : N≠0)).mpr ub
  rw [min_eq_left val]

set_option maxHeartbeats 900000 in
theorem top {H N : ℕ} (nh : H ≤ N) :
    block N H ≤ σ 0 (N.choose H)*block H H := by
  have c:(N.choose H).primeFactors⊆alphabet N := by
    intro p pm
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp pm
    have pos := pr.factorization_pos_of_dvd (Nat.choose_pos nh).ne' dv
    have lim := Nat.factorization_choose_le_log (p := p) (n := N) (k := H)
    have hp:N≠0 := by intro eq;rw [eq] at lim pos;simp at lim;omega
    have h := Nat.pow_le_of_le_log hp (show 1 ≤ Nat.log p N from pos.trans_le lim)
    rw [pow_one] at h
    exact mem.mpr ⟨pr, h⟩
  rw [count (Nat.choose_pos nh) c, regroup le_rfl nh, regroup nh le_rfl, ←prod_mul_distrib]
  apply prod_le_prod'
  intro p pm
  have pr := (mem.mp pm).1
  rw [←top_levels nh pr]
  exact upper nh pr _

end CarryProduct647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R3.H1 := by
  intro N w le
  exact CarryProduct647.top le
