import OMAReductions.R_Erdos647_erdos_647_R3_H2_R3
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/- A uniform reciprocal tail for every finite set passing the first eight tests.

Give x a factor 1/2 for each p in P dividing some x-k, 1 ≤ k ≤ 8.
A passing x loses at most 24 factors, since four distinct prime factors
of any x-k would give at least 16 divisors. On a progression modulo d
coprime to P, expanding a new p gives eight more progressions by CRT.
For S = ∑ 8/(2p), the error at order t is bounded by

    (N/d) S^t / t! + 2 (1 + 8 |P|)^t.

The proof below first treats a general number H of tests in place of
eight. A harmonic-sum argument then supplies sufficiently many primes
in an explicit range. Specializing the count to dyadic intervals makes
the reciprocal sums bounded by a geometric series. All estimates are
finite. In particular there is no prime-tuples hypothesis. -/

/- Weights and the exact progression identity -/
namespace OffsetWeights647
open Finset
noncomputable section

def good (H : ℕ) (P : Finset ℕ) := ∀p ∈ P, p.Prime ∧ H < p
def family (A N d a : ℕ) := (Ico A (A+N)).filter (fun x => x ≡ a [MOD d])
def factor (H p x : ℕ) : ℝ := if x%p ∈ Icc 1 H then 1/2 else 1
def weight (H : ℕ) (P : Finset ℕ) (x : ℕ) := ∏ p ∈ P, factor H p x
def total (H A N d a : ℕ) (P : Finset ℕ) := ∑ x ∈ family A N d a, weight H P x
def rate (H p : ℕ) : ℝ := H/(2*(p:ℝ))
def mass (H : ℕ) (P : Finset ℕ) := ∑ p ∈ P, rate H p
def model (H : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1-rate H p)

private theorem initial_error {d : ℕ} (dp : 0 < d) (n a : ℕ) :
    |((n.count (· ≡ a [MOD d])) : ℝ) - (n:ℝ)/d| ≤ 1 := by
  rw [Nat.count_modEq_card n dp a]
  have pos : 0 < (d:ℝ) := by positivity
  have below : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have above : (n:ℝ)/d < ((n/d:ℕ):ℝ)+1 := (div_lt_iff₀ pos).mpr (by
    have h : n < (n/d+1)*d := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (n/d)]
      have := Nat.mod_add_div n d
      have := Nat.mod_lt n dp
      omega
    exact_mod_cast h)
  split <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

set_option maxHeartbeats 1000000 in
theorem family_size {d : ℕ} (dp : 0 < d) (A N a : ℕ) :
    |((family A N d a).card:ℝ) - (N:ℝ)/d|≤2 := by
  let f := fun x : ℕ => x ≡ a [MOD d]
  have sum : (A+N).count f = A.count f + (family A N d a).card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have e : range (A+N) = range A ∪ Ico A (A+N) := by
      ext z
      simp only [mem_range, mem_union, mem_Ico]
      omega
    rw [e, filter_union, card_union_of_disjoint]
    · rfl
    · simp only [disjoint_left, mem_filter, mem_range, mem_Ico]
      omega
  have large := abs_le.mp (initial_error dp (A+N) a)
  have small := abs_le.mp (initial_error dp A a)
  unfold f at sum
  rw [sum] at large
  push_cast at large
  rw [add_div] at large
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem factor_bounds (H p x : ℕ) : 0 ≤ factor H p x ∧ factor H p x ≤ 1 := by
  unfold factor
  split <;> norm_num
theorem weight_bounds (H : ℕ) (P : Finset ℕ) (x : ℕ) :
    0 ≤ weight H P x ∧ weight H P x ≤ 1 :=
  ⟨prod_nonneg (fun p _ => (factor_bounds H p x).1),
    prod_le_one (fun p _ => (factor_bounds H p x).1) (fun p _ => (factor_bounds H p x).2)⟩
theorem rate_pos (H p : ℕ) : 0 ≤ rate H p := by unfold rate;positivity
theorem mass_pos (H : ℕ) (P : Finset ℕ) : 0 ≤ mass H P := sum_nonneg (fun p _ => rate_pos H p)
theorem model_bounds {H : ℕ} {P : Finset ℕ} (ok : good H P) :
    0 ≤ model H P ∧ model H P ≤ 1 := by
  have h (p : ℕ) (pm : p ∈ P) : 0 ≤ 1-rate H p := by
    obtain ⟨pr, hp⟩ := ok p pm
    have pos := pr.pos
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*(p:ℝ))).mpr (by
      exact_mod_cast (show H ≤ 1*(2*p) by omega)))
  exact ⟨prod_nonneg h, prod_le_one h (fun p _ => sub_le_self _ (rate_pos H p))⟩

theorem refine_class {p d : ℕ} (cp : d.Coprime p) (A N a k : ℕ) :
    (family A N d a).filter (fun x => x ≡ k [MOD p]) =
      family A N (d*p) (Nat.chineseRemainder cp a k) := by
  ext x
  simp only [family, mem_filter, and_assoc]
  apply and_congr_right
  intro _
  constructor
  · exact fun pair => Nat.chineseRemainder_modEq_unique cp pair.1 pair.2
  · intro eq
    obtain ⟨l, r⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cp).mpr eq
    exact ⟨l.trans (Nat.chineseRemainder cp a k).property.1, r.trans (Nat.chineseRemainder cp a k).property.2⟩

private theorem each {H p : ℕ} (small : H < p) (x : ℕ) (w : ℝ) :
    factor H p x*w = w-(∑ k ∈ Icc 1 H, if x ≡ k [MOD p] then w else 0)/2 := by
  have eq : (∑ k ∈ Icc 1 H, if x ≡ k [MOD p] then w else 0) =
      ∑ k ∈ Icc 1 H, if x%p = k then w else 0 := by
    apply sum_congr rfl
    intro k km
    have kl := (mem_Icc.mp km).2.trans_lt small
    simp only [Nat.ModEq, Nat.mod_eq_of_lt kl]
  rw [eq, sum_ite_eq]
  unfold factor
  split <;> ring

theorem split_total {H p d : ℕ} {P : Finset ℕ} (cp : d.Coprime p) (hp : H < p)
    (fresh : p∉P) (A N a : ℕ) :
    total H A N d a (insert p P) = total H A N d a P -
      (∑ k ∈ Icc 1 H, total H A N (d*p) (Nat.chineseRemainder cp a k) P)/2 := by
  have ex (x : ℕ) : weight H (insert p P) x = weight H P x -
      (∑ k ∈ Icc 1 H, if x ≡ k [MOD p] then weight H P x else 0)/2 := by
    unfold weight
    rw [prod_insert fresh, each hp]
  unfold total
  simp_rw [ex]
  rw [sum_sub_distrib, ←sum_div, sum_comm (s := family A N d a)]
  congr 2
  apply sum_congr rfl
  intro k km
  rw [←sum_filter, refine_class cp]

end
end OffsetWeights647

/- An error estimate at every truncation order -/
namespace OffsetWeights647
open Finset
noncomputable section

def budget (H N d : ℕ) (P : Finset ℕ) (t : ℕ) : ℝ :=
  (N:ℝ)/d * (mass H P ^ t / t.factorial) + 2*(1+H*(P.card:ℝ))^t

def delta (H A N d a : ℕ) (P : Finset ℕ) :=
  total H A N d a P - (N:ℝ)/d * model H P

theorem linear_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℕ) :
    x^(t+1)+((t:ℝ)+1)*x^t*y ≤ (x+y)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [←pow_succ] at step
    have rem : 0 ≤ ((t:ℝ)+1)*x^t*y^2 := by positivity
    push_cast
    simp only [pow_succ] at step ⊢
    linarith only [step, rem]

theorem increase {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℕ) :
    x^(t+1)/((t+1).factorial:ℝ)+y*(x^t/t.factorial) ≤ (x+y)^(t+1)/(t+1).factorial := by
  have h := linear_term hx hy t
  rw [Nat.factorial_succ]
  push_cast
  have : 0 < (t.factorial:ℝ) := by positivity
  field_simp
  linarith only [h]

set_option maxHeartbeats 1000000 in
theorem budget_step {p H d : ℕ} {P : Finset ℕ} (dp : 0 < d) (pp : 0 < p)
    (fresh : p∉P) (N t : ℕ) :
    budget H N d P (t+1) + H*(budget H N (d*p) P t)/2 ≤ budget H N d (insert p P) (t+1) := by
  have first := mul_le_mul_of_nonneg_left (increase (mass_pos H P) (rate_pos H p) t)
      (show 0 ≤ (N:ℝ)/d by positivity)
  have eq : (N:ℝ)/d*rate H p = H*((N:ℝ)/(d*p))/2 := by
    unfold rate
    field_simp
  let x : ℝ := 1+H*(P.card:ℝ)
  have xp:0 ≤ x := by unfold x;positivity
  have second := linear_term xp (show 0 ≤ (H:ℝ) by positivity) t
  have side : 0 ≤ (2*(t:ℝ)+1)*x^t*(H:ℝ) := by positivity
  have sm : mass H (insert p P) = mass H P+rate H p := by
    unfold mass
    rw [sum_insert fresh, add_comm]
  have addcard : 1+H*((insert p P).card:ℝ) = x+H := by
    rw [card_insert_of_notMem fresh];push_cast;unfold x;ring
  unfold budget
  rw [sm, addcard, Nat.cast_mul]
  have conv := congrArg (fun u : ℝ => u*(mass H P ^ t/t.factorial)) eq
  change (N:ℝ)/d*(mass H P ^ (t+1)/(t+1).factorial)+2*x^(t+1) +
      H*((N:ℝ)/((d:ℝ)*p)*(mass H P ^ t/t.factorial)+2*x^t)/2 ≤ _
  linarith only [first, second, side, conv]

set_option maxHeartbeats 1000000 in
theorem delta_step {p H d : ℕ} {P : Finset ℕ} (dp : 0 < d) (hp : H < p)
    (cp : d.Coprime p) (fresh : p∉P) (A N a : ℕ) :
    delta H A N d a (insert p P) = delta H A N d a P -
      (∑ k ∈ Icc 1 H, delta H A N (d*p) (Nat.chineseRemainder cp a k) P)/2 := by
  unfold delta
  rw [split_total cp hp fresh, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, Nat.cast_mul]
  have mod1 : model H (insert p P) = (1-rate H p)*model H P := prod_insert fresh
  rw [mod1]
  have pp : 0 < p := by omega
  unfold rate
  field_simp
  ring

theorem zero_order {H d : ℕ} {P : Finset ℕ} (ok : good H P) (dp : 0 < d) (A N a : ℕ) :
    |delta H A N d a P| ≤ budget H N d P 0 := by
  have hi := (abs_le.mp (family_size dp A N a)).2
  have M := model_bounds ok
  have left : 0 ≤ total H A N d a P := sum_nonneg (fun x _ => (weight_bounds H P x).1)
  have right : total H A N d a P ≤ (family A N d a).card := by
    simpa [total] using (sum_le_sum (s := family A N d a) (fun x _ => (weight_bounds H P x).2))
  have lower := mul_nonneg (show 0 ≤ (N:ℝ)/d by positivity) M.1
  have upper := mul_le_mul_of_nonneg_left M.2 (show 0 ≤ (N:ℝ)/d by positivity)
  unfold delta budget
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
theorem estimate {H d : ℕ} {P : Finset ℕ} (ok : good H P) (dp : 0 < d)
    (free : ∀p ∈ P, d.Coprime p) (A N a t : ℕ) :
    |delta H A N d a P| ≤ budget H N d P t := by
  induction P using Finset.induction_on generalizing d a t with
  | empty =>
    cases t with
    | zero => exact zero_order ok dp _ _ _
    | succ t =>
      simpa [delta, model, total, weight, budget, mass] using family_size dp A N a
  | @insert p P fresh ih =>
    obtain ⟨prime, hp⟩ := ok p (mem_insert_self ..)
    have cp := free p (mem_insert_self ..)
    have sub : good H P := fun q qm => ok q (mem_insert_of_mem qm)
    have cop : ∀q ∈ P, d.Coprime q := fun q qm => free q (mem_insert_of_mem qm)
    have prodCop : ∀q ∈ P, (d*p).Coprime q := by
      intro q qm
      exact (cop q qm).mul_left ((Nat.coprime_primes prime (sub q qm).1).mpr
        (fun eq => fresh (eq.symm ▸ qm)))
    cases t with
    | zero => exact zero_order ok dp _ _ _
    | succ t =>
      let f (k : ℕ) := delta H A N (d*p) (Nat.chineseRemainder cp a k) P
      have each (k : ℕ) (_ : k ∈ Icc 1 H) : |f k|≤budget H N (d*p) P t :=
        ih sub (Nat.mul_pos dp prime.pos) prodCop _ _
      have many := (abs_sum_le_sum_abs f (Icc 1 H)).trans (sum_le_sum each)
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at many
      rw [delta_step dp hp cp fresh]
      apply (abs_sub _ _).trans
      apply le_trans _ (budget_step dp prime.pos fresh N t)
      apply add_le_add (ih sub dp cop _ _)
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right many (by norm_num)

end
end OffsetWeights647

/- Choosing the truncation order from the sum of the rates -/
namespace OffsetWeights647
open Finset Real
noncomputable section

theorem model_le {H : ℕ} {P : Finset ℕ} (ok : good H P) :
    model H P ≤ exp (-mass H P) := by
  unfold model mass
  rw [←sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod
  · intro p pm
    obtain ⟨pr, lt⟩ := ok p pm
    have := pr.pos
    apply sub_nonneg.mpr
    unfold rate
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (show H ≤ 1*(2*p) by omega))
  intro p pm
  exact le_trans (by linarith : 1-rate H p≤ -rate H p+1) (Real.add_one_le_exp _)

theorem decay {H J : ℕ} {P : Finset ℕ} (ok : good H P) (lo : 2*(J:ℝ) ≤ mass H P) :
    (2:ℝ)^(2*J)*model H P ≤ 1 := by
  have low : (2:ℝ)^(2*J) ≤ exp (mass H P) := by
    calc
      _ ≤ exp 1 ^ (2*J) := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
      _ = exp ((↑(2*J):ℝ)*1) := (Real.exp_nat_mul 1 (2*J)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast;linarith)
  calc
    _ ≤ exp (mass H P) * exp (-mass H P) :=
      mul_le_mul low (model_le ok) (model_bounds ok).1 (exp_pos _).le
    _ = 1 := by rw [←Real.exp_add, add_neg_cancel, exp_zero]

set_option maxHeartbeats 1000000 in
theorem truncation {H J : ℕ} {P : Finset ℕ} (hi : mass H P ≤ 3*(J:ℝ)) :
    (2:ℝ)^(2*J)*(mass H P ^ (16*J)/(16*J).factorial) ≤ 1 := by
  have sm := mass_pos H P
  let W : ℝ := mass H P ^ (16*J)/(16*J).factorial
  have main : (2:ℝ)^(16*J)*W ≤ 2^(12*J) := by
    calc
      _ = (2*mass H P)^(16*J)/(16*J).factorial := by
        unfold W
        rw [mul_pow, mul_div_assoc]
      _ ≤ exp (2*mass H P) := Real.pow_div_factorial_le_exp (2*mass H P) (by positivity) _
      _ ≤ exp ((↑(6*J):ℝ)*1) := Real.exp_le_exp.mpr (by push_cast;linarith)
      _ = exp 1 ^ (6*J) := Real.exp_nat_mul _ _
      _ ≤ ((2:ℝ)^2)^(6*J) := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) _
      _ = _ := by rw [←pow_mul, show 2*(6*J) = 12*J by omega]
  have wp : 0 ≤ W := by unfold W;positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(12*J))
  rw [mul_one, ←mul_assoc, ←pow_add]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 12*J+2*J ≤ 16*J)) wp).trans main

def lengthBound (H J : ℕ) (P : Finset ℕ) :=
  (1+H*P.card)^(16*J)*2^(2*J+1)

set_option maxHeartbeats 1000000 in
theorem total_bound {H J A N : ℕ} {P : Finset ℕ} (ok : good H P)
    (lo : 2*(J:ℝ) ≤ mass H P) (hi : mass H P ≤ 3*(J:ℝ)) (size : lengthBound H J P ≤ N) :
    (2:ℝ)^(2*J) * total H A N 1 0 P ≤ 3*N := by
  have estimate1 := (abs_le.mp (estimate ok (by decide : 0 < 1)
    (fun p _ => Nat.coprime_one_left p) A N 0 (16*J))).2
  unfold delta budget at estimate1
  rw [Nat.cast_one, div_one] at estimate1
  have ub := mul_le_mul_of_nonneg_left estimate1 (by positivity : 0 ≤ (2:ℝ)^(2*J))
  have left := mul_le_mul_of_nonneg_left (decay ok lo) (by positivity : 0 ≤ (N:ℝ))
  have right := mul_le_mul_of_nonneg_left (truncation hi) (by positivity : 0 ≤ (N:ℝ))
  have side : ((1:ℝ)+H*(P.card:ℝ))^(16*J)*2^(2*J+1) ≤ N := by exact_mod_cast size
  rw [pow_succ (2:ℝ)] at side
  linarith only [ub, left, right, side]

end
end OffsetWeights647

/- The divisor budget gives a pointwise lower bound on the weight -/
namespace OffsetWeights647
open Finset ArithmeticFunction.sigma
noncomputable section

def Pass (H x : ℕ) := H < x ∧ ∀ k ∈ Icc 1 H, σ 0 (x-k) ≤ k+2
def incidences (H x : ℕ) (P : Finset ℕ) := P.filter (fun p => x%p ∈ Icc 1 H)
set_option maxHeartbeats 1000000 in
theorem prime_cost {m : ℕ} (mp : 0 < m) : 2^m.primeFactors.card ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors mp.ne']
  calc
    _ = ∏ _ ∈ m.primeFactors, 2 := by simp
    _ ≤ _ := by
      apply prod_le_prod'
      intro p pm
      obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp pm
      have := pr.factorization_pos_of_dvd mp.ne' dv
      omega

set_option maxHeartbeats 1000000 in
theorem few {x H h : ℕ} {P : Finset ℕ} (ok : good H P) (hh : 2 ≤ h) (eq : H = 2^h) (pass : Pass H x) :
    (incidences H x P).card ≤ h*H := by
  have hl : 4 ≤ H := eq.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have each (k : ℕ) (km : k ∈ Icc 1 H) : (x-k).primeFactors.card ≤ h := by
    obtain ⟨kp, ku⟩ := mem_Icc.mp km
    have := pass.1
    have cap := (prime_cost (by omega : 0 < x-k)).trans (pass.2 k km)
    by_contra! high
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ (x-k).primeFactors.card by omega)
    rw [pow_succ, ←eq] at low
    omega
  have sub : incidences H x P ⊆ (Icc 1 H).biUnion (fun k => (x-k).primeFactors) := by
    intro p pm
    obtain ⟨pin, rem⟩ := mem_filter.mp pm
    refine mem_biUnion.mpr ⟨x%p, rem, ?_⟩
    have hi := (mem_Icc.mp rem).2.trans_lt pass.1
    exact Nat.mem_primeFactors.mpr ⟨(ok p pin).1,
      (Nat.modEq_iff_dvd' hi.le).mp (Nat.mod_modEq x p), by omega⟩
  apply (card_le_card sub).trans
  simpa [Nat.card_Icc, Nat.mul_comm] using
    (card_biUnion_le_card_mul (Icc 1 H) (fun k => (x-k).primeFactors) h each)

theorem ticket {x H h : ℕ} {P : Finset ℕ} (ok : good H P) (hh : 2 ≤ h) (eq : H = 2^h) (pass : Pass H x) :
    1 ≤ (2:ℝ)^(h*H) * weight H P x := by
  have key : weight H P x = (1/2:ℝ)^(incidences H x P).card := by
    unfold weight factor incidences
    rw [prod_ite]
    simp
  rw [key, one_div, inv_pow, ←div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (few ok hh eq pass))

end
end OffsetWeights647

/- Removing multiples from a finite harmonic sum -/
namespace HarmonicSieve647
open Finset Real OffsetWeights647
noncomputable section

def remain (Y : ℕ) (U : Finset ℕ) :=
  (Icc 1 Y).filter (fun i => ∀p ∈ U, ¬p ∣ i)
def energy (Y : ℕ) (U : Finset ℕ) := ∑ i ∈ remain Y U, (i:ℝ)⁻¹

theorem energy_nn (Y : ℕ) (U : Finset ℕ) : 0 ≤ energy Y U :=
  sum_nonneg (fun _ _ => by positivity)

theorem initial (Y : ℕ) : energy Y ∅ = (harmonic Y:ℝ) := by
  rw [harmonic_eq_sum_Icc]
  unfold energy remain
  simp

set_option maxHeartbeats 1000000 in
theorem remove {p : ℕ} (pp : 0 < p) (Y : ℕ) (U : Finset ℕ) :
    (1-(p:ℝ)⁻¹)*energy Y U ≤ energy Y (insert p U) := by
  let S := remain Y U
  have eq : remain Y (insert p U) = S.filter (fun x => ¬p ∣ x) := by
    ext i
    simp only [remain, mem_filter, forall_mem_insert, S]
    tauto
  have sub : S.filter (fun x => p ∣ x) ⊆ S.image (fun i => p*i) := by
    intro i im
    obtain ⟨m, dv⟩ := mem_filter.mp im
    obtain ⟨bd, g⟩ := mem_filter.mp m
    obtain ⟨lo, hi⟩ := mem_Icc.mp bd
    obtain ⟨j, rfl⟩ := dv
    refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero (fun no => by rw [no, mul_zero] at lo;omega)
    · exact (Nat.le_mul_of_pos_left j pp).trans hi
    · exact fun q qm d => g q qm (dvd_mul_of_dvd_right d _)
  have cost : (∑ i ∈ S.filter (fun x => p ∣ x), (i:ℝ)⁻¹) ≤ (p:ℝ)⁻¹*energy Y U := by
    calc
      _ ≤ ∑ i ∈ S.image (fun j => p*j), (i:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = _ := by
        rw [sum_image (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left pp e)]
        unfold energy
        rw [mul_sum]
        exact sum_congr rfl (fun j _ => by simp [mul_comm])
  have h := sum_filter_add_sum_filter_not S (fun i => p ∣ i) (fun i => (i:ℝ)⁻¹)
  unfold energy at cost ⊢
  rw [eq]
  unfold S at *
  linarith only [cost, h]

theorem telescope (Y : ℕ) {H : ℕ} (hp : 1 ≤ H) :
    (harmonic Y:ℝ) ≤ H*energy Y (Icc 2 H) := by
  induction H, hp using Nat.le_induction with
  | base =>
    rw [show Icc 2 1 = (∅ : Finset ℕ) by decide, initial]
    simp
  | succ k hk ih =>
    have e : Icc 2 (k+1) = insert (k+1) (Icc 2 k) := by
      ext x
      simp only [mem_Icc, mem_insert];omega
    have step := remove (by omega : 0 < k+1) Y (Icc 2 k)
    have next := mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (↑(k+1):ℝ))
    have eq : ((↑(k+1):ℝ))*(1-((↑(k+1):ℝ))⁻¹) = k := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
      push_cast;ring
    rw [←mul_assoc, eq] at next
    rw [e]
    exact ih.trans next

theorem remove_large {p : ℕ} (hp : 5 ≤ p) (Y : ℕ) (U : Finset ℕ) :
    energy Y U ≤ exp (5/4*(p:ℝ)⁻¹)*energy Y (insert p U) := by
  have p5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have pp : 0 < (p:ℝ) := by linarith
  have h : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hi : (p:ℝ)⁻¹ ≤ 1/5 := by rw [←one_div];gcongr
  have sa : 1 ≤ exp (5/4*(p:ℝ)⁻¹)*(1-(p:ℝ)⁻¹) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
    nlinarith
  have a := mul_le_mul_of_nonneg_right sa (energy_nn Y U)
  rw [one_mul, mul_assoc] at a
  exact a.trans (mul_le_mul_of_nonneg_left (remove (by omega : 0 < p) Y U) (exp_pos _).le)

theorem large_sum {P : Finset ℕ} (hp : ∀p ∈ P, 5 ≤ p) (Y : ℕ) (U : Finset ℕ) :
    energy Y U ≤ exp (5/4*(∑ p ∈ P, (p:ℝ)⁻¹))*energy Y (P∪U) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have h := ih (fun q qm => hp q (mem_insert_of_mem qm))
    have step := remove_large (hp p (mem_insert_self ..)) Y (P∪U)
    rw [insert_union, sum_insert fresh, add_comm (p:ℝ)⁻¹, mul_add, Real.exp_add, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left step (exp_pos _).le)

def pool (H Y : ℕ) := (Icc (H+1) Y).filter Nat.Prime
theorem good_pool (H Y : ℕ) : good H (pool H Y) := by
  intro p pm
  obtain ⟨rng, pr⟩ := mem_filter.mp pm
  exact ⟨pr, (mem_Icc.mp rng).1⟩

theorem exhausted {Y H : ℕ} (yp : 1 ≤ Y) :
    energy Y (pool H Y ∪ Icc 2 H) = 1 := by
  have all : remain Y (pool H Y ∪ Icc 2 H) = {1} := by
    ext i
    rw [remain, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨il, iu⟩, test⟩
      by_contra ne
      obtain ⟨q, qr, div⟩ := Nat.exists_prime_and_dvd ne
      have qu := (Nat.le_of_dvd il div).trans iu
      apply test q _ div
      rcases le_or_gt q H with sm|lg
      · exact mem_union_right _ (mem_Icc.mpr ⟨qr.two_le, sm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨lg, qu⟩, qr⟩)
    · intro one
      subst i
      refine ⟨⟨le_rfl, yp⟩, ?_⟩
      intro p pm dvd
      have := Nat.dvd_one.mp dvd
      rcases mem_union.mp pm with ha|ha
      · exact (good_pool H Y p ha).1.ne_one this
      · have := (mem_Icc.mp ha).1
        omega
  unfold energy
  rw [all]
  simp

set_option maxHeartbeats 1000000 in
theorem compare {H Y : ℕ} (hl : 4 ≤ H) (yp : 1 ≤ Y) :
    (harmonic Y:ℝ) ≤ H*exp (5/4*(∑ p ∈ pool H Y, (p:ℝ)⁻¹)) := by
  have big (p) (pm : p ∈ pool H Y) : 5 ≤ p := by have := (good_pool H Y p pm).2;omega
  have step := large_sum big Y (Icc 2 H)
  rw [exhausted yp, mul_one] at step
  exact (telescope Y (by omega : 1 ≤ H)).trans (mul_le_mul_of_nonneg_left step (by positivity))
end
end HarmonicSieve647

/- Selecting a subset in the required mass range -/
namespace HarmonicSieve647
open Finset Real OffsetWeights647
noncomputable section

theorem pick {P : Finset ℕ} {H J : ℕ} (ok : good H P) (jp : 1 ≤ J) (big : 2*(J:ℝ) ≤ mass H P) :
    ∃Q⊆P, 2*(J:ℝ) ≤ mass H Q ∧ mass H Q ≤ 3*(J:ℝ) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, big, ?_⟩
    simp [mass]
  | @insert p P fresh ih =>
    by_cases left:2*(J:ℝ) ≤ mass H P
    · obtain ⟨Q, sm, lo, hi⟩ := ih (fun q qm => ok q (mem_insert_of_mem qm)) left
      exact ⟨Q, sm.trans (subset_insert ..), lo, hi⟩
    refine ⟨insert p P, by simp, big, ?_⟩
    have hp := (ok p (mem_insert_self ..)).2
    have pp : 0 < p := by omega
    have unit : rate H p ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(p:ℝ))).mpr
      (by exact_mod_cast (show H ≤ 1*(2*p) by omega))
    have j1 : (1:ℝ) ≤ J := by exact_mod_cast jp
    rw [show mass H (insert p P) = rate H p+mass H P from sum_insert fresh]
    linarith

end
end HarmonicSieve647

/- The parameters for the first eight shifts -/
namespace PrefixMass647
open Finset Real OffsetWeights647 HarmonicSieve647
noncomputable section

def cut (j : ℕ) := 2^(5*j)
def depth (j : ℕ) := 2^(6*j)
def start (j : ℕ) := 2^(depth j)
def horizon (j : ℕ) := 2^(cut j)

theorem headroom {j : ℕ} (jl : 16 ≤ j) : 128*j ≤ 2^j := by
  induction j, jl using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ];omega

theorem small_exp : exp (5/2) ≤ 2^4 := by
  have h : exp (5/2)^2 ≤ (2^4:ℝ)^2 := by
    calc
      _ = exp 1 ^ 5 := by
        rw [←exp_nat_mul, ←exp_nat_mul];push_cast;ring_nf
      _ ≤ (3:ℝ)^5 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ _ := by norm_num
  nlinarith

set_option maxHeartbeats 1000000 in
theorem primes {j : ℕ} (jl : 16 ≤ j) :
    2*(j:ℝ)≤∑ p ∈ pool 8 (horizon j), (p:ℝ)⁻¹ := by
  have yp : 1 ≤ horizon j := by unfold horizon;exact Nat.one_le_pow _ _ (by decide)
  have lower : (2:ℝ)^(5*j)/2 < (harmonic (horizon j):ℝ) := by
    calc
      _ < (2:ℝ)^(5*j)*log 2 := by
        rw [div_eq_mul_one_div]
        exact mul_lt_mul_of_pos_left (by linarith [log_two_gt_d9]) (by positivity)
      _ = log (horizon j:ℝ) := by unfold horizon cut;push_cast;rw [log_pow];push_cast;rfl
      _ ≤ log (↑(horizon j+1):ℝ) := by
        apply log_le_log
        · positivity
        · exact_mod_cast (by omega : horizon j ≤ horizon j+1)
      _ ≤ _ := log_add_one_le_harmonic _
  have high := HarmonicSieve647.compare (by decide : 4 ≤ 8) yp
  by_contra! low
  have bound : exp (5/4*(∑ p ∈ pool 8 (horizon j), (p:ℝ)⁻¹)) ≤ (2:ℝ)^(4*j) := by
    calc
      _ ≤ exp ((j:ℝ)*(5/2)) := exp_le_exp.mpr (by linarith)
      _ = exp (5/2)^j := exp_nat_mul _ _
      _ ≤ ((2:ℝ)^4)^j := pow_le_pow_left₀ (exp_pos _).le small_exp _
      _ = _ := (pow_mul _ _ _).symm
  have hj : (16:ℝ) ≤ 2^j := by
    exact_mod_cast (show 16 ≤ 2^j by have := headroom jl;omega)
  have u := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (2:ℝ)^(4*j))
  rw [show 5*j = j+4*j by omega, pow_add] at lower
  norm_num at high
  linarith only [lower, high, bound, u]

set_option maxHeartbeats 1000000 in
theorem select {j : ℕ} (jl : 16 ≤ j) :
    ∃P : Finset ℕ, good 8 P ∧ P.card ≤ horizon j ∧
        2*((4*j:ℕ):ℝ) ≤ mass 8 P ∧ mass 8 P ≤ 3*((4*j:ℕ):ℝ) := by
  have key : mass 8 (pool 8 (horizon j)) = 4*(∑ p ∈ pool 8 (horizon j), (p:ℝ)⁻¹) := by
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    unfold rate
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (p:ℝ)]
    norm_num
  have big : 2*((4*j:ℕ):ℝ) ≤ mass 8 (pool 8 (horizon j)) := by
    rw [key];push_cast;linarith [primes jl]
  obtain ⟨P, sub, lo, hi⟩ := pick (good_pool 8 (horizon j)) (by omega : 1 ≤ 4*j) big
  refine ⟨P, fun p pm => good_pool _ _ p (sub pm), ?_, lo, hi⟩
  have ss : P ⊆ Icc (8+1) (horizon j) := sub.trans (filter_subset _ _)
  have := card_le_card ss
  rw [Nat.card_Icc] at this
  omega

set_option maxHeartbeats 1000000 in
theorem room {j : ℕ} (jl : 16 ≤ j) :
    (cut j+4)*(16*(4*j)) + (2*(4*j)+1) ≤ depth j := by
  have lo : 5 ≤ cut j := by
    unfold cut
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ 5*j)
    omega
  have key := Nat.mul_le_mul_left (cut j) (headroom jl)
  have eq : depth j = cut j*2^j := by unfold depth cut;rw [←pow_add, show 6*j = 5*j+j by omega]
  rw [eq]
  nlinarith [Nat.mul_le_mul_right j lo]

theorem size_ok {j d : ℕ} {P : Finset ℕ} (jl : 16 ≤ j) (ps : P.card ≤ horizon j)
    (wide : depth j ≤ d) : lengthBound 8 (4*j) P ≤ 2^d := by
  have hp : 1 ≤ horizon j := Nat.one_le_pow _ _ (by decide)
  have base : 1+8*P.card ≤ 2^(cut j+4) := by
    rw [pow_add]; change 1+8*P.card ≤ horizon j*16;omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) ((room jl).trans wide))
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base _)

end
end PrefixMass647

/- A dyadic interval and a block of consecutive dyadic intervals -/
namespace PrefixMass647
open Finset OffsetWeights647
noncomputable section

def value (S : Finset ℕ) := ∑ n ∈ S, (n:ℝ)⁻¹
def fee (j : ℕ) : ℝ := 3*2^24/2^(8*j)

set_option maxHeartbeats 1000000 in
theorem window {j d : ℕ} (jl : 16 ≤ j) (wide : depth j ≤ d)
    (S : Finset ℕ) (test : ∀ n ∈ S, 2^d ≤ n ∧ n < 2^(d+1) ∧ Pass 8 n) :
    value S ≤ fee j := by
  obtain ⟨P, ok, ps, lo, hi⟩ := select jl
  have up := total_bound (A := 2^d) ok lo hi (size_ok jl ps wide)
  have sub : S ⊆ family (2^d) (2^d) 1 0 := by
    intro n nm
    obtain ⟨low, high, _⟩ := test n nm
    rw [pow_succ] at high
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨low, by omega⟩, Nat.modEq_one⟩
  have lb : (S.card:ℝ) ≤ (2:ℝ)^24 * total 8 (2^d) (2^d) 1 0 P := by
    unfold total
    rw [mul_sum]
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ S, (2:ℝ)^24*weight 8 P x :=
        sum_le_sum (fun x xm => ticket ok (by decide : 2 ≤ 3) (by decide) (test x xm).2.2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub
        (fun x _ _ => mul_nonneg (by positivity) (weight_bounds 8 P x).1)
  have cost : value S*(2:ℝ)^d ≤ S.card := by
    unfold value
    rw [sum_mul]
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := by
        apply sum_le_sum
        intro n nm
        have low : (2:ℝ)^d ≤ n := by exact_mod_cast (test n nm).1
        have pos : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) low
        exact (inv_mul_le_iff₀ pos).mpr (by simpa using low)
      _ = _ := by simp
  rw [show 2*(4*j) = 8*j by omega, Nat.cast_pow, Nat.cast_ofNat] at up
  have a := mul_le_mul_of_nonneg_left (cost.trans lb) (by positivity : 0 ≤ (2:ℝ)^(8*j))
  have b := mul_le_mul_of_nonneg_left up (by norm_num : 0 ≤ (2:ℝ)^24)
  unfold fee
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^d)
  linarith only [a, b]

set_option maxHeartbeats 1000000 in
theorem dyadic_sum {j d : ℕ} (jl : 16 ≤ j) (wide : depth j ≤ d) (e : ℕ)
    (S : Finset ℕ) (test : ∀ n ∈ S, 2^d ≤ n ∧ n < 2^(d+e) ∧ Pass 8 n) :
    value S ≤ (e:ℝ)*fee j := by
  induction e generalizing S with
  | zero =>
    have no : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun n nm => by
      obtain ⟨a, b, _⟩ := test n nm
      exact b.not_ge a)
    simp [value, no]
  | succ e ih =>
    let low := fun n : ℕ => n < 2^(d+e)
    have l := ih (S.filter low) (by
      intro n nm
      obtain ⟨mem, step⟩ := mem_filter.mp nm
      exact ⟨(test n mem).1, step, (test n mem).2.2⟩)
    have r := window jl (wide.trans (Nat.le_add_right d e)) (S.filter (fun n => ¬low n)) (by
      intro n nm
      obtain ⟨mem, step⟩ := mem_filter.mp nm
      exact ⟨le_of_not_gt step, (test n mem).2⟩)
    have t := sum_filter_add_sum_filter_not S low (fun n => (n:ℝ)⁻¹)
    unfold value at l r ⊢
    push_cast
    linarith only [l, r, t]

theorem grow (j : ℕ) : depth j ≤ depth (j+1) := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 1000000 in
theorem shell {j : ℕ} (jl : 16 ≤ j) (S : Finset ℕ)
    (test : ∀ n ∈ S, start j ≤ n ∧ n < start (j+1) ∧ Pass 8 n) :
    (2:ℝ)^(2*j)*value S ≤ 3*2^30 := by
  have part := dyadic_sum jl le_rfl (depth (j+1)-depth j) S (by
    rw [Nat.add_sub_of_le (grow j)]
    exact test)
  have high : ((depth (j+1)-depth j:ℕ):ℝ) ≤ (2:ℝ)^(6*(j+1)) := by
    exact_mod_cast (show depth (j+1)-depth j ≤ depth (j+1) by omega)
  have claim := part.trans (mul_le_mul_of_nonneg_right high (by unfold fee;positivity))
  apply (mul_le_mul_of_nonneg_left claim (by positivity : 0 ≤ (2:ℝ)^(2*j))).trans
  unfold fee
  rw [←mul_assoc, ←pow_add, show 2*j+6*(j+1) = 8*j+6 by omega, pow_add]
  apply le_of_eq
  field_simp

end
end PrefixMass647

/- Combine the blocks by finite induction -/
namespace PrefixMass647
open Finset OffsetWeights647
noncomputable section

set_option maxHeartbeats 1000000 in
theorem partial_tail {j : ℕ} (jl : 16 ≤ j) (a : ℕ) (S : Finset ℕ)
    (test : ∀ n ∈ S, start j ≤ n ∧ n < start (j+a) ∧ Pass 8 n) :
    (2:ℝ)^(2*j)*value S ≤ 2^32 := by
  induction a generalizing j S with
  | zero =>
    have no : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun n nm => by
      obtain ⟨a, b, _⟩ := test n nm
      exact b.not_ge a)
    simp [no, value]
  | succ a ih =>
    let low := fun n : ℕ => n < start (j+1)
    have l := shell jl (S.filter low) (by
      intro n nm
      obtain ⟨mem, step⟩ := mem_filter.mp nm
      exact ⟨(test n mem).1, step, (test n mem).2.2⟩)
    have r := ih (j := j+1) (by omega) (S.filter (fun n => ¬low n)) (by
      intro n nm
      obtain ⟨mem, step⟩ := mem_filter.mp nm
      rw [show j+1+a = j+(a+1) by omega]
      exact ⟨le_of_not_gt step, (test n mem).2⟩)
    rw [show 2*(j+1) = 2*j+2 by omega, pow_add] at r
    have t := sum_filter_add_sum_filter_not S low (fun n => (n:ℝ)⁻¹)
    unfold value at l r ⊢
    rw [←t]
    linarith only [l, r]

theorem grows (n : ℕ) : n < start n := by
  have q : n < depth n := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 6*n))
  exact q.trans (Nat.lt_two_pow_self)

theorem tail {j : ℕ} (jl : 16 ≤ j) (S : Finset ℕ)
    (test : ∀ n ∈ S, start j ≤ n ∧ Pass 8 n) :
    (2:ℝ)^(2*j)*value S ≤ 2^32 := by
  apply partial_tail jl (S.sup id)
  intro n nm
  have bound : n ≤ S.sup id := le_sup (f := id) nm
  exact ⟨(test n nm).1, lt_of_le_of_lt (by omega) (grows _), (test n nm).2⟩
end
end PrefixMass647


theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3_H2_R3.H1 := by
  intro j jl S test
  apply PrefixMass647.tail jl S
  intro n nm
  obtain ⟨low, pass⟩ := test n nm
  have high := (PrefixMass647.grows j).trans_le low
  refine ⟨low, by omega, ?_⟩
  intro k km
  obtain ⟨kp, ku⟩ := Finset.mem_Icc.mp km
  exact pass k kp ku
