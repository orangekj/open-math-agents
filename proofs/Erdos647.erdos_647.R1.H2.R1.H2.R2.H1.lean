import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1_H2_R2
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev

/- Write m = U-j, B = binom(U−1, H), D = binom(H, j−1)(H−j+1).
The identity

  B D = m · binom(U−1, j−1) · binom(m−1, H−j)

recovers every high valuation of m. If a power of p larger than H
divides m, the two binomials on the right are units at p by Kummer's
formula. All lower valuations are visible in gcd(m, lcm(1, …, H)).
In particular, each prime has at most one exceptional position.
No primality or distribution conjecture is used. -/

namespace BlockPrice647
open Finset
def levels (N H p b : ℕ) :=
  ((Icc 1 b).filter (fun i => N%p^i < H%p^i)).card

set_option maxHeartbeats 800000 in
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

set_option maxHeartbeats 800000 in
theorem top_levels {N H p : ℕ} (nh : H ≤ N) (pr : p.Prime) :
    levels N H p (Nat.log p N) = (N.choose H).factorization p := by
  rw [Nat.factorization_choose pr nh (Nat.lt_succ_self _), Nat.succ_eq_add_one,
    Ico_add_one_right_eq_Icc]
  unfold levels
  congr 1
  exact filter_congr (fun i _ => residue nh (pow_pos pr.pos i))

def C (n H : ℕ) := (n-1).choose H
def D (H k : ℕ) := H.choose (k-1)*(H-k+1)
def F (n H k : ℕ) := (n-1).choose (k-1)*((n-k-1).choose (H-k))

theorem scale_pos {k H : ℕ} (ku : k ≤ H) : 0 < D H k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)

theorem main_pos {n H : ℕ} (hn : H < n) : 0 < C n H := Nat.choose_pos (by omega)

theorem side_pos {k H n : ℕ} (hn : H < n) (ku : k ≤ H) : 0 < F n H k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

set_option maxHeartbeats 800000 in
theorem split {n H k : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n) :
    C n H*D H k = (n-k)*F n H k := by
  unfold C D F
  rw [←mul_assoc, Nat.choose_mul (by omega : k-1 ≤ H),
    show n-1-(k-1) = n-k by omega, show H-(k-1) = H-k+1 by omega, mul_assoc]
  have eq := Nat.add_one_mul_choose_eq (n-k-1) (H-k)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n-k)] at eq
  rw [←eq]
  ring

theorem divides {n H k : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n) : n-k ∣ C n H*D H k :=
  ⟨_, split kp ku hn⟩

theorem zero_count {N H p : ℕ} (pr : p.Prime) (le : H ≤ N)
    (clear : ∀i : ℕ, H%p^i ≤ N%p^i) : (N.choose H).factorization p = 0 := by
  rw [←top_levels le pr, levels, card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  exact fun i im => (clear i).not_gt (mem_filter.mp im).2

private theorem transfer {u a v x : ℕ} (sub : u ∣ v) (low : a < u) (same : x≡a [MOD u]) :
    a ≤ x%v := by
  have eq := (Nat.mod_modEq x v).of_dvd sub
  have rel := eq.trans same
  change (x%v)%u = a%u at rel
  rw [Nat.mod_eq_of_lt low] at rel
  exact rel ▸ Nat.mod_le (x%v) u

theorem left_unit {n k p e : ℕ} (pr : p.Prime) (kp : 0 < k) (kn : k < n)
    (large : k ≤ p^e) (dv : p^e ∣ n-k) :
    ((n-1).choose (k-1)).factorization p = 0 := by
  have h : n-1≡k-1 [MOD p^e] := by
    symm
    apply (Nat.modEq_iff_dvd' (by omega : k-1 ≤ n-1)).mpr
    rwa [show n-1-(k-1) = n-k by omega]
  apply zero_count pr (by omega)
  intro i
  rcases le_total i e with a|a
  · exact le_of_eq (h.of_dvd (pow_dvd_pow p a)).symm
  exact (Nat.mod_le _ _).trans (transfer (pow_dvd_pow p a) (by omega) h)

private theorem prev {m u : ℕ} (mp : 0 < m) (up : 0 < u) (dv : u ∣ m) : m-1≡u-1 [MOD u] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel mp, Nat.sub_add_cancel up]
  exact dv.modEq_zero_nat.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl u)).symm

set_option maxHeartbeats 800000 in
theorem right_unit {m b p e : ℕ} (pr : p.Prime) (bm : b < m) (small : b < p^e) (dv : p^e ∣ m) :
    ((m-1).choose b).factorization p = 0 := by
  apply zero_count pr (by omega)
  intro i
  have pos := pow_pos pr.pos i
  rcases le_total i e with a|a
  · have eq := prev (by omega : 0 < m) pos ((pow_dvd_pow p a).trans dv)
    change (m-1)%p^i = (p^i-1)%p^i at eq
    rw [eq, Nat.mod_eq_of_lt (by omega : p^i-1 < p^i)]
    have := Nat.mod_lt b pos
    omega
  have rel := prev (by omega : 0 < m) (pow_pos pr.pos e) dv
  have high := transfer (pow_dvd_pow p a) (by omega : p^e-1 < p^e) rel
  exact (Nat.mod_le ..).trans (by omega)

set_option maxHeartbeats 800000 in
theorem exact_at {n H k p e : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n)
    (pr : p.Prime) (big : H < p^e) (dv : p^e ∣ n-k) :
    (n-k).factorization p = (C n H).factorization p+(D H k).factorization p := by
  have equation := congrArg (fun t => Nat.factorization t p) (split kp ku hn)
  rw [Nat.factorization_mul (main_pos hn).ne' (scale_pos ku).ne',
    Nat.factorization_mul (by omega : n-k≠0) (side_pos hn ku).ne',
    F, Nat.factorization_mul (Nat.choose_pos (by omega : k-1 ≤ n-1)).ne'
      (Nat.choose_pos (by omega : H-k ≤ n-k-1)).ne', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, left_unit pr kp (by omega : k < n) (by omega : k ≤ p^e) dv,
    right_unit pr (by omega : H-k < n-k) (by omega : H-k < p^e) dv] at equation
  omega

theorem small_support {H k p : ℕ} (kp : 0 < k) (ku : k ≤ H) (pr : p.Prime) (dvd : p ∣ D H k) :
    p ≤ H := by
  have dividesFact : H.choose (k-1) ∣ H.factorial := by
    rw [←Nat.choose_mul_factorial_mul_factorial (by omega : k-1 ≤ H), mul_assoc]
    exact dvd_mul_right ..
  have mul : D H k ∣ H.factorial*(H-k+1) := Nat.mul_dvd_mul dividesFact (dvd_refl _)
  rcases pr.dvd_mul.mp (dvd.trans mul) with a|a
  · exact pr.dvd_factorial.mp a
  exact (Nat.le_of_dvd (by omega : 0 < H-k+1) a).trans (by omega)

open Finset ArithmeticFunction.sigma

def P (n H : ℕ) := (C n H).primeFactors ∪ (Nat.lcmUpto H).primeFactors
def high (H p : ℕ) := p^(Nat.log p H+1)

def small (n H k : ℕ) := (Nat.lcmUpto H+n%Nat.lcmUpto H-k).gcd (Nat.lcmUpto H)
def index (n H k p : ℕ) :=
  if n%high H p = k then (C n H).factorization p+(D H k).factorization p
  else (small n H k).factorization p
def cost (n H k : ℕ) := ∏p ∈ P n H, (index n H k p+1)

theorem low_part {n H k : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n) :
    small n H k = (n-k).gcd (Nat.lcmUpto H) := by
  have dk:k ∣ Nat.lcmUpto H := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨kp, ku⟩)
  have low := Nat.le_of_dvd (Nat.lcmUpto_pos H) dk
  have eq : Nat.lcmUpto H+n%Nat.lcmUpto H-k≡n-k [MOD Nat.lcmUpto H] := by
    apply Nat.ModEq.add_right_cancel' k
    rw [Nat.sub_add_cancel (by omega : k ≤ Nat.lcmUpto H+n%Nat.lcmUpto H), Nat.sub_add_cancel (by omega : k ≤ n)]
    simp [Nat.ModEq]
  exact eq.gcd_eq

theorem detect {n H k p : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n) (pr : p.Prime) :
    n%high H p = k ↔ high H p ∣ n-k := by
  rw [←Nat.modEq_iff_dvd' (by omega : k ≤ n)]
  change n%high H p = k ↔ k%high H p = n%high H p
  have highp : H < high H p :=
    (Nat.log_lt_iff_lt_pow pr.one_lt (by omega : H≠0)).mp (Nat.lt_succ_self _)
  rw [Nat.mod_eq_of_lt (ku.trans_lt highp)]
  exact eq_comm

theorem exponent {n H k p : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n) (pr : p.Prime) :
    index n H k p = (n-k).factorization p := by
  unfold index
  by_cases dv:high H p ∣ n-k
  · rw [if_pos ((detect kp ku hn pr).mpr dv)]
    have highp : H < p^(Nat.log p H+1) :=
      (Nat.log_lt_iff_lt_pow pr.one_lt (by omega : H≠0)).mp (Nat.lt_succ_self _)
    exact (exact_at kp ku hn pr highp dv).symm
  rw [if_neg (mt (detect kp ku hn pr).mp dv), low_part kp ku hn,
    Nat.factorization_gcd (by omega : n-k≠0) (Nat.lcmUpto_ne_zero H),
    Finsupp.inf_apply, Nat.factorization_lcmUpto H pr]
  change min _ _ = _
  apply min_eq_left
  unfold high at dv
  rw [pr.pow_dvd_iff_le_factorization (by omega : n-k≠0)] at dv
  omega

theorem supports {n H k : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n) :
    (n-k).primeFactors ⊆ P n H := by
  intro p pm
  obtain ⟨pr, div, _⟩ := Nat.mem_primeFactors.mp pm

  have use : n-k ∣ C n H*D H k := divides kp ku hn
  rcases pr.dvd_mul.mp (div.trans use) with a|a
  · exact mem_union_left _ (pr.mem_primeFactors a (main_pos hn).ne')
  · have pH := small_support kp ku pr a
    have pL:p ∣ Nat.lcmUpto H := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨pr.pos, pH⟩)
    exact mem_union_right _ (pr.mem_primeFactors pL (Nat.lcmUpto_ne_zero H))

set_option maxHeartbeats 800000 in
theorem exact_count {n H k : ℕ} (kp : 0 < k) (ku : k ≤ H) (hn : H < n) :
    cost n H k = σ 0 (n-k) := by
  unfold cost
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors (by omega : n-k≠0)]
  calc
    _ = ∏p ∈ P n H, ((n-k).factorization p+1) := by
      apply prod_congr rfl
      intro p pm
      have pr : p.Prime := (mem_union.mp pm).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
      rw [exponent kp ku hn pr]
    _ = _ := by
      symm
      apply prod_subset (supports kp ku hn)
      intro p pm no
      have pr : p.Prime := (mem_union.mp pm).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
      have nd : ¬p ∣ n-k := fun dv => no (pr.mem_primeFactors dv (by omega))
      rw [Nat.factorization_eq_zero_of_not_dvd nd, zero_add]

end BlockPrice647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R2.H1 := by
  intro U H j jp ju hu
  exact BlockPrice647.exact_count jp ju hu
