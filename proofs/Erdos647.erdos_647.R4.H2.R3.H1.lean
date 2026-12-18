import OMAReductions.R_Erdos647_erdos_647_R4_H2_R3
import Mathlib

/- A modulus supports the same binary correction for every input m
through X exactly when it contains all prime powers p^a ≤ X with a≥2.
For necessity test p², then the first missing power of p. -/
namespace CommonModulus647
open ArithmeticFunction.sigma Finset

private def small (X : ℕ) := (range (X.sqrt+1)).filter Nat.Prime
private def base (X : ℕ) := (small X).lcm (fun p => p ^ Nat.log p X)
private def Rule (X D : ℕ) := ∀ m : ℕ, 0 < m → m ≤ X →
  σ 0 m = (if m∣D then 1 else 2) * σ 0 (m.gcd D)

private theorem member {X p : ℕ} (pr : p.Prime) (le : p^2 ≤ X) : p ∈ small X :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by simpa [sq] using le))),pr⟩

private theorem no_small_factor {X D m p : ℕ} (mult : base X ∣ D)
    (mp : 0 < m) (le : m ≤ X) (pr : p.Prime) (hit : p ∣ m / m.gcd D) :
    X < p^2 := by
  by_contra! low
  have pd : p ^ Nat.log p X ∣ D := (show p ^ Nat.log p X ∣ base X from
    Finset.dvd_lcm (f:=fun r => r ^ Nat.log r X) (member pr low)).trans mult
  have full : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
  have he := (Nat.le_log_iff_pow_le pr.one_lt (mp.trans_le le).ne').mpr
    ((Nat.le_of_dvd mp full).trans le)
  have dg := Nat.dvd_gcd full ((pow_dvd_pow p he).trans pd)
  have product := Nat.mul_dvd_mul dg hit
  rw [←pow_succ,Nat.mul_div_cancel' (Nat.gcd_dvd_left m D)] at product
  exact Nat.pow_succ_factorization_not_dvd mp.ne' pr product

private theorem sufficient {X D : ℕ} (mult : base X ∣ D) : Rule X D := by
  intro m mp le
  by_cases dv : m∣D
  · rw [if_pos dv,Nat.gcd_eq_left_iff_dvd.mpr dv,one_mul]
  rw [if_neg dv]
  let a := m.gcd D
  let u := m/a
  have ap : 0 < a := Nat.gcd_pos_of_pos_left _ mp
  have eq : a*u=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ne : u≠1 := by
    intro one
    rw [one,mul_one] at eq
    exact dv (eq ▸ (show a∣D from Nat.gcd_dvd_right ..))
  have up : 0 < u := Nat.pos_of_mul_pos_left (eq ▸ mp)
  have ul : u ≤ X := (Nat.le_of_dvd mp (show u∣m from ⟨a,eq.symm.trans (mul_comm ..)⟩)).trans le
  have prime : u.Prime := by
    by_contra comp
    have big := no_small_factor mult mp le (Nat.minFac_prime ne) (Nat.minFac_dvd u)
    exact big.not_ge ((Nat.minFac_sq_le_self up comp).trans ul)
  have cop : u.Coprime a := by
    apply prime.coprime_iff_not_dvd.mpr
    intro ua
    have div : u^2∣m := by rw [sq,←eq]; exact Nat.mul_dvd_mul_right ua _
    exact (no_small_factor mult mp le prime (dvd_refl u)).not_ge ((Nat.le_of_dvd mp div).trans le)
  have val : σ 0 u=2 := by simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) prime
  change σ 0 m=2*σ 0 a
  calc
    _ = σ 0 (a*u) := congrArg (σ 0) eq.symm
    _ = _ := by rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop.symm,val,mul_comm]

private theorem necessary {X D : ℕ} (xp : 0 < X) (rule : Rule X D) : base X ∣ D := by
  by_cases dz : D=0
  · rw [dz]; exact dvd_zero _
  apply Finset.lcm_dvd
  intro p pm
  obtain ⟨bound,pr⟩ := mem_filter.mp pm
  have le : p^2 ≤ X := by
    rw [sq]
    exact Nat.le_sqrt.mp (Nat.le_of_lt_succ (mem_range.mp bound))
  have pd : p∣D := by
    by_contra miss
    have cop := (pr.coprime_iff_not_dvd.mpr miss).pow_left 2
    have hit := rule (p^2) (pow_pos pr.pos _) le
    rw [if_neg (fun dvd => miss ((dvd_pow_self _ (by decide : 2≠0)).trans dvd)),cop,
      ArithmeticFunction.sigma_zero_apply_prime_pow pr] at hit
    simp at hit
  let a := D.factorization p
  have pos : 0 < a := pr.factorization_pos_of_dvd dz pd
  by_contra no
  have low : a < Nat.log p X := lt_of_not_ge (fun ge =>
    no ((pow_dvd_pow p ge).trans (Nat.ordProj_dvd D p)))
  have fit : p^(a+1) ≤ X := (Nat.pow_le_pow_right pr.pos low).trans (Nat.pow_log_le_self _ xp.ne')
  have hit := rule _ (pow_pos pr.pos _) fit
  have gd : (p^(a+1)).gcd D = p^a := by
    have cop := Nat.coprime_ordCompl pr dz
    have decomp : p^a * ordCompl[p] D = D := Nat.ordProj_mul_ordCompl_eq_self D p
    calc
      _ = (p*p^a).gcd (ordCompl[p] D*p^a) := by rw [pow_succ',mul_comm (ordCompl[p] D),decomp]
      _ = _ := by rw [Nat.gcd_mul_right,cop,one_mul]
  rw [if_neg (Nat.pow_succ_factorization_not_dvd dz pr),gd,
      ArithmeticFunction.sigma_zero_apply_prime_pow pr,
      ArithmeticFunction.sigma_zero_apply_prime_pow pr] at hit
  omega

end CommonModulus647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R4_H2_R3.H1 := by
  intro X D xp
  exact ⟨CommonModulus647.sufficient,CommonModulus647.necessary xp⟩
