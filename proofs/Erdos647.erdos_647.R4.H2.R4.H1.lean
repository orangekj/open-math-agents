import OMAReductions.R_Erdos647_erdos_647_R4_H2_R4
import Mathlib

/- Replace the least prime divisor by the least allowed prime, keeping
its entire exponent. The remaining primes are strictly larger, and
the divisor budget is divided by exactly the contribution of this
exponent. Every choice in the recursion gives an actual integer
exceeding the budget, so the minimum is attained. -/
namespace RoughLimit647
open OMA.R_Erdos647_erdos_647_R4_H2_R4 Finset ArithmeticFunction.sigma
noncomputable section

def firstPrime (b : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes b)

def choices (p K : ℕ) (nextCost : ℕ → ℕ → ℕ) : Finset ℕ :=
  insert (p^K) ((Icc 1 K).image (fun j => p^j * nextCost (p+1) (K/(j+1))))

def limit : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun _ nextCost b K =>
    (choices (firstPrime b) K nextCost).min' ⟨(firstPrime b)^K,mem_insert_self ..⟩)

def Bad (b K r : ℕ) : Prop :=
  0 < r ∧ (∀ p : ℕ, p.Prime → p∣r → b ≤ p) ∧ K < r.divisors.card

theorem prime_spec (b : ℕ) :
    b ≤ firstPrime b ∧ (firstPrime b).Prime ∧
    ∀ q : ℕ, b ≤ q → q.Prime → firstPrime b ≤ q := by
  have h := Nat.find_spec (Nat.exists_infinite_primes b)
  exact ⟨h.1,h.2,fun _ lo pr => Nat.find_min' (Nat.exists_infinite_primes b) ⟨lo,pr⟩⟩

theorem exact_product {p u : ℕ} (pp : p.Prime) (cop : p.Coprime u) (j : ℕ) :
    (p^j*u).divisors.card = (j+1)*u.divisors.card := by
  rw [Nat.Coprime.card_divisors_mul (cop.pow_left j),
    ←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow pp]

theorem power_bad {p b : ℕ} (pp : p.Prime) (lo : b ≤ p) (K : ℕ) : Bad b K (p^K) := by
  refine ⟨pow_pos pp.pos _,fun q qr dv => ?_,?_⟩
  · rw [(Nat.prime_dvd_prime_iff_eq qr pp).mp (qr.dvd_of_dvd_pow dv)]
    exact lo
  · rw [←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow pp]
    omega

theorem insert_bad {p b j K u : ℕ} (pp : p.Prime) (lo : b ≤ p)
    (small : Bad (p+1) (K/(j+1)) u) : Bad b K (p^j*u) := by
  obtain ⟨up,rough,large⟩ := small
  have cp := pp.coprime_iff_not_dvd.mpr (fun d => (Nat.not_succ_le_self p) (rough p pp d))
  refine ⟨Nat.mul_pos (pow_pos pp.pos _) up,fun q qr dv => ?_,?_⟩
  · rcases qr.dvd_mul.mp dv with a|c
    · rw [(Nat.prime_dvd_prime_iff_eq qr pp).mp (qr.dvd_of_dvd_pow a)]
      exact lo
    exact lo.trans ((Nat.le_succ _).trans (rough q qr c))
  · rw [exact_product pp cp,mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < j+1)).mp large

theorem split {r b K : ℕ} (kp : 0 < K) (h : Bad b K r) :
    ∃ q j u : ℕ, q.Prime ∧ b ≤ q ∧ 0 < j ∧ r=q^j*u ∧ Bad (q+1) (K/(j+1)) u := by
  obtain ⟨rp,rough,large⟩ := h
  have nr : r≠1 := by rintro rfl;simp at large;omega
  let q := r.minFac
  have pr : q.Prime := Nat.minFac_prime nr
  have qr : q∣r := Nat.minFac_dvd _
  obtain ⟨j,u,no,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd rp.ne' q pr.ne_one
  have jp : 0 < j := by
    by_contra! zj
    rw [eq,show j=0 by omega,pow_zero,one_mul] at qr
    exact no qr
  have up : 0 < u := by by_contra! zu;rw [eq,show u=0 by omega,mul_zero] at rp;omega
  refine ⟨q,j,u,pr,rough q pr qr,jp,eq,up,fun p pp dv => ?_,?_⟩
  · have pd : p∣r := by rw [eq];exact dvd_mul_of_dvd_right dv _
    have le : q ≤ p := Nat.minFac_le_of_dvd pp.two_le pd
    exact lt_of_le_of_ne le (fun id => no (id.symm ▸ dv))
  · rw [eq,exact_product pr (pr.coprime_iff_not_dvd.mpr no),mul_comm] at large
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < j+1)).mpr large

theorem optimal (d b K : ℕ) (bp : 2 ≤ b) (le : K ≤ d) :
    IsLeast {r | Bad b K r} (limit d b K) := by
  induction d generalizing b K with
  | zero =>
    have z : K=0 := by omega
    subst K
    change IsLeast {r | Bad b 0 r} 1
    refine ⟨⟨by decide,fun p pp dv => False.elim (pp.not_dvd_one dv),by decide⟩,
      fun r hr => hr.1⟩
  | succ d ih =>
    let p := firstPrime b
    obtain ⟨lo,pr,smallest⟩ := prime_spec b
    let S := choices p K (limit d)
    have mem : p^K∈S := mem_insert_self ..
    have ne : S.Nonempty := ⟨_,mem⟩
    have step {j : ℕ} (lj : 0 < j) (uj : j ≤ K) :
        IsLeast {r | Bad (p+1) (K/(j+1)) r} (limit d (p+1) (K/(j+1))) := by
      have kp : 0 < K := lj.trans_le uj
      have lt := Nat.div_lt_self kp (by omega : 1 < j+1)
      exact ih _ _ (by unfold p;omega) (by omega)
    change IsLeast {r | Bad b K r} (S.min' ne)
    constructor
    · have all (v : ℕ) (vm : v∈S) : Bad b K v := by
        rcases mem_insert.mp vm with eq|rest
        · rw [eq]; exact power_bad pr lo K
        obtain ⟨j,jm,rfl⟩ := mem_image.mp rest
        obtain ⟨lj,uj⟩ := mem_Icc.mp jm
        exact insert_bad pr lo (step lj uj).1
      exact all _ (min'_mem S ne)
    · intro r hr
      have base : S.min' ne ≤ p^K := min'_le _ _ mem
      by_cases z : K=0
      · rw [z,pow_zero] at base
        exact base.trans hr.1
      obtain ⟨q,j,u,qp,bq,jp,eq,tail⟩ := split (by omega : 0 < K) hr
      have pq : p ≤ q := smallest q bq qp
      rw [eq]
      by_cases too : K < j
      · exact base.trans (((Nat.pow_le_pow_left pq K).trans (Nat.pow_le_pow_right qp.pos too.le)).trans
          (Nat.le_mul_of_pos_right _ tail.1))
      have small : Bad (p+1) (K/(j+1)) u := ⟨tail.1,
        fun t tp dv => (Nat.succ_le_succ pq).trans (tail.2.1 t tp dv),tail.2.2⟩
      have upper := (step jp (by omega)).2 small
      have inSet : p^j*limit d (p+1) (K/(j+1))∈S :=
        mem_insert_of_mem (mem_image.mpr ⟨j,mem_Icc.mpr ⟨jp,by omega⟩,rfl⟩)
      exact (min'_le _ _ inSet).trans (Nat.mul_le_mul (Nat.pow_le_pow_left pq _) upper)

end
end RoughLimit647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R4_H2_R4.H1 :=
  fun b K d bp le => RoughLimit647.optimal d b K bp le
