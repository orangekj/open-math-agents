import OMAReductions.R_Erdos647_erdos_647_R2_H3_R1

/- A binomial coefficient bounds the product of divisor counts on an
entire consecutive block. A failed comparison at k costs at least k+3.
Each other offset j in the block costs at least twice the divisor count
of gcd(j,720720), provided the indicated height condition holds.
Thus one aggregate bound can discharge more than one position.

The other hypotheses of H2 are those of the parent by @KoaOkano.
The elementary doubling argument below is from @KoaOkano's
Erdos647Obstructions.doubleDivisors. -/
namespace OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R3
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ N w : ℕ, w ≤ N → (∏ i ∈ range w, σ 0 (N-i)) ≤
    σ 0 (N.choose w) * (∏ i ∈ range w, σ 0 (w-i))

def H2 : Prop :=
  ∃ t : ℕ, 0 < t ∧
    (∀ k ∈ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24} : Finset ℕ),
      Nat.Prime ((720720 / k) * t - 1)) ∧
    ∀ k : ℕ, 0 < k → k ≤ 720720*t →
      k ∉ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24} : Finset ℕ) →
      (k+3)^8 ≤ 45197^8*(720720*t-k) →
      (∀ A B C u : ℕ, A*B = 780296143507862696557498656000 → C ∣ 720720 →
        C*u = 720720*t-k → A.Coprime B → A.Coprime u → C.Coprime B → C.Coprime u →
        (k+3)^6 * (C*B) ≤ (σ 0 (C*B))^6 * (720720*t-k)) →
      (∀ a w i : ℕ, 0 < a → 2 ≤ w → i < w → k = a+i → a+w+720720^2 ≤ 720720*t →
        (k+3) * (∏ j ∈ (range w).erase i, 2 * σ 0 ((a+j).gcd 720720)) ≤
          σ 0 ((720720*t-a).choose w) * (∏ j ∈ range w, σ 0 (w-j))) →
      σ 0 (720720*t-k) ≤ k+2

theorem doubleDivisors {d u : ℕ} (positive : 0 < d) (sep : d < u) :
    2 * (σ 0 d) ≤ σ 0 (d*u) := by
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
  let D := d.divisors
  let E := D.image (fun i => u*i)
  have pu : 0 < u := by omega
  have nonzero : d*u ≠ 0 := (Nat.mul_pos positive pu).ne'
  have small {i : ℕ} (hi : i ∈ D) : i ≤ d := Nat.le_of_dvd positive (Nat.dvd_of_mem_divisors hi)
  have disj : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    have posv := Nat.pos_of_mem_divisors hv
    have hu : u ≤ u*v := by simpa using Nat.mul_le_mul_left u (show 1 ≤ v by omega)
    have hs := small hi
    omega
  have inside : D ∪ E ⊆ (d*u).divisors := by
    intro i hi
    refine Nat.mem_divisors.mpr ⟨?_, nonzero⟩
    rcases Finset.mem_union.mp hi with h | h
    · exact (Nat.dvd_of_mem_divisors h).trans (dvd_mul_right d u)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      simpa only [mul_comm d u] using Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors hv)
  have same : E.card = D.card := Finset.card_image_of_injective D (fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left pu h)
  have h := Finset.card_le_card inside
  rw [Finset.card_union_of_disjoint disj, same] at h
  simpa [D, two_mul] using h

theorem other {n j : ℕ} (lat : 720720 ∣ n) (room : j + 720720^2 < n) :
    2 * σ 0 (j.gcd 720720) ≤ σ 0 (n-j) := by
  let d := j.gcd 720720
  have dp : 0 < d := Nat.gcd_pos_of_pos_right j (by decide)
  have bound := Nat.le_of_dvd (by decide : 0 < 720720) (Nat.gcd_dvd_right j _)
  have lim : d*d ≤ 720720*720720 := Nat.mul_le_mul bound bound
  have div : d ∣ n-j := Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans lat) (Nat.gcd_dvd_left ..)
  obtain ⟨u, form⟩ := div
  rw [form]
  apply doubleDivisors dp
  by_contra! small
  have := Nat.mul_le_mul_left d small
  omega

theorem charge (upper : H1) {n k : ℕ} (lat : 720720 ∣ n) (bad : k+2 < σ 0 (n-k))
    (a w i : ℕ) (_ : 0 < a) (_ : 2 ≤ w) (inside : i < w) (at_i : k = a+i)
    (room : a+w+720720^2 ≤ n) :
    (k+3) * (∏ j ∈ (range w).erase i, 2 * σ 0 ((a+j).gcd 720720)) ≤
      σ 0 ((n-a).choose w) * (∏ j ∈ range w, σ 0 (w-j)) := by
  apply le_trans _ (upper (n-a) w (by omega))
  rw [← Finset.mul_prod_erase (range w) (fun j => σ 0 (n-a-j)) (mem_range.mpr inside)]
  apply Nat.mul_le_mul
  · rw [Nat.sub_sub, ← at_i]
    exact bad
  · apply Finset.prod_le_prod'
    intro j jm
    have := mem_range.mp (mem_erase.mp jm).2
    rw [Nat.sub_sub]
    exact other lat (by omega)

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R2_H3_R1.H2 := by
  rintro upper ⟨t, tp, primes, test⟩
  refine ⟨t, tp, primes, ?_⟩
  intro k kp ku outside cut restricted
  by_contra! bad
  exact bad.not_ge (test k kp ku outside cut restricted (charge upper (dvd_mul_right ..) bad))

end OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R3
