import OMAReductions.R_Erdos647_erdos_647_R4
import Mathlib

/-! A common modulus for a full divisor sieve. For the entire interval
1 ≤ m ≤ X, start with the highest powers up to X of primes p ≤ √X.
Their lcm D is the least modulus for which the count on gcd(m,D)
needs just a factor of two when m does not divide D.

The second hypothesis uses only hits of the progressions k ≡ n modulo
these prime powers and a bit indicating whether the small part is
complete. The modulus need not be formed to evaluate the bit: one
can multiply the highest powers hit at each shift and compare to n−k. -/
namespace OMA.R_Erdos647_erdos_647_R4_H2_R3
open ArithmeticFunction.sigma Finset

def H1 : Prop :=
  ∀ X D : ℕ, 0 < X →
    let P := (range (X.sqrt+1)).filter Nat.Prime
    (P.lcm (fun p => p ^ Nat.log p X) ∣ D ↔
      ∀ m : ℕ, 0 < m → m ≤ X → σ 0 m = (if m∣D then 1 else 2) * σ 0 (m.gcd D))

def H2 : Prop :=
  ∃ n : ℕ, 24 < n ∧
    let X := n-1
    let P := (range (X.sqrt+1)).filter Nat.Prime
    let D := P.lcm (fun p => p ^ Nat.log p X)
    ∀ k : ℕ, 0 < k → k < n → (k+3)^6 ≤ 139^6*(n-k) →
      (if n-k∣D then 1 else 2) *
        (∏ p ∈ P, (((Ico 1 (Nat.log p X+1)).filter (fun i => p^i∣n-k)).card + 1)) ≤ k+2

theorem price (X m : ℕ) (pos : 0 < m) (le : m ≤ X) :
    let P := (range (X.sqrt+1)).filter Nat.Prime
    let D := P.lcm (fun p => p ^ Nat.log p X)
    σ 0 (m.gcd D) =
      ∏ p ∈ P, (((Ico 1 (Nat.log p X+1)).filter (fun i => p^i∣m)).card + 1) := by
  let P := (range (X.sqrt+1)).filter Nat.Prime
  let D := P.lcm (fun p => p ^ Nat.log p X)
  let g := m.gcd D
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
  have gl : g ≤ X := (Nat.le_of_dvd pos (Nat.gcd_dvd_left ..)).trans le
  have sub : g.primeFactors ⊆ P := by
    intro q qm
    have qr := Nat.prime_of_mem_primeFactors qm
    have dv : q ∣ D := (Nat.dvd_of_mem_primeFactors qm).trans (Nat.gcd_dvd_right ..)
    have big : D ∣ ∏ p ∈ P, p ^ Nat.log p X := Finset.lcm_dvd (fun p pm => dvd_prod_of_mem _ pm)
    obtain ⟨p,pm,hit⟩ := (qr.prime.dvd_finsetProd_iff _).mp (dv.trans big)
    have same := (Nat.prime_dvd_prime_iff_eq qr (mem_filter.mp pm).2).mp (qr.dvd_of_dvd_pow hit)
    exact same.symm ▸ pm
  have cnt : σ 0 g = ∏ p ∈ P, (g.factorization p + 1) := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors gp.ne']
    apply prod_subset sub
    intro p _ pm
    have miss : g.factorization p = 0 := Finsupp.notMem_support_iff.mp pm
    simp [miss]
  apply cnt.trans
  apply prod_congr rfl
  intro p pm
  have pr := (mem_filter.mp pm).2
  have size := gl.trans_lt (Nat.lt_pow_succ_log_self pr.one_lt X)
  rw [Nat.factorization_eq_card_pow_dvd_of_lt pr gp size]
  congr 2
  ext i
  simp only [mem_filter,mem_Ico]
  constructor
  · exact fun h => ⟨h.1,h.2.trans (Nat.gcd_dvd_left ..)⟩
  · rintro ⟨⟨lo,hi⟩,div⟩
    have pd : p ^ Nat.log p X ∣ D := Finset.dvd_lcm (f:=fun r => r ^ Nat.log r X) pm
    exact ⟨⟨lo,hi⟩,Nat.dvd_gcd div ((pow_dvd_pow _ (Nat.le_of_lt_succ hi)).trans pd)⟩

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R4.H2 := by
  rintro rule ⟨n,hn,checks⟩
  refine ⟨n,hn,?_⟩
  intro k kp kn cut
  let m := n-k
  let X := n-1
  let D := ((range (X.sqrt+1)).filter Nat.Prime).lcm (fun p => p ^ Nat.log p X)
  have mp : 0 < m := Nat.sub_pos_of_lt kn
  have ml : m ≤ X := Nat.sub_le_sub_left kp n
  have hit := ((rule X D (mp.trans_le ml)).mp (dvd_refl D)) m mp ml
  have count : σ 0 m ≤ k+2 := by
    rw [hit,price X m mp ml]
    exact checks k kp kn cut
  refine ⟨m.primeFactors,m.factorization,1,2,0,fun _ h => Nat.prime_of_mem_primeFactors h,
    ?_,by simp,by decide,by simp,by decide,?_⟩
  · rw [mul_one]; exact (Nat.prod_primeFactors_pow_factorization mp.ne').symm
  · rwa [pow_zero,mul_one,←Nat.card_divisors mp.ne',←ArithmeticFunction.sigma_zero_apply]

theorem exactWindow (rule : H1) : H2 ↔
    ∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (k+3)^6 ≤ 139^6*(n-k) → σ 0 (n-k) ≤ k+2 := by
  constructor
  · rintro ⟨n,hn,checks⟩
    refine ⟨n,hn,fun k kp kn cut => ?_⟩
    let X := n-1
    let D := ((range (X.sqrt+1)).filter Nat.Prime).lcm (fun p => p ^ Nat.log p X)
    have mp := Nat.sub_pos_of_lt kn
    have ml : n-k ≤ X := Nat.sub_le_sub_left kp n
    rw [((rule X D (mp.trans_le ml)).mp (dvd_refl D)) (n-k) mp ml,price X (n-k) mp ml]
    exact checks k kp kn cut
  · rintro ⟨n,hn,window⟩
    refine ⟨n,hn,fun k kp kn cut => ?_⟩
    let X := n-1
    let D := ((range (X.sqrt+1)).filter Nat.Prime).lcm (fun p => p ^ Nat.log p X)
    have mp := Nat.sub_pos_of_lt kn
    have ml : n-k ≤ X := Nat.sub_le_sub_left kp n
    have bound := window k kp kn cut
    rw [((rule X D (mp.trans_le ml)).mp (dvd_refl D)) (n-k) mp ml,price X (n-k) mp ml] at bound
    exact bound
end OMA.R_Erdos647_erdos_647_R4_H2_R3
