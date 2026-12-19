import OMAReductions.R_Erdos647_erdos_647_R4
import Mathlib

/- For cofactor r with least prime at least b, compute the smallest
possible r with more than K divisors. At p the first prime at least b,
try p alone to exponent K, or take a positive exponent j and reduce
the remaining divisor budget by the factor j+1. The prime cutoff moves
past p. Depth K suffices. The same cutoff and thresholds work across
an entire window. Only the small-prime part is counted directly. -/
namespace OMA.R_Erdos647_erdos_647_R4_H2_R4
open Finset ArithmeticFunction.sigma
noncomputable section

def H1 : Prop :=
  let limit := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 1) (fun _ nextCost b K =>
      let p := Nat.find (Nat.exists_infinite_primes b)
      let A := insert (p^K) ((Icc 1 K).image (fun j => p^j * nextCost (p+1) (K/(j+1))))
      A.min' ⟨p^K, mem_insert_self ..⟩)
  ∀ b K d : ℕ, 2 ≤ b → K ≤ d →
    IsLeast {r : ℕ | 0 < r ∧ (∀ p : ℕ, p.Prime → p∣r → b ≤ p) ∧ K < r.divisors.card}
      (limit d b K)

def H2 : Prop :=
  let limit := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 1) (fun _ nextCost b K =>
      let p := Nat.find (Nat.exists_infinite_primes b)
      let A := insert (p^K) ((Icc 1 K).image (fun j => p^j * nextCost (p+1) (K/(j+1))))
      A.min' ⟨p^K, mem_insert_self ..⟩)
  ∃ n B b : ℕ, 24 < n ∧ n < 2^B ∧ 2 ≤ b ∧
    ∀ k : ℕ, 0 < k → k < n → (k+3)^6 ≤ 139^6*(n-k) →
      let m := n-k
      let s := m.gcd ((b-1).factorial^B)
      let K := (k+2)/s.divisors.card
      m/s < limit K b K

theorem parts {m b B : ℕ} (mp : 0 < m) (cap : m < 2^B) :
    let s := m.gcd ((b-1).factorial^B)
    s.Coprime (m/s) ∧ ∀ p : ℕ, p.Prime → p∣m/s → b ≤ p := by
  let D := (b-1).factorial^B
  let s := m.gcd D
  have sp : 0 < s := Nat.gcd_pos_of_pos_left D mp
  have sd : s∣D := Nat.gcd_dvd_right ..
  have sm : s∣m := Nat.gcd_dvd_left ..
  have cp : (m/s).Coprime (D/s) := Nat.coprime_div_gcd_div_gcd sp
  have rough (p : ℕ) (pr : p.Prime) (dv : p∣m/s) : b ≤ p := by
    by_contra! lo
    have a : p^B ∣ D := pow_dvd_pow_of_dvd (Nat.dvd_factorial pr.pos (by omega : p ≤ b-1)) B
    have hit : p^B ∣ s :=
      ((cp.coprime_dvd_left dv).pow_left B).dvd_mul_right.mp
        (show p^B ∣ s*(D/s) by rwa [Nat.mul_div_cancel' sd])
    exact cap.not_ge ((Nat.pow_le_pow_left pr.two_le B).trans (Nat.le_of_dvd mp (hit.trans sm)))
  refine ⟨Nat.coprime_of_dvd ?_,rough⟩
  intro p pr ps pu
  have low := rough p pr pu
  have upper := pr.dvd_factorial.mp (pr.dvd_of_dvd_pow (ps.trans sd))
  have := pr.two_le
  omega

theorem count {m b B k v : ℕ} (mp : 0 < m) (cap : m < 2^B) (bp : 2 ≤ b)
    (test : let s := m.gcd ((b-1).factorial^B)
            m/s < v)
    (best : IsLeast {r : ℕ | 0 < r ∧ (∀ p : ℕ, p.Prime → p∣r → b ≤ p) ∧
      (k+2)/(m.gcd ((b-1).factorial^B)).divisors.card < r.divisors.card} v) : m.divisors.card ≤ k+2 := by
  let s := m.gcd ((b-1).factorial^B)
  let K := (k+2)/s.divisors.card
  have sp : 0 < s := Nat.gcd_pos_of_pos_left _ mp
  have sm : s∣m := Nat.gcd_dvd_left ..
  have rp : 0 < m/s := Nat.div_pos (Nat.le_of_dvd mp sm) sp
  obtain ⟨cp,rough⟩ := parts (b:=b) mp cap
  have small : (m/s).divisors.card ≤ K := by
    by_contra! large
    exact test.not_ge (best.2 ⟨rp,rough,large⟩)
  calc
    m.divisors.card = (s*(m/s)).divisors.card := by rw [Nat.mul_div_cancel' sm]
    _ = s.divisors.card * (m/s).divisors.card := Nat.Coprime.card_divisors_mul cp
    _ ≤ s.divisors.card * K := Nat.mul_le_mul_left _ small
    _ ≤ k+2 := Nat.mul_div_le ..

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R4.H2 := by
  rintro rule ⟨n,B,b,big,cap,bp,test⟩
  refine ⟨n,big,fun k kp kn cut => ?_⟩
  let m := n-k
  have mp : 0 < m := Nat.sub_pos_of_lt kn
  have small : m < 2^B := (Nat.sub_le n k).trans_lt cap
  have ok := count (k:=k) mp small bp (test k kp kn cut) (rule b _ _ bp le_rfl)
  refine ⟨m.primeFactors,m.factorization,1,2,0,
    fun _ hp => Nat.prime_of_mem_primeFactors hp,?_,by simp,by decide,by simp,by decide,?_⟩
  · rw [mul_one]
    exact (Nat.prod_primeFactors_pow_factorization mp.ne').symm
  · rwa [pow_zero,mul_one,←Nat.card_divisors mp.ne']

theorem exactWindow (rule : H1) : H2 ↔
    ∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (k+3)^6 ≤ 139^6*(n-k) → (n-k).divisors.card ≤ k+2 := by
  constructor
  · rintro ⟨n,B,b,big,cap,bp,test⟩
    refine ⟨n,big,fun k kp kn cut => ?_⟩
    exact count (k:=k) (Nat.sub_pos_of_lt kn) ((Nat.sub_le n k).trans_lt cap) bp
      (test k kp kn cut) (rule b _ _ bp le_rfl)
  rintro ⟨n,big,ok⟩
  refine ⟨n,n,n,big,n.lt_two_pow_self,by omega,fun k kp kn cut => ?_⟩
  have mp := Nat.sub_pos_of_lt kn
  have dv : n-k∣(n-1).factorial^n := (Nat.dvd_factorial mp (by omega : n-k ≤ n-1)).trans
    (dvd_pow_self _ (by omega))
  have card : 0 < (n-k).divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr mp.ne'⟩
  have low : 1 ≤ (k+2)/(n-k).divisors.card := (Nat.le_div_iff_mul_le card).mpr (by
    simpa using ok k kp kn cut)
  have gt {K v : ℕ} (le : 1 ≤ K) (best : IsLeast {r : ℕ | 0 < r ∧
      (∀ p : ℕ, p.Prime → p∣r → n ≤ p) ∧ K < r.divisors.card} v) : 1 < v := by
    have pos : 0 < v := best.1.1
    by_contra! bad
    have u : K < v.divisors.card := best.1.2.2
    rw [show v=1 by omega] at u
    simp at u
    omega
  dsimp only
  rw [Nat.gcd_eq_left dv,Nat.div_self mp]
  exact gt low (rule n _ _ (by omega) le_rfl)

end
end OMA.R_Erdos647_erdos_647_R4_H2_R4
