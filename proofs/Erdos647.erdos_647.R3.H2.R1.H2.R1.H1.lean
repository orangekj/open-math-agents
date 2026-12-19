import OMAReductions.R_Erdos647_erdos_647_R3_H2_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/- Failure at k always gives at least k+3 divisors. The bound
τ(k) ≤ 2√k from @ordinarybob's parent reduction leaves just eleven k
at which this alone might not reach 4τ(k).

Each row (k, d, l) certifies that n-k = dq with d and q coprime. For l>1,
the residue modulo l rules out squares q, so τ(q) is even. For l = 1
the proof only needs the factor τ(d). In both cases the entire
forbidden integer interval is checked.

For necessity use primes in an arithmetic progression. Missing 16
gives n = 8+32q with exactly 12 divisors at shift 8. Missing 9 gives
n = 3+9q with exactly 6 divisors at shift 3. These are counterexamples
to the stronger local bound at other moduli, not solutions of 647. -/
namespace FourTimes647
open Finset ArithmeticFunction.sigma

theorem parity {m : ℕ} (mp : 0 < m) (no : ∀a : ℕ, m≠a^2) : 2 ∣ σ 0 m := by
  by_contra bad
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors mp.ne'] at bad
  apply no (∏p ∈ m.primeFactors, p^(m.factorization p/2))
  rw [←prod_pow]
  apply (Nat.prod_primeFactors_pow_factorization mp.ne').trans
  apply prod_congr rfl
  intro p pm
  have h : ¬2 ∣ m.factorization p+1 := by
    intro div
    exact bad (div.trans (dvd_prod_of_mem (fun q => m.factorization q+1) pm))
  rw [←pow_mul, show m.factorization p/2*2 = m.factorization p by omega]

abbrev Row := ℕ×ℕ×ℕ
def rows : List Row := [(2, 2, 6), (3, 3, 9), (4, 4, 12), (6, 6, 18), (8, 8, 24), (10, 2, 8),
    (12, 12, 36), (16, 1, 3), (18, 2, 8), (20, 4, 16), (24, 24, 72)]

private theorem table : (List.range 64).all
    (fun k => decide (k+3 < 4*σ 0 k → k ∈ rows.map Prod.fst)) = true := by decide +kernel

theorem only {k : ℕ} (kp : 0 < k) (low : k+3 < 4*σ 0 k) : k ∈ rows.map Prod.fst := by
  have cap : σ 0 k ≤ 2*k.sqrt := by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact OMA.R_Erdos647_erdos_647_R3_H2_R1.divisor_count_le_twice_sqrt k
  have sq := Nat.sqrt_le k
  have bound : k < 64 := by
    by_contra! high
    have large:8 ≤ k.sqrt := by omega
    nlinarith
  exact of_decide_eq_true (List.all_eq_true.mp table k (List.mem_range.mpr bound)) low

def Pays (n : ℕ) := ∀ k : ℕ, 0 < k → k < n → k+2 < σ 0 (n-k) → 4*σ 0 k ≤ σ 0 (n-k)
def Market (M : ℕ) := ∀ n : ℕ, 24 < n → M ∣ n → Pays n


def special : List Row := [(2, 2, 6), (3, 3, 9), (4, 4, 12), (6, 6, 18), (8, 16, 64), (10, 2, 8),
  (12, 12, 36), (16, 1, 3), (18, 2, 8), (20, 4, 1), (24, 96, 1)]

def ok (Q r : ℕ) (z : Row) :=
  let (k, d, l) := z
  decide (k ≤ r ∧ 0 < d ∧ d ∣ Q ∧ d ∣ r-k ∧ 0 < l ∧ l ∣ Q ∧
    (∀p : Fin (d+1), p.val.Prime → p.val ∣ d → d*p.val ∣ Q ∧ ¬d*p.val ∣ r-k) ∧
    (l = 1 ∨ ∀i : Fin l, (d*i.val^2+k)%l≠r%l) ∧
    (∀v : Fin (4*σ 0 k), k+2 < v.val → ¬((if l = 1 then 1 else 2)*σ 0 d) ∣ v.val))

set_option maxHeartbeats 3500000 in
theorem basic : rows.all (ok 144 144) = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem mixed : special.all (ok 576 504) = true := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem transfer {n k d l Q r : ℕ} (same : n≡r [MOD Q]) (kn : k < n)
    (good : ok Q r (k, d, l) = true) (excess : k+2 < σ 0 (n-k)) : 4*σ 0 k ≤ σ 0 (n-k) := by
  obtain ⟨kr, dp, dm, dk, lp, lm, cop, ns, deny⟩ := of_decide_eq_true good
  change k ≤ r at kr
  have eq0 : n-k ≡ r-k [MOD Q] := by
    apply Nat.ModEq.add_right_cancel' k
    rwa [Nat.sub_add_cancel kn.le, Nat.sub_add_cancel kr]
  have dv:d ∣ n-k := (eq0.dvd_iff dm).mpr dk
  obtain ⟨q, eq⟩ := dv
  have np:n = d*q+k := by omega
  have qp : 0 < q := Nat.pos_of_mul_pos_left (by omega : 0 < d*q)
  have rel : d.Coprime q := by
    apply Nat.coprime_of_dvd
    intro p pr pd pq
    have le := Nat.le_of_dvd dp pd
    obtain ⟨forced, forbid⟩ := cop ⟨p, Nat.lt_succ_of_le le⟩ pr pd
    exact forbid ((eq0.dvd_iff forced).mp (by rw [eq];exact Nat.mul_dvd_mul_left _ pq))
  have factor : (if l = 1 then 1 else 2) ∣ σ 0 q := by
    split
    · exact one_dvd _
    · rename_i notOne
      obtain test := ns.resolve_left notOne
      apply parity qp
      intro a ha
      have res : d*(a%l)^2+k ≡ r [MOD l] := by
        have h := ((Nat.mod_modEq a l).pow 2).mul_left d
        have e := h.add_right k
        rw [←ha, ←np] at e
        exact e.trans (same.of_dvd lm)
      exact test ⟨_, Nat.mod_lt a lp⟩ res
  have div : ((if l = 1 then 1 else 2)*σ 0 d) ∣ σ 0 (n-k) := by
    rw [eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime rel, mul_comm (σ 0 d)]
    exact Nat.mul_dvd_mul factor (dvd_refl _)
  by_contra! low
  exact deny ⟨_, low⟩ excess div

theorem on_rows {Q r n : ℕ} (S : List Row) (ids : S.map Prod.fst = rows.map Prod.fst)
    (good : S.all (ok Q r) = true) (eq : n≡r [MOD Q]) : Pays n := by
  intro k kp kn bad
  by_contra! low
  have km := only kp (by omega)
  rw [←ids] at km
  obtain ⟨⟨a, d, l⟩, mem, ident⟩ := List.mem_map.mp km
  change a = k at ident
  subst a
  exact low.not_ge (transfer eq kn (List.all_eq_true.mp good _ mem) bad)

set_option maxHeartbeats 3500000 in
theorem enough {n : ℕ} (lat : 144 ∣ n ∨ n%576 = 504) : Pays n := by
  rcases lat with left|right
  · exact on_rows _ rfl basic (left.modEq_zero_nat.trans ((dvd_refl 144).zero_modEq_nat))
  exact on_rows special (by decide) mixed right


set_option maxHeartbeats 3500000 in
theorem progression {M p s : ℕ} (mp : 0 < M) (pr : p.Prime) (missing : ¬p^(s+1) ∣ M)
    (c B : ℕ) :
    ∃q > B, q.Prime ∧ M ∣ p^s*(p^c*q+1) := by
  let t := ordCompl[p] M
  let e := M.factorization p
  have mul:p^e*t = M := Nat.ordProj_mul_ordCompl_eq_self M p
  have bound:e ≤ s := by
    rw [pr.pow_dvd_iff_le_factorization mp.ne'] at missing
    unfold e
    omega
  have pos : 0 < t := Nat.ordCompl_pos p mp.ne'
  have cp:p.Coprime t := Nat.coprime_ordCompl pr mp.ne'
  obtain ⟨m, _, hit⟩ := Nat.exists_mul_mod_eq_of_coprime (t-1) (cp.pow_left c) pos.ne'
  have same : p^c*m≡t-1 [MOD t] := hit
  have unit : (t-1).Coprime t := (Nat.coprime_self_sub_left pos).mpr (Nat.coprime_one_left _)
  have cop : (p^c*m).Coprime t := by
    rw [Nat.Coprime, same.gcd_eq]
    exact unit
  have mc:m.Coprime t := cop.coprime_dvd_left (dvd_mul_left ..)
  obtain ⟨q, large, prime, rel⟩ := Nat.forall_exists_prime_gt_and_modEq B pos.ne' mc
  have eq := ((rel.mul_left (p^c)).trans same).add_right 1
  rw [Nat.sub_add_cancel pos] at eq
  have div:t ∣ p^c*q+1 := Nat.modEq_zero_iff_dvd.mp (eq.trans (dvd_refl t).modEq_zero_nat)
  exact ⟨q, large, prime, mul ▸ Nat.mul_dvd_mul (pow_dvd_pow p bound) div⟩

set_option maxHeartbeats 3500000 in
theorem two_missing {M : ℕ} (mp : 0 < M) (absent : ¬16 ∣ M) (B : ℕ) :
    ∃n > B, M ∣ n ∧ 24 < n ∧ σ 0 (n-8) = 12 ∧ ¬Pays n := by
  obtain ⟨q, high, pr, div⟩ := progression mp Nat.prime_two (s := 3) absent 2 (max B 24)
  let n := 32*q+8
  have eq : n = 2^3*(2^2*q+1) := by unfold n;ring
  have size : 24 < n := by unfold n;omega
  have cop : (2^5).Coprime q := ((Nat.coprime_primes Nat.prime_two pr).mpr (by omega)).pow_left _
  have cnt : σ 0 q = 2 := by simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) pr
  have e : σ 0 (n-8) = 12 := by
    rw [show n-8 = 2^5*q by unfold n;omega, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, cnt]
    decide
  refine ⟨n, by unfold n;omega, eq.symm ▸ div, size, e, ?_⟩
  intro ok
  have bad := ok 8 (by decide) (by omega) (by rw [e];decide)
  rw [e] at bad
  exact (by decide : ¬4*σ 0 8 ≤ 12) bad

set_option maxHeartbeats 3500000 in
theorem three_missing {M : ℕ} (mp : 0 < M) (absent : ¬9 ∣ M) (B : ℕ) :
    ∃n > B, M ∣ n ∧ 24 < n ∧ σ 0 (n-3) = 6 ∧ ¬Pays n := by
  obtain ⟨q, high, pr, div⟩ := progression mp Nat.prime_three (s := 1) absent 1 (max B 24)
  let n := 9*q+3
  have eq : n = 3^1*(3^1*q+1) := by unfold n;ring
  have size : 24 < n := by unfold n;omega
  have cop : (3^2).Coprime q := ((Nat.coprime_primes Nat.prime_three pr).mpr (by omega)).pow_left _
  have cnt : σ 0 q = 2 := by simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) pr
  have e : σ 0 (n-3) = 6 := by
    rw [show n-3 = 3^2*q by unfold n;omega, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_three, cnt]
    decide
  refine ⟨n, by unfold n;omega, eq.symm ▸ div, size, e, ?_⟩
  intro ok
  have bad := ok 3 (by decide) (by omega) (by rw [e];decide)
  rw [e] at bad
  exact (by decide : ¬4*σ 0 3 ≤ 6) bad

theorem infinitely_often {M : ℕ} (mp : 0 < M) (bad : ¬144 ∣ M) (B : ℕ) :
    ∃ n > B, M ∣ n ∧ 24 < n ∧ ¬Pays n := by
  by_cases one:16 ∣ M
  · have two : ¬9 ∣ M := fun dvd => bad ((by decide : Nat.Coprime 16 9).mul_dvd_of_dvd_of_dvd one dvd)
    obtain ⟨n, h, d, k, _, u⟩ := three_missing mp two B
    exact ⟨n, h, d, k, u⟩
  obtain ⟨n, h, d, k, _, u⟩ := two_missing mp one B
  exact ⟨n, h, d, k, u⟩

theorem least (M : ℕ) : Market M ↔ 144 ∣ M := by
  constructor
  · intro ok
    by_contra no
    have mp : 0 < M := Nat.pos_of_ne_zero (fun z => no (by rw [z];exact dvd_zero _))
    obtain ⟨n, _, d, b, bad⟩ := infinitely_often mp no 0
    exact bad (ok n b d)
  exact fun dv n _ m => enough (Or.inl (dv.trans m))


end FourTimes647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3_H2_R1_H2_R1.H1 := by
  intro M
  constructor
  · intro good
    exact (FourTimes647.least M).mp (fun n lo multiple => good n lo (Or.inl multiple))
  · intro div n _ phase
    exact FourTimes647.enough (phase.imp_left (fun m => div.trans m))
