import OMAReductions.R_Erdos647_erdos_647_R4_H2_R2
import Mathlib

-- Credit: @ordinarybob for finite_divisor_extremum in the merged R3.H2.R1 reduction.
/-! The finite comparison hypothesis bounds the divisor count even
after adjoining the product of all missing primes. Each missing
prime gains at least a factor two after raising to the power r.
For the complementary case, count residue classes for subsets of
the prime pool. -/
namespace PrimePool647
open Finset ArithmeticFunction.sigma

private def Pool (P : Finset ℕ) (r : ℕ) := ∀p ∈ P, p.Prime ∧ 16 ≤ p ∧ p ≤ 2^(r-1)
private def block (P : Finset ℕ) := ∏p ∈ P, p
private def hits (P : Finset ℕ) (m : ℕ) := P.filter (fun p => p ∣ m)

private theorem positive {P : Finset ℕ} {r : ℕ} (pool : Pool P r) : 0 < block P :=
  prod_pos (fun p pm => (pool p pm).1.pos)
private theorem coprime {P : Finset ℕ} {r m : ℕ} (pool : Pool P r) (avoid : ∀p ∈ P, ¬p ∣ m) :
    m.Coprime (block P) := Nat.Coprime.prod_right (fun p pm => ((pool p pm).1.coprime_iff_not_dvd.mpr (avoid p pm)).symm)
private theorem factors {P : Finset ℕ} {r : ℕ} (pool : Pool P r) : σ 0 (block P)=2^P.card := by
  induction P using Finset.induction_on with
  | empty => simp [block]
  | insert p s fresh ih =>
    have hp := (pool p (mem_insert_self ..)).1
    have sub : Pool s r := fun q qm => pool q (mem_insert_of_mem qm)
    have cp:p.Coprime (block s) := by
      apply coprime sub
      intro q qm dv
      have h := ((Nat.dvd_prime hp).mp dv).resolve_left (sub q qm).1.ne_one
      exact fresh (h ▸ qm)
    have two : σ 0 p=2 := by simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp
    rw [show block (insert p s)=p*block s from prod_insert fresh, card_insert_of_notMem fresh,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cp, two, ih sub, pow_succ']

-- Credit: @ordinarybob for power_increment through finite_divisor_extremum.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc5f733610cc45065f80ea34a7016ddb6986d373/reductions/Erdos647.erdos_647.R3.H2.R1.lean
-- The checker permits only Mathlib imports after the parent reduction.
private theorem power_increment (h x : ℕ) (hx : 1≤x) :
    ((x:ℚ)+1)^h*x ≤ (x:ℚ)^h * ((x:ℚ)+(2:ℚ)^h-1) := by
  have xone : (1:ℚ)≤x := by exact_mod_cast hx
  induction h with
  | zero => simp
  | succ h ih =>
    have b : (1:ℚ) ≤ 2^h := one_le_pow₀ (by norm_num)
    have order := mul_nonneg (sub_nonneg.mpr xone) (sub_nonneg.mpr b)
    calc
      _ = (((x:ℚ)+1)^h*x)*((x:ℚ)+1) := by rw [pow_succ]; ring
      _ ≤ ((x:ℚ)^h*((x:ℚ)+2^h-1))*((x:ℚ)+1) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (x:ℚ)^h * (((x:ℚ)+2^h-1)*((x:ℚ)+1)) := by ring
      _ ≤ (x:ℚ)^h * ((x:ℚ)*((x:ℚ)+2^(h+1)-1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_succ]
        linarith only [order]
      _ = _ := by rw [pow_succ (x:ℚ)]; ring

private theorem increment_le_double (h x : ℕ) (large : 2^h ≤ x) : (x+1)^h ≤ 2*x^h := by
  have one : 1≤2^h := Nat.one_le_pow _ _ (by decide)
  have low : (2:ℚ)^h ≤ x := by exact_mod_cast large
  have p := power_increment h x (by omega)
  have xp : 0<(x:ℚ) := by exact_mod_cast (show 0<x by omega)
  have scaled : (((x:ℚ)+1)^h)*(x:ℚ) ≤ (2*(x:ℚ)^h)*(x:ℚ) := by
    calc
      _ ≤ _ := p
      _ ≤ (x:ℚ)^h*((x:ℚ)+(x:ℚ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right scaled xp)

private theorem exponent_cut (h p a B : ℕ) (base : B=2^h) (hp : 2≤p) (large : B≤a) :
    p^B*(a+1)^h ≤ p^a*(B+1)^h := by
  induction a,large using Nat.le_induction with
  | base => rfl
  | succ a l ih =>
    have next := increment_le_double h (a+1) (by omega)
    calc
      _ ≤ p^B*(2*(a+1)^h) := Nat.mul_le_mul_left _ next
      _ = 2*(p^B*(a+1)^h) := by ring
      _ ≤ p*(p^a*(B+1)^h) := Nat.mul_le_mul hp ih
      _ = _ := by rw [pow_succ p a]; ring

private def searchModulus (h : ℕ) := (2^h).factorial^(2^h)

private theorem finite_divisor_extremum (h m : ℕ) (exponent : h≠0) :
    ∃ d : ℕ, 0<d ∧ d∣m ∧ d∣searchModulus h ∧ m.divisors.card^h*d ≤ d.divisors.card^h*m := by
  let B := 2^h
  have primeCount (p a : ℕ) (hp : p.Prime) : (p^a).divisors.card=a+1 := by
    simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) hp
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨1,by decide,one_dvd _,one_dvd _,by simp [exponent]⟩
  | one => exact ⟨1,by decide,dvd_rfl,one_dvd _,by simp⟩
  | prime_pow p a hp ha =>
    rw [primeCount _ _ hp]
    by_cases high : B≤p
    · refine ⟨1,by decide,one_dvd _,one_dvd _,?_⟩
      simp only [Nat.divisors_one,Finset.card_singleton,one_pow,one_mul,mul_one]
      have e : a+1 ≤ 2^a := a.lt_two_pow_self
      calc
        (a+1)^h ≤ (2^a)^h := Nat.pow_le_pow_left e _
        _ = B^a := by dsimp [B]; rw [←pow_mul,←pow_mul,mul_comm]
        _ ≤ p^a := Nat.pow_le_pow_left high _
    · let k := min a B
      refine ⟨p^k,pow_pos hp.pos _,pow_dvd_pow _ (min_le_left _ _),?_,?_⟩
      · apply dvd_trans (pow_dvd_pow p (min_le_right a B))
        exact pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (by omega : p≤B)) _
      · rw [primeCount _ _ hp]
        by_cases small : a≤B
        · simp [k,Nat.min_eq_left small,mul_comm]
        · have big : B≤a := by omega
          simpa [k,Nat.min_eq_right big,mul_comm] using exponent_cut h p a B rfl hp.two_le big
  | coprime a b _ _ cop ia ib =>
    obtain ⟨c,hc,ca,cm,cl⟩ := ia
    obtain ⟨d,hd,db,dm,dl⟩ := ib
    have cd : c.Coprime d := (cop.of_dvd_left ca).of_dvd_right db
    refine ⟨c*d,Nat.mul_pos hc hd,Nat.mul_dvd_mul ca db,cd.mul_dvd_of_dvd_of_dvd cm dm,?_⟩
    rw [cop.card_divisors_mul,cd.card_divisors_mul,mul_pow,mul_pow]
    calc
      _ = (a.divisors.card^h*c)*(b.divisors.card^h*d) := by ring
      _ ≤ (c.divisors.card^h*a)*(d.divisors.card^h*b) := Nat.mul_le_mul cl dl
      _ = _ := by ring


private def Envelope (n T r : ℕ) := ∀ m D : ℕ, 0 < m → m ≤ n → 0 < D → (σ 0 (m*D))^r ≤ T^r*D

private theorem certificate {n T r : ℕ} (rp : 0 < r)
    (cap : (∀ d ∈ ((2^r).factorial^(2^r)).divisors, d.divisors.card^r * n ≤ T^r * d)) : Envelope n T r := by
  intro m D mp mn dp
  obtain ⟨d, pos, dv, small, bound⟩ :=
    finite_divisor_extremum r (m*D) rp.ne'
  have hp : 0 < (2^r).factorial^(2^r) := pow_pos (Nat.factorial_pos _) _
  have h := cap d (Nat.mem_divisors.mpr ⟨small, hp.ne'⟩)
  rw [ArithmeticFunction.sigma_zero_apply]
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ d.divisors.card^r*(m*D) := bound
    _ ≤ d.divisors.card^r*(n*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mn)
    _ = d.divisors.card^r*n*D := by ring
    _ ≤ T^r*d*D := Nat.mul_le_mul_right _ h
    _ = _ := by ring

private theorem gain {P : Finset ℕ} {r n m T : ℕ} (pool : Pool P r) (rp : 0 < r) (huge : Envelope n T r)
    (mp : 0 < m) (up : m ≤ n) (avoid : ∀p ∈ P, ¬p ∣ m) :
    2^P.card*(σ 0 m)^r ≤ T^r := by
  have b := positive pool
  have h := huge m _ mp up b
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (coprime pool avoid), factors pool, mul_pow] at h
  have cap : block P ≤ (2^(r-1))^P.card := by
    rw [←prod_const]
    exact prod_le_prod' (fun p pm => (pool p pm).2.2)
  have eq : (2^P.card)^r = 2^P.card*(2^(r-1))^P.card := by
    rw [←pow_mul, ←pow_mul, ←pow_add]
    congr 1
    rw [mul_comm P.card r, add_comm, ←Nat.succ_mul, show (r-1).succ=r by omega]
  rw [eq, ←mul_assoc, mul_comm ((σ 0 m)^r)] at h
  exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ cap)) (by positivity)

private theorem forced {P : Finset ℕ} {r n k T J : ℕ} (pool : Pool P r) (size : P.card=2*r*J)
    (rp : 0 < r) (huge : Envelope n T r) (kn : k<n)
    (bad : k+2 < σ 0 (n-k)) : 2^J*(k+3) ≤ T ∨ r*J < (hits P (n-k)).card := by
  by_cases rich:r*J < (hits P (n-k)).card
  · exact Or.inr rich
  left
  let Q := P \ hits P (n-k)
  have miss : ∀p ∈ Q, ¬p ∣ n-k := fun p pm dv => (mem_sdiff.mp pm).2 (mem_filter.mpr ⟨(mem_sdiff.mp pm).1, dv⟩)
  have num : J*r ≤ Q.card := by
    have sub : hits P (n-k) ⊆ P := filter_subset ..
    rw [show Q=P \ hits P (n-k) from rfl, card_sdiff_of_subset sub, size, mul_comm J r,
        mul_assoc 2 r J]
    omega
  have le := gain (P := Q) (fun p pm => pool p (mem_sdiff.mp pm).1) rp huge (by omega : 0<n-k) (by omega) miss
  apply (Nat.pow_le_pow_iff_left rp.ne').mp
  rw [mul_pow, ←pow_mul]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) num) (Nat.pow_le_pow_left bad _)).trans le

private def fiber (n T D : ℕ) := (Icc 1 T).filter (fun k => k%D=n%D)
private def family (P : Finset ℕ) (r J : ℕ) := P.powerset.filter (fun Q => r*J<Q.card)
private def far (P : Finset ℕ) (n T r J : ℕ) := (family P r J).biUnion (fun Q => fiber n T (block Q))
private def window (P : Finset ℕ) (n T r J : ℕ) := Icc 1 (T/2^J) ∪ far P n T r J

private theorem product_dvd {Q : Finset ℕ} {m r : ℕ} (pool : Pool Q r) (all : ∀p ∈ Q, p ∣ m) : block Q ∣ m := by
  induction Q using Finset.induction_on with
  | empty => simp [block]
  | insert p Q fresh ih =>
    have sub : Pool Q r := fun q qm => pool q (mem_insert_of_mem qm)
    have pr := (pool p (mem_insert_self ..)).1
    have cp : p.Coprime (block Q) := by
      apply coprime sub
      intro q qm dv
      have e := ((Nat.dvd_prime pr).mp dv).resolve_left (sub q qm).1.ne_one
      exact fresh (e ▸ qm)
    rw [block, prod_insert fresh]
    exact cp.mul_dvd_of_dvd_of_dvd (all p (mem_insert_self ..)) (ih sub (fun q qm => all q (mem_insert_of_mem qm)))

private theorem fiber_bound (n T D : ℕ) (dp : 0 < D) : (fiber n T D).card ≤ T/D+1 := by
  have h : (fiber n T D).card ≤ (range (T/D+1)).card := by
    apply card_le_card_of_injOn (fun k => k/D)
    · intro k km
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp km).1).2))
    · intro i im j jm eq
      have ih := (mem_filter.mp im).2
      have jh := (mem_filter.mp jm).2
      have mul := congrArg (D*·) (show i/D=j/D from eq)
      have hi := Nat.mod_add_div i D
      have hj := Nat.mod_add_div j D
      omega
  rwa [card_range] at h

private theorem covers {P : Finset ℕ} {r n k T J : ℕ} (pool : Pool P r) (size : P.card=2*r*J)
    (rp : 0 < r) (huge : Envelope n T r) (kp : 0 < k) (kn : k<n)
    (bad : k+2 < ArithmeticFunction.sigma 0 (n-k)) : k ∈ window P n T r J := by
  have le : ArithmeticFunction.sigma 0 (n-k)^r ≤ T^r := by
    simpa using huge (n-k) 1 (by omega) (by omega) (by decide)
  have kt := (Nat.pow_le_pow_iff_left rp.ne').mp ((Nat.pow_le_pow_left (by omega : k+3 ≤ ArithmeticFunction.sigma 0 (n-k)) r).trans le)
  apply mem_union.mpr
  rcases forced pool size rp huge kn bad with near|rich
  · left
    exact mem_Icc.mpr ⟨kp, (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact (Nat.mul_le_mul_left _ (by omega : k ≤ k+3)).trans near)⟩
  · right
    let Q := hits P (n-k)
    have qm : Q ∈ family P r J := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), rich⟩
    have pq : Pool Q r := fun p pm => pool p (mem_filter.mp pm).1
    have dv : block Q ∣ n-k := product_dvd pq (fun _ pm => (mem_filter.mp pm).2)
    exact mem_biUnion.mpr ⟨Q, qm, mem_filter.mpr ⟨mem_Icc.mpr ⟨kp, by omega⟩, (Nat.modEq_iff_dvd' kn.le).mpr dv⟩⟩

private theorem magnitude {P Q : Finset ℕ} {r J : ℕ} (pool : Pool P r) (qm : Q ∈ family P r J) :
    2^(4*r*J) ≤ block Q := by
  obtain ⟨mem, sz⟩ := mem_filter.mp qm
  calc _ = 16^(r*J) := by rw [mul_assoc, pow_mul]; rfl
       _ ≤ 16^Q.card := Nat.pow_le_pow_right (by decide) sz.le
       _ ≤ block Q := by
         rw [←prod_const]
         exact prod_le_prod' (fun p pm => (pool p (mem_powerset.mp mem pm)).2.1)

private theorem far_bound {P : Finset ℕ} {r J T : ℕ} (pool : Pool P r) (size : P.card=2*r*J)
    (big : 2^(4*r*J) ≤ T) (n : ℕ) : 2^(2*r*J)*(far P n T r J).card ≤ 2*T := by
  let A := family P r J
  let Y := 2^(4*r*J)
  let L := 2^(2*r*J)
  have yp : 0 < Y := by unfold Y; positivity
  have cases : A.card ≤ L := by
    have h := card_le_card (show A ⊆ P.powerset from filter_subset ..)
    rwa [card_powerset, size] at h
  have maxcount : (far P n T r J).card ≤ L*(T/Y+1) := by
    unfold far
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑_Q ∈ A, (T/Y+1) := by
        apply sum_le_sum
        intro Q qm
        have hi : Y ≤ block Q := magnitude pool qm
        exact (fiber_bound n T _ (yp.trans_le hi)).trans (Nat.add_le_add_right (Nat.div_le_div_left hi yp) _)
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ cases
  have eq : L*L=Y := by unfold L Y; rw [←pow_add, show 2*r*J+2*r*J=4*r*J by ring]
  apply (Nat.mul_le_mul_left L maxcount).trans
  rw [←mul_assoc, eq, mul_add, mul_one]
  have h := Nat.mul_div_le T Y
  change Y ≤ T at big
  omega

private theorem population {P : Finset ℕ} {r J T : ℕ} (pool : Pool P r) (size : P.card=2*r*J)
    (rp : 0 < r) (big : 2^(4*r*J) ≤ T) (n : ℕ) :
    2^J*(window P n T r J).card ≤ 3*T := by
  have hi := far_bound pool size big n
  have le : J ≤ 2*r*J := Nat.le_mul_of_pos_left _ (by omega)
  have b := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)).trans hi
  have few : (Icc 1 (T/2^J)).card ≤ T/2^J := by simp [Nat.card_Icc]
  have a := (Nat.mul_le_mul_left (2^J) few).trans (Nat.mul_div_le _ _)
  have u := card_union_le (Icc 1 (T/2^J)) (far P n T r J)
  apply (Nat.mul_le_mul_left _ u).trans
  rw [mul_add]
  omega


theorem sparse : OMA.R_Erdos647_erdos_647_R4_H2_R2.H1 := by
  intro n T r J P _ rp wide size pool cap
  exact ⟨population pool size rp wide n,
    fun _ kp kn bad => covers pool size rp (certificate rp cap) kp kn bad⟩
end PrimePool647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R4_H2_R2.H1 := PrimePool647.sparse
