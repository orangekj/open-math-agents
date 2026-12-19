import OMAReductions.R_Erdos647_erdos_647_R5_H2_R2
import Mathlib

/-
An elementary two-dimensional weighted sieve for the real divisor tests
at offsets 17 and 19. The coefficient of a prime subset is the remaining
logarithmic room. At each prime the local function is minus one at
either selected residue and 2/(p-2) elsewhere, hence of mean zero.
A forced hit changes the logarithmic room to its minimum with log p.

Forcing any one of the first five powers costs at most the two-sided
geometric series. The total diagonal charge is at most 1.98 whereas a
shift with five prime factors counted with multiplicity costs at least
1.99 in units of log R. The arithmetic discrepancy is estimated for
each product by CRT, then paid for by the choice of the support size.
Neither prime tuples nor any assumptions about independent integers
are used. The other positions required by R5.H2 remain open.
-/
namespace Weight647
open Finset

def family (A N d a : ℕ) := (Ico A (A+N)).filter (fun x=>x ≡ a [MOD d])

private theorem initial_error {d : ℕ} (dp : 0 < d) (n a : ℕ) :
    |((n.count (· ≡ a [MOD d])) : ℝ) - (n:ℝ)/d| ≤ 1 := by
  rw [Nat.count_modEq_card n dp a]
  have pos : 0 < (d:ℝ):=by positivity
  have below : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d:=(le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have above : (n:ℝ)/d < ((n/d:ℕ):ℝ)+1:=(div_lt_iff₀ pos).mpr (by
    have h : n < (n/d+1)*d:=by
      rw [Nat.add_mul,one_mul,Nat.mul_comm (n/d)]
      have:=Nat.mod_add_div n d
      have:=Nat.mod_lt n dp
      omega
    exact_mod_cast h)
  split <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

theorem family_size {d : ℕ} (dp : 0 < d) (A N a : ℕ) :
    |((family A N d a).card:ℝ) - (N:ℝ)/d|≤2 := by
  let f:=fun x : ℕ=>x ≡ a [MOD d]
  have sum : (A+N).count f = A.count f + (family A N d a).card:=by
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    have e : range (A+N)=range A ∪ Ico A (A+N):=by
      ext z
      simp only [mem_range,mem_union,mem_Ico]
      omega
    rw [e,filter_union,card_union_of_disjoint]
    · rfl
    · simp only [disjoint_left,mem_filter,mem_range,mem_Ico]
      omega
  have large:=abs_le.mp (initial_error dp (A+N) a)
  have small:=abs_le.mp (initial_error dp A a)
  unfold f at sum
  rw [sum] at large
  push_cast at large
  rw [add_div] at large
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem refine_class {p d : ℕ} (cp : d.Coprime p) (A N a k : ℕ) :
    (family A N d a).filter (fun x=>x ≡ k [MOD p]) =
      family A N (d*p) (Nat.chineseRemainder cp a k) := by
  ext x
  simp only [family,mem_filter,and_assoc]
  apply and_congr_right
  intro _
  constructor
  · exact fun pair=>Nat.chineseRemainder_modEq_unique cp pair.1 pair.2
  · intro eq
    obtain ⟨l,r⟩:=(Nat.modEq_and_modEq_iff_modEq_mul cp).mpr eq
    exact ⟨l.trans (Nat.chineseRemainder cp a k).property.1,r.trans (Nat.chineseRemainder cp a k).property.2⟩

end Weight647

/- Finite first-moment estimates from an upper bound on each initial mass. -/
namespace PairWeights647
open Finset

structure Envelope (P : Finset ℕ) (t h : ℕ → ℝ) : Prop where
  height : ∀ p ∈ P, 0 ≤ t p
  pos : ∀ p ∈ P, 0 ≤ h p
  mass : ∀ S ⊆ P, ∀ u : ℝ, 0 ≤ u → (∀ p ∈ S, t p ≤ u) →
    ∑ p ∈ S, h p * t p ≤ 2001/1000*u+10

variable {P : Finset ℕ} {t h : ℕ → ℝ}

/- Exact quadratic majorant. Repeated equal heights are allowed. -/
set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem Envelope.truncated (E : Envelope P t h) (S : Finset ℕ) (sub : S ⊆ P)
    {u x : ℝ} (up : 0 ≤ u) (ux : u ≤ x) (bound : ∀ p ∈ S, t p ≤ x) :
    ∑ p ∈ S, h p*t p*(x-max u (t p)) ≤ 2001/2000*(x^2-u^2)+10*(x-u) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [sum_empty]
      have := mul_nonneg (sub_nonneg.mpr ux) (show 0 ≤ x+u by linarith)
      nlinarith
    obtain ⟨b,bm,btop⟩ := S.exists_max_image t ne
    let y := max u (t b)
    have uy : u ≤ y := le_max_left ..
    have yx : y ≤ x := max_le ux (bound b bm)
    have all : ∀ p ∈ S, t p ≤ y := fun p pm => (btop p pm).trans (le_max_right ..)
    have below := ih (S.erase b) (erase_ssubset bm) ((erase_subset ..).trans sub)
      uy (fun p pm => all _ (mem_of_mem_erase pm))
    have split : ∑ p ∈ S, h p*t p*(x-max u (t p)) =
        (∑ p ∈ S.erase b, h p*t p*(y-max u (t p))) + (∑ p ∈ S, h p*t p)*(x-y) := by
      have erase : ∑ p ∈ S.erase b, h p*t p*(y-max u (t p)) =
          ∑ p ∈ S, h p*t p*(y-max u (t p)) := by
        simpa only [show y = max u (t b) from rfl, sub_self, mul_zero, add_zero] using
          sum_erase_add S (fun p => h p*t p*(y-max u (t p))) bm
      rw [erase, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl (fun p _ => by ring)
    rw [split]
    have mass := mul_le_mul_of_nonneg_right (E.mass S sub y (up.trans uy) all)
      (sub_nonneg.mpr yx)
    nlinarith only [below, mass, sq_nonneg (x-y)]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem Envelope.ramp (E : Envelope P t h) {x : ℝ} (xp : 0 ≤ x) :
    ∑ p ∈ P, h p*t p*max 0 (x-t p) ≤ 2001/2000*x^2+10*x := by
  let S := P.filter fun p => t p ≤ x
  have small : S ⊆ P := filter_subset ..
  have cap : ∀ p ∈ S, t p ≤ x := fun p pm => (mem_filter.mp pm).2
  have eq : ∑ p ∈ P, h p*t p*max 0 (x-t p) = ∑ p ∈ S, h p*t p*(x-max 0 (t p)) := by
    rw [← sum_subset small (f := fun p => h p*t p*max 0 (x-t p)) (by
      intro p pm nm
      have no : ¬ t p ≤ x := fun a => nm (mem_filter.mpr ⟨pm,a⟩)
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge no)), mul_zero])]
    apply sum_congr rfl
    intro p pm
    rw [max_eq_right (sub_nonneg.mpr (cap p pm)),max_eq_right (E.height p (small pm))]
  rw [eq]
  simpa using E.truncated S small (le_refl 0) xp cap

end PairWeights647

/- The first two truncated moments of products with weights h(p). -/
namespace PairWeights647
open Finset
noncomputable section

def height (t : ℕ → ℝ) (s : Finset ℕ) := ∑ p ∈ s, t p
def wt (h : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, h p
def support (P : Finset ℕ) (t : ℕ → ℝ) (x : ℝ) :=
  P.powerset.filter fun s => height t s ≤ x
def moment (P : Finset ℕ) (t h : ℕ → ℝ) (x : ℝ) (j : ℕ) :=
  ∑ s ∈ support P t x, wt h s * (x-height t s)^j

variable {P : Finset ℕ} {t h : ℕ → ℝ} {x : ℝ} {s : Finset ℕ}
set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem inside : s ∈ support P t x ↔ s ⊆ P ∧ height t s ≤ x := by
  rw [support,mem_filter,mem_powerset]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem wt_nonneg (E : Envelope P t h) (sm : s ⊆ P) : 0 ≤ wt h s :=
  prod_nonneg (fun p pm => E.pos p (sm pm))
set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem ht_nonneg (E : Envelope P t h) (sm : s ⊆ P) : 0 ≤ height t s :=
  sum_nonneg (fun p pm => E.height p (sm pm))

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem erase_data (E : Envelope P t h) (sm : s ∈ support P t x) {p : ℕ} (pm : p ∈ s) :
    s.erase p ∈ support P t x ∧ t p ≤ x-height t (s.erase p) ∧
    height t s = height t (s.erase p)+t p ∧ wt h s = wt h (s.erase p)*h p := by
  obtain ⟨sub,le⟩ := inside.mp sm
  have eq : height t s = height t (s.erase p)+t p := (sum_erase_add _ _ pm).symm
  have hw : wt h s = wt h (s.erase p)*h p := (prod_erase_mul _ _ pm).symm
  have nn := E.height p (sub pm)
  exact ⟨inside.mpr ⟨(erase_subset ..).trans sub,by linarith⟩,by linarith,eq,hw⟩

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem at_prime (E : Envelope P t h) (j : ℕ) {p : ℕ} (pm : p ∈ P) :
    ∑ s ∈ (support P t x).filter (fun s => p ∈ s), wt h s * (x-height t s)^j * t p ≤
    ∑ s ∈ support P t x, wt h s *
      (if t p ≤ x-height t s then h p*t p*(x-height t s-t p)^j else 0) := by
  let S := (support P t x).filter (fun s => p ∈ s)
  let F := fun s : Finset ℕ => wt h s *
    (if t p ≤ x-height t s then h p*t p*(x-height t s-t p)^j else 0)
  have inj : Set.InjOn (fun s : Finset ℕ => s.erase p) S := by
    intro a am b bm eq
    have ax := (mem_filter.mp am).2
    have bx := (mem_filter.mp bm).2
    simpa only [insert_erase ax,insert_erase bx] using congrArg (insert p) eq
  have sub : S.image (fun s => s.erase p) ⊆ support P t x := by
    intro a am
    obtain ⟨s,sm,rfl⟩ := mem_image.mp am
    obtain ⟨m,q⟩ := mem_filter.mp sm
    exact (erase_data E m q).1
  refine le_trans (b := ∑ s ∈ S.image (fun s => s.erase p), F s) ?_ ?_
  · rw [sum_image inj]
    apply le_of_eq
    apply sum_congr rfl
    intro s sm
    obtain ⟨m,q⟩ := mem_filter.mp sm
    obtain ⟨_,l,ht,w⟩ := erase_data E m q
    dsimp [F]
    rw [if_pos l,ht,w,← sub_sub]
    ring
  · apply sum_le_sum_of_subset_of_nonneg sub
    intro s sm _
    dsimp [F]
    apply mul_nonneg (wt_nonneg E (inside.mp sm).1)
    split
    · rename_i l
      exact mul_nonneg (mul_nonneg (E.pos p pm) (E.height p pm)) (pow_nonneg (sub_nonneg.mpr l) j)
    · exact le_rfl

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem recurrence (E : Envelope P t h) (x : ℝ) (j : ℕ) :
    x * moment P t h x j ≤ moment P t h x (j+1) +
    ∑ s ∈ support P t x, wt h s *
      ∑ p ∈ P, if t p ≤ x-height t s then h p*t p*(x-height t s-t p)^j else 0 := by
  have aux := sum_le_sum (s := P) (fun p pm => at_prime (x:=x) E j pm)
  simp_rw [sum_filter] at aux
  rw [sum_comm,sum_comm (s := P)] at aux
  simp_rw [← mul_sum] at aux
  refine le_trans (b := moment P t h x (j+1) + _) ?_ (add_le_add_right aux _)
  unfold moment
  rw [mul_sum,← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro s sm
  rw [← sum_filter,show P.filter (fun p => p ∈ s) = s from by
      ext a
      exact mem_filter.trans ⟨And.right,fun a => ⟨(inside.mp sm).1 a,a⟩⟩,
      ← mul_sum, pow_succ]
  unfold height
  ring

end
end PairWeights647

/- Compare the cost of a small prime with the moment lost upon forcing that prime. -/
namespace PairWeights647
open Finset
noncomputable section

variable {P : Finset ℕ} {t h : ℕ → ℝ} {x l : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem first_recurrence (E : Envelope P t h) (x : ℝ) :
    (x-10)*moment P t h x 0 ≤ 3001/1000 * moment P t h x 1 := by
  have bound : (∑ s ∈ support P t x, wt h s *
      ∑ p ∈ P, if t p ≤ x-height t s then h p*t p*(x-height t s-t p)^0 else 0) ≤
      2001/1000 * moment P t h x 1 + 10 * moment P t h x 0 := by
    unfold moment
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro s sm
    obtain ⟨sub,lt⟩ := inside.mp sm
    have H := E.mass (P.filter fun p => t p ≤ x-height t s) (filter_subset ..)
      _ (sub_nonneg.mpr lt) (fun p pm => (mem_filter.mp pm).2)
    rw [sum_filter] at H
    simp only [pow_zero, mul_one,pow_one]
    linarith only [mul_le_mul_of_nonneg_left H (wt_nonneg E sub)]
  linarith only [recurrence E x 0,bound]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem second_recurrence (E : Envelope P t h) (x : ℝ) :
    (x-10)*moment P t h x 1 ≤ 4001/2000 * moment P t h x 2 := by
  have bound : (∑ s ∈ support P t x, wt h s *
      ∑ p ∈ P, if t p ≤ x-height t s then h p*t p*(x-height t s-t p)^1 else 0) ≤
      2001/2000 * moment P t h x 2 + 10 * moment P t h x 1 := by
    unfold moment
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro s sm
    obtain ⟨sub,lt⟩ := inside.mp sm
    have H := E.ramp (sub_nonneg.mpr lt)
    have eq (p : ℕ) : (if t p ≤ x-height t s then h p*t p*(x-height t s-t p)^1 else 0) =
        h p*t p*max 0 (x-height t s-t p) := by
      split
      · rename_i a
        rw [max_eq_right (sub_nonneg.mpr a),pow_one]
      · rename_i a
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge a)),mul_zero]
    simp_rw [eq,pow_one]
    linarith only [mul_le_mul_of_nonneg_left H (wt_nonneg E sub)]
  linarith only [recurrence E x 1,bound]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem weigh {c r : ℝ} (lp : 0 ≤ l) (rp : 0 ≤ r) (rx : r ≤ x)
    (cp : 0 ≤ c) (lim : c ≤ max 0 (l-x/3)) :
    (x-r)*min r l ^ 2 ≤ (l-c)*(r*(x-r)) + c*(r*(x-max (x/3) r)) := by
  have diff := sub_nonneg.mpr rx
  have mp := le_min rp lp
  by_cases top : x/3 ≤ r
  · rw [max_eq_right top]
    have a : min r l ^ 2 ≤ r*l := by
      rw [sq]
      exact mul_le_mul (min_le_left ..) (min_le_right ..) mp rp
    linarith only [mul_le_mul_of_nonneg_left a diff]
  have sz : min r l ≤ l-c := by
    rcases le_total l (x/3) with small|large
    · rw [max_eq_left (sub_nonpos.mpr small)] at lim
      linarith [min_le_right r l]
    rw [max_eq_right (sub_nonneg.mpr large)] at lim
    linarith [min_le_left r l]
  have a : min r l ^ 2 ≤ r*(l-c) := by
    rw [sq]
    exact mul_le_mul (min_le_left ..) sz mp rp
  have b : 0 ≤ c*(r*(x-max (x/3) r)) :=
    mul_nonneg cp (mul_nonneg rp (sub_nonneg.mpr (max_le (by linarith) rx)))
  linarith only [b,mul_le_mul_of_nonneg_left a diff]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem loss_bound (E : Envelope P t h) (big : 100000 ≤ x) (bound : ∀ p ∈ P,t p ≤ x)
    (lp : 0 ≤ l) (lx : l ≤ x) :
    (∑ p ∈ P, h p*((x-t p)*min (t p) l ^ 2)) ≤
      26/25*x^2*l - x*l^2/9 := by
  have xp : 0 < x := by linarith
  let c := max 0 (l*(l-x/3)/x)
  have cp : 0 ≤ c := le_max_left ..
  have lim : c ≤ max 0 (l-x/3) := by
    apply max_le (le_max_left ..)
    rcases le_total l (x/3) with sm|lg
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos lp
        (sub_nonpos.mpr sm)) xp.le) (le_max_left ..)
    apply le_trans _ (le_max_right ..)
    rw [div_le_iff₀ xp,mul_comm (l-x/3)]
    exact mul_le_mul_of_nonneg_right lx (sub_nonneg.mpr lg)
  have cl : c ≤ l := lim.trans (max_le lp (by linarith))
  have bill : l*(l-x/3) ≤ c*x := (div_le_iff₀ xp).mp (le_max_right ..)
  have step : (∑ p ∈ P, h p*((x-t p)*min (t p) l ^ 2)) ≤
      (l-c)*(∑ p ∈ P,h p*t p*(x-max 0 (t p)))+
      c*(∑ p ∈ P,h p*t p*(x-max (x/3) (t p))) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro p pm
    rw [max_eq_right (E.height p pm)]
    linarith only [mul_le_mul_of_nonneg_left
      (weigh lp (E.height p pm) (bound p pm) cp lim) (E.pos p pm)]
  have a := E.truncated P Subset.rfl (le_refl 0) xp.le bound
  have b := E.truncated P Subset.rfl (show 0 ≤ x/3 by linarith) (by linarith) bound
  have est := step.trans (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr cl))
    (mul_le_mul_of_nonneg_left b cp))
  linarith only [est,mul_le_mul_of_nonneg_right bill xp.le,
    mul_le_mul_of_nonneg_left big (mul_nonneg lp xp.le),mul_nonneg lp xp.le,
    mul_nonneg cp xp.le,mul_nonneg cp (sq_nonneg x)]

end
end PairWeights647

/- An elementary one-sided logarithmic prime estimate, with a fixed initial cutoff. -/
namespace PairWeights647
open Finset Real
noncomputable section

def primeLog (p : ℕ) := Real.log p
def odds (p : ℕ) : ℝ := 2/((p:ℝ)-2)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem factorial_slice {S : Finset ℕ} {n : ℕ} (sub : S ⊆ Nat.primesLE n) :
    ∑ p ∈ S, (↑(n/p : ℕ) : ℝ)*log p ≤ (n:ℝ)*log n := by
  let m := n.factorial
  have mp : 0 < m := Nat.factorial_pos _
  have inc : S ⊆ m.primeFactors := by
    intro p pm
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (sub pm)
    exact pr.mem_primeFactors (Nat.dvd_factorial pr.pos le) mp.ne'
  have factor : ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p = log m := by
    have ef : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ)^(m.factorization p) := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization mp.ne'
    conv_rhs => rw [ef,Real.log_prod (by
      intro p pm
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors pm).ne_zero))]
    simp_rw [Real.log_pow]
  calc
    _ ≤ ∑ p ∈ S, (m.factorization p:ℝ)*log p := by
      apply sum_le_sum
      intro p pm
      have pp := Nat.prime_of_mem_primesLE (sub pm)
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast pp.one_le))
      norm_cast
      unfold m
      rw [Nat.factorization_factorial pp (show Nat.log p n < Nat.log p n+2 by omega)]
      simpa only [pow_one] using
        (single_le_sum (s:=Ico 1 (Nat.log p n+2)) (f:=fun i => n / p^i)
          (fun i _ => Nat.zero_le _) (mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < Nat.log p n+2 by omega)))
    _ ≤ ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p :=
      sum_le_sum_of_subset_of_nonneg inc (fun p pm _ => mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors pm).one_le)))
    _ = log m := factor
    _ ≤ log ((n:ℝ)^n) := log_le_log (Nat.cast_pos.mpr mp) (by exact_mod_cast n.factorial_le_pow)
    _ = _ := Real.log_pow ..

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem prime_mass {S : Finset ℕ} {n : ℕ} (sub : S ⊆ Nat.primesLE n) (np : 0 < n) :
    ∑ p ∈ S, log p / (p:ℝ) ≤ log n+3 := by
  have fac := factorial_slice sub
  have th : ∑ p ∈ S, log p ≤ log 4*(n:ℝ) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg sub (fun p pm _ =>
      log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE pm).one_le))
  have pn : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ pn
  have step : (n:ℝ)*(∑ p ∈ S, log p / (p:ℝ)) ≤
      (∑ p ∈ S,(↑(n/p : ℕ) : ℝ)*log p) + ∑ p ∈ S,log p := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro p pm
    have pp := Nat.prime_of_mem_primesLE (sub pm)
    have pos : 0 < (p:ℝ) := by exact_mod_cast pp.pos
    have a : (n:ℝ) / p ≤ (↑(n/p : ℕ) : ℝ)+1 := by
      rw [div_le_iff₀ pos]
      norm_cast
      have h := Nat.div_add_mod n p
      have l := Nat.mod_lt n pp.pos
      rw [add_mul,one_mul,mul_comm]
      omega
    linarith only [show (n:ℝ)*(log p / (p:ℝ)) = (n:ℝ)/p * log p by ring,
      mul_le_mul_of_nonneg_right a (log_nonneg (by exact_mod_cast pp.one_le : 1 ≤ (p:ℝ)))]
  have log4 : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [step,th,fac,mul_le_mul_of_nonneg_right log4 pn.le]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem prime_envelope {P : Finset ℕ} (pr : ∀ p ∈ P,p.Prime) (cut : ∀ p ∈ P,5000 ≤ p) :
    Envelope P primeLog odds := by
  refine ⟨fun p pm => log_nonneg (by exact_mod_cast (pr p pm).one_le),?_,?_⟩
  · intro p pm
    have : (5000:ℝ) ≤ p := by exact_mod_cast cut p pm
    exact div_nonneg (by norm_num) (by linarith)
  intro S sub u up ub
  let n := ⌊exp u⌋₊
  have np : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr up)
  have link : S ⊆ Nat.primesLE n := by
    intro p pm
    have pp := pr p (sub pm)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((Real.log_le_iff_le_exp
      (Nat.cast_pos.mpr pp.pos)).mp (ub p pm)),pp⟩
  have bn : log (n:ℝ) ≤ u := (Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (exp_pos u).le)
  calc
    _ ≤ 2001/1000*(∑ p ∈ S, log p / (p:ℝ)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p pm
      have pp := pr p (sub pm)
      have pl : (5000:ℝ) ≤ p := by exact_mod_cast cut p (sub pm)
      have pos : 0 < (p:ℝ)-2 := by linarith
      have a : 2/((p:ℝ)-2) ≤ (2001/1000)/(p:ℝ) := by
        rw [div_le_div_iff₀ pos (by linarith)]
        linarith
      unfold odds primeLog
      refine le_trans (mul_le_mul_of_nonneg_right a
        (log_nonneg (by exact_mod_cast pp.one_le : 1 ≤ (p:ℝ)))) (le_of_eq ?_)
      ring
    _ ≤ _ := by linarith [prime_mass link np]
end
end PairWeights647

/- The diagonal cost of the two-shift sieve, in unnormalised logarithmic units. -/
namespace PairWeights647
open Finset
noncomputable section

variable {P : Finset ℕ} {t h : ℕ → ℝ} {x : ℝ}

def charge (P : Finset ℕ) (t h : ℕ → ℝ) (x : ℝ) :=
  ∑ s ∈ support P t x, wt h s *
    ∑ p ∈ P,h p*((x-t p)*min (t p) (x-height t s)^2)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem moment_nonneg (E : Envelope P t h) (x : ℝ) (j : ℕ) :
    0 ≤ moment P t h x j := by
  refine sum_nonneg fun s sm => ?_
  obtain ⟨sub,le⟩ := inside.mp sm
  exact mul_nonneg (wt_nonneg E sub) (pow_nonneg (sub_nonneg.mpr le) j)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem unit_mass (xp : 0 ≤ x) (E : Envelope P t h) :
    1 ≤ moment P t h x 0 := by
  have em : ∅ ∈ support P t x := inside.mpr ⟨empty_subset _,by simpa [height]⟩
  have unit := single_le_sum (f := fun s => wt h s*(x-height t s)^0)
    (fun s (sm : s ∈ support P t x) => mul_nonneg (wt_nonneg E (inside.mp sm).1)
      (pow_nonneg (sub_nonneg.mpr (inside.mp sm).2) _)) em
  simpa [moment,wt] using unit

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem second_lower (big : 100000 ≤ x) (E : Envelope P t h) :
    x^2 * moment P t h x 0 ≤ 7 * moment P t h x 2 := by
  have xp : 0 ≤ x := by linarith
  have u := moment_nonneg E x 0
  have v := moment_nonneg E x 1
  have w := moment_nonneg E x 2
  have a : x * moment P t h x 0 ≤ 31/10 * moment P t h x 1 := by
    linarith only [first_recurrence E x,mul_le_mul_of_nonneg_right big u,v]
  have b : x * moment P t h x 1 ≤ 21/10 * moment P t h x 2 := by
    linarith only [second_recurrence E x,mul_le_mul_of_nonneg_right big v,w]
  linarith only [mul_le_mul_of_nonneg_left a xp,b,w]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem charge_bound (big : 100000 ≤ x) (E : Envelope P t h)
    (bound : ∀ p ∈ P,t p ≤ x) :
    charge P t h x ≤ 99/50*x*moment P t h x 2 := by
  have xp : 0 ≤ x := by linarith
  have total : charge P t h x ≤
      26/25*x^2*moment P t h x 1 - (x/9)*moment P t h x 2 := by
    unfold charge moment
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro s sm
    obtain ⟨sub,le⟩ := inside.mp sm
    have k := loss_bound E big bound (sub_nonneg.mpr le)
      (sub_le_self x (ht_nonneg E sub))
    linarith only [mul_le_mul_of_nonneg_left k (wt_nonneg E sub)]
  have v := moment_nonneg E x 1
  have w := moment_nonneg E x 2
  have m : x*moment P t h x 1 ≤ 2001/1000*moment P t h x 2 := by
    linarith only [second_recurrence E x,mul_le_mul_of_nonneg_right big v,w]
  linarith only [total,mul_le_mul_of_nonneg_left m xp,mul_nonneg xp w]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem prime_charge (big : 100000 ≤ x) (pr : ∀ p ∈ P,p.Prime)
    (cut : ∀ p ∈ P,5000 ≤ p) (bound : ∀ p ∈ P,primeLog p ≤ x) :
    x^2 * moment P primeLog odds x 0 ≤ 7 * moment P primeLog odds x 2 ∧
    x/100 * moment P primeLog odds x 2 ≤
      199/100*x*moment P primeLog odds x 2 - charge P primeLog odds x := by
  have E := prime_envelope pr cut
  exact ⟨second_lower big E,by linarith only [charge_bound big E bound]⟩
end
end PairWeights647

/- Insert a single fresh prime into a uniform progression estimate. -/
namespace PairSquare647
open Finset
open Weight647 (family refine_class family_size)
noncomputable section

def Fits (S : Finset ℕ) (f : ℕ → ℝ) (μ E : ℝ) : Prop :=
  ∀ (A N d c : ℕ), 0 < d → (∀ p ∈ S, d.Coprime p) →
    |(∑ n ∈ family A N d c, f n) - (N:ℝ)/d * μ| ≤ E

def onHit (p a b n : ℕ) := n%p = a ∨ n%p = b
instance hitTest (p a b n : ℕ) : Decidable (onHit p a b n) := by unfold onHit;infer_instance

variable {S : Finset ℕ} {f : ℕ → ℝ} {μ E : ℝ} {p a b : ℕ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem base : Fits ∅ (fun _ => 1) 1 2 := by
  intro A N d c dp _
  simpa using family_size dp A N c

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem refined (old : Fits S f μ E) (pp : p.Prime)
    (other : ∀ q ∈ S,q.Prime) (fr : p ∉ S)
    {A N d c k : ℕ} (dp : 0 < d) (free : ∀ q ∈ insert p S,d.Coprime q)
    (lt : k < p) :
    |(∑ n ∈ family A N d c, if n%p=k then f n else 0) - (N:ℝ)/d*μ/p| ≤ E := by
  have rel := free p (mem_insert_self ..)
  have cop : ∀ q ∈ S,(d*p).Coprime q := by
    intro q qm
    refine Nat.coprime_mul_iff_left.mpr ⟨free q (mem_insert_of_mem qm),?_⟩
    exact (Nat.coprime_primes pp (other q qm)).mpr (fun eq => fr (eq ▸ qm))
  have eq (n : ℕ) : n%p=k ↔ n ≡ k [MOD p] := by simp [Nat.ModEq,Nat.mod_eq_of_lt lt]
  simp_rw [eq]
  rw [← sum_filter,refine_class rel]
  have h := old A N (d*p) (Nat.chineseRemainder rel c k) (Nat.mul_pos dp pp.pos) cop
  rw [Nat.cast_mul,show (N:ℝ)/((d:ℝ)*p)*μ=(N:ℝ)/d*μ/p by ring] at h
  exact h

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem extend (old : Fits S f μ E) (pp : p.Prime)
    (other : ∀ q ∈ S,q.Prime) (fr : p ∉ S) (ab : a < b) (bp : b < p)
    {u v : ℝ} (up : |u| ≤ 1) (vp : |v| ≤ 1) :
    Fits (insert p S) (fun n => (if onHit p a b n then v else u)*f n)
      ((u+(v-u)*2/p)*μ) (5*E) := by
  intro A N d c dp free
  let H := family A N d c
  let T := ∑ n ∈ H, f n
  let R := fun k => ∑ n ∈ H, if n%p=k then f n else 0
  let M := (N:ℝ)/d*μ
  have t : |T-M| ≤ E := old _ _ _ _ dp (fun q qm => free q (mem_insert_of_mem qm))
  have r1 : |R a-M/p| ≤ E := refined old pp other fr dp free (ab.trans bp)
  have r2 : |R b-M/p| ≤ E := refined old pp other fr dp free bp
  have sz : |v-u| ≤ 2 := by linarith [abs_sub v u]
  have eq : (∑ n ∈ H, (if onHit p a b n then v else u)*f n) =
      u*T+(v-u)*(R a+R b) := by
    dsimp only [T,R]
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases e : n%p=a
    · have ne : n%p ≠ b := e ▸ ab.ne
      simp only [onHit,e,ab.ne,if_true,if_false,true_or]
      ring
    by_cases g : n%p=b
    · simp only [onHit,g,ab.ne',if_true,if_false,or_true]
      ring
    simp [onHit,e,g]
  have expan : (∑ n ∈ H, (if onHit p a b n then v else u)*f n) -
      (N:ℝ)/d*((u+(v-u)*2/p)*μ) =
      u*(T-M)+(v-u)*((R a-M/p)+(R b-M/p)) := by
    rw [eq]
    unfold M
    ring
  rw [expan]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  have sm : |(R a-M/p)+(R b-M/p)| ≤ 2*E := by
    linarith [abs_add_le (R a-M/p) (R b-M/p)]
  linarith only [mul_le_mul up t (abs_nonneg _) (by norm_num),
    mul_le_mul sz sm (abs_nonneg _) (by norm_num)]

end
end PairSquare647

/- Exact orthogonality for the residue model, with an arithmetic discrepancy bound. -/
namespace PairSquare647
open Finset PairWeights647
noncomputable section

def entry (a b p n : ℕ) : ℝ := if onHit p a b n then -1 else odds p
def basis (a b : ℕ) (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, entry a b p n
def diagonal (s r : Finset ℕ) : ℝ := if s=r then wt odds s else 0

variable {a b p : ℕ} {S : Finset ℕ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem odds_unit (large : 5000 ≤ p) : 0 ≤ odds p ∧ odds p ≤ 1 := by
  have hi : (5000:ℝ) ≤ p := by exact_mod_cast large
  have pos : 0 < (p:ℝ)-2 := by linarith
  exact ⟨div_nonneg (by norm_num) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem basis_erase (a b p n : ℕ) (s : Finset ℕ) :
    basis a b s n = (if p ∈ s then entry a b p n else 1) * basis a b (s.erase p) n := by
  by_cases pm : p ∈ s
  · rw [if_pos pm,mul_comm]
    exact (prod_erase_mul _ _ pm).symm
  rw [if_neg pm,one_mul,erase_eq_of_notMem pm]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem local_first (large : 5000 ≤ p) : odds p+(-1-odds p)*2/p = 0 := by
  have hi : (5000:ℝ) ≤ p := by exact_mod_cast large
  have np : (p:ℝ) ≠ 0 := by linarith
  have qp : (p:ℝ)-2 ≠ 0 := by linarith
  unfold odds
  field_simp
  ring

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem local_second (large : 5000 ≤ p) :
    odds p*odds p+(-1 * -1-odds p*odds p)*2/p = odds p := by
  have hi : (5000:ℝ) ≤ p := by exact_mod_cast large
  have np : (p:ℝ) ≠ 0 := by linarith
  have qp : (p:ℝ)-2 ≠ 0 := by linarith
  unfold odds
  field_simp
  ring

def pick (p : ℕ) (s r : Finset ℕ) (x : ℝ) :=
  (if p ∈ s then x else 1)*(if p ∈ r then x else 1)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem diagonal_step (s r : Finset ℕ) (large : 5000 ≤ p) :
    (pick p s r (odds p)+(pick p s r (-1)-pick p s r (odds p))*2/p)*
      diagonal (s.erase p) (r.erase p) = diagonal s r := by
  by_cases u : p ∈ s
  · by_cases v : p ∈ r
    · simp only [pick,if_pos u,if_pos v,local_second large]
      by_cases eq : s=r
      · subst r
        simp only [diagonal,if_true,wt]
        exact mul_prod_erase s odds u
      have no : s.erase p ≠ r.erase p := fun e => eq (by
        simpa only [insert_erase u,insert_erase v] using congrArg (insert p) e)
      simp [diagonal,eq,no]
    have ne : s ≠ r := fun e => v (e ▸ u)
    simp only [pick,if_pos u,if_neg v,mul_one,local_first large,zero_mul]
    simp [diagonal,ne]
  by_cases v : p ∈ r
  · have ne : s ≠ r := fun e => u (e ▸ v)
    simp only [pick,if_neg u,if_pos v,one_mul,local_first large,zero_mul]
    simp [diagonal,ne]
  simp [pick,u,v]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem pick_abs (s r : Finset ℕ) (p : ℕ) {x : ℝ} (h : |x| ≤ 1) :
    |pick p s r x| ≤ 1 := by
  unfold pick
  rw [abs_mul]
  apply mul_le_one₀
  · split <;> simp [h]
  · exact abs_nonneg _
  · split <;> simp [h]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem uniform (ab : a < b) (small : b ≤ 24)
    (pr : ∀ p ∈ S,p.Prime) (large : ∀ p ∈ S,5000 ≤ p)
    (s r : Finset ℕ) (ss : s ⊆ S) (rs : r ⊆ S) :
    Fits S (fun n => basis a b s n * basis a b r n)
      (diagonal s r) (2*5^S.card) := by
  induction S using Finset.induction_on generalizing s r with
  | empty =>
    have e : s=∅ := subset_empty.mp ss
    have d : r=∅ := subset_empty.mp rs
    subst s r
    simpa [basis,diagonal,wt] using base
  | @insert p S fr ih =>
    have cut := large p (mem_insert_self ..)
    have ps := pr p (mem_insert_self ..)
    have primes : ∀ q ∈ S,q.Prime := fun q qm => pr q (mem_insert_of_mem qm)
    have cut' : ∀ q ∈ S,5000 ≤ q := fun q qm => large q (mem_insert_of_mem qm)
    have remove (u : Finset ℕ) (sub : u ⊆ insert p S) : u.erase p ⊆ S := by
      intro q qm
      obtain ⟨ne,mem⟩ := mem_erase.mp qm
      exact (mem_insert.mp (sub mem)).resolve_left ne
    have below := ih primes cut' _ _ (remove s ss) (remove r rs)
    obtain ⟨opos,ob⟩ := odds_unit cut
    have h := extend below ps primes fr ab (by omega)
      (pick_abs s r p (show |odds p| ≤ 1 by rwa [abs_of_nonneg opos]))
      (pick_abs s r p (show |(-1:ℝ)| ≤ 1 by norm_num))
    have eq : (fun n => basis a b s n * basis a b r n) =
        fun n => (if onHit p a b n then pick p s r (-1) else pick p s r (odds p))*
          (basis a b (s.erase p) n * basis a b (r.erase p) n) := by
      funext n
      rw [basis_erase a b p n s,basis_erase a b p n r]
      by_cases hit : onHit p a b n <;> simp only [entry,hit,pick,if_true,if_false] <;> ring
    rw [diagonal_step s r cut] at h
    rw [eq,card_insert_of_notMem fr,pow_succ,show 2*(5^S.card*5:ℝ)=5*(2*5^S.card) by ring]
    exact h
end
end PairSquare647

/- Sum the orthogonality estimate over an arbitrary finite coefficient system. -/
namespace PairSquare647
open Finset PairWeights647
open Weight647 (family)
noncomputable section

abbrev System := Finset (Finset ℕ)
abbrev Coeff := Finset ℕ → ℝ
def poly (a b : ℕ) (U : System) (g : Coeff) (n : ℕ) :=
  ∑ s ∈ U,g s * basis a b s n
def norm (U : System) (g : Coeff) :=
  ∑ s ∈ U, (g s)^2 * wt odds s
def err (R m : ℕ) (x : ℝ) : ℝ := (R:ℝ)^2*x^2*(2*5^(m+m))

variable {a b m R : ℕ} {P : Finset ℕ} {U : System} {g : Coeff} {x : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem expand (a b : ℕ) (U : System) (g : Coeff) (F : Finset ℕ) :
    ∑ n ∈ F,(poly a b U g n)^2 =
    ∑ s ∈ U,∑ r ∈ U,g s*g r*(∑ n ∈ F,basis a b s n * basis a b r n) := by
  simp_rw [poly,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  exact sum_congr rfl (fun n _ => by ring)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem collapse (U : System) (g : Coeff) (C : ℝ) :
    C*norm U g = ∑ s ∈ U,∑ r ∈ U, g s*g r*(C*diagonal s r) := by
  unfold norm
  rw [mul_sum]
  apply sum_congr rfl
  intro s sm
  rw [sum_eq_single_of_mem s sm]
  · simp only [diagonal, if_true]
    ring
  intro r _ ne
  simp [diagonal,Ne.symm ne]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem square (ab : a < b) (small : b ≤ 24) (pr : ∀ p ∈ P,p.Prime)
    (large : ∀ p ∈ P,5000 ≤ p) (sub : ∀ s ∈ U, s ⊆ P)
    (length : ∀ s ∈ U,s.card ≤ m) (size : U.card ≤ R) (weight : ∀ s ∈ U,|g s| ≤ x)
    (A N d c : ℕ) (dp : 0 < d) (free : ∀ p ∈ P,d.Coprime p) :
    |(∑ n ∈ family A N d c,(poly a b U g n)^2) - (N:ℝ)/d*norm U g| ≤ err R m x := by
  let F := family A N d c
  let C := (N:ℝ)/d
  let cost := x^2*(2*5^(m+m))
  let Y (s r : Finset ℕ) := (∑ n ∈ F,basis a b s n * basis a b r n)
  have term (s : Finset ℕ) (sm : s ∈ U) (r : Finset ℕ) (rm : r ∈ U) :
      |g s*g r*Y s r-g s*g r*(C*diagonal s r)| ≤ cost := by
    have a1 := sub s sm
    have a2 := sub r rm
    have inside : s ∪ r ⊆ P := union_subset a1 a2
    have h := uniform ab small (S:=s ∪ r) (fun p pm => pr p (inside pm))
      (fun p pm => large p (inside pm)) s r subset_union_left subset_union_right A N d c dp
      (fun p pm => free p (inside pm))
    have h1 : |Y s r-C*diagonal s r| ≤ 2*5^(m+m) := h.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5)
        ((card_union_le ..).trans (Nat.add_le_add (length s sm) (length r rm)))) (by norm_num))
    have h2 : |g s*g r| ≤ x^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (weight _ sm) (weight _ rm) (abs_nonneg _) ((abs_nonneg _).trans (weight _ sm))
    rw [← mul_sub,abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg x)
  rw [expand,collapse,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have many : ∑ _s ∈ U,∑ _r ∈ U, cost ≤ err R m x := by
    simp only [sum_const,nsmul_eq_mul]
    rw [← mul_assoc,← sq]
    have non : 0 ≤ cost := by unfold cost;positivity
    have h : (U.card:ℝ)^2 ≤ (R:ℝ)^2 := by gcongr
    refine (mul_le_mul_of_nonneg_right h non).trans (le_of_eq ?_)
    unfold cost err
    ring
  refine le_trans ?_ many
  apply sum_le_sum
  intro s sm
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r rm => term s sm r rm)

end
end PairSquare647

/- Removing a prime from the support when either selected residue is forced. -/
namespace PairSquare647
open Finset PairWeights647
noncomputable section

abbrev rows (P : Finset ℕ) (x : ℝ) := support P primeLog x
def gap (x : ℝ) (s : Finset ℕ) := x-height primeLog s
def projected (x : ℝ) (p : ℕ) (s : Finset ℕ) := min (primeLog p) (gap x s)
def amp (a b : ℕ) (P : Finset ℕ) (x : ℝ) := poly a b (rows P x) (gap x)

variable {P : Finset ℕ} {p a b n : ℕ} {x : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem absent {s : Finset ℕ} (sm : s ∈ rows (P.erase p) x) : p ∉ s :=
  fun pm => notMem_erase p P ((inside.mp sm).1 pm)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
private theorem paired (e : Envelope P primeLog odds) (pm : p ∈ P) (x : ℝ) :
    rows P x = rows (P.erase p) x ∪
      ((rows (P.erase p) x).filter fun s => primeLog p ≤ gap x s).image (insert p) := by
  ext s
  constructor
  · intro sm
    by_cases h : p ∈ s
    · obtain ⟨mem,le,_,_⟩ := erase_data e sm h
      have other : s.erase p ∈ rows (P.erase p) x := by
        refine inside.mpr ⟨?_,(inside.mp mem).2⟩
        intro q qm
        exact mem_erase.mpr ⟨(mem_erase.mp qm).1,(inside.mp mem).1 qm⟩
      exact mem_union_right _ (mem_image.mpr ⟨s.erase p,mem_filter.mpr ⟨other,le⟩,insert_erase h⟩)
    obtain ⟨sub,le⟩ := inside.mp sm
    refine mem_union_left _ (inside.mpr ⟨?_,le⟩)
    intro q qm
    exact mem_erase.mpr ⟨fun eq => h (eq ▸ qm),sub qm⟩
  intro sm
  rcases mem_union.mp sm with lo|hi
  · obtain ⟨sub,le⟩ := inside.mp lo
    exact inside.mpr ⟨sub.trans (erase_subset ..),le⟩
  obtain ⟨u,um,rfl⟩ := mem_image.mp hi
  obtain ⟨mem,l⟩ := mem_filter.mp um
  obtain ⟨sub,_⟩ := inside.mp mem
  refine inside.mpr ⟨insert_subset pm (sub.trans (erase_subset ..)),?_⟩
  unfold gap height at l
  unfold height
  rw [sum_insert (absent mem)]
  linarith

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem forced (e : Envelope P primeLog odds) (pm : p ∈ P) (x : ℝ)
    (hit : onHit p a b n) :
    amp a b P x n = poly a b (rows (P.erase p) x) (projected x p) n := by
  let V := rows (P.erase p) x
  let T := V.filter (fun s => primeLog p ≤ gap x s)
  have sub : T ⊆ V := filter_subset ..
  have dis : Disjoint V (T.image (insert p)) := by
    apply disjoint_left.mpr
    intro s sm hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact absent sm (mem_insert_self ..)
  have inj : Set.InjOn (fun s : Finset ℕ => insert p s) (T : Set (Finset ℕ)) := by
    intro s sm u um eq
    simpa only [erase_insert (absent (sub sm)),erase_insert (absent (sub um))]
      using congrArg (fun t : Finset ℕ => t.erase p) eq
  unfold amp poly
  rw [paired e pm,sum_union dis,sum_image inj,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro s sm
  have fr := absent sm
  have hi : gap x (insert p s) = gap x s-primeLog p := by
    unfold gap height
    rw [sum_insert fr]
    ring
  have bi : basis a b (insert p s) n = -1 * basis a b s n := by
    unfold basis
    rw [prod_insert fr,show entry a b p n = -1 from if_pos hit]
  unfold projected
  split
  · rename_i le
    rw [hi,bi,min_eq_left le]
    ring
  · rename_i lt
    rw [min_eq_right (le_of_not_ge lt),add_zero]
end
end PairSquare647

/- Uniform arithmetic estimates for the main weight and every charged prime power. -/
namespace PairSquare647
open Finset PairWeights647
open Weight647 (family refine_class)
noncomputable section

structure Frame (P : Finset ℕ) (x : ℝ) (R m a b : ℕ) : Prop where
  ab : a < b
  small : b ≤ 24
  pr : ∀ p ∈ P,p.Prime
  large : ∀ p ∈ P,5000 ≤ p
  xp : 100000 ≤ x
  bound : ∀ p ∈ P,primeLog p ≤ x
  width : (rows P x).card ≤ R
  length : ∀ s ∈ rows P x,s.card ≤ m

def marginal (P : Finset ℕ) (x : ℝ) (p : ℕ) := norm (rows P x) (projected x p)
def main (P : Finset ℕ) (x : ℝ) := moment P primeLog odds x 2

variable {a b m R d : ℕ} {P : Finset ℕ} {x : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem unrestricted (set : Frame P x R m a b)
    (A N c : ℕ) (dp : 0 < d) (free : ∀ p ∈ P,d.Coprime p) :
    (N:ℝ)/d*main P x - err R m x ≤
      ∑ n ∈ family A N d c,(amp a b P x n)^2 := by
  have e := prime_envelope set.pr set.large
  have normeq : norm (rows P x) (gap x) = main P x := by
    unfold norm main moment
    exact sum_congr rfl (fun s _ => mul_comm ..)
  have w (s : Finset ℕ) (sm : s ∈ rows P x) : |gap x s| ≤ x := by
    obtain ⟨sub,hi⟩ := inside.mp sm
    unfold gap
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]
    exact sub_le_self _ (ht_nonneg e sub)
  have est := square set.ab set.small set.pr set.large
    (fun s sm => (inside.mp sm).1) set.length set.width w A N d c dp free
  rw [normeq] at est
  unfold amp
  linarith only [(abs_le.mp est).1]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem charged (set : Frame P x R m a b)
    (A N c : ℕ) (dp : 0 < d) (free : ∀ p ∈ P,d.Coprime p)
    {p k j : ℕ} (pm : p ∈ P) (side : k=a ∨ k=b) (jp : 0 < j) :
    (∑ n ∈ family A N d c,if n ≡ k [MOD p^j] then (amp a b P x n)^2 else 0) ≤
      (N:ℝ)/d/(p:ℝ)^j*marginal P x p + err R m x := by
  have e := prime_envelope set.pr set.large
  have rel := (free p pm).pow_right j
  let res := (Nat.chineseRemainder rel c k).val
  let V := rows (P.erase p) x
  have sub : V ⊆ rows P x := by
    intro s sm
    exact inside.mpr ⟨(inside.mp sm).1.trans (erase_subset ..),(inside.mp sm).2⟩
  have proj : (∑ n ∈ family A N d c,if n ≡ k [MOD p^j] then (amp a b P x n)^2 else 0) =
      ∑ n ∈ family A N (d*p^j) res, (poly a b V (projected x p) n)^2 := by
    rw [← sum_filter,refine_class rel]
    apply sum_congr rfl
    intro n nm
    have h : n ≡ k [MOD p^j] := by
      have q := (mem_filter.mp nm).2
      exact ((Nat.modEq_and_modEq_iff_modEq_mul rel).mpr q).2.trans
        (Nat.chineseRemainder rel c k).property.2
    have l : k < p := by
      have := set.large p pm
      have := set.small
      have := set.ab
      omega
    have hn : n%p=k := (show n%p=k%p from h.of_dvd (dvd_pow_self p jp.ne')).trans (Nat.mod_eq_of_lt l)
    have hit : onHit p a b n := side.imp (hn.trans ·) (hn.trans ·)
    exact congrArg (· ^ 2) (forced e pm x hit)
  have g (s : Finset ℕ) (sm : s ∈ V) : |projected x p s| ≤ x := by
    have pos := le_min (e.height p pm) (sub_nonneg.mpr (inside.mp sm).2)
    rw [abs_of_nonneg (show 0 ≤ projected x p s from pos)]
    exact le_trans (min_le_left ..) (set.bound p pm)
  have cop (q : ℕ) (qm : q ∈ P.erase p) : (d*p^j).Coprime q := by
    obtain ⟨ne,mem⟩ := mem_erase.mp qm
    exact Nat.coprime_mul_iff_left.mpr ⟨free q mem,
      ((Nat.coprime_primes (set.pr p pm) (set.pr q mem)).mpr ne.symm).pow_left j⟩
  have est := square set.ab set.small (P:=P.erase p)
    (fun q qm => set.pr q (mem_of_mem_erase qm)) (fun q qm => set.large q (mem_of_mem_erase qm))
    (fun s sm => (inside.mp sm).1) (fun s sm => set.length s (sub sm))
    ((card_le_card sub).trans set.width) g A N _ res (Nat.mul_pos dp (pow_pos (set.pr p pm).pos j)) cop
  have major : norm V (projected x p) ≤ marginal P x p :=
    sum_le_sum_of_subset_of_nonneg sub (fun s sm _ =>
      mul_nonneg (sq_nonneg _) (wt_nonneg e (inside.mp sm).1))
  rw [proj]
  rw [Nat.cast_mul,Nat.cast_pow,← div_div] at est
  have pos : 0 ≤ (N:ℝ)/d/(p:ℝ)^j := by positivity
  linarith only [(abs_le.mp est).2,mul_le_mul_of_nonneg_left major pos]
end
end PairSquare647

/- Every occurrence among the first five powers of a prime contributes one charge. -/
namespace PairCost647
open Finset PairWeights647 PairSquare647
open Weight647 (family)
noncomputable section

def hits (p k n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 5, if n ≡ k [MOD p^j] then 1 else 0
def side (P : Finset ℕ) (x : ℝ) (k n : ℕ) :=
  ∑ p ∈ P,(x-primeLog p)*hits p k n
def cost (P : Finset ℕ) (x : ℝ) (a b n : ℕ) := side P x a n + side P x b n
def keep (P : Finset ℕ) (x : ℝ) (a b : ℕ) (F : Finset ℕ) :=
  F.filter fun n => cost P x a b n < 199/100*x

variable {a b d R m : ℕ} {P : Finset ℕ} {x : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem nonneg (frame : Frame P x R m a b) (k n : ℕ) : 0 ≤ side P x k n :=
  sum_nonneg (fun p pm => mul_nonneg (sub_nonneg.mpr (frame.bound p pm))
    (sum_nonneg fun _ _ => by split <;> norm_num))

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem five {p : ℕ} (lp : 5000 ≤ p) :
    (∑ j ∈ Icc 1 5, 1/(p:ℝ)^j) ≤ odds p/2 := by
  have hi : (5000:ℝ) ≤ p := by exact_mod_cast lp
  have pos : 0 < (p:ℝ) := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have set : Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) := by decide
  have core : (∑ j ∈ Icc 1 5, 1/(p:ℝ)^j) * ((p:ℝ)-1) = 1-1/(p:ℝ)^5 := by
    rw [set]
    norm_num
    field_simp
    ring
  refine le_trans (b:=1/((p:ℝ)-1)) ?_ ?_
  · rw [le_div_iff₀ h1,core]
    exact sub_le_self _ (by positivity)
  unfold odds
  field_simp
  linarith

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem sum_charge (P : Finset ℕ) (x : ℝ) :
    (∑ p ∈ P, (x-primeLog p) * odds p * marginal P x p) = charge P primeLog odds x := by
  unfold charge marginal PairSquare647.norm projected gap
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro p _
  ring

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem single (frame : Frame P x R m a b) (A N c : ℕ) (dp : 0 < d)
    (free : ∀ p ∈ P,d.Coprime p) {p k : ℕ} (pm : p ∈ P) (which : k=a ∨ k=b) :
    (∑ n ∈ family A N d c,hits p k n * (amp a b P x n)^2) ≤
      (N:ℝ)/d*marginal P x p*(odds p/2)+5*err R m x := by
  have e := prime_envelope frame.pr frame.large
  have pos : 0 ≤ marginal P x p :=
    sum_nonneg fun s sm => mul_nonneg (sq_nonneg _) (wt_nonneg e (inside.mp sm).1)
  have per (j : ℕ) (jm : j ∈ Icc 1 5) :
      (∑ n ∈ family A N d c, (if n ≡ k [MOD p^j] then (1:ℝ) else 0) * (amp a b P x n)^2)
        ≤ (N:ℝ)/d*marginal P x p*(1/(p:ℝ)^j)+err R m x := by
    simp only [ite_mul,one_mul,zero_mul]
    refine (charged frame A N c dp free pm which (mem_Icc.mp jm).1).trans (le_of_eq ?_)
    ring
  unfold hits
  simp_rw [sum_mul]
  rw [sum_comm]
  have est := sum_le_sum per
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,show (Icc 1 5 : Finset ℕ).card = 5 from rfl] at est
  norm_num only [Nat.cast_ofNat] at est
  exact est.trans (add_le_add_left (mul_le_mul_of_nonneg_left (five (frame.large p pm))
    (mul_nonneg (by positivity) pos)) _)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem total (frame : Frame P x R m a b) (A N c : ℕ) (dp : 0 < d)
    (free : ∀ p ∈ P,d.Coprime p) {k : ℕ} (which : k=a ∨ k=b) :
    (∑ n ∈ family A N d c,side P x k n * (amp a b P x n)^2) ≤
      (N:ℝ)/d/2 * charge P primeLog odds x + P.card*(5*x*err R m x) := by
  unfold side
  simp_rw [sum_mul]
  rw [sum_comm,← sum_charge,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro p pm
  simp_rw [mul_assoc (x-primeLog p),← mul_sum]
  have l := mul_le_mul_of_nonneg_left (single frame A N c dp free pm which)
    (sub_nonneg.mpr (frame.bound p pm))
  have pos := (prime_envelope frame.pr frame.large).height p pm
  have en : 0 ≤ err R m x := by unfold err;positivity
  linarith only [l,mul_nonneg pos en]
end
end PairCost647

/- A charge below the cutoff forces at most four prime factors with multiplicity. -/
namespace PairCost647
open Finset PairWeights647 PairSquare647
open ArithmeticFunction.sigma
noncomputable section

def Complete (P : Finset ℕ) (x : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, primeLog p ≤ x → p ∈ P
def order (m : ℕ) := ∑ p ∈ m.primeFactors,m.factorization p
def trim (m : ℕ) := ∑ p ∈ m.primeFactors,min 5 (m.factorization p)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem from_trim {m : ℕ} (t : trim m < 5) : order m ≤ 4 := by
  have eq : order m = trim m := by
    apply sum_congr rfl
    intro p pm
    have le : min 5 (m.factorization p) ≤ trim m :=
      single_le_sum (f := fun q => min 5 (m.factorization q)) (fun _ _ => Nat.zero_le _) pm
    omega
  omega

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem short_order {m : ℕ} (pos : 0 < m) (low : order m ≤ 4) : σ 0 m ≤ 16 := by
  rw [ArithmeticFunction.sigma_zero_apply,Nat.card_divisors pos.ne']
  have exp (i : ℕ) : i+1 ≤ 2^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  calc
    _ ≤ ∏ p ∈ m.primeFactors, 2^m.factorization p :=
      prod_le_prod' (fun p _ => exp _)
    _ = 2^(order m) := prod_pow_eq_pow_sum ..
    _ ≤ 2^4 := Nat.pow_le_pow_right (by decide) low
    _ = 16 := by decide

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem distinct {m : ℕ} (low : order m ≤ 4) : m.primeFactors.card ≤ 4 := by
  refine le_trans ?_ low
  calc
    _ = ∑ _p ∈ m.primeFactors,1 := by simp
    _ ≤ _ := sum_le_sum fun p pm => Nat.pos_of_ne_zero (by
      simpa only [← Finsupp.mem_support_iff,Nat.support_factorization] using pm)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem logs {m : ℕ} (mp : 0 < m) :
    ∑ p ∈ m.primeFactors,(m.factorization p:ℝ)*primeLog p = Real.log m := by
  have ef : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ)^(m.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization mp.ne'
  conv_rhs => rw [ef,Real.log_prod (by
    intro p pm
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors pm).ne_zero))]
  simp_rw [Real.log_pow,primeLog]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem hit_count {n k p : ℕ} (low : k < n) (pr : p.Prime) :
    hits p k n = (↑(min 5 ((n-k).factorization p)) : ℝ) := by
  have nz := (Nat.sub_pos_of_lt low).ne'
  have eq (j : ℕ) : n ≡ k [MOD p^j] ↔ j ≤ (n-k).factorization p :=
    (show n ≡ k [MOD p^j] ↔ k ≡ n [MOD p^j] from ⟨fun z => z.symm,fun z => z.symm⟩).trans
      ((Nat.modEq_iff_dvd' low.le).trans (pr.pow_dvd_iff_le_factorization nz))
  have set : (Icc 1 5).filter (fun j => j ≤ (n-k).factorization p) =
      Icc 1 (min 5 ((n-k).factorization p)) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  unfold hits
  simp_rw [eq]
  rw [← sum_filter,set,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]

variable {P : Finset ℕ} {x : ℝ} {a b R r n k : ℕ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem paid (frame : Frame P x R r a b) (low : k < n) (ok : Complete P x (n-k)) :
    x*trim (n-k) ≤ Real.log (n-k:ℕ)+side P x k n := by
  let M := n-k
  let f := fun p => (x-primeLog p)*hits p k n
  have mp : 0 < M := Nat.sub_pos_of_lt low
  have nn (p : ℕ) (pm : p ∈ P) : 0 ≤ f p :=
    mul_nonneg (sub_nonneg.mpr (frame.bound p pm)) (sum_nonneg fun _ _ => by split <;> norm_num)
  have step (p : ℕ) (pm : p ∈ M.primeFactors) :
      x*(↑(min 5 (M.factorization p)) : ℝ) ≤
        (M.factorization p:ℝ)*primeLog p + if p ∈ P then f p else 0 := by
    have pr := Nat.prime_of_mem_primeFactors pm
    have pp : 0 ≤ primeLog p := Real.log_nonneg (by exact_mod_cast pr.one_le)
    have val : (↑(min 5 (M.factorization p)) : ℝ) ≤ (M.factorization p:ℝ) :=
      by exact_mod_cast min_le_right 5 (M.factorization p)
    split
    · unfold f
      rw [hit_count low pr]
      change _ ≤ _ + (x-primeLog p)*(↑(min 5 (M.factorization p)) : ℝ)
      linarith only [mul_le_mul_of_nonneg_right val pp]
    rename_i nm
    have big : x < primeLog p := lt_of_not_ge (fun h => nm (ok p pm h))
    linarith only [mul_le_mul_of_nonneg_right val pp,
      mul_le_mul_of_nonneg_right big.le (Nat.cast_nonneg (min 5 (M.factorization p)) : (0:ℝ) ≤ _)]
  have h := sum_le_sum step
  rw [sum_add_distrib,logs mp,← sum_filter] at h
  have sb : M.primeFactors.filter (fun p => p ∈ P) ⊆ P := fun p pm => (mem_filter.mp pm).2
  have c := sum_le_sum_of_subset_of_nonneg sb (fun p pm _ => nn p pm)
  unfold trim
  rw [Nat.cast_sum,mul_sum]
  exact h.trans (add_le_add_right c _)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem few (frame : Frame P x R r a b) (low : k < n) (ok : Complete P x (n-k))
    (size : Real.log n ≤ 301/100*x) (under : side P x k n < 199/100*x) :
    order (n-k) ≤ 4 := by
  refine from_trim ?_
  by_contra! fail
  have h := paid frame low ok
  have cmp : Real.log (n-k:ℕ) ≤ Real.log n :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.sub_pos_of_lt low)) (by exact_mod_cast Nat.sub_le n k)
  have pp : 0 ≤ x := by linarith [frame.xp]
  have atLeast : (5:ℝ) ≤ trim (n-k) := by exact_mod_cast fail
  linarith only [h,cmp,size,under,mul_le_mul_of_nonneg_left atLeast pp]
end
end PairCost647

/- A lower bound for the mass passing the two-position test, with the full error term. -/
namespace PairCost647
open Finset PairWeights647 PairSquare647
open ArithmeticFunction.sigma
open Weight647 (family)
noncomputable section

variable {a b d R r n : ℕ} {P : Finset ℕ} {x : ℝ}

def survived (P : Finset ℕ) (x : ℝ) (a b : ℕ) (F : Finset ℕ) :=
  ∑ n ∈ keep P x a b F,(amp a b P x n)^2

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem account (frame : Frame P x R r a b) (F : Finset ℕ) :
    199/100*x*(∑ n ∈ F,(amp a b P x n)^2) ≤
      (∑ n ∈ F,cost P x a b n * (amp a b P x n)^2) + 2*x*survived P x a b F := by
  unfold survived keep
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have pos : 0 ≤ cost P x a b n :=
    add_nonneg (nonneg frame a n) (nonneg frame b n)
  have xp : 0 ≤ x := by linarith [frame.xp]
  split
  · linarith only [mul_nonneg pos (sq_nonneg (amp a b P x n)),
      mul_nonneg xp (sq_nonneg (amp a b P x n))]
  · rename_i no
    simpa using mul_le_mul_of_nonneg_right (le_of_not_gt no) (sq_nonneg (amp a b P x n))

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem lower (frame : Frame P x R r a b) (A N c : ℕ) (dp : 0 < d)
    (free : ∀ p ∈ P,d.Coprime p) :
    (N:ℝ)/d*PairSquare647.main P x/100 ≤
      (10*(P.card:ℝ)+2)*err R r x + 2*survived P x a b (family A N d c) := by
  have xp : 0 < x := by linarith [frame.xp]
  have v := account frame (family A N d c)
  unfold cost at v
  simp_rw [add_mul,sum_add_distrib] at v
  have u := unrestricted frame A N c dp free
  have i := total frame A N c dp free (Or.inl rfl)
  have j := total frame A N c dp free (Or.inr rfl)
  have z := (prime_charge frame.xp frame.pr frame.large frame.bound).2
  have zz := mul_le_mul_of_nonneg_left z (show 0 ≤ (N:ℝ)/d by positivity)
  have en : 0 ≤ err R r x := by unfold err;positivity
  apply le_of_mul_le_mul_left _ xp
  unfold PairSquare647.main at u ⊢
  linarith only [v,i,j,zz,mul_le_mul_of_nonneg_left u xp.le,mul_nonneg xp.le en]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem passes (frame : Frame P x R r a b) (al : 14 ≤ a) (lo : 24 < n)
    (sa : Complete P x (n-a)) (sb : Complete P x (n-b))
    (size : Real.log n ≤ 301/100*x) (low : cost P x a b n < 199/100*x) :
    order (n-a) ≤ 4 ∧ order (n-b) ≤ 4 ∧ σ 0 (n-a) ≤ a+2 ∧ σ 0 (n-b) ≤ b+2 := by
  have l := frame.ab
  have right : b < n := frame.small.trans_lt lo
  have left := l.trans right
  unfold cost at low
  have i := few frame left sa size (by linarith [nonneg frame b n])
  have j := few frame right sb size (by linarith [nonneg frame a n])
  exact ⟨i,j,(short_order (Nat.sub_pos_of_lt left) i).trans (by omega),
    (short_order (Nat.sub_pos_of_lt right) j).trans (by omega)⟩
end
end PairCost647

/- The supported prime sets inject into the first R positive integers. -/
namespace PairMass647
open Finset PairWeights647 PairSquare647 Real
noncomputable section

def integer (s : Finset ℕ) := ∏ p ∈ s,p
def reciprocal (p : ℕ) : ℝ := (p:ℝ)⁻¹

variable {P s : Finset ℕ} {R m B : ℕ} {x : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem natural (pr : ∀ p ∈ P,p.Prime) (sub : s ⊆ P) :
    0 < integer s ∧ (integer s).primeFactors = s ∧
    log (integer s) = height primeLog s := by
  have pp : ∀ p ∈ s,p.Prime := fun p pm => pr p (sub pm)
  refine ⟨prod_pos (fun p pm => (pp p pm).pos), Nat.primeFactors_prod pp,?_⟩
  unfold integer
  rw [Nat.cast_prod, log_prod (fun p pm => Nat.cast_ne_zero.mpr (pp p pm).ne_zero)]
  rfl

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem number (pr : ∀ p ∈ P,p.Prime) (rp : 0 < R)
    (sm : s ∈ rows P (log R)) : integer s ∈ Icc 1 R := by
  obtain ⟨sub,le⟩ := inside.mp sm
  obtain ⟨pos,_,eq⟩ := natural pr sub
  have b := (log_le_log_iff (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr rp)).mp (eq.trans_le le)
  exact mem_Icc.mpr ⟨pos, Nat.cast_le.mp b⟩

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem unique (pr : ∀ p ∈ P,p.Prime) (x : ℝ) : Set.InjOn integer (rows P x) := by
  intro s sm t tm eq
  have i := (natural pr (inside.mp sm).1).2.1
  have j := (natural pr (inside.mp tm).1).2.1
  exact i.symm.trans ((congrArg Nat.primeFactors eq).trans j)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem width (pr : ∀ p ∈ P,p.Prime) (rp : 0 < R) :
    (rows P (log R)).card ≤ R := by
  have inc : (rows P (log R)).image integer ⊆ Icc 1 R := by
    intro z zm
    obtain ⟨s,sm,rfl⟩ := mem_image.mp zm
    exact number pr rp sm
  simpa only [card_image_of_injOn (unique pr _),Nat.card_Icc,Nat.add_sub_cancel] using card_le_card inc

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem length (pr : ∀ p ∈ P,p.Prime) (b : 1 < B) (cut : ∀ p ∈ P,B ≤ p)
    (sm : s ∈ rows P (log (↑(B^m:ℕ) : ℝ))) : s.card ≤ m := by
  have rp : 0 < B^m := pow_pos (by omega) _
  have ub := (mem_Icc.mp (number pr rp sm)).2
  have low : B^s.card ≤ integer s := by
    rw [← prod_const]
    exact prod_le_prod' fun p pm => cut p ((inside.mp sm).1 pm)
  exact (Nat.pow_le_pow_iff_right b).mp (low.trans ub)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem small (pr : ∀ p ∈ P,p.Prime) (rp : 0 < R) :
    (∑ s ∈ rows P (log R),wt reciprocal s) ≤ 1+log R := by
  have inc : (rows P (log R)).image integer ⊆ Icc 1 R := by
    intro z zm
    obtain ⟨s,sm,rfl⟩ := mem_image.mp zm
    exact number pr rp sm
  have h := sum_le_sum_of_subset_of_nonneg (f:=reciprocal) inc
    (fun z _ _ => by unfold reciprocal;positivity)
  rw [sum_image (unique pr _)] at h
  have eq (s : Finset ℕ) : reciprocal (integer s) = wt reciprocal s := by
    simp [reciprocal,integer,wt,prod_inv_distrib]
  simp_rw [eq] at h
  refine h.trans ?_
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,reciprocal] using
    harmonic_le_one_add_log R

end
end PairMass647

/- Control the unrestricted reciprocal product by its part up to R^6. -/
namespace PairMass647
open Finset Real PairWeights647 PairSquare647
noncomputable section

variable {P : Finset ℕ} {R : ℕ} {x : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem inverse_envelope (pr : ∀ p ∈ P,p.Prime) (cut : ∀ p ∈ P,5000 ≤ p) :
    Envelope P primeLog reciprocal := by
  have e := prime_envelope pr cut
  refine ⟨e.height,fun p _ => by unfold reciprocal;positivity,?_⟩
  intro S sub u up ub
  refine le_trans ?_ (e.mass S sub u up ub)
  apply sum_le_sum
  intro p pm
  have pl : (5000:ℝ) ≤ p := by exact_mod_cast cut p (sub pm)
  apply mul_le_mul_of_nonneg_right _ (e.height p (sub pm))
  unfold reciprocal odds
  rw [← one_div,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

def full (P : Finset ℕ) := ∑ s ∈ P.powerset, wt reciprocal s

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem average (e : Envelope P primeLog reciprocal) (big : 100000 ≤ x)
    (bound : ∀ p ∈ P,primeLog p ≤ x) :
    ∑ s ∈ P.powerset, wt reciprocal s * height primeLog s ≤ 3*x*full P := by
  let y := height primeLog P
  have all : support P primeLog y = P.powerset := by
    ext s
    rw [inside,mem_powerset]
    refine ⟨And.left,fun sub => ⟨sub,?_⟩⟩
    exact sum_le_sum_of_subset_of_nonneg sub (fun p pm _ => e.height p pm)
  have h := recurrence e y 0
  unfold moment at h
  rw [all] at h
  have lim (s : Finset ℕ) : (∑ p ∈ P,if primeLog p ≤ y-height primeLog s
      then reciprocal p * primeLog p * (y-height primeLog s-primeLog p)^0 else 0) ≤ 3*x := by
    refine le_trans (b:=∑ p ∈ P, reciprocal p * primeLog p) ?_ ?_
    · apply sum_le_sum
      intro p pm
      split
      · simp
      · exact mul_nonneg (e.pos p pm) (e.height p pm)
    linarith [e.mass P Subset.rfl x (by linarith) bound]
  have upper := sum_le_sum (s:=P.powerset) (fun s sm =>
    mul_le_mul_of_nonneg_left (lim s) (wt_nonneg e (mem_powerset.mp sm)))
  rw [← sum_mul] at upper
  simp only [zero_add,pow_one] at h
  have join := h.trans (add_le_add_right upper _)
  simp only [pow_zero,mul_one,mul_sub,sum_sub_distrib,← sum_mul] at join
  unfold full
  linarith only [join]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem truncate (e : Envelope P primeLog reciprocal) (big : 100000 ≤ x)
    (bound : ∀ p ∈ P,primeLog p ≤ x) :
    full P ≤ 2*(∑ s ∈ rows P (6*x),wt reciprocal s) := by
  have xp : 0 < x := by linarith
  have ave := average e big bound
  have eq : 6*x*full P ≤ (∑ s ∈ P.powerset,wt reciprocal s * height primeLog s) +
      6*x*(∑ s ∈ rows P (6*x),wt reciprocal s) := by
    unfold full rows support
    rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro s sm
    have sub := mem_powerset.mp sm
    have w := wt_nonneg e sub
    split
    · linarith only [mul_nonneg w (ht_nonneg e sub)]
    · rename_i a
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge a) w]
  apply le_of_mul_le_mul_left _ xp
  linarith only [ave,eq]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem small_product (pr : ∀ p ∈ P,p.Prime) (cut : ∀ p ∈ P,5000 ≤ p)
    (rp : 0 < R) (big : 100000 ≤ log R) (bound : ∀ p ∈ P,primeLog p ≤ log R) :
    ∏ p ∈ P,(1+reciprocal p) ≤ 13*log R := by
  rw [prod_one_add]
  have h := truncate (inverse_envelope pr cut) big bound
  have u := small pr (show 0 < R^6 from pow_pos rp _)
  rw [Nat.cast_pow,log_pow] at u
  norm_num only [Nat.cast_ofNat] at u
  change full P ≤ _
  linarith only [h,u,big]
end
end PairMass647

/- A telescoping bound on the Euler correction for two shifted forms. -/
namespace PairMass647
open Finset PairWeights647
noncomputable section

def extra (p : ℕ) : ℝ := ((p:ℝ)-1)^2/((p:ℝ)*(p-2:ℝ))

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem correction (P : Finset ℕ) {b : ℕ} (bp : 3 ≤ b) (cut : ∀ p ∈ P,b ≤ p) :
    ∏ p ∈ P,extra p ≤ ((b:ℝ)-1)/(b-2:ℝ) := by
  induction P using Finset.strongInductionOn generalizing b with
  | _ P ih =>
    have bc : (3:ℝ) ≤ b := by exact_mod_cast bp
    have bd : 0 < (b:ℝ)-2 := by linarith
    rcases P.eq_empty_or_nonempty with eq|ne
    · rw [eq,prod_empty,le_div_iff₀ bd]
      linarith
    let p := P.min' ne
    have pm : p ∈ P := min'_mem ..
    have low := cut p pm
    have lt (q : ℕ) (qm : q ∈ P.erase p) : p+1 ≤ q :=
      Nat.succ_le_of_lt (lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase qm)) (mem_erase.mp qm).1.symm)
    have smaller := ih _ (erase_ssubset pm) (by omega : 3 ≤ p+1) lt
    have lp : (b:ℝ) ≤ p := by exact_mod_cast low
    have h0 : 0 < (p:ℝ) := by linarith
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    rw [← mul_prod_erase P extra pm]
    have en : 0 ≤ extra p := div_nonneg (sq_nonneg _) (mul_nonneg h0.le h2.le)
    refine le_trans (mul_le_mul_of_nonneg_left smaller en) ?_
    calc
      _ = ((p:ℝ)-1)/(p-2:ℝ) := by
        rw [Nat.cast_add,Nat.cast_one,show (p:ℝ)+1-1=p by ring,show (p:ℝ)+1-2=p-1 by ring]
        unfold extra
        field_simp
      _ ≤ _ := by rw [div_le_div_iff₀ h2 bd];linarith

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem scalar {p : ℕ} (pl : 3 ≤ p) :
    1+odds p ≤ (1+reciprocal p)^2*(extra p)^3 := by
  have a : (3:ℝ) ≤ p := by exact_mod_cast pl
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have en : 0 ≤ extra p := div_nonneg (sq_nonneg _) (mul_nonneg h0.le h2.le)
  have h : (p:ℝ)/(p-1:ℝ) ≤ (1+reciprocal p)*extra p := by
    unfold reciprocal extra
    field_simp
    nlinarith
  calc
    _ = ((p:ℝ)/(p-1:ℝ))^2*extra p := by
      unfold odds extra
      field_simp
      ring
    _ ≤ ((1+reciprocal p)*extra p)^2*extra p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg h0.le h1.le) h 2) en
    _ = _ := by ring
end
end PairMass647

/- Uniform bounds on support length, cardinality and mass. -/
namespace PairMass647
open Finset Real PairWeights647 PairSquare647
noncomputable section

variable {P : Finset ℕ} {B R m a b : ℕ} {x : ℝ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem mass (pr : ∀ p ∈ P,p.Prime) (cut : ∀ p ∈ P,5000 ≤ p)
    (rp : 0 < R) (big : 100000 ≤ log R) (bound : ∀ p ∈ P,primeLog p ≤ log R) :
    moment P primeLog odds (log R) 0 ≤ 1352*(log R)^2 := by
  have e := prime_envelope pr cut
  have major := small_product pr cut rp big bound
  have ss : ∀ p ∈ P,3 ≤ p := fun p pm => le_trans (by decide) (cut p pm)
  have ce : (∏ p ∈ P,extra p) ≤ 2 := by
    simpa using (correction P (b:=3) le_rfl ss).trans (by norm_num : ((↑(3:ℕ):ℝ)-1)/(↑(3:ℕ)-2:ℝ) ≤ 2)
  have x0 : 0 ≤ ∏ p ∈ P,(1+reciprocal p) :=
    prod_nonneg (fun p _ => by unfold reciprocal;positivity)
  have y0 : 0 ≤ ∏ p ∈ P,extra p := by
    apply prod_nonneg
    intro p pm
    have t : (3:ℝ) ≤ p := by exact_mod_cast ss p pm
    exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  calc
    _ ≤ ∑ s ∈ P.powerset,wt odds s := by
      unfold moment support
      simp only [pow_zero,mul_one]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun s sm _ => wt_nonneg e (mem_powerset.mp sm))
    _ = ∏ p ∈ P,(1+odds p) := (prod_one_add P).symm
    _ ≤ ∏ p ∈ P,(1+reciprocal p)^2*(extra p)^3 := by
      exact prod_le_prod (fun p pm => add_nonneg zero_le_one (e.pos p pm)) fun p pm => scalar (ss p pm)
    _ = (∏ p ∈ P,(1+reciprocal p))^2 * (∏ p ∈ P,extra p)^3 := by
      rw [prod_mul_distrib,prod_pow,prod_pow]
    _ ≤ (13*log R)^2 * 2^3 := mul_le_mul (pow_le_pow_left₀ x0 major 2)
        (pow_le_pow_left₀ y0 ce 3) (pow_nonneg y0 _) (sq_nonneg _)
    _ = _ := by ring

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem frame (pr : ∀ p ∈ P,p.Prime) (cut : ∀ p ∈ P,B ≤ p) (bp : 5000 ≤ B)
    (rp : R=B^m) (big : 100000 ≤ log R) (bound : ∀ p ∈ P,p ≤ R)
    (ab : a < b) (small : b ≤ 24) : Frame P (log R) R m a b := by
  have pos : 0 < R := rp.symm ▸ pow_pos (by omega) _
  refine ⟨ab,small,pr,fun p pm => bp.trans (cut p pm),big,?_,width pr pos,?_⟩
  · intro p pm
    exact log_le_log (Nat.cast_pos.mpr (pr p pm).pos) (by exact_mod_cast bound p pm)
  intro s sm
  rw [rp] at sm
  exact length pr (by omega : 1 < B) cut sm

end
end PairMass647

/- Pay a factor of two per actual divisor prime, and otherwise retain the original weights. -/
namespace PairRetained647
open Finset PairWeights647 PairSquare647 PairCost647
noncomputable section

variable {P : Finset ℕ} {x : ℝ} {n a b R m : ℕ}

def parts (a b n : ℕ) := (n-a).primeFactors ∪ (n-b).primeFactors

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem miss (F : Frame P x R m a b) (lo : 24 < n) {p : ℕ} (pm : p ∈ P)
    (no : p ∉ parts a b n) : entry a b p n = odds p := by
  have low := F.large p pm
  have lt := F.small
  have less := F.ab
  have fact (k : ℕ) (kn : k ≤ 24) (hit : n%p=k) : p ∈ (n-k).primeFactors := by
    have he : k ≡ n [MOD p] := (Nat.mod_eq_of_lt (by omega : k < p)).trans hit.symm
    exact (F.pr p pm).mem_primeFactors ((Nat.modEq_iff_dvd' (by omega : k ≤ n)).mp he) (by omega)
  apply if_neg
  intro hit
  rcases hit with h|h
  · exact no (mem_union_left _ (fact a (by omega) h))
  · exact no (mem_union_right _ (fact b lt h))

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem abs_basis (F : Frame P x R m a b) (lo : 24 < n) {s : Finset ℕ} (sub : s ⊆ P) :
    |basis a b s n| ≤ wt odds (s \ parts a b n) := by
  let H := parts a b n
  have eq : (∏ p ∈ s \ H,entry a b p n) = wt odds (s \ H) := by
    exact prod_congr rfl (fun p pm => miss F lo (sub (mem_sdiff.mp pm).1) (mem_sdiff.mp pm).2)
  have bound : |∏ p ∈ s ∩ H,entry a b p n| ≤ 1 := by
    rw [abs_prod]
    apply prod_le_one (fun _ _ => abs_nonneg _)
    intro p pm
    obtain ⟨pos,up⟩ := odds_unit (F.large p (sub (mem_inter.mp pm).1))
    unfold entry
    split
    · norm_num
    rw [abs_of_nonneg pos]
    exact up
  have nn : 0 ≤ wt odds (s \ H) := wt_nonneg (prime_envelope F.pr F.large)
    ((sdiff_subset ..).trans sub)
  unfold basis
  rw [← prod_inter_mul_prod_sdiff s H,eq,abs_mul,abs_of_nonneg nn]
  exact mul_le_of_le_one_left nn bound

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem assign (F : Frame P x R m a b) (H : Finset ℕ) (length : H.card ≤ 8) :
    ∑ s ∈ rows P x, wt odds (s \ H) ≤ 256 * moment P primeLog odds x 0 := by
  let lift := fun s : Finset ℕ => (s \ H,s ∩ H)
  let T := rows P x ×ˢ H.powerset
  have E := prime_envelope F.pr F.large
  have inj : Set.InjOn lift (rows P x) := by
    intro s _ t _ eq
    simpa only [lift,sdiff_union_inter] using congrArg (fun q : Finset ℕ × Finset ℕ => q.1 ∪ q.2) eq
  have sub : (rows P x).image lift ⊆ T := by
    intro z zm
    obtain ⟨s,sm,rfl⟩ := mem_image.mp zm
    obtain ⟨sub,ht⟩ := inside.mp sm
    have le : height primeLog (s \ H) ≤ height primeLog s :=
      sum_le_sum_of_subset_of_nonneg (sdiff_subset ..) (fun p pm _ => E.height p (sub pm))
    exact mem_product.mpr ⟨inside.mpr ⟨(sdiff_subset ..).trans sub,le.trans ht⟩,
      mem_powerset.mpr inter_subset_right⟩
  have comp := sum_le_sum_of_subset_of_nonneg (f := fun z : Finset ℕ × Finset ℕ => wt odds z.1)
    sub (fun z zm _ => wt_nonneg E (inside.mp (mem_product.mp zm).1).1)
  rw [sum_image inj] at comp
  refine comp.trans ?_
  dsimp only [T]
  rw [sum_product]
  simp only [sum_const,card_powerset,nsmul_eq_mul,← mul_sum,moment,pow_zero,mul_one]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast (show 2^H.card ≤ 256 from Nat.pow_le_pow_right (by decide) length)
  · exact sum_nonneg (fun s sm => wt_nonneg E (inside.mp sm).1)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem point (F : Frame P x R m a b) (lo : 24 < n)
    (left : order (n-a) ≤ 4) (right : order (n-b) ≤ 4) :
    |amp a b P x n| ≤ 256*x*moment P primeLog odds x 0 := by
  have len : (parts a b n).card ≤ 8 :=
    (card_union_le ..).trans (Nat.add_le_add (distinct left) (distinct right))
  have xp : 0 ≤ x := by linarith [F.xp]
  have e := prime_envelope F.pr F.large
  unfold amp poly
  refine (abs_sum_le_sum_abs ..).trans ?_
  have a1 := mul_le_mul_of_nonneg_left (assign F (parts a b n) len) xp
  rw [mul_sum,mul_left_comm x (256:ℝ),← mul_assoc] at a1
  refine le_trans ?_ a1
  apply sum_le_sum
  intro s sm
  obtain ⟨sub,le⟩ := inside.mp sm
  rw [abs_mul,abs_of_nonneg (show 0 ≤ gap x s from sub_nonneg.mpr le)]
  exact mul_le_mul (sub_le_self _ (ht_nonneg e sub)) (abs_basis F lo sub) (abs_nonneg _) xp
end
end PairRetained647

/- Convert a lower bound on a sum of squares to a count at the expected logarithmic scale. -/
namespace PairRetained647
open Finset PairWeights647 PairSquare647 PairCost647
open Weight647 (family)
noncomputable section

variable {P : Finset ℕ} {x : ℝ} {n a b R m d : ℕ} {G : Finset ℕ}

def Ready (P : Finset ℕ) (x : ℝ) (a b : ℕ) (G : Finset ℕ) :=
  ∀ n ∈ G,24 < n ∧ Real.log n ≤ 301/100*x ∧
    Complete P x (n-a) ∧ Complete P x (n-b)
def Room (P : Finset ℕ) (R m d N : ℕ) :=
  200*7*(10*(P.card:ℝ)+2)*(R:ℝ)^2*(2*5^(m+m)) ≤ (N:ℝ)/d

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem upper (F : Frame P x R m a b) (small : 14 ≤ a) (ok : Ready P x a b G) :
    survived P x a b G ≤ (keep P x a b G).card*(256*x*moment P primeLog odds x 0)^2 := by
  have each (n : ℕ) (nm : n ∈ keep P x a b G) :
      (amp a b P x n)^2 ≤ (256*x*moment P primeLog odds x 0)^2 := by
    obtain ⟨mem,low⟩ := mem_filter.mp nm
    obtain ⟨lo,hi,aa,bb⟩ := ok n mem
    obtain ⟨i,j,_⟩ := passes F small lo aa bb hi low
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (point F lo i j) _
  simpa only [sum_const,nsmul_eq_mul,survived] using sum_le_sum each

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem absorb (F : Frame P x R m a b) {N : ℕ} (room : Room P R m d N) :
    (10*(P.card:ℝ)+2)*err R m x ≤ (N:ℝ)/d*PairSquare647.main P x/200 := by
  have e := prime_envelope F.pr F.large
  have xp : 0 ≤ x := by linarith [F.xp]
  have w := unit_mass xp e
  have h := second_lower F.xp e
  have u : x^2 ≤ 7*PairSquare647.main P x :=
    le_trans (le_mul_of_one_le_right (sq_nonneg _) w) h
  unfold Room at room
  unfold err
  have pos : 0 ≤ (N:ℝ)/d := by positivity
  linarith only [mul_le_mul_of_nonneg_right room (sq_nonneg x),mul_le_mul_of_nonneg_left u pos]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem simplify_count {Y Z U M K : ℝ} (xp : 0 < x) (uc : 1 ≤ U) (kp : 0 ≤ K)
    (mass : U ≤ 1352*x^2) (main : x^2*U ≤ 7*M)
    (lo : Y*M/200 ≤ 2*Z) (hi : Z ≤ K*(256*x*U)^2) :
    Y ≤ 10^12*x^2*K := by
  have up : 0 < U := by linarith
  have mp : 0 < M := by linarith [mul_pos (sq_pos_of_pos xp) up]
  have sq : x^2*U^2 ≤ 7*M*(1352*x^2) := by
    rw [pow_two U,← mul_assoc]
    exact mul_le_mul main mass up.le (by positivity)
  apply le_of_mul_le_mul_right _ mp
  linarith only [lo,hi,mul_le_mul_of_nonneg_left sq kp,
    mul_nonneg (mul_nonneg (sq_nonneg x) kp) mp.le]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem count (F : Frame P x R m a b) (small : 14 ≤ a)
    (mass : moment P primeLog odds x 0 ≤ 1352*x^2) (A N c : ℕ)
    (dp : 0 < d) (free : ∀ p ∈ P,d.Coprime p) (room : Room P R m d N)
    (ok : Ready P x a b (family A N d c)) :
    (N:ℝ)/d ≤ 10^12*x^2*(keep P x a b (family A N d c)).card := by
  have e := prime_envelope F.pr F.large
  have xp : 0 < x := by linarith [F.xp]
  exact simplify_count xp (unit_mass xp.le e) (Nat.cast_nonneg _) mass (second_lower F.xp e)
    (by
      have i := absorb F room
      have j := lower F A N c dp free
      unfold PairSquare647.main at i j
      linarith only [i,j]) (upper F small ok)

end
end PairRetained647

/- Simultaneous genuine passes in a progression with explicit size assumptions. -/
namespace PairRetained647
open Finset PairWeights647 PairSquare647 PairCost647
open Weight647 (family)
open ArithmeticFunction.sigma
noncomputable section

def pair (a b n : ℕ) := 24 < n ∧ order (n-a) ≤ 4 ∧ order (n-b) ≤ 4 ∧
  σ 0 (n-a) ≤ a+2 ∧ σ 0 (n-b) ≤ b+2

open Classical in
def success (a b : ℕ) (G : Finset ℕ) := G.filter (pair a b)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem joint {P : Finset ℕ} {R m a b d : ℕ}
    (F : Frame P (Real.log R) R m a b) (rp : 0 < R) (small : 14 ≤ a)
    (A N c : ℕ) (dp : 0 < d) (free : ∀ p ∈ P,d.Coprime p)
    (room : Room P R m d N) (ok : Ready P (Real.log R) a b (family A N d c)) :
    (N:ℝ)/d ≤ 10^12*(Real.log R)^2*(success a b (family A N d c)).card := by
  classical
  have mass := PairMass647.mass F.pr F.large rp F.xp F.bound
  have h := count F small mass A N c dp free room ok
  have sub : keep P (Real.log R) a b (family A N d c) ⊆ success a b (family A N d c) := by
    intro n nm
    obtain ⟨mem,low⟩ := mem_filter.mp nm
    obtain ⟨lo,hi,aa,bb⟩ := ok n mem
    exact mem_filter.mpr ⟨mem,lo,passes F small lo aa bb hi low⟩
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (by positivity))

end
end PairRetained647

/- An elementary choice of sieve level, prime range and interval. -/
namespace PairLate647
open Finset Real PairWeights647 PairSquare647 PairRetained647
noncomputable section

def base : ℕ := 2^4000
def R (m : ℕ) := 2^(4000*m)
def J (m : ℕ) := 12039*m
def X (m : ℕ) := 2^J m
def pool (d m : ℕ) := (Nat.primesLE (R m)).filter fun p => ¬ p ∣ d
def avoid (d c a b : ℕ) :=
  ∀ p : ℕ,p.Prime → p ∣ d → ¬ c ≡ a [MOD p] ∧ ¬ c ≡ b [MOD p]
def covered (d : ℕ) := ∀ p : ℕ,p.Prime → p < base → p ∣ d

variable {m d c a b p : ℕ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem in_pool : p ∈ pool d m ↔ p ≤ R m ∧ p.Prime ∧ ¬ p ∣ d := by
  simp only [pool,mem_filter,Nat.mem_primesLE,and_assoc]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem size_pool (d m : ℕ) : (pool d m).card ≤ R m := by
  have le : pool d m ⊆ Icc 1 (R m) := fun p pm =>
    mem_Icc.mpr ⟨(in_pool.mp pm).2.1.one_le,(in_pool.mp pm).1⟩
  simpa using card_le_card le

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem free (pm : p ∈ pool d m) : d.Coprime p :=
  ((in_pool.mp pm).2.1.coprime_iff_not_dvd.mpr (in_pool.mp pm).2.2).symm

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem log_level (m : ℕ) : log (R m) = 4000*(m:ℝ)*log 2 := by
  unfold R
  rw [Nat.cast_pow, log_pow]
  push_cast
  rfl

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem large (hm : 100 ≤ m) : 100000 ≤ log (R m) := by
  rw [log_level]
  have h : (100:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [Real.log_two_gt_d9]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem small (m : ℕ) : log (R m) ≤ (J m:ℝ)+1 := by
  rw [log_level]
  unfold J
  push_cast
  nlinarith [Real.log_two_lt_d9]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem make (hm : 100 ≤ m) (cover : covered d) (ab : a < b) (bp : b ≤ 24) :
    Frame (pool d m) (log (R m)) (R m) m a b := by
  have bsize : 5000 ≤ base := le_trans (by decide : 5000 ≤ 2^13)
    (Nat.pow_le_pow_right (by decide) (by decide : 13 ≤ 4000))
  have form : R m = base^m := (pow_mul ..)
  exact PairMass647.frame (fun p pm => (in_pool.mp pm).2.1)
    (fun p pm => le_of_not_gt fun lt => (in_pool.mp pm).2.2
      (cover p (in_pool.mp pm).2.1 lt)) bsize form (large hm)
    (fun p pm => (in_pool.mp pm).1) ab bp

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem endpoints {n : ℕ} (hm : 100 ≤ m) (seg : n ∈ Ico (X m) (X m+X m)) :
    24 < n ∧ log n ≤ 301/100 * log (R m) ∧
    n ∈ Ico (2^(J m/2)) (2^(J m+1)) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp seg
  have gt : 24 < J m := by unfold J;omega
  have np : 24 < n := lt_of_lt_of_le (gt.trans (J m).lt_two_pow_self) lo
  have up : n < 2^(J m+1) := by rw [pow_succ,mul_two];exact hi
  refine ⟨np,?_,mem_Ico.mpr ⟨le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_self _ _)) lo,up⟩⟩
  have h := log_le_log (Nat.cast_pos.mpr (by omega : 0 < n)) (Nat.cast_le.mpr up.le)
  rw [Nat.cast_pow,log_pow] at h
  rw [log_level]
  unfold J at h
  push_cast at h
  have hc : (100:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [Real.log_two_gt_d9]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem space (hm : 100 ≤ m) (hd : d ≤ m) (dp : 0 < d) :
    Room (pool d m) (R m) m d (X m) := by
  have huge : 33600*(R m)^3*5^(m+m)*d ≤ X m := by
    have dd := hd.trans m.lt_two_pow_self.le
    have f : 5^(m+m) ≤ 2^(3*(m+m)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have r : (R m)^3 = 2^(4000*m*3) := (pow_mul ..).symm
    calc
      _ ≤ 2^16*2^(4000*m*3)*2^(3*(m+m))*2^m := by
        rw [r]
        gcongr; first | assumption | decide
      _ ≤ _ := by
        rw [← pow_add,← pow_add,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold J
        omega
  have count : 10*(pool d m).card+2 ≤ 12*R m := by
    have := size_pool d m
    have pos : 0 < R m := by unfold R;positivity
    omega
  unfold Room
  rw [le_div_iff₀ (Nat.cast_pos.mpr dp)]
  norm_cast
  refine le_trans ?_ huge
  calc
    _ ≤ 200*7*(12*R m)*(R m)^2*(2*5^(m+m))*d := by gcongr
    _ = _ := by ring

end
end PairLate647

/- Every fixed admissible class with all small primes removed has the required counts. -/
namespace PairLate647
open Finset Real PairCost647 PairRetained647
open Weight647 (family)

noncomputable section

variable {m d c a b n k : ℕ}

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem complete_side (lt : k < n) (cg : n ≡ c [MOD d])
    (no : ∀ p : ℕ,p.Prime → p ∣ d → ¬ c ≡ k [MOD p]) (m : ℕ) :
    Complete (pool d m) (log (R m)) (n-k) := by
  intro p pm le
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
  have rp : 0 < R m := by unfold R;positivity
  have ub := (log_le_log_iff (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr rp)).mp le
  refine in_pool.mpr ⟨Nat.cast_le.mp ub,pr,?_⟩
  intro pd
  have eq : k ≡ n [MOD p] := (Nat.modEq_iff_dvd' lt.le).mpr dv
  exact no p pr pd (((cg.of_dvd pd).symm).trans eq.symm)

set_option maxRecDepth 6200 in
set_option maxHeartbeats 2800000 in
theorem prepared (hm : 100 ≤ m) (ab : a < b) (bp : b ≤ 24) (good : avoid d c a b) :
    Ready (pool d m) (log (R m)) a b (family (X m) (X m) d c) := by
  intro n nm
  obtain ⟨seg,cg⟩ := mem_filter.mp nm
  obtain ⟨lo,hi,_⟩ := endpoints hm seg
  exact ⟨lo,hi,complete_side (by omega) cg (fun p pp pd => (good p pp pd).1) m,
    complete_side (by omega) cg (fun p pp pd => (good p pp pd).2) m⟩

end
end PairLate647

namespace PairLate647
open Finset PairRetained647
open Weight647 (family)
open ArithmeticFunction.sigma
noncomputable section

/- The small-prime modulus need not be computed. For primes outside 120,
choose residue 1 since both differences 16 and 18 divide 120 squared. -/
theorem class_choice :
    ∃ d c : ℕ,0 < d ∧ covered d ∧ avoid d c 17 19 ∧ 120 ∣ d ∧ 120 ∣ c := by
  let S := (Nat.primesLE base).filter fun p => ¬ p ∣ 120
  let D := ∏ p ∈ S, p
  have pr (p : ℕ) (pm : p ∈ S) := Nat.prime_of_mem_primesLE (mem_filter.mp pm).1
  have pos : 0 < D := prod_pos fun p pm => (pr p pm).pos
  have co : Nat.Coprime 120 D := Nat.coprime_prod_right_iff.mpr fun p pm =>
    ((pr p pm).coprime_iff_not_dvd.mpr (mem_filter.mp pm).2).symm
  let z := Nat.chineseRemainder co 0 1
  have zero : 120 ∣ z.val := Nat.modEq_zero_iff_dvd.mp z.property.1
  refine ⟨120*D,z.val,Nat.mul_pos (by decide) pos,?_,?_,dvd_mul_right ..,zero⟩
  · intro p pp lt
    by_cases h : p ∣ 120
    · exact h.trans (dvd_mul_right ..)
    have pm : p ∈ S := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨lt.le,pp⟩,h⟩
    have dd : p ∣ D := dvd_prod_of_mem (fun q => q) pm
    exact dd.trans (dvd_mul_left ..)
  intro p pp dv
  rcases pp.dvd_mul.mp dv with h|h
  · have eq := Nat.modEq_zero_iff_dvd.mpr (h.trans zero)
    constructor
    · intro a
      exact pp.ne_one (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 120 17) h
        (Nat.modEq_zero_iff_dvd.mp (a.symm.trans eq)))
    intro b
    exact pp.ne_one (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 120 19) h
      (Nat.modEq_zero_iff_dvd.mp (b.symm.trans eq)))
  have one : z.val ≡ 1 [MOD p] := z.property.2.of_dvd h
  have no : ¬ p ∣ 120 := fun r => pp.ne_one (Nat.eq_one_of_dvd_coprimes co r h)
  constructor
  · intro a
    have l : p ∣ 17-1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 17)).mp (one.symm.trans a)
    exact no (pp.dvd_of_dvd_pow (l.trans (by decide : 17-1 ∣ 120^2)))
  intro b
  have l : p ∣ 19-1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 19)).mp (one.symm.trans b)
  exact no (pp.dvd_of_dvd_pow (l.trans (by decide : 19-1 ∣ 120^2)))

def goodBand (m : ℕ) := (Ico (X m) (X m+X m)).filter fun n =>
    120 ∣ n ∧ σ 0 (n-17) ≤ 19 ∧ σ 0 (n-19) ≤ 21

set_option maxHeartbeats 1900000 in
theorem population :
    ∃ C : ℕ,0 < C ∧ ∀ m : ℕ,C ≤ m → X m ≤ C*(m+1)^2*(goodBand m).card := by
  obtain ⟨d,c,dp,cov,ok,dd,dc⟩ := class_choice
  let C := d*10^12*4000^2+100+d
  refine ⟨C,by unfold C;positivity,?_⟩
  intro m hm
  have big : 100 ≤ m := by unfold C at hm;omega
  have large : d ≤ m := by unfold C at hm;omega
  have F := make big cov (by decide : 17 < 19) (by decide)
  have rp : 0 < R m := by unfold R;positivity
  have bound := joint F rp (by decide) (X m) (X m) c dp
    (fun _ pm => free pm) (space big large dp) (prepared big (by decide) (by decide) ok)
  have sub : success 17 19 (family (X m) (X m) d c) ⊆ goodBand m := by
    classical
    intro n nm
    obtain ⟨mem,_,_,_,i,j⟩ := mem_filter.mp nm
    obtain ⟨seg,cg⟩ := mem_filter.mp mem
    have mul := Nat.modEq_zero_iff_dvd.mp ((cg.of_dvd dd).trans (Nat.modEq_zero_iff_dvd.mpr dc))
    exact mem_filter.mpr ⟨seg,mul,i,j⟩
  have ratio : Real.log (R m) ≤ 4000*((m:ℝ)+1) := by
    rw [log_level]
    nlinarith [Real.log_two_lt_d9]
  have nn : 0 ≤ Real.log (R m) := Real.log_natCast_nonneg _
  have r : (X m:ℝ)/d ≤ 10^12*(4000*((m:ℝ)+1))^2*(goodBand m).card := by
    refine bound.trans ?_
    have := card_le_card sub
    gcongr
  have k := (div_le_iff₀ (Nat.cast_pos.mpr dp)).mp r
  have s : (X m:ℝ) ≤ ((d:ℝ)*10^12*4000^2)*((m:ℝ)+1)^2*(goodBand m).card :=
    k.trans (le_of_eq (by ring))
  have h : X m ≤ (d*10^12*4000^2)*(m+1)^2*(goodBand m).card := by exact_mod_cast s
  have inc : d*10^12*4000^2 ≤ C :=
    (Nat.le_add_right _ 100).trans (Nat.le_add_right _ d)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ inc))
end
end PairLate647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R5_H2_R2.H1 := by
  exact PairLate647.population
