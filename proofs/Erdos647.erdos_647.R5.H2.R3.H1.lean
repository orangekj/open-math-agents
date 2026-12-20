import OMAReductions.R_Erdos647_erdos_647_R5_H2_R3
import Mathlib

/-
A location-independent bound for passing the initial tests in the R5 window.
The last theorem, SquareSupply647.block, has the exact hypotheses of H1.

At H=2^(2v), a passing shift cannot have 2v+1 distinct incident primes.
Primes above H hit at most one of the chosen offsets. A finite residue model
bounds the probability of avoiding every high count. Two truncations control
the discrepancy with the arithmetic progression, using just CRT and counting.
The proof does not assume statistical independence of the actual integers.

The reciprocal product estimate and the variable exponential penalty keep
the leading exponent sharp. Stirling's bound saves a square root in the
single-position estimate. The final scale is L=2^u with v near log(1024wL).
The few centers too small for the entire prefix fit in one more error term.
-/

namespace Weight647
open Finset ArithmeticFunction.sigma
noncomputable section
def good (H : ℕ) (P : Finset ℕ) := ∀p∈P,p.Prime ∧ H < p
def family (A N d a : ℕ) := (Ico A (A+N)).filter (fun x=>x ≡ a [MOD d])
set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem linear_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℕ) :
    x^(t+1)+((t:ℝ)+1)*x^t*y ≤ (x+y)^(t+1) := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have step:=mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [←pow_succ] at step
    have rem : 0 ≤ ((t:ℝ)+1)*x^t*y^2:=by positivity
    push_cast
    simp only [pow_succ] at step ⊢
    linarith only [step,rem]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem increase {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℕ) :
    x^(t+1)/((t+1).factorial:ℝ)+y*(x^t/t.factorial) ≤ (x+y)^(t+1)/(t+1).factorial := by
  have h:=linear_term hx hy t
  rw [Nat.factorial_succ]
  push_cast
  have : 0 < (t.factorial:ℝ):=by positivity
  field_simp
  linarith only [h]

def Pass (H x : ℕ) := H < x ∧ ∀ k∈Icc 1 H,σ 0 (x-k) ≤ k+2
set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem prime_cost {m : ℕ} (mp : 0 < m) : 2^m.primeFactors.card ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply,Nat.card_divisors mp.ne']
  calc
    _ = ∏ _∈m.primeFactors,2:=by simp
    _ ≤ _:=by
      apply prod_le_prod'
      intro p pm
      obtain ⟨pr,dv,_⟩:=Nat.mem_primeFactors.mp pm
      have:=pr.factorization_pos_of_dvd mp.ne' dv
      omega

end
end Weight647
namespace Soft647
open Finset Real
open Weight647 (family good Pass)
open scoped Classical
noncomputable section
def reciprocal (P : Finset ℕ) := ∑ p∈P,(p:ℝ)⁻¹
def prefixSet (H A N d a : ℕ) := (family A (d*N) d a).filter (Pass H)
set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem exp_cap (n : ℕ) : exp (n:ℝ) ≤ (2:ℝ)^(2*n) := by
  rw [pow_mul]
  calc
    _ = exp 1 ^ n := by rw [←Real.exp_nat_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem drop_divisors {d H : ℕ} {P : Finset ℕ} (hl : 0 < H) (ok : good H P)
    (cost : d.primeFactors.card ≤ H) : reciprocal P ≤ reciprocal (P \ d.primeFactors)+1 := by
  have sub : P ∩ d.primeFactors ⊆ d.primeFactors := inter_subset_right
  have small : reciprocal (P ∩ d.primeFactors) ≤ 1 := by
    calc
      _ ≤ ∑ _p∈P ∩ d.primeFactors,(H:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p pm
        have := (ok p (mem_inter.mp pm).1).2
        gcongr
      _ = ((P ∩ d.primeFactors).card:ℝ) / H := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (card_le_card sub).trans cost)
  have split : P = (P \ d.primeFactors) ∪ (P ∩ d.primeFactors) := by ext;simp;tauto
  have dis : Disjoint (P \ d.primeFactors) (P ∩ d.primeFactors) := by
    rw [disjoint_left];intro p pm ph;exact (mem_sdiff.mp pm).2 (mem_inter.mp ph).2
  unfold reciprocal at small ⊢
  conv_lhs => rw [split,sum_union dis]
  exact add_le_add le_rfl small

end
end Soft647

/- Removing multiples one at a time, with the harmonic weights kept explicit. -/
namespace LogWindow647
open Finset Real Weight647
noncomputable section

def remain (Y : ℕ) (U : Finset ℕ) :=
  (Icc 1 Y).filter (fun i=>∀p∈U,¬p∣i)
def energy (Y : ℕ) (U : Finset ℕ) := ∑ i∈remain Y U,(i:ℝ)⁻¹

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem energy_nn (Y : ℕ) (U : Finset ℕ) : 0 ≤ energy Y U:=
  sum_nonneg (fun _ _=>by positivity)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem initial (Y : ℕ) : energy Y ∅ = (harmonic Y:ℝ):=by
  rw [harmonic_eq_sum_Icc]
  unfold energy remain
  simp

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem remove {p : ℕ} (pp : 0 < p) (Y : ℕ) (U : Finset ℕ) :
    (1-(p:ℝ)⁻¹)*energy Y U ≤ energy Y (insert p U) := by
  let S:=remain Y U
  have eq : remain Y (insert p U)=S.filter (fun x=>¬p∣x):=by
    ext i
    simp only [remain,mem_filter,forall_mem_insert,S]
    tauto
  have sub : S.filter (fun x=>p∣x) ⊆ S.image (fun i=>p*i) := by
    intro i im
    obtain ⟨m,dv⟩:=mem_filter.mp im
    obtain ⟨bd,g⟩:=mem_filter.mp m
    obtain ⟨lo,hi⟩:=mem_Icc.mp bd
    obtain ⟨j,rfl⟩:=dv
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
    · exact Nat.pos_of_ne_zero (fun no=>by rw [no,mul_zero] at lo;omega)
    · exact (Nat.le_mul_of_pos_left j pp).trans hi
    · exact fun q qm d=>g q qm (dvd_mul_of_dvd_right d _)
  have cost : (∑ i∈S.filter (fun x=>p∣x),(i:ℝ)⁻¹) ≤ (p:ℝ)⁻¹*energy Y U:=by
    calc
      _ ≤ ∑ i∈S.image (fun j=>p*j),(i:ℝ)⁻¹:=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
      _ = _:=by
        rw [sum_image (fun a _ b _ e=>Nat.eq_of_mul_eq_mul_left pp e)]
        unfold energy
        rw [mul_sum]
        exact sum_congr rfl (fun j _=>by simp [mul_comm])
  have h:=sum_filter_add_sum_filter_not S (fun i=>p∣i) (fun i=>(i:ℝ)⁻¹)
  unfold energy at cost ⊢
  rw [eq]
  unfold S at *
  linarith only [cost,h]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem telescope (Y : ℕ) {H : ℕ} (hp : 1 ≤ H) :
    (harmonic Y:ℝ) ≤ H*energy Y (Icc 2 H) := by
  induction H, hp using Nat.le_induction with
  | base=>
    rw [show Icc 2 1=(∅ : Finset ℕ) by decide,initial]
    simp
  | succ k hk ih=>
    have e : Icc 2 (k+1)=insert (k+1) (Icc 2 k):=by
      ext x
      simp only [mem_Icc,mem_insert];omega
    have step:=remove (by omega : 0 < k+1) Y (Icc 2 k)
    have next:=mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (↑(k+1):ℝ))
    have eq : ((↑(k+1):ℝ))*(1-((↑(k+1):ℝ))⁻¹)=k:=by
      rw [mul_sub,mul_one,mul_inv_cancel₀ (by positivity)]
      push_cast;ring
    rw [←mul_assoc,eq] at next
    rw [e]
    exact ih.trans next

def pool (H Y : ℕ) := (Icc (H+1) Y).filter Nat.Prime
set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem good_pool (H Y : ℕ) : good H (pool H Y):=by
  intro p pm
  obtain ⟨rng,pr⟩:=mem_filter.mp pm
  exact ⟨pr,(mem_Icc.mp rng).1⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem exhausted {Y H : ℕ} (yp : 1 ≤ Y) :
    energy Y (pool H Y ∪ Icc 2 H)=1:=by
  have all : remain Y (pool H Y ∪ Icc 2 H)={1}:=by
    ext i
    rw [remain,mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨il,iu⟩,test⟩
      by_contra ne
      obtain ⟨q,qr,div⟩:=Nat.exists_prime_and_dvd ne
      have qu:=(Nat.le_of_dvd il div).trans iu
      apply test q _ div
      rcases le_or_gt q H with sm|lg
      · exact mem_union_right _ (mem_Icc.mpr ⟨qr.two_le,sm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨lg,qu⟩,qr⟩)
    · intro one
      subst i
      refine ⟨⟨le_rfl,yp⟩,?_⟩
      intro p pm dvd
      have:=Nat.dvd_one.mp dvd
      rcases mem_union.mp pm with ha|ha
      · exact (good_pool H Y p ha).1.ne_one this
      · have:=(mem_Icc.mp ha).1
        omega
  unfold energy
  rw [all]
  simp

end
end LogWindow647

/- A prime chooses a single offset or none. Only the residue model uses independent primes. -/
namespace Occupancy647
open Finset
noncomputable section

abbrev Counts := ℕ → ℕ
abbrev Test := Counts → ℝ

def bump (i : ℕ) (c : Counts) : Counts := fun k => if k = i then c k + 1 else c k

def Uses (s : Finset ℕ) (f : Test) := ∀ c z : Counts, (∀ k∈s, c k = z k) → f c = f z
def UnitTest (f : Test) := ∀ c, 0 ≤ f c ∧ f c ≤ 1

def step (I : Finset ℕ) (q : ℝ) (f : Test) (c : Counts) : ℝ :=
  f c + q * ∑ k∈I, (f (bump k c) - f c)

def model (I : Finset ℕ) : List ℕ → Test → Test
  | [], f => f
  | p :: P, f => step I (p : ℝ)⁻¹ (model I P f)

def bern : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], g => g
  | p :: P, g => fun n => bern P g n + (p:ℝ)⁻¹ * (bern P g (n+1) - bern P g n)

def Valid (I : Finset ℕ) (P : List ℕ) := ∀ p∈P, I.card < p

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem step_form (I : Finset ℕ) (q : ℝ) (f : Test) (c : Counts) :
    step I q f c = (1-q*I.card)*f c + q*∑ k∈I, f (bump k c) := by
  rw [step, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem step_order {I : Finset ℕ} {p : ℕ} (h : I.card < p) {f g : Test}
    (le : ∀ c, f c ≤ g c) (c : Counts) :
    step I (p:ℝ)⁻¹ f c ≤ step I (p:ℝ)⁻¹ g c := by
  have pos : 0 < p := by omega
  have lo : 0 ≤ 1-(p:ℝ)⁻¹*I.card := by
    rw [inv_mul_eq_div]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast h.le))
  rw [step_form, step_form]
  exact add_le_add (mul_le_mul_of_nonneg_left (le c) lo)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le _) (by positivity))

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem model_order {I : Finset ℕ} {P : List ℕ} (v : Valid I P)
    {f g : Test} (le : ∀ c, f c ≤ g c) (c : Counts) : model I P f c ≤ model I P g c := by
  induction P generalizing c with
  | nil => exact le c
  | cons p P ih =>
    exact step_order (v p (by simp)) (ih (fun a ha => v a (List.mem_cons_of_mem _ ha))) c

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem model_const (I : Finset ℕ) (P : List ℕ) (r : ℝ) :
    model I P (fun _ => r) = fun _ => r := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    funext c
    simp [model, ih, step]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem model_unit {I : Finset ℕ} {P : List ℕ} {f : Test}
    (v : Valid I P) (u : UnitTest f) : UnitTest (model I P f) := by
  intro c
  have l := model_order v (f:=fun _ => 0) (g:=f) (fun z => (u z).1) c
  have h := model_order v (f:=f) (g:=fun _ => 1) (fun z => (u z).2) c
  rw [model_const] at l h
  exact ⟨l,h⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem model_sub (I : Finset ℕ) (P : List ℕ) (f g : Test) :
    model I P (fun c => f c - g c) = fun c => model I P f c - model I P g c := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    funext c
    simp only [model, ih, step_form, sum_sub_distrib]
    ring

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem model_uses {s : Finset ℕ} {f : Test} (h : Uses s f) (I : Finset ℕ) (P : List ℕ) :
    Uses s (model I P f) := by
  induction P with
  | nil => exact h
  | cons p P ih =>
    intro c z eq
    simp only [model, step_form, ih c z eq]
    congr 2
    apply sum_congr rfl
    intro k _
    apply ih
    intro j jm
    simp only [bump, eq j jm]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem trim {s I : Finset ℕ} {f : Test} (sub : s ⊆ I) (h : Uses s f) (q : ℝ) (c : Counts) :
    step I q f c = step s q f c := by
  unfold step
  rw [sum_subset sub (f:=fun k => f (bump k c) - f c) (by
    intro k _ km
    exact sub_eq_zero.mpr (h _ _ fun j jm => if_neg (show j ≠ k from fun e => km (e ▸ jm))))]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem bern_order {p : ℕ} (pos : 0 < p) {x y u v : ℝ} (h : x ≤ u) (g : y ≤ v) :
    x + (p:ℝ)⁻¹*(y-x) ≤ u + (p:ℝ)⁻¹*(v-u) := by
  have low : (1:ℝ) ≤ p := by exact_mod_cast pos
  have w : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ low)
  linarith only [mul_le_mul_of_nonneg_left h w, mul_le_mul_of_nonneg_left g
    (show 0 ≤ (p:ℝ)⁻¹ by positivity)]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem bern_nonneg {P : List ℕ} (pos : ∀ p∈P, 0 < p) {g : ℕ → ℝ} (nn : ∀ n, 0 ≤ g n)
    (n : ℕ) : 0 ≤ bern P g n := by
  induction P generalizing n with
  | nil => exact nn n
  | cons p P ih =>
    have h := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    simpa only [bern, sub_self, mul_zero, add_zero] using
      bern_order (pos p (by simp)) (h n) (h (n+1))

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem bern_shape {P : List ℕ} (pos : ∀ p∈P, 0 < p) {g : ℕ → ℝ}
    (mg : Monotone g ∨ Antitone g) : Monotone (bern P g) ∨ Antitone (bern P g) := by
  induction P with
  | nil => exact mg
  | cons p P ih =>
    have hp := pos p (by simp)
    rcases ih (fun a ha => pos a (List.mem_cons_of_mem _ ha)) with mo|an
    · exact Or.inl fun _ _ e => bern_order hp (mo e) (mo (Nat.succ_le_succ e))
    · exact Or.inr fun _ _ e => bern_order hp (an e) (an (Nat.succ_le_succ e))

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem bern_compl (P : List ℕ) (g : ℕ → ℝ) (n : ℕ) :
    bern P (fun i => 1-g i) n = 1-bern P g n := by
  induction P generalizing n with
  | nil => rfl
  | cons p P ih =>
    simp only [bern, ih]
    ring

end
end Occupancy647

/- The upper product inequalities for both monotonicity directions, including zero factors. -/
namespace Occupancy647
open Finset
noncomputable section

def diff (s : Finset ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i∈s, (y i-x i) * ∏ j∈s.erase i, x j

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem diff_insert {s : Finset ℕ} {i : ℕ} (fresh : i∉s) (x y : ℕ → ℝ) :
    diff (insert i s) x y = (y i-x i)*(∏ j∈s, x j) + x i * diff s x y := by
  unfold diff
  rw [sum_insert fresh,erase_insert fresh,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k km
  have ne : i ≠ k := fun e => fresh (e.symm ▸ km)
  rw [erase_insert_of_ne ne,prod_insert (show i∉s.erase k from fun h => fresh (mem_of_mem_erase h))]
  ring

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem tangent (s : Finset ℕ) (x y : ℕ → ℝ) (nn : ∀ i, 0 ≤ x i)
    (sign : (∀ i, x i ≤ y i) ∨ (∀ i, y i ≤ x i)) {q : ℝ} (qp : 0 ≤ q)
    (zn : ∀ i, 0 ≤ x i + q*(y i-x i)) :
    (∏ j∈s,x j) + q*diff s x y ≤ ∏ j∈s,(x j+q*(y j-x j)) := by
  induction s using Finset.induction_on with
  | empty => simp [diff]
  | @insert i s fr ih =>
    let z (j : ℕ) := x j+q*(y j-x j)
    have extra : 0 ≤ q*(y i-x i)*((∏ j∈s,z j)-(∏ j∈s,x j)) := by
      rcases sign with up|down
      · apply mul_nonneg (mul_nonneg qp (sub_nonneg.mpr (up i)))
        exact sub_nonneg.mpr (prod_le_prod (fun j _ => nn j)
          (fun j _ => le_add_of_nonneg_right (mul_nonneg qp (sub_nonneg.mpr (up j)))))
      · apply mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos qp (sub_nonpos.mpr (down i)))
        exact sub_nonpos.mpr (prod_le_prod (fun j _ => zn j) (fun j _ =>
          add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos qp (sub_nonpos.mpr (down j)))))
    rw [prod_insert fr,prod_insert fr,diff_insert fr]
    unfold z at extra
    linarith only [mul_le_mul_of_nonneg_left ih (nn i),extra]

def checks (s : Finset ℕ) (g : ℕ → ℝ) (c : Counts) : ℝ := ∏ k∈s, g (c k)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem checks_uses (s : Finset ℕ) (g : ℕ → ℝ) : Uses s (checks s g) := by
  intro c z eq
  exact prod_congr rfl fun k km => congrArg g (eq k km)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem bump_checks {s : Finset ℕ} {k : ℕ} (km : k∈s) (g : ℕ → ℝ) (c : Counts) :
    checks s g (bump k c) - checks s g c =
      (g (c k+1)-g (c k)) * ∏ j∈s.erase k,g (c j) := by
  have same : (∏ j∈s.erase k,g (bump k c j)) = ∏ j∈s.erase k,g (c j) :=
    prod_congr rfl fun j jm => congrArg g (if_neg (mem_erase.mp jm).1)
  unfold checks
  rw [← mul_prod_erase _ (fun j => g (bump k c j)) km,
      ← mul_prod_erase _ (fun j => g (c j)) km,same,sub_mul]
  simp [bump]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem product_step (s : Finset ℕ) {p : ℕ} (hp : 0 < p)
    {g : ℕ → ℝ} (nn : ∀ n, 0 ≤ g n) (mo : Monotone g ∨ Antitone g) (c : Counts) :
    step s (p:ℝ)⁻¹ (checks s g) c ≤
      checks s (fun n => g n + (p:ℝ)⁻¹*(g (n+1)-g n)) c := by
  let x (j : ℕ) := g (c j)
  let y (j : ℕ) := g (c j+1)
  have sgn : (∀ j,x j ≤ y j) ∨ (∀ j,y j ≤ x j) := by
    rcases mo with h|h
    · exact Or.inl (fun j => h (Nat.le_succ (c j)))
    · exact Or.inr (fun j => h (Nat.le_succ (c j)))
  have zn (j : ℕ) : 0 ≤ x j + (p:ℝ)⁻¹*(y j-x j) := by
    simpa only [sub_self,mul_zero,add_zero] using bern_order hp (nn (c j)) (nn (c j+1))
  have d : (∑ k∈s,(checks s g (bump k c)-checks s g c)) = diff s x y :=
    sum_congr rfl fun _ km => bump_checks km _ _
  unfold step
  rw [d]
  exact tangent s x y (fun j => nn _) sgn (by positivity) zn

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem product_bound {s I : Finset ℕ} (sub : s ⊆ I) {P : List ℕ} (v : Valid I P)
    {g : ℕ → ℝ} (nn : ∀ n, 0 ≤ g n) (mo : Monotone g ∨ Antitone g) (c : Counts) :
    model I P (checks s g) c ≤ checks s (bern P g) c := by
  induction P generalizing c with
  | nil => exact le_rfl
  | cons p P ih =>
    have hp := v p (by simp)
    have vt : Valid I P := fun q qm => v q (List.mem_cons_of_mem _ qm)
    have pos : ∀ q∈P,0 < q := fun q qm => lt_of_le_of_lt (Nat.zero_le _) (vt q qm)
    apply (step_order hp (ih vt) c).trans
    rw [trim sub (checks_uses _ _)]
    exact product_step s (by omega : 0 < p) (bern_nonneg pos nn) (bern_shape pos mo) c

def high (b n : ℕ) : ℝ := if b ≤ n then 1 else 0
def low (b n : ℕ) : ℝ := 1-high b n
def rho (P : List ℕ) (b : ℕ) := bern P (high b) 0

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem high_unit (b n : ℕ) : 0 ≤ high b n ∧ high b n ≤ 1 := by
  unfold high
  split <;> norm_num

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem high_mono (b : ℕ) : Monotone (high b) := by
  intro n m le
  unfold high
  split_ifs <;> first | norm_num1; done | omega

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem rho_unit {I : Finset ℕ} {P : List ℕ} (v : Valid I P) (b : ℕ) :
    0 ≤ rho P b ∧ rho P b ≤ 1 := by
  have pos : ∀ p∈P, 0 < p := fun p pm => lt_of_le_of_lt (Nat.zero_le _) (v p pm)
  have l := bern_nonneg pos (fun n => (high_unit b n).1) 0
  have u := bern_nonneg pos (g:=fun n => 1-high b n)
    (fun n => sub_nonneg.mpr (high_unit b n).2) 0
  rw [bern_compl] at u
  exact ⟨l,sub_nonneg.mp u⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem high_bound {s I : Finset ℕ} (sub : s ⊆ I) {P : List ℕ} (v : Valid I P) (b : ℕ) :
    model I P (checks s (high b)) 0 ≤ rho P b ^ s.card := by
  have h := product_bound sub v (fun n => (high_unit b n).1) (Or.inl (high_mono b)) 0
  simpa only [checks, Pi.zero_apply,prod_const,rho] using h

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem low_bound {s I : Finset ℕ} (sub : s ⊆ I) {P : List ℕ} (v : Valid I P) (b : ℕ) :
    model I P (checks s (low b)) 0 ≤ (1-rho P b) ^ s.card := by
  have mo : Antitone (low b) := fun _ _ h => sub_le_sub_left (high_mono b h) _
  have h := product_bound sub v (g:=low b) (fun n => sub_nonneg.mpr (high_unit b n).2)
    (Or.inr mo) 0
  have eq : bern P (low b) 0 = 1-rho P b := bern_compl P (high b) 0
  simpa only [checks, Pi.zero_apply,prod_const,eq] using h
end
end Occupancy647

/- A simultaneous expansion of the arithmetic sum and its residue model. -/
namespace Occupancy647
open Finset
open Weight647 (family family_size refine_class good)
noncomputable section

def tally (P : List ℕ) (x : ℕ) (c : Counts) : Counts :=
  fun k => c k + (P.toFinset.filter (fun p => x%p = k)).card

def total (A N d a : ℕ) (P : List ℕ) (f : Test) (c : Counts) : ℝ :=
  ∑ x∈family A N d a, f (tally P x c)

def delta (I : Finset ℕ) (A N d a : ℕ) (P : List ℕ) (f : Test) (c : Counts) :=
  total A N d a P f c - (N:ℝ)/d * model I P f c

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem tally_cons {p : ℕ} {P : List ℕ} (fresh : p∉P) (x : ℕ) (c : Counts) :
    tally (p::P) x c = tally P x (bump (x%p) c) := by
  funext k
  have fr : p ∉ P.toFinset.filter (fun q => x%q = k) := by simp [fresh]
  unfold tally
  rw [List.toFinset_cons,filter_insert]
  by_cases eq : x%p = k
  · rw [if_pos eq,card_insert_of_notMem fr]
    simp only [bump, eq, if_true]
    omega
  · rw [if_neg eq]
    simp [bump,Ne.symm eq]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem tally_uses {s : Finset ℕ} {f : Test} (h : Uses s f) (x : ℕ) (P : List ℕ) :
    Uses s (fun z => f (tally P x z)) := by
  intro c z eq
  exact h _ _ fun k km => congrArg (· + _) (eq k km)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem pointwise {s : Finset ℕ} {f : Test} {p : ℕ} {P : List ℕ}
    (h : Uses s f) (small : ∀ k∈s,k < p) (fresh : p∉P) (x : ℕ) (c : Counts) :
    f (tally (p::P) x c) = f (tally P x c) +
      ∑ k∈s,if x ≡ k [MOD p] then f (tally P x (bump k c))-f (tally P x c) else 0 := by
  rw [tally_cons fresh]
  have eq : (∑ k∈s,if x ≡ k [MOD p] then f (tally P x (bump k c))-f (tally P x c) else 0) =
    ∑ k∈s,if x%p = k then f (tally P x (bump k c))-f (tally P x c) else 0 := by
    apply sum_congr rfl
    intro k km
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (small k km)]
  rw [eq,sum_ite_eq]
  split
  · ring
  · rename_i nm
    rw [add_zero]
    exact tally_uses h x P _ _ fun j jm => if_neg (show j ≠ x%p from fun e => nm (e ▸ jm))

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem total_step {s : Finset ℕ} {f : Test} {p d : ℕ} {P : List ℕ}
    (h : Uses s f) (small : ∀ k∈s,k < p) (fresh : p∉P) (cp : d.Coprime p)
    (A N a : ℕ) (c : Counts) :
    total A N d a (p::P) f c = total A N d a P f c +
      ∑ k∈s, (total A N (d*p) (Nat.chineseRemainder cp a k) P f (bump k c) -
        total A N (d*p) (Nat.chineseRemainder cp a k) P f c) := by
  unfold total
  simp_rw [pointwise h small fresh]
  rw [sum_add_distrib,sum_comm (s:=family A N d a)]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [←sum_filter,refine_class cp,sum_sub_distrib]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem delta_step {s I : Finset ℕ} {f : Test} {p d : ℕ} {P : List ℕ}
    (sub : s ⊆ I) (h : Uses s f) (small : ∀ k∈s,k < p) (fresh : p∉P) (cp : d.Coprime p)
    (A N a : ℕ) (c : Counts) :
    delta I A N d a (p::P) f c = delta I A N d a P f c +
      ∑ k∈s, (delta I A N (d*p) (Nat.chineseRemainder cp a k) P f (bump k c) -
        delta I A N (d*p) (Nat.chineseRemainder cp a k) P f c) := by
  unfold delta
  rw [total_step h small fresh cp,model,trim sub (model_uses h _ _),step,
      mul_add,←mul_assoc ((N:ℝ)/d) (p:ℝ)⁻¹,←div_eq_mul_inv,←div_mul_eq_div_div,←Nat.cast_mul,
      mul_sum,add_sub_add_comm]
  congr 1
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem delta_sub (I : Finset ℕ) (A N d a : ℕ) (P : List ℕ) (f g : Test) (c : Counts) :
    delta I A N d a P (fun z => f z - g z) c =
      delta I A N d a P f c - delta I A N d a P g c := by
  unfold delta total
  rw [model_sub,sum_sub_distrib]
  ring

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem zero_order {I : Finset ℕ} {d : ℕ} {P : List ℕ} {f : Test}
    (dp : 0 < d) (v : Valid I P) (u : UnitTest f) (A N a : ℕ) (c : Counts) :
    |delta I A N d a P f c| ≤ (N:ℝ)/d + 2 := by
  have left : 0 ≤ total A N d a P f c := sum_nonneg (fun x _ => (u _).1)
  have right : total A N d a P f c ≤ (family A N d a).card := by
    simpa [total] using sum_le_sum (s:=family A N d a) (fun x _ => (u (tally P x c)).2)
  have side := (abs_le.mp (family_size dp A N a)).2
  obtain ⟨lo,hi⟩ := model_unit v u c
  have scale : 0 ≤ (N:ℝ)/d := by positivity
  have lower := mul_nonneg scale lo
  have upper := mul_le_mul_of_nonneg_left hi scale
  unfold delta
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Occupancy647

/- A comparison for arbitrary bounded tests on at most R of the offsets. -/
namespace Occupancy647
open Finset
open Weight647 (family family_size good linear_term increase)
open Soft647 (reciprocal)
noncomputable section

def fuel (R : ℕ) (P : List ℕ) := 2*(R:ℝ)*reciprocal P.toFinset

def budget (N d R : ℕ) (P : List ℕ) (t : ℕ) : ℝ :=
  (N:ℝ)/d * (fuel R P ^ t / t.factorial) + 2*(1+2*(R:ℝ)*P.length)^t

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem fuel_nonneg (R : ℕ) (P : List ℕ) : 0 ≤ fuel R P := by
  unfold fuel reciprocal
  positivity

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem budget_nonneg (N d R : ℕ) (P : List ℕ) (t : ℕ) : 0 ≤ budget N d R P t := by
  have := fuel_nonneg R P
  unfold budget
  positivity

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem budget_step {p : ℕ} {P : List ℕ} (fresh : p∉P) (N d R t : ℕ) :
    budget N d R P (t+1) + 2*R*budget N (d*p) R P t ≤ budget N d R (p::P) (t+1) := by
  let y := 2*(R:ℝ)*(p:ℝ)⁻¹
  have yp : 0 ≤ y := by unfold y; positivity
  have first := mul_le_mul_of_nonneg_left (increase (fuel_nonneg R P) yp t)
    (show 0 ≤ (N:ℝ)/d by positivity)
  have eq : (N:ℝ)/d*y = 2*R*((N:ℝ)/(d*p)) := by
    unfold y
    rw [div_mul_eq_div_div]
    simp only [div_eq_mul_inv]
    ring
  let x : ℝ := 1+2*(R:ℝ)*P.length
  have xp : 0 ≤ x := by unfold x; positivity
  have second := linear_term xp (show 0 ≤ 2*(R:ℝ) by positivity) t
  have side : 0 ≤ (t:ℝ)*x^t*(R:ℝ) := by positivity
  have sm : fuel R (p::P) = fuel R P + y := by
    unfold fuel reciprocal y
    rw [List.toFinset_cons,sum_insert (by simpa using fresh : p∉P.toFinset)]
    ring
  have addcard : 1+2*(R:ℝ)*(p::P).length = x+2*R := by
    rw [List.length_cons]; push_cast; unfold x; ring
  unfold budget
  rw [sm,addcard,Nat.cast_mul]
  have conv := congrArg (fun u : ℝ => u*(fuel R P ^ t/t.factorial)) eq
  change (N:ℝ)/d*(fuel R P ^ (t+1)/(t+1).factorial)+2*x^(t+1) +
      2*R*((N:ℝ)/((d:ℝ)*p)*(fuel R P ^ t/t.factorial)+2*x^t) ≤ _
  linarith only [first,second,side,conv]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem empty_estimate {d : ℕ} (dp : 0 < d) {f : Test} (u : UnitTest f)
    (I : Finset ℕ) (A N a R t : ℕ) (c : Counts) :
    |delta I A N d a [] f c| ≤ budget N d R [] t := by
  have tc (x : ℕ) : tally [] x c = c := by funext j; simp [tally]
  have eq : delta I A N d a [] f c =
      (((family A N d a).card:ℝ)-(N:ℝ)/d)*f c := by
    simp [delta,total,model,tc,sub_mul]
  rw [eq,abs_mul,abs_of_nonneg (u c).1]
  apply (mul_le_mul (family_size dp A N a) (u c).2 (u c).1 (by norm_num)).trans
  have := fuel_nonneg R []
  unfold budget
  simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, one_pow, mul_one]
  exact le_add_of_nonneg_left (by positivity)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem valid_of_good {H : ℕ} {I : Finset ℕ} {P : List ℕ}
    (win : I ⊆ Icc 1 H) (ok : good H P.toFinset) : Valid I P := by
  have sz := card_le_card win
  rw [Nat.card_Icc,Nat.add_sub_cancel] at sz
  exact fun p pm => sz.trans_lt (ok p (List.mem_toFinset.mpr pm)).2

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem estimate {H d R : ℕ} {I s : Finset ℕ} {P : List ℕ} {f : Test}
    (win : I ⊆ Icc 1 H) (ok : good H P.toFinset) (nd : P.Nodup)
    (dp : 0 < d) (free : ∀ p∈P,d.Coprime p) (sub : s ⊆ I) (size : s.card ≤ R)
    (u : UnitTest f) (h : Uses s f) (A N a t : ℕ) (c : Counts) :
    |delta I A N d a P f c| ≤ budget N d R P t := by
  induction P generalizing d a t c with
  | nil => exact empty_estimate dp u _ _ _ _ _ _ _
  | cons p P ih =>
    obtain ⟨fr,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨pr,hp⟩ := ok p (by simp)
    have cp := free p (by simp)
    have st : good H P.toFinset := fun q qm => ok q (by simp [qm])
    have cop : ∀ q∈P,d.Coprime q := fun q qm => free q (List.mem_cons_of_mem _ qm)
    have pcop : ∀ q∈P,(d*p).Coprime q := by
      intro q qm
      exact (cop q qm).mul_left ((Nat.coprime_primes pr (st q (List.mem_toFinset.mpr qm)).1).mpr
        (fun eq => fr (eq.symm ▸ qm)))
    cases t with
    | zero =>
      simpa [budget] using zero_order dp (valid_of_good win ok) u A N a c
    | succ t =>
      let D (k : ℕ) := delta I A N (d*p) (Nat.chineseRemainder cp a k) P f
      let w (k : ℕ) := D k (bump k c) - D k c
      let B := budget N (d*p) R P t
      have bn : 0 ≤ B := budget_nonneg ..
      have each (k : ℕ) (_ : k∈s) : |w k| ≤ B+B := by
        apply (abs_sub _ _).trans
        exact add_le_add (ih st nt (Nat.mul_pos dp pr.pos) pcop _ _ _)
          (ih st nt (Nat.mul_pos dp pr.pos) pcop _ _ _)
      have sums := (abs_sum_le_sum_abs w s).trans (sum_le_sum each)
      rw [sum_const,nsmul_eq_mul] at sums
      have mx : |∑ k∈s, w k| ≤ 2*R*B := by
        apply sums.trans
        have cr : (s.card:ℝ) ≤ R := by exact_mod_cast size
        linarith only [mul_le_mul_of_nonneg_right cr bn]
      have sl : ∀ k∈s,k < p := fun k km => (mem_Icc.mp (win (sub km))).2.trans_lt hp
      rw [delta_step sub h sl fr cp]
      apply (abs_add_le _ _).trans
      exact (add_le_add (ih st nt dp cop _ _ _) mx).trans (budget_step fr N d R t)
end
end Occupancy647

/- Signed truncation in the offset variable. The dimensional error only involves R offsets. -/
namespace Occupancy647
open Finset
open Weight647 (family good increase linear_term)
noncomputable section

def mixed (b : ℕ) (S J : Finset ℕ) (c : Counts) :=
  checks S (high b) c * checks J (low b) c

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem low_unit (b n : ℕ) : 0 ≤ low b n ∧ low b n ≤ 1 :=
  ⟨sub_nonneg.mpr (high_unit b n).2, sub_le_self _ (high_unit b n).1⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem mixed_bound (b : ℕ) (S J : Finset ℕ) (c : Counts) :
    0 ≤ mixed b S J c ∧ mixed b S J c ≤ checks S (high b) c := by
  have hn : 0 ≤ checks S (high b) c := prod_nonneg fun _ _ => (high_unit _ _).1
  have ln : 0 ≤ checks J (low b) c := prod_nonneg fun _ _ => (low_unit _ _).1
  have lu : checks J (low b) c ≤ 1 :=
    prod_le_one (fun _ _ => (low_unit _ _).1) (fun _ _ => (low_unit _ _).2)
  exact ⟨mul_nonneg hn ln,mul_le_of_le_one_right hn lu⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem mixed_split {S J : Finset ℕ} {i : ℕ} (fs : i∉S) (fj : i∉J) (b : ℕ) :
    mixed b S (insert i J) = fun c => mixed b S J c - mixed b (insert i S) J c := by
  funext c
  simp only [mixed,checks,prod_insert fs,prod_insert fj,low]
  ring

def cost (n q B : ℝ) (s j r : ℕ) :=
  n*q^s*((j*q)^r / (r.factorial:ℝ)) + ((j:ℝ)+1)^r*B

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem cost_step {n q B : ℝ} (np : 0 ≤ n) (qp : 0 ≤ q) (bp : 0 ≤ B)
    (s j r : ℕ) :
    cost n q B s j (r+1) + cost n q B (s+1) j r ≤ cost n q B s (j+1) (r+1) := by
  have lead := mul_le_mul_of_nonneg_left
    (increase (show 0 ≤ (j:ℝ)*q by positivity) qp r)
    (show 0 ≤ n*q^s by positivity)
  have err := mul_le_mul_of_nonneg_right
    (linear_term (show 0 ≤ (j:ℝ)+1 by positivity) (show (0:ℝ) ≤ 1 by norm_num) r) bp
  have rem : 0 ≤ (r:ℝ)*((j:ℝ)+1)^r*B := by positivity
  unfold cost
  rw [Nat.cast_add,Nat.cast_one,add_mul (j:ℝ) 1 q,one_mul,pow_succ q]
  linarith only [lead,err,rem]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem signed_zero {I S : Finset ℕ} {P : List ℕ} (sub : S ⊆ I) (v : Valid I P)
    (A N d a b : ℕ) (J : Finset ℕ) {B : ℝ} (bp : 0 ≤ B) :
    -delta I A N d a P (mixed b S J) 0 ≤ cost ((N:ℝ)/d) (rho P b) B S.card J.card 0 := by
  have m := (model_order v (f:=mixed b S J) (g:=checks S (high b))
    (fun c => (mixed_bound b S J c).2) 0).trans (high_bound sub v b)
  have h := mul_le_mul_of_nonneg_left m (show 0 ≤ (N:ℝ)/d by positivity)
  have pos : 0 ≤ total A N d a P (mixed b S J) 0 :=
    sum_nonneg fun _ _ => (mixed_bound _ _ _ _).1
  unfold delta cost
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,one_mul]
  linarith only [h,pos,bp]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem signed {H d R : ℕ} {I : Finset ℕ} {P : List ℕ}
    (win : I ⊆ Icc 1 H) (ok : good H P.toFinset) (nd : P.Nodup)
    (dp : 0 < d) (free : ∀ p∈P,d.Coprime p) (A N a t b : ℕ) {S J : Finset ℕ}
    (si : S ⊆ I) (ji : J ⊆ I) (dis : Disjoint S J) (r : ℕ) (cap : S.card+r ≤ R) :
    (-1:ℝ)^r * (-delta I A N d a P (mixed b S J) 0) ≤
      cost ((N:ℝ)/d) (rho P b) (budget N d R P t) S.card J.card r := by
  have v := valid_of_good win ok
  have bp := budget_nonneg N d R P t
  have qp := (rho_unit v b).1
  induction J using Finset.induction_on generalizing S r with
  | empty =>
    cases r with
    | zero => simpa only [pow_zero,one_mul] using signed_zero si v A N d a b ∅ bp
    | succ r =>
      have u : UnitTest (checks S (high b)) := fun c =>
        ⟨prod_nonneg (fun _ _ => (high_unit _ _).1),
          prod_le_one (fun _ _ => (high_unit _ _).1) (fun _ _ => (high_unit _ _).2)⟩
      have e := estimate win ok nd dp free si (by omega : S.card ≤ R) u (checks_uses _ _) A N a t 0
      have exactEvent : mixed b S ∅ = checks S (high b) := by funext c; simp [mixed,checks]
      rw [exactEvent]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_neg]
      simpa [cost] using e
  | @insert i J fj ih =>
    cases r with
    | zero => simpa only [pow_zero,one_mul] using signed_zero si v A N d a b (insert i J) bp
    | succ r =>
      have fs : i∉S := fun im => disjoint_left.mp dis im (mem_insert_self ..)
      have ji' : J ⊆ I := (subset_insert i J).trans ji
      have ds : Disjoint S J := disjoint_left.mpr fun _ sm jm =>
        disjoint_left.mp dis sm (mem_insert_of_mem jm)
      have di : Disjoint (insert i S) J := by
        apply disjoint_left.mpr
        intro k km jm
        rcases mem_insert.mp km with e|sm
        · exact fj (e ▸ jm)
        · exact disjoint_left.mp ds sm jm
      have si' : insert i S ⊆ I := insert_subset (ji (mem_insert_self ..)) si
      have l := ih si ji' ds (r+1) cap
      have h := ih si' ji' di r (by rw [card_insert_of_notMem fs]; omega)
      rw [card_insert_of_notMem fs] at h
      have rhs := (add_le_add l h).trans
        (cost_step (by positivity) qp bp S.card J.card r)
      rw [mixed_split fs fj,delta_sub,card_insert_of_notMem fj]
      apply le_trans _ rhs
      rw [pow_succ]
      exact le_of_eq (by ring)

end
end Occupancy647

/- A finite progression bound for the original problem, with two separate truncation orders. -/
namespace Occupancy647
open Finset
open Weight647 (family Pass prime_cost good)
open Soft647 (prefixSet)
open scoped Classical
noncomputable section

def allowance (N K r t : ℕ) (P : List ℕ) (b : ℕ) : ℝ :=
  let q := rho P b
  (N:ℝ)*((1-q)^K + (K*q)^r / (r.factorial:ℝ)) +
    ((K:ℝ)+1)^r*((N:ℝ)*(fuel r P^t / t.factorial) + 2*(1+2*(r:ℝ)*P.length)^t)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem test_bound {H d r : ℕ} {I : Finset ℕ} {P : List ℕ}
    (win : I ⊆ Icc 1 H) (ok : good H P.toFinset) (nd : P.Nodup) (dp : 0 < d)
    (free : ∀ p∈P,d.Coprime p) (ord : Odd r) (A N a t b : ℕ) :
    total A (d*N) d a P (checks I (low b)) 0 ≤ allowance N I.card r t P b := by
  have sg := signed (R:=r) win ok nd dp free A (d*N) a t b
    (empty_subset I) (Subset.rfl : I ⊆ I) (disjoint_empty_left _ ) r (by simp)
  have exactEvent : mixed b ∅ I = checks I (low b) := by funext c; simp [mixed,checks]
  have dp' : (0:ℝ) < d := by positivity
  unfold delta cost budget at sg
  rw [exactEvent,card_empty,ord.neg_one_pow,Nat.cast_mul,mul_div_cancel_left₀ _ dp'.ne',
    pow_zero,mul_one] at sg
  have hi := low_bound (Subset.rfl : I ⊆ I) (valid_of_good win ok) b
  unfold allowance
  dsimp only
  linarith only [sg,mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ N by positivity)]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem pass_tally {H x b : ℕ} {P : List ℕ} (ok : good H P.toFinset)
    (threshold : H+2 < 2^b) (pass : Pass H x) {k : ℕ} (km : k∈Icc 1 H) :
    tally P x 0 k < b := by
  obtain ⟨kp,ku⟩ := mem_Icc.mp km
  have lt := ku.trans_lt pass.1
  have sub : P.toFinset.filter (fun p => x%p=k) ⊆ (x-k).primeFactors := by
    intro p pm
    obtain ⟨pin,rem⟩ := mem_filter.mp pm
    have eq : x ≡ k [MOD p] := by rw [←rem]; exact (Nat.mod_modEq x p).symm
    exact Nat.mem_primeFactors.mpr ⟨(ok p pin).1,(Nat.modEq_iff_dvd' lt.le).mp eq.symm,by omega⟩
  have cap := (prime_cost (by omega : 0 < x-k)).trans (pass.2 k km)
  have hi : (x-k).primeFactors.card < b := by
    by_contra! ge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    omega
  simpa [tally] using (card_le_card sub).trans_lt hi

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem bound {H d r b : ℕ} {I : Finset ℕ} {P : List ℕ}
    (win : I ⊆ Icc 1 H) (ok : good H P.toFinset) (nd : P.Nodup) (dp : 0 < d)
    (free : ∀ p∈P,d.Coprime p) (ord : Odd r) (threshold : H+2 < 2^b) (A N a t : ℕ) :
    ((prefixSet H A N d a).card:ℝ) ≤ allowance N I.card r t P b := by
  let S := prefixSet H A N d a
  have sub : S ⊆ family A (d*N) d a := filter_subset ..
  apply le_trans _ (test_bound win ok nd dp free ord A N a t b)
  calc
    _ = ∑ _x∈S,(1:ℝ) := by simp [S]
    _ ≤ ∑ x∈S,checks I (low b) (tally P x 0) := by
      apply sum_le_sum
      intro x xm
      apply le_of_eq
      symm
      apply prod_eq_one
      intro k km
      have h := pass_tally ok threshold (mem_filter.mp xm).2 (win km)
      simp [low,high,not_le.mpr h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => prod_nonneg (fun k _ => (low_unit _ _).1))

end
end Occupancy647

/- A lower bound for the chance of a high count, using only reciprocal mass and a cap per prime. -/
namespace Sparse647
open Finset Real Occupancy647
open Soft647 (reciprocal)
noncomputable section

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem shift (P : List ℕ) (b n : ℕ) :
    bern P (high (b+1)) (n+1) = bern P (high b) n := by
  induction P generalizing n with
  | nil => simp [bern,high]
  | cons p P ih =>
    simp only [bern,ih]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem rho_cons (P : List ℕ) (p b : ℕ) :
    rho (p::P) (b+1) = (1-(p:ℝ)⁻¹)*rho P (b+1) + (p:ℝ)⁻¹*rho P b := by
  unfold rho
  simp only [bern,shift P b 0]
  ring

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem rho_zero (P : List ℕ) : rho P 0 = 1 := by
  have one (n : ℕ) : bern P (high 0) n = 1 := by
    induction P generalizing n with
    | nil => simp [bern,high]
    | cons p P ih => simp [bern,ih]
  exact one 0

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem diff_power {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (b : ℕ) :
    (x+y)^(b+1) ≤ x^(b+1) + ((b:ℝ)+1)*y*(x+y)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have grow := mul_le_mul_of_nonneg_left ih xp
    have extra : 0 ≤ ((b:ℝ)+1)*y^2*(x+y)^b := by positivity
    push_cast
    simp only [pow_succ] at grow ⊢
    linarith only [grow,extra]

def remain (ε M : ℝ) (b : ℕ) := max 0 (M-(b:ℝ)*ε)
def term (ε M : ℝ) (b : ℕ) := remain ε M b ^ b / (b.factorial:ℝ)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem remain_nonneg (ε M : ℝ) (b : ℕ) : 0 ≤ remain ε M b := le_max_left ..

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem term_step (ε M : ℝ) {q : ℝ} (qp : 0 ≤ q) (small : q ≤ ε) (b : ℕ) :
    term ε (M+q) (b+1) ≤ term ε M (b+1) + q*term ε M b := by
  let x := remain ε M (b+1)
  have xp : 0 ≤ x := remain_nonneg ..
  have le : remain ε (M+q) (b+1) ≤ x + q := by
    unfold remain
    apply max_le (by positivity)
    have h : M-((↑(b+1:ℕ):ℝ))*ε ≤ x := le_max_right ..
    linarith
  have lift : remain ε (M+q) (b+1) ^ (b+1) ≤
      x^(b+1) + ((b:ℝ)+1)*q*remain ε M b ^ b := by
    by_cases h : M-((↑(b+1:ℕ):ℝ))*ε ≤ 0
    · have smallx : x = 0 := max_eq_left h
      have a : remain ε (M+q) (b+1) ≤ remain ε M b := by
        unfold remain
        apply max_le_max le_rfl
        push_cast
        linarith
      have y := remain_nonneg ε (M+q) (b+1)
      have z := remain_nonneg ε M b
      rw [pow_succ (remain ε (M+q) (b+1))]
      calc
        _ ≤ remain ε M b ^ b * q := mul_le_mul (pow_le_pow_left₀ y a b)
          (by linarith only [le,smallx]) y (by positivity)
        _ ≤ _ := by
          have aux : 0 ≤ (b:ℝ)*q*remain ε M b ^ b := by positivity
          have aux2 : 0 ≤ x^(b+1) := by positivity
          linarith only [aux,aux2]
    · have v : x+q ≤ remain ε M b := by
        unfold x remain
        rw [max_eq_right (le_of_not_ge h)]
        apply le_trans _ (le_max_right _ _)
        push_cast
        linarith
      apply (pow_le_pow_left₀ (remain_nonneg ε _ _) le (b+1)).trans
      apply (diff_power xp qp b).trans
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) v _) (by positivity))
  unfold term
  rw [Nat.factorial_succ]
  push_cast
  have : 0 < (b.factorial:ℝ) := by positivity
  unfold x at lift
  field_simp
  linarith only [lift]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem thin {L H : ℕ} {q : ℝ} (hi : q ≤ 1) (enough : (L:ℝ) ≤ H*q) :
    ∃ K ≤ H,(L:ℝ) ≤ K*q ∧ (K:ℝ)*q ≤ L+1 := by
  induction H with
  | zero => exact ⟨0,le_rfl,enough,by simp; positivity⟩
  | succ H ih =>
    by_cases e : (L:ℝ) ≤ H*q
    · obtain ⟨K,kh,lo,up⟩ := ih e
      exact ⟨K,by omega,lo,up⟩
    · refine ⟨H+1,le_rfl,enough,?_⟩
      push_cast
      linarith
end
end Sparse647

/- Separate estimates for the two truncation errors and the main term. -/
namespace Sparse647
open Finset Real Occupancy647
open Soft647 (reciprocal exp_cap)
noncomputable section

def outer (L : ℕ) := 16*L+1
def inner (v L : ℕ) := 2097152*(v*L)
def toll (v L : ℕ) := 140000*(v*L)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem odd_outer (L : ℕ) : Odd (outer L) := ⟨8*L,by unfold outer; omega⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem truncate {x : ℝ} {m s n : ℕ} (xp : 0 ≤ x) (size : 2*x ≤ (s:ℝ)) (fits : m+2*s ≤ n) :
    (2:ℝ)^m * (x^n / n.factorial) ≤ 1 := by
  have h : (2:ℝ)^n * (x^n / n.factorial) ≤ 2^(2*s) := by
    rw [←mul_div_assoc,←mul_pow]
    exact (Real.pow_div_factorial_le_exp _ (by positivity) _).trans
      ((exp_le_exp.mpr size).trans (exp_cap s))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(2*s))
  rw [mul_one,←mul_assoc,←pow_add]
  have le := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2*s+m ≤ n by omega)
  exact (mul_le_mul_of_nonneg_right le (by positivity)).trans h

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem main_term {L K : ℕ} {q : ℝ} (qh : q ≤ 1) (lo : (L:ℝ) ≤ K*q) :
    (2:ℝ)^L*(1-q)^K ≤ 1 := by
  have a : (2:ℝ)^L ≤ exp (L:ℝ) := by
    rw [← mul_one (L:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le L
  have b : (1-q)^K ≤ exp ((K:ℝ)*(-q)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr qh) (by linarith [add_one_le_exp (-q)]) _
  apply (mul_le_mul a b (pow_nonneg (sub_nonneg.mpr qh) _) (exp_pos _).le).trans
  rw [←exp_add,←Real.exp_zero]
  exact exp_le_exp.mpr (by linarith)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem outer_term {L K : ℕ} {q : ℝ} (lp : 1 ≤ L) (qp : 0 ≤ q) (hi : (K:ℝ)*q ≤ L+1) :
    (2:ℝ)^L*((K*q)^outer L / (outer L).factorial) ≤ 1 := by
  apply truncate (s:=4*L) (by positivity)
  · have lp' : (1:ℝ) ≤ L := by exact_mod_cast lp
    push_cast
    linarith
  · unfold outer; omega

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem inner_term {v L : ℕ} {P : List ℕ} (lp : 1 ≤ L)
    (hi : reciprocal P.toFinset ≤ 4107*(v:ℝ)) :
    (2:ℝ)^toll v L * (fuel (outer L) P ^ inner v L / (inner v L).factorial) ≤ 1 := by
  apply truncate (s:=280000*(v*L)) (fuel_nonneg _ _)
  · have oc : (outer L:ℝ) ≤ 17*L := by exact_mod_cast (by unfold outer;omega : outer L ≤ 17*L)
    have large : 0 ≤ reciprocal P.toFinset := by unfold reciprocal; positivity
    have v0 : (0:ℝ) ≤ v := by positivity
    unfold fuel
    push_cast
    linarith only [mul_le_mul oc hi large (by positivity),
      mul_nonneg v0 (show 0 ≤ (L:ℝ) by positivity)]
  · unfold toll inner; omega

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem prefactor {v H L K : ℕ} (vp : 1 ≤ v) (lp : 1 ≤ L)
    (he : H=2^(8192*v)) (sel : K ≤ H) :
    2^L*(K+1)^outer L ≤ 2^toll v L := by
  have hp : 1 ≤ H := by rw [he]; exact Nat.one_le_pow _ _ (by decide)
  have le : K+1 ≤ 2^(8192*v+1) := by rw [pow_succ,←he]; omega
  have side : L+(8192*v+1)*outer L ≤ toll v L := by
    have hh := Nat.le_mul_of_pos_left L vp
    have u := Nat.mul_le_mul_left (8192*v+1) (by unfold outer;omega : outer L ≤ 17*L)
    unfold toll
    nlinarith
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le (outer L))).trans
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) side

end
end Sparse647

/- Collect the four contributions to the finite bound. -/
namespace Sparse647
open Finset Real Occupancy647
open Soft647 (reciprocal)
noncomputable section

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem collect {X Y U V C D N : ℝ} (np : 0 ≤ N) (dn : 0 ≤ D)
    (un : 0 ≤ U) (vn : 0 ≤ V) (x : D*X ≤ 1) (y : D*Y ≤ 1)
    {W : ℝ} (fee : D*C ≤ W) (u : W*U ≤ 1) (v : W*V ≤ N) :
    D*(N*(X+Y)+C*(N*U+2*V)) ≤ 5*N := by
  have a := mul_le_mul_of_nonneg_left x np
  have b := mul_le_mul_of_nonneg_left y np
  have c := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right fee un).trans u) np
  have d := (mul_le_mul_of_nonneg_right fee vn).trans v
  linarith only [a,b,c,d]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem saving {v H L K N b : ℕ} {P : List ℕ} (vp : 1 ≤ v) (lp : 1 ≤ L)
    (he : H=2^(8192*v)) (sel : K ≤ H) (qp : 0 ≤ rho P b) (qh : rho P b ≤ 1)
    (lo : (L:ℝ) ≤ K*rho P b) (hi : (K:ℝ)*rho P b ≤ L+1)
    (mass : reciprocal P.toFinset ≤ 4107*(v:ℝ))
    (size : 2^toll v L*(1+2*outer L*P.length)^inner v L ≤ N) :
    (2:ℝ)^L * allowance N K (outer L) (inner v L) P b ≤ 5*N := by
  have fee : (2:ℝ)^L*((K:ℝ)+1)^outer L ≤ 2^toll v L := by
    exact_mod_cast prefactor vp lp he sel
  have paid : (2:ℝ)^toll v L*(1+2*(outer L:ℝ)*P.length)^inner v L ≤ N := by
    exact_mod_cast size
  have := fuel_nonneg (outer L) P
  exact collect (by positivity) (by positivity) (by positivity) (by positivity)
    (main_term qh lo) (outer_term lp qp hi) fee (inner_term lp mass) paid

end
end Sparse647

/- Finite first-moment estimates from an upper bound on each initial mass. -/
namespace PairWeights647
open Finset

structure Envelope (P : Finset ℕ) (t h : ℕ → ℝ) : Prop where
  height : ∀ p ∈ P, 0 ≤ t p
  pos : ∀ p ∈ P, 0 ≤ h p
  mass : ∀ S ⊆ P, ∀ u : ℝ, 0 ≤ u → (∀ p ∈ S, t p ≤ u) →
    ∑ p ∈ S, h p * t p ≤ 2001/1000*u+10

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
set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem inside : s ∈ support P t x ↔ s ⊆ P ∧ height t s ≤ x := by
  rw [support,mem_filter,mem_powerset]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem wt_nonneg (E : Envelope P t h) (sm : s ⊆ P) : 0 ≤ wt h s :=
  prod_nonneg (fun p pm => E.pos p (sm pm))
set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem ht_nonneg (E : Envelope P t h) (sm : s ⊆ P) : 0 ≤ height t s :=
  sum_nonneg (fun p pm => E.height p (sm pm))

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem erase_data (E : Envelope P t h) (sm : s ∈ support P t x) {p : ℕ} (pm : p ∈ s) :
    s.erase p ∈ support P t x ∧ t p ≤ x-height t (s.erase p) ∧
    height t s = height t (s.erase p)+t p ∧ wt h s = wt h (s.erase p)*h p := by
  obtain ⟨sub,le⟩ := inside.mp sm
  have eq : height t s = height t (s.erase p)+t p := (sum_erase_add _ _ pm).symm
  have hw : wt h s = wt h (s.erase p)*h p := (prod_erase_mul _ _ pm).symm
  have nn := E.height p (sub pm)
  exact ⟨inside.mpr ⟨(erase_subset ..).trans sub,by linarith⟩,by linarith,eq,hw⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

/- An elementary one-sided logarithmic prime estimate, with a fixed initial cutoff. -/
namespace PairWeights647
open Finset Real
noncomputable section

def primeLog (p : ℕ) := Real.log p
def odds (p : ℕ) : ℝ := 2/((p:ℝ)-2)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem factorial_slice {S : Finset ℕ} {n : ℕ} (sub : S ⊆ Nat.primesLE n) (np : 0 < n) :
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem prime_mass {S : Finset ℕ} {n : ℕ} (sub : S ⊆ Nat.primesLE n) (np : 0 < n) :
    ∑ p ∈ S, log p / (p:ℝ) ≤ log n+3 := by
  have fac := factorial_slice sub np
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

/- The supported prime sets inject into the first R positive integers. -/
namespace PairMass647
open Finset PairWeights647 Real
noncomputable section

abbrev rows (P : Finset ℕ) (x : ℝ) := support P primeLog x
def integer (s : Finset ℕ) := ∏ p ∈ s,p
def reciprocal (p : ℕ) : ℝ := (p:ℝ)⁻¹

variable {P s : Finset ℕ} {R m B : ℕ} {x : ℝ}

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem natural (pr : ∀ p ∈ P,p.Prime) (sub : s ⊆ P) :
    0 < integer s ∧ (integer s).primeFactors = s ∧
    log (integer s) = height primeLog s := by
  have pp : ∀ p ∈ s,p.Prime := fun p pm => pr p (sub pm)
  refine ⟨prod_pos (fun p pm => (pp p pm).pos), Nat.primeFactors_prod pp,?_⟩
  unfold integer
  rw [Nat.cast_prod, log_prod (fun p pm => Nat.cast_ne_zero.mpr (pp p pm).ne_zero)]
  rfl

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem number (pr : ∀ p ∈ P,p.Prime) (rp : 0 < R)
    (sm : s ∈ rows P (log R)) : integer s ∈ Icc 1 R := by
  obtain ⟨sub,le⟩ := inside.mp sm
  obtain ⟨pos,_,eq⟩ := natural pr sub
  have b := (log_le_log_iff (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr rp)).mp (eq.trans_le le)
  exact mem_Icc.mpr ⟨pos, Nat.cast_le.mp b⟩

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem unique (pr : ∀ p ∈ P,p.Prime) (x : ℝ) : Set.InjOn integer (rows P x) := by
  intro s sm t tm eq
  have i := (natural pr (inside.mp sm).1).2.1
  have j := (natural pr (inside.mp tm).1).2.1
  exact i.symm.trans ((congrArg Nat.primeFactors eq).trans j)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem width (pr : ∀ p ∈ P,p.Prime) (rp : 0 < R) :
    (rows P (log R)).card ≤ R := by
  have inc : (rows P (log R)).image integer ⊆ Icc 1 R := by
    intro z zm
    obtain ⟨s,sm,rfl⟩ := mem_image.mp zm
    exact number pr rp sm
  simpa only [card_image_of_injOn (unique pr _),Nat.card_Icc,Nat.add_sub_cancel] using card_le_card inc

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem length (pr : ∀ p ∈ P,p.Prime) (b : 1 < B) (cut : ∀ p ∈ P,B ≤ p)
    (sm : s ∈ rows P (log (↑(B^m:ℕ) : ℝ))) : s.card ≤ m := by
  have rp : 0 < B^m := pow_pos (by omega) _
  have ub := (mem_Icc.mp (number pr rp sm)).2
  have low : B^s.card ≤ integer s := by
    rw [← prod_const]
    exact prod_le_prod' fun p pm => cut p ((inside.mp sm).1 pm)
  exact (Nat.pow_le_pow_iff_right b).mp (low.trans ub)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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
open Finset Real PairWeights647
noncomputable section

variable {P : Finset ℕ} {R : ℕ} {x : ℝ}

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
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

end
end PairMass647

/- Sharp coefficient one in the prime reciprocal mass. -/
namespace SquareSupply647
open Finset Real
open PairMass647 (extra correction small_product)
open LogWindow647 (pool energy energy_nn telescope remove remain exhausted good_pool)
open Soft647 (reciprocal)
noncomputable section

def scale (p : ℕ) := (1+(p:ℝ)⁻¹)*extra p

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem local_boost {p : ℕ} (pl : 3 ≤ p) :
    0 ≤ scale p ∧ 1 ≤ scale p*(1-(p:ℝ)⁻¹) := by
  have lp : (3:ℝ) ≤ p := by exact_mod_cast pl
  have pp : 0 < (p:ℝ) := by linarith
  have dp : 0 < (p:ℝ)-2 := by linarith
  unfold scale extra
  refine ⟨by positivity,?_⟩
  field_simp
  nlinarith

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem stage {P : Finset ℕ} (large : ∀ p ∈ P,3 ≤ p) (Y : ℕ) (U : Finset ℕ) :
    energy Y U ≤ (∏ p ∈ P,scale p)*energy Y (P∪U) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fr ih =>
    have hp := large p (mem_insert_self ..)
    have below (q : ℕ) (qm : q ∈ P) := large q (mem_insert_of_mem qm)
    have pos : 0 ≤ ∏ q ∈ P,scale q := prod_nonneg fun q qm => (local_boost (below q qm)).1
    have edge : energy Y (P∪U) ≤ scale p*energy Y (insert p (P∪U)) := by
      have a := mul_le_mul_of_nonneg_right (local_boost hp).2 (energy_nn Y (P∪U))
      rw [one_mul,mul_assoc] at a
      exact a.trans (mul_le_mul_of_nonneg_left (remove (by omega : 0 < p) _ _) (local_boost hp).1)
    rw [insert_union,prod_insert fr,mul_comm (scale p),mul_assoc]
    exact (ih below).trans (mul_le_mul_of_nonneg_left edge pos)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem fee {P : Finset ℕ} (large : ∀ p ∈ P,3 ≤ p) :
    (∏ p ∈ P,scale p) ≤ 2 * ∏ p ∈ P,(1+(p:ℝ)⁻¹) := by
  have ub : (∏ p ∈ P,extra p) ≤ 2 :=
    (correction P (b:=3) le_rfl large).trans (by norm_num)
  unfold scale
  rw [prod_mul_distrib,mul_comm]
  exact mul_le_mul_of_nonneg_right ub (prod_nonneg fun _ _ => by positivity)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem price {P : Finset ℕ} (large : ∀ p ∈ P,3 ≤ p) :
    (∏ p ∈ P,scale p) ≤ 2*exp (reciprocal P) := by
  refine (fee large).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold reciprocal
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ _ => by positivity) fun p _ =>
    by simpa only [add_comm] using Real.add_one_le_exp ((p:ℝ)⁻¹)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem energy_bound {H Y : ℕ} (hp : 5000 ≤ H) (big : 100000 ≤ log H) (yp : 1 ≤ Y) :
    log Y ≤ 260000*log H*exp (reciprocal (pool H Y)) := by
  let U := pool 5000 H ∪ Icc 2 5000
  let T := pool H Y ∪ U
  have cov : pool 5000 Y ∪ Icc 2 5000 ⊆ T := by
    intro p pm
    rcases mem_union.mp pm with pr|lo
    · obtain ⟨rng,prime⟩:=mem_filter.mp pr
      obtain ⟨small,top⟩:=mem_Icc.mp rng
      by_cases h:p ≤ H
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨small,h⟩,prime⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,top⟩,prime⟩)
    exact mem_union_right _ (mem_union_right _ lo)
  have thin : remain Y T ⊆ remain Y (pool 5000 Y ∪ Icc 2 5000) := by
    intro i im
    obtain ⟨a,b⟩:=mem_filter.mp im
    exact mem_filter.mpr ⟨a,fun p pm=>b p (cov pm)⟩
  have one : energy Y T ≤ 1 := le_trans (sum_le_sum_of_subset_of_nonneg thin
    (fun _ _ _ => by positivity)) (exhausted yp).le
  have mid (p : ℕ) (pm : p ∈ pool 5000 H) : 5000 ≤ p :=
    (good_pool _ _ p pm).2.le
  have large (p : ℕ) (pm : p ∈ pool H Y) : 3 ≤ p := by
    have := (good_pool _ _ p pm).2;omega
  have mid3 (p : ℕ) (pm : p ∈ pool 5000 H) : 3 ≤ p := by have := mid p pm;omega
  have hi (p : ℕ) (pm : p ∈ pool 5000 H) : PairWeights647.primeLog p ≤ log H :=
    log_le_log (Nat.cast_pos.mpr (good_pool _ _ _ pm).1.pos)
      (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp pm).1).2)
  have small : (∏ p ∈ pool 5000 H,scale p) ≤ 2*(13*log H) :=
    (fee mid3).trans (mul_le_mul_of_nonneg_left
      (small_product (fun p pm => (good_pool _ _ p pm).1) mid (by omega) big hi) (by norm_num))
  have upper : energy Y U ≤ 2*exp (reciprocal (pool H Y)) :=
    (stage large Y U).trans ((mul_le_mul (price large) one (energy_nn ..) (by positivity)).trans
      (by rw [mul_one]))
  have y : 0 < (Y:ℝ) := by positivity
  calc
    _ ≤ log (↑(Y+1):ℝ) := log_le_log y (Nat.cast_le.mpr (Nat.le_succ _))
    _ ≤ (harmonic Y:ℝ) := log_add_one_le_harmonic _
    _ ≤ (↑(5000:ℕ):ℝ)*energy Y (Icc 2 5000) := telescope Y (by decide)
    _ ≤ (↑(5000:ℕ):ℝ)*(2*(13*log H)*(2*exp (reciprocal (pool H Y)))) :=
      mul_le_mul_of_nonneg_left ((stage mid3 Y (Icc 2 5000)).trans
        (mul_le_mul small upper (energy_nn ..) (by have := log_natCast_nonneg H;positivity))) (by positivity)
    _ = _ := by push_cast;ring

end
end SquareSupply647

/- Scales keeping the optimized exponent integral. -/
namespace SquareSupply647
open Finset Real
open LogWindow647 (pool)
open Soft647 (reciprocal)
noncomputable section

def top (w L : ℕ) : ℕ := 2^(2^40*w^3*L)

structure Scale (u w L v H : ℕ) : Prop where
  big : 200000 ≤ u
  fits : u ≤ w^2
  le : L=2^u
  he : H=2^(2*v)
  low : u ≤ 2*v
  high : v ≤ 2*w^2
  left : 1024*(w:ℝ)*L ≤ exp v
  right : exp v ≤ 3072*(w:ℝ)*L

variable {u w L v H : ℕ}

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem setup (big : 200000 ≤ u) (fits : u ≤ w^2) :
    ∃ v, Scale u w (2^u) v (2^(2*v)) := by
  have wh : 20 ≤ w := by
    by_contra! sm
    have := Nat.pow_le_pow_left (show w ≤ 20 by omega) 2
    omega
  have wℝ : (20:ℝ) ≤ w := by exact_mod_cast wh
  have uℝ : (200000:ℝ) ≤ u := by exact_mod_cast big
  have fit : (u:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast fits
  have wp : 0 < (w:ℝ) := by linarith
  let x := 1024*(w:ℝ)*↑(2^u:ℕ)
  have xp : 0 < x := by unfold x;positivity
  have repr : log x = 10*log 2+log (w:ℝ)+(u:ℝ)*log 2 := by
    unfold x
    rw [Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) wp.ne',show (1024:ℝ) = 2^10 by norm_num,log_pow,log_pow]
    norm_num
  have lo : (u:ℝ) ≤ 2*log x := by
    have lp := log_nonneg (show (1:ℝ) ≤ w by linarith)
    rw [repr]
    nlinarith [log_two_gt_d9]
  have up : log x+1 ≤ 2*(w:ℝ)^2 := by
    rw [repr]
    nlinarith [log_two_lt_d9,log_le_sub_one_of_pos wp]
  let v := ⌈log x⌉₊
  have l : log x ≤ v := Nat.le_ceil _
  have h : (v:ℝ) < log x+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨v,big,fits,rfl,rfl,?_,?_,?_,?_⟩
  · exact_mod_cast (show (u:ℝ) ≤ 2*v by linarith)
  · exact_mod_cast (show (v:ℝ) ≤ 2*(w:ℝ)^2 by linarith)
  · exact (log_le_iff_le_exp xp).mp l
  · have t := exp_le_exp.mpr h.le
    rw [exp_add,exp_log xp] at t
    have e : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
    refine (t.trans (mul_le_mul_of_nonneg_left e xp.le)).trans (le_of_eq ?_)
    unfold x
    ring

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem ranges (s : Scale u w L v H) :
    1 ≤ w ∧ 100000 ≤ v ∧ 1 ≤ L ∧ L ≤ H ∧ 5000 ≤ H ∧ 100000 ≤ log H := by
  have wu := s.fits
  have big := s.big
  have uv := s.low
  have w1 : 1 ≤ w := Nat.pos_of_ne_zero (by intro e;rw [e] at wu;norm_num at wu;omega)
  have le : 1 ≤ L := by rw [s.le];exact Nat.one_le_pow _ _ (by decide)
  have lh : L ≤ H := by rw [s.le,s.he];exact Nat.pow_le_pow_right (by decide) uv
  have hb : 5000 ≤ H := by
    rw [s.he]
    exact (show 5000 ≤ 2^13 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨w1,by omega,le,lh,hb,?_⟩
  rw [s.he,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  push_cast
  have b : (100000:ℝ) ≤ v := by exact_mod_cast (show 100000 ≤ v by omega)
  nlinarith [log_two_gt_d9]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem supply (s : Scale u w L v H) : (v:ℝ)+3 ≤ reciprocal (pool H (top w L)) := by
  obtain ⟨wp,_,lp,_,hb,hl⟩ := ranges s
  have yp : 1 ≤ top w L := Nat.one_le_pow _ _ (by decide)
  have e := energy_bound hb hl yp
  have wℝ : (1:ℝ) ≤ w := by exact_mod_cast wp
  have lℝ : (1:ℝ) ≤ L := by exact_mod_cast lp
  have h : log H ≤ 4*(w:ℝ)^2*log 2 := by
    rw [s.he,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have b : (v:ℝ) ≤ 2*(w:ℝ)^2 := by exact_mod_cast s.high
    push_cast
    apply mul_le_mul_of_nonneg_right (by linarith) (by linarith [log_two_gt_d9])
  by_contra! small
  have cap := (exp_le_exp.mpr small.le).trans (le_refl _)
  rw [exp_add] at cap
  have e3 : exp 3 ≤ 27 := by
    rw [show (3:ℝ)=↑(3:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 3).trans (by norm_num)
  have rhs := cap.trans (mul_le_mul s.right e3 (exp_pos _).le (by positivity))
  have endval := e.trans (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
    rhs (exp_pos _).le (by have := log_two_gt_d9; positivity))
  unfold top at endval
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at endval
  push_cast at endval
  have pos : 0 < (w:ℝ)^3*L*log 2 := by
    have := show 0 < log 2 by linarith [log_two_gt_d9]
    positivity
  linarith only [endval,pos]
end
end SquareSupply647

/- Select a prime list independent of the position of the progression. -/
namespace SquareSupply647
open Finset Real
open LogWindow647 (pool good_pool)
open Soft647 (reciprocal drop_divisors)
open Weight647 (good)
noncomputable section

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem select {P : Finset ℕ} {v H : ℕ} (ok : good H P)
    (big : (v:ℝ)+2 ≤ reciprocal P) :
    ∃ Q ⊆ P,(v:ℝ)+2 ≤ reciprocal Q ∧ reciprocal Q ≤ (v:ℝ)+3 := by
  induction P using Finset.induction_on with
  | empty => simp [reciprocal] at big;linarith
  | @insert p P fr ih =>
    by_cases h : (v:ℝ)+2 ≤ reciprocal P
    · obtain ⟨Q,s,l,u⟩ := ih (fun q qm => ok q (mem_insert_of_mem qm)) h
      exact ⟨Q,s.trans (subset_insert ..),l,u⟩
    refine ⟨insert p P,by simp,big,?_⟩
    have pp := (ok p (mem_insert_self ..)).1.pos
    have unit : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast pp)
    rw [show reciprocal (insert p P)=(p:ℝ)⁻¹+reciprocal P from sum_insert fr]
    linarith

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem usable {u w L v H d : ℕ} (s : Scale u w L v H) (dp : 0 < d)
    (cost : d.primeFactors.card ≤ L) :
    ∃ P : List ℕ,good H P.toFinset ∧ P.Nodup ∧ (∀ p∈P,d.Coprime p) ∧ P.length ≤ top w L ∧
      (v:ℝ)+2 ≤ reciprocal P.toFinset ∧ reciprocal P.toFinset ≤ (v:ℝ)+3 := by
  let S := pool H (top w L) \ d.primeFactors
  have ok := good_pool H (top w L)
  have go : good H S := fun p pm => ok p (mem_sdiff.mp pm).1
  obtain ⟨_,_,_,lh,hi,_⟩ := ranges s
  have hp : 0 < H := by omega
  have rx : (v:ℝ)+2 ≤ reciprocal S := by
    have le := drop_divisors hp ok (cost.trans lh)
    have a := supply s
    unfold S
    linarith
  obtain ⟨P,sub,low,high⟩ := select go rx
  refine ⟨P.toList,?_,P.nodup_toList,?_,?_,by simpa using low,by simpa using high⟩
  · simpa using (show good H P from fun p pm => go p (sub pm))
  · intro p pm
    have pm' : p∈P := by simpa using pm
    have prime := (go p (sub pm')).1
    apply Nat.Coprime.symm
    exact prime.coprime_iff_not_dvd.mpr fun dv =>
      (mem_sdiff.mp (sub pm')).2 (Nat.mem_primeFactors.mpr ⟨prime,dv,dp.ne'⟩)
  · have ss : P ⊆ Icc (H+1) (top w L) := fun p pm => (mem_filter.mp (mem_sdiff.mp (sub pm)).1).1
    have := card_le_card ss
    rw [Nat.card_Icc] at this
    rw [length_toList]
    omega
end
end SquareSupply647

/- The point probability at the selected scale, with a variable penalty. -/
namespace SquareSupply647
open Finset Real Occupancy647
open Soft647 (reciprocal)
open Sparse647 (remain term term_step rho_zero rho_cons)
noncomputable section

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem penalty {q ε : ℝ} (qp : 0 ≤ q) (sm : q ≤ ε) (eh : ε ≤ 1/1001) :
    1 ≤ exp ((1+2*ε)*q)*(1-q) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
  have a := mul_le_mul_of_nonneg_right sm qp
  have b := mul_le_mul_of_nonneg_right eh (sq_nonneg q)
  nlinarith

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem probability {P : List ℕ} {ε : ℝ} (ep : 0 ≤ ε) (eh : ε ≤ 1/1001) (nd : P.Nodup)
    (big : ∀ p∈P,1001 ≤ p) (cap : ∀ p∈P,(p:ℝ)⁻¹ ≤ ε) (b : ℕ) :
    term ε (reciprocal P.toFinset) b ≤ exp ((1+2*ε)*reciprocal P.toFinset)*rho P b := by
  induction P generalizing b with
  | nil =>
    cases b with
    | zero => simp [term,reciprocal,rho_zero]
    | succ b =>
      have m : remain ε 0 (b+1) = 0 := max_eq_left (sub_nonpos.mpr (by positivity))
      simp [reciprocal,term,m,rho,bern,high]
  | cons p P ih =>
    obtain ⟨fr,nt⟩ := List.nodup_cons.mp nd
    have ht : ∀ a∈P, 1001 ≤ a := fun a ha => big a (List.mem_cons_of_mem _ ha)
    have hp : (1001:ℝ) ≤ p := by exact_mod_cast big p (by simp)
    have pp : 0 < (p:ℝ) := by linarith
    let q := (p:ℝ)⁻¹
    let M := reciprocal P.toFinset
    have qp : 0 ≤ q := by unfold q; positivity
    have smq : q ≤ ε := cap p (by simp)
    have small : q ≤ 1/1001 := smq.trans eh
    have ct : ∀ a∈P,(a:ℝ)⁻¹ ≤ ε := fun a ha => cap a (List.mem_cons_of_mem _ ha)
    have sm : reciprocal (p::P).toFinset = M+q := by
      unfold M q reciprocal
      rw [List.toFinset_cons,sum_insert (by simpa using fr : p∉P.toFinset),add_comm]
    have mp : 0 ≤ M := by unfold M reciprocal; positivity
    rw [sm]
    cases b with
    | zero =>
      rw [rho_zero,mul_one]
      simp only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
      exact Real.one_le_exp (by positivity)
    | succ b =>
      have pos : ∀ a∈P,0 < a := fun a ha => lt_of_lt_of_le (by decide) (ht a ha)
      have nn (i : ℕ) : 0 ≤ rho P i := bern_nonneg pos (fun n => (high_unit i n).1) 0
      have l := ih nt ht ct (b+1)
      have r := mul_le_mul_of_nonneg_left (ih nt ht ct b) qp
      have e := mul_le_mul_of_nonneg_left (penalty qp smq eh)
        (mul_nonneg (exp_pos ((1+2*ε)*M)).le (nn (b+1)))
      have f := mul_le_mul_of_nonneg_left (Real.one_le_exp (show 0 ≤ (1+2*ε)*q by positivity))
        (mul_nonneg qp (mul_nonneg (exp_pos ((1+2*ε)*M)).le (nn b)))
      apply (term_step ε M qp smq b).trans
      rw [mul_add ((1+2*ε):ℝ) M q,exp_add,rho_cons]
      change term ε M (b+1)+q*term ε M b ≤
        exp ((1+2*ε)*M)*exp ((1+2*ε)*q)*((1-q)*rho P (b+1)+q*rho P b)
      unfold M at e f ⊢
      linarith only [l,r,e,f]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem factorial {b w : ℕ} (bp : 0 < b) (sz : 2*b ≤ (4*w)^2) :
    (b.factorial:ℝ)*exp (b:ℝ) ≤ 12*w*(b:ℝ)^b := by
  have st : Stirling.stirlingSeq b ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one] at st
  have ub : exp 1 / √2 ≤ 3 := by
    have l : (1:ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
    exact (div_le_self (exp_pos _).le l).trans (by linarith [exp_one_lt_d9])
  have h := st.trans ub
  unfold Stirling.stirlingSeq at h
  have l : √(2*(b:ℝ)) ≤ 4*w := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast sz⟩
  rw [div_le_iff₀ (by positivity),div_pow,← Real.exp_nat_mul,mul_one] at h
  have e := exp_pos (b:ℝ)
  have q := mul_le_mul_of_nonneg_right h e.le
  calc
    _ ≤ _ := q
    _ = 3*√(2*(b:ℝ))*(b:ℝ)^b := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right l (pow_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ _) b)]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem sharp {b w : ℕ} {M ε : ℝ} (bp : 0 < b) (sz : 2*b ≤ (4*w)^2)
    (le : (b:ℝ) ≤ 2*remain ε M b) :
    exp (b:ℝ) ≤ 2^b*(12*(w:ℝ))*term ε M b := by
  have hi := pow_le_pow_left₀ (by positivity) le b
  rw [mul_pow] at hi
  have t := (factorial bp sz).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  unfold term
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [t]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem strong {u w L v H b : ℕ} (s : Scale u w L v H) (be : b=2*v+1)
    {P : List ℕ} (nd : P.Nodup) (ok : Weight647.good H P.toFinset)
    (lo : (v:ℝ)+2 ≤ reciprocal P.toFinset) (hi : reciprocal P.toFinset ≤ (v:ℝ)+3) :
    (L:ℝ) ≤ H*rho P b := by
  obtain ⟨wp,vp,_,_,hh,_⟩ := ranges s
  have h1 : 8*(v+3) ≤ H := by
    rw [s.he,show 2*v=v+v by omega,pow_add]
    have e := v.lt_two_pow_self
    nlinarith
  have v0 : (100000:ℝ) ≤ v := by exact_mod_cast vp
  have wr : (1:ℝ) ≤ w := by exact_mod_cast wp
  have br : (b:ℝ)=2*v+1 := by exact_mod_cast be
  let ε := 1/(8*((v:ℝ)+3))
  have ep : 0 ≤ ε := by unfold ε;positivity
  have eh : ε ≤ 1/1001 := by
    unfold ε;rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have cap (p : ℕ) (pm : p ∈ P) : (p:ℝ)⁻¹ ≤ ε := by
    have t := h1.trans (ok p (List.mem_toFinset.mpr pm)).2.le
    have l : 8*((v:ℝ)+3) ≤ p := by exact_mod_cast t
    unfold ε
    rw [← one_div]
    gcongr
  have large (p : ℕ) (pm : p ∈ P) : 1001 ≤ p :=
    le_trans (by omega) (ok p (List.mem_toFinset.mpr pm)).2.le
  have sz : 2*b ≤ (4*w)^2 := by nlinarith [s.high]
  let M := reciprocal P.toFinset
  have small : (b:ℝ)*ε ≤ 1 := by
    unfold ε;rw [← mul_div_assoc,div_le_iff₀ (by positivity)];linarith
  have left : (b:ℝ) ≤ 2*remain ε M b := by
    have z : M-b*ε ≤ remain ε M b := le_max_right ..
    unfold M at *;linarith
  have sc : (1+2*ε)*M ≤ (v:ℝ)+4 := by
    have t := mul_le_mul_of_nonneg_left hi ep
    have eq : ε*((v:ℝ)+3) = 1/8 := by unfold ε;field_simp
    unfold M;linarith
  have cost := probability ep eh nd large cap b
  have qpos : 0 ≤ rho P b := bern_nonneg
    (fun a ha => by have := large a ha;omega) (fun i => (high_unit b i).1) 0
  have r : term ε M b ≤ exp ((v:ℝ)+4)*rho P b :=
    cost.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr sc) qpos)
  have q := (sharp (by omega : 0 < b) sz left).trans (mul_le_mul_of_nonneg_left r (by positivity))
  have form : (2:ℝ)^b = H*2 := by rw [be,pow_succ,s.he,Nat.cast_pow,Nat.cast_ofNat]
  rw [form,br,show 2*(v:ℝ)+1=((v:ℝ)+1)+v by ring,exp_add ((v:ℝ)+1),
      show (v:ℝ)+4=((v:ℝ)+1)+3 by ring,exp_add ((v:ℝ)+1) 3] at q
  have three : exp 3 ≤ 27 := by
    rw [show (3:ℝ)=↑(3:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 3).trans (by norm_num)
  have z : exp (v:ℝ) ≤ 648*w*(H:ℝ)*rho P b := by
    apply le_of_mul_le_mul_left _ (exp_pos ((v:ℝ)+1))
    have t := mul_le_mul_of_nonneg_left three
      (show 0 ≤ exp ((v:ℝ)+1)*w*(H:ℝ)*rho P b by positivity)
    linarith only [q,t]
  apply le_of_mul_le_mul_left _ (show 0 < 648*(w:ℝ) by positivity)
  linarith only [s.left,z,mul_nonneg (Nat.cast_nonneg w : (0:ℝ) ≤ _) (Nat.cast_nonneg L : (0:ℝ) ≤ _)]

end
end SquareSupply647

/- An integral threshold near the square root of the bit length, with an explicit log-log cost. -/
namespace SquareSupply647
open Finset Real Occupancy647
open Sparse647 (outer toll)
open Soft647 (prefixSet reciprocal)
noncomputable section

def cost (w L : ℕ) := 2^64*w^5*L^2

variable {u w L v H d N : ℕ}

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem enough (wp : 1 ≤ w) (lp : 1 ≤ L) : 1 ≤ w^3*L :=
  Nat.mul_pos (pow_pos wp 3) lp

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem exponent (wp : 1 ≤ w) (le : L=2^u) :
    toll (w^2) L + (2^40*w^3*L+u+6)*Sparse647.inner (w^2) L ≤ cost w L := by
  have lp : 1 ≤ L := by rw [le];exact Nat.one_le_pow _ _ (by decide)
  have before := u.lt_two_pow_self
  have ll := Nat.le_mul_of_pos_left L (pow_pos wp 3)
  let A := 2^40*w^3*L
  have large : u+6 ≤ A := by
    unfold A
    rw [Nat.mul_assoc]
    omega
  have p : 1 ≤ A := by omega
  have h : A+u+6 ≤ 2*A := by omega
  calc
    _ ≤ 2^23*(w^2*L)*A := by
      have b := Nat.mul_le_mul_left (w^2*L) h
      have a := Nat.mul_le_mul_left (w^2*L) p
      change toll (w^2) L + (A+u+6)*Sparse647.inner (w^2) L ≤ _
      unfold toll Sparse647.inner
      linarith only [a,b,Nat.zero_le (w^2*L)]
    _ ≤ cost w L := by
      unfold cost A
      linarith only [Nat.zero_le (w^5*L^2)]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem fits (wp : 1 ≤ w) (le : L=2^u) {m : ℕ} (mc : m ≤ top w L) :
    2^toll (w^2) L*(1+2*outer L*m)^Sparse647.inner (w^2) L ≤ 2^cost w L := by
  have lp : 1 ≤ L := by rw [le];exact Nat.one_le_pow _ _ (by decide)
  have big : 1 ≤ L*top w L := Nat.mul_pos lp (by unfold top; positivity)
  have size : 2*outer L ≤ 34*L := by unfold outer;omega
  have factor : 1+2*outer L*m ≤ 2^(2^40*w^3*L+u+6) := by
    rw [pow_add,pow_add,←le]
    have h := Nat.mul_le_mul size mc
    unfold top at h big
    nlinarith
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (exponent wp le))
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor _)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem uniform (s : Scale u w L v H) (dp : 0 < d)
    (pc : d.primeFactors.card ≤ L) (size : 2^cost w L ≤ N) (A a : ℕ) :
    2^L*(prefixSet H A N d a).card ≤ 5*N := by
  obtain ⟨wp,_,lp,_,big,_⟩ := ranges s
  let b := 2*v+1
  have thresh : H+2 < 2^b := by unfold b;rw [pow_succ,← s.he];omega
  obtain ⟨P,ok,nd,free,plen,ml,mh⟩ := usable s dp pc
  have cap := strong s (rfl : b=2*v+1) nd ok ml mh
  obtain ⟨qp,qh⟩ := rho_unit (valid_of_good (Subset.rfl : Icc 1 H ⊆ Icc 1 H) ok) b
  obtain ⟨K,sel,lo,hi⟩ := Sparse647.thin qh cap
  have win : Icc 1 K ⊆ Icc 1 H := Icc_subset_Icc le_rfl sel
  have ub := Occupancy647.bound win ok nd dp free (Sparse647.odd_outer L) thresh A N a (Sparse647.inner (w^2) L)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ub
  have wh : 1 ≤ w^2 := Nat.one_le_pow _ _ wp
  have large : K ≤ 2^(8192*w^2) := by
    refine sel.trans ?_
    rw [s.he]
    exact Nat.pow_le_pow_right (by decide) (by have := s.high;omega)
  have vl : (v:ℝ) ≤ 2*(w:ℝ)^2 := by exact_mod_cast s.high
  have mass : reciprocal P.toFinset ≤ 4107*(↑(w^2:ℕ):ℝ) := by
    have ws : (1:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast wh
    rw [Nat.cast_pow];linarith
  have paid := Sparse647.saving wh lp rfl large qp qh lo hi mass ((fits wp s.le plen).trans size)
  have collected := (mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ (2:ℝ)^L)).trans paid
  exact_mod_cast collected
end
end SquareSupply647

/- Uniform finite-set bounds for all tests of the R5 fourth-power window up to an explicit prefix. -/
namespace SquareSupply647
open Finset
open ArithmeticFunction.sigma
open Weight647 (family)
open Soft647 (prefixSet)
noncomputable section

variable {u w L v H d N : ℕ}

def small (w : ℕ) := 2^(16*w^2+9)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem expense (wp : 1 ≤ w) (lp : 1 ≤ L) : 2^L*small w ≤ 2^cost w L := by
  unfold small cost
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a : 1 ≤ w^5 := Nat.one_le_pow _ _ wp
  have b : w^2 ≤ w^5 := Nat.pow_le_pow_right wp (by decide)
  have c : L ≤ L^2 := by nlinarith
  have e := Nat.le_mul_of_pos_right (w^5) (show 0 < L^2 by omega)
  have g := Nat.le_mul_of_pos_left (L^2) (show 0 < w^5 by omega)
  linarith only [a,b,c,e,g]

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem short_test {k n : ℕ} (kn : k ≤ 2^(4*w^2)) (big : small w ≤ n) :
    k < n ∧ (k+3)^4 ≤ 9^4*(n-k) := by
  let V := 2^(4*w^2)
  have pos : 1 ≤ V := Nat.one_le_pow _ _ (by decide)
  have le : V ≤ V^4 := by
    exact (show V ≤ V^1 by simp).trans (Nat.pow_le_pow_right pos (by decide))
  have bound : (k+3)^4 ≤ 256*V^4 :=
    (Nat.pow_le_pow_left (by change k ≤ V at kn;omega : k+3 ≤ 4*V) 4).trans
      (by rw [mul_pow];norm_num)
  have eq : small w = V^4*512 := by
    unfold small V
    rw [pow_add,← pow_mul,show 4*w^2*4=16*w^2 by ring]
    norm_num
  rw [eq] at big
  change k ≤ V at kn
  omega

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem sparse (s : Scale u w L v H) (dp : 0 < d) (pc : d.primeFactors.card ≤ L)
    (size : 2^cost w L ≤ N) (A a : ℕ) (S : Finset ℕ)
    (sub : ∀ n ∈ S,n ∈ family A (d*N) d a ∧
      ∀ k : ℕ,0 < k → k < n → k ≤ 2^(4*w^2) →
        (k+3)^4 ≤ 9^4*(n-k) → σ 0 (n-k) ≤ k+2) :
    2^L*S.card ≤ 6*N := by
  classical
  obtain ⟨wp,_,lp,_,_,_⟩ := ranges s
  have short : H ≤ 2^(4*w^2) := by
    rw [s.he];exact Nat.pow_le_pow_right (by decide) (by have := s.high;omega)
  have incl : S ⊆ range (small w) ∪ prefixSet H A N d a := by
    intro n nm
    obtain ⟨mem,pass⟩ := sub n nm
    by_cases h : n < small w
    · exact mem_union_left _ (mem_range.mpr h)
    refine mem_union_right _ (mem_filter.mpr ⟨mem,(short_test short (le_of_not_gt h)).1,?_⟩)
    intro k km
    obtain ⟨kp,kh⟩ := mem_Icc.mp km
    obtain ⟨lt,cut⟩ := short_test (kh.trans short) (le_of_not_gt h)
    exact pass k kp lt (kh.trans short) cut
  have cb := (card_le_card incl).trans (card_union_le ..)
  rw [card_range] at cb
  have many := Nat.mul_le_mul_left (2^L) cb
  rw [Nat.mul_add] at many
  have ex := (expense wp lp).trans size
  have rest := uniform s dp pc size A a
  omega

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem block (u w A N : ℕ) (big : 200000 ≤ u) (lim : u ≤ w^2)
    (size : 2^(2^64*w^5*(2^u)^2) ≤ N) (S : Finset ℕ)
    (ok : ∀ n ∈ S,A ≤ n ∧ n < A+N ∧
      ∀ k : ℕ,0 < k → k < n → k ≤ 2^(4*w^2) →
        (k+3)^4 ≤ 9^4*(n-k) → σ 0 (n-k) ≤ k+2) :
    2^(2^u)*S.card ≤ 6*N := by
  obtain ⟨v,s⟩ := setup big lim
  apply sparse s (by decide : 0 < 1) (by simp) size A 0 S
  intro n nm
  obtain ⟨lo,hi,h⟩ := ok n nm
  exact ⟨by simpa [family,Nat.ModEq,Nat.mod_one] using (mem_Ico.mpr ⟨lo,hi⟩ : n ∈ Ico A (A+N)),h⟩
end
end SquareSupply647

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_Erdos647_erdos_647_R5_H2_R3.H1 := by
  exact SquareSupply647.block
