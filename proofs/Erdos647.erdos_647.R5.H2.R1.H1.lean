import OMAReductions.R_Erdos647_erdos_647_R5_H2_R1
import Mathlib

/- Let D_z(p^e) be the normalized rising factorial. Dirichlet
convolution adds the real parameters. Take f = D_(1/r), so r
factors give the constant-one arithmetic function on positive
integers and 2r factors count divisors.

Separate f into the pieces up to T and above T. At a given m
at most r factors in a contributing product can exceed T. A
binomial comparison retains r short factors at cost choose(2r,r).
Sum them one at a time over divisors of m, always bounding by
the same weighted sum. All products and sums are finite. -/
namespace WeightedCharge647
open Finset ArithmeticFunction
noncomputable section

def coef (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (z+k)*coef z k / (k+1:ℝ)

theorem coef_succ (z : ℝ) (k : ℕ) :
    ((k:ℝ)+1)*coef z (k+1) = (z+k)*coef z k := by
  rw [coef,mul_div_cancel₀ _ (by positivity)]

theorem coef_nonneg {z : ℝ} (zp : 0 ≤ z) (k : ℕ) : 0 ≤ coef z k := by
  induction k with
  | zero => simp [coef]
  | succ k ih => rw [coef]; positivity

theorem coef_one (k : ℕ) : coef 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [coef,ih,mul_one,add_comm (1:ℝ),div_self (by positivity)]

def blend (z w : ℝ) (k : ℕ) := ∑ i∈range (k+1),coef z i * coef w (k-i)

theorem blend_left (z w : ℝ) (k : ℕ) :
    (∑ i∈range (k+1+1),(i:ℝ)*(coef z i*coef w (k+1-i))) =
    ∑ i∈range (k+1),(z+i)*(coef z i*coef w (k-i)) := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_succ,Nat.succ_sub_succ_eq_sub,←mul_assoc,coef_succ,mul_assoc]

theorem blend_right (z w : ℝ) (k : ℕ) :
    (∑ i∈range (k+1+1),((k:ℝ)+1-i)*(coef z i*coef w (k+1-i))) =
    ∑ i∈range (k+1),(w+((k:ℝ)-i))*(coef z i*coef w (k-i)) := by
  rw [sum_range_succ]
  simp only [Nat.cast_succ,sub_self,zero_mul,add_zero]
  apply sum_congr rfl
  intro i im
  have ik : i ≤ k := by have := mem_range.mp im; omega
  rw [show k+1-i=k-i+1 by omega,mul_left_comm,show (k:ℝ)+1-i=(↑(k-i:ℕ):ℝ)+1 by
    rw [Nat.cast_sub ik];ring,coef_succ,Nat.cast_sub ik]
  ring

theorem blend_step (z w : ℝ) (k : ℕ) :
    ((k:ℝ)+1)*blend z w (k+1) = (z+w+k)*blend z w k := by
  have split := congrArg₂ (· + ·) (blend_left z w k) (blend_right z w k)
  rw [←sum_add_distrib,←sum_add_distrib] at split
  unfold blend
  rw [mul_sum,mul_sum]
  have a (i : ℕ) : (i:ℝ)+((k:ℝ)+1-i)=k+1 := by ring
  have b (i : ℕ) : (z+i)+(w+((k:ℝ)-i))=z+w+k := by ring
  simp only [←add_mul,a,b] at split
  exact split

theorem convolution (z w : ℝ) (k : ℕ) : blend z w k = coef (z+w) k := by
  induction k with
  | zero => simp [blend,coef]
  | succ k ih =>
    apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
    rw [blend_step,ih,coef_succ]


def D (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else n.factorization.prod (fun _ k => coef z k),by simp⟩

theorem D_at (z : ℝ) {n : ℕ} (np : n ≠ 0) :
    D z n = n.factorization.prod (fun _ k => coef z k) := by
  simp [D,np]

theorem D_nonneg {z : ℝ} (zp : 0 ≤ z) (n : ℕ) : 0 ≤ D z n := by
  by_cases h:n=0
  · simp [h]
  rw [D_at z h]
  exact prod_nonneg fun _ _ => coef_nonneg zp _

theorem D_unit (z : ℝ) : D z 1 = 1 := by
  simp [D_at z one_ne_zero]

theorem D_one {n : ℕ} (np : n ≠ 0) : D 1 n = 1 := by
  rw [D_at 1 np]
  exact prod_eq_one fun _ _ => coef_one _

theorem D_mult (z : ℝ) : IsMultiplicative (D z) := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨D_unit _,?_⟩
  intro m n mp np cp
  rw [D_at _ (mul_ne_zero mp np),D_at _ mp,D_at _ np,Nat.factorization_mul_of_coprime cp]
  exact Finsupp.prod_add_index_of_disjoint cp.disjoint_primeFactors _

theorem D_prime (z : ℝ) {p : ℕ} (pr : p.Prime) (k : ℕ) :
    D z (p^k) = coef z k := by
  rw [D_at z (pow_ne_zero _ pr.ne_zero),pr.factorization_pow]
  exact Finsupp.prod_single_index (by rfl : coef z 0 = 1)

theorem D_add (z w : ℝ) : D z * D w = D (z+w) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((D_mult z).mul (D_mult w)) _ (D_mult _)).mpr
  intro p k pr
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => D z a*D w b),
    Nat.sum_divisors_prime_pow pr,D_prime _ pr,←convolution]
  apply sum_congr rfl
  intro i im
  have le : i ≤ k := by have := mem_range.mp im; omega
  have eq : p^k/p^i=p^(k-i) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos pr.pos _)
    rw [←pow_add,Nat.sub_add_cancel le]
  rw [eq,D_prime _ pr,D_prime _ pr]


abbrev AF := ArithmeticFunction ℝ

theorem multiple (n k : ℕ) (f : AF) : (k • f) n = (k:ℝ) * f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,ArithmeticFunction.add_apply,ih,Nat.cast_succ]
    ring

theorem D_zero : D 0 = 1 := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (D_mult _)
    _ isMultiplicative_one).mpr
  intro p k hp
  rw [D_prime _ hp]
  cases k with
  | zero => simp [coef]
  | succ k =>
    have h : p^(k+1) ≠ 1 := (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).ne'
    rw [one_apply_ne h]
    induction k with
    | zero => simp [coef]
    | succ k ih =>
      rw [coef,ih (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).ne',mul_zero,zero_div]

theorem D_pow (x : ℝ) (a : ℕ) : D x ^ a = D (a*x) := by
  induction a with
  | zero => simp [D_zero]
  | succ a ih =>
    rw [pow_succ,ih,D_add,Nat.cast_succ,add_mul,one_mul]

theorem weight_sum (z : ℝ) (m : ℕ) : (∑ d∈m.divisors,D z d) = D (z+1) m := by
  rw [←D_add,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => D z i * D 1 j)]
  apply sum_congr rfl
  intro d dm
  obtain ⟨dv,mp⟩ := Nat.mem_divisors.mp dm
  have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero mp) dv) (Nat.pos_of_mem_divisors dm)
  rw [D_one pos.ne',mul_one]


def lower (f : AF) (T : ℕ) : AF := ⟨fun n => if n ≤ T then f n else 0,by simp⟩
def higher (f : AF) (T : ℕ) : AF := ⟨fun n => if T < n then f n else 0,by simp⟩
def NonnegAF (f : AF) := ∀ n : ℕ,0 ≤ f n

theorem split_eq (f : AF) (T : ℕ) : higher f T + lower f T = f := by
  ext n
  change (if T < n then f n else 0)+(if n ≤ T then f n else 0)=f n
  by_cases h : T < n
  · simp [h,h.not_ge]
  · simp [h,le_of_not_gt h]

theorem side_nonneg {f : AF} (h : NonnegAF f) (T : ℕ) :
    NonnegAF (higher f T) ∧ NonnegAF (lower f T) := by
  constructor <;> intro n <;> simp only [higher,lower,ArithmeticFunction.coe_mk] <;>
    split <;> first | exact h n | exact le_rfl

theorem prod_nonneg_af {f g : AF} (a : NonnegAF f) (b : NonnegAF g) :
    NonnegAF (f*g) := by
  intro n
  rw [ArithmeticFunction.mul_apply]
  exact sum_nonneg fun _ _ => mul_nonneg (a _) (b _)

theorem powers {f : AF} (h : NonnegAF f) (r : ℕ) : NonnegAF (f^r) := by
  induction r with
  | zero =>
    intro n
    rw [pow_zero,ArithmeticFunction.one_apply]
    split <;> norm_num
  | succ r ih => rw [pow_succ];exact prod_nonneg_af ih h

theorem vanish {g : AF} {T : ℕ} (start : ∀ i ≤ T,g i = 0) (r : ℕ) :
    ∀ m ≤ T^(r+1),(g^(r+1)) m=0 := by
  induction r with
  | zero => simpa only [zero_add,pow_one] using start
  | succ r ih =>
    intro m cap
    rw [pow_succ' T (r+1)] at cap
    rw [pow_succ' g (r+1),ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro z zm
    obtain ⟨eq,_⟩ := Nat.mem_divisorsAntidiagonal.mp zm
    by_cases sm : z.1 ≤ T
    · rw [start z.1 sm,zero_mul]
    · have le : z.2 ≤ T^(r+1) := by
        by_contra! high
        have big := Nat.mul_lt_mul_of_lt_of_lt (not_le.mp sm) high
        exact cap.not_gt (eq ▸ big)
      rw [ih z.2 le,mul_zero]

theorem vanish_more {g : AF} {m T r j : ℕ} (start : ∀ i ≤ T,g i=0)
    (size : m ≤ T^(r+1)) (big : r < j) (h : AF) :
    (g^j*h) m = 0 := by
  rw [show j=r+1+(j-(r+1)) by omega,pow_add,mul_assoc,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro z zm
  obtain ⟨eq,mp⟩ := Nat.mem_divisorsAntidiagonal.mp zm
  have dv : z.1∣m := ⟨z.2,eq.symm⟩
  have bound := (Nat.le_of_dvd (Nat.pos_of_ne_zero mp) dv).trans size
  rw [vanish start r z.1 bound,zero_mul]

theorem eval_sum (m : ℕ) (s : Finset ℕ) (F : ℕ → AF) :
    (∑ i∈s,F i) m = ∑ i∈s,F i m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [sum_insert fresh,ArithmeticFunction.add_apply,ih,sum_insert fresh]

theorem eval_choice (a m : ℕ) (f u : AF) :
    (f * (a:AF) * u) m = (a:ℝ)*(f*u) m := by
  rw [mul_comm f, mul_assoc,←nsmul_eq_mul,multiple]

theorem expansion (g f u : AF) (m r : ℕ) :
    ((g+f)^r * u) m =
      ∑ i∈range (r+1),(r.choose i:ℝ)*(g^i*f^(r-i)*u) m := by
  rw [add_pow,sum_mul,eval_sum]
  exact sum_congr rfl fun i _ => eval_choice (r.choose i) m _ _

theorem count {m r T : ℕ} {g f : AF} (gn : NonnegAF g) (fn : NonnegAF f)
    (start : ∀ i ≤ T,g i=0) (size : m ≤ T^(r+1)) :
    ((g+f)^(2*r)) m ≤ ((2*r).choose r:ℝ) * ((g+f)^r * f^r) m := by
  have eq := expansion g f 1 m (2*r)
  simp only [mul_one] at eq
  rw [eq,expansion g f (f^r),mul_sum]
  have sub : range (r+1) ⊆ range (2*r+1) := range_mono (by omega)
  rw [←sum_subset sub (f:=fun i => ((2*r).choose i:ℝ)*(g^i*f^(2*r-i)) m) (by
    intro i _ im
    have big : r < i := by simp only [mem_range] at im;omega
    rw [vanish_more start size big,mul_zero])]
  apply sum_le_sum
  intro i im
  have ir : i ≤ r := by have := mem_range.mp im;omega
  have cmp : ((2*r).choose i:ℝ) ≤ ((2*r).choose r:ℝ) := by
    exact_mod_cast (show (2*r).choose i ≤ (2*r).choose r by
      have h := Nat.choose_le_middle i (2*r)
      rwa [show 2*r/2=r by omega] at h)
  have c : (1:ℝ) ≤ r.choose i := by exact_mod_cast Nat.choose_pos ir
  have nn := prod_nonneg_af (powers gn i) (powers fn (2*r-i)) m
  have le : ((2*r).choose i:ℝ) ≤ ((2*r).choose r:ℝ)*(r.choose i:ℝ) :=
    cmp.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c)
  rw [←mul_assoc ((2*r).choose r:ℝ),mul_assoc (g^i),←pow_add,show r-i+r=2*r-i by omega]
  exact mul_le_mul_of_nonneg_right le nn

def total (f : AF) (m : ℕ) : ℝ := ∑ d∈m.divisors,f d

theorem mass_pow {m : ℕ} (mp : 0 < m) {f : AF} (fn : NonnegAF f) (r : ℕ) :
    ∀ n : ℕ,n∣m → (f^r*D 1) n ≤ total f m ^ r := by
  induction r with
  | zero =>
    intro n nm
    have np := Nat.pos_of_dvd_of_pos nm mp
    rw [pow_zero,one_mul,D_one np.ne',pow_zero]
  | succ r ih =>
    intro n nm
    have np := Nat.pos_of_dvd_of_pos nm mp
    rw [pow_succ' f,mul_assoc,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun i j => f i * (f^r*D 1) j)]
    have each (i : ℕ) (im : i∈n.divisors) :
        f i * (f^r * D 1) (n/i) ≤ f i * (total f m ^ r) := by
      have dv := Nat.dvd_of_mem_divisors im
      exact mul_le_mul_of_nonneg_left (ih _ ((Nat.div_dvd_of_dvd dv).trans nm)) (fn i)
    have sub := Nat.divisors_subset_of_dvd mp.ne' nm
    have fee : (∑ i∈n.divisors,f i) ≤ total f m :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => fn _
    apply (sum_le_sum each).trans
    rw [←sum_mul,pow_succ' (total f m)]
    exact mul_le_mul_of_nonneg_right fee (pow_nonneg (sum_nonneg fun _ _ => fn _) _)

theorem D_two (m : ℕ) : D 2 m = (m.divisors.card:ℝ) := by
  rw [show (2:ℝ)=1+1 by norm_num,←weight_sum]
  calc
    _ = ∑ _d∈m.divisors,(1:ℝ) := sum_congr rfl fun _ dm => D_one (Nat.pos_of_mem_divisors dm).ne'
    _ = _ := by simp

theorem fractional {r : ℕ} (rp : 0 < r) :
    D (1/(r:ℝ)) ^ r = D 1 ∧ D (1/(r:ℝ)) ^ (2*r) = D 2 := by
  have eq : D (1/(r:ℝ)) ^ r = D 1 := by
    rw [D_pow,mul_one_div,div_self (Nat.cast_ne_zero.mpr rp.ne')]
  exact ⟨eq,by rw [Nat.mul_comm,pow_mul,eq,pow_two,D_add];norm_num⟩

theorem main_estimate {m r T : ℕ} (mp : 0 < m) (rp : 0 < r) (size : m ≤ T^(r+1)) :
    (m.divisors.card:ℝ) ≤ ((2*r).choose r:ℝ) *
      (∑ d∈m.divisors with d ≤ T,D (1/(r:ℝ)) d)^r := by
  let f := D (1/(r:ℝ))
  have nn : NonnegAF f := D_nonneg (by positivity)
  obtain ⟨gn,fn⟩ := side_nonneg nn T
  have small (i : ℕ) (le : i ≤ T) : higher f T i = 0 := by
    change (if T < i then f i else 0)=0
    exact if_neg (not_lt.mpr le)
  have b := count gn fn small size
  have eq : total (lower f T) m = ∑ d∈m.divisors with d ≤ T,D (1/(r:ℝ)) d := by
    rw [sum_filter]
    rfl
  rw [split_eq] at b
  unfold f at b
  rw [(fractional rp).2,D_two,(fractional rp).1,mul_comm (D 1)] at b
  apply b.trans
  have cap := mass_pow mp fn r m (dvd_refl _)
  rw [eq] at cap
  exact mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)

open ArithmeticFunction.sigma
def weight (r d : ℕ) : ℝ :=
  ∏ p∈d.primeFactors, ∏ j∈range (d.factorization p), (1/(r:ℝ)+j)/(j+1:ℝ)

theorem coefficient (x : ℝ) (e : ℕ) :
    coef x e = ∏ j∈range e,(x+j)/(j+1:ℝ) := by
  induction e with
  | zero => simp [coef]
  | succ e ih =>
    rw [coef,prod_range_succ,←ih]
    ring

theorem weight_eq {d : ℕ} (pos : 0 < d) (r : ℕ) : D (1/(r:ℝ)) d = weight r d := by
  rw [D_at _ pos.ne']
  exact prod_congr rfl fun _ _ => coefficient _ _

theorem weighted {m r T : ℕ} (mp : 0 < m) (rp : 0 < r) (size : m ≤ T^(r+1)) :
    (↑(σ 0 m):ℝ) ≤ ((2*r).choose r:ℝ) *
      (∑ d∈m.divisors with d ≤ T,weight r d)^r := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have eq : (∑ d∈m.divisors with d ≤ T,D (1/(r:ℝ)) d) =
      ∑ d∈m.divisors with d ≤ T,weight r d :=
    sum_congr rfl fun _ dm => weight_eq (Nat.pos_of_mem_divisors (mem_filter.mp dm).1) _
  rw [←eq]
  exact main_estimate mp rp size


end
end WeightedCharge647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R5_H2_R1.H1 := by
  intro m r T mp rp size
  exact WeightedCharge647.weighted mp rp size
