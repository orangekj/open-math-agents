import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1_H2_R3
import Mathlib

/- For z at least 2^q, normalized rising factorials dominate the
q-th powers of local divisor counts. Multiplicativity and the
coefficient convolution add their real parameters. The arithmetic
mean at z=1+a/b is bounded using b copies of the harmonic sum at
a/b in the product region up to U^b, then the reverse comparison
for the integer a. All sums are finite. -/
namespace PowerCharge647
open Finset Real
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

theorem chord {q : ℝ} (qh : 1 ≤ q) {x : ℝ} (xh : 1 ≤ x) :
    x*((x+1)/x)^q ≤ 2^q + (x-1) := by
  have xp : 0 < x := by linarith
  have weights : (x-1)/x+1/x=1 := by field_simp;ring
  have h := (convexOn_rpow qh).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (div_nonneg (by linarith : 0 ≤ x-1) xp.le)
    (show 0 ≤ 1/x by positivity) weights
  simp only [smul_eq_mul,mul_one,Real.one_rpow] at h
  rw [show (x-1)/x+1/x*2=(x+1)/x by ring] at h
  apply (mul_le_mul_of_nonneg_left h xp.le).trans
  exact le_of_eq (by field_simp;ring)

theorem majorant {q z : ℝ} (qh : 1 ≤ q) (zh : (2:ℝ)^q ≤ z) (k : ℕ) :
    ((k:ℝ)+1)^q ≤ coef z k := by
  induction k with
  | zero => simp [coef]
  | succ k ih =>
    have h := chord qh (show 1 ≤ (k:ℝ)+1 by simp)
    rw [add_sub_cancel_right] at h
    have zn : 0 ≤ z := (by positivity : (0:ℝ) ≤ 2^q).trans zh
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
    rw [coef_succ]
    have base : 0 < (k:ℝ)+1 := by positivity
    calc
      _ = ((k:ℝ)+1)*(((k:ℝ)+1+1)/((k:ℝ)+1))^q*((k:ℝ)+1)^q := by
        rw [mul_assoc,←Real.mul_rpow (by positivity) base.le,div_mul_cancel₀ _ base.ne']
      _ ≤ _ := mul_le_mul (h.trans (add_le_add zh le_rfl)) ih (by positivity) (by positivity)
end
end PowerCharge647

namespace PowerCharge647
open Finset Real ArithmeticFunction
noncomputable section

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

theorem raised {q z : ℝ} (qh : 1 ≤ q) (zh : (2:ℝ)^q ≤ z) (n : ℕ) :
    (n.divisors.card:ℝ)^q ≤ D z n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k pr _ =>
    rw [D_prime _ pr,←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow pr]
    push_cast
    exact majorant qh zh k
  | zero =>
    have ne : q ≠ 0 := by linarith
    simp [Real.zero_rpow ne]
  | one => simp [D_unit]
  | coprime m n _ _ cp l r =>
    have zp : 0 ≤ z := (by positivity : (0:ℝ) ≤ 2^q).trans zh
    rw [Nat.Coprime.card_divisors_mul cp,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
      (D_mult z).map_mul_of_coprime cp]
    exact mul_le_mul l r (by positivity) (D_nonneg zp _)
end
end PowerCharge647

namespace PowerCharge647
open Finset ArithmeticFunction
noncomputable section

def pairs (X : ℕ) : Finset (ℕ × ℕ) := (Icc 1 X).biUnion Nat.divisorsAntidiagonal

theorem mem_pairs {X : ℕ} {z : ℕ × ℕ} :
    z ∈ pairs X ↔ 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 ≤ X := by
  constructor
  · intro h
    obtain ⟨n,nm,hit⟩ := mem_biUnion.mp h
    obtain ⟨eq,ne⟩ := Nat.mem_divisorsAntidiagonal.mp hit
    have pos : 0 < z.1*z.2 := eq.symm ▸ (mem_Icc.mp nm).1
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul pos.ne'),Nat.pos_of_ne_zero (right_ne_zero_of_mul pos.ne'),
      eq.le.trans (mem_Icc.mp nm).2⟩
  · rintro ⟨ap,bp,ub⟩
    have pos := Nat.mul_pos ap bp
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨pos,ub⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,pos.ne'⟩⟩

theorem between (X Y : ℕ) : (Icc 1 X ×ˢ Icc 1 Y) ⊆ pairs (X*Y) := by
  intro z m
  obtain ⟨x,y⟩ := mem_product.mp m
  obtain ⟨l,u⟩ := mem_Icc.mp x
  obtain ⟨r,v⟩ := mem_Icc.mp y
  exact mem_pairs.mpr ⟨l,r,Nat.mul_le_mul u v⟩

theorem within (X : ℕ) : pairs X ⊆ Icc 1 X ×ˢ Icc 1 X := by
  intro z m
  obtain ⟨x,y,le⟩ := mem_pairs.mp m
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨x,(Nat.le_mul_of_pos_right _ y).trans le⟩,
    mem_Icc.mpr ⟨y,(Nat.le_mul_of_pos_left _ x).trans le⟩⟩

theorem expand (X : ℕ) (z w : ℝ) (f : ℕ → ℝ) :
    (∑ n∈Icc 1 X,D (z+w) n*f n) =
    ∑ p∈pairs X,D z p.1*D w p.2*f (p.1*p.2) := by
  rw [←D_add]
  unfold pairs
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro n _
    rw [ArithmeticFunction.mul_apply,sum_mul]
    exact sum_congr rfl fun p pm => by rw [(Nat.mem_divisorsAntidiagonal.mp pm).1]
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro p am bm
    exact ne ((Nat.mem_divisorsAntidiagonal.mp am).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp bm).1)

def mass (X : ℕ) (z : ℝ) : ℝ := ∑ n∈Icc 1 X,D z n / n

theorem mass_nn (X : ℕ) {z : ℝ} (zp : 0 ≤ z) : 0 ≤ mass X z :=
  sum_nonneg fun n _ => div_nonneg (D_nonneg zp n) (by positivity)

theorem mass_expand (X : ℕ) (z w : ℝ) :
    mass X (z+w) = ∑ p∈pairs X,(D z p.1/p.1)*(D w p.2/p.2) := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [expand X z w (fun n => (n:ℝ)⁻¹)]
  apply sum_congr rfl
  intro p _
  rw [Nat.cast_mul,mul_inv_rev]
  ring

theorem mass_pair (X Y : ℕ) (z w : ℝ) :
    mass X z*mass Y w = ∑ p∈Icc 1 X ×ˢ Icc 1 Y,(D z p.1/p.1)*(D w p.2/p.2) := by
  unfold mass
  rw [sum_product,sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum ..

theorem mass_lower (X Y : ℕ) {z w : ℝ} (zp : 0 ≤ z) (wp : 0 ≤ w) :
    mass X z*mass Y w ≤ mass (X*Y) (z+w) := by
  rw [mass_expand,mass_pair]
  apply sum_le_sum_of_subset_of_nonneg (between ..)
  intro p _ _
  exact mul_nonneg (div_nonneg (D_nonneg zp _) (by positivity))
    (div_nonneg (D_nonneg wp _) (by positivity))

theorem mass_upper (X : ℕ) {z w : ℝ} (zp : 0 ≤ z) (wp : 0 ≤ w) :
    mass X (z+w) ≤ mass X z*mass X w := by
  rw [mass_expand,mass_pair]
  apply sum_le_sum_of_subset_of_nonneg (within ..)
  intro p _ _
  exact mul_nonneg (div_nonneg (D_nonneg zp _) (by positivity))
    (div_nonneg (D_nonneg wp _) (by positivity))

end
end PowerCharge647

namespace PowerCharge647
open Finset
noncomputable section

theorem mass_one (X : ℕ) : mass X 1 = (harmonic X:ℝ) := by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  apply sum_congr rfl
  intro n nm
  have pos : 0 < n := (mem_Icc.mp nm).1
  rw [D_one pos.ne',one_div,Rat.cast_inv,Rat.cast_natCast]

theorem integer_cap (X : ℕ) {a : ℕ} (ap : 0 < a) :
    mass X a ≤ (harmonic X:ℝ)^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases az : a=0
    · simp [az,mass_one]
    rw [Nat.cast_succ,pow_succ]
    apply (mass_upper X (by positivity : 0 ≤ (a:ℝ)) (by norm_num : (0:ℝ) ≤ 1)).trans
    have nn := mass_nn X (show (0:ℝ) ≤ 1 by norm_num)
    rw [mass_one] at nn ⊢
    exact mul_le_mul_of_nonneg_right (ih (by omega)) nn

theorem repeated (X : ℕ) {z : ℝ} (zp : 0 ≤ z) {b : ℕ} (bp : 0 < b) :
    mass X z ^ b ≤ mass (X^b) (b*z) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases bz : b=0
    · simp [bz]
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (mass_nn X zp)).trans
      (mass_lower _ _ (by positivity) zp)

theorem fraction (X : ℕ) {a b : ℕ} (ap : 0 < a) (bp : 0 < b) :
    mass X ((a:ℝ)/b) ^ b ≤ (harmonic (X^b):ℝ)^a := by
  have h := repeated X (by positivity : 0 ≤ (a:ℝ)/b) bp
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact h.trans (integer_cap _ ap)

theorem ordinary_sum (X : ℕ) {z : ℝ} (zp : 0 ≤ z) :
    (∑ n∈Icc 1 X,D (z+1) n) ≤ X*mass X z := by
  have h := expand X z 1 (fun _ => 1)
  simp only [mul_one] at h
  have same : (∑ p∈pairs X,D z p.1 * D 1 p.2) =
      ∑ p∈(Icc 1 X ×ˢ Icc 1 X),if p.1*p.2 ≤ X then D z p.1 else 0 := by
    rw [←sum_filter]
    have eq : ((Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1*p.2 ≤ X)) = pairs X := by
      ext p
      rw [mem_filter]
      constructor
      · rintro ⟨mem,le⟩
        obtain ⟨l,r⟩ := mem_product.mp mem
        exact mem_pairs.mpr ⟨(mem_Icc.mp l).1,(mem_Icc.mp r).1,le⟩
      · exact fun m => ⟨within X m,(mem_pairs.mp m).2.2⟩
    rw [eq]
    exact sum_congr rfl fun p pm => by rw [D_one (mem_pairs.mp pm).2.1.ne',mul_one]
  unfold mass
  rw [h,same,sum_product,mul_sum]
  apply sum_le_sum
  intro i im
  have ip : 0 < i := (mem_Icc.mp im).1
  dsimp only
  rw [←sum_filter]
  have sub : (Icc 1 X).filter (fun j => i*j ≤ X) ⊆ Icc 1 (X/i) := by
    intro j jm
    obtain ⟨mem,le⟩ := mem_filter.mp jm
    exact mem_Icc.mpr ⟨(mem_Icc.mp mem).1,(Nat.le_div_iff_mul_le ip).mpr (by rwa [mul_comm])⟩
  have cr := card_le_card sub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at cr
  rw [sum_const,nsmul_eq_mul]
  have le : (((Icc 1 X).filter (fun j => i*j ≤ X)).card:ℝ) ≤ (X:ℝ)/i :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (Nat.mul_le_mul_right i cr).trans (Nat.div_mul_le_self X i))
  exact (mul_le_mul_of_nonneg_right le (D_nonneg zp i)).trans (le_of_eq (by ring))
end
end PowerCharge647

namespace PowerCharge647
open Finset Real ArithmeticFunction.sigma
noncomputable section

def moment (X : ℕ) (q : ℝ) := ∑ n∈Icc 1 X,((σ 0 n:ℕ):ℝ)^q

theorem mean {q : ℝ} {a b : ℕ} (qh : 1 ≤ q) (bp : 0 < b)
    (cover : (b:ℝ)*(2^q-1) ≤ a) (X : ℕ) :
    moment X q ^ b ≤ (X:ℝ)^b * (harmonic (X^b):ℝ)^a := by
  have br : (0:ℝ) < b := by positivity
  have h : (2:ℝ)^q ≤ (a:ℝ)/b + 1 :=
    sub_le_iff_le_add.mp ((le_div_iff₀ br).mpr (by rwa [mul_comm]))
  have big : (2:ℝ) ≤ 2^q := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) qh
  have ap : 0 < a := by
    by_contra! small
    have az : a=0 := by omega
    rw [az,Nat.cast_zero,zero_div] at h
    linarith
  have lower : moment X q ≤ ∑ n∈Icc 1 X,D ((a:ℝ)/b+1) n := by
    apply sum_le_sum
    intro n _
    rw [ArithmeticFunction.sigma_zero_apply]
    exact raised qh h n
  have bound := lower.trans (ordinary_sum X (by positivity))
  have nn : 0 ≤ moment X q := sum_nonneg fun n _ => by positivity
  apply (pow_le_pow_left₀ nn bound b).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (fraction _ ap bp) (by positivity)

end
end PowerCharge647

namespace PowerCharge647
open Finset Real ArithmeticFunction.sigma

theorem tangent {q t x c : ℝ} (qh : 1 < q) (tp : 0 < t)
    (touch : (q-1)*t = q*c) (xp : 0 ≤ x) :
    (x-c)*(q*t^(q-1)) ≤ x^q := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x/t-1 by linarith [div_nonneg xp tp.le]) qh.le
  rw [show 1+(x/t-1)=x/t by ring] at h
  have base : (x-c)*q = t*(1+q*(x/t-1)) := by
    have div : t*(x/t)=x := mul_div_cancel₀ _ tp.ne'
    linarith only [congrArg (fun u : ℝ => q*u) div,touch]
  calc
    _ = (1+q*(x/t-1))*t^q := by
      rw [←mul_assoc,base,Real.rpow_sub_one tp.ne']
      field_simp
    _ ≤ (x/t)^q*t^q := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [←Real.mul_rpow (by positivity) tp.le,div_mul_cancel₀ _ tp.ne']

theorem local_charge {q t : ℝ} {T : ℕ} (qh : 1 < q) (tp : 0 < t)
    (touch : (q-1)*t = q*(T+3)) (m : ℕ) :
    (↑(σ 0 m - (T+3)) : ℝ) * (q*t^(q-1)) ≤ (↑(σ 0 m) : ℝ)^q := by
  rcases le_total (T+3) (σ 0 m) with lo|hi
  · rw [Nat.cast_sub lo,Nat.cast_add,Nat.cast_ofNat]
    exact tangent qh tp touch (by positivity)
  · rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero,zero_mul]
    positivity

theorem cost_sum {q t : ℝ} {T : ℕ} (qh : 1 < q) (tp : 0 < t)
    (touch : (q-1)*t = q*(T+3)) (U : ℕ) :
    (↑(∑ m ∈ range (U+1), (σ 0 m - (T+3))) : ℝ) * (q*t^(q-1)) ≤ moment U q := by
  have seteq : range (U+1) = insert 0 (Icc 1 U) := by
    ext m
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [seteq,sum_insert (by simp : 0 ∉ Icc 1 U)]
  simp only [ArithmeticFunction.map_zero,Nat.zero_sub,zero_add,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun m _ => local_charge qh tp touch m
end PowerCharge647

open PowerCharge647 in
theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R3.H1 := by
  intro U T a b q t qh tp touch bp cost
  have qp : 0 < q := by linarith
  exact (pow_le_pow_left₀ (by positivity) (cost_sum qh tp touch U) b).trans
    (mean qh.le bp cost U)
