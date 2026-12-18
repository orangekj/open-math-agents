import OMAReductions.R_Erdos647_erdos_647_R3_H2_R2
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Sym.Card

/-! Choose the largest d ≤ T dividing m. Unless m ≤ T, a prime p
in the remaining quotient has d * p > T. Remove both and recurse
on a number below T^(r−1). Each divisor contributes one small
divisor of d, one choice of whether to include p, and a divisor of
the recursive quotient. Collect the r small divisors in a multiset
and pad with ones. Counting the possible representations gives an
upper bound even when the blocks have common prime factors. -/
namespace SmallDivisors647
open Finset ArithmeticFunction.sigma
open scoped Pointwise
noncomputable section

private def small (T m : ℕ) := m.divisors.filter fun d => d ≤ T
private def count (T m : ℕ) := (small T m).card

private theorem member {T m d : ℕ} (mp : 0 < m) : d ∈ small T m ↔ d ∣ m ∧ d ≤ T := by
  simp [small, Nat.mem_divisors, mp.ne']

private theorem pos {T m : ℕ} (tp : 0 < T) (mp : 0 < m) : 0 < count T m :=
  card_pos.mpr ⟨1, (member mp).mpr ⟨one_dvd _, tp⟩⟩

private theorem split {T m : ℕ} (tp : 0 < T) (large : T < m) :
    ∃d p b : ℕ, d ≤ T ∧ p.Prime ∧ T < d*p ∧ m=d*p*b := by
  have mp := tp.trans large
  have live : (small T m).Nonempty := card_pos.mp (pos tp mp)
  let d := (small T m).max' live
  have dm : d ∈ small T m := max'_mem ..
  obtain ⟨⟨a, ma⟩, low⟩ := (member mp).mp dm
  have ne : a ≠ 1 := by intro eq; rw [eq, mul_one] at ma; omega
  have pr := Nat.minFac_prime ne
  obtain ⟨b, eq⟩ := Nat.minFac_dvd a
  have form : m=d*a.minFac*b := by rw [mul_assoc, ←eq, ←ma]
  refine ⟨d, a.minFac, b, low, pr, ?_, form⟩
  by_contra! le
  have hit : d*a.minFac ∈ small T m := (member mp).mpr ⟨⟨b, form⟩, le⟩
  have hi : d*a.minFac ≤ d := le_max' _ _ hit
  have dp := Nat.pos_of_mem_divisors (mem_filter.mp dm).1
  have gt := Nat.mul_lt_mul_of_pos_left pr.one_lt dp
  omega

variable {A : Finset ℕ} {r : ℕ}
private def value (s : Sym (↥A) r) : ℕ := ((s : Multiset (↥A)).map Subtype.val).prod

private theorem cons (a : A) (s : Sym (↥A) r) : value (Sym.cons a s)=a.val*value s := by
  simp [value, Sym.coe_cons]
private theorem pad (u : A) (one : u.val=1) (a : A) (r : ℕ) :
    value (Sym.cons a (Sym.replicate r u))=a.val := by
  rw [cons]; simp [value, Sym.coe_replicate, one]

private theorem cover (r : ℕ) (rp : 0 < r) {T m : ℕ} (tp : 0 < T) (mp : 0 < m) (up : m ≤ T^r)
    (includeA : small T m ⊆ A) : ∃E : Finset ℕ, E.card ≤ 2^(r-1) ∧
    ∀v ∈ m.divisors, ∃a ∈ E, ∃s : Sym (↥A) r, v=a*value s := by
  classical
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    by_cases low : m ≤ T
    · refine ⟨{1}, by simp; exact Nat.one_le_pow _ _ (by decide), fun v vm => ?_⟩
      let a : A := ⟨v, includeA (mem_filter.mpr ⟨vm, (Nat.le_of_dvd mp (Nat.dvd_of_mem_divisors vm)).trans low⟩)⟩
      let u : A := ⟨1, includeA ((member mp).mpr ⟨one_dvd _, tp⟩)⟩
      exact ⟨1, mem_singleton_self _, Sym.cons a (Sym.replicate r u), by rw [one_mul, pad u rfl]⟩
    have rr : 0 < r := by
      by_contra! no
      rw [Nat.eq_zero_of_le_zero no] at up
      simp at up
      omega
    obtain ⟨d, p, b, dt, pr, high, form⟩ := SmallDivisors647.split tp (lt_of_not_ge low)
    have bp : 0 < b := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad, mul_zero] at form; omega
    have bu : b ≤ T^r := by
      rw [form, pow_succ' T] at up
      exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right b high.le).trans up) tp
    have bd : b ∣ m := ⟨d*p, form.trans (mul_comm ..)⟩
    have dd : d ∣ m := ⟨p*b, form.trans (mul_assoc ..)⟩
    have dp := Nat.pos_of_dvd_of_pos dd mp
    have sub : small T b ⊆ A := (filter_subset_filter _ (Nat.divisors_subset_of_dvd mp.ne' bd)).trans includeA
    obtain ⟨E, cap, repr⟩ := ih rr bp bu sub
    refine ⟨p.divisors*E, ?_, ?_⟩
    · have h : p.divisors.card=2 := by rw [pr.divisors, card_pair (Ne.symm pr.ne_one)]
      apply card_mul_le.trans
      rw [h, Nat.add_sub_cancel]
      exact (Nat.mul_le_mul_left 2 cap).trans_eq (by rw [←pow_succ', Nat.sub_add_cancel rr])
    intro v vm
    rw [form, Nat.divisors_mul, Nat.divisors_mul] at vm
    obtain ⟨w, wm, t, tm, rfl⟩ := mem_mul.mp vm
    obtain ⟨i, im, z, zm, rfl⟩ := mem_mul.mp wm
    obtain ⟨a, am, s, rfl⟩ := repr t tm
    have ia : i ∈ A := includeA ((member mp).mpr ⟨(Nat.dvd_of_mem_divisors im).trans dd,
      (Nat.le_of_dvd dp (Nat.dvd_of_mem_divisors im)).trans dt⟩)
    refine ⟨z*a, mem_mul.mpr ⟨z, zm, a, am, rfl⟩, Sym.cons ⟨i, ia⟩ s, ?_⟩
    rw [cons]; simp only; ring

private theorem bound (r : ℕ) (rp : 0 < r) {T m : ℕ} (tp : 0 < T) (mp : 0 < m) (up : m ≤ T^r) :
    σ 0 m ≤ 2^(r-1)*((count T m+r-1).choose r) := by
  classical
  let A := small T m
  obtain ⟨E, cap, hit⟩ := cover r rp tp mp up (A := A) (fun _ h => h)
  let U := E ×ˢ (univ : Finset (Sym (↥A) r))
  have sub : m.divisors ⊆ U.image (fun z => z.1*value z.2) := by
    intro v vm
    obtain ⟨a, am, s, eq⟩ := hit v vm
    exact mem_image.mpr ⟨(a, s), mem_product.mpr ⟨am, mem_univ _⟩, eq.symm⟩
  have le := (card_le_card sub).trans card_image_le
  rw [show U=E ×ˢ (univ : Finset (Sym (↥A) r)) from rfl, card_product, card_univ,
    Sym.card_sym_eq_choose, Fintype.card_coe] at le
  rw [ArithmeticFunction.sigma_zero_apply]
  exact le.trans (Nat.mul_le_mul_right _ cap)

end
end SmallDivisors647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3_H2_R2.H1 := by
  intro m T r mp tp rp up
  exact SmallDivisors647.bound r rp tp mp up
