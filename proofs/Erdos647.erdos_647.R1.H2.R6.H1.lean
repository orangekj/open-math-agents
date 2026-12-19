import OMAReductions.R_Erdos647_erdos_647_R1_H2_R6
import Mathlib

/- The counter list stores binary digits from least to most significant.
At every position the next prime power adds one via XOR and AND.
The comparison processes bits in the same order and breaks ties
according to the lower digits already read. Every unflagged index
satisfies the required inequality by the multiplicative divisor
formula. The proof accepts any finite height bound and any row
weights satisfying the stated inequalities. -/
namespace Packed647
open Finset ArithmeticFunction.sigma
noncomputable section

def bit (a i : ℕ) := if a.testBit i then 1 else 0

def read (i : ℕ) : List ℕ → ℕ
  | []=>0
  | a::L=>bit a i+2*read i L

def inc (z : ℕ) (xs : List ℕ) := List.rec (motive := fun _ : List ℕ => ℕ → List ℕ)
      (fun z => [z]) (fun a rest recval z =>
        if z = 0 then a::rest else (a ^^^ z)::recval (a &&& z) ) xs z

theorem inc_cons (z a : ℕ) (L : List ℕ) : inc z (a::L) =
    if z = 0 then a::L else (a ^^^ z)::inc (a &&& z) L := rfl

def compare (t q : ℕ) (xs : List ℕ) := List.rec (motive := fun _ : List ℕ => ℕ → ℕ → ℕ)
      (fun t q => if t = 0 then q else 0)
      (fun a _ recval t q => recval (t/2) (if t%2 = 0 then a ||| q else a &&& q)) xs t q

theorem compare_cons (t q a : ℕ) (L : List ℕ) :
    compare t q (a::L) = compare (t/2) (if t%2 = 0 then a ||| q else a &&& q) L := rfl

theorem carry (a b i : ℕ) : bit (a^^^b) i+2*bit (a&&&b) i = bit a i+bit b i := by
  unfold bit
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem inc_read (i z : ℕ) (L : List ℕ) : read i (inc z L)=read i L+bit z i := by
  induction L generalizing z with
  | nil=>simp [read,inc]
  | cons a L ih=>
    rw [inc_cons]
    split
    · rename_i h;subst z;simp [read,bit]
    · rw [read,ih,read]
      have:=carry a z i
      omega

theorem greater (i t tie : ℕ) (L : List ℕ) :
    (compare t tie L).testBit i=true ↔ t < read i L ∨ (t=read i L ∧ tie.testBit i=true) := by
  induction L generalizing t tie with
  | nil=>by_cases z:t=0 <;> simp [compare,read,z]
  | cons a L ih=>
    rw [compare_cons,ih,read,bit]
    split <;> simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] <;>
      cases a.testBit i <;> cases tie.testBit i <;> simp <;> omega

def spread (p b l : ℕ) := Nat.rec (motive := fun _ => ℕ) b
      (fun j z => z ||| (z <<< (p*(1 <<< j)))) l
theorem spread_zero (p b : ℕ) : spread p b 0 = b := rfl
theorem spread_succ (p b j : ℕ) : spread p b (j+1) =
    spread p b j ||| (spread p b j <<< (p*(1 <<< j))) := rfl

theorem fill {p b h i : ℕ} (large : i < p*2^h) (set : b.testBit (i%p)=true) :
    (spread p b h).testBit i=true := by
  induction h generalizing i with
  | zero=>
    rw [pow_zero,mul_one] at large
    rwa [spread_zero,← Nat.mod_eq_of_lt large]
  | succ h ih=>
    rw [pow_succ,←mul_assoc] at large
    simp only [spread_succ,Nat.testBit_or,Nat.testBit_shiftLeft,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rw [show (1<<<h)=2^h by rw [Nat.shiftLeft_eq,one_mul]]
    by_cases lo:i < p*2^h
    · exact Or.inl (ih lo set)
    · right
      refine ⟨by omega,ih (by omega) ?_⟩
      have id:i-p*2^h+p*2^h=i:=by omega
      have eq: (i-p*2^h)%p=i%p:=by
        calc
          _ = ((i-p*2^h)+p*2^h)%p := by simp
          _ = _ := by rw [id]
      rwa [eq]

def stripe (n w p : ℕ) :=
  if n%p < w then spread p (1<<<(n%p)) ((w/p).log2+1) else 0

theorem stripe_hit {n w p i : ℕ} (pp : 0 < p) (small:i < w) (le:i ≤ n) (dv:p∣n-i) :
    (stripe n w p).testBit i=true := by
  have key:n%p=i%p:=(Nat.modEq_iff_dvd' le).mpr dv |>.symm
  have sm:n%p < w:=by rw [key];exact (Nat.mod_le i p).trans_lt small
  rw [stripe,if_pos sm]
  apply fill
  · rw [Nat.log2_eq_log_two,mul_comm]
    exact small.trans ((Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w/p)))
  · rw [Nat.shiftLeft_eq,one_mul,key,Nat.testBit_two_pow]
    simp

def count (n w : ℕ) (ps : List ℕ) := ps.foldr (fun p c => inc (stripe n w p) c) []
theorem count_cons (n w p : ℕ) (ps : List ℕ) :
    count n w (p::ps) = inc (stripe n w p) (count n w ps) := rfl

def hits (m : ℕ) (ps : List ℕ) := (ps.filter (fun p=>decide (p∣m))).length

theorem bounded (ps : List ℕ) {n w i : ℕ} (small:i < w) (le:i < n) :
    hits (n-i) ps ≤ read i (count n w ps) := by
  induction ps with
  | nil=>simp [hits,count,read]
  | cons p ps ih=>
    rw [count_cons,inc_read]
    unfold hits at *
    by_cases h:p∣n-i
    · have pp:=Nat.pos_of_dvd_of_pos h (by omega)
      simpa [List.filter_cons,h,bit,stripe_hit pp small le.le h] using ih
    · simp [h]
      omega


abbrev Rate:=ℕ×List ℕ
def levels (t : List ℕ) (e : ℕ) := (t.filter (fun r=>decide (r ≤ e))).length

def moduli (P : List Rate) := P.flatMap (fun z=>z.2.map (fun e=>z.1^e))

theorem agrees {p m : ℕ} (pr : p.Prime) (mp : 0 < m) (ws : List ℕ) :
    levels ws (m.factorization p) = hits m (ws.map (fun r=>p^r)) := by
  unfold levels hits
  induction ws with
  | nil=>rfl
  | cons a ws ih=>
    simp only [List.map_cons,List.filter_cons,pr.pow_dvd_iff_le_factorization mp.ne']
    split <;> simp [ih]

def byPrime (p m : ℕ) : List Rate → ℕ
  | []=>0
  | (q,ws)::P => (if p=q then hits m (ws.map (fun r=>q^r)) else 0)+byPrime p m P

theorem charged {p m : ℕ} {ws : List ℕ} {P : List Rate} (pm : (p,ws)∈P) :
    hits m (ws.map (fun r=>p^r)) ≤ byPrime p m P := by
  induction P with
  | nil=>simp at pm
  | cons a P ih=>
    obtain ⟨q,es⟩:=a
    rw [byPrime]
    rcases List.mem_cons.mp pm with eq|left
    · cases eq;simp
    · exact (ih left).trans (Nat.le_add_left ..)

theorem total_cost (s : Finset ℕ) (m : ℕ) (P : List Rate) :
    (∑p∈s,byPrime p m P) ≤ hits m (moduli P) := by
  induction P with
  | nil=>simp [hits,moduli,byPrime]
  | cons a P ih=>
    obtain ⟨q,es⟩:=a
    simp only [byPrime,sum_add_distrib,sum_ite_eq',moduli,List.flatMap_cons,hits,
      List.filter_append,List.length_append] at *
    split <;> omega


def Rows (T B : ℕ) (P : List Rate) := (∀ p : ℕ, p.Prime → p < 2^T → ∃ es : List ℕ, (p,es) ∈ P ∧
    ∀ j : ℕ, j < B → (j+1)^T ≤ p^j * 2^(es.filter (fun l => decide (l≤j))).length)

theorem exponent {m p B : ℕ} (pr:p.Prime) (mp : 0 < m) (size:m < 2^B) :
    m.factorization p < B := by
  have lower:=Nat.pow_le_pow_left pr.two_le (m.factorization p)
  have upper:=Nat.le_of_dvd mp (Nat.ordProj_dvd m p)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lower.trans_lt (upper.trans_lt size))

theorem factor_bound {m p T B : ℕ} (pr : p.Prime) (mp : 0 < m) (size:m < 2^B)
    {P : List Rate} (valid : Rows T B P) :
    (m.factorization p+1)^T ≤ p^(m.factorization p)*2^(byPrime p m P) := by
  let e:=m.factorization p
  by_cases low:p < 2^T
  · obtain ⟨t,mem,cost⟩:=valid p pr low
    specialize cost _ (exponent pr mp size)
    change (m.factorization p+1)^T ≤ p^(m.factorization p)*2^(levels t (m.factorization p)) at cost
    rw [agrees pr mp] at cost
    exact cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (charged mem)))
  · calc
      _ ≤ (2^e)^T := Nat.pow_le_pow_left e.lt_two_pow_self _
      _ = (2^T)^e:=by rw [←pow_mul,←pow_mul,Nat.mul_comm e]
      _ ≤ p^e:=Nat.pow_le_pow_left (by omega) _
      _ ≤ _:=Nat.le_mul_of_pos_right _ (by positivity)

theorem weight {m T B : ℕ} (mp : 0 < m) (size : m < 2^B) {P : List Rate}
    (valid : Rows T B P) :
    (σ 0 m)^T ≤ m*2^(hits m (moduli P)) := by
  rw [ArithmeticFunction.sigma_zero_apply,Nat.card_divisors mp.ne',←prod_pow]
  calc
    _ ≤ ∏p∈m.primeFactors,p^(m.factorization p)*2^(byPrime p m P) :=
      prod_le_prod' (fun p pm=>factor_bound (Nat.prime_of_mem_primeFactors pm) mp size valid)
    _ = m*2^(∑p∈m.primeFactors,byPrime p m P):=by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization mp.ne',prod_pow_eq_pow_sum]
    _ ≤ _:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (total_cost ..))



theorem sound : OMA.R_Erdos647_erdos_647_R1_H2_R6.H1 := by
  intro n B D a w T t P size tp last cap rows
  change ∀ i : ℕ, i < w →
    (compare t 0 (count (n-a) w (moduli P))).testBit i = false →
      σ 0 (n-(a+i)) ≤ a+i+D
  intro i small clear
  have lt : i < n-a := by omega
  have bound : read i (count (n-a) w (moduli P)) ≤ t := by
    by_contra! hi
    have hit := (greater i t 0 (count (n-a) w (moduli P))).mpr (Or.inl hi)
    rw [clear] at hit
    contradiction
  have raw := weight (by omega : 0 < n-a-i) (by omega : n-a-i < 2^B)
    (show Rows T B P from rows)
  have short := (bounded (moduli P) small lt).trans bound
  rw [←Nat.sub_sub]
  apply (Nat.pow_le_pow_iff_left tp.ne').mp
  exact raw.trans ((Nat.mul_le_mul (by omega : n-a-i ≤ n) (Nat.pow_le_pow_right
    (by decide : 0 < 2) short)).trans (cap.trans (Nat.pow_le_pow_left (by omega) T)))

end
end Packed647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R6.H1 := Packed647.sound
