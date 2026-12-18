import OMAReductions.R_Erdos647_erdos_647_R2_H3_R3
import Mathlib

/- The factors of the 23 offsets are handled uniformly. The small part
is captured by a single gcd. If it were missing another copy of a small
prime, that larger divisor would force an excessive divisor count.
The possible residual powers are separated by square classes. -/
namespace Residual647
open Finset ArithmeticFunction.sigma
private def slots : List ℕ :=
  [7,11,13,14,15,21,22,26,28,30,32,36,40,42,44,45,48,56,60,72,84,90,120]
private def h (k : ℕ) := k.gcd 720720

private theorem slotFacts {k : ℕ} (km : k∈slots) : 0 < k ∧ k ≤ 120 ∧ 0 < h k ∧
    h k ≤ 120 ∧ h k ∣ k ∧ h k ∣ 720720 ∧ k+2 < 8*σ 0 (h k) := by
  have test : slots.all (fun i=>decide (0 < i ∧ i ≤ 120 ∧ 0 < h i ∧ h i ≤ 120 ∧
      h i ∣ i ∧ h i ∣ 720720 ∧ i+2 < 8*σ 0 (h i)))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test _ km)

-- Divisor copies bound exponent growth, without a coprimality hypothesis.
private theorem copies {m f : ℕ} (mp : 0 < m) (fp : 0 < f) (nd : ¬f∣m) (j : ℕ) :
    (j+1)*(σ 0 m) ≤ σ 0 (m*f^j) := by
  rw [ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply,←card_range (j+1),←card_product]
  have order {i k a b : ℕ} (bm : b∈m.divisors) (eq : a*f^i=b*f^k) : i ≤ k := by
    by_contra! bad
    have h : a*f^(i-k)=b:=by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos fp k)
      rw [mul_assoc,←pow_add,Nat.sub_add_cancel bad.le]
      exact eq
    exact nd (((dvd_pow_self f (by omega : i-k≠0)).trans (dvd_mul_left _ a)).trans
      (by rw [h];exact Nat.dvd_of_mem_divisors bm))
  apply card_le_card_of_injOn (fun z : ℕ×ℕ=>z.2*f^z.1)
  · rintro ⟨i,a⟩ mem
    obtain ⟨il,am⟩:=mem_product.mp mem
    have hi : i ≤ j:=Nat.le_of_lt_succ (mem_range.mp il)
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors am) (pow_dvd_pow _ hi),
      (Nat.mul_pos mp (pow_pos fp _)).ne'⟩
  · rintro ⟨i,a⟩ ma ⟨k,b⟩ mb eq
    have am : a∈m.divisors:=(mem_product.mp ma).2
    have bm : b∈m.divisors:=(mem_product.mp mb).2
    change a*f^i=b*f^k at eq
    have same:=le_antisymm (order bm eq) (order am eq.symm)
    subst k
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (pow_pos fp i) eq)

private theorem mono {d m : ℕ} (mp : 0 < m) (dv : d ∣ m) : σ 0 d ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply]
  exact card_le_card (Nat.divisors_subset_of_dvd mp.ne' dv)

private theorem valuation {d m j p : ℕ} (mp : 0 < m) (dv : d∣m) (pr : p.Prime)
    (low : σ 0 m < (j+1)*σ 0 d) :
    m.factorization p < d.factorization p + (d.factorization p+1)*j := by
  have dp:=Nat.pos_of_dvd_of_pos dv mp
  obtain ⟨u,eq⟩:=dv
  have up : 0 < u:=Nat.pos_of_mul_pos_left (eq ▸ mp)
  by_contra! high
  rw [eq,Nat.factorization_mul dp.ne' up.ne',Finsupp.add_apply] at high
  let f:=p^(d.factorization p+1)
  have fu : f^j ∣ u:=by
    unfold f
    rw [←pow_mul]
    exact (pr.pow_dvd_iff_le_factorization up.ne').mpr (by omega)
  have cost:=copies dp (pow_pos pr.pos _) (Nat.pow_succ_factorization_not_dvd dp.ne' pr) j
  exact low.not_ge (cost.trans (mono mp (eq.symm ▸ Nat.mul_dvd_mul_left d fu)))

private theorem smooth {d m j : ℕ} (mp : 0 < m) (dv : d∣m)
    (low : σ 0 m < (j+1)*σ 0 d) (supported : ∀ p : ℕ,p.Prime → p∣m → p∣d) :
    m ∣ d^(2*j) := by
  have dp:=Nat.pos_of_dvd_of_pos dv mp
  apply (Nat.factorization_prime_le_iff_dvd mp.ne' (pow_pos dp _).ne').mp
  intro p pr
  by_cases pm : p∣m
  · have ep:=pr.factorization_pos_of_dvd dp.ne' (supported p pr pm)
    have limit:=valuation mp dv pr low
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have hj : 0 < j:=by by_contra! h;have:=mono mp dv;rw [show j=0 by omega] at low;omega
    obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hj
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le ep
    rw [hu,hv] at limit ⊢
    nlinarith [Nat.zero_le (u*v)]
  · simp [Nat.factorization_eq_zero_of_not_dvd pm]

-- Exclude a square times a factor supported on the small primes.
private theorem peel {d : ℕ} (dp : 0 < d) : ∃ a z : ℕ,Squarefree a ∧ a∣d ∧ d=a*z^2 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases sf:Squarefree d
    · exact ⟨d,1,sf,dvd_refl _,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨p,pr,m,form⟩:=sf
    have mp : 0 < m:=Nat.pos_of_mul_pos_left (form ▸ dp)
    have gt : 1 < p*p:=by nlinarith [pr.two_le]
    have less : m < d:=by rw [form];simpa using Nat.mul_lt_mul_of_pos_right gt mp
    obtain ⟨a,z,sq,dv,id⟩:=ih m less mp
    exact ⟨a,z*p,sq,dv.trans ⟨p*p,form.trans (Nat.mul_comm ..)⟩,by rw [form,id];ring⟩

private def mods : List ℕ := [16,9,5,7,11,13]
private def deny (k a : ℕ) := mods.any (fun r=>decide (0 < r ∧ r∣720720) &&
  (List.range r).all (fun b=>decide ((a*b^2+k)%r≠0)))

set_option maxRecDepth 8192 in
private theorem table : slots.all (fun k=>(List.range 121).all (fun a=>
    !decide (a∣h k) || deny k a))=true := by decide +kernel

private theorem local_obstruction {n k a : ℕ} (lat : 720720∣n) (kn : k < n) (km : k∈slots)
    (dv : a∣h k) (z : ℕ) : n-k≠a*z^2 := by
  obtain ⟨_,_,hp,hl,_⟩:=slotFacts km
  have bound:=(Nat.le_of_dvd hp dv).trans hl
  have d:=List.all_eq_true.mp (List.all_eq_true.mp table _ km) a (List.mem_range.mpr (by omega))
  rw [decide_eq_true dv,Bool.not_true,Bool.false_or] at d
  obtain ⟨r,_,ok⟩:=List.any_eq_true.mp d
  obtain ⟨one,all⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨rp,rm⟩:=of_decide_eq_true one
  intro eq
  have form : a*z^2+k=n:=by omega
  have he : a*(z%r)^2+k ≡ n [MOD r]:=form ▸ (((Nat.mod_modEq z r).pow 2).mul_left a).add_right k
  have zero:=Eq.trans (show (a*(z%r)^2+k)%r=n%r from he) (Nat.mod_eq_zero_of_dvd (rm.trans lat))
  exact (of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt z rp)))) zero

private theorem obstruction {n k d j : ℕ} (lat : 720720∣n) (kn : k < n) (km : k∈slots)
    (jp : 0 < j) (dv : d∣(h k)^j) (z : ℕ) : n-k≠d*z^2 := by
  have hp:=(slotFacts km).2.2.1
  obtain ⟨a,b,sq,ad,eq⟩:=peel (Nat.pos_of_dvd_of_pos dv (pow_pos hp _))
  intro same
  apply local_obstruction lat kn km ((sq.dvd_pow_iff_dvd jp.ne').mp (ad.trans dv)) (b*z)
  rw [same,eq];ring

private def a (n k : ℕ) := (n-k).gcd ((h k)^6)
private def u (n k : ℕ) := (n-k)/a n k

private theorem factor (n k : ℕ) : a n k*u n k=n-k := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
private theorem apart {n k : ℕ} (lat : 720720∣n) (kn : k < n) (km : k∈slots) (z : ℕ) : u n k ≠ z^2 := by
  intro eq
  exact obstruction lat kn km (by decide : 0 < 6) (Nat.gcd_dvd_right (n-k) _) z
    ((factor n k).symm.trans (congrArg (fun y=>a n k*y) eq))

private theorem common {n k : ℕ} (lat : 720720∣n) : h k ∣ a n k :=
  Nat.dvd_gcd (Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans lat) (Nat.gcd_dvd_left ..))
    (dvd_pow_self _ (by decide))

private theorem maximal {n k d : ℕ} (lat : 720720∣n) (kn : k < n) (km : k∈slots)
    (ok : σ 0 (n-k) ≤ k+2) (hd : h k∣d) (dm : d∣n-k) (d7 : d∣(h k)^7) : d∣a n k := by
  obtain ⟨_,_,hp,_,_,_,upper⟩:=slotFacts km
  have mp:=Nat.sub_pos_of_lt kn
  have dp:=Nat.pos_of_dvd_of_pos dm mp
  have far : ¬n-k∣(h k)^14:=by
    intro dv
    exact obstruction lat kn km (by decide : 0 < 14) dv 1 (by simp)
  have expense : 2*σ 0 d ≤ σ 0 (n-k):=by
    obtain ⟨v,eq⟩:=dm
    have vp:=Nat.pos_of_mul_pos_left (eq ▸ mp : 0 < d*v)
    have nd : ¬v∣d:=by
      intro vd
      apply far
      rw [eq,show (h k)^14=(h k)^7*(h k)^7 by ring]
      exact Nat.mul_dvd_mul d7 (vd.trans d7)
    rw [eq]
    simpa using copies dp vp nd 1
  have low : σ 0 d < (3+1)*σ 0 (h k):=by omega
  apply Nat.dvd_gcd dm
  exact smooth (j:=3) dp hd low (fun p pr pd=>pr.dvd_of_dvd_pow (pd.trans d7))

private theorem coprime {n k : ℕ} (lat : 720720∣n) (kn : k < n) (km : k∈slots)
    (ok : σ 0 (n-k) ≤ k+2) : (u n k).Coprime 720720 := by
  apply Nat.coprime_of_dvd
  intro p pr pu pm
  have pn : p∣n-k:=(dvd_mul_of_dvd_right pu (a n k)).trans (dvd_of_eq (factor n k))
  have pk:=Nat.dvd_sub (pm.trans lat) pn
  rw [show n-(n-k)=k by omega] at pk
  have ph : p∣h k:=Nat.dvd_gcd pk pm
  have dm : a n k*p∣n-k:=by rw [←factor n k];exact Nat.mul_dvd_mul_left _ pu
  have d7 : a n k*p∣(h k)^7:=by
    rw [pow_succ]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) ph
  have dv:=maximal lat kn km ok ((common lat).trans (dvd_mul_right ..)) dm d7
  have ap : 0 < a n k:=Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt kn)
  have ub:=Nat.le_of_dvd ap dv
  have lo:=Nat.mul_le_mul_left (a n k) pr.two_le
  omega

private theorem product {n k : ℕ} (cop : (u n k).Coprime 720720) :
    σ 0 (n-k)=σ 0 (a n k)*σ 0 (u n k) := by
  have cp : (a n k).Coprime (u n k):=
    (((cop.coprime_dvd_right (Nat.gcd_dvd_right k 720720)).pow_right 6).coprime_dvd_right
      (Nat.gcd_dvd_right (n-k) _)).symm
  exact (congrArg (σ 0) (factor n k).symm).trans
    (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cp)

-- Classify nonsquares with at most seven divisors.
private theorem tau_prime {p : ℕ} (pp : p.Prime) : σ 0 p=2 := by
  simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) pp

private theorem prime_floor {x : ℕ} (big : 1 < x) :
    2 ≤ σ 0 x ∧ (σ 0 x ≤ 2 → x.Prime) := by
  obtain ⟨p,pp,dv⟩:=Nat.exists_prime_and_dvd (show x≠1 by omega)
  have sub:=Nat.divisors_subset_of_dvd (show x≠0 by omega) dv
  have two:=tau_prime pp
  simp only [ArithmeticFunction.sigma_zero_apply] at two ⊢
  refine ⟨two ▸ card_le_card sub,fun small=>?_⟩
  have eq:=Finset.eq_of_subset_of_card_le sub (two.symm ▸ small)
  exact Nat.divisors_injective eq ▸ pp

private theorem five_shapes {x : ℕ} (big : 1 < x) (small : σ 0 x ≤ 5) :
    (∃p e : ℕ,p.Prime ∧ 0 < e ∧ e ≤ 4 ∧ x=p^e ∧ σ 0 x=e+1) ∨
    (∃p q : ℕ,p.Prime ∧ q.Prime ∧ p≠q ∧ x=p*q ∧ σ 0 x=4) := by
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (show x≠1 by omega)
  let e:=x.factorization p
  let u:=ordCompl[p] x
  have xp : x≠0 := by omega
  have eq : p^e*u=x := Nat.ordProj_mul_ordCompl_eq_self x p
  have ep : 0 < e := pp.factorization_pos_of_dvd xp pd
  have up : 0 < u := Nat.ordCompl_pos p xp
  have cop : p.Coprime u := Nat.coprime_ordCompl pp xp
  have cost : σ 0 x=(e+1)*σ 0 u := by
    rw [←eq,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left e),
      ArithmeticFunction.sigma_zero_apply_prime_pow pp]
  by_cases one : u=1
  · rw [one,mul_one] at eq
    have v : σ 0 x=e+1 := by simpa [one] using cost
    exact Or.inl ⟨p,e,pp,ep,by omega,eq.symm,v⟩
  · obtain ⟨lo,isprime⟩:=prime_floor (show 1 < u by omega)
    have z:=Nat.mul_le_mul_left (e+1) lo
    have e1 : e=1 := by omega
    rw [e1,pow_one] at eq
    rw [e1] at cost
    have pr:=isprime (by omega)
    have ne : p≠u := fun h=>pp.coprime_iff_not_dvd.mp cop (h ▸ dvd_refl p)
    refine Or.inr ⟨p,u,pp,pr,ne,eq.symm,?_⟩
    rw [cost,tau_prime pr]

private def Shape (u c : ℕ) :=
  (∃p e : ℕ,p.Prime ∧ e∈([1,3,5]:List ℕ) ∧ u=p^e ∧ c=e+1) ∨
  (∃p q a b : ℕ,p.Prime ∧ q.Prime ∧ p≠q ∧ (a,b)∈([(1,1),(2,1),(1,2)]:List (ℕ×ℕ)) ∧
    u=p^a*q^b ∧ c=(a+1)*(b+1))

private theorem shape_cost {u c : ℕ} (good : Shape u c) : σ 0 u=c := by
  rcases good with ⟨p,e,pr,_,rfl,rfl⟩|⟨p,q,a,b,pp,qp,ne,_,rfl,rfl⟩
  · exact ArithmeticFunction.sigma_zero_apply_prime_pow pr
  · have co:=pp.coprime_iff_not_dvd.mpr (fun d=>ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp d))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((co.pow_left a).pow_right b),
      ArithmeticFunction.sigma_zero_apply_prime_pow pp,ArithmeticFunction.sigma_zero_apply_prime_pow qp]

private theorem possible_cost {u c : ℕ} (good : Shape u c) : c=2 ∨ c=4 ∨ c=6 := by
  rcases good with ⟨p,e,_,em,_,rfl⟩|⟨p,q,a,b,_,_,_,em,_,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at em;omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at em
    rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

private theorem at_least_two {a : ℕ} (big : 1 < a) : 2 ≤ σ 0 a := by
  obtain ⟨p,pr,dv⟩:=Nat.exists_prime_and_dvd (by omega : a≠1)
  have h:=card_le_card (Nat.divisors_subset_of_dvd (by omega : a≠0) dv)
  rw [←ArithmeticFunction.sigma_zero_apply,←ArithmeticFunction.sigma_zero_apply,
    show σ 0 p=2 by simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) pr] at h
  exact h

set_option maxHeartbeats 1500000 in
private theorem shape_exists {u : ℕ} (up : 1 < u) (ns : ∀z : ℕ,u≠z^2) (cap : σ 0 u ≤ 7) :
    ∃c,Shape u c := by
  obtain ⟨p,pr,pd⟩:=Nat.exists_prime_and_dvd (by omega : u≠1)
  let e:=u.factorization p;let v:=ordCompl[p] u
  have eq : p^e*v=u := Nat.ordProj_mul_ordCompl_eq_self u p
  have ep : 0 < e := pr.factorization_pos_of_dvd (by omega) pd
  have vp : 0 < v := Nat.ordCompl_pos p (by omega)
  have cp : p.Coprime v := Nat.coprime_ordCompl pr (by omega)
  have cost : σ 0 u=(e+1)*σ 0 v := by
    rw [←eq,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left e),
        ArithmeticFunction.sigma_zero_apply_prime_pow pr]
  by_cases one : v=1
  · rw [one,Nat.mul_one] at eq
    have lim : e+1 ≤ 7 := by simpa [cost,one] using cap
    have odd : ¬Even e := by
      rintro ⟨j,ej⟩;apply ns (p^j);rw [←eq,ej,pow_add,pow_two]
    have eo:=Nat.not_even_iff_odd.mp odd
    obtain ⟨j,je⟩:=eo
    exact ⟨e+1,Or.inl ⟨p,e,pr,by simp only [List.mem_cons,List.not_mem_nil,or_false];omega,eq.symm,rfl⟩⟩
  · have big : 1 < v := by omega
    have low:=at_least_two big
    have cd:=cap;rw [cost] at cd
    have a:=Nat.mul_le_mul_left (e+1) low
    have b:=Nat.mul_le_mul_right (σ 0 v) (show 2 ≤ e+1 by omega)
    have e2 : e ≤ 2 := by omega
    have c3 : σ 0 v ≤ 3 := by omega
    rcases five_shapes big (by omega : σ 0 v ≤ 5) with h|h
    · obtain ⟨q,f,qp,fp,_,qv,vc⟩:=h
      have d : q∣v := qv ▸ dvd_pow_self _ fp.ne'
      have ne : p≠q := fun z=>pr.coprime_iff_not_dvd.mp cp (z ▸ d)
      rw [vc] at cd c3
      have fe : f ≤ 2 := by omega
      have valid : (e,f)∈([(1,1),(2,1),(1,2)]:List (ℕ×ℕ)) := by
        interval_cases e <;> interval_cases f <;> simp_all
      exact ⟨(e+1)*(f+1),Or.inr ⟨p,q,e,f,pr,qp,ne,valid,by simpa [qv] using eq.symm,rfl⟩⟩
    · obtain ⟨_,_,_,_,_,_,v4⟩:=h;omega

private def Rule (n k : ℕ) := (u n k).Coprime 720720 ∧
  ∃ c : ℕ,Shape (u n k) c ∧ σ 0 (a n k)*c ≤ k+2

set_option maxHeartbeats 1500000 in
private theorem exact_test {n k : ℕ} (lat : 720720∣n) (kn : k < n) (km : k∈slots) :
    σ 0 (n-k) ≤ k+2 ↔ Rule n k := by
  constructor
  · intro ok
    have co:=coprime lat kn km ok
    rw [product co] at ok
    have big : 1 < u n k:=by
      by_contra! sm
      have zero:=apart lat kn km 0
      have one:=apart lat kn km 1
      norm_num at zero one
      omega
    have cap : σ 0 (u n k) ≤ 7:=by
      by_contra! large
      have ap : 0 < a n k:=Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt kn)
      have le:=mono ap (common lat)
      have lower:=Nat.mul_le_mul le large
      have hi:=(slotFacts km).2.2.2.2.2.2
      nlinarith
    obtain ⟨c,shape⟩:=shape_exists big (apart lat kn km) cap
    exact ⟨co,c,shape,by rwa [←shape_cost shape]⟩
  · rintro ⟨co,c,shape,bound⟩
    rwa [product co,shape_cost shape]
end Residual647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R2_H3_R3.H1 := by
  intro n k lat kn km
  exact Residual647.exact_test lat kn km
