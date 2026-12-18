import OMAReductions.R_Erdos647_erdos_647_R2_H3_R1_H2_R2
import Mathlib

/- Coprimality from the fourteen prime values, with exact removal of
the part supported on the primes they exclude. The sixth-power bound
is @KoaOkano's sharpCoprime in the parent reduction, building on
@sbassibot's unrestricted bound. -/
namespace OffsetList647
open ArithmeticFunction.sigma Finset

private def J : Finset ℕ := {1,2,3,4,5,6,8,9,10,12,16,18,20,24}
private def Front (t : ℕ) := ∀ j ∈ J, Nat.Prime ((720720 / j) * t - 1)

private theorem small : (List.range 21).all (fun t => decide (t=0) ||
    [9,10,16,18,20].any (fun j => decide (j ∈ J) && [2,3,5,17].any
      (fun p => decide (1 < p ∧ p < (720720/j)*t-1 ∧ p ∣ (720720/j)*t-1)))) = true := by
  decide +kernel

private theorem large {t k : ℕ} (tp : 0 < t) (front : Front t)
    (raw : (k+3)^8 ≤ 45197^8 * (720720*t-k)) : 24*k+24 < 720720*t := by
  have hi : 21 ≤ t := by
    by_contra! low
    have h := List.all_eq_true.mp small t (List.mem_range.mpr low)
    rw [decide_eq_false tp.ne',Bool.false_or] at h
    obtain ⟨j,_,q⟩ := List.any_eq_true.mp h
    obtain ⟨mem,ex⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨p,_,h⟩ := List.any_eq_true.mp ex
    obtain ⟨one,lt,dv⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime (front j (of_decide_eq_true mem))).mp dv with eq|eq <;> omega
  by_contra! low
  have base : 500000 ≤ k+3 := by omega
  have bound : 45197^8 * 25 < (500000:ℕ)^7 := by decide +kernel
  have lt := bound.trans_le (Nat.pow_le_pow_left base 7)
  have strict := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < k+3)
  rw [mul_assoc,←pow_succ] at strict
  exact strict.not_ge (raw.trans (Nat.mul_le_mul_left _ (by omega)))

private theorem cancel {r p m : ℕ} (d : r ∣ m) (q : p ∣ m/r) : p*r ∣ m := by
  have c := Nat.mul_dvd_mul_right q r
  rwa [Nat.div_mul_cancel d] at c

private theorem impossible {p r : ℕ} (hp : p.Prime) (rp : 0 < r) (d : p*r ∣ r) : False := by
  have le := Nat.le_of_dvd rp d
  have lo := Nat.mul_le_mul_right r hp.two_le
  omega

private theorem exclude {t k : ℕ} (front : Front t) (kl : 24 < k)
    (high : 24*k+24 < 720720*t) :
    let g := k.gcd 720720
    ( (720720*t-k)/g ).Coprime ((720720/g) * ∏ j ∈ J, ((k-j)/(k.gcd j))) := by
  let g := k.gcd 720720
  have gm : g ∣ 720720 := Nat.gcd_dvd_right ..
  have gn : g ∣ 720720*t-k := Nat.dvd_sub (gm.trans (dvd_mul_right ..)) (Nat.gcd_dvd_left ..)
  have lift (a : ℕ) (ag : a ∣ g) {p : ℕ} (dv : p ∣ (720720*t-k)/g) :
      p*a ∣ 720720*t-k := (Nat.mul_dvd_mul_left _ ag).trans (cancel gn dv)
  refine Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_of_dvd ?_, Nat.Coprime.prod_right ?_⟩
  · intro p hp dv pm
    have d := cancel gm pm
    have dk := Nat.dvd_sub (d.trans (dvd_mul_right 720720 t)) (cancel gn dv)
    rw [show 720720*t-(720720*t-k)=k by omega] at dk
    exact impossible hp (Nat.gcd_pos_of_pos_left _ (by omega : 0 < k)) (Nat.dvd_gcd dk d)
  intro j jm
  have tab : ∀ j ∈ J, 0 < j ∧ j ≤ 24 ∧ j ∣ 720720 := by decide
  obtain ⟨jp,jl,jd⟩ := tab j jm
  let q := (720720/j)*t-1
  have pr : q.Prime := front j jm
  have form : j*q = 720720*t-j := by
    unfold q
    rw [Nat.mul_sub_left_distrib,←mul_assoc,Nat.mul_div_cancel' jd,mul_one]
  have big : k < q := by
    by_contra! le
    have h := Nat.mul_le_mul jl le
    omega
  apply Nat.coprime_of_dvd
  intro p hp dv pm
  let r := k.gcd j
  have rg : r ∣ g := Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans jd)
  have part : r ∣ k-j := Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have a := cancel part pm
  have b := dvd_add (lift r rg dv) a
  rw [show 720720*t-k+(k-j)=720720*t-j by omega, ←form] at b
  have cop : (p*r).Coprime q := by
    apply (Nat.coprime_comm).mpr
    apply pr.coprime_iff_not_dvd.mpr
    intro h
    have le := Nat.le_of_dvd (by omega : 0<k-j) (h.trans a)
    omega
  have dj : p*r ∣ j := cop.dvd_mul_right.mp b
  have dk := dvd_add a dj
  rw [Nat.sub_add_cancel (by omega : j≤k)] at dk
  exact impossible hp (Nat.gcd_pos_of_pos_right _ jp) (Nat.dvd_gcd dk dj)

private theorem bounded {p : ℕ} (pr : p.Prime) : ¬ p^8 ∣ 720720 := by
  intro dv
  have small : p < 6 := by
    by_contra! lo
    have h := Nat.pow_le_pow_left lo 8
    have b := Nat.le_of_dvd (by decide : 0<720720) dv
    omega
  have := pr.two_le
  interval_cases p <;> revert dv <;> decide

private theorem remove {g E : ℕ} (gp : 0 < g) (gm : g ∣ 720720) :
    (g / g.gcd (E^8)).Coprime E := by
  let C := g.gcd (E^8)
  have cp : 0 < C := Nat.gcd_pos_of_pos_left _ gp
  have cop : (g/C).Coprime (E^8/C) := Nat.coprime_div_gcd_div_gcd cp
  apply Nat.coprime_of_dvd
  intro p hp pq pe
  have right := (cop.coprime_dvd_left pq).pow_left 8
  have dv : p^8 ∣ E^8/C*C := by
    rw [Nat.div_mul_cancel (show C ∣ E^8 from Nat.gcd_dvd_right ..)]
    exact pow_dvd_pow_of_dvd pe _
  exact bounded hp ((right.dvd_mul_left.mp dv).trans ((Nat.gcd_dvd_left ..).trans gm))

private theorem price (W : ℕ) (hw : W = 780296143507862696557498656000) {m g E k : ℕ} (gp : 0 < g) (gm : g ∣ 720720) (dv : g ∣ m)
    (cop : (m/g).Coprime E) (bad : k+2 < σ 0 m) :
    let C := g.gcd (E^8)
    let D := W.gcd (E^8)
    (((k+2)/σ 0 C + 1) * σ 0 D)^6 * W * C ≤ (σ 0 W)^6 * (m*D) := by
  let C := g.gcd (E^8)
  let D := W.gcd (E^8)
  let u := (g/C)*(m/g)
  have fac : C*u=m := by
    unfold u
    rw [←mul_assoc,Nat.mul_div_cancel' (show C ∣ g from Nat.gcd_dvd_left ..),Nat.mul_div_cancel' dv]
  have ue : u.Coprime (E^8) :=
    (Nat.coprime_mul_iff_left.mpr ⟨remove gp gm,cop⟩).pow_right _
  have cu : C.Coprime u := (ue.coprime_dvd_right (Nat.gcd_dvd_right ..)).symm
  have ud : u.Coprime D := ue.coprime_dvd_right (Nat.gcd_dvd_right ..)
  rw [←fac,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cu] at bad
  have cp : 0 < C := Nat.gcd_pos_of_pos_left _ gp
  have pos : 0 < σ 0 C := by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr cp.ne'⟩
  have lo : (k+2)/σ 0 C + 1 ≤ σ 0 u :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [mul_comm])
  have peak := OMA.R_Erdos647_erdos_647_R2_H3_R1.sharpCoprime 1 W (u*D)
    ((one_mul W).trans hw) (Nat.coprime_one_left _) (Nat.coprime_one_left _)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ud] at peak
  have a := Nat.mul_le_mul_right W (Nat.pow_le_pow_left (Nat.mul_le_mul_right (σ 0 D) lo) 6)
  have h := Nat.mul_le_mul_right C (a.trans peak)
  rw [mul_assoc ((σ 0 W)^6),mul_comm (u*D),←mul_assoc C u D,fac] at h
  exact h
end OffsetList647

set_option maxRecDepth 4096 in
open OffsetList647 in
theorem OMA.solution : OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R2.H1 := by
  intro t tp front k kl _ raw bad
  have dv : k.gcd 720720 ∣ 720720*t-k :=
    Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans (dvd_mul_right ..)) (Nat.gcd_dvd_left ..)
  let g := k.gcd 720720
  let E := (720720/g) * ∏ j ∈ ({1,2,3,4,5,6,8,9,10,12,16,18,20,24} : Finset ℕ), ((k-j)/(k.gcd j))
  have fr : Front t := front
  have co : ((720720*t-k)/g).Coprime E := exclude (t:=t) (k:=k) fr kl (large tp fr raw)
  have result := price 780296143507862696557498656000 rfl (m:=720720*t-k) (g:=g) (E:=E) (k:=k)
    (Nat.gcd_pos_of_pos_left 720720 (by omega : 0<k)) (Nat.gcd_dvd_right ..) dv co bad
  dsimp only [E,g] at result
  exact result
