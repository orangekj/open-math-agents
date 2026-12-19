import OMAReductions.R_Erdos647_erdos_647_R1

/- Cover the sixth-power window of @yves-pires by blocks. A block
(a,w,T,t,P) tests shifts a through a+w-1 together. In the table P a
pair (p,es) assigns one unit per entry l of es with p^l dividing the
predecessor. Repetition supplies integer weights. The inequality on
the rows controls the T-th power of the divisor count. For primes
at least 2^T no row is needed. A zero output bit certifies the
comparison. H2 retains the direct test at every flagged position
and allows it at the small offsets where (k+2)^12 is below n. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R6
open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n B D a w T t : ℕ, ∀ P : List (ℕ × List ℕ), n < 2^B → 0 < T →
  a+w ≤ n → n*2^t ≤ (a+D)^T →
  (∀ p : ℕ, p.Prime → p < 2^T → ∃ es : List ℕ, (p,es) ∈ P ∧
    ∀ j : ℕ, j < B → (j+1)^T ≤ p^j * 2^(es.filter (fun l => decide (l≤j))).length) →
  let spread (p b l : ℕ) := Nat.rec (motive := fun _ => ℕ) b
      (fun j z => z ||| (z <<< (p*(1 <<< j)))) l
  let stripe (m w p : ℕ) := if m%p < w then spread p (1 <<< (m%p)) ((w/p).log2+1) else 0
  let inc (z : ℕ) (xs : List ℕ) := List.rec (motive := fun _ : List ℕ => ℕ → List ℕ)
      (fun z => [z]) (fun a rest recval z =>
        if z = 0 then a::rest else (a ^^^ z)::recval (a &&& z) ) xs z
  let cmp (t q : ℕ) (xs : List ℕ) := List.rec (motive := fun _ : List ℕ => ℕ → ℕ → ℕ)
      (fun t q => if t = 0 then q else 0)
      (fun a _ recval t q => recval (t/2) (if t%2 = 0 then a ||| q else a &&& q)) xs t q
  let ps := P.flatMap (fun z => z.2.map (fun e => z.1^e))
  let result := ps.foldr (fun p c => inc (stripe (n-a) w p) c) []
  ∀ i : ℕ, i < w → (cmp t 0 result).testBit i = false → σ 0 (n-(a+i)) ≤ a+i+D

def H2 : Prop :=
  ∃ n B : ℕ, 24 < n ∧ n < 2^B ∧
  ∃ blocks : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × List ℕ)),
  (∀ k : ℕ, 0 < k → k ≤ n → (k+3)^6 ≤ 139^6 * (n-k) →
    ((k+2)^12 < n ∧ σ 0 (n-k) ≤ k+2) ∨ ∃ z ∈ blocks, z.1 ≤ k ∧ k < z.1 + z.2.1) ∧
  ∀ z ∈ blocks,
  let a := z.1
  let w := z.2.1
  let T := z.2.2.1
  let t := z.2.2.2.1
  let P := z.2.2.2.2
  0 < T ∧ a+w ≤ n ∧ n*2^t ≤ (a+2)^T ∧
  (∀ p : ℕ, p.Prime → p < 2^T → ∃ es : List ℕ, (p,es) ∈ P ∧
    ∀ j : ℕ, j < B → (j+1)^T ≤ p^j * 2^(es.filter (fun l => decide (l≤j))).length) ∧
  let spread (p b l : ℕ) := Nat.rec (motive := fun _ => ℕ) b
      (fun j z => z ||| (z <<< (p*(1 <<< j)))) l
  let stripe (m w p : ℕ) := if m%p < w then spread p (1 <<< (m%p)) ((w/p).log2+1) else 0
  let inc (z : ℕ) (xs : List ℕ) := List.rec (motive := fun _ : List ℕ => ℕ → List ℕ)
      (fun z => [z]) (fun a rest recval z =>
        if z = 0 then a::rest else (a ^^^ z)::recval (a &&& z) ) xs z
  let cmp (t q : ℕ) (xs : List ℕ) := List.rec (motive := fun _ : List ℕ => ℕ → ℕ → ℕ)
      (fun t q => if t = 0 then q else 0)
      (fun a _ recval t q => recval (t/2) (if t%2 = 0 then a ||| q else a &&& q)) xs t q
  let ps := P.flatMap (fun z => z.2.map (fun e => z.1^e))
  let result := ps.foldr (fun p c => inc (stripe (n-a) w p) c) []
  ∀ i : ℕ, i < w → (cmp t 0 result).testBit i = true → σ 0 (n-(a+i)) ≤ a+i+2

private theorem both {b : Bool} {Q : Prop} (off : b = false → Q) (on : b = true → Q) : Q := by
  cases b
  · exact off rfl
  · exact on rfl

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1.H2 := by
  rintro sound ⟨n,B,large,size,blocks,covered,right⟩
  refine ⟨n,large,?_⟩
  intro k kp kn cut
  rcases covered k kp kn cut with early | ⟨⟨a,w,T,t,P⟩,mem,lo,hi⟩
  · exact early.2
  change a ≤ k at lo
  change k < a+w at hi
  obtain ⟨tp,last,cap,rows,pay⟩ := right _ mem
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have iw : i < w := by omega
  exact both (sound n B 2 a w T t P size tp last cap rows i iw) (pay i iw)
end OMA.R_Erdos647_erdos_647_R1_H2_R6
