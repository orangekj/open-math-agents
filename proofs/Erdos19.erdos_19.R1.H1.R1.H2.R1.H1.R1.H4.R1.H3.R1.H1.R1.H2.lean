import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, a point of `b` on at least three 3-point lines and a 3-point line missing `b`, has a proper colouring of its intersecting lines with 12
colours.

Here s is the largest number of 3-point lines through one point of `b`, t the number of points of
`b` on at least two 3-point lines, u the number on at least one.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. New here (`E19C`, as in the accepted steps of reduction
Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1, with the point-count bound generalised to a threshold r): class-restricted catalogs. A class is cut out by a part closed under subfamilies,
checked on every candidate (`E19C.okD`), and a part closed under adding lines, reached by witness
lines added first (`E19C.pre_chain`, or `E19C.ph_chain` with witness states kept up to relabeling).
Here: witness lines: three 3-point lines through one point of `b`, then one missing `b`. Each catalog row is checked by the
kernel (`decide +kernel`); the covering hypothesis is not used.
-/

-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)


open Finset

namespace E19Catalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

/-- Following one transition per large support reaches a relabeling of the entire family. -/
theorem reaches_large_family {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n)))
    (large : ∀ B ∈ J, 3 ≤ B.card)
    (linear : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = J.image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := initial
    exact ⟨i, Equiv.refl _, by simpa using hi⟩
  | @insert B J hBJ ih =>
    have sub : J ⊆ insert B J := Finset.subset_insert _ _
    obtain ⟨i,e,hi⟩ := ih (fun U hU => large U (sub hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      exact linear B (Finset.mem_insert_self ..) V (sub hV) (fun h => hBJ (h ▸ hV))
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- Certified coverage and proper colorings of the catalog states imply a proper coloring
of all intersecting supports in every linear family of supports of size at least two. -/
theorem color_of_catalog {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := H.filter (fun A => 3 ≤ A.card)
  obtain ⟨i,e,hi⟩ := reaches_large_family states initial step J
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun A hA B hB => linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog

open Finset
namespace E19Mask

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]

theorem power_of_two_iff {n : ℕ} (A : Finset (Fin n)) :
    (encode A).isPowerOfTwo ↔ A.card = 1 := by
  constructor
  · rintro ⟨k,hk⟩
    rw [← count_encode,hk,count,Nat.bitIndices_two_pow]
    rfl
  · intro h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact ⟨i.val,by simp [encode]⟩

theorem two_le_iff {n : ℕ} (A : Finset (Fin n)) :
    2 ≤ A.card ↔ (encode A &&& (encode A - 1)) ≠ 0 := by
  by_cases hz : encode A = 0
  · have he := (encode_eq_zero A).mp hz
    simp [he,encode]
  · rw [ne_eq,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz,power_of_two_iff]
    have ha : A.card ≠ 0 := fun h => hz ((encode_eq_zero A).mpr (card_eq_zero.mp h))
    omega

theorem two_le_inter_iff {n : ℕ} (A B : Finset (Fin n)) :
    2 ≤ (A ∩ B).card ↔
      ((encode A &&& encode B) &&& ((encode A &&& encode B) - 1)) ≠ 0 := by
  rw [two_le_iff,encode_inter]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

theorem equiv_of_range_image {n : ℕ} (pos : ℕ → ℕ)
    (h : (range n).image pos = range n) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos i.val = (e i).val := by
  have bound (i : Fin n) : pos i.val < n := mem_range.mp
    (h ▸ mem_image_of_mem pos (mem_range.mpr i.isLt) : pos i.val ∈ range n)
  let f (i : Fin n) : Fin n := ⟨pos i.val,bound i⟩
  have surj : Function.Surjective f := by
    intro j
    have hj : j.val ∈ (range n).image pos := h.symm ▸ mem_range.mpr j.isLt
    obtain ⟨i,hi,eq⟩ := mem_image.mp hj
    exact ⟨⟨i,mem_range.mp hi⟩,Fin.ext eq⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,fun _ => rfl⟩

end E19Mask

open Finset
namespace E19Mask

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k+1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨i,hi,h1,h2⟩|hk)
        · exact ⟨i,by omega,h1,h2⟩
        · exact ⟨k,by omega,h,hk⟩
      · rintro ⟨i,hi,h1,h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact Or.inl ⟨i,hi,h1,h2⟩
        · exact Or.inr h2
    · rw [if_neg h,ih]
      constructor
      · rintro ⟨i,hi,h1,h2⟩
        exact ⟨i,by omega,h1,h2⟩
      · rintro ⟨i,hi,h1,h2⟩
        have ne : i ≠ k := fun eq => h (eq ▸ h1)
        exact ⟨i,by omega,h1,h2⟩

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have bits (A : Finset (Fin n)) :
      (A.fold (fun a b : ℕ => a ||| b) 0 (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
      simp
  rw [testFast,permute,bits]
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  · rintro ⟨i,hi,h2⟩
    exact ⟨i.val,i.isLt,(mem_filter.mp hi).2,h2⟩

def clear (m : ℕ) : ℕ := m &&& (m-1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega

theorem clear_twice_test (m : ℕ) : (clear (clear m) != 0) = decide (3 ≤ count m) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,decide_eq_true_eq,ne_eq,← count_zero_iff,count_clear,count_clear]
  omega

end E19Mask

namespace E19Cert

structure Row where
  blocks : List Nat
  groups : List (List Nat)
  extensions : List (Nat × Nat × Nat)
deriving Inhabited

def state (n : ℕ) (row : Row) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (E19Mask.decode n)

def bounded (n : ℕ) (row : Row) : Bool := row.blocks.all (· < 2^n)

def pos (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19Mask.count (b &&& u) ≤ 1)

def candidates (n : ℕ) (row : Row) : List Nat :=
  (List.range (2^n)).filter (fun b => 3 ≤ E19Mask.count b && fits row.blocks b)

def entryOK (n : ℕ) (rows : Array Row) (row : Row) (t : Nat × Nat × Nat) : Bool :=
  let (b,j,w) := t
  match rows[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permute n (pos w))
    permOK n w && mapped.all dst.blocks.contains && dst.blocks.all mapped.contains

def transitionsOK (n : ℕ) (rows : Array Row) (row : Row) : Bool :=
  row.extensions.map Prod.fst == candidates n row && row.extensions.all (entryOK n rows row)

end E19Cert

open Finset

namespace E19Cert

def colorOK (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits row.blocks pair) || assigned pair)

theorem row_colored {n : ℕ} (hn : 0 < n) (row : Row) (hb : bounded n row = true)
    (hc : colorOK n row = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19Catalog.eligible (state n row) A →
      E19Catalog.eligible (state n row) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,blocks⟩,pairs⟩ := hc
  have bound : ∀ u ∈ row.blocks, u < 2^n := by
    simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : E19Catalog.eligible (state n row) A) :
      ∃ g ∈ row.groups, E19Mask.encode A ∈ g := by
    have casted : (row.groups.any fun g => g.contains (E19Mask.encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [E19Mask.encode_decode (bound u inList)]
        exact blocks u inList
      · obtain ⟨i,j,lt,eq⟩ := (E19Mask.pair_mask_iff A).mp hpair
        have fit : fits row.blocks (E19Mask.encode A) = true := by
          simp only [fits,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : E19Mask.decode n u ∈ state n row :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq,fit] at checked
        simpa using checked
    simpa only [List.any_eq_true,List.contains_iff_mem] using casted
  let atColor (A : Finset (Fin n)) (i : Fin n) :=
    ∃ h : i.val < row.groups.length, E19Mask.encode A ∈ row.groups[i.val]'h
  have colorExists (A) (hA : E19Catalog.eligible (state n row) A) : ∃ i, atColor A i := by
    obtain ⟨g,hg,ha⟩ := covered A hA
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj.trans_le size⟩,hj,eq ▸ ha⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : E19Catalog.eligible (state n row) A then (colorExists A h).choose else ⟨0,hn⟩
  have assigned (A) (h : E19Catalog.eligible (state n row) A) : atColor A (c A) := by
    simpa only [c,dif_pos h] using (colorExists A h).choose_spec
  refine ⟨c,?_⟩
  intro A B a b ne meet eq
  obtain ⟨ha,haMem⟩ := assigned A a
  have bh : atColor B (c A) := eq ▸ assigned B b
  obtain ⟨_,hbMem⟩ := bh
  have pair := clean _ (List.getElem_mem ha) _ haMem _ hbMem
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (E19Mask.encode_injective h)) ((E19Mask.inter_nonzero_iff A B).mpr meet)

end E19Cert

open Finset
namespace E19Cert

private theorem witness_equiv {n w : ℕ} (ok : permOK n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  simp only [permOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  let f (i : Fin n) : Fin n := ⟨pos w i.val,(ok _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : pos w i.val = pos w j.val := congrArg Fin.val he
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).resolve_right (fun h => h eq))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun _ => rfl⟩

private theorem row_step {n : ℕ} (rows : Array Row) (i : Fin rows.size)
    (hb : bounded n rows[i] = true) (ok : transitionsOK n rows rows[i] = true)
    (B : Finset (Fin n)) (large : 3 ≤ B.card)
    (linear : ∀ U ∈ state n rows[i], (B ∩ U).card ≤ 1) :
    ∃ (j : Fin rows.size) (e : Fin n ≃ Fin n),
      state n rows[j] = (insert B (state n rows[i])).image (Finset.map e.toEmbedding) := by
  classical
  let row := rows[i]
  have boundedB (u) (hu : u ∈ row.blocks) : u < 2^n := by
    exact of_decide_eq_true (List.all_eq_true.mp hb u hu)
  have fitsB : fits row.blocks (E19Mask.encode B) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have member : E19Mask.decode n u ∈ state n row :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have cards := linear _ member
    rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (boundedB u hu)] at cards
    exact decide_eq_true cards
  have cand : E19Mask.encode B ∈ candidates n row := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (E19Mask.encode_lt B),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa only [E19Mask.count_encode] using large),fitsB⟩⟩
  obtain ⟨entries,valid⟩ := Bool.and_eq_true_iff.mp ok
  change (row.extensions.map Prod.fst == candidates n row) = true at entries
  rw [← beq_iff_eq.mp entries] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  change entryOK n rows row (E19Mask.encode B,j,w) = true at check
  dsimp only [entryOK] at check
  split at check
  · contradiction
  · rename_i dst hd
    obtain ⟨hj,hdst⟩ := Array.getElem?_eq_some_iff.mp hd
    let idx : Fin rows.size := ⟨j,hj⟩
    have di : rows[idx] = dst := hdst
    obtain ⟨a,backward⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨pw,forward⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨e,hpos⟩ := witness_equiv pw
    refine ⟨idx,e,?_⟩
    rw [di]
    have decoder (u : ℕ) (hu : u ∈ E19Mask.encode B :: row.blocks) :
        E19Mask.decode n (E19Mask.permute n (pos w) u) = (E19Mask.decode n u).map e.toEmbedding := by
      have hlt : u < 2^n := (List.mem_cons.mp hu).elim
        (fun h => h ▸ E19Mask.encode_lt B) (boundedB u)
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode hlt] at eq
      rw [← eq,E19Mask.decode_encode]
    have seteq : insert B (state n row) =
        (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) := by
      simp [state,E19Mask.decode_encode]
    change state n dst = (insert B (state n row)).image (Finset.map e.toEmbedding)
    rw [seteq]
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      have hm' := List.contains_iff_mem.mp (List.all_eq_true.mp backward m (List.mem_toFinset.mp hm))
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm'
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := List.contains_iff_mem.mp
        (List.all_eq_true.mp forward _ (List.mem_map_of_mem hu'))
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

end E19Cert

namespace E19Cert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

def quickCandidates (n : ℕ) (row : Row) : List ℕ :=
  (List.range (1 <<< n)).filter (fun b =>
    E19Mask.clear (E19Mask.clear b) != 0 && quickFits row.blocks b)

def quickEntry (n : ℕ) (blocks : Array (List ℕ)) (row : Row) (t : ℕ × ℕ × ℕ) : Bool :=
  let (b,j,w) := t
  match blocks[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permuteFast n (pos w))
    permOK n w && mapped.all dst.contains && dst.all mapped.contains

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

def quick (n : ℕ) (blocks : Array (List ℕ)) (row : Row) : Bool :=
  let bound := row.blocks.all (· < (1 <<< n))
  let transitions := row.extensions.map Prod.fst == quickCandidates n row &&
    row.extensions.all (quickEntry n blocks row)
  (bound && transitions) && quickColor n row

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

private theorem quickCandidates_eq (n : ℕ) (row : Row) : quickCandidates n row = candidates n row := by
  simp only [quickCandidates,candidates,Nat.shiftLeft_eq,one_mul,E19Mask.clear_twice_test,quickFits_eq]

private theorem quickEntry_eq (n : ℕ) (rows : Array Row) (row : Row) (t : ℕ × ℕ × ℕ) :
    quickEntry n (rows.map Row.blocks) row t = entryOK n rows row t := by
  rcases t with ⟨b,j,w⟩
  have perm : E19Mask.permuteFast n (pos w) = E19Mask.permute n (pos w) :=
    funext (E19Mask.permuteFast_eq n (pos w))
  simp only [quickEntry,entryOK,Array.getElem?_map]
  cases h : rows[j]? <;> simp only [Option.map_none,Option.map_some,perm]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

theorem quick_eq (n : ℕ) (rows : Array Row) (blocks : Array (List ℕ)) (row : Row)
    (h : blocks = rows.map Row.blocks) :
    quick n blocks row = ((bounded n row && transitionsOK n rows row) && colorOK n row) := by
  subst blocks
  have agree : quickEntry n (rows.map Row.blocks) row = entryOK n rows row :=
    funext (quickEntry_eq n rows row)
  simp only [quick,bounded,transitionsOK,quickCandidates_eq,agree,quickColor_eq,Nat.shiftLeft_eq,one_mul]

end E19Cert

namespace E19Catalog

/-- Adding lines of size `3..M` one at a time to a reached family of at least two lines. -/
theorem reaches_from {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 2 ≤ (states i).card → 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (F0 : Finset (Finset (Fin n))) (h2 : 2 ≤ F0.card)
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have card2 : 2 ≤ (states i).card := by
      rw [hi, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact h2.trans (Finset.card_le_card Finset.subset_union_left)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) card2 sizeB smallB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- From the start transition of a line `b0` and one transition from a one-line state. -/
theorem reaches_two {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (K L1 H1 : ℕ)
    (start : ∀ B : Finset (Fin n), B.card = K → ∃ (j : ι) (e : Fin n ≃ Fin n),
      states j = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding))
    (step1 : ∀ (i : ι) (B : Finset (Fin n)), (states i).card ≤ 1 → L1 ≤ B.card → B.card ≤ H1 →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (b0 b1 : Finset (Fin n)) (h0 : b0.card = K) (l1 : L1 ≤ b1.card) (u1 : b1.card ≤ H1)
    (lin : (b1 ∩ b0).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = ({b0, b1} : Finset _).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨i,e,hi⟩ := start b0 h0
  have card1 : (states i).card ≤ 1 := by
    rw [hi, Finset.image_singleton, Finset.card_singleton]
  have fits : ∀ U ∈ states i, (b1.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    rw [hi, Finset.image_singleton, Finset.mem_singleton] at hU
    rw [hU, ← Finset.map_inter, Finset.card_map]
    exact lin
  obtain ⟨j,g,hj⟩ := step1 i (b1.map e.toEmbedding) card1 (by simpa using l1) (by simpa using u1) fits
  refine ⟨j, e.trans g, ?_⟩
  rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.pair_comm]
  simp only [Function.comp_def, Finset.map_map]
  rfl

/-- A reached relabeling of all large lines, with coloured states, colours the family. -/
theorem color_of_reached {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (reached : ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (H.filter (fun A => 3 ≤ A.card)).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨i,e,hi⟩ := reached
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog


namespace E19Mask

theorem count_mono {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    count a ≤ count b := by
  have ha := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := a))
  have hb := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := b))
  rw [count, count, ← ha, ← hb]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
  exact h j hj

end E19Mask

namespace E19B

open E19Cert

/-- Certificate rows stored in a Braun tree, so that row `k` is found in logarithmic time. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Row → Tree → Tree

def Tree.get : Tree → ℕ → Option Row
  | .leaf, _ => none
  | .node l v r, k =>
    if k == 0 then some v else if k % 2 == 1 then l.get (k / 2) else r.get (k / 2 - 1)

def Tree.all (p : Row → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.all p && p v && r.all p

theorem Tree.all_get {p : Row → Bool} :
    ∀ {T : Tree} {k : ℕ} {r : Row}, T.all p = true → T.get k = some r → p r = true
  | .leaf, _, _, _, h => by simp [Tree.get] at h
  | .node l v r', k, r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.get] at h
    split at h
    · cases h; exact ha.1.2
    · split at h
      · exact Tree.all_get ha.1.1 h
      · exact Tree.all_get ha.2 h

theorem Tree.all_node_of {p : Row → Bool} {l r : Tree} {v : Row} (hl : l.all p = true)
    (hv : p v = true) (hr : r.all p = true) : (Tree.node l v r).all p = true := by
  simp [Tree.all, hl, hv, hr]

/-- All masks below `2^i` (with `cur` on top) whose lines fit the blocks, by pruned search. -/
def gen (blocks : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | i+1, cur =>
    gen blocks i cur ++
      (if quickFits blocks (cur ||| (1 <<< i)) then gen blocks i (cur ||| (1 <<< i)) else [])

def clearN : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => clearN k (E19Mask.clear m)

/-- `lo ≤ |b| ≤ hi` for `1 ≤ lo`, by clearing low bits. -/
def isIn (lo hi b : ℕ) : Bool := clearN (lo-1) b != 0 && clearN hi b == 0

/-- Candidate lines of a row: sizes `L1..H1` from a one-line row, sizes `3..M` otherwise. -/
def cands (n L1 H1 M : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => if blocks.length ≤ 1 then isIn L1 H1 b else isIn 3 M b)

def bits (L : List ℕ) : ℕ := L.foldr (fun m acc => acc ||| (1 <<< m)) 0

def permFull (n w : ℕ) : Bool :=
  E19Mask.permuteFast n (pos w) ((1 <<< n) - 1) == (1 <<< n) - 1

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def rowQ (n L1 H1 M : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == cands n L1 H1 M row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

def startQ (n K : ℕ) (T : Tree) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryQ n T [])

theorem count_clearN (k m : ℕ) : E19Mask.count (clearN k m) = E19Mask.count m - k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [clearN, ih, E19Mask.count_clear]
    omega

theorem clearN_zero (k m : ℕ) : (clearN k m == 0) = decide (E19Mask.count m ≤ k) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem isIn_iff {lo hi b : ℕ} (hlo : 1 ≤ lo) :
    isIn lo hi b = true ↔ lo ≤ E19Mask.count b ∧ E19Mask.count b ≤ hi := by
  rw [isIn, clearN_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem testBit_bits (L : List ℕ) (m : ℕ) : (bits L).testBit m = true ↔ m ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons a L ih =>
    simp only [bits, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

theorem witness_full {n w : ℕ} (ok : permFull n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  have eq : E19Mask.permuteFast n (pos w) (2^n - 1) = 2^n - 1 := by
    simpa [permFull, Nat.shiftLeft_eq] using ok
  have key (j : ℕ) : (∃ i < n, pos w i = j) ↔ j < n := by
    have h := E19Mask.testFast n (pos w) (2^n-1) j
    rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    rw [h]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,by rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi,he⟩
    · rintro ⟨i,hi,_,he⟩
      exact ⟨i,hi,he⟩
  have bound (i : Fin n) : pos w i.val < n := (key _).mp ⟨i, i.isLt, rfl⟩
  let f (i : Fin n) : Fin n := ⟨pos w i.val, bound i⟩
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,he⟩ := (key j.val).mpr j.isLt
    exact ⟨⟨i,hi⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩, fun _ => rfl⟩

theorem quickFits_mono {blocks : List ℕ} {a b : ℕ} (hb : quickFits blocks b = true)
    (h : ∀ j, a.testBit j = true → b.testBit j = true) : quickFits blocks a = true := by
  rw [quickFits_eq] at hb ⊢
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  intro u hu
  refine le_trans (E19Mask.count_mono ?_) (hb u hu)
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj ⊢
  exact ⟨h j hj.1, hj.2⟩

theorem mem_gen (blocks : List ℕ) (i : ℕ) : ∀ (cur m : ℕ), (∀ j < i, cur.testBit j = false) →
    m < 2^i → quickFits blocks (cur ||| m) = true → cur ||| m ∈ gen blocks i cur := by
  induction i with
  | zero =>
    intro cur m _ hm _
    have : m = 0 := by simpa using hm
    subst this
    simp [gen]
  | succ i ih =>
    intro cur m hc hm hf
    have hr : m % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have high (j : ℕ) (hj : i < j) : m.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj))
    simp only [gen, List.mem_append]
    by_cases hbit : m.testBit i = true
    · right
      have eq : cur ||| m = (cur ||| 1 <<< i) ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h, h.ne']
        · simp [hbit]
        · simp [Nat.lt_asymm h, h.ne, high j h]
      have hf' : quickFits blocks (cur ||| 1 <<< i) = true := by
        refine quickFits_mono hf ?_
        intro j hj
        rw [eq, Nat.testBit_or, hj, Bool.true_or]
      rw [if_pos hf', eq]
      refine ih _ _ ?_ hr (eq ▸ hf)
      intro j hj
      simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, hc j (by omega)]
      simp [hj.ne']
    · left
      have eq : cur ||| m = cur ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h]
        · simp [hbit]
        · simp [Nat.lt_asymm h, high j h]
      rw [eq]
      exact ih _ _ (fun j hj => hc j (by omega)) hr (eq ▸ hf)

theorem mem_gen_zero {blocks : List ℕ} {n m : ℕ} (hm : m < 2^n) (hf : quickFits blocks m = true) :
    m ∈ gen blocks n 0 := by
  have h := mem_gen blocks n 0 m (fun j _ => Nat.zero_testBit j) hm (by rwa [Nat.zero_or])
  rwa [Nat.zero_or] at h

/-- The rows stored in the tree. -/
def InTree (T : Tree) := {r : Row // ∃ k, T.get k = some r}

theorem entry_sound {n : ℕ} {T : Tree} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryQ n T blocks (b,j,w) = true) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n), state n d.val =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryQ at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨⟨dst,j,hd⟩,e,?_⟩
    have decoder (u : ℕ) (hu : u ∈ b :: blocks) :
        E19Mask.decode n (E19Mask.permuteFast n (pos w) u) =
          (E19Mask.decode n u).map e.toEmbedding := by
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode (hb u hu)] at eq
      rw [E19Mask.permuteFast_eq, ← eq, E19Mask.decode_encode]
    change dst.blocks.toFinset.image (E19Mask.decode n) = _
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

theorem fits_of_linear {n : ℕ} {blocks : List ℕ} (bound : ∀ u ∈ blocks, u < 2^n)
    (B : Finset (Fin n))
    (linear : ∀ U ∈ (blocks.toFinset.image (E19Mask.decode n)), (B ∩ U).card ≤ 1) :
    quickFits blocks (E19Mask.encode B) = true := by
  rw [quickFits_eq]
  apply List.all_eq_true.mpr
  intro u hu
  have cards := linear _ (mem_image_of_mem _ (List.mem_toFinset.mpr hu))
  rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cards
  exact decide_eq_true cards


theorem state_card {n : ℕ} {row : Row} (nd : row.blocks.Nodup)
    (bound : ∀ u ∈ row.blocks, u < 2^n) : (state n row).card = row.blocks.length := by
  rw [state, Finset.card_image_of_injOn, List.toFinset_card_of_nodup nd]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [← E19Mask.encode_decode (bound a ha), ← E19Mask.encode_decode (bound b hb)]
  exact congrArg E19Mask.encode h

theorem tree_step {n L1 H1 M : ℕ} {T : Tree} (hL1 : 1 ≤ L1)
    (hall : T.all (rowQ n L1 H1 M T) = true) (i : InTree T) (B : Finset (Fin n))
    (sel : if (state n i.val).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have card := state_card (of_decide_eq_true nd) bound
  have fitsB := fits_of_linear bound B linear
  have cand : E19Mask.encode B ∈ cands n L1 H1 M row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    show (if row.blocks.length ≤ 1 then isIn L1 H1 (E19Mask.encode B)
      else isIn 3 M (E19Mask.encode B)) = true
    change (if (state n row).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M) at sel
    rw [card] at sel
    split_ifs at sel ⊢
    · rw [isIn_iff hL1, E19Mask.count_encode]; exact sel
    · rw [isIn_iff (by norm_num), E19Mask.count_encode]; exact sel
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [state, E19Mask.decode_encode]

theorem tree_start {n K : ℕ} {T : Tree} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startQ n K T ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ [E19Mask.encode B], u < 2^n := fun u hu =>
    (List.mem_singleton.mp hu) ▸ E19Mask.encode_lt B
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [E19Mask.decode_encode]

/-- Colouring from a checked bounded catalog. The family has a line `A0` of size `K`; its other
large lines have size at most `M`; either it has no other large line, or it has one, `A1`, of
size `L1..H1` (the first line added after `A0`). -/
theorem solve2 {n K L1 H1 M : ℕ} (hn : 0 < n) (hK : 3 ≤ K) (hL1 : 3 ≤ L1) (T : Tree)
    (ext : List (ℕ × ℕ × ℕ))
    (hall : T.all (rowQ n L1 H1 M T) = true) (hstart : startQ n K T ext = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin n)) (hA0 : A0 ∈ H) (cA0 : A0.card = K)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ M)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ L1 ≤ A1.card ∧ A1.card ≤ H1) ∨
      (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have start := fun B hB => tree_start (T := T) (by omega) hstart B hB
  have colored : ∀ i : InTree T, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
    intro ⟨row,k,hk⟩
    have q := Tree.all_get hall hk
    simp only [rowQ, Bool.and_eq_true] at q
    obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
    refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
    simpa [bounded, Nat.shiftLeft_eq] using hb
  apply E19Catalog.color_of_reached (fun i : InTree T => state n i.val) colored H size linear
  have mem0 : A0 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA0, by omega⟩
  rcases first with ⟨A1, hA1, ne, l1, u1⟩ | none
  · have mem1 : A1 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA1, by omega⟩
    have two := E19Catalog.reaches_two (fun i : InTree T => state n i.val) K L1 H1 start
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_pos c]; exact ⟨l,u⟩) f)
      A0 A1 cA0 l1 u1 (linear A1 hA1 A0 hA0 ne)
    let R := ((H.filter (fun A => 3 ≤ A.card)).erase A0).erase A1
    have eq : ({A0, A1} : Finset (Finset (Fin n))) ∪ R = H.filter (fun A => 3 ≤ A.card) := by
      ext A
      simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ((rfl|rfl)|⟨_,_,h⟩)
        · exact mem0
        · exact mem1
        · exact h
      · intro h
        by_cases h0 : A = A0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : A = A1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨h1, h0, h⟩
    rw [← eq]
    refine E19Catalog.reaches_from (fun i : InTree T => state n i.val) M
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_neg (by omega)]; exact ⟨l,u⟩) f)
      {A0, A1} (Finset.card_pair ne.symm).ge two R ?_ ?_ ?_ ?_
    · intro B hB
      simp only [R, Finset.mem_erase] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h|h)
      · exact hB.2.1 h
      · exact hB.1 h
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact hB.2.2.2
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact rest B hB.2.2.1 hB.2.1 hB.2.2.2
    · rw [eq]
      intro A hA B hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
  · have eq : H.filter (fun A => 3 ≤ A.card) = {A0} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hA, h3⟩
        by_contra h
        have := none A hA h
        omega
      · rintro rfl
        exact ⟨hA0, by omega⟩
    rw [eq]
    exact start A0 cA0

/- Packed certificate rows: a row is one natural number (see the generator notes). -/

def takeN (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, y => y % (1 <<< w) :: takeN w k (y >>> w)

def pairsOf (n : ℕ) (blocks : List ℕ) : List ℕ :=
  (List.range n).flatMap fun j => ((List.range j).filter fun i =>
    quickFits blocks ((1 <<< i) ||| (1 <<< j))).map fun i => (1 <<< i) ||| (1 <<< j)

def addAt (a : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, g :: gs => (a :: g) :: gs
  | k+1, g :: gs => g :: addAt a k gs

def assign : List ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | [], _, gs => gs
  | a :: as, x, gs => assign as (x >>> 4) (addAt a (x % 16) gs)

def digitSum : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, k+1 => w % 16 + digitSum (w >>> 4) k

def fullW (n w : ℕ) : ℕ := w ||| ((n * (n-1) / 2 - digitSum w (n-1)) <<< (4*(n-1)))

def exts (n jb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k+1, y => (y % (1 <<< n), (y >>> n) % (1 <<< jb),
      fullW n ((y >>> (n+jb)) % (1 <<< (4*(n-1))))) :: exts n jb k (y >>> (5*n + jb - 4))

def unpackAux (n jb nb ne y : ℕ) : Row :=
  ⟨takeN n nb y,
    assign (takeN n nb y ++ pairsOf n (takeN n nb y)) ((y >>> (n*nb)) >>> (ne*(5*n+jb-4)))
      (List.replicate n []),
    exts n jb ne (y >>> (n*nb))⟩

def unpack (n jb x : ℕ) : Row := unpackAux n jb (x % 32) ((x >>> 5) % 256) (x >>> 13)

end E19B

namespace E19C

open E19Cert E19B

/- Class-restricted catalogs. A leaf class is `D ∧ Up`: `D` (bounds on the number of 3-lines
through a point of a `K`-line, and on the number of 3-lines missing a `K`-line) is closed under
taking subfamilies and relabelings; `Up` is reached by a short chain of witness lines added first
(prefix rows, kept in role order). Main rows need transitions only for candidates whose addition
keeps `D`. -/

def badS (n K s : ℕ) (L : List ℕ) : Bool :=
  (List.range n).any fun x =>
    (L.any fun a => isIn K K a && a.testBit x) &&
      decide (s < (L.filter fun a => isIn 3 3 a && a.testBit x).length)

def badF (K f : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (f < (L.filter fun a => isIn 3 3 a && (a &&& A) == 0).length)

def badT (n K t r : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (t < ((List.range n).filter fun x => A.testBit x &&
      decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length)).length)

def okD (n K s f t r : ℕ) (L : List ℕ) : Bool := !badS n K s L && !badF K f L && !badT n K t r L

def candsD (n K M s f t r : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => isIn 3 M b && okD n K s f t r (b :: blocks))

def rowD (n K M s f t r : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == candsD n K M s f t r row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

/-- The downward closed part of a leaf class. -/
def Dset {n : ℕ} (K s f t r : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ x : Fin n, (∃ A ∈ S, A.card = K ∧ x ∈ A) →
    (S.filter fun a => a.card = 3 ∧ x ∈ a).card ≤ s) ∧
  (∀ A ∈ S, A.card = K → (S.filter fun a => a.card = 3 ∧ Disjoint a A).card ≤ f) ∧
  (∀ A ∈ S, A.card = K →
    (A.filter fun x => r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).card ≤ t)

theorem Dset_mono {n K s f t r : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T)
    (hT : Dset K s f t r T) : Dset K s f t r S :=
  ⟨fun x ⟨A, hA, hc, hx⟩ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.1 x ⟨A, h hA, hc, hx⟩),
    fun A hA hc => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.2.1 A (h hA) hc),
    fun A hA hc => le_trans (Finset.card_le_card (fun _x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2
        (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩))
      (hT.2.2 A (h hA) hc)⟩

theorem filt_map_le {n : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ x ∈ a).card ≤
      (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).card := by
  classical
  refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).image
    (Finset.map e.toEmbedding)) ?_) Finset.card_image_le
  intro B hB
  obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
  rw [Finset.card_map, Finset.mem_map_equiv] at hB2
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)

theorem Dset_map {n K s f t r : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n)
    (hS : Dset K s f t r S) : Dset K s f t r (S.image (Finset.map e.toEmbedding)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨A', hA', hc, hx⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.mem_map_equiv] at hx
    rw [Finset.card_map] at hc
    exact (filt_map_le e x).trans (hS.1 _ ⟨A, hA, hc, hx⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ Disjoint a A).image
      (Finset.map e.toEmbedding)) ?_) (Finset.card_image_le.trans (hS.2.1 A hA hc))
    intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
    rw [Finset.card_map, Finset.disjoint_map] at hB2
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (A.filter fun x =>
      r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).map e.toEmbedding) ?_)
      ((Finset.card_map _).trans_le (hS.2.2 A hA hc))
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    rw [Finset.mem_map_equiv] at hy1 ⊢
    exact Finset.mem_filter.mpr ⟨hy1, le_trans hy2 (filt_map_le e y)⟩

theorem length_filter {n : ℕ} {L : List ℕ} (nd : L.Nodup) (bound : ∀ u ∈ L, u < 2^n)
    (p : ℕ → Bool) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hp : ∀ a ∈ L, p a = true ↔ P (E19Mask.decode n a)) :
    (L.filter p).length = ((L.toFinset.image (E19Mask.decode n)).filter P).card := by
  classical
  have eq : (L.toFinset.image (E19Mask.decode n)).filter P =
      (L.filter p).toFinset.image (E19Mask.decode n) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hP⟩
      exact ⟨a, ⟨ha, (hp a ha).mpr hP⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (hp a ha).mp hpa⟩
  rw [eq, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (nd.filter p)]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
  rw [← E19Mask.encode_decode (bound a ha.1), ← E19Mask.encode_decode (bound b hb.1), h]

theorem disj_enc {n : ℕ} (U V : Finset (Fin n)) :
    ((E19Mask.encode U &&& E19Mask.encode V) == 0) = true ↔ Disjoint U V := by
  rw [beq_iff_eq, ← E19Mask.encode_inter, E19Mask.encode_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

theorem length_range_filter {n : ℕ} (A : Finset (Fin n)) (pb : ℕ → Bool) (q : Fin n → Prop)
    [DecidablePred q] (hq : ∀ x : Fin n, pb x.val = true ↔ q x) :
    ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).length =
      (A.filter q).card := by
  classical
  have nd : ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup nd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hy, hA, hp⟩
    refine ⟨⟨y, hy⟩, ⟨?_, ?_⟩, rfl⟩
    · exact (E19Mask.testBit_encode A ⟨y, hy⟩).mp hA
    · exact (hq ⟨y, hy⟩).mp hp
  · rintro ⟨x, ⟨hxA, hqx⟩, rfl⟩
    exact ⟨x.isLt, (E19Mask.testBit_encode A x).mpr hxA, (hq x).mpr hqx⟩

theorem okD_of_Dset {n K s f t r : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n)
    (hD : Dset K s f t r (L.toFinset.image (E19Mask.decode n))) : okD n K s f t r L = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have h1 : badS n K s L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badS, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
    obtain ⟨x, hxn, ⟨a, ha, hka, hxa⟩, hlt⟩ := h
    let xf : Fin n := ⟨x, hxn⟩
    have tb (u) : u.testBit x = true ↔ xf ∈ E19Mask.decode n u := by
      simp [E19Mask.decode, xf]
    have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x)
      (fun A => A.card = 3 ∧ xf ∈ A)
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
    have := hD.1 xf ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha),
      (cd K hK a ha).mp hka, (tb a).mp hxa⟩
    omega
  have h2 : badF K f L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badF, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have dj (u) (hu : u ∈ L) : ((u &&& A) == 0) = true ↔
        Disjoint (E19Mask.decode n u) (E19Mask.decode n A) := by
      have := disj_enc (E19Mask.decode n u) (E19Mask.decode n A)
      rwa [dec u hu, dec A hA] at this
    have len := length_filter nd bound (fun a => isIn 3 3 a && (a &&& A) == 0)
      (fun B => B.card = 3 ∧ Disjoint B (E19Mask.decode n A))
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, dj u hu])
    have := hD.2.1 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  have h3 : badT n K t r L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badT, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have tb (u) (x : Fin n) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
      simp [E19Mask.decode]
    have cnt (x : Fin n) : (L.filter fun a => isIn 3 3 a && a.testBit x.val).length =
        ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card :=
      length_filter nd bound _ _ (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u x])
    have len := length_range_filter (E19Mask.decode n A)
      (fun x => decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length))
      (fun x => r ≤ ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card)
      (fun x => by rw [decide_eq_true_eq, cnt x])
    rw [dec A hA] at len
    have := hD.2.2 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  simp [okD, h1, h2, h3]

theorem tree_stepD {n K M s f t r : ℕ} {T : Tree} (hK : 1 ≤ K)
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) (B : Finset (Fin n))
    (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1)
    (hD : Dset K s f t r (insert B (state n i.val))) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have fitsB := fits_of_linear bound B linear
  have notin : E19Mask.encode B ∉ row.blocks := by
    intro h
    have hm : B ∈ state n row := by
      have := Finset.mem_image_of_mem (E19Mask.decode n) (List.mem_toFinset.mpr h)
      rwa [E19Mask.decode_encode] at this
    have := linear B hm
    rw [Finset.inter_self] at this
    omega
  have nd' : (E19Mask.encode B :: row.blocks).Nodup :=
    List.nodup_cons.mpr ⟨notin, of_decide_eq_true nd⟩
  have bound' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  have hst : (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) =
      insert B (state n row) := by
    simp [state, E19Mask.decode_encode, Finset.image_insert]
  have okB : okD n K s f t r (E19Mask.encode B :: row.blocks) = true :=
    okD_of_Dset hK nd' bound' (by rw [hst]; exact hD)
  have cand : E19Mask.encode B ∈ candsD n K M s f t r row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode]
    exact ⟨⟨s3, sM⟩, okB⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨d,e,hd⟩ := entry_sound bound' check
  refine ⟨d,e,?_⟩
  rw [hd, hst]

/-- Adding lines of size `3..M` that keep `D`, from a reached family. -/
theorem reaches_fromD {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M K s f t r : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) → Dset K s f t r (insert B (states i)) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (Fall : Finset (Finset (Fin n))) (hD : Dset K s f t r Fall)
    (F0 : Finset (Finset (Fin n)))
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0) (sub : F0 ∪ J ⊆ Fall)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub' : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (sub'.trans sub)
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub' hU) V (sub' hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub' hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    have dB : Dset K s f t r (insert (B.map e.toEmbedding) (states i)) := by
      rw [hi, ← Finset.image_insert]
      apply Dset_map
      apply Dset_mono _ hD
      intro A hA
      apply sub
      rcases Finset.mem_insert.mp hA with rfl|h
      · exact memB
      · exact sub' h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB smallB fits dB
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/- Prefix rows: witness lines added first, in role order. Role 0 is the `K`-line. -/

/-- Witness kinds (role 0 is the `K`-line `k`): `4` a 4-point line; otherwise a 3-point line which
`0` meets `k` in one point, `2` misses `k`, `3` meets `k` in one point lying on no earlier 3-point
witness line, and `10 + r` meets `k` where the line of role `r` does. -/
def pred (code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  match bl with
  | [] => false
  | k :: rest =>
    if code = 4 then isIn 4 4 c
    else isIn 3 3 c &&
      (if code = 0 then isIn 1 1 (c &&& k)
       else if code = 2 then (c &&& k) == 0
       else if code = 3 then isIn 1 1 (c &&& k) &&
         rest.all (fun w => !isIn 3 3 w || ((c &&& k) &&& w) == 0)
       else match (k :: rest)[code - 10]? with
         | some w => (c &&& k) == (w &&& k)
         | none => false)

def spred {n : ℕ} (code : ℕ) (Ws : List (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  match Ws with
  | [] => False
  | K :: rest =>
    if code = 4 then B.card = 4
    else B.card = 3 ∧
      (if code = 0 then (B ∩ K).card = 1
       else if code = 2 then Disjoint B K
       else if code = 3 then (B ∩ K).card = 1 ∧ ∀ W ∈ rest, W.card = 3 → Disjoint (B ∩ K) W
       else match (K :: rest)[code - 10]? with
         | some W => B ∩ K = W ∩ K
         | none => False)

theorem pred_of_spred {n : ℕ} (e : Fin n ≃ Fin n) (code : ℕ) (Ws : List (Finset (Fin n)))
    (B : Finset (Fin n)) (h : spred code Ws B) :
    pred code (Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
      (E19Mask.encode (B.map e.toEmbedding)) = true := by
  have c3 : ∀ k : ℕ, 1 ≤ k → (isIn k k (E19Mask.encode (B.map e.toEmbedding)) = true ↔ B.card = k) :=
    fun k hk => by rw [isIn_iff hk, E19Mask.count_encode, Finset.card_map]; omega
  have one (K : Finset (Fin n)) : isIn 1 1 (E19Mask.encode (B.map e.toEmbedding) &&&
      E19Mask.encode (K.map e.toEmbedding)) = true ↔ (B ∩ K).card = 1 := by
    rw [← E19Mask.encode_inter, isIn_iff (le_refl 1), E19Mask.count_encode,
      ← Finset.map_inter, Finset.card_map]
    omega
  match Ws, h with
  | [], h => exact h.elim
  | K :: rest, h =>
    simp only [List.map_cons, pred]
    simp only [spred] at h
    by_cases h4 : code = 4
    · rw [if_pos h4] at h ⊢
      exact (c3 4 (by norm_num)).mpr h
    rw [if_neg h4] at h ⊢
    obtain ⟨hc, h⟩ := h
    rw [Bool.and_eq_true]
    refine ⟨(c3 3 (by norm_num)).mpr hc, ?_⟩
    by_cases h0 : code = 0
    · rw [if_pos h0] at h ⊢
      exact (one K).mpr h
    rw [if_neg h0] at h ⊢
    by_cases h2 : code = 2
    · rw [if_pos h2] at h ⊢
      rw [disj_enc, Finset.disjoint_map]
      exact h
    rw [if_neg h2] at h ⊢
    by_cases h3 : code = 3
    · rw [if_pos h3] at h ⊢
      rw [Bool.and_eq_true, one K, List.all_eq_true]
      refine ⟨h.1, ?_⟩
      intro w hw
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hw
      rw [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hW3 : W.card = 3
      · right
        rw [← E19Mask.encode_inter, disj_enc, ← Finset.map_inter, Finset.disjoint_map]
        exact h.2 W hW hW3
      · left
        rw [Bool.eq_false_iff]
        intro hi
        rw [isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map] at hi
        omega
    rw [if_neg h3] at h ⊢
    rw [show (E19Mask.encode (K.map e.toEmbedding) ::
        List.map (fun A => E19Mask.encode (A.map e.toEmbedding)) rest) =
        (K :: rest).map (fun A => E19Mask.encode (A.map e.toEmbedding)) from rfl,
      List.getElem?_map]
    revert h
    cases (K :: rest)[code - 10]? with
    | none => intro h; exact h.elim
    | some W =>
      intro h
      simp only [Option.map_some]
      rw [beq_iff_eq, ← E19Mask.encode_inter, ← E19Mask.encode_inter, ← Finset.map_inter,
        ← Finset.map_inter, h]

def precands (n M code : ℕ) (bl : List ℕ) : List ℕ :=
  (gen bl n 0).filter (fun c => isIn 3 M c && pred code bl c)

def preEntry (n : ℕ) (pre : List Row) (bl : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      (bl ++ [t.1]).map (E19Mask.permuteFast n (pos t.2.2)) == dst.blocks

def preQ (n M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst ==
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks) &&
    row.extensions.all (fun t => if row.blocks.length < P then preEntry n pre row.blocks t
      else entryQ n T row.blocks t)

def startP (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (preEntry n pre [])

theorem preEntry_sound {n : ℕ} {pre : List Row} {bl : List ℕ} {c j w : ℕ}
    (h : preEntry n pre bl (c,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n,
      dst.blocks = (bl ++ [c]).map (E19Mask.permuteFast n (pos w)) ∧
      ∀ i : Fin n, pos w i.val = (e i).val := by
  unfold preEntry at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw, heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e, hpos⟩ := witness_full pw
    exact ⟨dst, List.mem_of_getElem? hd, e, (beq_iff_eq.mp heq).symm, hpos⟩

theorem perm_enc {n w : ℕ} {e : Fin n ≃ Fin n} (hpos : ∀ i : Fin n, pos w i.val = (e i).val)
    (A : Finset (Fin n)) :
    E19Mask.permuteFast n (pos w) (E19Mask.encode A) = E19Mask.encode (A.map e.toEmbedding) := by
  rw [E19Mask.permuteFast_eq, E19Mask.encode_map A e (pos w) hpos]

theorem pre_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startP n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = [B].map fun A => E19Mask.encode (A.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨dst, hdst, e, hd, hpos⟩ := preEntry_sound check
  refine ⟨dst, hdst, e, ?_⟩
  rw [hd]
  simp [perm_enc hpos]

theorem pre_step {n M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (preQ n M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (Ws : List (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hbl : row.blocks = Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ Ws, (B ∩ U).card ≤ 1)
    (hp : spred (codes.getD (Ws.length - 1) 0) Ws B) :
    (Ws.length < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      row'.blocks = (Ws ++ [B]).map fun A => E19Mask.encode (A.map e'.toEmbedding)) ∧
    (P ≤ Ws.length → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (Ws ++ [B]).toFinset.image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [preQ, Bool.and_eq_true] at q
  obtain ⟨⟨hb,keys⟩,valid⟩ := q
  have hlen : row.blocks.length = Ws.length := by rw [hbl, List.length_map]
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have lin' : ∀ U ∈ row.blocks.toFinset.image (E19Mask.decode n),
      (B.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
    rw [List.mem_toFinset, hbl, List.mem_map] at hu
    obtain ⟨A, hA, rfl⟩ := hu
    rw [E19Mask.decode_encode, ← Finset.map_inter, Finset.card_map]
    exact linear A hA
  have fitsB := fits_of_linear bound (B.map e.toEmbedding) lin'
  have cand : E19Mask.encode (B.map e.toEmbedding) ∈
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map, hlen]
    refine ⟨⟨s3, sM⟩, ?_⟩
    rw [hbl]
    exact pred_of_spred e _ Ws B hp
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode (B.map e.toEmbedding) at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd, hpos⟩ := preEntry_sound check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hbl]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      perm_enc hpos, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    have bound' : ∀ u ∈ E19Mask.encode (B.map e.toEmbedding) :: row.blocks, u < 2^n :=
      fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    have hset : (E19Mask.encode (B.map e.toEmbedding) :: row.blocks).toFinset.image
        (E19Mask.decode n) = (Ws ++ [B]).toFinset.image (Finset.map e.toEmbedding) := by
      rw [hbl]
      ext X
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_cons, List.mem_map,
        List.mem_append, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨a, (rfl | ⟨A, hA, rfl⟩), rfl⟩
        · exact ⟨B, Or.inr rfl, (E19Mask.decode_encode _).symm⟩
        · exact ⟨A, Or.inl hA, (E19Mask.decode_encode _).symm⟩
      · rintro ⟨A, (hA | rfl), rfl⟩
        · exact ⟨_, Or.inr ⟨A, hA, rfl⟩, E19Mask.decode_encode _⟩
        · exact ⟨_, Or.inl rfl, E19Mask.decode_encode _⟩
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

theorem not_mem_take {α : Type*} {ws : List α} (nd : ws.Nodup) (k : ℕ) (hk : k < ws.length) :
    ws[k] ∉ ws.take k := by
  intro h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at he
  have hi' : i < k := by simp at hi; omega
  have := (nd.getElem_inj_iff (i := i) (j := k) (hi := by omega) (hj := hk)).mp he
  omega

theorem take_succ_eq {α : Type*} (ws : List α) (k : ℕ) (hk : k < ws.length) :
    ws.take k ++ [ws[k]] = ws.take (k+1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

/-- Following the witness chain from the start line `b`. -/
theorem pre_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (preQ n M P codes pre T) = true)
    (hstart : startP n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = (b :: ws.take k).map fun A => E19Mask.encode (A.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using pre_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hbl⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have l1 : (b :: ws.take k).length - 1 = k := by simp; omega
      have := (pre_step hall row hrow (b :: ws.take k) e hbl ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear k hk')
        (by rw [l1]; exact hp k hk')).1 (by simp; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      refine ⟨row', hrow', e', ?_⟩
      rw [hb', List.cons_append, take_succ_eq ws k hk']
  obtain ⟨row, hrow, e, hbl⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have l1 : (b :: ws.take (P-1)).length - 1 = P - 1 := by simp; omega
  have := (pre_step hall row hrow (b :: ws.take (P-1)) e hbl ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear _ hk')
    (by rw [l1]; exact hp _ hk')).2 (by simp; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, List.cons_append, take_succ_eq ws _ hk', show P - 1 + 1 = ws.length by omega,
    List.take_length]

theorem colored_of {n K M s f t r : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
  refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
  simpa [bounded, Nat.shiftLeft_eq] using hb

/-- Final assembly, from a reached state `F0` (the start line and the witness lines). -/
theorem finish {n K M s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n))
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (F0 : Finset (Finset (Fin n))) (hbF : b ∈ F0) (F0H : F0 ⊆ H.filter fun A => 3 ≤ A.card)
    (base : ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = F0.image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have reached := reaches_fromD (fun d : InTree T => state n d.val) M K s f t r
    (fun i B s3 sM lin hDi => tree_stepD hK hall i B s3 sM lin hDi) F hD F0 base (F \ F0)
    (fun B hB => (Finset.mem_sdiff.mp hB).2)
    (Finset.union_subset F0H Finset.sdiff_subset)
    (fun B hB => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).2)
    (fun B hB => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp h1
      exact rest B h1 (fun h => h2 (h ▸ hbF)) h3)
    (fun A hA B hB => by
      rw [Finset.union_sdiff_of_subset F0H] at hA hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  rw [Finset.union_sdiff_of_subset F0H] at reached
  exact E19Catalog.color_of_reached (fun d : InTree T => state n d.val)
    (colored_of hn hall) H size linear reached

/-- A leaf with a witness chain `ws` after the start line `b`. -/
theorem solveW {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (preQ n M P codes pre T) = true) (hstart : startP n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := pre_chain hK hpre hstart b hb ws hlen hP
    (fun B hB => ⟨ws3 B hB, rest B (wsH B hB) (fun h => bnot (h ▸ hB)) (ws3 B hB)⟩)
    (fun k hk U hU => by
      have mk := List.getElem_mem hk
      rcases List.mem_cons.mp hU with rfl | hU
      · exact linear _ (wsH _ mk) _ hbH (fun h => bnot (h ▸ mk))
      · exact linear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
          (fun h => not_mem_take wnd k hk (h ▸ hU)))
    hp
  refine finish hn hK hall H size linear b rest hD (b :: ws).toFinset
    (List.mem_toFinset.mpr (List.mem_cons_self ..)) ?_ base
  intro A hA
  rcases List.mem_cons.mp (List.mem_toFinset.mp hA) with rfl | hA
  · exact Finset.mem_filter.mpr ⟨hbH, by omega⟩
  · exact Finset.mem_filter.mpr ⟨wsH A hA, ws3 A hA⟩

/-- A leaf without witness lines. -/
theorem solveD {n K M s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hstart : startQ n K T ext = true) (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  refine finish hn hK hall H size linear b rest hD {b} (Finset.mem_singleton_self _) ?_
    (tree_start hK hstart b hb)
  intro A hA
  rw [Finset.mem_singleton.mp hA]
  exact Finset.mem_filter.mpr ⟨hbH, by omega⟩

theorem card_le_big {n : ℕ} (hn : n ≤ 12) (S : Finset (Finset (Fin n))) : S.card ≤ 4096 := by
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_finset, Fintype.card_fin] at h1
  have h2 : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- The downward part of a leaf class, from bounds on the counts in a family with one `K`-line. -/
theorem Dset_of {n K s f t r : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (only : ∀ A ∈ L, 3 ≤ A.card → A.card = K → A = b)
    (hs : ∀ x ∈ b, ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) →
      S.card ≤ s)
    (hf : ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ Disjoint a b ∧ a.card = 3) →
      S.card ≤ f)
    (ht : ∀ T : Finset (Fin n), (∀ x ∈ T, x ∈ b ∧ ∃ S : Finset (Finset (Fin n)), r ≤ S.card ∧
      ∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) → T.card ≤ t) :
    Dset K s f t r (L.filter fun A => 3 ≤ A.card) := by
  classical
  refine ⟨fun x ⟨A, hA, hc, hx⟩ => ?_, fun A hA hc => ?_, fun A hA hc => ?_⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hs x hx _ fun a ha => ?_
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hf _ fun a ha => ?_
    obtain ⟨haF, hc3, hda⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hda, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine ht _ fun x hx => ?_
    obtain ⟨hxb, h2⟩ := Finset.mem_filter.mp hx
    refine ⟨hxb, _, h2, fun a ha => ?_⟩
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩

theorem card_le_n {n : ℕ} (hn : n ≤ 4096) (T : Finset (Fin n)) : T.card ≤ 4096 :=
  (Finset.card_le_univ T).trans (by rw [Fintype.card_fin]; exact hn)

/- Phase rows: witness states kept up to relabeling (compared as sets), with witness kinds that
do not depend on the labels. -/

def cnt3 (L : List ℕ) (x : ℕ) : ℕ := (L.filter fun a => isIn 3 3 a && a.testBit x).length

/-- Witness kinds on masks: `4` a 4-point line; `2` a 3-point line missing a `K`-line; `20 + c`
a 3-point line through a point of a `K`-line that is on exactly `c` 3-point lines. -/
def wantB (n K code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  if code = 4 then isIn 4 4 c
  else isIn 3 3 c &&
    (if code = 2 then bl.any fun A => isIn K K A && (c &&& A) == 0
     else bl.any fun A => isIn K K A && (List.range n).any fun x =>
       A.testBit x && c.testBit x && cnt3 bl x == code - 20)

def wantS {n : ℕ} (K code : ℕ) (S : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  if code = 4 then B.card = 4
  else B.card = 3 ∧
    (if code = 2 then ∃ A ∈ S, A.card = K ∧ Disjoint B A
     else ∃ A ∈ S, A.card = K ∧ ∃ x ∈ A, x ∈ B ∧
       (S.filter fun a => a.card = 3 ∧ x ∈ a).card = code - 20)

theorem filt_map_eq {n : ℕ} (S : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ e x ∈ a).card =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).card := by
  classical
  have eq : (S.image (Finset.map e.toEmbedding)).filter (fun a => a.card = 3 ∧ e x ∈ a) =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).image (Finset.map e.toEmbedding) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩
      rw [Finset.card_map] at hc
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hx
      exact ⟨a, ⟨ha, hc, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, by rw [Finset.card_map]; exact hc, ?_⟩
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact hx
  rw [eq, Finset.card_image_of_injective _ (Finset.map_injective _)]

theorem wantS_map {n K code : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (e : Fin n ≃ Fin n) (h : wantS K code S B) :
    wantS K code (S.image (Finset.map e.toEmbedding)) (B.map e.toEmbedding) := by
  unfold wantS at h ⊢
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    rw [Finset.card_map]; exact h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  refine ⟨by rw [Finset.card_map]; exact hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A, hA, cA, dA⟩ := h
    exact ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
      by rw [Finset.disjoint_map]; exact dA⟩
  rw [if_neg h2] at h ⊢
  obtain ⟨A, hA, cA, x, hxA, hxB, hcnt⟩ := h
  refine ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
    e x, Finset.mem_map_of_mem _ hxA, Finset.mem_map_of_mem _ hxB, ?_⟩
  rw [filt_map_eq]; exact hcnt

theorem wantB_of_wantS {n K code : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n) (B : Finset (Fin n))
    (h : wantS K code (L.toFinset.image (E19Mask.decode n)) B) :
    wantB n K code L (E19Mask.encode B) = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have cB (k) (hk : 1 ≤ k) : isIn k k (E19Mask.encode B) = true ↔ B.card = k := by
    rw [isIn_iff hk, E19Mask.count_encode]; omega
  unfold wantS at h
  unfold wantB
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    exact (cB 4 (by norm_num)).mpr h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  rw [Bool.and_eq_true]
  refine ⟨(cB 3 (by norm_num)).mpr hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A', hA', cA, dA⟩ := h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
    have ha' := List.mem_toFinset.mp ha
    rw [List.any_eq_true]
    refine ⟨a, ha', ?_⟩
    rw [Bool.and_eq_true, cd K hK a ha']
    refine ⟨cA, ?_⟩
    have := disj_enc B (E19Mask.decode n a)
    rw [dec a ha'] at this
    exact this.mpr dA
  rw [if_neg h2] at h ⊢
  obtain ⟨A', hA', cA, x, hxA, hxB, hcnt⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
  have ha' := List.mem_toFinset.mp ha
  rw [List.any_eq_true]
  refine ⟨a, ha', ?_⟩
  rw [Bool.and_eq_true, cd K hK a ha', List.any_eq_true]
  refine ⟨cA, x.val, List.mem_range.mpr x.isLt, ?_⟩
  have tb (u) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
    simp [E19Mask.decode]
  have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x.val)
    (fun A => A.card = 3 ∧ x ∈ A)
    (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
  simp only [Bool.and_eq_true, beq_iff_eq, cnt3]
  refine ⟨⟨(tb a).mpr hxA, (E19Mask.testBit_encode B x).mpr hxB⟩, ?_⟩
  rw [len, hcnt]

def entryL (n : ℕ) (pre : List Row) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def phQ (n K M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst == (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c)) &&
    row.extensions.all (fun t => if row.blocks.length < P then entryL n pre row.blocks t
      else entryQ n T row.blocks t)

def startPh (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryL n pre [])

theorem entryL_sound {n : ℕ} {pre : List Row} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryL n pre blocks (b,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n, state n dst =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryL at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨dst, List.mem_of_getElem? hd, e, ?_⟩
    have decoder (u : ℕ) (hu : u ∈ b :: blocks) :
        E19Mask.decode n (E19Mask.permuteFast n (pos w) u) =
          (E19Mask.decode n u).map e.toEmbedding := by
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode (hb u hu)] at eq
      rw [E19Mask.permuteFast_eq, ← eq, E19Mask.decode_encode]
    change dst.blocks.toFinset.image (E19Mask.decode n) = _
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

theorem ph_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startPh n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ [E19Mask.encode B], u < 2^n := fun u hu =>
    (List.mem_singleton.mp hu) ▸ E19Mask.encode_lt B
  obtain ⟨d,hd,e,hde⟩ := entryL_sound hb' check
  refine ⟨d,hd,e,?_⟩
  rw [hde]
  congr 1
  simp [E19Mask.decode_encode]

theorem ph_step {n K M P : ℕ} (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (phQ n K M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (W : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hst : state n row = W.image (Finset.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M) (hBW : B ∉ W)
    (linear : ∀ U ∈ W, (B ∩ U).card ≤ 1)
    (hp : wantS K (codes.getD (W.card - 1) 0) W B) :
    (W.card < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      state n row' = (insert B W).image (Finset.map e'.toEmbedding)) ∧
    (P ≤ W.card → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (insert B W).image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [phQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys⟩,valid⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have hlen : row.blocks.length = W.card := by
    rw [← state_card (of_decide_eq_true nd) bound, hst,
      Finset.card_image_of_injective _ (Finset.map_injective _)]
  let B' := B.map e.toEmbedding
  have lin' : ∀ U ∈ state n row, (B' ∩ U).card ≤ 1 := by
    intro U hU
    rw [hst] at hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    rw [← Finset.map_inter, Finset.card_map]
    exact linear V hV
  have fitsB := fits_of_linear bound B' lin'
  have want : wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks (E19Mask.encode B') =
      true := by
    apply wantB_of_wantS hK (of_decide_eq_true nd) bound
    change wantS K _ (state n row) B'
    rw [hst, hlen]
    exact wantS_map e hp
  have cand : E19Mask.encode B' ∈ (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map]
    exact ⟨⟨s3, sM⟩, want⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode B' at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  have bound' : ∀ u ∈ E19Mask.encode B' :: row.blocks, u < 2^n :=
    fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
  have hset : (E19Mask.encode B' :: row.blocks).toFinset.image (E19Mask.decode n) =
      (insert B W).image (Finset.map e.toEmbedding) := by
    rw [Finset.image_insert, ← hst]
    simp [state, E19Mask.decode_encode, Finset.image_insert, B']
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd⟩ := entryL_sound bound' check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

theorem filter_toFinset_card {n : ℕ} {L : List (Finset (Fin n))} (nd : L.Nodup)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (L.toFinset.filter P).card = (L.filter fun a => decide (P a)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext a
  simp

/-- Following a witness chain of phase rows from the start line `b`. -/
theorem ph_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (phQ n K M P codes pre T) = true)
    (hstart : startPh n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P) (nd : (b :: ws).Nodup)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  classical
  have ndk (k : ℕ) : (b :: ws.take k).Nodup :=
    List.Nodup.sublist (List.Sublist.cons₂ _ (List.take_sublist _ _)) nd
  have cardk (k : ℕ) (hk : k ≤ ws.length) : (b :: ws.take k).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup (ndk k)]; simp; omega
  have notin (k : ℕ) (hk : k < ws.length) : ws[k] ∉ (b :: ws.take k).toFinset := by
    intro h
    have hnd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp (List.mem_toFinset.mp h) with h | h
    · exact hnd.1 (h ▸ List.getElem_mem hk)
    · exact not_mem_take hnd.2 k hk h
  have ins (k : ℕ) (hk : k < ws.length) :
      insert ws[k] (b :: ws.take k).toFinset = (b :: ws.take (k+1)).toFinset := by
    rw [← take_succ_eq ws k hk]
    ext A
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.mem_append,
      List.mem_singleton]
    tauto
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = (b :: ws.take k).toFinset.image (Finset.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using ph_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hst⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have c1 : (b :: ws.take k).toFinset.card - 1 = k := by rw [cardk k (by omega)]; omega
      have := (ph_step hK hall row hrow _ e hst ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin k hk')
        (fun U hU => linear k hk' U (List.mem_toFinset.mp hU))
        (by rw [c1]; exact hp k hk')).1 (by rw [cardk k (by omega)]; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      exact ⟨row', hrow', e', by rw [hb', ins k hk']⟩
  obtain ⟨row, hrow, e, hst⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have c1 : (b :: ws.take (P-1)).toFinset.card - 1 = P - 1 := by
    rw [cardk _ (by omega)]; omega
  have := (ph_step hK hall row hrow _ e hst ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin _ hk')
    (fun U hU => linear _ hk' U (List.mem_toFinset.mp hU))
    (by rw [c1]; exact hp _ hk')).2 (by rw [cardk _ (by omega)]; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, ins _ hk', show P - 1 + 1 = ws.length by omega, List.take_length]

/-- A leaf with a witness chain of phase rows after the start line `b`. -/
theorem solvePh {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (phQ n K M P codes pre T) = true) (hstart : startPh n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := ph_chain hK hpre hstart b hb ws hlen hP wsnd
    (fun B hB => ⟨ws3 B hB, rest B (wsH B hB) (fun h => bnot (h ▸ hB)) (ws3 B hB)⟩)
    (fun k hk U hU => by
      have mk := List.getElem_mem hk
      rcases List.mem_cons.mp hU with rfl | hU
      · exact linear _ (wsH _ mk) _ hbH (fun h => bnot (h ▸ mk))
      · exact linear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
          (fun h => not_mem_take wnd k hk (h ▸ hU)))
    hp
  refine finish hn hK hall H size linear b rest hD (b :: ws).toFinset
    (List.mem_toFinset.mpr (List.mem_cons_self ..)) ?_ base
  intro A hA
  rcases List.mem_cons.mp (List.mem_toFinset.mp hA) with rfl | hA
  · exact Finset.mem_filter.mpr ⟨hbH, by omega⟩
  · exact Finset.mem_filter.mpr ⟨wsH A hA, ws3 A hA⟩

/-- A star witness from a count on the list of earlier witness lines. -/
theorem wantS_star {n K c : ℕ} {Ws : List (Finset (Fin n))} (nd : Ws.Nodup) {A B : Finset (Fin n)}
    {x : Fin n} (hA : A ∈ Ws) (cA : A.card = K) (hxA : x ∈ A) (hxB : x ∈ B) (cB : B.card = 3)
    (hcnt : (Ws.filter fun a => decide (a.card = 3 ∧ x ∈ a)).length = c) :
    wantS K (20 + c) Ws.toFinset B := by
  classical
  unfold wantS
  rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨cB, A, List.mem_toFinset.mpr hA, cA, x, hxA, hxB, ?_⟩
  rw [filter_toFinset_card nd]
  simpa using hcnt

theorem wantS_free {n K : ℕ} {Ws : List (Finset (Fin n))} {A B : Finset (Fin n)}
    (hA : A ∈ Ws) (cA : A.card = K) (cB : B.card = 3) (dB : Disjoint B A) :
    wantS K 2 Ws.toFinset B := by
  unfold wantS
  rw [if_neg (by omega), if_pos rfl]
  exact ⟨cB, A, List.mem_toFinset.mpr hA, cA, dB⟩

theorem wantS_four {n K : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (cB : B.card = 4) : wantS K 4 S B := by
  unfold wantS
  rw [if_pos rfl]
  exact cB

end E19C

private abbrev a1bN := E19B.Tree.node

private abbrev a1bZ := E19B.Tree.leaf

private abbrev a1bU := E19B.unpack 12 10

set_option maxRecDepth 100000 in
private def a1bTLLLLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe480c40c8af07086e84eca2c668242a1530eca864038ed0154c3b2a190863b403530cea8624175a2154c33aa18815d6883370eca82641559414dc3b2a09815565038112091410a0c08a409206104c038007e0cb) a1bZ)
 (a1bU 0x1bb132c033aa41aa093ba898aa0a1913054c3b2a1900c5f805530cea864211750254c33aa190842540552f0ca684211614454bc32a190837e50952f0ca86240df14154c33aa19083384a152ed0a68420f512454bb42a18903184852111210c0c02a2094088864038007e12a) (a1bN a1bZ
 (a1bU 0xc046ee8cae2ac462c882a24a66840172d0ea84621bbe014dc33a921886ef4052111210c0c02a409088a060854049038007e04c) a1bZ))
 (a1bU 0x10cea804e8cab2906af0a8e8f06c6422642010f74ca84620b3f004dc3b2a1180aa3805370eca84620a8e00dd3c3289021acb409730eca64802aad015cc3b2992082ab402f134ca86420b03204d3c32a0190a2cc11530eca8640260b0154c3b2a1908182c03530eca86420a622854c3b2a190820a891530eca846207da2154c3b2a11809f6883350eca86420931244d3c32a118824a489350eca84620879214d43b2a1180a1e4832211110c0a0894064052038007e249) (a1bN (a1bN a1bZ
 (a1bU 0x90ce8e64ecac8aee8a4c6a420248261350eca68241a4c414d43b29a0816931038114212090c0c80a2094064051038007e04b) a1bZ)
 (a1bU 0xc08b3064e4ecace6448d0a8c28a262640156ed08624a136e0455bb42190a84db80974cf06824a136d045d33c1a10a84db409530ce6a428130c8854bb411a0a834321152ed04628a0d0c8254bb41a10a848b20334d0ea6428130c504d33c1920a834311134cf06428a0d0c424d33c2190a848b103084c02a049208c06405044a038007e18a) (a1bN a1bZ
 (a1bU 0x43832a39bb221bb2a1189b0909285cc3b2a091871c4838114092051210c0c04a409088a061054038007e02d) a1bZ)))
 (a1bU 0x80ca724f0ead0eca89024b0286cea822466401730f48420a65be8055bb41a10a815584156ed08624a04ce0455bb42190a813380936f144820a65bd405d33c2190a815542174cf06824a04cd045d33c1a10a813340952ed08642a0424904d3b41a10a80ed22152ed04682a03ac8454bb4118a280eb20952ed06842a040480d4b3c2190a80ed14134cf06842a0424484d33c1920a80eb11134cf06428a03ac424d33c2190a8101103530eca864205429054c3b229908142a11530ec8a462050a824d3c322990815052134f0ca86420509444d3c32a1188142509084c029048a06044c038007e308) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc0aec8c2e4ac68ce264ea6a248428601350eca248619930854c33a909a062ac11350eca8642189300d4c3b29218866091152f0ca4280771a40cdc33aa18905984a136ed0a28461989244dc33a8209952a4838094052111210c0a4088460854038007e10b) a1bZ)
 (a1bU 0xaabb1b832a12ba2c33c1b1131a0a118854c3b2a19084e3809530eca860253622454c33aa1908424889530cea862411722154c3b2a19084d2511530eca86420e194254c3b2a19084c64a1530eca86420f192454c3b2a19083944894052111210c0c02a2094064038007e12a) (a1bN a1bZ
 (a1bU 0xe6cc0c8a24eae6e482482a2a8664c1530ec8a6241c5d025cbb41a2809714491530eca86421b292254c3b2a18816ce4838032411110a0c04a109208c062054038007e08c) a1bZ))
 (a1bU 0xeac8a6ce0ca8e2a8af02e8662428446c1350eca68420db60154bc32a189036d409530eca86240c822854c3b29a09034a891530eca68240cb2214d3c32a190834a4a134f0ca68420c81244d3c32a190832c4892111210c0c02a4090860454038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x82caec8e4aace4e28a64c4826260152cf0a86403b29285cb43a9a0906aa4858052211110c0c02a4092089060854038007e04c) a1bZ)
 (a1bU 0x323ab283aa38b3420a339890a1191a854bc32a11885e580552f0ca8462178d014d3b42a19085624a152f0ca86421669244d43b2a19085164852211110c0c02a4092088860854038007e0ab) a1bZ)))
 (a1bU 0x33a9943b2a4239ca98b3b21aac10b2089190054c3b29a090123809530eca6842048e015c3d32a1881121481530eca6842037d0454c3b29a0900a1409530eca684202850154c33a9a10810f09152ed0a648202a42254bb42990a00a908552ed0a8642039420d4bc32a118811e90952f0ca8426047a4154c3b2a1908108621530eca864203a98254c3b2a18900ea605530eca864202e12854c3b2a1908096491530eca864202492254c3b2a1890092485241120c02a108c054038007e268) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x832822b3c1b313aabc1191aa30a190854c33a92188648891530eca6284190a2154c3b2a10985da505530eca8420777140cd433a9a10863a491350cea642818a1214d433a9908262a4838034212091110c0c08a2094064038007e0eb) a1bZ)
 (a1bU 0x38309832a1ab3b92c2139b8aa291188a304d433aa1809397809350cea86204e5e014d433aa18814b1411350cea8602505d024d433aa188141740552ed0a846211422254bb42a109845088534f0ca86420d81424d3c32a18903605052031410a0c02a409106204c038007e12a) (a1bN a1bZ
 (a1bU 0x60ac0cacea508ee8c4482ca682426152ed0a68403c322454bb42a1081ec288336f0ca86403b59444dc3b2a18906b8505805403211141088c08a409206204c038007e08c) a1bZ))
 (a1bU 0xe082d0b0c68b2ca86cea4d02e4a46422860116f4ca20468bc6204dbc3280a191eb82136f0ca208647ae044dbc328811a28f80936f0ca20648796014dbc32809922fd42136f0ca20648bf5044d343aa09181cb0a134d0ea2846072c244d3c3290a181d908934d0ea426808e42154c3b29a1082c4a21530eca86420b128454c3b2a19082caa05530eca6824086a2854c3b2a189021a891530eca862408aa2254c3b2a1890218885241102c029406085044c038007e249) (a1bN (a1bN a1bZ
 (a1bU 0x3032b21bb3a9ab2b9a1aa09120890054c3b2a19086b6c0934f0ca84621aa9224d3c32a1081e9e4838034112211090c0a1094088464052038007e06c) a1bZ)
 (a1bU 0x3ab032283238aaba198ba1a0909912b04d43b2a1908579809730cea864035aa245cc33a99200d64889730cea8264157a214d3c32a1900d765214052411110a0c02a209406084c038007e0ab) a1bZ))
 (a1bU 0x329c3a2bb0c2ba0a2ba13391c31091a18805cb3c290821a4782172cf0a2408691e045cb3c288121a4780956f0ca420866fd0855bc32890219bf41156f0ca204866fd024d33c2a10982370a134cf0a482608dc244d33c290a18237089350eca486208aa484d43b2a118822a911350eca864208aa4254c3b292188252621530eca846209498454c3b2a1908252609241102c02a048c054048438007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x23032a390b9b1a3bc32890a99a0b2904d3c32a1009e23103750eca860436ca215cc3b2a1081dae883570eca864038c1224dc3b2a1009e2c4838094052110c0c10a4092062054038007e0ab) a1bZ)
 (a1bU 0x42b82c3832a4312c39b2b9b121189890a054bb429a0094df091530cea480270ac20dcc3b29a100cae889730cea4802718220dd43b2a10984a4605750eca86024e7980d4bc329a0904d651134f0ca48063289414d3c3292009b9c503805409241120c20a109404c038007e12a) (a1bN a1bZ
 (a1bU 0x383b2b0b2b8a32a20929990a19004dc3b2a091871cc058094112051210c0a109408826405084a038007e02d) a1bZ))
 (a1bU 0x32b820b032a2b91baa0a1b919209289b04d343aa109839b10534d0ea84206e6c40d5c33aa189040cc05570cea8620503300dcc33aa19083fea09730cea84062fe2815cc33aa1009bf8a0356cf0a840630192155b3c2a1009c064838114092410a09208c061054038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x100aa3b32a3120b23939b20a9990805cc33aa18816fd809730cea86205a660155b3c29a0816b14052031210c0c02a2094089064051048838007e06c) a1bZ)
 (a1bU 0x3b180b832a1b3b412093b290a12189a854bb429920860c889370eca86403851444dc3b2a0990618505805221141090c02a409206084c038007e06b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLLLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3932b832a41bc2a334399a8a121889054c3b2a1908643803530eca268415594254c3b28a011d26503730cea62481559215cc33aa0901d264834112211050c0c20a1094088864038007e0ab) a1bZ)
 (a1bU 0xe850c0ca8aec70e848cace86a6262424010f36ca84261217004dbc32a0190c7d81156f0ca68240d0600dcc3b2a1900c73405730eca84260cc500d4c3b2a1810c74c09530eca84620df300dcb43aa09184824a1750cea826411a1225cc3b2a10984444832211090c0a4092088461054038007e14a) (a1bN a1bZ
 (a1bU 0xecac8ce46ec26ce4a4a8668422a01530eca86403be60155c33aa19086d84854032091110c0c08a4092089062054038007e04c) a1bZ))
 (a1bU 0x6d0e4acaeb12c8a6ca2c68502e282846401730eca84620ba6015c53b2a1900ae7481730eca8462078d045cc3b2a190828d409730eca468027a50154c33a9a1081ff091530eca6482076c2254c33a990a01cd085530eca86420a1c20d4bc32a19082d4521530eca86420aa94454bc32a10982a0505530eca864209112854c3b2a1908196491530eca846206192254c3b2a1098184485221140c02a109088c064038007e209) (a1bN (a1bN a1bZ
 (a1bU 0x3bc2832a391b93431a19320a0909a854c3b2a190869cc05530eca84621a69224d43b2990a06984858114032051210c0a409088a061054038007e06c) a1bZ)
 (a1bU 0x8ae2ca70ec28e4ace48a46c4682a20152f0ca864214c50254bc32a190852f40534f0ca864214b12454c3b2a19085164892211110c0c02a0894088464052038007e08b) (a1bN a1bZ
 (a1bU 0x2ccea426c86aea68c62a4842018054092211110c0c02a089408a064050449038007e00e) a1bZ)))
 (a1bU 0x4309b2b9b832a13b29c2b211bc21289218854c3b2a19081ed805530eca864207ad0254c3b2a19081e9405530cea8642076a2854c33a9a1081ce891530eca864207322154c3b29a108182511350eca86420671424d43b2a189017e505530eca864206d12854c3b29a1081a8491530eca864207012254c3b2a19081a44852111210c0c02a0894064038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3b032b3aa31431b9c3a11a1090a18a854bc32a1900e7740552f0ca864219dd00d4bc32a190866288552f0ca8640398a20cd43b22918866c4a134f0ca864216e9214d3c32a1900dba4838112091210c0c08a2094064051038007e0eb) a1bZ)
 (a1bU 0xc700ca0ae8706c4eb0e70ec48a4242628152f0ca684213ad0854c3b2a1900c2b40552d0ea482613a2414d43b29a108356611530cea84260ca18154c33aa1081b6860334cf0a86421049284d33c29a10839649152ed0a84260e292154bb42a1081be2483803241111088c08a208c054038007e14a) (a1bN a1bZ
 (a1bU 0x303232aa3b3aab22a099109990805cbc32a189071ac058094112051210c0a2094089064050848238007e02d) a1bZ))
 (a1bU 0x6ec0ce6890ca82ea4e702ec424a84a6201530cea68420f242454c3b2a1081bc3083370eca86204f4300dd43b2a1810bca905750eca86204f3a40d5c33a9a0093b6491370eca86402eb9224dc3b2a1009bac483809405221140a108c064052038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xe2cace682c4c6ea4884a64682a201530eca86421bce014db3c2a19086da4854092211110c0c02a0894089064052038007e04c) a1bZ)
 (a1bU 0xca0cae8a4e8e8c70648c8624462c2a1350cea468217c42254c33a99200deb08374f0ca486037a2445d3c32a19085da905370cea486216112455c3b291a00db0489821405211140c02a088c064052038007e0cb) a1bZ)))
 (a1bU 0x4381b2a1a94b3832a2392c28b8a1c3890a193045bd329081a15388136d0ea420684be084db43a8901a12f81136d0ea204684be024d343a9081a14d80534f0ca04286555084d3c32900a195541134f0ca42086555024d343aa109809d0a134d0ea48260274244d343a90a1809d08934d0ea6428033c2154c3b2921880f6a21530eca846203da8454c3b2a19080f6a09530eca8642052a8154c3b2a10980b48a1530eca482602d22454c3b290a180b4889530eca6428031a2154c3b29218813e621530eca846204f98454c3b2a190813e609241102c029405044c038007e2e8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x31b32c2399ab2a3889b3a8920a191005cc33aa190865540952f0ca684036094454c3b2a1180de4509530eca8620578140d4c33aa19085764a172ed0a684216b1245cbb42a1081d1e4838032111210c0c04a2094088864038007e0eb) a1bZ)
 (a1bU 0xcb0648ca0ea890e842a62f02e246864c1730eca8640332e025cc3b2a1810ccb805730ec8a6421325045cc3b229810cc7409730ec8a640331d0154bb42a19084c509152ed0a84620ce42254bb42a1098339085530ce8a642123c20cd43b2a19084c2511350eca84621301424d43b2a10984c0505241120c02a109408a06204c038007e18a) (a1bN a1bZ
 (a1bU 0x8ec60caec84eceac464a24a282861530eca86421c460454c3b2a19086d580336cf08a2641c39284dbb42a0118ea24834052211090c0c08a4092088461054038007e08c) a1bZ))
 (a1bU 0xd082e090e6acea86ca8870270ec6a42442010f72ca68420c3f004dc33aa1810a69809370cea864029a6014dc33aa1908269803730eca680429a5025cc3b29a100a69405730eca684209a500d4c3b2a1810a96c09530eca86402a5b0154c3b2a1908296c0372ed0a86420c2a285cbb429a10824a88972ed0a6824092a215cbb429a08124a88336f0ca68420c29444dbc32a190824a50936f0ca86240929414dbc32a188124a503241121090a109406204c038007e249) (a1bN (a1bN a1bZ
 (a1bU 0x8acac8ea4668ca4e84c2668422a01530eca86421b260454b3c2298906c64a14032211090c0c08a4092088461054038007e04c) a1bZ)
 (a1bU 0x3832a32b398ab3a33ba1a990a09912805cbc328a101d3f80572f0ca284076ed025cc3b28a18153140552d0ea86421541224d33c2a18905244852411030a0c02a089108c061054038007e0ab) a1bZ))
 (a1bU 0x381ab032a032a3b8b12313c1b8a1208991a854c3b29a090293809530eca68420a4e0154b3c291a0820108952cf0a462808042154c3b2a188128b08372f0ca48620a32425cbc329209828c905570eca682049618455c3b29218822e609570eca482608b98155bc329a08124649156f0ca864026c12255bc32a18109b0485421241110c02a208c054038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x381c38322a33ac1322293a192890b09854c33aa1180e54a09730eca842079e280d4bc32a118858450952d0ea842619c14154b3c2a1810e844a152cf0a846217b92254b3c2a109863a485805403221141090c109208c064038007e0eb) a1bZ)
 (a1bU 0xa4d02e0ca908c62b0f08e6a862c4a624152f0ca860250ec2454bc32a0091c39083730eca806250ea225cc3b2a0811c38883570eca842612f9815cc3b2a1081bd060336f0ca824612f94154bc32a0901bd0503805409221140c10a409204c038007e10a) (a1bN a1bZ
 (a1bU 0x3b032b39a3b2b9a1a28b1228899054bc32989207264858114092211050c0c02a409088a061054038007e02d) a1bZ))
 (a1bU 0x3b282a302b9b3a1a8b9428b90921909a3054c3b2a189043b809530eca864210ee015cb3c2a1900c2e88972cf0a860430ba2154bb42a1881430883530eca84620d598254c3b2a109835660552f0ca84620fb94254bc32a10983ee505403241121090c10a209404c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x12a3032bab339ab9a18a311a8a09054c3b2a1908705809730cea84621b19284db3c29a0906d84914052111210c0c02a2094088464050838007e06c) a1bZ)
 (a1bU 0xec40ca808eacee86c68ea68a24622c41530eca864218a60454bb428a190618891530cea084276da20cdc3b290a18602509403205141088c04a409206104c038007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLLL : E19B.Tree :=
  a1bN a1bTLLLLL (a1bU 0x3832a1a354a8c3a4b142a9bb2a31bc490909908043d4b2a190808bc0156cf02640a81860255b3c09928206180556cf0264a8018600dd3b409182a06140974ed0246a08185015d3b4091aa00614030f52ca8642021b2054bc3282190844c21350eca806421130454c3b2a1810846c09530eca8640211b0154c3b2a1908046c03530eca864201ca8854c3b299208052a09530eca6428014a8154c3b299082052a0352cf0a864200ea2854bb429a10806a89152f0ca648200d22254bc32990a003488552f0ca642080d220cd3c329a10807251134f0ca46820149424d3c32918a005250534f0ca4620814940cd33c2a190806a4a134ed0a684200e9244d43b291a08034489350eca462800d1214d43b2918820344832111210c094064038007e3e7) a1bTLLLLR

set_option maxRecDepth 100000 in
private def a1bTLLLRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe8a0ca0a8ce2c62e8ec8664c228464a152ed0a64821792224dc3b2a1900d9c51136f0ca84603591424dc3b2a0990518505805209141090c02a409206204c038007e08b) a1bZ)
 (a1bU 0x8e6b0c6c4eeca8ce4f086ac42a822640156d0ea02864f5e0855b43a882193d781156d0ea20847196014db43a80a1935b42136d0ea20864d6d044d33c2a09903bd0a134cf0a28640ef4244d33c2909a03c5085350eca624811aa884d43b28992046aa11241102c029088c060454048838007e14a) (a1bN a1bZ
 (a1bU 0x2bb2ba3329a13b91a109b1a28908054c3b2a190870b405730cea86421ae9215cc33aa1900f064838032091110c0c08a2094089064052038007e06c) a1bZ))
 (a1bU 0xe64d00ca8810acef02642aee86aa822464c1530eca86240b760254c3b2a19082dd805530eca862407750254c3b2a19081dd40552ed0a8642076a2254bb42a18901da885350cea86420971844d433aa19081a2609350cea86240689814d343a9a10824051134d0ea864206a1424d343aa18901a8505241121090c02a209404c038007e189) (a1bN (a1bN a1bZ
 (a1bU 0x33b2893ac33a33a1bb1a91a90a2091804c53b29a090692311152eca62841a40c254c3b2a1081e8e3038114092211050c0c20a8094064058007e06b) a1bZ)
 (a1bU 0x42aca8a6ed0ca863064cea8660e820442174f0ca864214494845bd32a19084ba50916f4ca862412e94145bd32a18814ba5032f4d0a68421448a44bdb529a1084ba2892f6d4a682412e8a14bdb529a0814ba283841481221110c10b008a06401c007e10a) (a1bN a1bZ
 (a1bU 0xc042caea6e846c8684a28ca2640152d0ea84261cab0154c3b2a1908720c03809411241121084a209108c06085404a038007e04d) a1bZ)))
 (a1bU 0x1b8242b342b832a31c1c39221339092089a84d433a92180991809370cea4860263e0154c33a9a10818d411370cea4860262d0154bb4299208183089530cea642805fc2154bb42a1908181083530eca846205ea4854c3b2a1188178909530eca846205d2414d43b2a1908188521350eca86420619444d43b2a1908184505221140c02a408906084c038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc42eca0ea904aa4cc83086a428662e152f0ca860259be0254bc32a188166f80552f0c8a42079b50454bc32a180957540952f0ca862055d50154bb42a190866a49152ed0a864219712254bb42a189065c4852211030c0c02a109408a064052038007e10b) a1bZ)
 (a1bU 0x24232b9ac3b312b38a413b090a989920054c3b2a1900cef805530eca864213be00d4c3b29a1084aa891530eca864210722154c3b2a1900c1c88334f0ca68421279444d3c32990a037a50534f0ca64208de940cd433a9a10847a491530eca842611e12154c3b2a1081c784834212111090c0c08a2094064038007e16a) (a1bN a1bZ
 (a1bU 0xceac8e264eca82a4c626a4e486c0218094052211030c0c20a8094064058031007e00c) a1bZ))
 (a1bU 0x82ed006ea0cad0a84ed0ae4864a42c8261530eca86420e7e084d43b2a190838f0a1530cea46820e542254c33a99200b89083730eca48602e1a445d3c32a1908378905370cea68420d21244dc33a99208358489405211140c02a088c064052038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x203a93b32b9a9a3b22b0998a9210805cc33aa09816e5809730cea82047b8e014db43aa1081ee14112031210c0c02a109408a064050848438007e06c) a1bZ)
 (a1bU 0xe6802c0ca8ec684e2e84ca4c248626a1530cea684215fa2454c33a992085a8889370eca68403789444dbc32a19085705058052111410a0c02a409206084c038007e08b) a1bZ)))
 (a1bU 0xe042cb10c872aeca8a84c4e6cf028a68422601172eca420684a6204d3c32810a18a382134f0ca4028628e044d3c32908218a380934f0ca42086376014d3c32810a194142134f0ca40286505044d3c329082194140934d0ea842602dc284d343a920980b709134d0ea428602dc224d343a990a010d08534f0ca64280402484d3c32918a010091134f0ca42680402424d3c328a1900ac8a134f0ca826402b2244d3c32a18900ac88934f0ca864202fa2154bc328a19013e62152f0ca826404f98454bc32a189013e609203140c02a405044c038007e2c8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xae90c0ce4ca88b0a4e8ca624286462012d70ea86421947004dc3b2a1908535803750cea684036fd015cbb429209851740334d0ea860436fb0254b3c2a1188516c032411090a0a049408906105204c038007e0cb) a1bZ)
 (a1bU 0x3ac1b032a3c309ab89b3c1a2a0919092004b453a9a1084bdc0156f0ca86402d160155bc32a1908345803730eca68043235025cc3b292180b33405730eca48620ccd00d4c3b2a1900c58c05530eca8642116300cd43b29a1084b849174ed0a68421131215d3b429a100c4c4832111210c0a4091088862054038007e16a) (a1bN a1bZ
 (a1bU 0xca886cea48a2e46c8a42060ea684218094053010c0c80a409206105402a019007e00c) a1bZ))
 (a1bU 0xceae0a8c0c8eac305064e8e26906284426a1350eca68402be4444d43b299200af9109530cea68402bd28454c33a99200af4a09530eca84206c1280d4bb429a1009f089152ed0a648027c22254bb4299082294883370eca68402a49444dc3b299200a92509370eca84260a51414d3b42a1810abe49134ed0a80642af9224d433aa08193004858054032210c0c2094064038007e1c9) (a1bN (a1bN a1bZ
 (a1bU 0xe0ca8c68468ae4ca8e426a284c6201730cea08247afe0155b3c282109ea14092031210c0c02a0894089064051048438007e04c) a1bZ)
 (a1bU 0x29b13283b22b9a8ba8920a38a1191b054bc32a19085a180552f0ca8642167d0254bc32a190859d405350eca86421669224d43b2a19085864852111210c0c02a4090889062054038007e0ab) a1bZ))
 (a1bU 0xe08ca0ca48b0e6ca2f0e2ae48706422864c1530eca804269f60454c3b2a1009a7d809530eca842069f60154c3b2a0109a7b411530eca840269ed0254c3b2a1081a7b405530eca864208e22454c3b2a1188238889530eca842608e22154c3b2a190822c511530eca846208b14254c3b2a109822c505350cea86420981284d433aa190823e491350cea846208f9224d433aa109823e4852031210c0c02a2094064038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xeca0c8a08ae2ce286e6c868422644ca1530eca86241a1e0254c3b21a80968091172f0ca8640378a425cbc32a1890632905350cea864039f9284dbb429a100e34489405241121090c02a208c061054038007e0cb) a1bZ)
 (a1bU 0x4f0ca850e6e8cae8a4ccb0840826642021570ec8a64213c0a845cb3a99208470289172cea84261150a145cb3aa1081c5428374f0ca684212e8645d3c32a11884bc18974f0ca84261210615d3c32a1081c84183881421211140c08a409207004c007e10a) (a1bN a1bZ
 (a1bU 0xb1b2931b20a92229190ab2188054c3b229900f234058092411110a0c02a109208c062054048838007e02d) a1bZ))
 (a1bU 0x2b8a32c03a31ba2aa339abb31909921085cc3b2a1180c29805530cea8462109d025cc33aa1180c2540552f0ca68420fd94454bc32a190833250952f0ca86240cc14154bb42299083384a152ed0a86420e992254bb42a1890320485221141090c02a089208c064038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0xacae0ca62e90c830e668c2428446a152f0ca82641aca2854c3b28a1186de89134f0ca82641b79284d43b28a1186b24918054092111210c0c02a4090860454038007e08c) a1bZ)
 (a1bU 0x2c329ba3b12b1b3c138a90a18a11a8054bc32a1908614891530eca846218022254c3b2a19085f688534f0ca864216a1244d43b2a118860c4894052111090c0c02a4092062054038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLLRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x1332b02ba329c2188ab118aa0a119385cc33aa1188647803730eca64803849425cc3b2a0981592503530cea648036792254bb42a1081d8a4834112091410a0c04a109208c064038007e0ab) a1bZ)
 (a1bU 0x32833a92ba32b41c3ac231b990a20989054c3b2a1900c990a1350eca28460fb42154c3b2a11884a2c11730eca86421283015cc3b29a10849c911730eca68240de2414dc3b29a10833c491570cea64280c692155c33a91a00b66483803409211140a088c064052038007e12a) (a1bN a1bZ
 (a1bU 0x303a032ab3b9a911bb1a10a90b18a05cbb4291a086d4889350eca62841b21424d3c329810a6a65038034212091050c0c04a2094064049038007e06c) a1bZ))
 (a1bU 0x1128a8caea70ecb0504ec2eac28426264801730cea68204bd6015cc33a9a0902f5803530cea86420a3c2254c33a918209eb085530cea460287ac20dcc3b29a010a7a911730eca4806278a415cc3b2920099e2903570eca684209694454c3b2990a0232505530eca642088c940d5c33a9a10826e491530cea642806412154c33a99082190483421211140c08a208c064038007e1c9) (a1bN (a1bN a1bZ
 (a1bU 0xa2ca4ec6ac2c8e68a846c68422a01370cea68241aa92455bb4298a106984894052111210c0c02a4090888462054038007e04c) a1bZ)
 (a1bU 0xea6ccaa906a8ca2e6c2e28426484c0152f0ca486035660154bc3292180d5740952f0ca486035550154bc32a19085524a152f0ca846215412254bc32a190854e4852211030c0c02a4090889061054038007e0cb) a1bZ))
 (a1bU 0xad0e8070e8cf28a48cf08caac502464262010d4f2a624808870055bc328918221b805370eca2468061600dd433a8901a217409730cea428606ad00d4c33a82190a12c21530cea8064269b044d43b2a18901a4c03530eca4826087a4454c3b2918a0208905530eca240867ca40cdc33aa19082064a136ed0a28640879244dbb4281a091f24832111210c0a4088860454038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3032821bb3aa12c1bba12a28919188b054bb42a11886788a152ed0a42681902214d433a918a05ea605350cea4620999180cd343aa190867052134d0ea48261511414d343a92081dca503803411221141088c08a409104c038007e0eb) a1bZ)
 (a1bU 0xcaead040ac8aec70af08ec66482286241350eca862414044454c3b2a1081cf9103350eca8624140b204dc3b2a18814d4c03750ec8a620531a285d43b2a1810c06885750eca8420700a20d5c33a9a0094ce491370cea86402d19224dc33aa1009b3a4838094052210c0a1094064052038007e14a) (a1bN a1bZ
 (a1bU 0x402ccac826ac86468a2c48a642018034092111210c0a2094088864051048438007e00d) a1bZ))
 (a1bU 0xce60ec68ca8eca46a48e8e6aa48224260152f0ca48620f0c444d33c291a00bf2c09730cea64820efa825cc33a91a00b8aa0356cf0a86402fa12855b3c2a11883de4858054032410889208c061054038007e0ca) (a1bN (a1bN a1bZ
 (a1bU 0x40c80cb0ea6e2cec4668ca224a6481730eca86403be2444dbb42a19086e8485805409241121090c02a088c062054038007e04c) a1bZ)
 (a1bU 0x3b283b0322939a293ba9a12189a8893054c33aa1900db140572ed0a6840381a245cbb42a1188602885370eca862417d9414dc3b2a18815fc503803241121088c08a209406104c038007e0ab) a1bZ)))
 (a1bU 0x722f04ac92810ecaeb0ced0a6a926e04826421350cea864205ad044d433aa118816b409350cea842605ad014d433aa108196b403730eca86420582445cc3b2a1188160909730eca84260582415cc3b2a1081960903174eca864205498445d3b2a1188152609174eca842605498145d3b2a1081952603172eca864204a14445cbb2a1188128509172eca842604a14145cbb2a1081928503881221140c20a404c038007e208) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x33c2102b9b2a393232b1b89aa09190803cd35a91a0865bc0136d0ea4680366e014db43a91a0859b803730cea8640366d015cc33aa190859b403350eca648037fb014d43b2992085fec032211090c0a109408a064051048838007e0eb) a1bZ)
 (a1bU 0xaec08ecaeca906eca84d0e464682264201350eca84063244214d43b2a1009c91083730eca8642135b015cc3b2a1900cd6c03750cea86043322285d433aa1018c12885750cea8402704a20cdbc32a190849e50936f0ca84062e11414dbc32a1009b84503809411241120a109406204c038007e14a) (a1bN a1bZ
 (a1bU 0x2432ba3329aba1a13a89b1a10908054c3b229188713411530eca86421b4d0155b43aa19086ce49134ed08a6241b19215cbb422898170e4838032091210c0c08a409108a062054038007e0ac) a1bZ))
 (a1bU 0xeca84ee0ca8ae42cb0c864470e2648220c61530eca86420c51604db43a9920830650936d0ea42860bd9414db43a90a01af650356cf0a46820c192255b3c2892182f648556cf0a24806bd920d4b3c2a19082b81a172d0ea68420ae06454b43a992082d618952d0ea86420ac86154b43aa1900ab2183809411281140c20b008c064007e189) (a1bN (a1bN a1bZ
 (a1bU 0x3bb1832a34113b3a18a91a320909a854c3b2a19086d0c0372d0e8a6403b392854bc32a1900eaa4838094052211110c0a4092089060854038007e06c) a1bZ)
 (a1bU 0x3b0a32b242a933a28a139929209898054c3b292018dd1811530eca480637150254c3b292018db7405350eca86241639284d43b2a109854e4852031210c0c02a4090488861054038007e0ab) a1bZ))
 (a1bU 0xeb0c40ca8e0a82ca90a6ce90e26628462c4152f0ca86420af62054c3b2a19082bb80352d0ea860249d42854bc32a19009d5089530cea4802674420dcc33a9a081274891730eca68042752215cb43aa10819d0883370eca86240ab9884d43b2a18812a460356f0ca68420ab9445d3c329a0092a4503405211140c08a409204c038007e189) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xacae8b0cea6ce42b06e42462c8286401730cea684219e2245cc33a9a090640885350eca684219d9444d3c32990a05d850534f0ca6420977140cd433a9a108630491530eca842618b92154c3b2a1081e644838034212111090c0c08a2094064038007e10b) a1bZ)
 (a1bU 0x29832b2c3a1c1ba9c13b93421309098a054bc32a1810cdf40952f0ca8640337d015cbc32a11884e490972f0ca842613924154c33aa1188346609530cea84260d198154c33aa1081c9260334cf0a864213212854bb42a118839048952ed0a84260e412154bb42a1081bfe483803241121090c10a208c054038007e16a) (a1bN a1bZ
 (a1bU 0x20c8cac646c248a46a8c2a6842018054032111210c0a2094088864050849038007e00d) a1bZ))
 (a1bU 0xc60ca0ae866c4ea6e30e42c82a4426c81530cea862410e42854c3b2a180942b08372f0ca684210f2424d43b29a010bd0611570eca68240e718155c33aa190840a4a134cf0a68043029244dbb42918a03f2485805409241110c02a208c054038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x1838832c39310aaba3123389aa091854c33a9a100ef8891530cea86205ad220cdbc32a11887025058054032091410a0c08a409206104c038007e06c) a1bZ)
 (a1bU 0xf040c8a0caace6ce8ea6c68a24622841530eca864218c60454c3b2a190861d80552ed0a6842184a2454bb42a109859288552ed0a8420765220cdbc32a10985a6505403221141088c08a409206104c038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLLR : E19B.Tree :=
  a1bN a1bTLLLRL (a1bU 0xe1082ac0ca4ad068f0c6eae490aec84628642172ed0a80642356045cbb42a18108d580972ed0a86402356015cc33aa01908d3411730cea8604234d025cc33aa19008d340552ed0a864203442454bb42a11880d108952ed0a842603442154bb42a19080cf083530eca864203324454c3b2a11880cc909530eca84260332414d43b2a19080ca611350eca84620329824d43b2a10980ca60534f0ca86420321484d3c32a19080b851134f0ca846202e1424d3c32a10980b8505221140c02a408a04c038007e288) a1bTLLLRR

set_option maxRecDepth 100000 in
private def a1bTLLL : E19B.Tree :=
  a1bN a1bTLLLL (a1bU 0xa0c704e9270cf0e8ca4a82ece2a5284ca2248601730ce8264a0196085cc33a18928065811730ce8642a0196025d4b4210829863501730ce8642a016d105cc33a0192884b421730ce8604a212d045cc33a1902884b409530ce6842a010c8854c339920a8043211530ce6428a010c824d3b40a192805f20352d0e8642a00bc5054b439a10a802912152d0e6482a00a44454b43990a2802910934cf02864a00c440cd3c3192a080608a134f0c6a4820182244d3c31aa108060889530eca86420161504d3c322990805652134f0c86a420159444d3c321928805650952f0c4a86201713054bc3192a080504a152f0c6a48201412454bc31aa108050489084c02a4090460438007e387) a1bTLLLR

set_option maxRecDepth 100000 in
private def a1bTLLRLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xf040a6c0caed08ceac68e826a4826241530eca864218fe0154bb429a10863289152ed0a842615522154bb42a1081d5688336f0ca86403601444dc3b2a1890540505403211141088c08a409206204c038007e0cb) a1bZ)
 (a1bU 0xeac5008ca8d0e6ac8b046eac68226442012d50ea864211b70055c3b292018c6b809570eca64820ea600dcbc32a0190bdd41172f0ca86420dad00d4bc32a1180b4cc0552f0ca82460d2b00cdc3b29a108468491750eca824611992154b43aa0109c424832051210c0a109408a064050838007e14a) (a1bN a1bZ
 (a1bU 0x33b2832a3c191bbaa111a288a190b054c3b2a19086f2c0334f0ca86421b99214d3c32a1900ec44838054092211110c0a0894089064052038007e06c) a1bZ))
 (a1bU 0xa0c4e8d30e2f06cae2cc8a6ea84826644200f172ca86420b47004dc33aa1810995809370cea86402656014dc33aa1908195803730eca68042655025cc3b29a100995405730eca6842065500d4c3b2a1810a5cc09530eca864029730154c3b2a190825cc0372ed0a8642088a225cbb42a189022288572ed0a8620488a20cdbc329a10822250936f0ca68240889414dbc329a0812225032411110a0a109406204c038007e209) (a1bN (a1bN a1bZ
 (a1bU 0xa0a4906aeccaeae88cf04c8462622401530eca42861a4b2054bc32892185dcc21350eca426817730454c3b2a19085cec03530eca8246170a2854bc328a19062689152f0ca428616e220cd43b2a09186264a134f0ca28641709244d43b2891a05b84838054092111210c0a4090860454038007e14b) a1bZ)
 (a1bU 0x6cecaca8b06e30ce46c642e248a648021350eca8642143c414d43b2a1900d0f103152eca864213f8c44c53b299208504309350eca824613f0c14d43b2a0901cfc3038094112210c0c20a4098068054007e0ca) (a1bN a1bZ
 (a1bU 0x103b32a33b299aa1a28b0a11908054c3b2a1908726c038054092211110c0a089408906405044a038007e02d) a1bZ)))
 (a1bU 0xe0ca808e62906cf0ca86e650ace850426ac421314eca68420564824c53b29a090159205314eca6820456480c4bd32a190815910912f4ca862405644144bd32a1881159103730cea864205aa88544bb2a118813ca09512eca842604f281544bb2a108193ca0336d0ea684205a944453cb29218813c50914f2ca482604f141453cb29208193c5038114210c0c8094064038007e1c8) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2bc1b0213b2a23aaa1ab110a0b1990804c55b2a1188669c0156d0ea4860382e0155b43a9218860b803750cea6840382d015d433a9a10860b403350eca6480382b014d43b29920860ac032091210c0a109408a064051048838007e0eb) a1bZ)
 (a1bU 0x20bb32c03b29c229a13ab90929918a0b054c33aa1900ce9805530cea682050750454c33a9a0814e7409730cea6820508d0154bc32a1908462521530eca86420d914454bc32a1098362505530cea864211412854c33aa19083bc491530cea84620dc12254bb42a091836e485221141082c02a109088c064038007e16a) (a1bN a1bZ
 (a1bU 0xe08e0ca2ece6caea2668a2424c6481530ec86a205c5a445cbc32a1900f0c909350ce8a6025c59284dbb429a010f0c485805409241121090c02a208c061054038007e08c) a1bZ))
 (a1bU 0x383429a2323b2b22ab8b40b989091a99005d433a92180b93805750cea68420e45025d433a92180b8f40552ed0a64820dfc2254bb42990a032d085530cea86420dc420d4bc32a190835252134f0ca86420d094254bc32a1908322505221140c02a089108c064049038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x80a6ececac4a8c6a4824c46a28260172ed0a86421b6e024db3c29a0906d94052111210c0c02a2094088464050849038007e04c) a1bZ)
 (a1bU 0xac68ea0cace662f0e2c8628424c84a134f0ca864217a60254bc32a190856a891530eca8462178a2254c3b2a19085de885350ec8a64035d9284d3c32a19085a04914052111210c0c02a2094064050838007e0cb) a1bZ)))
 (a1bU 0x100a8ceac9248d0a6ea2c8ec2ae487064226401350eca682404e6024d43b29a10813980552f0ca862404e50254bc32a1908139405530eca864203428854c3b2a190809ea09530eca8624027a8154b3c2a190810e8a152cf0a6842038a2454b43aa19080a888952d0ea862402a2214d3c329a1080d051134f0ca68420279424d3c329a09009e50534ed0a86420389284d3b429a10810e491350cea684202a1224d433a9a0900a84852111210c0c0294064038007e248) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2a31c3b2b929b4299942891920a0b0055c3b2a0811d2b81156f0ca640297460155c3b2a1009db9421570eca6402971d024d343aa09185230a134d0ea2846163c2454b3c2909a05bd085241102c02a209408886105044c038007e0eb) a1bZ)
 (a1bU 0x32b8311832a2b991a8bb9a089a122893054bc32a109849910552f0ca8420726440dcbc32a190840cc0572f0ca8640303300dcc33aa1018ca8a05730cea840272a280cdbb42a19084b048936ed0a84063169214dbb42a1009c5a4838094112410a09108c062054038007e12a) (a1bN a1bZ
 (a1bU 0x4c8b0eca6ea2e6ce42a28c66248401730eca68403bc9445cbc32a0901ede503530cea68421c292454c33aa18816e84838034052091410a0c08a109208c064038007e08c) a1bZ))
 (a1bU 0xc0ae68530f0a6caf08684caa68c28422640156d0e6428a0bbe1055b43981228a9d82156d0e6408a2a760455b4398822927942156d0e6028a49e5044d4339209a8187221350ce4286a061c844d433990aa025f20952ed04862a08ac80cd343a109a826914134d0e4826a05e4484d34390a1a817911152cf04862a089c40d4c3b2992082fe8c1350ec684a20b32284d43b1922882cc891084c02a0490864050448838007e209) (a1bN (a1bN a1bZ
 (a1bU 0x1832032b922313aba3123289a889185cbb42a11886b88a136f0ca24861ac9424dbc3291820ea6503803411241105088c04a109406204c038007e06c) a1bZ)
 (a1bU 0xeca0a20c8ae4c64e2ec68468268c24a1530cea86403615015cc33a9a100d80891730cea862415ea214d3c3229908574521370eca86241531414dbc32a1180d565038032411090a0c08a209406104c038007e0cb) a1bZ))
 (a1bU 0x382341ab2a413b1c1aa3b408bb18909922805cb43aa1081a5b81172d0ea8240696e025cb43aa0811a5b80536d0ea84206965044db43aa0901a5940936d0ea82046965014d343a9a10819b09134d0ea6482066c224d343a990a019b085350eca4286083a844d43b29209820ea09350eca4862083a8154c3b290a18218611530eca482608618254c3b292188218605241102c029408a05204c038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xec40a8c0ca4ae62eae628628a26484c1350cea86241a0e0254bb4229809680891530cea846035ca225cbb42a189057488534f0c8a64039f9444d43b229900d765094052111210c0c02a209406404a038007e0cb) a1bZ)
 (a1bU 0xa0c6f3048ceca86eb0ac4a6c264282840156ed06842a10861055bb42189284e981174cf08624a1085085d33c1a10a84e940952ed08246a0c94904d3b40a192835122134ed04268a12cc8254bb41a092844720352cf08246a0d44504d33c0a192832512152cf02486a12cc444d33c2190a8447103084c02a049088a06105044c038007e18a) (a1bN a1bZ
 (a1bU 0x3932b1ab2391b21a0aa099128805cb3c2290987218114032211050c0c04a089408a064052049038007e02d) a1bZ))
 (a1bU 0x29c32394143b40aba2b30b9108a1a9a005d433a9a0813c9809750cea68024f26015d433a9a010c19409750cea684030650154c33aa11883bb089530cea84260eec2154c33aa1908411083350eca86420d49424d43b2a1890352505241120c02a209408906104c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x2b9a832a2b3a12c3b111a388b2109854c3b29a0906a8c0952f0ca86421c030154bc329a0096a249134f0ca40827b912254c3b2900a1ea44858214032091050c0a1094088264052038007e0ac) a1bZ)
 (a1bU 0xec40c8a0ca6eaa42ee286628a24684c1530eca86421886025cbb429a100e0088972ed0a6824187a214d3c32a19085a05094052111210c0c02a2094064049038007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLRLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xbb2b832a1bb42b2339a9a920a191085cc3b2a1180e45805730ec8a46215d14854c3b2a1890536505730cea846218c9225cbb42a109855e4854112211090c0c02a109408a064038007e0ab) a1bZ)
 (a1bU 0x3038c2282a3b2b8b21b421c319189120a855b43a809a133d82156d0ea20684cf60455b43a88121c9380956f0ca026852450855bc32881a149141134cf0a82460dc4284d33c28a11837109134cf0a4268123c2154c3b29892047ca21530eca264811f2844d43b290a1848aa09241102c029048c060454048838007e16a) (a1bN a1bZ
 (a1bU 0xcec40ca8ae6a6ee84aa684228642c1530eca86421bb30154bc32a11886dec03530eca64281c192154c3b2a19086e24838094112051210c0a109408a064050838007e08c) a1bZ))
 (a1bU 0xe0a860ca8ad086e2f0c72ae2f0642c26448152d0ea80426bbe0454b43aa1009aef80952d0ea84206bbe0154b43aa0109a7741152d0ea840269dd0254b43aa1081a7740552cf0a86420a122454b3c2a118828488952cf0a84260a122154c3b2a1908260621350cea864206d9844d433aa11881b6609350cea842606d98154bc32a190822851152f0ca846208a14254bc32a10982285052031410a0c02a409204c038007e209) (a1bN (a1bN a1bZ
 (a1bU 0xa6ca4ec6c86caa86e824c6482a201530eca86421a9e044db43a98a106a04894212051090c0c04a2094088264051038007e04c) a1bZ)
 (a1bU 0x3b2823282a3b21b8b20b989a1189132854c3b29a108545811730cea684214ba245cbb4291a00d2888336f0ca842614f9484dc3b290a1853c509403241105088c04a209406104c038007e0ab) (a1bN a1bZ
 (a1bU 0xccca6e6c88ca8a42662a4842018054092211110c0c02a089408906405044a038007e00e) a1bZ)))
 (a1bU 0xe0c8aa272d0f0864ca88ea66a4c642482c010f72ca628407ef0055bc32909821f9805370eca426805d600dd3b428901a1f9409730cea248605d500d4c33a8219097cc21350eca804625f30454c3b2a1908172c03730eca842607d2485cbc32899201f6905730eca064827ca40cdc33a921881f449136ed0a628407d9224dc33a982109f24832411110a0a088c060454038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc2e06c0cace4cea90e84286a442a8261350eca862418ac214d43b2a188162b083730eca62841772415cc3b298a015dc903370eca28641729214dc3b28a1815ca483821411209140c08a108c064052038007e0cb) a1bZ)
 (a1bU 0x3b29402b203293b13b1c391a18a118a0a855c3b2a18814f7881350eca84603296024d43b2a190839f805350cea4682116c224d433a892183db085350cea648031dc20dcc3b292188494891750cea46820eba225cc3b28a19032688556f0ca486033e9444dbc32909a04f4505421211140c02a409206084c038007e16a) (a1bN a1bZ
 (a1bU 0x3b0211ba3a9a3a92b0919920a8b04dc3b28921871c4898114212051090c0c04a2094088264051038007e02d) a1bZ))
 (a1bU 0xe0c6a0ca8ca6ee4c8e70ec4684246228a1530eca48602f8e0254c3b292180b8b805530eca48602f850454c3b292180bdf40552ed0a84620ef22254c33aa118836e88534f0ca86420f71484d3c32a190835c5052031410a0c02a409106084c038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x30329ab392c232a13b1218aa18890054bc32a11886f6c11530eca86421bd3024d3c329a0906da49134f0ca62841b712254bc32a00996e04838034052111090c0a4092088462054038007e0ac) a1bZ)
 (a1bU 0xc64ec6ae90c86ec46e2c2a82a844601530eca648216a60154c3b299208601405530eca864217f9244d43b2a190855a4852111210c0c02a409088a060854038007e08b) a1bZ)))
 (a1bU 0x2a0cc3b032143c3b299a32b2a42b92118990803c5d32a190815dc0156d0ea806423260455b43aa18108c980956d0ea864023260155b43aa19080c9803730eca80642325045cc3b2a18108c9409730eca86402325015cc3b2a19080c940334d0ea8642056c444d343aa118815b10934d0ea8426056c414d343aa108195b10334ed0a80642323044d3b42a18108c8c0934ed0a86402323014d3b42a19080c8c0372ed0a8642056a245cbb42a118815a88972ed0a8426056a215cbb42a108195a883570eca864205698455c3b2a118815a609570eca842605698155c3b2a108195a6032210c0a409205404a038007e328) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x10ea840ac6a8ce4aca906e26c824642012d70ea8642195f0055c3b29a10858980374d0ea68043825025cb3c292188549403350cea864038230154bb42a1098548c032051410a0a409088906105204c038007e0cb) a1bZ)
 (a1bU 0xa86ed0ca0ec8a6f0a4904ea42486226c1730cea84621246045cc33aa1188349805730eca86421255025cc3b2a1180b3f405530cea684211642454c33aa1188381089530cea84260df42154c33aa190847508334f0ca86421301484d3c32a18904b2505221140c02a409088a06104c038007e14a) (a1bN a1bZ
 (a1bU 0xc6e64cae46cae86ca8082428a06421881421211140c08a409207004c02a018407e00c) a1bZ))
 (a1bU 0xca8c6f0ae906cac84eea87086c40264420214f12ca86420c4a44543cb2a19082ce90950f2ca86240b3a41543cb2a18812ce90334f0c8a6420c312845cb3aa1188250489172cea842609412145cb3aa1081a50483314eca68420c38a43cdb42a118829a288f36d0a84260a68a13cdb42a1081a9a283881411241120c40a207001c007e189) (a1bN (a1bN a1bZ
 (a1bU 0xc0ca70e8a6e6c2ec8a628a4482c401370eca68403b29244d3c32a18816ae4838034052211110c0a1094088864052038007e04c) a1bZ)
 (a1bU 0xcab0ceaecac70e82c6e868428462401530eca6842172e0454c3b29a10854780372ed0a48621722245cc33a8a1815c4883370eca62841709424dbc32988215b8503421241105088c04a209406104c038007e0cb) a1bZ))
 (a1bU 0xe0704ac0ca8ae70ecb0ce72ae28284628c417350ca86402aa6204d43b292180a33809350eca6842063e0154c3b29a1082a7411350eca68402a95014d433a9a1081b5091530eca648207f4224d433a989201a5085530eca8642084c20d4c3b2a11882668a1530eca8462064a2254c3b2a099017488534f0ca86420a89484d3c32a19082a0505221140c02a409106084c038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xb32b02b932a1ac0b121a19299208b854c3b2a190868d803530eca864218694854c3b29a1085c851152f0ca6420971140dcc33aa18905c84a1730cea68241869245cbb429180a5c44834052111090c0c08a2094088464038007e0eb) a1bZ)
 (a1bU 0xce6ecb06a8ac24f0e6c46ce2482a268041530eca8620543500cbd432a19085083210f34ca682413f0c443d4b2a0901cf23038112051090c0c20a4098068054007e08a) (a1bN a1bZ
 (a1bU 0x1030b2b0a1bb3a19a28b1229908054c3b2a1908724c038094052111210c0a2094088464050849038007e02d) a1bZ))
 (a1bU 0x30832ab421bbb2bc9321439921a89a10854c3b2a190843f421530eca864030f50154c33a9a108432891530eca846210822154bc32a19083cc521530eca84260de14154c3b2a1081b7a503530eca86421011284d433a9a108400491350cea64280f79214d433a990823e04838032091110c0c08a2094064038007e16a) (a1bN (a1bN a1bZ
 (a1bU 0x38b2bb2392a2b138a29931209898054c3b2a19086d140552cf0a86421b39285cb43a9a1086ac4858092211110c0c02a4092089060854038007e06c) a1bZ)
 (a1bU 0xec80ca0ca90e4284e8e2a42a628664c1350eca864218b50154c33aa099058c885370eca86421849444dbc32a09185fa505809221141090c02a409206084c038007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLRL : E19B.Tree :=
  a1bN a1bTLLRLL (a1bU 0x252f07228c506ca02cb06e4ec9070eca8a8604217530ca86420230e043dd32a19080883210f74ca68420220c443dd32992080883090f74ca64280220c143dd3299082088302f34d6a86420220a83cd35a9a108088290f34d6a64820220a23cd35a990a0088284f34d6a64208220a0cbb55aa19080881a12ed56a68420220644bb55a992080881892ed56a64280220614bb55a990820881839016010c0c80a4054007e207) a1bTLLRLR

set_option maxRecDepth 100000 in
private def a1bTLLRRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xec606c0c8b04e8e26e6a42a4848a62c1530eca864037cd015cbb42a118853c88534f0ca82461461414d3c32a0901dba5038032091210c0c08a2094064049038007e08b) a1bZ)
 (a1bU 0x283241b81bb2b31b93b239941090a218a855c33a82118bdb821370eca06248f860255c33a82109c77805570eca02864e35084dc33a811a0c7f411350cea86240d8c284d433a8a118463091350cea268411cc224d43b289a10446921530eca268411f2424d43b289a1046a905241102c02a108c060854048438007e16a) (a1bN a1bZ
 (a1bU 0x408c0ca2ea6e2cc64e68ca224a648172f0ca86403c2a424dbb429a010f0a485805409241121090c02a108c062054038007e04c) a1bZ))
 (a1bU 0x3830aa4319bcc29332a3a40ab19192128880534bc2a19082e5c0136d0e26a804b8e014db4389aa102e3803730eca80642765045cc3b2a19009db405730eca8642076d00d4c33aa18109d8c09530cea8460276b0154c33aa11881dac03530eca684208894454c3b29920820a509530eca862408194154c3b2a1881206503730cea68420829245cc33a99208222489730cea82640819215cc33aa09812064832091210c0a109408a064038007e229) (a1bN (a1bN a1bZ
 (a1bU 0x3832a322b323b9339290991a889a0055b3c298a106994052211110c0c02a0894088464052048838007e02c) a1bZ)
 (a1bU 0x3832a32b0b9a30a931b92918918a2a005cc3b298a10519405530cea86421459284d433a9a090514485221141090c02a089048c064050838007e06b) (a1bN a1bZ
 (a1bU 0x1060cace6ec504aec4a8624a8862152ed086a421cb12454c3b2a18817224838034052211110c0c08a109408a064052038007e04d) a1bZ)))
 (a1bU 0xe0b086c90ca2aecea90c4eac64e42462680172cf0a68402726025cb3c29a0109c980556f0ca682046f50255bc329a0091bd40534cf0a84620704224d33c2a10981c108552ed0a8642070c20d4bc32a190818690952f0ca8624061a414d43b2a19081c6621350eca86420711824d43b2a18901c4605241120c02a108c054049038007e189) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x328bb283aa39b39b320b9219a09092854bc32a180967380952f0ca862059ce0154bc32a180963340952f0ca862058cd014d3b42a190866a4a152f0ca864216f92254bc32a18905be4852211030c0c02a4092089061054038007e0eb) a1bZ)
 (a1bU 0xe6ac8b060ca8c2e62e90ec684224c64a1350eca8624133e024d43b2a19084cf805530cea6824133d0254c33a9a1084cf40552ed0a864213122854c33aa19083f6889530cea86240fda214d3c329a1084c4511350eca68420fd9424d43b29a0903f6505241121090c02a109406204c038007e14a) (a1bN a1bZ
 (a1bU 0x42ee6a84c6e2a86ca80a8c2c406421881421211140c40a209107004902c01a007e00c) a1bZ))
 (a1bU 0xad086e4c2d0ec508eacea86248a626401730cea48620f0e015d433a9a1083c1409750cea48602efd0154bb42992083b508952ed0a84260e8c2154c33aa19083bd08352f0ca86420ec1484d3c32a18903a8505221140c02a109088c064049038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x31333aa29b92b22b9aa1898a1108054c3b2a19086eb41174ed0a68241b11245cc33aa08196e24838032051210c0c04a109408a064050838007e06c) a1bZ)
 (a1bU 0x238831b83293b23b0ba129a9310aa09854c33aa19085f5811530eca864217ce015cc33aa118853688572ed0a8640370220cd3c32a09185425054032091210c0c08a2094064049038007e0ab) a1bZ)))
 (a1bU 0xc10ea4872f0a46eca86ea90c50a48c28264201750ec6820a4526085d43b2190288f3811750ec8604a23ce0255bc321882914944156f0c6840a23cd0455bc31a01288f3409530ce6842a032c884d43391a0a808f211350ce4628a023c824d3b41a10a80b520334d0e8642a032c5054b439920a808f11152d0e6428a023c4254b3c2190a80b5103350eca4862051a284d3c31a920810289134f0c6a842040a2254bc312a1881464c1530eca648204092454c3b29a108102489084c02a4090460452038007e288) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x303a11abb232b9a329ba129a108b10804d43b2892185cac21530cea4268172b0454c3b2a1908520c03730eca4826175a445cc3b2980a15d0903370cea84621759284dc33a81a095d0483805409241121090a088c060454038007e0eb) a1bZ)
 (a1bU 0x2caca2af0848cae6ae6cc84e860404622172ed4a684211c1225cbb529a09047048572ed4a682051c120c3cd329a1084703090f34ca682411c0c143cd329a081470303811441281120d00a408a06101c007e0ca) (a1bN a1bZ
 (a1bU 0x64c4cac84ca8e42ae62a08068264c1805441301090c80a409206085102a01c007e00c) a1bZ))
 (a1bU 0xc10a86ce690ecac6a50e28ec502248a64201314eca42860c232054bc329a0812f8c21350eca86024be30454c3b2a19082fac03530eca86420bb28854c3b299020afca05530eca64208ba280d4b3c2a19081e08a152ed0a684209e22454bc3299020a8888552f0ca6420875a20cd3c329a0902ec51134f0ca46802bf1424d3c329180a2e850334cf0a862409e1284d3b429a0901e0491350eca46802a21224d43b29180a1d64838094052111210c094064038007e249) (a1bN (a1bN a1bZ
 (a1bU 0x2332b23a9a329baa12b899920890054c3b2a19086c380336d0ea82641b012255b3c2a1018ea04834112051090c0c04a109408a064052038007e06c) a1bZ)
 (a1bU 0xea608ac0c88ea4aceec484c826422a61530eca864216ce0454c33aa19085b180572ed0a6842167a245cc33aa190858a88572ed0a8460365220cdc3b2a18905a6505403241121088c08a209406104c038007e0cb) a1bZ))
 (a1bU 0x610a8ecca2f30cae26a8c4e64ac424886201370cea02864806084dc33a8821920181136d0ea20468a2e024dbc328819223b805370cea02648a25084dc33a8819228941134ed0a82460a1c284d3b428a11828709134ed0a42860a142254c3b29a108216a21530eca8642085a8454c3b2a1908252a05530eca682407e24854c3b2a18901f8911530eca8624089a4254c3b2a189020e905241102c028c060854048438007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x6ce06c0ca8e24e270ea8424a884a62c1530eca86421a14284d433aa1009e3d083750cea860439c2215cc33aa1081d78883570eca864039d9424dc3b2a1009de8503809405211140c10a409206204c038007e0cb) a1bZ)
 (a1bU 0xec4ae2c0e4b04a88e6d04c26826a604821172eca842614218145cbb2a1081d0860356f2ca824614214155bcb2a0901d08503821409241180c10a809404c032007e08a) (a1bN a1bZ
 (a1bU 0xc80ca6ea4cece46684a24c2a2681350eca68403c892454bc32a19087184858054092111210c0c02a4091088862054038007e04d) a1bZ))
 (a1bU 0xca0c8e0c906f0c8ae4c8e4b0642a84226152cf0a846210ab0454c33a9a10842cc0952f0ca486030a2445cb43a90a01c20903530eca84621021884d43b291a00b98609530cea28640fb1814d3b4292180b4849152cf0a46820d612254bb428a19032a4858054032111090c0a408a054038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x8ecaec8ca68cae682a46c68242401530eca86421bfd0254c3b2a190869d40372d0ea62841b01225cb43aa18906a04838112051210c0c04a409088a061054038007e08c) a1bZ)
 (a1bU 0xe6c0840ca8c24e2c88ce6a8422e664a1350eca864216bd015cbb42a11885cc885370eca86421879444dbc32a0918618505809241121090c02a209406084c038007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLRRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x1231ac3a322ba8ba13b0a8b189921005cc33aa1908647409730eca68421841445cc3b299208604509730eca8420773140d4c33a9a100da0491530cea648038312254bb42a0901d8c4838032111410a0c04a089208c064038007e0eb) a1bZ)
 (a1bU 0xe8c4ca8e0ca70ceec688eb02a64628241350cea6802501e024d433a9a081407805350cea680252a5024d433a9a0814a940552ed0a864212322854c33aa1908364889530cea86240d92214d43b2a1908496521350eca86420cb9424d43b2a189032e5052211030c0c02a1094064049038007e14a) (a1bN a1bZ
 (a1bU 0x822832c33993a8b119a13290b98a05cc3b29a100f0c911350cea68421b41244d3b42a09186b24858054092111410a0c02a088c064052038007e06c) a1bZ))
 (a1bU 0x3aba2c32b21bc3b10b0a29429b92188990054c3b2a1810af9409530eca86402be50154bc329920829090952f0ca64280a424154b3c2a19082ee8a152cf0a64820a7a2254b3c2990a029e885350eca864209e9884d43b2992081e2609350eca64280789814d43b2990821e460334cf0a86420779284d33c2992081d448934cf0a64280751214d33c29908223a4838032111210c0c10a4054038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0xc8620ca4ece8a4ec2624a4ac88261530eca86421ace024db43a990a06b04854112211050c0c02a109408a064050838007e04c) a1bZ)
 (a1bU 0x3a93338322a8bab920baa0989a111b05cc3b2a189057140972f0ca86421555014d33c29a09052c49152d0ea864214c92254b43aa189055a4852411110a0c02a089048c062054038007e0ab) a1bZ))
 (a1bU 0xe0c840ca8e90a6c50684eb0a84ea264262c1530eca680248f60254c3b29a08123d805530eca682048ed0454c3b29a0091d5409530eca682047550154b3c2a19082388a152cf0a8462072a2254b3c2a10981ca885350cea864208a1884d433aa118817c609350cea842605f1814d343aa190823651152f0ca864208494254bc32a1890212505241121082c02a109404c038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xeaca84ca8c8aa6ec2e846604820c6421750eca86421938644c533aa118864e189530eca8426196061344dd2a1180e4c183805481211140c08b008c06405202a007e08b) a1bZ)
 (a1bU 0x2c3023b2b293c3a3b219c3a91a1089188054c3b2a10984fb105530eca842073ec40c54bb2a1908504c81750eca8624135b015d43b2a18814d6c03750ec8a6043322285cc33aa1018c04885730cea8402701220cdc33aa1908492489370cea84062cf1214dc33aa1009b3c4838094112210c0a1094064052038007e16a) (a1bN a1bZ
 (a1bU 0x3b012b989a3a3a9232919928a0b04dc3b2a0901f1a4838034112211090c0c08a1094088464052038007e02d) a1bZ))
 (a1bU 0xe6c2ae6c0ca84ea42e7086e8a442862c1350cea86025006024d433aa1881401805350cea86204ffd044d433aa1809391409350cea86204e450154bb42a11883fc88952ed0a84260ff2214d3c32a19083c4511350eca86420dc9424d43b2a18903725052031210c0c02a109406404a038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0xeaca4ecac66c8ac8e842668422a01530eca86421bee084dc33a89a106e44894112051090c0c04a4091088262054038007e04c) a1bZ)
 (a1bU 0xeac0c8a0842c48ce6e6286824264eca1530cea6824185e025cbb429a100e1488972ed0a6824184a214dbc32a1900e10509405241121090c02a209406104c038007e08b) a1bZ)))
 (a1bU 0xd0a4eea68ca4ec80eca6ec46a8730426804220f14d2a864205842843cb5291a080f50890f2d4a462803d42143cb52918820f5083750d2a86420582285cbb5291a080f488972ed4a462803d2215cbb52918820f488356ed2a68420581244dc352992080f4489370d4a642803d1214dc352990820f44830f6d2a68420580a43c5b52992080f4288f16d4a642803d0a13c5b52990820f4283811441300d00a406201c007e208) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x39b039832a32391a439b1290a10b18a854c3b2a1908665421530eca864217ad00dcbb4291a08660889730cea4860371a20cd43b2a09905fc521350eca62841979424d3c329810a5285038112091050c0c04a2094064049038007e0eb) a1bZ)
 (a1bU 0xe6c0a8c60ed108eae42642ae24a84268c152f0ca8624137e0254bc32a19084df80572d0ea84621172425cb43aa109845c90552d0ea842072aa40d4c33aa1188494609530cea842612518154bb42299084c84a152ed0a846210012254bb42a1098400485403241121090c10a208c054038007e14a) (a1bN a1bZ
 (a1bU 0xec6e0cae8d0c50e84a864a24a22861530eca86421b222154c3b2a1900f1088334f0c8a4621c49284d43b2a19086b64858114032211090c0c08a4092061054038007e08c) a1bZ))
 (a1bU 0xea6ca8ec0c8aa2e82eb0e8684224664c1350cea86420cfe014d433aa190833d409350cea86420ced0154bb42a19083388a1530cea86420cda214d43b29a108334511350eca86420cc9424d43b2a1908330505241121090c02a089406204c038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xcacc8ae4caaec4e824286286a640172f0ca86421b4d024d3b42a19086cc49156d0e8a4603b29224dc33a29180ec64838032111410a0c04a209088c064052038007e08c) a1bZ)
 (a1bU 0x232b23831ba93a2c11ba2990909a0b054c3b2a19085dd811530eca8642176e00d4c3b29a108556891530eca648216522254c3b2a1908526883350eca64821759224d43b2a19085d04834212051090c0c04a2094064051038007e0eb) a1bZ))
 (a1bU 0xe0a2d060a8ce6ac870a4eae26504842628c17314ca20648ac6204dbc328821199182136f0ca02846646044d3c328821923580534f0ca02846ad5084d3c3288211ab541152f0ca20864b0d0254bc32a09901a70a152f0ca2864069c244d343a90a181b708952f0ca426808fc214d43b2920981f88a1350eca842607e2244d43b2a189020e885530eca48620b118854c3b2a11882c4611241102c02a089405044c038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc8864c8aea6e6c2264ec264a0ca248112f4ca68241a4444543cb2a1900e8f1038094212050c0c80a4092061054038007e04b) a1bZ)
 (a1bU 0xca8cf0a88e6c4ad0e26ea2c64282a406152f0ca8246143c4854c3b2a0118d0d103512eca86421420c844d3b2992084f6309134eca64281408c154c3b2989024f23038054092110c0c20a4098068054007e0ca) (a1bN a1bZ
 (a1bU 0xccc6ec8a4c8ea464a26886a2420136d0ea86421c99245d33c2a0091f284838034052111090c0c08a2094088464052038007e04d) a1bZ))
 (a1bU 0xeb0c40ca8c90e68acc8aa64e62846224012d50ea842611570055c3b2a091832580372f0ca60482d7d045cc3b29a100b65405730eca48260c5d00d4c3b2a1810c50c09530eca84620c7b00dcb43a9a09044e491750cea62841129224dc3b2a1081c444832211090c0a1094088464052038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0xaecac6e6ca84cea48842648622a01370cea68241b112455bb4298a106ba4894052111090c0c02a4092088462054038007e04c) a1bZ)
 (a1bU 0xe64c8c0ca82eaea8482682a264e46c172f0ca684038d6015cbc329a10863340972f0ca6840378d014d3b429a10856849134d0ea864217f9224d343aa18905344852411110a0c02a109088c062054038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLLRR : E19B.Tree :=
  a1bN a1bTLLRRL (a1bU 0xd0b2e860e6b084e8ca92f06ace8c7024426200f174ca684204170055c3b281a10901821570eca846023ae0155c3b2a11880eb8034f72ca468203d5205d3b42a18108b5409750cea6480223d015d433a9920808f403350eca864202f42854c33a91a080c1089350cea462802bc214d433a918820af08334f0ca402863db044d43b29a1008e6c05350eca6842039b00dd3c32921880fe911750eca426803ea415d43b2909820fa903370cea68420381244dc33a992080aa489570eca624802992155c3b2989020a6483211140a088c064052038007e2c8) a1bTLLRRR

set_option maxRecDepth 100000 in
private def a1bTLLR : E19B.Tree :=
  a1bN a1bTLLRL (a1bU 0xa050ec28730ece72ca5084b2ec2aca90e68242014d70ea864201f700535c3aa190807b881570ec2a08641660455c3b0aa019059809570ec2a86041660155c3b0aa19005980372f0ca806420e5045cbc32a181083940972f0ca864020e5015cbc32a1908039403530eca864200ec2454c3b2a118803b089530eca842600ec2154c3b2a108183b083530eca806420e30454c3b2a1810838c09530eca864020e30154c3b2a1908038c0372f0ca864200ea245cbc32a118803a88972f0ca842600ea215cbc32a108183a883530eca864200f18454c3b2a118803c609530eca842600f18154c3b2a108183c60372f0ca864200f1445cbc32a118803c50972f0ca842600f1415cbc32a108183c503241120a209404c038007e3c7) a1bTLLRR

set_option maxRecDepth 100000 in
private def a1bTLL : E19B.Tree :=
  a1bN a1bTLLL (a1bU 0x2b24e70eca332850ec6ed028a10eca4a84c2806421530eca8642009b205d43b2a1908022c21750eca6842008b045d43b299208022c09750eca6428008b015d43b299082022c036ed14a86420072285bb4529a10801c8916ed14a64820072225bb452990a001c8856ed14a6420807220bdc352a190801c4a0f70d4a68420071243dc3529920801c488f70d4a64280071213dc3529908201c4830f52ca86420098e043dd32a19080223210f74ca68420088c443dd32992080223090f74ca64280088c143dd3299082022302d16f4a86420070a8345bd29a10801c290d16f4a64820070a2345bd2990a001c284d16f4a64208070a0c33dd2a190801c1a10cf74a6842007064433dd29920801c1890cf74a6428007061433dd29908201c1839016010c0a4054007e406) a1bTLLR

set_option maxRecDepth 100000 in
private def a1bTLRLLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xeca0a6c0cae4d04e88c6e826448262a152ed0a6482178a2254c33aa118854c885370eca86403811444dc3b2a1180d66509405209141090c02a409206204c038007e08b) a1bZ)
 (a1bU 0xec60caa1086cd02e6f0a26ec842a264481530eca864211850254bc32a1900c5e921350eca68420e518454c33a91a0840e609350eca46280f61814d33c2a190833e4a134cf0a68420d51244d33c29a10831a4858052211110c0c02a4088854038007e10a) (a1bN a1bZ
 (a1bU 0x33ab032a39a939aa1391a288a190b054c3b2a19086eac05530eca64281ae92154c3b2a1009ee44838034112051210c0a109408a064050838007e06c) a1bZ))
 (a1bU 0x283b4194a023b32b411b92413a30909a09a855b439021a8a03821570ce8246a0a7e0455c3b20992823d80956d0e8264a0a251055b43a019289d7421350ce6842a05d4884d43398a128267211350ce6248a05ec8254bb41a10a81f920334d0e8264a0914504d3439a10a818512134d0e6248a06244254b3c1a10a821b10352f0c486a20b1a2854c3b192a082cc891084c02a4090460451048838007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0xca8a6ca8e84e8c2e642c24680c426a10f52ca68241a4c444bc532a188168f1038094052210c0c80a4092061054038007e04b) a1bZ)
 (a1bU 0xecaa2e6130cb0e8eca6ac7226248804421570eca684214118255c3b29a090504605570eca6820541180cdbc32a190850450936f0ca86241411414dbc32a1881504503841411221180c20a809104c034007e0ca) (a1bN a1bZ
 (a1bU 0xcc0ec6aeae8e8a6a8462682424c156ed0a82641c91225d433aa180971a4838034112051090c0c04a409108a062054038007e04d) a1bZ)))
 (a1bU 0x3832a03a9b39a2acc23191c38ab0c39098a13054c3b2a1908171301530eca846205648254c3b2a1098159205530eca8420656480cd3c329218815910934f0ca48260564414d3c329208195910374ed0a864205bb025d3b42a189016ec0574ed0a862045bb00bc54b2a19081283210f34ca684204a0c443d4b2992081203090f52ca64280480c143d4b2990821203038114210c0a4098068054007e1e8) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2b9c30120b2a293a29a3aa093399908043dd32a1188667c01370eca86403976014dc3b2a109855d80374d0ea84063975025d343aa099055d40352ed0a806439730454bb42a190855cc032211110c0a089408a064052048438007e0eb) a1bZ)
 (a1bU 0x30b82b383229c3212bb43992992a09218854bc32a18904dd09152f0ca8402737c20dcbc32a1810ce291172f0ca806433824254c3b2a1900cd4611370eca804633598154bb42281894cc4a172f0ca86205029244dbb42a0118c0c485805409241120c02a208c054038007e12a) (a1bN a1bZ
 (a1bU 0x406e0ca4cee2a88e2c862ca2a4846152ed0a86025c5a245cbb4229810ed288534f0c8a6205c59444dbc32a1900ed25098094052111410a0c02a409206204c038007e08c) a1bZ))
 (a1bU 0x3b29b3a9832a38b1b3c18ba20909219284d3c32a190838780534f0ca86420e15024d3c32a190838340552f0c8a6420ce22854bc32a190834e891530eca86420c7a214d43b2a1908380491350eca86420df9224d43b2a190837c4852211110c0c02a0894064052038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x23b2bb213aab23a1329909209898054c3b2a19086d7409350eca68403b31245cb3c29a09069a4858052111210c0c02a4091088862054038007e06c) a1bZ)
 (a1bU 0x22832b3a2ba3391c193a193090a18a854bc32a190857e891530eca84621792224d43b229180d724a134f0ca86421671244d43b2a190852e4858052111210c0c02a2094064050838007e0ab) a1bZ)))
 (a1bU 0x342cb8a02a3b83129b42a412b421b39189920854c3b2a1810933809530eca864024ce015c53b291882131481530eca682044bd0454c33a9a08112d409530cea680244b50154c33a9a1080d1091530cea6482027c2254c33a990a009f085530cea8642036420d4c3b2a1908124921530eca8642047a4254c3b2a189011e905530eca86420429484d43b2a19080e8511350eca84620399424d43b2a10980e6505530eca86420329284d43b2a1908090491350eca84620239224d43b2a109808e485221140c02a108c064038007e2a8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x23c3101bb32a2a39bb3921a8892909804b5c3aa1018e4bc0156f0ca608256d6044dc3b29a010db580972cf0a8426163d00d4bb42a0901d8ec05221141084a409208826085104c038007e0ab) a1bZ)
 (a1bU 0xc7048ecab0e6ec68ce4ea2ca228644801750eca84603266045cc3b2a1188393805730eca86421005025cc3b2a1180bfb405530cea68420f542454c33aa1188335089530cea84260c642154c33aa1908361083350eca846212d1424d43b2a10984b2505241120c02a089408a06104c038007e14a) (a1bN a1bZ
 (a1bU 0x8ced0a846e8ca4ea86a6c244862201530eca26841b094254c3b28a011ea6503730cea62481b09215cc33aa0901ea64838034112211050c0c20a1094088864038007e08c) a1bZ))
 (a1bU 0xa08730ce2ececa8ea4cac430ea844286620174ed04862a0bf6085d3b4121828ae9809750d24860a2bdd405d3b41218a81e744174ed06842a0a45045d3b41920289ed40952ed08642a0a8c9054bb41218a82d522152ed02648a0a84824d3b4118a282c520352cf08642a06b45054b3c1218a81b912152cf04682a090c4454b3c0992281ab10934cf04628a085c40d4c3b2a19082cc541530ec8a6420b894454bc32291882c6509084c02a109048c06044a038007e249) (a1bN (a1bN a1bZ
 (a1bU 0xc8caec88aca6ee8c6a64262844201530eca86421add0454c3b2a19086b940574ed0a68421ac1245cbb42a0109ea24838032211090c0c08a1094088464052038007e08c) a1bZ)
 (a1bU 0x2a439b2b3423aaa3bb2990a0991908055bc3291a00d7f80556f0ca468215b50154c33a9920856308952d0ea642814542154b3c2a1908551083241120c02a089408906105084c038007e0ab) a1bZ))
 (a1bU 0xa0ec28530ecd0a6ec30e6a8c90a846624200d14f2a8642095f004dc33a9a0109c7809370cea6840271e014dc33a9a1081c7803730eca86042665025cc3b2a1900999405730eca8642066500d4c3b2a1810a40c09530eca864029030154c3b2a1908240c0372ed0a68420832225cbb429a09020c88572ed0a6820483220cd3c32a190820a50934f0ca86240829414d3c32a188120a5032111210c0a2094064049038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe0b086ca8cae286ea82ce422c466840156f0ca862419fe0255bc32a190867f805750ec8a62419fd025d43b22990867f40552f0ca684219f42454c3b2a1188563089530eca8426158c2154c3b2a190866b083241120c02a209108c06105404a038007e10b) a1bZ)
 (a1bU 0xcea900ea80cac4ec8e68506c62446282a1370eca648213fe204d43b2a19084a7811370eca84620e86014dc3b2a1180ba1803350cea684212c42454c3b2a18903e1085530eca86204f8420dd433a92188464891730eca26840d9a215cc3b289a01366883570eca462814194155c3b291882506503421209140c08a409206104c038007e18a) (a1bN a1bZ
 (a1bU 0x6c0a8e6c6cf08e6ac842628442a136d0ea82641c612255c33aa180971c4838034112051090c0c04a109408a064052038007e04d) a1bZ))
 (a1bU 0x3832a2c313238b09922bb9b21189a0a9004d433a9a009413809350cea6820504e014d433a9a009405409350cea682050150154bb42a190837088952ed0a86240dc2214d3c32a190841052134f0ca86420d79424d3c32a189035e5052031410a0c02a409106104c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x10ec60ca86ecc6e68e2a648c82424a1530eca86421bfb0154bc32a11886b2c0352f0ca82461bf1214d43b2a19086be4838114092051210c0a409088a061054038007e08c) a1bZ)
 (a1bU 0x303422aba331213a9b9a3192a08918804d43b2a1180e1cc11730eca86421832445cc3b2a09815a490334ed0a64821841224d3b42a0918602485805403221141090a088c064052038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRLLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2c32ab439aa3230b98baa09909921005cc3b2a1908618521730eca68421461445cbc32990a057050552ed0a842614b92854bb42920985f6491409221141084c02a109088c064038007e0ab) a1bZ)
 (a1bU 0x2a34383b13c31aaa3429c2920919a0908043dcb2a1908489c01370eca86402ec6014dc3b2a19083b180372f0ca86402f95015cbc32a19083e540352f0ca68042ecb0254bc3292180bb4c0552f0ca48620ed300dcc33a92188486489350cea68241199214d433a9a0814664832091110c0a2094089064052038007e16a) (a1bN a1bZ
 (a1bU 0xcc2eaec4e8c6308e46846a26a4280152f0ca86403c2a2454c3b2a1900ef488334f0ca86421be1244d43b2a19086f64858054032111090c0c08a4092062054038007e08c) a1bZ))
 (a1bU 0x100c460ca0ae86c62ec6f0b0ec248a22464816f12ca28064b9d2054c3b29a108293421530eca864207bd0254c33aa19082dd0a152cf0a4682080c2254c3b2a188129f08372f0ca68420ba2425cc3b29a010ad2611570eca48620a918255c3b2920982b460572cf0a86042721285cb3c29a0109ba49172cf0a486206b9225cb3c2918209b2485805241110c02a208c054038007e1c9) (a1bN (a1bN a1bZ
 (a1bU 0x200b9bab2893aa1923b1291b0a09805d433aa0901ea380936d0ea86205a85044db43aa0091e9f4052031210c0c02a109408846405084a038007e06c) a1bZ)
 (a1bU 0x2b4239ab33b8ab2a1a8b908992219005d3c329209853d80574f0ca682414ed024d33c29920851708952d0ea642814cc2154b43aa1908525083241120c02a109088c060454049038007e0ab) (a1bN a1bZ
 (a1bU 0x2ec4686a2ac4a6c4842c6a82018094032211110c0c04a109408a064052048838007e00e) a1bZ)))
 (a1bU 0x3832182a30313aa133bb0aac0ba0a918921854c3b2a18109f1809530eca864027c60154c33aa19081df0a1530cea846207542254c33aa10981d508572f0ca846207aa425cbc32a10981ea90572f0ca6820479240dcc3b29a10818c609730eca682406318155bc32a18811be4a156f0ca684026c92255bc329a0109b2485403241110c10a208c054038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x23904202b18bb39a2c0b989b292b20904d43b2a190863b0a1350eca862418a4215cc3b298a105da905370cea624814812155c33a91a00dca483803411209140c08a108c064052038007e0ab) a1bZ)
 (a1bU 0xeb04c6a20ca8ceacaee906282468c2641750eca846033ee045d43b2a1180cf98057134ca864033dd205cbc32a190849b40972f0ca84602e1d0154c3b29a1083f7091530eca64820cd42254c3b2a1098331085530eca864211cc20d4c3b2a11884c04a1350eca84620ea9224d43b2a0918324485241120c02a209088c061054038007e18a) (a1bN a1bZ
 (a1bU 0xc02ecaa2cea8ca8a862484646201750cea86421c730155b43aa1900f1ac038114092051030c0a409208886105404a038007e04d) a1bZ))
 (a1bU 0x3b1ab42a0322b8b38b221bc21089199284d433aa1908355805350cea86420f5d024d433aa19083ad405530cea86420f522454c33aa19083d2885350eca86420ee9424d43b2a190836a5052411110a0c02a089406204c038007e0ea) (a1bN (a1bN a1bZ
 (a1bU 0x31b3239b2a1933a99290a11a08a8054c3b2a19086f540574d0ea86421b61245d33c2a0109ee24838032111090c0c08a4092088462054038007e06c) a1bZ)
 (a1bU 0x213ab281bb3ab323aa3998b12188a9054c3b291a085f740552f0ca864215212854bc329a10855a4912111210c0c02a4090888460854038007e06b) a1bZ)))
 (a1bU 0x100ae4ae70c6ac2ece84704ecb2c4a228648021512eca6482056482544bb2990a0159205512eca6420856480c53cb291a0815910914f2ca4628056441453cb291882159103512eca8642054a88544bb2a1908130a09512eca862404c281544bb2a1881130a0314f2ca6842054944453cb29a10813050914f2ca682404c141453cb29a0811305038114210c0c4098068034007e1c8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x29ba3283b19399c33a1331092098a285cc3b2a1180da7805730eca846037f5045cbc32a1900e1b409730eca846037dd014d33c2a190860849134cf0a84621641224d33c2a109858e485241121082c02a089108c062054038007e0eb) a1bZ)
 (a1bU 0xe4acca6e0ca8c5082cef02626828464a1350cea8624131e024d433aa19084c7805530ec8a624131d0254c3b2299084c7405530ce8a64213122454c33a29908338889530ce8a6240ce2214d43b2a19084c4511350eca86420ce1424d43b2a18903385052111410a0c02a409206204c038007e14a) (a1bN a1bZ
 (a1bU 0x26caec8caec6a86e2a48c68242401530eca86421c450154c3b2a19086c9403730eca84621c39285d33c2a19086a44838112211090c0c08a4092088461054038007e08c) a1bZ))
 (a1bU 0xb0ed0ecae0ca90a84a46f2e8466284622c152f0ca68420c462054c3b2a1908301809530eca86240c060154c3b2a188130180352d0ea48620a2c2254b43a9209828b08552d0ea48206a2c20dcc33aa118828a889730cea84260a2a215cc33aa1081a8a883530eca48620b098254c3b2920982c2605530eca48206b0980dcbc32a11882c250972f0ca84260b09415cbc32a1081ac2503411221140c20a409104c038007e209) (a1bN (a1bN a1bZ
 (a1bU 0xe0c8ac6824c26a884c642482aac60156f0ca84621b2e015d43b2291886cb405241121090c02a209088c06085404a038007e04c) a1bZ)
 (a1bU 0xe846ac0ca90e8eac84cec2a6482246172f0ca6842171e045cbc32a1890529409730eca684217150154b43aa09905bc4a134cf0a846216d12254b43aa0918524485241121082c02a049088c061054038007e0cb) a1bZ))
 (a1bU 0x3812b032a322c399c0bc33938b220989192854c33aa189029d809530cea86420a760154c33aa1890275409530cea864209d50154bb42a190827289152ed0a8642073a2254bb42a18901ce885350cea86420a59844d433aa1908176609350cea862405d98154bc32a190826252134d0ea864206d1424d343aa18901b45052411110a0c02a209404c038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3bc1b832a3a92342a9431a931a0a118854c3b2a180968a891730cea86043952214d43b29a09068851134f0ca864217a1424d433aa18906824a1530eca86421881244d43b2a19085f04898094052111210c0c02a2094064038007e0eb) a1bZ)
 (a1bU 0x80ec64b12eccaca262e48c8a224a68640156ed04682a10ce1055bb41920a843780974cf06482a10cd085d33c11a0a843740952ed08462a0ec4904d3b41218a83ab22134ed04268a0ea4824d3b42190a846b20352cf08462a0eac504d33c1218a83b112152cf02468a0ea44254b3c1a10a846b103084c02a109048a06045104c038007e18a) (a1bN a1bZ
 (a1bU 0x381a32aa13b2a9a2a09b309190805cc3b2a1098728c058094112051210c0a109408a064050848238007e02d) a1bZ))
 (a1bU 0x2bb2a3a9c3b312938b38c2a09a1109a0054c3b2a190843d805730eca486030ba245cc3b29920841a885730cea6280507220d4bc32a19083ca521530eca84260dd14154c3b2a19084124a1350cea68420e41244d433a990a038a4854032091110c0c08a2094064038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x8cca0c908f0e2ea4824a64682a6c174d0ea86421b292855b3c292180eee4894052091210c0c02a2094089064051038007e04c) a1bZ)
 (a1bU 0x33832b2a1b9342ba22b11a909208b9854c3b2a190862b421530eca864218a500d4c33a82109dd0883370eca42861651424dc3b298821526503811205141088c04a409206104c038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRLL : E19B.Tree :=
  a1bN a1bTLRLLL (a1bU 0xeca5128e6a704ec30a48ce10eca6ca68428604212cf14a68420204244b3c52992080810892cf14a64280204214b3c52990820810836d0f4a68420202245b43d2992080808896d0f4a64280202215b43d299082080883530eca86420220e053cc32a190807a3214f30ca684201d8c453cc32992080763094f30ca642801d8c153cc32990820763036d4f2a864201b8a85b53caa190804c2916d4f2a84620130a25b53caa109804c2856d4f2a84206130a0c33d4aa190806e1a10cf52a8642013064433d4aa118804c1890cf52a8426013061433d4aa108184c183821501240e009404c007e307) a1bTLRLLR

set_option maxRecDepth 100000 in
private def a1bTLRLRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x32a30bba1a90a9a313b29209a99308054c3b2a190863d805730cea8642167a245cbb42a0918530885730cea826056ea20cd43b2a10985d45054032091110c0c08a209406404a038007e0ab) a1bZ)
 (a1bU 0x3829b032a1a33baa2b943a119209188ab04d433a91a00c79809350cea46802e26014d433a91a00c77411350cea46802fad0154c33aa11884748a1530cea84620e922254c33aa118831c88534f0ca864211c9484d3c32a1908362505221141082c02a409106084c038007e12a) (a1bN a1bZ
 (a1bU 0xc2ac8ecc624e6ec4a48a66482a201530eca86403c2e0155b43aa19086dc4854032091110c0c08a2094089064052038007e04c) a1bZ))
 (a1bU 0x3281a392bc21b3c098b24343aa0921b289054bc32a09181e108552f0ca8240678420d4c3b2a10982dec05530eca84206b7b00dcc3b2a1810ada891730eca80264b72215cc3b2a0091adc883350eca84620961824d43b2a109819e605350eca8420667980cd3c32a118825a50934f0ca84260681414d3c32a10819a0503809411221140a409204c038007e1a9) (a1bN (a1bN a1bZ
 (a1bU 0x104282ca86ca8c8e6b06e4ac080644221750eca68421a586454c3b2a190867a189530eca862419e86154c3b2a188167a1838114413010a0c80a209406105202c007e08b) a1bZ)
 (a1bU 0x64eca8a844d0eaae86d08ec60c82624021370ec86a421448a455cb3aa19084bc289572cea862412f0a155cb3aa18814bc28356f0c8a64214486845b4ba9a1084bc18916d2ea682412f06145b4ba9a0814bc183881421241110c10a209407004c007e10a) (a1bN a1bZ
 (a1bU 0x10c0ac2e6e8a2e6828a64684a42c136f0c8a6421c812154bc3229900f2a4838034092111410a0c10a209088c064052038007e04d) a1bZ)))
 (a1bU 0x283a31c34390abb242b2a391b2290a1899005cb3c2992009b380972cf0a846206be0155bc329a1009b141156f0ca684026bd014d33c29a1081a909134cf0a824606942154bb42a19081a708352f0ca8462065a4254bc32a0990184905350eca864206b1884d43b2a19081aa605241120c02a108c054048838007e169) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x39b013832a3419ab91bb2a28918b10a054c3b2a1900e71405530eca864219c500dcc33aa1890660885730cea8620598220cd3c32a118866c521370eca82641749414dc3b2a09815d25038112411090a0c08a209406104c038007e0eb) a1bZ)
 (a1bU 0x310328323a98bb29b3bc10aa1a889192054b3c29920846108952f0ca862053ac20dcbc32a11884ec909730eca860432f9885d43b2a11884a0609570eca86241289815d43b2a180940c4a1750eca48602fc9224d433a92018bf4485805411241120c02a108c054038007e12a) (a1bN a1bZ
 (a1bU 0xccaeec6ca8ae4ec86a8a46246228018114212051090c0c80a4092061054038007e00c) a1bZ))
 (a1bU 0xad086ec8c70e4ca8ea6e64824462a8201730cea48620d66015d433a9a1083af409750cea48602eb50154c33a992083a7089530cea64280e8c2154c33aa19083a508352f0ca86420ea94854bc32a19083a8505221140c02a409088906104c038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xc8ce0ca4e6e4864ea4a6262a882c1530eca86421ba60255b43a9a0906da4914032051210c0c04a109408a064050838007e04c) a1bZ)
 (a1bU 0xce0c6a0ca90ae28eceac2264a8842461530eca846217bb0454c33a9a100d6c891530cea648036b22254c33aa0901d3c883370eca68403791444dbc32a19085d45058054032111410a0a409206084c038007e0cb) a1bZ)))
 (a1bU 0xaf0c80490ed08d2a62c8aa82ef0ca6642264010d52ea86420517004db438a1a8114380536d0e286a4050e00dd3c32810a193f421730eca8460247d015cc3b2a118811f4032f50ca684204f32054c3b2982108d8c11530eca680422730254c3b29218089ec05530eca4862027b00d4c3b29a108116891730eca648203f22254c33aa09900f8885530cea826043e220d4c3b2a190811c521530eca468203f9424d43b28a1900fa505350eca286043e940cd43b2a19080ba4a1350cea486202f12454c33a91a080b0489350eca286402b9214d43b28a1810ae4832091110c0a2094064038007e308) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2b423932bb2b92b1a9a39898a12108055bc32a1081dd7809570eca862054e60155bc32a1081dc341156f0ca8420747d014d343a9a10855309134d0ea648216fc224d343a9892054f085241102c02a109408a06205084c038007e0eb) a1bZ)
 (a1bU 0x283239c00b3b2b8b1233c1939091a218a855c33a809a145b821570cea2068516e0455c33a88121cb1809370cea20684e6d084dc33a809a139b41134ed0a82460d94284d3b428a118365091350cea42861234224d43b2909a0452921350eca2468114a444d43b2909a048a909241102c02a048c060854048438007e16a) (a1bN a1bZ
 (a1bU 0x30b2b3999330a3922a29192188a8054c3b2a19086d7805350ec86a421b39244dbb42a190869a4854092111210c0c02a4091088862054038007e06c) a1bZ))
 (a1bU 0xe0ca6ecaca68cf0250a64ea62ec284468021530eca84620c1d0254c3b2a1098307405530eca84206c1d00d4c3b2a19082f1109530eca86240bc44154c3b2a18812f1103714eca86420c08c453dc32a11882b03094f70ca84260ac0c153dc32a1081ab03038112210c0c20a4098068054007e149) (a1bN (a1bN a1bZ
 (a1bU 0x283a0bb32b29aa31b891b1892209005d433a9a08169b80536d0ea68205b05024db43aa18816af4052031210c0c02a089408906405104a038007e06c) a1bZ)
 (a1bU 0xe0c8650acca2e4c8aea26a226488640174f0ca864216b6015d3c32a19085ab40974f0ca864036a50154b43a9920859b08952d0ea8426152c214d33c2a1908591083241120c02a109088c062054049038007e0cb) a1bZ))
 (a1bU 0x1b0bc032bb832a21c33b293992292a09418854c3b2a0990283811530eca86240a0e0254c3b2a1908275091530eca846209d42254c3b2a1081a7708372f0ca864029fa445cbc32a1180a7e90972f0ca842609ea414dc3b2a1810a70611370eca806429c1824db43aa08192644a156f0ca860246e92455bc32a01891ba489405241120c02a208c054038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x24ae8c0cace6ead0864e6a8c2468421350eca68241a260254c3b29a00968089152f0ca684215922254bc329a09065288534f0c8a64039f9284d43b2a19085824894052111210c0c02a2094064051038007e0cb) a1bZ)
 (a1bU 0x6ce0ca8c70ace2e6c504286428e6248a1350eca8402742c40cc53b2a0990508c81530eca864212fb045d43b2a19083d0c03750eca86204eda245d43b2a1810b56885750eca84206d5220cdc33a9a009418491570eca86402fb92255c3b2a1009be84838094052110c0a4092062054038007e14a) (a1bN a1bZ
 (a1bU 0x6c0ca4ec8aeec4848ac2682a246174cf0a86421c89245cbb42289817204838034052091210c0c08a409108a062054038007e04d) a1bZ))
 (a1bU 0xec60c8a60ead0e486a2ea2e42a484268c1530eca864210ae015cb43a8992042290552d0ea2640907240cd43b29a1083ae611530cea84260c99814d33c2a19084044a134cf0a684210592454bb42a10983de485403241111088c08a208c054038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x2bb2b8b329b209c2a20991a10928054c3b2a190870380356ed0a82641b992255bb42a1810e9e4834112051090c0c04a409108a062054038007e06c) a1bZ)
 (a1bU 0xe0ca8cace84c8a86cea6464264282a0172f0ca82461865025cc3b2a09905fb40552d0ea864215292254b43aa1890548485241121090c02a089048c062054038007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRLRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xa6c690eacc4a2ae4ce2628c4468a201530eca846219250454c3b2a1908647405730eca68403819445cc3b2a0990602505730eca8260589940d4c33a9a10860e491530cea862416592154c33aa18815984838032091410a0c08a109208c064038007e10b) a1bZ)
 (a1bU 0x3b241031a0329b3a39b43aa198a928a09054c3b2a19084a5821730eca8462128600cd43b2a1180bf90a1530cea684211e42154c33a8a101bd9083730eca6480326a425cc3b298a01374903370cea64803241224dc3b2a1081b2a483411209140c04a108c064052038007e12a) (a1bN a1bZ
 (a1bU 0x2bab33a3098b2ab9a0a191920a90054c3b2a1900f0d80574d0ea86421b392855b3c29a1086b04854032091210c0c08a2094089064051038007e06c) a1bZ))
 (a1bU 0xca70e0ca60e490e6cb02ce8ed02428286a41714eca82064bdd205cc33aa19082f5411530cea68240bcd0254c33a9a100a81091530cea648027b42254c33a9a090291085730eca86024bb2485cc3b2a1180ae8909750eca86042b49485cc3b29a0092ae511530eca64820a91424d43b2990822a6503750cea860429c1285cc33a9a00919e491730cea46820629224d433a9908218c483803221140c04a108c064038007e209) (a1bN (a1bN a1bZ
 (a1bU 0x2ba1233b32a13b20a89b09299a10055b3c298a106af4052111210c0c02a049408886405084a038007e02c) a1bZ)
 (a1bU 0xe0c8acab06ee2cacece686422864480172f0ca6480359e015cc3b299200d65405530eca86421589284d33c2a1908532485241121090c02a209088c060854038007e08b) a1bZ))
 (a1bU 0x13b2a22b38ba32ac21bc28b33a1809990090454bb291a08225409152eca6842088501454bb29a100a2140372f50a68420892445cbd42a118822090572f50a8460288240bb5c52a19082242a0ed714a48620880a13b5c5292180a20283881241120c40a087004901c007e129) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2821c13bb32aa123abb29b0a190899005d43b2a091863980574f0ca82461755045d43b2a109855940934d0ea8624146c244d33c2a118858708934cf0a842614b42154b43aa19085bd083241120c02a089108c06045404a038007e0eb) a1bZ)
 (a1bU 0xeaca8ea10c8c8e4aec64c6ea2468604221570eca248613f1824dc3b2901a0cf260336f0ca428613f14255bc32811a0cf2503809411241180c20a809404c030407e08a) (a1bN a1bZ
 (a1bU 0x18832b43b9ab930ba09292b198a054c3b2a109871e4858094112211050c0c02a109408a064050838007e02d) a1bZ))
 (a1bU 0x8ce08ecaeac8e64d0ae6c8a446a226240152f0ca42608e3440dd3b42992083f4c09570cea86402fcb00dcc33a91a00be6a09730cea64820f8a815d43b2a18813d8a0356cf0a48602fb9244dbb4289a013ea4838214052410889108c062054038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x823032ab9c3b0bb1aaa31918910a05cc33aa19086de88572ed0a84603bb220cdbc32a10986f6505811403241121088c08a209406104c038007e06c) a1bZ)
 (a1bU 0xd0e2c6b08e4c8c24c68e6a44a82260152f0ca6802583e0254bc329a08160f80552f0ca6802584d0254bc329a08161340552f0ca864218212254bc32a18906084852211030c0c02a409108a061054038007e0cb) a1bZ)))
 (a1bU 0x3832a234a8c3acb141a32a9a342390909990804354baa190816dc0136d0e2a8064546024db438aa18115180536d0e2a864054600dcc3b2a1810925409730eca86402495015cc3b2a19081254030d72ea864205ab2054c3b2a01908cec11530eca860423430254c3b2a19008d0c05530eca8642034300d4c33a9a108164891530cea864203f22254c33aa18900fc885530cea862043f220cd43b29a10816851134f0ca864203f9424d3c32a18900fe50534f0ca862043f940cd433aa190815a4a1530eca864203092454c3b2a19080c0489530eca862403012154c3b2a18810c04832111210c0a2094064038007e328) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3a9b33832a392baa3a11a10918a89b05cc3b2a1900e61811730eca864035ee015cc3b2a1900e5f40972f0ca8460377d0154c3b2a118865c4a134cf0a846217e1224d33c2a0918522485241121082c02a209088c061054038007e0eb) a1bZ)
 (a1bU 0xae30cb00ec870ece6caca8e6842846421530cea6804336e0254c33a9a100cdb805530cea682053650254c33a9a0094d9405530eca684213114454bc329a10833450952f0ca68240cd14154bb42299084c44a152ed0a68420e012254bb429a090380485221141090c02a109208c064038007e14a) (a1bN a1bZ
 (a1bU 0xec6c0c8a6f10ae8e26284a6a8442c1530eca86421c350155b3c2299086ce4a1730cea86421a61215cc33aa1900efc4838032091210c0c08a2094089064051038007e08c) a1bZ))
 (a1bU 0xec6a8a4e0ca82cf0ec4e28682426c46a1350eca68420c6e0154c33aa189031b409530eca86240c624854bc329a090316905350cea68420c61244d3b42a19083164892411110a0c02a088c060454038007e0ca) (a1bN (a1bN a1bZ
 (a1bU 0x4aca0c8e2cacea2e8268c4826a64174cf0a86403b29244d3b42291886ca4894032091410a0c04a209108c064052038007e04c) a1bZ)
 (a1bU 0xa8e2ca0ec8c4f0c8e84264c482626a1530eca8640375e0454c3b2a1900d3b805530eca864037050254c3b2a1900d1d405350eca84621549224d43b2a19085224852031210c0c02a409088a061054038007e0cb) a1bZ))
 (a1bU 0x3282bb1c39caa2b9b2c31311c3a109908a054b43a9a090279091530cea6802475c20d4bc32a19082bec21530eca68204aeb00dcc33aa180929c8a1730eca864028f2225cb43a92009a02883530eca682409c1844d43b29a010a2e605350eca6802462980d4bc32a189026c52174f0ca842608c9415d3c32a180918e503805409221140a409104c038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x22ba328b32a3b1910ba1899311a820854bc329a08168f1118034092050c0c10a4098068054032007e02b) a1bZ)
 (a1bU 0xeaecae0ca8ce50862c650c264282846a1530eca8602538c4854c3b2a1900ced109730cea6820538a245cc33a9a010cec885570eca86042f41484dc3b29a100cd4511730eca64208e7940d5c33aa1810cd44a1370cea68402f412454c33a9180a39e4838034052110c0c08a2094064038007e14a) (a1bN a1bZ
 (a1bU 0x2b032a921a3a9399a39090aa18b04d3c32a19087244858054092211110c0c02a0894089064052038007e02d) a1bZ))
 (a1bU 0x3b29c032a1c23932a239bab110a1908a8043cdb299082449c0156f0ca0826511e085cc3b29809235d411730eca68240d8d00d4c3b29882136ec09530eca62804c730155b43a9a010c4449134ed0a20865111224d343a810a1c424852091050c0a4091088262054038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0xe06e0caae48e2ae84c86c4a42c826172ed0a86403ad220cd3c32a09186b65058054032091210c0c08a2094064049038007e04c) a1bZ)
 (a1bU 0x8c0ac0cb0e4aa6cec4e6642a842628152d0ea48621874445cc3b291a0862ca09750eca648038a280cdbb42a19085ec4858054032210c0c2094089064050838007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRLR : E19B.Tree :=
  a1bN a1bTLRLRL (a1bU 0x381c12b032a33c2a198c3a31438c32208919285d43b2918820f5881730eca682043ce025cc3b29a0090f3805530eca682043c50454bc329a0810ef40952f0ca680243bd0154c3b29a1080e309152f0ca846202a42254bc32a10980a9085530eca864202dc20d4bc32a19080cc8a152f0ca846202622254bc32a1098098885530eca864203b1884d43b2a11880ea609350eca842603a98154bc32a19080e851152f0ca864203994254bc32a18900e6505241120c02a109404c038007e268) a1bTLRLRR

set_option maxRecDepth 100000 in
private def a1bTLRL : E19B.Tree :=
  a1bN a1bTLRLL (a1bU 0x22cc3b08329c391a4c3b1a4aa4ac2bb0a11890805b54baa1908075c0156cf0240a861760455b3c09282185d80956cf024a8061760155b3c092a1805d8032f74ca864201bd205cb43aa019082f41172d0ea860420bd025cb43aa190082f40572d0ea864200bd00d4bc32a190806b09152f0ca846201ac2254bc32a109806b08552f0ca842061ac20d4bc32a0190840c1152f0ca860421030254bc32a1900840c0552f0ca8642010300dcc3b2a1908072a11730eca846201ca825cc3b2a1098072a05730eca842061ca80d4bc32a190806c51152f0ca846201b14254bc32a109806c50552f0ca842061b140d4b43a299080664a172f0ca864200b1245cbc32a118802c48972f0ca842600b1215cbc32a108182c4832211409208c064038007e3e7) a1bTLRLR

set_option maxRecDepth 100000 in
private def a1bTLRRLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc206a0caa4ece8a28ec4864a42c8261530eca862058848454c3b2a1810df320572cf0a864037ba224db43aa188163c5038034091210c0c04a2094064049038007e08b) a1bZ)
 (a1bU 0x3b28c03212a439b2a21b3b109920a990804b543a9a108471c01570eca86402eae0155c3b2a19083ab80372f0ca68043045025cbc3292180bbb40572f0ca48620eed00d4bc32a1900b4ec0552f0ca86420d3b00cdb43aa190846e489570cea862411a12155c33aa18814684832211110c0a0894089064052038007e16a) (a1bN a1bZ
 (a1bU 0x80e6cecca2e8e26c8a4a22a466840172d0ea64803c26014dc33a91a00f094052211110c0c02a409088a060854049038007e04c) a1bZ))
 (a1bU 0x391b2c329b832a0c33c1a40bb1a089219285d43b2a18812d3809750eca86024b4e014dd432a18812d9481570eca8620496d0455c3b2a18811a1409570eca860246850154c33a9a108241091530cea846206a42254c33aa10981a9085530cea8642085420d4bc32a19082d490952f0ca86240b52414d43b2a1908194491350eca864205e9224d43b2a189017a485221140c02a108c064052038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0x3028b3a32bba89319c3931922892188044d3b2a0811e94c81350eca8460388b0454bc32a1908622c09530eca864038422454bc32a1180dac88952f0ca8640369a20cd43b2a19085ac49134f0ca84621841224d43b2a11885a64858054032091110c0a2094064052038007e12b) a1bZ)
 (a1bU 0xf0a860ca88ce6a70e8d070ecc4226442014d70e8a642144f004dc3b2a1810cc3809370eca8640330e014dc3b2a19084c3803730eca86043315025cc3b2a1900cc5405730eca8642131500d4bc3229810cc4c0952f0c8a64033130154bc32299084c4c03730cea684214412454c3b2a19084b8489530eca862412e12154c3b2a18814b84832211110c0a109408a064052038007e1ca) (a1bN a1bZ
 (a1bU 0x21832abb3b13929b909b212898a05cc33aa1900f264838034052091110c0c08a2094089064052038007e02d) a1bZ)))
 (a1bU 0xca9072cecea86ca86e4f0a8629024a24060421530cea864205b28854c33a99208144a09530cea642805128154c33a99082144a0334d0ea684205b1444d343a91a0814450934d0ea46280511414d343a91882144502f14d2a86420468a83cd3429a108166290f34d0a84620410a23cd342a1098104284f34d0a84206410a0cbb542a19081661a10ed52a68420468644bb542921881041892ed50a48260410614bb542920819041838114213010c0c8094064007e248) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x28234398bb2a0abaa29b390a3191908055bc329a0095e780956f0ca6820579e0155bc329a08156f40956f0ca680255bd0154c33a9a10866b09134d0ea46821544224d343a918a0551085241102c02a109408a06205104c038007e0eb) a1bZ)
 (a1bU 0xe6c0ca80c690ec4668cf08e4a8424262a152f0ca684033ae0154bc329a1084eb80352d0ea2648139a4154b43a899024e6903350eca684211918454c33aa1098366605530cea84206d9980cd33c29a1084b049152ed0a84260f812154bb42a1081be0483421241111088c08a208c054038007e14a) (a1bN a1bZ
 (a1bU 0xeee0ca8c2e70cae8626482a2a8c641530eca68421c594454bc32a18096d050352ed08a6421c59285cbb429a0816d04838034052111210c0c08a2094089064038007e08c) a1bZ))
 (a1bU 0xca0e8caca8eec8506d0e68464284262a1350eca86420e4c2854c33a91a00b99089530eca84620e73045cc3b292180b8291174f0ca86420dd2414dc3b29a10833a491570cea64820d512255c33a91a00b26483803405211140a088c064052038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x488c0cac8e6eca8e66a2c46a22841530eca86421b7e044dbb42989206dc4854092211050c0c02a409088a061054038007e04c) a1bZ)
 (a1bU 0xa8e0ca0c8eec66e2828ec24c668424a1530eca864217b50854bb428a1905a489136f0ca62841629424dbc32a1018db6503803205141088c04a409206104c038007e08b) a1bZ)))
 (a1bU 0x10122608a6ece0ca8eca468b0c4c6f048a24621530eca846204ee0454c3b2a190813b80952f0ca684204e44454bc329920813910952f0ca842064d440d4c3b29a00912ca11530eca608244b28254c33a9882112ea0552ed0a8642034a2854bb429a1080a089152ed0a648202822254bb42990a00de88536f0ca86402351484dbc329a1008a451136f0ca64802291424dbb42a08119124a136ed0a680243c9244dbb42982090f24894052210c0c0294064038007e248) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe0ca8b0c64e22ac86aca44268426c8010f52ca6824193f0055bb429a09052d80374cf0a864214b500d4bc3299020d50c09350eca468035430154c3b290a18514c032051090c0a409208906105404a038007e0cb) a1bZ)
 (a1bU 0xe8b0c0ca8f0ac68f108ec86a64226442010f72ca684212ef004dc3b29a100cb5805370eca684212d600dcbc329a100bf740572f0ca68420fdd00d4bc32a1810c96c0952f0ca84602dfb0154bc32a118837ec0356cf0a864212e1285cc33aa118846e489370cea68241139214dc33a9a08144e4832091210c0a2094089064051038007e18a) (a1bN a1bZ
 (a1bU 0x68ca6ce68ca68caca82a0408442261821441301082c80a409106205042881c007e00c) a1bZ))
 (a1bU 0x301c22b829bbb2a241b13b3b1421090a18a85cc53290821b0388172f0ca420869be085cbc3289021a6f81172f0ca204869be024dbc3290821ab742136f0ca24086add044dbc3288121ab740952f0ca8426070c2854bc32920981c309152f0ca4286070c2254bc32990a0261085350eca4862089a284d43b2a1188226891350eca8642089a2254c3b2921882ca621530eca84620b298454c3b2a19082ca609241102c02a049405044c038007e229) (a1bN (a1bN a1bZ
 (a1bU 0x3832a32291ba9b13a310998a93208055b3c298a106bd4052211110c0c02a049408886405084a038007e02c) a1bZ)
 (a1bU 0xd086ca0e8a64e8eaa4e8a42482626c1530eca826416360254c3b2a099058b405530eca86241621244d43b2a189054a4852211110c0c02a409048a060854038007e08b) a1bZ))
 (a1bU 0x3b218c2ba30329c3b43b21c3aa29091a1085d433aa1881271809750cea860249c60155c33aa188126f411570cea862049b50255c33aa180926d405350cea864209ac2454c33aa1188183089530cea8426060c214d3b42a190822d083530ec8a642097a4854c3b2a1908244909530eca86240912414d43b2a1908268511350eca86420999424d43b2a1890266505221140c02a108c06404a038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xca0e240ce90cb0862ace6642a88c6241530eca86421a130454c3b2a1908682c03730cea860259fa245cbb4229810e6e88572ed0a840275da20cdc3b22988167e51136f0ca864039b9424dbc3229081d765038094052111410a0a409206204c038007e10b) a1bZ)
 (a1bU 0x3811a2c30c1b2909a9341ba2b092a218804dc5328811a505881570eca02684e160855c3b2881a1385811570eca2048727e024dbc32881a14fb42136f0ca026853ed044d43b2a091835f0a1350eca28460d7c244d43b290a18411089350ec8426a123c214d43b2909a047c8a1350eca246811f22454c3b290a1848a889241102c02a049406085044c038007e1aa) (a1bN a1bZ
 (a1bU 0xc26ca46c8c2a848a4642ac862018032411110a0c04a109208c062054048838007e00d) a1bZ))
 (a1bU 0xe0ca8caca506e8eca84ee86c6248462201530eca482070860154c3b28990241f411730cea26409075025cc3b29188241b40552f0ca86420e914454bc32a118832e50952f0ca82460c714154bb42a11883fc4a152ed0a86420d792454bb42a109835c4852031210c0c02a1094088864038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x303383aab9baa09baa29a10a1189305cc33aa0981700883370eca26841bf9424dc3b28a0196fa503821411241105088c04a109406204c038007e06c) a1bZ)
 (a1bU 0xcaec6a8ec2ec64f0ac2424864826a01530eca8642188e0154bc32a1908612891530eca864217ea2154c3b2a1900dfc88334f0ca864216a9244d43b2a19085a44854032111090c0c08a4092062054038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRRLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x60ca0c8e6a64ece2702e482c4a426a8172f0ca4820790240cd433a9a100db0611530cea64281511814d33c2a1900e3c4a134cf0a684037c92454bb42a1098628485805403241111088c08a208c054038007e0cb) a1bZ)
 (a1bU 0x303892c02a3b2a0c31b391b41a19090a2855b43a809a13f982156d0ea20684fe60455b43a88121bff80936d0ea20685265084db43a809a149941134cf0a82460cbc284d33c28a11832f09134cf0a4286125c2254c3b298920452a21530eca2648114a8454c3b2909a048aa09241102c029408846045084c038007e16a) (a1bN a1bZ
 (a1bU 0x383283a39332b9b39921a909188aa054c33a82109f00883370eca42861bb1424dc3b2988216a6503811421205141088c04a409206104c038007e06c) a1bZ))
 (a1bU 0x3040a0328229bc131baa3b439329298a19085bc4b2a08192f1481530eca84620a0d0454c3b2a1908283409530eca86420a742454c3b2a118829d089530eca84206bbc20dcbc32a1810aec91172f0ca80642bb2425d43b2a18092ae611750eca80624ab9825d43b2a08192b660574ed0a82046991285cb3c2a18109bc49172cf0a806426f1225cb3c2a08191be485805241120c02a208c054038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0xc8c8eacc846ea4e6c624a4a826201530eca86421a9d0854c3b2a19086a940374ed0a86043a79285d433a892186a24898112051090c0c04a2094088264051038007e08c) a1bZ)
 (a1bU 0xc0ac8ec8e66ac6ea8ec866a824244201530eca24861513084d433a909a0546c1172ed0a864214e2285cbb4282190d2a883370eca482614e9444dbc3298920542505809403241121090a049406084c038007e0cb) (a1bN a1bZ
 (a1bU 0xe4cc4ae86ac8ca82482a6642018054092211110c0c10a089408a064052048438007e00e) a1bZ)))
 (a1bU 0x38312b44a9929c23b2a12b1993b1a08a10804353caa1188211c01370eca846025ee014dc3b2a118817b80374ed0a4208683d025cc33a99200993405730cea6482064d00d4c33aa0190a04c11530cea8640268b0154c33aa19081a2c03730eca86420832445cc3b2a0990208905730eca8260482240cdbb429920820a48936ed0a86420819214dbb42a1900a06483241121090a088c062054038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x10b2b832a39b228c32b99ab212188905cc33aa1900e79805730cea864219e600d4bc322918866c52152f0ca842617014154bc32a1081dc050372ed0a84261979215cbb42a1081e5e4834112211090c0c08a109408a064038007e0eb) a1bZ)
 (a1bU 0x303c229aba3ab312b23c291b09121898805cc3b2921884f98057314ca682053f5205d3c329a10849d40974f0ca48602e0d0154c3b29a10833909152f0ca64820eec2254c3b2a1098317085530eca86420d9420d4bc32a19084b44a134f0ca84620d09224d3c32a1890340485221140c02a109088c064051038007e16a) (a1bN a1bZ
 (a1bU 0x8042ca2acc6846ac642e6a8842018094032111210c0a2094089064050848438007e00d) a1bZ))
 (a1bU 0x10068ecaacad0508eec848aec4282646201730eca24680fb6045d433a9a0903eb409730eca86420f7d0154c33a9a0903d3091530cea64280cc42154c33aa190835d083530eca82640ea14254c3b2a0918340505241120c02a049408886104c038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x30b33aa193318b92292299aa0890054c3b2a19086f940572d0ea68421af1215cb43a9a0816e64838032091110c0c08a4092089062054038007e06c) a1bZ)
 (a1bU 0xc8b06e8caec8ac46e4ac4242a668201570eca864036860155c3b2a1900e07409570eca864218150154b43a992085ff08952cf0a8426156c2154b3c2a19085f9083241120c02a089408906205104c038007e0cb) a1bZ)))
 (a1bU 0x3832a344aa1aa4bc1932139bb2a9bb190890805343caa1908167c0156ed024a08651e0255bb4092a0194780556ed024a86051e00dcc33aa18108cd409730cea86402335015cc33aa19080cd40352ed0a8064249b0454c33aa18108e2c09530cea8640238b0154c33aa19080e2c0352f0ca86420592445cb43aa11880fc90972d0ea842603f2415cb43aa10818fc903350eca864205798454c3b2a19080e0609530eca862403818154c3b2a18810e060352ed0a864205692854bb42a19080bc48952ed0a862402f12154bb42a18810bc483241121090a208c054038007e2e8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x401b23ab213ab22b9228b90a8991a30055c3b298a0159981156f0ca428076360155c3b298a01627421570eca42807735014d343aa11885f90a134d0ea48621824244d343a891a05b5085241102c02a209408886105084c038007e0eb) a1bZ)
 (a1bU 0xe6ca6eca0ca8f062f0f082c28428446a1350eca6824134e024d43b29a1084d380552f0ca8624134d0254bc32a19084d3405530ec86a4213122454c3b29a108458889530eca68241162214d3c32299084c44a134f0ca86421161224d3c32a18904584852211110c0c02a4092061054038007e14a) (a1bN a1bZ
 (a1bU 0xe0a862cca62c48aca44c24a688260156f0ca86025b3e0255bc32a18816cf805750ec8a6025b3d025d43b2298816cf405241121082c02a209108c06105404a038007e08c) a1bZ))
 (a1bU 0xe62e0ca8a86cf0a86ec84b064ec40c826421714cea86420c1a825c533aa1890306a05714cea86204c1a80dbcb42a19082ea8896f2d0a86240baa215bcb42a18812ea88334ed0a68420c41245cc33aa19082c0489730cea86240b01215cc33aa18812c04838115012210c0c2094064038007e149) (a1bN (a1bN a1bZ
 (a1bU 0xce6e0cae4aeace4c2684a4c282861530eca86421b460254b3c229900ecc4a14052211110c0c02a4092089060854038007e04c) a1bZ)
 (a1bU 0xea6c8c0ca8e4a84f08e682446a226c172f0ca84621736025cbc32a190859340534cf0a68241619244d33c2a18905484852411110a0c02a209048c060854038007e08b) a1bZ))
 (a1bU 0xa0d0e84ec908eca8ca8a6ca704e626422401570eca84620ad60255c3b2a11882a58053750ca28406acd2055c3b2a118822f411570eca8462062d014d43b29a1081a3091530cea648205dc2254c3b2990a0173085530cea864205f420d4bc32a11882aa909530eca82640a82414d43b2a19082424a1350eca86420711244d43b2a18901aa485241120c02a108c060854038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x403282a3b339a9b13bc31219289098a054c33a9892068ca0534f0ca864216c94854b43a918a054650552d0ea4620972940cd33c2a19085f44a152cf0a482617b12154b3c292081e2a483803411221141088c089108c064038007e0eb) a1bZ)
 (a1bU 0x32aa3a41303b2a3a18ac38918920931a854bc32a189050f40552f0ca8620543d00cbc5329a1084fe3114f12ca842613d8c153c4b2a1081cf63038112091210c0c20a4098068054007e0aa) (a1bN a1bZ
 (a1bU 0x190329a39ba3a91b229098aa10b054c33aa1810f284838034112051210c0c04a109408a064050838007e02d) a1bZ))
 (a1bU 0x42a2b39ac3b39440ab3140b90a189920054c3b2a1908441805530cea846030ba2854c3b292188426891530cea2684106a214d3c329a108384511530eca68240db1414d433aa19083f84a1350cea68420f992454c3b2992083d84854092111210c0c02a0894064038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x80ea0caa6eae8446e8c642a42682c1730cea64821c12225cbb4292180f00883350eca82641bd1484d43b298a106d45098114032091050c0c04a2094064049038007e08c) a1bZ)
 (a1bU 0x3a302a032a3ab391a9b39190a90b18a054c3b2a190862f42172ed0a468215ea224d43b2a09905fa521350eca62841579424d3c329810a5265038032091050c0c04a2094064049038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRRL : E19B.Tree :=
  a1bN a1bTLRRLL (a1bU 0x22bcc30843b129c23b2a43b28a2b211189908044dd32a11880b3c0156d0ea240862b60255b43a91a0089380556d0ea4682024e00dcc3b2900a18ad411730eca6840224d015cc3b29a10809340352d0ea648202c4424d3c32a09180af10534f0ca824062bc40cd3b42809218acc2134ed0a8460224b014d3b42a1188092c0374ed0a864202c2285cb3c2920980ae88572cf0a482062ba20cdc3b2921880b0611570cea248602b98155c33a892018ae6032210c0a4091054048838007e268) a1bTLRRLR

set_option maxRecDepth 100000 in
private def a1bTLRRRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x8ecaad0e8a6c46e8e84a64c2482620172f0ca486217e9445cc3b28992055450552ed0a482614c12454bb428921854c489421211141084c02a209088c064038007e08b) a1bZ)
 (a1bU 0xa0d0e8206ecac26ced0484f046482826a136f0ca02468f660855b43a82091be380936f0ca064291e60155b43a80a193ed42156f0ca026851fd044d33c2a189031d0a134cf0a268411d4224d33c28992034d085530eca8426111a884d43b28921847ca09241102c029408906045084c038007e14a) (a1bN a1bZ
 (a1bU 0x29b2813233ba932ba20b11920a89854c3b2a19086f780336d0ea86421c192455b3c2a0118ee24834052111090c0c08a2094088464052038007e06c) a1bZ))
 (a1bU 0xab2ba4192b239b2b8b41a423b281a109008543cb2a11882e490950f2ca84260b9241543cb2a1081ae490334f0ca68420b4124353cc2a1188210488d4f30a8426084121353cc2a1081a10483134eca68420958a444d3b2a1188224289134eca84260890a144d3b2a1081a24283881441221110c20a407001c007e169) (a1bN (a1bN a1bZ
 (a1bU 0xc0ea42e8ac6a642ca828668a44c20172cf0a86241a6e014dbb429a10869b4092211110c0c02a4092088861054048438007e04c) a1bZ)
 (a1bU 0x1064e8a0ca2ec6e2aad0e8a4226c4681530cea68241486025cc33aa118851c8a172ed0a26841462224dc3b29209851e511405241121090c02a049406084c038007e08b) (a1bN a1bZ
 (a1bU 0x6ecac8ca4e86ca284862a46201805409241121090c10a209088c060454048238007e00e) a1bZ)))
 (a1bU 0xa90e24cb00ec86a68ee4cb0aecc6248642172f0ca86402786025cbc32a18109e180572f0ca8642077d045cbc32a18109dd40972f0ca864027750154bb42a11881db08952ed0a8426076c2154bb42a19081d9083530eca864207198454c3b2a11881ac609530eca842606b18154bc32a190819451152f0ca846205e94254bc32a109817a505241120c02a209408904c038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2421bb032933ba443b129a9090aa09854bc32a1908677811530eca864219d60154c3b2a190863289152f0ca8642157a2154bc32a1900e5e883350eca864219b9284d3c32a19085424854032091210c0c08a2094064051038007e0eb) a1bZ)
 (a1bU 0x2c0a329a2bb43aa29a0bbb2198130811085d43b2a19084f0621174eca846212d98145d3b2a1180cb66032ed74a864212f064433d5aa11884bc1892ed74a86421210614bb5d2a1900c84183841481211120c08b008a05402c007e0ea) (a1bN a1bZ
 (a1bU 0x3010b2a9a09b32121892b29920805cb43a9a090718c058094032051210c0a409108a060854049038007e02d) a1bZ))
 (a1bU 0x80caef0c46aecc3082e904ac46226a840152f0ca68024f360254bc329a0813cd80552f0ca68024f2d0254bc329a0813cb40552f0ca86420eca2854bc32a19083a488952f0ca86240e92214d3c32a19083c44a134f0ca86420ef1224d3c32a18903bc4852031210c0c02a1094064051038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0xc048ee6ca2c6c48e2aa2624a886401730cea84603bc60155b3c291a00eef4052111210c0c02a2094088864050849038007e04c) a1bZ)
 (a1bU 0x302bb2321ba32bb2129399289a1890804d433aa1180df4c11530eca864217c300d4c3b2a190858091152f0ca8420750240cdbb429a100de649136ed0a84621759214dc33aa1900d384838054092111210c0a4088862054038007e0eb) a1bZ)))
 (a1bU 0x70b2ac86f0e8b0cec252c48b062ae28442601530eca8264053e0454c3b2a189014f809530eca8642053e014d43b29a108137111350eca648204dc424d43b2990a0137105730eca862044ba845cc3b2a098112ea09730eca820644ba8154c3b2a108194ca0352ed0a6842028a2454bb42992080a288952ed0a6428028a2154bb42990820dc88336f0ca68420369444dbc32992080da50936f0ca64280369414dbb42a188114849136ed0a82604521224dbb42a08191484854032210c0c2094064038007e288) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x39a81a832a133b2399b93309212098a84d43b2a19085f140572ed0a684035ba245cbb42a118851e885350eca86421949444d43b2a189052e5058092111210c0c02a2094064048838007e0ab) a1bZ)
 (a1bU 0x31b8233aabb228b4310c39a110a298918054c3b2a1018b5b085530eca84026d6c20dcc3b2a19084bec05730eca864032fb00dd3c32a1018bca90574f0ca84026f2a40cdc3b2a190847a489370eca84062f99214dc3b2a1009be6483809411241120a108c062054038007e12a) (a1bN a1bZ
 (a1bU 0xe2ca4ea82ae48caca80684c6204261881421241108c40a089107004902a01c007e00c) a1bZ))
 (a1bU 0x3c21b022c3133aa1b2a21ba99438929890803c5cb22990830dc01370ce8a604297e024dc33a29900a5f805370ce8a642097e00dcc3b2a1810a5f409730eca8640297d015cc3b2a190825f403530eca806429830454c3b2a1810a62c09530eca8640298b0154c3b2a1908262c0352ed0a86420c2a2454bb42a190829888952ed0a86240a622154bb42a1881298883370eca86420c29444dc3b2a1188298509370eca84260a61414dc3b2a1081a985032111410a0a409206204c038007e269) (a1bN (a1bN a1bZ
 (a1bU 0x3832a32b91a31b2b290919920a8a004db43aa09906c54052111210c0c02a089408846405084a038007e02c) a1bZ)
 (a1bU 0xc08e6aae6cc8e4cea8e4648a622c4201350eca846216cb0454c3b2a1900daec05730eca864216aa445cbc32a09185a4905370cea84621631214dbb42a1900d98483803409241121090a088c062054038007e0cb) a1bZ))
 (a1bU 0xbb033a9a1b13c39a2ab13c4a2b22918908054bb429218828908952ed0a48260a242154bc329a108294c2152f0ca86042a4b0254bc32a1900a92c05730eca84620a42825cc3b2a1098290a0552f0ca862049694855bc32a1900a3250956f0ca860428c94155bc32a188123450334d0ea862046f9284d343a921809b248934d0ea480626c9214d343a92081a1c4838034112211409108c064038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x1332b1c3a0ab32393a98a98a0a1910054c3b2a189068b409530ec86a4219f94454bc32a1900d7e50952f0ca8620579940d4bb42a190867e4a172ed0a684215b1225cbb429a00956e4838032111210c0c04a2094089064038007e0eb) a1bZ)
 (a1bU 0x1040caa70e8ce83102cecae82ca6468241530eca860430ed0254c3b2a1900c3b40552ed0a846210ca2254bb42a1098432885530eca84620eb98254c3b2a10983ae605530eca8420719180d4bc32a11883c050952f0ca84260f014154bc32a1081c7a503803241121090c10a209404c038007e14a) (a1bN a1bZ
 (a1bU 0x3012b2a9a29b23121892b09920805cb43aa1908724c058094032051210c0a409108a061054048838007e02d) a1bZ))
 (a1bU 0x2133b2bb4ac1aa41a0b38928a9899210054c3b2a1900c37805530eca846030bd0254c3b2a1180c3540552f0ca68420f914454bc32a19083ba50952f0ca86240da94154bb429a10834e49152ed0a86420ed12254bb42a189034a4852111410a0c02a089208c064038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0xe0cace84cee6d086e46a84242862a1530eca68421b0a2454c3b2992086ea889350eca64821a71224d43b2a19087004838034212051090c0c04a2094064051038007e08c) a1bZ)
 (a1bU 0x39b01b832a23391ba3931a90a10b18a854c3b292188625421730cea28461732245cbb4290a18560889350eca846217d9484d3c3291a085de5098052091110c0c02a2094064048438007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRRRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc06a0ae8cce42e308c4ae26a4848c26152ed0a8460391a2254bb42a1881648883530cea846216c18254c3b2a10985b260552f0ca846218714254bc32a1098630505805403241121090c10a209404c038007e0cb) a1bZ)
 (a1bU 0xe4c0ca8c0a6e50e64d0aaec48a2642628152f0ca684032be0154bc329a1084af80372ed0a486212aa245cbb4290a1841c88572ed0a4280707220cd433a9a108492611350cea64280da1814d433a9908236860334d0ea642811d9414d343a99082476503421241111088c08a209404c038007e14a) (a1bN a1bZ
 (a1bU 0x82b0323b13992b398a1ab11188aa054c33aa189069c885530cea86205bfa20cdc3b2a09906c25058114032091410a0c08a409206104c038007e06c) a1bZ))
 (a1bU 0x392383228139ab412a8b24238c31b0a8921854c3b29a1082fb11152f0ca84206be440d4c3b29a0092f2a11730eca84062bd28154bb42a18902828a152ed0a682407ba2454bb42a1098292885370eca86024a09484dc3b2a18091ee511370eca846027c1424d433aa0109ade4a1350cea68204ae9244dc33a982092be4898094052210c0c0294064038007e1a9) (a1bN (a1bN a1bZ
 (a1bU 0x23b2bb2329abb39a0a91b1a09090054c3b2a19086b540972d0ea82641ab9225cb43aa009969e4838032051210c0c04a409088a061054038007e06c) a1bZ)
 (a1bU 0xe8c0ca0ca90e6e6a88e4a6a4248226c1730cea864035b2245cbb4299200d6688934f0ca846035c9484dbc32a19085545058052411110a0c02a209406084c038007e08b) a1bZ))
 (a1bU 0xb0e6c08f0c4cae86ca86ceb064e2486242012d4f0a86420947004dc3b2a1180a45805370eca8462091600dcc33aa19009b9405730cea864206e500cd43b298210a36c11530cea6804270b024d43b2921809c0c05350eca4862070300d4bc329920824a90952f0ca842609224154bc32a1081a48903370cea86420829244dbb42a118824e489370cea826407d9214dc33aa09811f64832091110c0a408a062054038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe428caca8e84a82e6e86c60ac2046420d7350a684219e8643dc4b2a118865a1892ed50a86241940614bb542a1881650183809481211140c10b008c06405202a007e08b) a1bZ)
 (a1bU 0x104e0c8e0ca890c44ce66e84ca6284622a152cf0a860253742854c3b29a100c2d08972ed0a68205372245cbc32a1810c2c885750eca86025351884dc3b2a18814a060334f0ca682053514455bc329a0094a0503803405211140c08a409204c038007e10a) (a1bN a1bZ
 (a1bU 0x60ecca28cca62a828a4c486624018034092211110c0a089408906405044a038007e00d) a1bZ))
 (a1bU 0x2ce06ec8ea8cc4b090eaac84a48642260134d0ea8602502440cd33c2a189040cc11750eca8642102b00dd43b2a18813c6a11750eca86042e5a815d43b2a1081b94a0356cf0a864030012255b3c2a1009bfa4838094052410909208c062054038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xc2cace428cc46a6e886a46482a201530eca86421ade00d5b3c2a1900ea44834112211090c0c08a1094088464052038007e04c) a1bZ)
 (a1bU 0xce6aca0ea82ecc2ee6c8842268446a172f0ca64803816015cbc3299200d9d40534cf0a68421669244d33c2a190854a4852411110a0c02a209088c060854038007e08b) a1bZ)))
 (a1bU 0x50ec26f228a4c900ca6ec650a930eca6804220f14d2a86420454243c534aa1188115088f14d2a84260454213c534aa1081915083750d2a86420452245d434aa1188114889750d2a84260452215d434aa108191488356ed2a864204512455bb4aa118811448956ed2a842604512155bb4aa10819144830f6d2a86420450a443db4aa11881142890f6d2a84260450a143db4aa1081914283821441300d00a406201c007e208) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe8c0ca0ca8a2ee862a8e626a468442c1530eca864038c50154c3b2a190863140352ed0a842616622154bb42a1081d9888336f0ca842617f1414dbc32a1081dfc503811221141088c08a409206104c038007e0cb) a1bZ)
 (a1bU 0xcac6eaa90eca30e24cb046e4862248601530eca864033860254c3b2a1810ce1805730cea8642109a225cc33aa1890426885730cea862052aa20d4c3b2a118849a509530eca842612694154c3b2a19084c84a1530eca84620e592254c3b2a10983964854032111210c0c10a2094064038007e14a) (a1bN a1bZ
 (a1bU 0xa2ece2e6c6caca8a86480c086244218114413010a0c80a209406105202c018807e00c) a1bZ))
 (a1bU 0x2b3c1a3283b23b1a13b241390921889a85d43b2a118835b811750eca84602d66015cc3b2a1908357409730eca84602d550154c33a9a10834f091530cea84260d2c2154c33aa190834d08334f0ca84620d49424d3c32a1908350505221140c02a409208886104c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0xeec60ca8e466ea684e46a8282a24c1530eca86421b53025d433a291886c64a152f0ca82641af12254bc32a0091ea04838034052211090c0a4092088461054038007e08c) a1bZ)
 (a1bU 0x43032ab23ba92b9b91c21a1090a18b054c3b2a19085dd421530eca8642176500d4c3b299208598889530eca864214aa20cd43b2a19085d24a1350eca64821701224d43b2a19085b64838112051090c0c04a2094064051038007e0eb) a1bZ))
 (a1bU 0x3822b432ca113ab1b2a313a1c3a918988a0043dd3290a182c9c0156f0ca42608b16014dbc32891a02a1803750eca24068b15025cc3b290a182a14030f74ca42860af32054bc3282190980c21350eca804626030454c3b2a190817ec03530eca824607d22854bc328a19020689152f0ca426809222154c3b2891a01f2883350eca82460819284d3c328a1901f4491350eca24860921224d3c3290a181f24832111210c0a4090860454038007e229) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3823ab31ba322bb113c29929a089908044d3b2a1188690c81350eca846039db0454c3b2a19085e8c03730ec8a64039ba2854c3b2a1908606891530eca846034fa20cd43b2a190856e491350eca84621981214d43b2a1180d604838054092211110c0a0894064052038007e12b) a1bZ)
 (a1bU 0xe10a48e0ca90ea6cb088e6c4c684a26421530eca8642138a8854c3b2a1890440a0552cf0a864210e22854c33a9a1084dc89152f0ca86241182214d3c329a0904e251134f0ca68421101424d343aa18904dc4a134ed0a682410e1244d43b29a1084604898094052111210c0c0294064038007e14a) (a1bN a1bZ
 (a1bU 0x33313b1ab2192a3aa1099a108a804dc3b290a187284898214112051090c0c04a4091088262054038007e02d) a1bZ))
 (a1bU 0xc8aca86308eace248ec66eac6042402a81174eca48621151844d5b3a89a10454609174eca2864112180cbb5d2a10984541a10cf56a62481150614bb5d2a0918448183841481221108c04b008905402c007e0ca) (a1bN (a1bN a1bZ
 (a1bU 0x3ab2b13a93218a2b9a1b11a108a804dc33a9a1086bc4914032111090c0c08a4092088462054038007e02c) a1bZ)
 (a1bU 0x3a0832a0323ab193a8b1199329188ba04d43b2a1908637809530cea684215aa2454c33a9920860088952ed0a824614da214dc3b29a100e345114052111410a0c02a409206084c038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTLRRR : E19B.Tree :=
  a1bN a1bTLRRRL (a1bU 0xa0c308730ed072aec4e48acb02c8ae684242014d30ea8642046f0055bc30a902191980956f0c2a48064660155bc30a921811980372f0ca8604226d025cbc32a190089b40572f0ca8642026d00d4c3b2a019090cc11530eca8604243b0254c3b2a190090ec05530eca8642043b00d4b3c2a118811688952cf0a8426045a2154b3c2a1081916883350cea86420419844d43b2a19080aa609350eca862402a9814d43b2a18810aa60334d0ea68420309444d3c32a19080b050934f0ca862402c1414d3c32a18810b0503241121090a209404c038007e2c8) a1bTLRRRR

set_option maxRecDepth 100000 in
private def a1bTLRR : E19B.Tree :=
  a1bN a1bTLRRL (a1bU 0xe0ca8e12702c8106cb0ca872e470ca84e426a421530eca028641948254c3b2809a1065205530eca0264819480cd3c328821906510934f0ca20684194414d3c3288192065103530eca8642021b2054b43a99208084c0952d0ea642802130154b43a99082084c03730cea806421c2885cc33a80a19048a09730cea02684122815cc33a80992048a0374ed0a8064216a285d3b4280a1904a88974ed0a0268412a215d3b428099204a88336d0ea086421c1444db43a8821904850936d0ea20684121414db43a8819204850356cf0a086421692455b3c28821904a48956cf0a206841292155b3c28819204a4838114210c094064038007e347) a1bTLRRR

set_option maxRecDepth 100000 in
private def a1bTLR : E19B.Tree :=
  a1bN a1bTLRL (a1bU 0xe6a90c490ecacb306830e8c8e72eca304226401530eca84206136204d433aa099004b811350cea8624012e024d433aa190804b805350cea82640125044d433aa1890049409350cea86420125014d433a9a108047091350cea6482011c224d433a990a004708534ed0a8642011420d4bc32a190803892152f0ca864200ca4454bc32a118803290952f0ca842600ca4154c3b2a190802e8a1530eca864200a22454c3b2a1188028889530eca842600a2214d43b2a1908042611350eca84620109824d43b2a109804260534f0ca86420101484d3c32a190803e51134f0ca846200f9424d3c32a109803e505221140c02a404c038007e347) a1bTLRR

set_option maxRecDepth 100000 in
private def a1bTL : E19B.Tree :=
  a1bN a1bTLL (a1bU 0x1004ea68d28c52ea8eca710ec2a30a6c6853022640174d2e6420a8076405cb4399082a01b84172d0e4620a806e085cb4390982a01b81172d0e4206a806e0255cb399082a01d601370ce6420a806d104dc3391882a01b421370ce4260a806d044dc339081aa01b409530ce8642a002c9054c339a10a800b221530ce6482a002c8454c33990a2800b20934ed08642a004480cd343a190a800b14134d0e6842a002c484d3439920a800b11134d0e6428a002c4254b3c2190a801110352f0ca8642003a5054bc322990800e92152f0c86a42003a4454bc321928800e90934f0c4a8620062304d3c32921880188a134f0ca84620062244d3c32a1908018889350eca86420039904d43b22990800e621350ec86a420039844d43b21928800e609530ec4a86200613054c3b2921880184a1530eca846200612454c3b2a1908018489084c02a0450438007e486) a1bTLR

set_option maxRecDepth 100000 in
private def a1bTRLLLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe420c8a0d0eaca6e86ec268ca4622841530eca864218ee0454c3b2a19085ef805530cea6842187a2454c33aa189051c885530cea8620570220cdc3b2a11886385054032091410a0c08a409206104c038007e0cb) a1bZ)
 (a1bU 0xeca0ca840e8ad0e8826e6e2c6248264ca1530eca864211860154b43aa190845c92152d0ea2846108a414d43b29a10845a611350eca46280f69814d33c2a190833c4a134cf0a68420f592454bb42a189031a4854092211110c0c02a4088854038007e10a) (a1bN a1bZ
 (a1bU 0x28b2b399bb38a3a12a13192188a804dc33a992086ee4894052091110c0c02a4092089062054038007e02c) a1bZ))
 (a1bU 0x3a941b3aa0832a33aa342c209ba091b09904dc3b2990822c3811370eca46028a9e024dc3b2918822a78053570ca64208ae5205cc3b291882231421730eca64028635025cc3b29908218d405350eca86420814284d43b29a108229091350eca468205f4224d43b2918a017d085350eca42860b2a444d43b2918a02c4909350eca46820b124154c3b2892182524a1530eca642808592254c3b299208216485241102c02a208c061054038007e229) (a1bN (a1bN a1bZ
 (a1bU 0xceb0c40ca906eceb0ce8664a828226410f52ca68241a4b2054c3b2a1908688c03730eca680259fa2454c3b29a09058088552f0ca6802559a20cdbc32a188167e4a134f0ca86421601224d43b2a18815664838094052211110c0a4092061054038007e10b) a1bZ)
 (a1bU 0xae402ee0ca904ca704304e6c862c46a28152cf0a460833ac2154b3c29180a4eb08372ed0a640833aa215cbb429900a4ea883350eca48621299824dc3b29a0903a0605370eca68204e8180dd3c32a11884a650956f0ca86240e814155bc32a18813a0503809411221140c20a409104c038007e14a) (a1bN a1bZ
 (a1bU 0xe80ca6f0eca6acea84626c242481750cea68025c71244d433a98210f284898214032051090c0c04a4091088262054038007e04d) a1bZ)))
 (a1bU 0x23c398242b4b1a92c3b0c32a3b29c2090192084d33c29920816ec0934cf0a642805bb014d33c29908216ec0352ed0a684205c2c0544b3a9a10816aa11730eca468204f2825cc3b2918a013ca05730eca462084f280dcbc329a10815291172f0ca648204c2425cbc32990a013090572f0ca642084c240cbd432a19081603212f50ca68420450c4544bb2a19080f4309512eca862403d0c1544bb2a18810f43038214112811408c064058007e228) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x1080420caeca50426ea6ce6c286a2481350cea26841994814d433a89a0166520372cf0a82641992215cb3c2a098166488356f0ca682419914155bc329a0816645038094111410a0c20a409106084c038007e0cb) a1bZ)
 (a1bU 0xe280ca0ac870ceae48d0486e46ac286421530eca8624138d0254c3b2a1900cda891530eca8640317a224d3c329a1084d2511530eca86420e094254c3b2a1890384505350ce8a64213192854c3b2a1908418491530eca864210512254c3b2a189045a4858052111210c0c02a2094064038007e14a) (a1bN a1bZ
 (a1bU 0x189b032b39bb1192b92a3092a218854c3b2a190871780336f0ca68241c512454c3b2a18816cc4834052211110c0c08a109408a064052038007e06c) a1bZ))
 (a1bU 0xc0a620ae68ecac4eec626c5084e42862a1530eca48602dee0254c3b292180b79805530eca48602ddd0454c3b292180b7540552f0ca84620d322854bc32a118832e88952f0ca82640c72214d43b2a19083724a134f0ca86420dc1244d43b2a189036e4852031210c0c02a1094064050838007e14a) (a1bN (a1bN a1bZ
 (a1bU 0xcec60ca850eceae8c446a8282a2461530eca86421b5b00cdbc329a100ece49152f0ca86421b012154bc329a100eae4838054092111210c0a4091088862054038007e08c) a1bZ)
 (a1bU 0x2a38b283b23933b2210b993120989a854c3b2a19085e7809530eca864215fe0154c3b2a190856b40552d0ea864215a12854bc32a190852c4852211110c0c02a4092089060854038007e0ab) a1bZ)))
 (a1bU 0x33c0c93b2a403aa19b2ba1b424c12a289190854c3b2a099012b811530eca862404ae0254c3b2a190812b8056f14ca842064a52054c3b2a09900d3411530eca8624034d0254c3b2a19080d3405530cea8642038c2454c33aa11880e3089530cea8426038c2154bb42a190812708352f0ca864204924454bc32a118812490952f0ca84260492414d43b2a19080ec611350eca846203b1824d43b2a10980ec605530eca864203212854c3b2a1908094491530eca846202512254c3b2a1098094485241120c02a208c054038007e2a8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3bb122c3b1baab8b0c311a98920a19005cc3b2a1900e468a1730eca684039122454c3b29a1085e8511350eca862417394154c33aa19086364a1530cea684218b12454c3b2a19086244858054092111210c0c02a0894064038007e0eb) a1bZ)
 (a1bU 0x6ec5010ec0ca882e86e4e2a6a2824a64c1530eca862410660254c3b2a1908419805530eca86240f1d0254c3b2a19083c740552ed0a68420f522254bb429a0903d4885350eca86420d39424d43b2a189034e5052111210c0c02a2094064049038007e10a) (a1bN a1bZ
 (a1bU 0x33382a33c19c312313a920999208a854bc32a11886f4521530eca82407aa140dcc33aa18906b64a172ed0a46821c09225cbb429180a6fa4838034052111090c0c10a2094088464038007e0ac) a1bZ))
 (a1bU 0x80e4c0ca0eca71028e90ed0c62a2a64682416f12ca48206bad2054c3b2a1908295421530eca862407c50254c3b2a19081f1405530cea86420b6c2854c33aa118823d089530cea842608f4215cbc329a1082fc90972f0ca68240bf2414dc3b2921882a6609370eca48260a99814dc3b29a0812c260372cf0a86204919285cb3c2921809b048972cf0a480626c1215cb3c29188221c483803241110c10a208c054038007e209) (a1bN (a1bN a1bZ
 (a1bU 0xc0cac8ea2acac6e2682684a6844201530eca86421ae3024d3c32a18906b049134f0ca82641ab1224d3c32a00996a04838034052211090c0a1094088464052038007e08c) a1bZ)
 (a1bU 0x2b39a42b13a2b212ba2990a0991b08055bc329a09057d80556f0ca682415ed0254c33a9a10855d09152cf0a6428152c2154b3c2a190854f083241120c02a109408886045104c038007e0ab) a1bZ))
 (a1bU 0x3ac32022b411a43b22c4ba2ab138919890803453caa1188255c01570cea2408694e024dc33a992009c5805370cea6482071600dcc3b2a1180989405730eca8462062500cd433aa0190a3ec11350cea864027f3014d433aa19081fcc0372ed0a68420932245cbb42a11881f488572ed0a846027d220cd43b2a190824e51134f0ca842607d9414d3c32a10819f65032111210c0a2094064048838007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x60c8a30eccaa6cc46e4824e482a28601570ec8a64219be0255c3b2a118857780574f0ca846219bd045d3c322990857740552cf08a64215a4244d3b42a1188569089530eca842615742154c3b2a190865d083241120c02a209108c06085404a038007e10b) a1bZ)
 (a1bU 0x301a3bb132a2438ba9b33a0989282a1890454bb299208505209512eca826413f481544bb2a09814fd20352f0ca846213dc4154bc32a1180cf71038114210c0c80a2094064050838007e0aa) (a1bN a1bZ
 (a1bU 0x300bb2ba0b29b1a1a2891229908054c3b2a1908718c038054092211110c0a1094088864052048438007e02d) a1bZ))
 (a1bU 0x23a94043a8329933b0ba3a0989b09921284d433a99208403805350cea6482103d0154bb42a19083ba8a152ed0a68420cca2454c33a9a108316885350eca68420df9444d43b29a10832c5052111210c0c02a0894064048838007e0ea) (a1bN (a1bN a1bZ
 (a1bU 0x2c23832a3933a39232190930989a854c3b2a19086ff811530eca86421ad600d5c33aa09186a24834092051210c0c04a409088a061054038007e06c) a1bZ)
 (a1bU 0x3930328322a93b89a3a8989aa1a1093054c3b2a1900e1d40552ed0a6842183a2454bb42a109859688536f0ca842617d9414dc3b2a188161a503803221141088c08a409206104c038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLLLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xcac4d086ea8c8ecaa8e68624a462201530eca6824190d0854c3b2a190864140552f0ca846216894854c3b298920558505530eca824074a940dcc33aa189053e4a1730cea468218e1225cc33a92009db84838032111090c0c10a2094088464038007e10b) a1bZ)
 (a1bU 0xcaf08cca85068ecaeca8ae84260404622150cf6a284611b1245cbb528992048448572ed4a0864312120cb45baa091846c3210f34ca62481210c143cd32a0190c48303805441281110d00a408a06081c007e0ca) (a1bN a1bZ
 (a1bU 0x206a0ca4eaa28e8e4c86c4a42c826172ed0a68043be2214d3c32a19086f25098094052111210c0c02a2094064049038007e04c) a1bZ))
 (a1bU 0x2a343b29439a0bb22ac3b3299391889a01054c3b2a10982e7805530eca84206b9e00cd3c32a09182e740534f0ca82406b9d00c3dd32a19082d63210f74ca28640ac8c143dd328a1812b23032091110c0c20a4098068054007e0e9) (a1bN (a1bN a1bZ
 (a1bU 0x60e80ca42e6ecaa2e448a2c2c66481730eca48261a72444dc33aa118869c4a1805409241121090c02a088c060454038007e04c) a1bZ)
 (a1bU 0xac6eca0e8cae6e4aae48482482626c152f0ca824614e60254bc32a0918537405530eca862414d1244d43b2a18905324852111210c0c02a409048a060854038007e08b) (a1bN a1bZ
 (a1bU 0xeae2ca28cca8c846228466a401809411241121084c02a209108c06085404a038007e00e) a1bZ)))
 (a1bU 0x3831a83228239abb11a09bc093b0a1109b2854c3b2a18901ef809530cea864207742854b3c291a081d1089530eca8620474c20dcbc32a11809e890972f0ca6824078a4155c3b29a00919e611570eca486206298255bc32a18091bc4a156f0ca680247212455bc32a19009ae489405241110c02a208c054038007e169) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x31abb03291baa399bc21212898920b054c3b29a100e75111730eca864038da285cc33a9920862e885370eca684215e1244dc33a92180d464838034052090c0c08a1094064052038007e0ab) a1bZ)
 (a1bU 0x381c23132abb220bb2a10bc328899211805cc3b2891a04f58117530ca862413cd205cbc32a1890375409750eca68420de50154c3b29a090337091530eca64820c642254c3b2990a036b085530eca86420d8c20d4c3b2a09904b24a1350eca84620ea12254c3b2a0918322485241120c02a049088c061054038007e16a) (a1bN a1bZ
 (a1bU 0x3012b2ab12299b21a092a309890054bb42a099071cc058114092051210c0a2094088864050249038007e02d) a1bZ))
 (a1bU 0xa4e0ca890cb0c2628c4ce70628e4264a1530eca86240ee42454c3b2a1081b59083350eca86402f4300dcc3b2a1810bcc90574f0ca84206f3a40d5c33a9a0093c6491370eca86402f01224dc3b2a1009bbe483809405241120a108c062054038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x1bb2bb2312a9b13b22a1090a1988054c3b2a19086f340974ed0a46803bb9225cbb429a0906d84858052211110c0c02a0894089064052038007e06c) a1bZ)
 (a1bU 0xae0caea8f06e8c50468c8642426c2a134f0ca86421774414d43b2909825cf103730eca648037d2225d43b2a09815ec883370cea468036c92255c3b289a015464838214112090c0c04a1094064052038007e0cb) a1bZ)))
 (a1bU 0x28130bc4a0421bb329c4ab3a42ab239892190855b44881a29159a0136cf00468a24e6104db3c101a2893982156d0e4268a04de044db3c10a1a813580936d0e4068a255d104db43811a28957421350ce8264a0264904d4338a1928099221350ce4286a0334844d3b4109a2809b20952ed08624a035c80cd343a0992811f14134d0e2864a047c484d343909a2812510952cf08624a04fc40d4c3b2a1908102a41530ec8a642040a8854bc321a908118a1152f0c86a42051a824d3c3211a881428c134f0c486a2050a284d3c3192a08150891084c0290460451048838007e2e8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x60caa08e6d02ee6ca26ec8c42a26448172d0ea864039524854c3b29a1085f0611350eca682418918154b3c2a19085784a152cf0a684216b92454b3c29a1085204858054092211110c0c02a4088854038007e0cb) a1bZ)
 (a1bU 0xe90aca6e0ca82ed0c28e87046228464a1350cea80427326044d433aa1009cc9809350cea842073260154c3b228109cc9411530ec8a40273250254c3b229081cc940552ed0a8642123a2454bb42a118848e88952ed0a8426123a214d3c322990848e51134f0c8a4621239424d3c322909848e5052031410a0c02a409206204c038007e18a) (a1bN a1bZ
 (a1bU 0xbb1832a1b41bb1a0ba9923209092854c3b2a1908710c0952f0ca84621c1300d4c33a2909870e4a152f0ca84621b992254bc32a109869e4838114052211090c0a4092088461054038007e0ac) a1bZ))
 (a1bU 0x24c1b413a043b2bac33b29b29ba01188a09054c3b2a1908310c11570eca84620b030255c3b2a10982c0c05570eca84206b0300bcd4329a108302610f350ca86420ac1823cd432a18902b0604f350ca86204ac180bcc5b2a11882b8508f316ca84260ae1413cc5b2a1081ab8503881421241110a209404c038007e169) (a1bN (a1bN a1bZ
 (a1bU 0x3032ab3923929b3b1a21a891908a0054c3b2a19086c8c0956ed0a82641b192854bc32a11886c44898114032211090c0a4092088461054038007e06c) a1bZ)
 (a1bU 0xe8c6ae0c8ae8d0ecea28a24648c2461730eca8620570e045cc3b2a1081d3d805730eca86205705025cbc32a1081d3740552d0ea846216f9224d33c2a10985bc4852411030a0c02a089208c061054038007e0cb) a1bZ))
 (a1bU 0xe08caad30868ec7090ca6e86cae624422400f16d2a84620a6f0055bc3289021a27809370eca648025e6014dc3b299208179803730cea8460299d015cc33aa1188267403530cea806428a3044d43b2a1900976c05350eca864205db00dcc3b2a190824c911730eca6482093a425cc3b2a099021e905730eca8260487a40cdbb42a11882984a136ed0a86240921214dbb42a1881248483241121090a208c060854038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x31b3ab43a30ab140ac2392921889218054c3b2a1810e78885530cea8402791220d4bc32a1180e76509530eca842079d140cd433aa18906844a1530cea846037d12254c3b2a1081df24838094052111210c0c10a2094064038007e0eb) a1bZ)
 (a1bU 0xa2eec6e0ca90c6a48ececa84048624a621174eca846214218145d3b2a1180d0860336f4ca86421421414dbd32a1900d08503881409241120c10a209404c038007e08a) (a1bN a1bZ
 (a1bU 0xc0accaac8ca6e866842a2846420156ed0a86421ca3015d33c2a1180f28c038094112051030c0a2094089064052048838007e04d) a1bZ))
 (a1bU 0xc0e8caa8d0e6c6e2ec2504a8248a646201530eca862050eb0454c3b2a1908438c0372cf0a860430ca215cb3c2a1009c36883530cea68240ee1844d43b2a1900b5a609350eca86024d6180cd343a9a0903c851134f0ca86402fc1424d3c32a18093c2503809405241121090a209404c038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x3a32b3a232a931233a91890a1988054c3b2a1908705405370ec8a4261b19285cbb42a19086da4918092111210c0c02a2094088464050838007e06c) a1bZ)
 (a1bU 0xe6c0ca80c704ee86a6ae4a84246228c1530eca864218ae0454c3b2a19085ed80352ed0a2864186a2454c33a82109dc4883370eca42861899424dc3b299020db8503421205141088c04a409206104c038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLLL : E19B.Tree :=
  a1bN a1bTRLLLL (a1bU 0x108d26ea0cea86aed2304ca86904eb086224426012d70ea8642022f004db438aa01907f80936d0e2a86041fe014db438aa19007f8034f6d0a86420205405d3c3280a1905f421730eca8604210d025cc3b2a1900843405730eca8642010d00d4c3b2a1908073121530eca8462014c4254c3b2a1098053105530eca8420614c40cbdc329a108080c8134ed0a2086417b0454c33a9a010842c09530cea6840210b0154c33a9a108042c03730cea684201ca245cc33a92188052889730cea4826014a215cc33a92081852883570eca864200f1484dc3b29a10806c511730eca648200d9425cc3b2990a0036505730eca642080d940d5c33aa190806c4a1370cea684200f12454c33a91a08036489530cea462800d92154c33a918820364832110c0a2094064038007e407) a1bTRLLLR

set_option maxRecDepth 100000 in
private def a1bTRLLRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe0ca86cce26e2c6cee8a6642a824480172f0ca6820581e025cbc329a00960780572f0ca6802567d025cbc329a08159f40552d0ea864216412254b43aa18905904852411030a0c02a209108c061054038007e0cb) a1bZ)
 (a1bU 0x10a4c8aac86e6aec8ea4cc8e6620802442114cf6a864211c1244533daa118846c48514cf6a846031b120cb55baa11884703092d56ea864211b0c14b55baa1900c6c303841409281120d00a108a06401c007e0ca) (a1bN a1bZ
 (a1bU 0x23b2832a23391b39a1190bb12098a854c3b2a190870ac09530eca46821c212254bc329a0816dc4838034052091110c0a2094089064052038007e06c) a1bZ))
 (a1bU 0x343a18293b832a431aa3b0a28bb10a8a199054bc32a19082e1881530eca86420b7e0154c3b2a1900adf80352f0ca8604277c2454bc32a00991dd08552f0ca8024677420dcc3b2a01909de889730eca82064772215cc3b2a08119dc883570eca84260b498155c3b2a1081ad260336f0ca82460b49414dbc32a0901ad2503409221140c10a409204c038007e1a9) (a1bN (a1bN a1bZ
 (a1bU 0x10ea82042cca8e502ea8cec64a86642012f74ca68421a5f004dbc329a010e7d80936f0ca684039f6014dbc329a10867d803730eca860439f5025cc3b2a1900e7d405730eca864219f500d4bc3229810e7cc0952f0c8a64039f30154bc322990867cc032211110c0a109408a064052049038007e14b) a1bZ)
 (a1bU 0x8d0e6ce0ca90a8704eaa864e06424282c1570eca864213f98255c3b2a18904fe605570eca862053f980cdbc329a1084fe50936f0ca682413f9414dbc329a0814fe503881421241110c10a209404c038007e0ca) (a1bN a1bZ
 (a1bU 0x680ca8f08ce8aecc84a26a24246152cf08a2641ca9285cc3b2a091871a4838114052211090c0c08a4092088461054038007e04d) a1bZ)))
 (a1bU 0x3834292321c13b290b2ba1c0ba2988a921805cc33a9a1009a1809730cea68042686014dc33a9a10099f409370cea6804267d0154c33a9920819d089530cea642806742154bb42a190819b083530eca864206524854c3b2a1908192909530eca8624064a414d43b2a1908198521350eca86420659424d43b2a1890196505221140c02a408906104c038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x30211babb21bab9ab1b9229a108b108054c33aa1188670c11350cea864035e3015cc3b2a19085e691172f0ca82461782415cc3b2a0981662903370cea864219b9284dc33aa18905d4485809403241121090a208c060854038007e0eb) a1bZ)
 (a1bU 0xca20ca0b068eecaea4cc5068486e268421530eca864213bd0854c3b2a1900ced405730cea684213922454c3b29a0904e8885350eca86420f29484d3c329a10849a51134f0ca64280dd1414d3c3299082376503350cea86421019284d433a9a1083ee491530eca84260fa92154c3b2a1081c764838032111090c0c08a2094064038007e18a) (a1bN a1bZ
 (a1bU 0xe2e6ec4ecaca8ae6428624ca4082618214112051090c0c40a1098068052034007e00c) a1bZ))
 (a1bU 0x4022bbb2a032b9b3a3113421990909a0a854c3b2a19083a1821730eca84620e7600cd3c32a190837b105530eca42806db440dd43b2a1180b908a1730cea64802e5a225d43b2a098138a883570cea64802d69224dc33a9908232a4834112090c0c04a1094064052038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x283a0bb32a93b22a90993109a209805d3b429a0816e780974ed0a68205b160155b43a9a0816db4052031210c0c02a109408a064050849038007e06c) a1bZ)
 (a1bU 0x3ab0328322c1ba0bb3b09891a1a1092854c3b2a1900def405530cea684216aa2454c33aa189053a88536f0ca84261531414dbc32a1180dd25038032091410a0c08a409206104c038007e0ab) a1bZ)))
 (a1bU 0x281bcc210b9b4baa30a943212c11aa3120988055b438121a892384156d0e4086a248e0855b4390a1a814180974d122084a64c58055b3c091a280a544156cf04268a02950855b3c109a280db41134ed08246a024c904d3b40a11a809322134ed04286a02e4844d3b4109a2809520934ed08624a02b480cd343a091a80e714134d0e2846a039c4854b43909a2810b10934cf08624a03dc40d4bc3291a081428c152f0c4a682050a2854bc31a290810264152f0c86a4204098854c3b21a908118611084c02a0491050448838007e2a8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc28eca8f04c2864cea6c6a46482a201530eca8620550e0154c3b2a18815bb411530eca862057250254c3b2a188151940534f0ca864216f92454c3b2a19085bc4852211030c0c02a1094088864052038007e0cb) a1bZ)
 (a1bU 0x23b32a212b3b3a193b12aba1882998108844bd32a11884ba50912f4ca826412d94144bd32a09814b65034d0f6a684211c0a45343da992084bc2894d0f6a86421150a15343daa1900c54283809481241110c40b008a06201c007e0ea) (a1bN a1bZ
 (a1bU 0x24cce4a8268aca8ac6a608026c4421841405301090c80a089206405102a01c007e00c) a1bZ))
 (a1bU 0xcaf30468ca0ea842f10862a90e2284664c174ed08620a4bb6045d3b42180a92ed809750d28620a4c1d405d3b42190a827d42174ed08604a2a05045d3b4219028a8140952ed06842a0ab48854c339920a82ab211530ce6428a0aac824d3b40921a82cb20352cf08642a097c5054b3c1a10a81c712152cf06482a07144454b3c190a281c510934cf02486a094c40d4bc32299082fe52134f0ca86420b31444d3c32a11882cc509084c02a409048a06044c038007e249) (a1bN (a1bN a1bZ
 (a1bU 0xe0ca8cab0e828ec8ca4268642c640174ed0a28605aae0155b3c289a016ad4052031210c0c02a1094088864050849038007e04c) a1bZ)
 (a1bU 0xa0f06c8ecca4ad0e6c84a2448266820174f0ca8624169e025d43b2a10985a541174f0ca8624168d0154b43a9a10858709134d0ea82461624214d33c2a118858f083241120c02a049108c062054048838007e0cb) a1bZ))
 (a1bU 0xe06ac0ca4c6b08ec70f029042ce2482864a1530eca86240a060254c3b2a1908281805530eca862409fd0254c3b2a190827f405530cea684209ca2454c3b2a19081fe889530eca862407fa214d43b29a10826a51134f0ca86420609424d3c32a1890182505350cea864209892854c3b2a1908240491350cea864207f1224d433aa18901fc4852111210c0c02a2094064038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x338231832a3c2b123ba3111a288a909854c3b2a1908686c0372f0c86a2059fa445cbc32a1900e7290972f0ca8602579240cdbb422980967e4a136ed0a680439c9214dbb429a0815e4483805409241121090a208c061054038007e0eb) a1bZ)
 (a1bU 0x104e2ca6ea2ceca4ace68c8e66082804421174eca684212218245d3b29a090488605174eca6820522180cbb5d29a1084881892ed74a68241220614bb5d29a081488183841481221110c10b008a05402c007e0ca) (a1bN a1bZ
 (a1bU 0x33032b929aba939a9a10918a0a3054b3c229900f224a18094052211110c0c02a4092089060854038007e02d) a1bZ))
 (a1bU 0xeca0ca8c0a8f04e8e8c66e4c62484622a152d0ea864210924854b43a8992041a905350eca684210518454c33a91a0840260934cf0a86420ce9284d33c29a1083ac4914052211110c0c02a4088854038007e0ca) (a1bN (a1bN a1bZ
 (a1bU 0x8ccace8ea6c8ae68ca46268242401530eca86421bed0454c3b2a190870140374cf0a48063a81245cb43a90a186e04898212051090c0c04a4091088262054038007e08c) a1bZ)
 (a1bU 0x2933a832b898c23141ba0a319a110a854c33a9a100e17091530cea860436c4215d433a9a010e20891730eca86403872224dc3b2a1881622503803409241120c04a209406104c038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLLRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x42cae0ca8e6d0a86d02e6ac84826241530eca864039260154c3b2a1908649803730eca86241651415cc3b2a1881594503530cea826416512154c33aa09815944834092111410a0c10a089208c064038007e0cb) a1bZ)
 (a1bU 0x3a8b33aa032b13c31939c209a11188a284dc3b2a11884a7811370eca84621296014dc3b2a1180ca5803350eca6842127c444d43b29a09037b105350eca68204dec40dd43b292188492891750eca28640da2215d43b28a181368883570cea264811f92155c33a8990247e4834212090c0c08a4092061054038007e16a) (a1bN a1bZ
 (a1bU 0x302b0324393b1a9b13a1a909188aa054bb42a10986e888552ed0a84207bb220cdbc32a10986f4505811403221141088c08a409206104c038007e06c) a1bZ))
 (a1bU 0x3832a1c3a2b19b392b4238ba10b1098a281054c3b298a102f7405530eca62804bdd00d4c3b291a082eb109530eca26840b9c4154c3b289a012e7103714eca48620ac0c45c53b2992082d8309714eca42680aa0c15c53b2909822a83038112210c0c08a4098068054007e129) (a1bN (a1bN a1bZ
 (a1bU 0x28b29bb3128a3392a219312188a804dc33a9a1086ac4914092111210c0c02a4090888462054038007e02c) a1bZ)
 (a1bU 0xe0ca8c6ce46ac46aca8e6642a8242801730eca82641586025cc3b2a099055f405530eca86241571284d33c2a189055a485241121090c02a209048c060854038007e08b) a1bZ))
 (a1bU 0x383291b4a942c3b2341923ab91b2188a10803454baa1188225c01370eca846026b6014dc3b2a11881ad80374ed0a42086865025cc33a99200997405730cea6482065d00d4c33aa0190a14c11530cea864026a30154c33aa19081a8c03730eca8642088a445cbc32a091820890572f0ca8240682240cd3b429920822248934ed0a82460819214d3b42a0901a06483221141090a088c064052038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xec20ec0ca8e4aa62e8e64684a42862c1530cea864037d50154c33aa19085f540372ed0a8642170a215cbb42a1900dc288334f0ca82461721414d3c32a0901dc85038112091210c0c08a2094064049038007e0cb) a1bZ)
 (a1bU 0x133b9ab832a32a12338b9a0b218a88111855cbb2a1908502605572eca8640340980c5bd32a19084fe51136f4ca864213f1414dbd32a1900cfc503841421211180c08a809204c034007e0aa) (a1bN a1bZ
 (a1bU 0x83932a9b398922b19238a9a10805cc33aa189071ec058094032051210c0a2094089064051048838007e02d) a1bZ))
 (a1bU 0xace0c640ca8ea4662ea286e26848a24c152f0ca48602fc4444d3c32909823ed10336d0ea84620fd3025cbc32a11883f2c03730cea46802f02825d43b28a181388a0356cf0a84620f81214dbb4289a013da4838054212410889208c061054038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x1023032b9ab9b0b0938a32999289205cbc329a1086f291172f0ca84603baa40cdc33aa18906f44858054032411090a0c08a208c061054038007e06c) a1bZ)
 (a1bU 0x80d0e6aeccaa904ec864e42426a68201750eca86421846015d43b2a190860f409750eca86403835014d343aa118860b08952d0ea84261524214d33c2a1908609083241120c02a089108c062054049038007e0cb) a1bZ)))
 (a1bU 0x183c0b832a42cb3a2a1c3a12b413b19320990854c3b2a108196b501530eca8064253d0454c3b2a181094f409530eca8640253d014d43b29a108135111350eca648204d4424d43b2990a0135105530cea684205528454c33a99208154a09530cea642805528154bb429a10814089152ed0a648205022254bb42990a0140885370eca86420379444dc3b2a11880de509370eca84260379414dc3b2a10818dc503370cea862043c1244dc33aa09810f0489370cea820643c1214d433aa10819624838032210c0c2094064038007e2a8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x20ab2a293a9b2b920a3b1981308121885cd3429920865a18934d70a68241960614d35c29a081658183811481221140c08b008c064052029007e06b) a1bZ)
 (a1bU 0xeace06ca0ca8c2f04e2c508624864862a1530eca8642132c2854c33aa1081c09083530eca8642135b045d43b2a19084d4c03750eca8620533a245d433aa1810c94885750cea84206cfa20d5bc32a18094d251156f0ca864032694255bc32a1009b86503809405211140a409206204c038007e14a) (a1bN a1bZ
 (a1bU 0xc0e40cac8eec46e86ca862462842a172ed0a84261c12215cc33aa188171088334f0ca84621c49484dc3b2a09907025058114032411090a0c08a209406104c038007e08c) a1bZ))
 (a1bU 0x32a031a43a9b21c3aab109c2a3090818b92054b43a99208314c0952d0ea64280c530154b43a99082314c038114213010c0a4098068054007e069) (a1bN (a1bN a1bZ
 (a1bU 0xc8cace8c2682c6ae82a6468424a0156ed0a86241aa92455bb42a09906c44894032051090c0c04a409108a062054038007e04c) a1bZ)
 (a1bU 0xe10a68c8ecac8a62eae2c28424a6640152f0ca486037560154bc3292180dd340952f0ca486035c5014d3c32a19085904a134f0ca864215412254c3b2a19085244852211030c0c02a0894089064051038007e0cb) a1bZ))
 (a1bU 0xb08ce0e6ce0ca8b086a6e286e2a6242484c1570eca84620b06205cbc32a19082bf80572f0ca86402afe00d4c3b2a190823b08952d0ea480628042154b43a92009a0108372d0ea680429da245cb43a920189d288572d0ea4802674a20d5c3b29a1082b6611750eca68042ad1815d43b29a0092b460352f0ca86042a994154bc32a18092a6503421241110c08a209404c038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x864c4a8ceca82a6ecea862a0c0682440f75308a64219e8645bb4c2a118867a189752eca84621998615d4bb2a1180e661838094413010a0c80a209406105202c007e08b) a1bZ)
 (a1bU 0x32389322ba9c3b33a1ba312a9099a00904d43b2a109850f405350eca8420743d00d3cc32a19085043114f12ca84261408c153c4b2a1081d023038112211090c0c20a4098068054007e0aa) (a1bN a1bZ
 (a1bU 0xc048ca62c2a68c42648aac6842018034052211110c0a089408a064050849038007e00d) a1bZ))
 (a1bU 0x31b82b38312c32138ab42a38a0a918921854c33aa1900c3b0a152ed0a648030b4225cbc32a1180c4090972f0ca682410fa4155c3b29218839e609750eca48026e8180d4b43aa180940c4a152d0ea68402fc9225cb3c29180a3f4483803405241110c10a208c054038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x8328239ab8b9293a19b12292089b054c3b2a19086d691136ed0a68403b41244dbb42a118869c4858054092111210c0c02a4088862054038007e06c) a1bZ)
 (a1bU 0xc06e8aae8cc684cea684e46a822c4201350eca846218c30454c3b2a1900e2cc05730eca8642183a445cbc32a09185a290534ed0a82641731214d3b42a0901e26483803409221141090a088c064052038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLLR : E19B.Tree :=
  a1bN a1bTRLLRL (a1bU 0x3c212b2b0a3c03299b23c3c0aabb20991a0904db43a8109a0df82136d0ea4026837e044db43a9081a0df80936d0ea42068376014db3c2810a18db42136cf0a4028636d044db3c2908218db40934cf0a84260364284d33c2920980d909134cf0a428603642254c3b2921880aca21530eca846202b28454c3b2a19080aca09530eca864202fa814d43b2990a00b4921350eca462802d2444d43b2909a00b4909350eca6428031a4154c3b2921880d6621530eca846203598454c3b2a19080d6609241102c028c054048438007e2a8) a1bTRLLRR

set_option maxRecDepth 100000 in
private def a1bTRLL : E19B.Tree :=
  a1bN a1bTRLLL (a1bU 0x381b2a434ac1a1243b2ca39aa0c33b28c090918054b43a8190a07182152d0ea604281c60454b43a9900a07180952d0ea642081c6014d3c329908206f48152d0ea0642816d0854b43a9810a05b41152d0ea6402816d0254b43a9908205b40534d0ea86420114284d343a9a10804509134d0ea64820114224d343a990a004508534f0ca2864013a884d3c32a099004ea1134f0ca8624013a824d3c32a190804ea05350eca2864017a484d43b2a099005e911350eca8624017a424d43b2a190805e90552f0ca286401a18854bc32a099006861152f0ca862401a18254bc32a1908068605530eca286400c12854c3b2a0990030491530eca862400c12254c3b2a1908030485241102c028c054038007e3a7) a1bTRLLR

set_option maxRecDepth 100000 in
private def a1bTRLRLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3032b923b2a3aba9a1933a189298908054c33aa118863ec11350eca864038f30254bc3299200e3490952f0ca842078e240cdc33aa1900da049136ed0a84603609224dc33aa09905424858054032091110c0a408a062054038007e0eb) a1bZ)
 (a1bU 0xe70ca0ca8c904e8ad086ae644286422a010f36ca862411b7004dbc32a1890351803730eca8460318d015cc3b2a10983d340352f0ca60842ef30454c3b29a010ba4c09530eca46820e8b00d4b3c29a108468491530cea628411992255c3b2a1180c424832111090c0a4092088462054038007e14a) (a1bN a1bZ
 (a1bU 0x203b13b32993a1baa328998a9210805cc33a9a081707809730cea68205aee0155b43a9a0816dd4052031210c0c02a109408a064051048838007e06c) a1bZ))
 (a1bU 0x3c211b3b2a2432b8a3212ba8b1a889911805cc3b2a1900ad3809730eca86042b4e014dd432a18812d7481570eca862049650455c3b2a188119f409570eca8602467d0154c33aa190825d091530cea8462068c2254c33aa10981a3085530cea8642081420d4c3b2a11882d4909530eca84260b52414d43b2a19081c6491350eca864206b1224d43b2a18901ac485241120c02a108c062054038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0x32b3932a2b8b921b9893091a1a280b054c3b2a1900e951038054112090c0c40a2098068052034007e02b) a1bZ)
 (a1bU 0xc70ec2cae50b268eac6c4e2aa824648021350eca6824143b0454bc3290a1850ec09530eca4026943300bc54b2a190850e3210f34ca24681438c143d4b28990250c3038054212111090c0a4098068054007e0ca) (a1bN a1bZ
 (a1bU 0x80caca4ecec8a4646a2c268842018034052211110c0a089408906405084a038007e00d) a1bZ)))
 (a1bU 0x4eca708ac430e6eca48ca70f0ec8428604a214ed12a684205c42453b44a992081710894ed12a642805c42153b44a990821710836f0d2a684205c2245bc34a992081708896f0d2a642805c2215bc34a99082170883821501240e009404c038007e108) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2c22a3bb11baa3a933b29881198120883dcc32921886681894ed30a682419586153b4c29a081656183809481221140c10b008c064052029007e06b) a1bZ)
 (a1bU 0xc0eca6690e4d08eaca864cae8a2464220152d0ea648213ab0454c33a9a1084aec09530eca486031830154bc32921884e491172d0ea246813a24154c3b291a00b9a609350cea48620e318154c3b289a0147e60334ed0a486212412454b3c291a0835a48934cf0a46820ca92154b3c291a00c564838034212111090c0a408a054038007e18a) (a1bN a1bZ
 (a1bU 0x4c6e0cac8ee2d024a8862ae2a4486152f0ca68025c5a2454c3b29a0906d6885350eca86205c59284d3c32a19086d64898094052211110c0c02a4092061054038007e08c) a1bZ))
 (a1bU 0x29ba0c3283b24322138b41393109a18a85d43b2a1180b9b811730eca84620e66015cc3b2a1908397409730eca84602e550154bb429920838108952ed0a84260c842154bb42a190837308334f0ca84620d11424d3c32a1908324505221140c02a089208c064049038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0xa0e68ecca8caa464ac4c246282860172cf0a86241b76014dbb429a1086dd4092211110c0c02a409088a060454049038007e04c) a1bZ)
 (a1bU 0x23229b832c2b13a2c339190a90b209854c3b2a19085eb811730cea6482177a225cbb4292180dc4883350eca82641689484d43b298a1057c5094032091050c0c04a2094064049038007e0ab) a1bZ)))
 (a1bU 0x344b9b832a01c9429ac32a0b3bc30a10a89a105c4b3a9881213d501530eca826404ed0454c3b2a189013b409350eca864204e4444d43b2a118813910952f0ca842064dc40d4c33aa1900932a11530cea846024ca8254bb42a190812a8a152ed0a6842048a2454bb4299208122889370eca86402349484dc3b2a19008a0511370eca84602281424dc3b2a10980a2505350cea82046441284d433a9a0090ee491350cea608243b9224d3b42988210f04858052210c0c0294064038007e268) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x1a3429b22b2a13b21ba9b081290218883b545a89a0164c18934d70a620859306153b4c29081a64a183803481209140c04b008c06405102a007e06b) a1bZ)
 (a1bU 0x3a32c032a343993a3322a2b9990899288043dcb2a18904b7c01370eca824612ce00dcbc32a0118bfd41172f0ca86240cdd00d4bc3299020b2ec09530eca64802dc30154bc32909a032cc03350eca86241129245cbc32a1188468489730eca84261131215d343aa1810c444832091050c0a109408a064052038007e16a) (a1bN a1bZ
 (a1bU 0x4c0ce8b06c82af0e2626ac8486a241730eca86241ba9415cc3b2a18816ec503530cea82641ba92154c33aa09816ec4838034092111410a0c10a089208c064038007e08c) a1bZ))
 (a1bU 0x32833a99ac323cabb349442b992109908a054c33aa1810a89085530cea86024a2420d4c3b29a108300c11730eca86240afb015cc3b2a18812bec03730cea68042bba245cc33a92018a9e885730cea48026a7a20d5c3b2a1908230609570eca840626318155c3b2a100998c60352f0ca684209b9445d3c329218823450956f0ca682406414155bc329a081190503809421211140a409204c038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0x3832a321b322b9193b10991a88a28055b3c2a09906bb4052211110c0c02a089408846405084a038007e02c) a1bZ)
 (a1bU 0xc0c68eaec90caea6886eca6824422401530eca84621613045cc3b2a190857e911730eca6482160a425cc3b2a098157c903370ce8a46215d9284dbb42a1908558485805403241121090a208c060854038007e0cb) a1bZ))
 (a1bU 0xc0a702e0a4eeca88cb10e4ae70c48268642174ed0a84206996045d3b42a0901a6580974ed0a82046996014db43aa188126541136d0ea82604995024db43aa081926540552ed0a8642098c2454bb42a118826308952ed0a8426098c2154bb42a190826108352f0c8a642097a4454bc322918825e90952f0c8a426097a414d43b2a190825e611350eca84620979824d43b2a109825e605241120c02a208c05404a038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3a082a3032894411a21b29b29118a0b84d433aa1881685809350cea86025a160154c33a29188574889530ce8a42615d22154c33aa188166c883350eca846219b9424d43b2a109866e5054032111210c0c10a209406404a038007e0eb) a1bZ)
 (a1bU 0xceaca8a8ca6c8ec8ae50e8460642426021750eca682412d8a45d43b289a10454289572cea642811b0a15d43b29180a44828334f0ca864212d86845b4ba91a0846c18934f0ca62481150614d3c3299082448183881405241110c08a209407004c007e10a) (a1bN a1bZ
 (a1bU 0x23323b92a31ab92293099a108a805cc3b2a11887204a18114032211090c0c08a4092088461054038007e02d) a1bZ))
 (a1bU 0x1ab832a0329a3989b39389310b20992284d3c32a1009b9310336ed0a8620502b00dd43b2a1810c12a05730cea8620503a80cdbb42a180941849136ed0a86403059224dbb42a1009c144838094052410a09108c062054038007e0ea) (a1bN (a1bN a1bZ
 (a1bU 0x30b2b390b21933aa1a1a91920a88054c3b2a19086b980336d0ea86421bf12455b3c2a0118ebe4834052211090c0c08a1094088464052038007e06c) a1bZ)
 (a1bU 0x3031baabb23893a30c1298929a21188054c3b2a1908620c0372ed0a680436aa215cbb429a0815a888334f0ca86421819424d3c32a18816045038094052111210c0a2094064049038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLRLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3032b24392a3b2ba1b9b12190a99088054c33aa1188644c11530eca684215994454c3b2a118863450952f0ca8420758140dcbb42291885764a172ed0a684036a1245cc33aa18815384838034052111210c0a2094088864038007e0eb) a1bZ)
 (a1bU 0x3b21328b832a4322bb0a3ac29891a099054c3b2a1881493811530eca86024d1e0254c3b2a1881347805530eca860252550254c3b2a1881495405530cea864212322454c33aa1908472889530cea862411ca214d43b22990848e521350eca86420ff1424d43b2a18903fc5052411030a0c02a209406104c038007e16a) (a1bN a1bZ
 (a1bU 0xc0ca08f04ea6ec6ec486a424622a81530cea08427bea20cdc3b290a186ea509811403205141088c04a409206104c038007e04c) a1bZ))
 (a1bU 0x3832a42319b90829a3ba9b4313a909a8932054bc32a11882eb80952f0ca84260bae0154bc32a1081aeb803350eca84620bc5024d43b2a10982f1405350eca84206bc500bc55b2a19082b8308f156ca86240ae0c13c55b2a18812b83032211110c0c20a8094064058007e129) (a1bN (a1bN a1bZ
 (a1bU 0x2b29832133a3a93ab1a1090b2289854c3b2a19086a981136d0ea82065a91284db43a80a1969e4894032051090c0c04a2094088264051038007e06c) a1bZ)
 (a1bU 0x39b02b032a143939aaa3992a09a0893054c3b29a10854742172ed0a48621502244dc3b2a189053052136f0ca428614d9424dbc3299020d26503803241105088c04a209406104c038007e0ab) (a1bN a1bZ
 (a1bU 0xeccac8ca66c86a284842a642018054112091410a0c08a109208c064050448238007e00e) a1bZ)))
 (a1bU 0x39c32832a10422bb2439b8b389a0a109932854c33aa1908203805530cea864208050254c33aa19081d140552ed0a864207fa2854bb42a18901cc885530eca684207f1844d433a9a1081c0609350cea682406918154bc32a190817652152f0ca68420689444d3c329a090172505221141090c02a409084c038007e169) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xec60ca0a8cace4ce90e4a42a86824261530eca864038fd0154bb429a10867289152ed0a84261562214dbc32a190865251136f0ca842614b9414dc3b2a18815c8503803211141088c08a409206204c038007e0cb) a1bZ)
 (a1bU 0xecaca880ae6c26e6ec44a6e26248402ca1572eca864213d98845cbb2a18814f260316f2ca682413d94455bcb29a0094f2503841405211180c08a809204c034007e08a) (a1bN a1bZ
 (a1bU 0xcacaeac486a4e688624a46c28201570cea86025c69284d33c281218f1a4898114032051090c0c04a2094088264051038007e04d) a1bZ))
 (a1bU 0x39ab329b832a0b3bb09c39a21089219284d433aa19083e9805350cea86420f9d024d433aa19083bf40552ed0a86420f922454bb42a18903d2885350eca86420ed1424d43b2a190834a5052211110c0c02a089406404a038007e0ea) (a1bN (a1bN a1bZ
 (a1bU 0xc2cac8e68e24c4ec664a84a82260172d0ea68421bb9225cb43a9a0906c44858052091110c0c02a4092089062054038007e04c) a1bZ)
 (a1bU 0x401bb22ab413a323923a890a0991ab0055c3b292188597805570eca4862180d024d343a9920855b08952cf0a642815242154b3c2a19085b5083241120c02a089408906045104c038007e0ab) a1bZ)))
 (a1bU 0xeca870eb06c80ca850ac6cf0e506a24426281370eca420683c6084dc3b28901a0f1811370eca204683c6024d43b29081a163805370eca42068585204dbc329081a14942136f0ca24068525044dbc328811a149409350eca84260394284d43b2920980e5091350eca42860394224d43b2990a012708534f0ca286403da884d3c32a09900f6a1134f0ca862403da824d3c32a190814aa0552f0ca842604024854bc329209810091152f0ca428604024254bc328a1900d64a152f0ca826403592454bc32a18900d6489203140c028c064050438007e2c8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe04ca8d04ea6ca8a4e46c62826a4c2014f36ca86421967004dbb42a1890587803750eca68403645015cbc329209854b40352d0ea860437e30254b43aa118855ac032411090a0a049108c062054049038007e0cb) a1bZ)
 (a1bU 0x324392b283aa133c20b30bc098a1199285cc33aa18814d1809730cea86025346015cc33aa1810ccf409730cea8640333d0154c33a1a9084c5091530cea84620dfc2254c33aa109837f085530cea8642125c20cd3c32a19084c252134f0ca864212d1424d3c32a18904b4505221140c02a409108a06104c038007e16a) (a1bN a1bZ
 (a1bU 0x6e26cec86c6aa2cca80a4828404261881441209120c08a409107004a02901c007e00c) a1bZ))
 (a1bU 0x3421382293c33aa1c3132a4139aa9898890043dd32a1908313c0136f0ca68042ab6024dbc329a100aad80536f0ca68420ab600dcc3b2a1810aad409730eca86402ab5015cc3b2a19082ad4030f74ca86420c432054c3b2a1810a6ac09530eca864029ab0154c3b2a190826ac0352f0ca68420c2a2454c3b29a10824e889530eca6824093a2154c3b29a08124e883350eca86420c29284d3c32a190824e48934f0ca86240939214d3c32a188124e4832211110c0a4092061054038007e269) (a1bN (a1bN a1bZ
 (a1bU 0x3018bba32b1893239292a1289a188054bc32a19086cf80952f0ca86403b2e0154bc3229900ecd4052111410a0c02a209108c064052048838007e06c) a1bZ)
 (a1bU 0xacd0ed08aac8f0628ae6864264a2401530eca6842172d0854c3b29a10854540372ed0a2860571a20cdbc32a10985ba521370eca62841701424dc3b2a08195b6503811241105088c04a209406104c038007e0cb) a1bZ))
 (a1bU 0x302cb8a029bbb2a432a32c3c21b118a1190854dbb29a0812b1881730eca684029b6025cc3b29a010a6d805370eca68402abd024dc3b29a010aaf405530eca6842098c244d433a992081c1089350cea64280704214d433aa1908237083530eca864209a22854c3b2a1908178889530eca862405e2214d3c32a19082ac521350eca86420aa9424d43b2a18902aa505221140c02a409106104c038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x233329c3a22b291ba339290991a08805cc33aa1908641411530eca68241a350254c3b2a1890542521530eca682416914454bc3291a085d450952f0ca4602974140dcbb42a11885a64a1730cea68421501245cc33a990825c64838032211050c0c04a1094088864038007e12b) a1bZ)
 (a1bU 0x3023b2ab1c0ba2b43a1399409218a899004c53b2a099050cc81530eca846213b30454c3b2a190843cc09730eca684030da245cc33a99200c5e889730cea846033a220d4c3b2a190850a521530eca468213e14254bc328a1904f4505350eca86403021284d433a92180b92491530cea46820f092254c33a89a1038c4858054032091110c0a2094064038007e1aa) (a1bN a1bZ
 (a1bU 0x21832a13b921a3ab1298a0a918b05d3b429a0907244918094032051210c0c04a109408a064050838007e02d) a1bZ))
 (a1bU 0x2aae8ce0ca6aed0ca464e90468c246821530cea846030d2285cc3b292180c24891530cea2864108a214d3c329a10838251152f0ca64820f39424d433aa190838e4a1350cea68420ef9244d433a9920840e4894052111210c0c02a0894064038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x40caec8e2cec7062486a82c24864a1730ec8a6403b4a2854c3b2a19086f2891350eca86421b41244d3c32a19087044858054092211110c0c02a0894064052038007e08c) a1bZ)
 (a1bU 0xeca0ca80c84aea6e8e84668424622ac1350eca864218b60254bb4299208614889530cea8264162a214dc3b2a1900e10511405221141090c02a409206084c038007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLRL : E19B.Tree :=
  a1bN a1bTRLRLL (a1bU 0xe902c6cae700c8a4e6ace64910cea4a28462172ed0a68042296025cbb429a1008a5805730cea8642028d045cc33aa18108a1409730cea864022850154bb42a118809f08952ed0a8426027c2154bb42a190809d08352f0ca8642026a4854c3b2a1908098909530eca862402624154c3b2a1908090611530eca864202398254c3b2a189008e60534f0ca86420251484d3c32a190809651134f0ca84620249424d3c32a1098092505221140c02a408904c038007e248) a1bTRLRLR

set_option maxRecDepth 100000 in
private def a1bTRLRRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe6c06c0c8a4e2e268ea462a4848a62c1530eca86241885025cbb429a100dac88934f0ca86421671424d3c32a189059e5058052111210c0c02a2094064049038007e08b) a1bZ)
 (a1bU 0x80ca306c6f0cae6a82c5048a4e4a22860156d0ea02864f9e0855b43a882193e781156d0ea208471ee014db43a80a193f142136d0ea20864fc5044d33c2a09903a50a134cf0a28640e94244d33c2909a03b3085530eca824611aa8854c3b28a11846aa11241102c029408886045084c038007e14a) (a1bN a1bZ
 (a1bU 0x29b28133a3293b22920b39920a8984db43aa19086ba4914032111090c0c08a2094088464052038007e02c) a1bZ))
 (a1bU 0x203b4a91c31bc329309c0a2ab9a08a92190055bc32011a8add82156f0c8406a2b760455bc32109a82db80956f0c8206a47850855bc32009a91e1411350ce6824a065c884d43398a128197211350ce6428a06648254bb41218a821920334d0e6824a064c484d34398a12819311134d0e6428a06544254b3c1218a820f10352f0c684a20b8a2854bc31922882e2891084c02a0494064050448838007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0xbb2b390a31a93a29a1b11920a8804db43aa19086984914032211090c0c08a1094088464052038007e02c) a1bZ)
 (a1bU 0xeca6ca0ca8e4d04ee6c8824468226a1730eca8462147e025cc3b2a118851d40534d0ea68421469244d33c2a18905164852411110a0c02a049208c060854038007e08b) (a1bN a1bZ
 (a1bU 0x2ec6a42c868a8ac6e62a4842018054092211110c0c02a1094088864052048438007e00e) a1bZ)))
 (a1bU 0x2bb1a42b23b4c1933aa1ab429189118a0805cb43aa11881d7805730eca84620755045cc33aa19081d340972d0ea468027450154b3c2992081cf08952ed0a842607342154bb42a19081cb083530eca864206498454c3b2a1188178609530eca842605d18154bc32a19081b852152f0ca864207114454bc32a10981aa505221140c02a409088904c038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x338311832a1c39c12a39889aa12290b04d43b2a1180e3ac11530eca864218db00dcc3b29a100e72911730eca8620556240cd433a9a10856e491350cea82641709214d433aa098151e4838054092111410a0a088c064052038007e0eb) a1bZ)
 (a1bU 0x3418b823ab3aa19c332a2b98a920991080535c3a299084f1c01370eca86403306014dc3b2a19084c180372f0c8a604323d025cc3b2a1180b39405730eca84620ce500d4c3b2a0190c8ec1152f0c8a6402ce30154bc3229908338c0336d0ea864212e1245d3b42a11884b848936d0ea84261209214db43aa1081c824832211110c0a089408a064052038007e1aa) (a1bN a1bZ
 (a1bU 0xc0c4ca2e8ac428c2846aa86624018034092211110c0a089408a064050449038007e00d) a1bZ))
 (a1bU 0x2b418bb1b4239309ba2ba91a1128a18805cc3b2a1900bc9809730eca86042f26015cc3b2a1810bc7409730eca86402f1d0154bb42a11883a708952ed0a84260e9c2154c33aa19083c508334f0ca86420ea9424d3c32a18903aa505221140c02a109208c064049038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0xc4ccea8a6e4ca8ea6a86262844201530eca86421bb50454c3b2a19086e940374ed0a68241b99245cc33aa09906e44838092051210c0c04a109408a064050838007e08c) a1bZ)
 (a1bU 0x302b23b23aaa31b923931990aa10988054c3b2a11885f2c1172ed0a684215fa245cbb42a1180d3a88334f0ca86421599444d3c32a109853e5058054032111210c0a2094064048838007e0ab) a1bZ)))
 (a1bU 0xa8470ed2c4910ec6c62ea2ece6a8422a64801750ec8620a444e085d43b209829113811750ec8206a444e0255bc321882911342156f0c8260a444d0455bc32081a9113409350ce6842a0244884d4339920a8091211350ce6428a0244824d3b42190a80c720352d0e6842a02444854b439920a809111152d0e6428a02444254b3c2190a80c7103350eca48620462284d43b2a1188118891350eca864204622254bc32921881184a152f0ca846204612454bc32a1908118489084c02a4090460454038007e288) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x320bb2a3c1931b20bb12a9192188a8054c3b2a1908583805530eca8642194d0254c3b2a190856540534f0c86a4215a12454c3b29a10851a4852111210c0c02a4091088862054038007e0ab) a1bZ)
 (a1bU 0x1bb03b1ab3aa130b291c2a0b892a21188054c3b2a1018bf1085530eca84026fc420dd43b2a18904bec05750eca862052fb00dcbc32a1018bcc90572f0ca84026f3240cdc3b2a1908464489370eca84062f59214dc3b2a1009bd6483809411221140a108c064052038007e12a) (a1bN a1bZ
 (a1bU 0xa4ee4cca84caea6c64602820a64821811481209140c04b008c06405202a019007e00c) a1bZ))
 (a1bU 0x241c338a3ab33992a2c1babb0a2909a100854c3b2a1890309105530eca86204c2440d4c3b29a108306c11530eca46280bdb0154c3b2918822f6c030f52ca86420ba8c843d4b291a082f03090f52ca46280b98c143d4b2918822e63038094212110c0a4098068054007e129) (a1bN (a1bN a1bZ
 (a1bU 0xe8cae6c4aeac862e4a64c42688201530eca86421b0d045d3b429a0906aa491750cea82641a69225cc33aa08196be4838032051090c0c04a109408a064052038007e08c) a1bZ)
 (a1bU 0x30131bb29bb2a0b9b3a09a09a90a92004d433aa1180db0c11730eca864216a2445cc3b2a09815a290336ed0a64803681224dbb42a1908596485805403241121090a088c062054038007e0ab) a1bZ))
 (a1bU 0x10e2ab0e6e0c8a4ceab04cec690864248621530eca68024a460254c3b29a081291805530eca68204a3d0454c3b29a00928d409530eca68204a350154c33aa19082848a1530cea86420a1a2254c33aa189028688534f0ca864208b1484d3c32a190819a51134f0ca84620601424d3c32a1098180505530eca864208512854c3b2a1908236491350cea84620849224d433aa10982124852211030c0c02a1094064038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x1b193832a3389c32ba09920a8aa319054c3b2a190868b803530eca68421a014454bc32a180956a50352ed08a6421a01285cbb429a08156a4834052111210c0c08a2094089064038007e0ab) a1bZ)
 (a1bU 0x6eca4ee0ca8ac86e8c28ce24842a206641370eca86241421814dc3b2a188150860356f0ca826414214155bc32a0981508503841409221180c10a809204c034007e08a) (a1bN a1bZ
 (a1bU 0x102332bb2ab139a29a0b099120805d33c29a090724c058094032211050c0a409108a060854049038007e02d) a1bZ))
 (a1bU 0x32b932a2cc1bb28b8b2b11ba18899210054c3b2a1809433809530eca862050ce0154c3b2a1081c31411730cea842070bd025cc33aa1009c2f40552f0ca864210414454bc32a11883dc50952f0ca84260f714154bb42a19083b249152ed0a84620d312254bb42a109834c4852031410a0c02a109208c064038007e16a) (a1bN (a1bN a1bZ
 (a1bU 0xcaec0ac48e6eaf068468a4242862c1530eca64821ba22254c3b2a19086a8883350eca86421c09284d43b2992086b44898114032051090c0c04a2094064051038007e08c) a1bZ)
 (a1bU 0x8ce0e6a0caaec8e4ae4c8642a42c8261530eca48621896015cc33a8a19059289172ed0a4286157a224d3c3291a085e05094212091110c0c02a2094064048438007e08b) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLRRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x101a3832a0b42a12bab8a29a0b0931185cb3c2a1810e46885530cea68241859844d43b2a19085ae60934d0ea68241881444d3c32a190862c509809405241121090c02a209404c038007e0ab) a1bZ)
 (a1bU 0x4213b2bb4a9a3291232939a18a921888054c3b2a1009cad809530eca842072b6015cc33aa1081cab411730cea8402709d025cc33aa1081c2740552f0ca864212594454bc32a118847450952f0ca842611d14154bb422990848e4a152ed0a84620d812254bb42a10983604852031210c0c02a2094089064038007e16a) (a1bN a1bZ
 (a1bU 0x38329a3b23422bb8a2a2993099108054c3b2a18906c2c0952f0ca86421c0b014d43b2992086d8489350eca64281a69214d43b2a18816a24838034112091050c0a109408a064052038007e0ac) a1bZ))
 (a1bU 0xabac1b23832a32c2492b211b411a3891884d43b29a0902fb80952f0ca864209fa4854bc32a19081e890952f0ca862407aa4154bb42a19081dc8a152cf0a684209d22454c3b2a19081d0889530eca86240802214d43b29a108280611350eca684207b1824d3b42a190829c4a134cf0a68420b71244d3c329a1082024894052211110c0c02a4054038007e1a9) (a1bN (a1bN a1bZ
 (a1bU 0x31b2b2392bb9a93a32a1090a1988054c3b2a19086b341174ed0a68421ab9245cc33aa09186b04858092211050c0c02a109408a064050838007e06c) a1bZ)
 (a1bU 0xc870ca0ae8b0682f02e82a4284646c1530eca864035de015cbc32a1908575409530eca846035cd014d433a2990856849134d0ea86421589224d343aa189055c4852111410a0c02a209088c064052038007e0cb) a1bZ))
 (a1bU 0x1a30bc3b2a343aba119b0aa933a9109a0805cb3c2a19009bb80972cf0a860426ee0155bc32a188124741156f0ca862047250255bc32a18091c940534cf0a864209042454bb42a11881fd08952ed0a842607f42154bb42a190823f08352f0ca846209124254bc32a1098244905350eca86420909824d43b2a1890242605241120c02a108c05404a038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xaf06c0826ca8ae26ca68e8244ec642014d70e8a64219ef004dc3b2a1810e6b809370eca8460358e014dc3b2a1188563803730eca864035a5015cc3b2a190856940352f0c8a64035a30154bc3229908568c032211110c0a109408a064052048838007e10b) a1bZ)
 (a1bU 0xcb28ea0aec8ca90e64c8ac6e2648460221374eca846214118245d3b2a0990502605174eca8260540980d5bcb2992084fe50936f4ca826413d9414dbd32a09814f6503809411281140c20a409804c032007e0ca) (a1bN a1bZ
 (a1bU 0x680cb06e4e66e4c48ca262ca428136d0ea86421c79244d33c2a0109f1c4838034052211090c0c08a1094088464052038007e04d) a1bZ))
 (a1bU 0x80d0e4ace8ecaa8c64ceea686262a44201730cea86421026015cc3b2a1188407411750cea86421015025cc3b2a1900c03405530cea84620fdc2254c33aa0918337085530cea84620ff420d4c3b2a19083aa511530eca84620d114254c3b2a1890324505241120c02a089408906204c038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0xc0cac2e62caca8ea868a6244628401530eca86241a9b0254bc329a1086fac0534f0ca46821b892254c3b2990a06be4858114212091050c0a2094088264051038007e08c) a1bZ)
 (a1bU 0x3012a3abb2338b39ab8a189aa11b108054c3b2a1908616c0372f0ca8640383a425cbc32a180960c90336ed0a68043839214dbb429a08160c483805409241121090a108c062054038007e0ab) a1bZ)))
 (a1bU 0xe50caca86ea8e4c6eca8904e70ca8426004221314cea8642059c284c533a9a108105089314cea68240414214c533a9a081105083750eca8642059a485d43b29a108104909750eca68240412415d43b29a081104903572eca684205994455cbb2a1908104509572eca862404114155cbb2a1881104503136cea68420598a444db3aa1908104289136cea86240410a144db3aa1881104283811441300c80a406201c007e208) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x8ce0ae60caeace4a8c8e4642a42c8261530eca864219960454c3b2a190862f80372ed0a4682197a225cc33a89a01528883350eca62841989424d3c329810a52a5034212091050c0c04a2094064049038007e0cb) a1bZ)
 (a1bU 0x302431a9c3b2141bb3a9323aa92188908054bc32a18814dec1152f0ca8642137300dcbc32a18094da91172f0ca840632b2415cbc32a1009c5e903530eca862413418454c3b2a1900c90609530eca86204d2180d4bb42a19084ca4a134ed0a864212612254bb42a1881392483809405241121090a208c054038007e16a) (a1bN a1bZ
 (a1bU 0xb2b3a42b91b90a3a9a9a3111a088054bc32a10986d450552f0ca84207c4140d4c33aa19087124a172ed0a84261ad1215cbb42a1081efe4838034092111210c0c10a2094088864038007e0ac) a1bZ))
 (a1bU 0x29c323ab3b41a42c1ab22bc09218910805d43b292180b49805750cea68420d1d025d433a92180b3b405530ce86a420ce42454c33aa109832d085530cea86420cbc20d4bc32a190834452152f0ca84620d094254bc32a1908340505221140c02a409108886104c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x182a03290bb9b2a8b91228b0b199205cc3b2a1900ed2921370cea86403b41244dc33aa09906c84858054092411110a0c02a088c062054038007e06c) a1bZ)
 (a1bU 0xca0caca8eec46ed04e68684242862a1530eca8642176d0854c3b29a108558891530eca6482165a224d43b2a19085704a1350eca64821471224d43b2a19085c44838032051090c0c04a2094064051038007e0cb) a1bZ))
 (a1bU 0xeb0c40ca90c8e526a8cc46ab08e6824262014d30ea42860b27004db438aa1902c7803730eca0684272d085cc33aa1810a87409730eca6482073500d4c33a981209cac11530eca68402a1b0154c33a918a01ccc03730eca864207d9485cbc3292188208511730eca46280921415cbc32899021f250352ed0a842608212854c33a9a0901f6491530cea648209212254bb42988121f2483211141084a209088c064038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xce0ca8a50ce704af068e446a822682c0f314ca84603a3b204d3c32a1180e74c11730eca846035da2854c3b2a1900e04891530eca8460350220cd43b2a190856c49134f0ca846218d1224d43b2a118857a4858054032211110c0a0894064052038007e10b) a1bZ)
 (a1bU 0x823ab3832293421bb2ac11b91aa30990854bc32992084ec90952f0ca642093ba40d4b43aa19084de8a152cf0a648210aa2254b43aa1081cea883350eca86025381884d43b299200c3c609350eca642810f9814d33c2a1900c3a4a134d0ea846030b1224d343aa10984ae4858054032111210c0c10a4054038007e16a) (a1bN a1bZ
 (a1bU 0x2403293b3b0ba99391ab229089a05cb43a9a0817244838034052091110c0c08a4092089062054038007e02d) a1bZ))
 (a1bU 0xa0ed082cf08ac28ae6ca86ca646244820136f0ca04682c6e0855b43a82091b6980936f0ca06428d9e0155b43a80a1932b42136d0ea0286515d044d343aa189036f0a134cf0a28641144244d343a89920373085350eca6248111a884d43b289218452a09241102c029108c060454048838007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x302293aa331a13aa9a09b9920a89005d433a9a0816d980536d0ea86403b9d024db43aa18816bd4052031210c0c02a109408886405104a038007e06c) a1bZ)
 (a1bU 0x29b83283a333938921b8b10b20a199284d43b2a1908637405530cea6842179a2454bb42a0918538885370eca684218c9444dc3b2a18905545058092111410a0c02a409206084c038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRLRR : E19B.Tree :=
  a1bN a1bTRLRRL (a1bU 0xe06a4d00ca8d0e68b02e6ec4908e2c822464a172f0ca84206456205cc3b2a1081913811730eca8240644e025cc3b2a081191380552f0ca842064450454bc32a090191140952f0ca820464450154c3b2a190810f091530eca8462043c2254c3b2a109810f085530eca8642043420d4c3b2a190809a891530eca8462026a2254c3b2a109809a885350eca86420421844d43b2a1188108609350eca84260421814d3c32a190810a51134f0ca84620429424d3c32a109810a505241120c02a209404c038007e288) a1bTRLRRR

set_option maxRecDepth 100000 in
private def a1bTRLR : E19B.Tree :=
  a1bN a1bTRLRL (a1bU 0x182b3c90c3c2a4b3b2a218c340aa10b1aa09190055c3490822988390156ed00648a21261055bb418122884982156ed06408a21260455bb4190a2807180956cf24206a82058055bb401922886544156ed06048a21950855bb419022886541134ed08426a00fc904d3b41209a803f22134ed04286a00fc844d3b4190a28041209530ce8642a013c80cd33c2109a803314134cf04826a00cc484d33c10a1a803311134cf06428a00e44254b43a190a8069103530ec6a84201425054c3b29a108050921530eca864201424454c3b2a190805c90952f0c864a201fa3054bc31a128807e8a152f0c648a201fa2454bc31aa10806064152f0ca684201818854bc32a1908060611084c02a0450448838007e3a7) a1bTRLRR

set_option maxRecDepth 100000 in
private def a1bTRL : E19B.Tree :=
  a1bN a1bTRLL (a1bU 0x108522ceceb0826482f0a6eca826b04d0eca8064021314cea86420094884c533a9a108025211314cea64820094824c533a990a0025205314cea6420809480bc354aa1908025120f0d52a68420094443c354a99208025108f0d52a64280094413c354a99082025103750cea86420093085d433a9a108024c11750cea64820093025d433a990a0024c05750cea6420809300db454aa19080249216d152a68420092445b454a992080249096d152a64280092415b454a99082024902f4d16a86420091283d345a9a108024490f4d16a64820091223d345a990a0024484f4d16a6420809120cb545aa19080242a12d516a68420090a44b545a992080242892d516a64280090a14b545a99082024283881440a407001c007e3c6) a1bTRLR

set_option maxRecDepth 100000 in
private def a1bTRRLLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3b083282a30b92a1b9b929a9212098b054c3b2a1900e3d405730cea8640381a245cc33aa099053e885350eca842615c1414d43b2a1081dd25038032091110c0c08a209406404a038007e0ab) a1bZ)
 (a1bU 0xeca28ae608ca4ce8e2470ec86442c62a1350cea86024d5e024d433aa1881357805350cea86205195044d433aa18093af409350cea86204ebd0154c33aa1188462889530cea8426118a214d43b2a1908410511350eca86420f71424d43b2a18903dc5052411030a0c02a109406204c038007e14a) (a1bN a1bZ
 (a1bU 0xceac0c8aea446e6ae8648a228462c134f0ca86421bb9224d3c32a18816bc4838034052211110c0a0894089064052038007e04c) a1bZ))
 (a1bU 0x32a2a1bc39ac313a32c21bb2c218099108085bc4b2a19082ce9214f12ca68240b224153c4b29a0812c8903350eca4862094124454bb291a08254489152eca2468088121454bb2891822204832f50ca84620a68a844d3b291a082102892f50ca428607e8a14bd43290a019fa283881421241108c40a107001c007e169) (a1bN (a1bN a1bZ
 (a1bU 0xae8ea4a8eecae86d0ac46c4626822041350eca86241a44414d43b2a18816911038114212090c0c40a8092061058034007e04b) a1bZ)
 (a1bU 0xc4e0ca0ea8c2cf0ae68d062a62a8482641530eca486210fc4254c3b29209843f105730cea846210fa225cc33aa109843e885730eca64821289425cc3b2990a04a2505730eca6420929940d4c33a91a084a2489530cea462812892154c33a918824a64838034112210c0c20a1094064038007e14a) (a1bN a1bZ
 (a1bU 0xa60cacae8ecae68e826c48a2624152d0e8a2461c812854c3b2a19087244918094052111210c0c02a2094088464050838007e04d) a1bZ)))
 (a1bU 0xc830a0e8ce08cb0c2a726c42a30e464e24681350cea8206453c884d433a810a193b205350cea042684ec80d4bb42a009914f0a152ed0a024864ec2154bb428091a13b08374d0ea2806453a445d343a900a193a90574d0ea402684ea40dcb3c28209914e89172cf0a204864ea215cb3c28811a13a883370eca02864539824dc3b28902193a605370eca240684e980d5bc328821914e50956f0ca420864e94155bc329081a13a503809411140c20a404c038007e248) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3a8a32b2a233ab98b33a1981208119084dbc32a09906661a0d1374a824619606154c3b2a190864c183805481221140c20b008c064050829007e06b) a1bZ)
 (a1bU 0xb0e2cb00ec870eaa6cecea86842846421730eca86025396025cc3b2a18814e5805530cea862052ad045cc33aa180945d409730cea862051750154bc32a190848c51152f0ca846211c94254bc32a1098472505530cea864212392854c33aa19083c449152ed0a84620dc92254bb42a1098372485221141082c02a109208c064038007e18a) (a1bN a1bZ
 (a1bU 0xc0c80ca4e2e6246a8e26a8446a82c1530ce8a6043c4a2154c33aa1009ed2883350eca86403c49424d43b229081ed25038094052111410a0c10a409206204c038007e08c) a1bZ))
 (a1bU 0xac6902ca08ece8c2c48e6504e426862a1730cea24860e36045d433a9a09038b409730eca86420e250154bb429920837d08952ed0a64280d2c2154bb42a189036f08352f0ca84620d41484d3c32a1188340509221140c02a089048c064049038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xc08e0cace6e2caea6228a6464c2481730eca68421b5a445cc3b2a18816d490334ed08a6421b49284dbb42a11886c2485805403241121088c08a208c061054038007e08c) a1bZ)
 (a1bU 0x300cacea8aec6ce8f06a68a4248642134f0ca864217a50154bc32a19085e6891530eca86421782214dbc32299085744a134f0ca86421679244d43b2a19085304858092111210c0c02a2094064050838007e0cb) a1bZ)))
 (a1bU 0x302a3abc94221c3b2bb288bc22a1341188990054c3b2a0109937811530eca840264de0254c3b2a1081937805530eca804264d50454c3b2a1009935409530eca842064d50154bc32a19080d891152f0ca846203624254bc32a10980d8905530cea8642049a2854c33aa19080e4891530cea846203922254c33aa10980e4885350eca86420339884d43b2a190809c611350eca84620271824d43b2a109809c60534cf0a86420431284d33c2a19080b649134cf0a846202d9224d33c2a10980b64852031210c0c02a4054038007e2a8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2bc31838a32a30aa2b21aa091931188053cdb2a190864dc0136ed0a64029496024dbb429920854f803750eca826056f5014d33c2a0091d22c11241121090a209048c060854048238007e0ab) a1bZ)
 (a1bU 0xaf0826ca0ec8ec884e2c4704c426862a1750eca84603026015cc3b2a1188413411750cea864212a5025d433aa1180c0f40552ed0a864211642454bb42a118834f089530cea84260c7c2154c33aa190845108352f0ca864212d14454bc32a19084b2505221140c02a109088c06404a038007e14a) (a1bN a1bZ
 (a1bU 0xeced068c4eac648ea2a26844826a01530ec8a6421b49485cc3b2a09816b2503530cea86421c312454bb42a0901ec84838034052091410a0c08a209108c064038007e08c) a1bZ))
 (a1bU 0x2bc2a32a30b9a3b2b43a29390c21180809905d3b42a19082e44a1750cea64820b39225d3b42990a02c848574ed0a64208b2120cbd4329a1082e4311314eca46820b38c24bd432918a02c83052f50ca46208b20c0d3b44aa19082501a16cf30a684209406453b4c2992082241894ed30a862408806153b4c2a1881220183809411281140d00a208c064007e1a9) (a1bN (a1bN a1bZ
 (a1bU 0x303283a2b3b98b0ab9a09a918913205cbb4299200ea888336f0ca48261ad9444dc3b289a106b4509821403241105088c04a109406204c038007e06c) a1bZ)
 (a1bU 0xc0b0e86e6ca4ec6cac84e244a828260156f0ca8640360e0155bc32a1900d81409570eca8642159d014d3c329a10856909152cf0a842614cc2154b3c2a1908553083241120c02a109408886205104c038007e0cb) a1bZ))
 (a1bU 0x2b0ec8ecace6a8ac9048c4eea864060642214ed30a8642095e0453b4c2a19082558094ed30a862409560153b4c2a1881255803152f6a8642094122454bdaa1890250485152f6a8620494120b4d5baa1908250308d356ea86240940c134d5baa1881250303421281140d00a208c064019007e149) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3392b283aa1338bc420b0a18a19192854bc32a1810e7f80952f0ca864039fe0154bc322988168140952f0c8a6025a050154bb421a90867c491530eca864215a12254c3b2a18905684852111410a0c02a209108c064052038007e0eb) a1bZ)
 (a1bU 0x3831c2902a30b3ab32ba10bc209891229845cd328189250388136f0ca04682db60855c3b282091b7b80936f0ca06428dde0155bc32809a14f5421370eca0268541d044d43b2a189035d0a1350eca28640ff4244d43b289a103dd089350eca26480d842154c3b2921884468a1530eca2684114a2254c3b28a19046a885241102c02a109406085044c038007e1aa) (a1bN a1bZ
 (a1bU 0xe0a68c26e24cca8c28a6482a64018094032111210c0a2094088464050849038007e00d) a1bZ))
 (a1bU 0xcb086eacb0e88b04ce8e64c4242686201750cea48602e66015d433a9a108417409750cea486030550154c33a9920833308952ed0a64280c5c2154c33aa190835f083530eca86420d09424d43b2a1890322505241120c02a089408906104c038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x32ab03292423b123b2190938989a854c3b2a1908701821370cea28065af9244dc33a882196e24894032051090c0c04a4091088262054038007e06c) a1bZ)
 (a1bU 0xcea2c6b08e24cc4ac68e8644a82620152f0ca680256ae0254bc329a0815ab80552f0ca6802587d0254bc329a08161f40534f0ca864217e1224d3c32a18905f84852211030c0c02a109408a064051038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRLLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x82ca8ceb0ac66e4a842e64ca4826201530eca846035c9485cbc329a100e0051152ed0a684215912454c33aa11885e24894052111410a0c02a209088c064038007e08b) a1bZ)
 (a1bU 0x10246ea4a8ce6ea8cac42eca6860e04228172ed4a84621221225cbb52a091846c48572ed4a824071b120c3cd32a19084883110f34ca842611b0c143cd32a1081c6c303821441281108d00a408906201c007e0ca) (a1bN a1bZ
 (a1bU 0x382a032bab193a93399a10a90b18a05cc33aa18906e88a172ed0a28461b22244d3c329a1087045118054092111210c0c02a0894064048438007e06c) a1bZ))
 (a1bU 0x2b410bb2c03b21abb39b2c2b921a0a119085cc3b2a1900aed809730eca86042bb6015c53b2a18812eb481730eca864209ed045cc3b2a1810a7f409730eca864029fd0154c3b2a1908273091530eca8462073c2254c3b2a10981cf085530eca86420a1420d4bc32a19082ac51152f0ca84620a894254bc32a10982a2505530ec8a64209792854c3b2a1908198491530eca846206212254c3b2a1098188485221140c02a109208c064038007e229) (a1bN (a1bN a1bZ
 (a1bU 0xaec68ccec8ae62a2c24824a668401730cea08247a960155b3c28218969f4092211030c0c02a0894089064051048438007e04c) a1bZ)
 (a1bU 0x4cf08acb0ca6cca4e46826648282a01570eca8246150e0255c3b2a0918541411570eca824614fd014d343a9920852d08952d0ea642814d42154b3c2a1908523083241120c02a049408906205084c038007e0cb) (a1bN a1bZ
 (a1bU 0x2ccc6a82ca688a46c62a4842018094052111210c0c02a2094088464050849038007e00e) a1bZ)))
 (a1bU 0x32c03b22a8a33c1322b9b11c2ba190a0918054b43a9a0091e109152ed0a4860275c2254bc329a1081f0c2152f0ca680427bb025cc3b2921809eca09730eca8624079a8154bc32a18091a052156f0ca84620639425d3c32a100999050334d0ea860426f1284d343a9a0109ba49134d0ea468206b9224d343a9180a1b04838034052211409108c064038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe20cab08ea6e6c504e2c864a426c281530cea684219942154c33a8918262508372f0ca648039da425cc3b298a015d8903370eca468039c1224dc3b28a181544483821411209140c04a108c064052038007e0cb) a1bZ)
 (a1bU 0x3b214032832a2b3b9a34239a98a92098905c53b2a18094f3481730eca86421285024d43b2a1900bfb0a1530cea468030542254c33a992083eb08574f0ca486213e2444dc3b29a10833e491570cea64820eb12255c33a91a00b28483803211140c04a088c064052038007e12a) (a1bN a1bZ
 (a1bU 0x18328aa9b2a30b22310a899211804d33c2a091871ac058094112051210c0a029408906405084a038007e02d) a1bZ))
 (a1bU 0x6f0ca0ae80ca88ec864eec4642842c62a1530eca64820f6e0154c3b2992083d940952ed0a86240daa2854bb429a090330891350eca68420df1444d43b2a19083a25092111210c0c02a0894064048438007e0ca) (a1bN (a1bN a1bZ
 (a1bU 0x32b2a3b39ab91b93210a19a28908054c3b2a19086f7405750cea86421b71245d3b42a01896e44838032111090c0c08a2094088464052038007e06c) a1bZ)
 (a1bU 0x33a8b2a1c3b1a8932b1392192188a8054c3b29a0815a3805530eca682057f50254c3b29a0815fb40552f0ca864217e12854bc32a19085b44852211030c0c02a4091088861054038007e0ab) a1bZ)))
 (a1bU 0x32a02b1c3b0391c0b499aba4420bb10a18a9054c3b29a010957111530eca6084255c424c53b290821958c81530eca8642053b0854c3b2a019093ac11530eca860424eb025cc3b29a100932a11730eca648024ca825cc3b2a1081954a03530cea864023522854c33aa19008a4891530cea846022922254c33aa10818da883370eca864024a9484dc3b2a1900922511370eca84602489424dc3b2a1098140505350cea82064449284d433aa18108f2491350cea806423c9224d433a988211484858054032210c094064038007e2a8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe8c02e0ca8ce2e864e8c6a62468c42a1530eca864036cd0154c3b2a19085b340372ed0a8462189a215cbb42a1180e2688336f0ca84261869414dbc32a1081e1a503811241121088c08a209406104c038007e0cb) a1bZ)
 (a1bU 0xca0c9026aecec510a8ecea44286a6482152ed0a8426132c2154bb42a1081ccb08372f0ca82461333015cbc32a0901cccc0374d0e8a0643322425d343a288194c690574d0e8a204731a40d5c33aa1810cc8611570cea802653198155c33aa0091cc6603811409241120a208c05404a038007e14a) (a1bN a1bZ
 (a1bU 0xe0e80caaec4ea6e6c46842a42c628172ed0a46821c42225cc33a89a016a8883350eca62841c41424d3c329810a6a85038114212091050c0c04a2094064049038007e08c) a1bZ))
 (a1bU 0xf0a840ca8ecb2846f0a84d0906ec626242014d30ea86420c4f004db438aa0192ff80936d0e2a8604bfe014db438aa1902ff803730cea680429cd025cc33a9a100a73405730cea684209cd00d4c3b2a1810a72c09530eca864029cb0154c3b2a1908272c03730eca68420c29445cbc32a190824c50972f0ca86240931415cbc32a188124c503530cea86420c292854bb429a10824c48952ed0a682409312154bb429a08124c483221141090a109208c064038007e249) (a1bN (a1bN a1bZ
 (a1bU 0x30b2b39931a0b3a12a29192188a804d43b21a900eca4914052111210c0c02a4091088862054038007e02c) a1bZ)
 (a1bU 0xe0ca8c4cae68ca8ac684e462862a2401730eca68403506015cc3b29a100dc940972f0ca486034bd014d3b42a19085be4a134ed0a84621541224d3b42a189054e485221141082c02a109088c064051038007e0cb) a1bZ))
 (a1bU 0xe0c6a0ca8ed0a86904c704e6ce82844622a152d0ea68024a7e0254b43a9a08129f80552d0ea68204a2d0454b43a9a0091d340952d0ea6820474d0154b3c2a118828688952cf0a84260a1a2154c3b2a190823e621530eca864207098454c3b2a19081a6609530eca862406998154bc32a190820452152f0ca864205f14254bc32a189017c5052031410a0c02a409104c038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3031b1c2a3ab923a9ab932918a21088054c3b2a1908678c11730cea864219530154bc329a100d8051152f0ca842615e94154bc32a1081e6050372ed0a864219b9285cbb429a1085aa49172ed0a842614e9215cbb42a1081dd64838034092111210c0a2094088864038007e12b) a1bZ)
 (a1bU 0xc2a8ecca8a6ec4cea82e84700684426021750eca864211c0a45d43b2a1188488289750eca826411b0a15d43b2a098146c28334f0ca86421220644d3c32a118847018934f0ca862411b0614d3c32a188146c183881409241120c10a209407004c007e10a) (a1bN a1bZ
 (a1bU 0x3032b2baa329b219a0929209890054c33aa0990728c058114092051210c0a089408a064050249038007e02d) a1bZ))
 (a1bU 0xc8f0aca6d0ee24ce8308c4a4a62264801530eca864030fe0154c3b2a190843f803530cea486210c22454c3b298a1041e885530eca6280507a20d4c3b2a1098376505530eca84206dd940cd433a9a1083fe491350cea64280f89214d433a990823e24834212091110c0c08a2094064038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x23b33a2b20a9310ba091a92a1988055b3c2299086ca4a1730cea86403bc1225d3b429a0906984858052091210c0c02a2094089064051038007e06c) a1bZ)
 (a1bU 0x39ab23832a30ba34389a209099311a85cbc32a1900e1180572f0ca8642184d025cbc32a1900e1540534d0ea86421829224d343aa1890588485241121090c02a109088c062054038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRLL : E19B.Tree :=
  a1bN a1bTRRLLL (a1bU 0x32a13b9b2a0abcc1b1243b2c32a1ca1b9081900853b44a9a10808b0914ed12a6482022c2253b44a990a008b0854ed12a6420822c20db3cc29a10808a9116cf30a6482022a425b3cc2990a008a9056cf30a6420822a40dcc33aa190807c621730cea684201e1845cc33a99208078609730cea642801e1815cc33a9908207860330ed4a864201d1284c3b529a10805449130ed4a64820151224c3b52990a005448530ed4a6420815120dbc532a19080743216f14ca68420150c45bc532992080543096f14ca64280150c15bc53299082054303821501240c40a801c007e2e7) a1bTRRLLR

set_option maxRecDepth 100000 in
private def a1bTRRLRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3a3032832a13ab9aa3a11989292098b05cbb429a100d6c891350eca86421591444d43b2a18905305058052111210c0c02a2094064048838007e06b) a1bZ)
 (a1bU 0xe6caca6e0ca904c64ece87082442862a1350cea86024fbe024d433aa18813ef805350cea862051ed044d433aa18093c1409350cea86204f050154bb42a190846288952ed0a8624118a214d43b2a19083b2511350eca86420d31424d43b2a189034c5052211030c0c02a109406404a038007e14a) (a1bN a1bZ
 (a1bU 0x13b2831bb22bb3a1aa09b11a0a8904db43aa1180f084894052091110c0c02a2094089064052038007e02c) a1bZ))
 (a1bU 0x2413b298a04329c3b2993b329a3809a9210854c3b2a11882e0c09530eca84260b830154c3b2a1081ae0c02f350ca84620b61823cd432a10982d8604f350ca84206b6180bcc532a11882d6508f314ca84260b59413cc532a1081ad6503881411241120a209404c038007e129) (a1bN (a1bN a1bZ
 (a1bU 0xe0ca8ca82ae2e4a48c42648626ca012111210c0c02a4090888460454048838007e00c) a1bZ)
 (a1bU 0xaece848cb08c4e4ce62904a664282ac601809411281140c20b008c064058007e00a) (a1bN a1bZ
 (a1bU 0x301ab20b1391a2890aa1a0b1a90054bc322980972cc038094052111410a0a209108c064052049038007e02d) a1bZ)))
 (a1bU 0x183b0ac2c3b3b2a2a1b1338c1929210a18805cb3c2a18811bf81172cf0a864026f6025cb3c2a18109bd80556f0ca862046ed0255bc32a18091bb40534cf0a846206d4224d33c2a10981b508534cf0a864206dc20d4bc32a190819891152f0ca864206224254bc32a1890188905350eca864206e1824d43b2a18901b8605241120c02a208c054049038007e1a9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3b0822b03b2a39b92939891a29908a3054c3b2a1908671811530cea86421616015cc33a9a10865289172ed0a8426177a215cc33aa188165e88334f0c8a64219b9484dbc32a09906385054032411090a0c08a209406104c038007e0eb) a1bZ)
 (a1bU 0x2c0ca08e4d0a8468f10e62a8a646242c152ed0a648212bc2254bb42990a04af08572f0ca486213ba425cbc32920984ee905570eca684032918255c3b29a010ca4605570eca6820529980d5bc329a100bf448956f0ca68042fd12154bb429a081480483803421241110c10a208c054038007e14a) (a1bN a1bZ
 (a1bU 0xcce26e42caec8e648c6a84284a02618034112091050c0c40a2098068052034007e00c) a1bZ))
 (a1bU 0x2b4193b1b42392338a99b8a8a0a9219005cc33a9a0813b9809730cea68024ee6015cc3b2a1810bb7409730eca86402edd0154c33aa11883b5089530cea84260ed42154c33aa19083b308334f0ca86420ec1424d3c32a18903b0505221140c02a409208906104c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x231b8329b939a29399a9090aa20b054c3b2a19086ed809530eca86421bae00cdb43aa10986e04834112051210c0c04a109408a064050838007e06c) a1bZ)
 (a1bU 0xc286ea0caace24eb0e4c648a42c8261350eca864217c6025cbb429a100d6a89172ed0a84621472214d43b2a19085825114052111210c0c02a2094064048838007e08b) a1bZ)))
 (a1bU 0x6d0a92d0f0a82c48ecad0ea868a6e240202461530eca864205160254c3b2a1890145805530eca8620451600d5cb42a190811a4a1570d2a648204112255c34a990a0104485570d2a6420841120bcdc329a10811a310f172ca46820410c23c5cb2918a0104304f172ca46208410c0cbdd42a19080c41a0d6f14a68420310643c5cb2a11880b2188f172ca842602c8613c5cb2a10818b2183411281140d00a208c064007e208) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x20b2b0b2a322b39a1129b981290218883d5c329920865018936d4ea64281938614bdb42a0109e4c183821481205140c08b008c06405102a007e06b) a1bZ)
 (a1bU 0x1230b028a4ec68ecaeca8ca4e860404622172ed4a648212f1225cbb52a189045448572ed4a8620515120c3cd32992084bc3090f34ca86241150c143cd32a1881454303809441281120d00a408a06101c007e0ca) (a1bN a1bZ
 (a1bU 0x1c3832a3ab4130b8a2b8a2b18a111854bc32a19086d252152f0ca68421be14454bc32a1081e9c50372ed0a68403b59245cc33aa18817044838034052211090c0c08a109408a064038007e0ac) a1bZ))
 (a1bU 0x3a98832b29ba429bb9942c4a131320a19085c53b292081b07481530cea68420c150854c3b2a18902f5409530eca86420bd50154c33aa190827d0a1530cea8462079c2254c33aa10981e7085730eca48620bf2425cc3b2920982fc905730eca86204ad94854c3b291a082b4509530eca46280ad1414d43b2990822c2503730cea86204961285cc33a9920822e489730cea642808b9214d433a99082230483803211140c10a208c064038007e229) (a1bN (a1bN a1bZ
 (a1bU 0xeccacea86cac68f048a266482240156cf0a86241ab1244db43a98a106ae4894032051090c0c04a109408a064052038007e04c) a1bZ)
 (a1bU 0xec40c8a0c8a2e62e88e4668a22644ac1350eca864216be025cbb4299200d9c88972ed0a8642164a214dc3b2a1900dac511405241121090c02a209406084c038007e08b) a1bZ))
 (a1bU 0xcb002920ae6c8b08e4ec7084ec4268a642152f0ca860249e42454bc32a018927908952f0ca80642a0b0454bc32a1810a82c09730eca86402a02845cc3b2a1180a80a09730eca842609f2814d3c32a1810a6c51134f0ca806429b1424d3c32a0811a6e50352f0ca82046991284d343aa18109c849134d0ea80642721224d343aa0811a464838034052211409208c064038007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x4ea0ca0cae8464ce90ce686c246228a1530eca86403a1c2454c3b2a1810d85085730eca86025a22445cbc32a1900e74909370eca86421a09284dc3b2a188163e483803409241120c04a208c061054038007e0cb) a1bZ)
 (a1bU 0xe50c6a8e0c8ae2cec90628e82264c46a1750eca8640342e015d44b2a1900d09481730eca84620f2d045d3c32a19083cd409730eca84602f3d0154c3b2a19083d5091530eca84620f942254c3b2a09183d3085530eca8642118c20d4c3b2a19083b0491530eca84620d492254c3b2a1890350485241120c02a089108c062054038007e18a) (a1bN a1bZ
 (a1bU 0x700caea6e686a8ec84a2682424c136cf08a2641c812854b3c2a0118f1c4838034052211090c0c08a4092088461054038007e04d) a1bZ))
 (a1bU 0xeca0c8a810acf06cec4846f064284262a152f0ca684210b6015cbb429218842689172cf0a2486106a2154b3c290a01c1e883350cea68420d19844d433a990a032860552f0ca86421019484d343a990a03ea505403241111088c08a209404c038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xc8cace8ea68ae68eca46268242401530eca86421c0d045d33c29a0906ac49174d0ea82641b69225cb43aa08196a44838032051090c0c04a409108a062054038007e08c) a1bZ)
 (a1bU 0x3b1aa90322b8b3b138a1a0909a311a85cc3b2a1900dad805730eca8642187d025cc3b2a1900e0140552d0ea684216692254b43a9a090586485241121090c02a089108c062054038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRLRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2ae6e0ca8e4a6b0ce4c84c86284a621730eca68421671445cc3b299208614509530cea684038512454c33a99200d9c4894032091410a0c04a109208c064038007e08b) a1bZ)
 (a1bU 0x8ce2ea860cae4d0ca84b02e6a442c8261530eca8642129e0854c3b2a1900ca3805530eca8642128e00cd43b2a19083ff0a1350eca86240f8c214d43b2a18813e3083730eca62840dda415cc3b298a01376903370cea62481159214dc33a98902456483411209140c08a108c064052038007e14a) (a1bN a1bZ
 (a1bU 0xe0e88eca6aeac8c2e6c684a2644201530eca86421c33025d343a299086cc4a1530eca84603bb92254c3b2a18816b04838034052091210c0a2094089064051038007e08c) a1bZ))
 (a1bU 0x418822b9b3832a1a34133abc12992a30918854c3b2a18902f9809530eca86420be60154bc329920828c90952f0ca64280a324154bc329908228e90352cf0a864209da2854b3c2992081d288952cf0a6428074a2154b3c29908228a883350eca864209f1884d43b2992081e6609350eca64280799814d33c2a19082da4a134cf0a648208f1224d33c2990a023c4854032111210c0c10a4054038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0xe068b06ca6e8ac64acc424a282860172d0ea86241ac6014dc33a9a1086b14092111210c0c02a409088a060454049038007e04c) a1bZ)
 (a1bU 0x3b29a9832a1c3b9339b2209132089a85cc3b29a100d6f809730eca684035b6015cc3b29a100d6b40552cf086a4215a12454b43aa189052c4852411110a0c02a109208c060854038007e0ab) a1bZ))
 (a1bU 0x32c2389bb283aa228bc29442139192089b04db43aa1081a3581136d0ea842068ce024db43aa1009a3380552d0ea862048c5084db43aa180922f40936d0ea862048bd014d343a9a10822d09134d0ea46820604224d343a918a0181085350eca4286089a844d43b2918a01f8a09350eca468207e28154c3b28921822a621530eca642808698254c3b29920821a605241102c029408a05104c038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x38311a431b29bb2313a89a8892a219005d43b29a108635805750eca684219cd025d43b29a100de540534d0e86a4215a4244d33c2a118859b08952d0ea8426145c214d33c2a19085bf083241120c02a089108c06105404a038007e0eb) a1bZ)
 (a1bU 0xe704c0c60c8a42eea46902e42a848a62c1712eca684033f52054c3b2a11884a3409530eca84620e75014d43b2a11884010a1530cea6482105c224d43b2a09903df085750eca248613d24155c33a992083d6489370eca82460c692155c33a91a00b68483803211140c10a088c064052038007e14a) (a1bN a1bZ
 (a1bU 0x2b03291a23b3b11923189b8a092854b3c2a0118f1a4838034092051210c0c04a409088a061054038007e02d) a1bZ))
 (a1bU 0xe6c46c8a0ca88f042690e2a2a824e64c1350cea86420fee014d433aa19083f9409350cea86420e3d0154bb42a19083f689152ed0a86240cda214d43b29a108380511350eca86420e99424d43b2a19083205052111210c0c02a089406404a038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xe0ca8c46c8ec86e48c42686a224a0174ed0a08265b8e0155b3c282109ee54092031210c0c02a1094088864051048438007e04c) a1bZ)
 (a1bU 0xce48c6b08ee2c2c46c8e6a22a84460152f0ca648218360154bc3299208615405530eca86421829244d43b2a19085484852211110c0c02a409088a060854038007e08b) a1bZ)))
 (a1bU 0x29a4bb9c33ac210a33a9ac3b2232940810109854c3b2a190816d811530eca846205b60254c3b2a109816d805530eca842065b600d5c34aa1908166491570d2a846205992255c34aa1098166485570d2a8420659920bc5cb2a1908166310f172ca84620598c23c5cb2a1098166304f172ca84206598c0cbdc32a190815c1a1530eca864203106454c3b2a11880c4189530eca842603106154c3b2a10818c4183421281140d00a208c064007e228) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xa62eca0ec8e6ce4c842e48c482626a1530eca8620598e0454c3b2a188157d805530eca8620597d0254c3b2a188155f40534ed0a86421971284d43b2a18905bc4852211030c0c02a4092088861054038007e0cb) a1bZ)
 (a1bU 0xeca0c8a08ae66e2c82e4e4d04862246ca152f0ca864213760254b43a9a0094d891172d0ea846030924254b43aa1098426905530eca864213398454c33aa190833e60952ed08a64213192854bb42a19083fa489405241121090c02a208c054038007e10a) (a1bN a1bZ
 (a1bU 0xcc6e0cae4cec90a8e486a4242a8261530eca86403c322454bc32a1900ed4883350eca86421b49284d3c32a19086b84858054032091210c0c08a2094064051038007e08c) a1bZ))
 (a1bU 0xa090ec6ceae86ca8630ca62e2426844c01730eca24680cae045d433a9a090329409730eca86420c9d0154bb429a10831f091530cea64280c842154c33aa189031d08352f0ca84620c91484d3c32a1188322509221140c02a409048886104c038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x1b2b323b09b22b89a093a9a09290054c3b2a1900ed380574cf08a6421b392454bc32a10986c64854032091210c0c08a409108a062054038007e06c) a1bZ)
 (a1bU 0xc8cea8aecc648cb0486e6a424268201530eca864217660454c3b29a108554891530eca6482164a2254c3b2a1908528883350eca86421751284d43b29920853a4894032051090c0c04a2094064051038007e0cb) a1bZ))
 (a1bU 0x2bb02b3c1a3b29a1b3ac2141b129209890805cc3b29a1082c0c1134f0ca26840af3014d3c3289a012bcc03314eca64820ae2824bd432990a02b2a052f50ca64208aca80cc3db2921882b09112f14ca26840aa2414bc53289a012a89038214812111408c064050838007e129) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x282a13a3ab33a1bab3c1931920988900454bb28821968ec81350eca2486176b0854bc32909a05d8c1152f0ca826417322854c3b28a19051e89152f0ca2486171a20cd3c32a099053c4a1350eca28641809244d43b2909a06384858094032211110c0a4090460854038007e12b) a1bZ)
 (a1bU 0xc40accb08ed0a8f062702ec628a428641530cea860253842854c33aa1180c3d089730eca64803102425cc3b29a0904ee905350eca860433594854c3b29920839c509730eca46028e8140cd433aa1810cbe4a1530cea64821281225cc33a9180a4a4483803405211140c10a208c064038007e14a) (a1bN a1bZ
 (a1bU 0xcc08c6aee2a82e62648aa86424c1370cea68241c912455b3c2a00997284838034052111090c0c08a4092088462054038007e04d) a1bZ))
 (a1bU 0xecb020c8a5086eca882ceca64686422a010f36ca862411570055bc32a0190c5381136f0ca68240c8e00dcc3b2a1810b61409730eca84620c6500d4c3b2a1900b72c05530eca84260c8300cdc3b29920844c489750eca824611392154b3c2a00994444832051210c0a409088a061054038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x81b032bb13a12b0a3a1ab110aa0985cc3b2a11886b290572f0ca86403bfa40cd3b42a09186b84858114032091410a0c08a208c064051038007e06c) a1bZ)
 (a1bU 0x32830823ba931b893b29a1189a90b204d3c32a190862b10552d0ea2480789440dcc33a99200e30a09750eca826058ba80cdbb4289a015ea483821411241088c049108c062054038007e0ab) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRLR : E19B.Tree :=
  a1bN a1bTRRLRL (a1bU 0x3832a2b4c21b94a1c31acc229bba3289190880534bc29a108105c0156ed02a640840e0155bb40a9920103803750cea0428635d085cbb42a118089940572ed0a8462026500d4c33a982108e4c1152ed0a680422db0254c33a921808a8c05530cea486202a300d4b43a921880fc91152d0ea426803e24154b43a909820f8903530eca846202e9884d43b291a080c0609530eca468202b98154c3b291a008ae60334ed0a486203812454b3c291a080aa48934ed0a26840299214d3b4289a010a64832111090c0a408a054038007e2a8) a1bTRRLRR

set_option maxRecDepth 100000 in
private def a1bTRRL : E19B.Tree :=
  a1bN a1bTRRLL (a1bU 0x2cbb21401cbc339342a1a1cabb2a22c3109908804b5c3a9a108079c012d70ea684201de204dc3b0aa019057809370ec2a860415e014dc3b0aa19005780374f0ca208641a5045cc3b29a010833409730eca684020cd015cc3b29a10803340352d0ea684201ac2454c33a9a108035089530cea682400d42154c33a9a081035083350eca028641a30854bc32a1810832c0952f0ca864020cb0154bc32a1908032c03730cea864201aa285cb43aa190803488972d0ea862400d2215cb43aa1881034883750eca684201b1844d43b29a108036609350eca682400d9814d43b29a08103660334f0ca864201b1485d3c32a190803650974f0ca862400d9415d3c32a1881036503221140a409104c038007e3a7) a1bTRRLR

set_option maxRecDepth 100000 in
private def a1bTRRRLL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x3203281bba8913ab3b18891aa1930a054b43aa1081e3f103750eca860438ea815cc3b2a1081e36a0356ed0a864037d1224db3c2a1009df04838094052110c0c109408a064052038007e0ab) a1bZ)
 (a1bU 0x3830aac3114239b2a093ba9b11a1a08b0043cdb2a1908471c0136f0ca86402d4e014dbc32a1908353803730eca86402f55015cc3b2a19083d540352f0ca68042f130254c3b292180ba6c05530eca48620e9b00cd43b29920846e48934ed0a684211a1214d3b429a100c684832091110c0a4092089062054038007e16a) (a1bN a1bZ
 (a1bU 0xaccae8cceae86c64e624848a26201730cea86403c21225d3b429a0906ba4858052091110c0c02a2094089064052038007e04c) a1bZ))
 (a1bU 0x38293032a3241bac09b943b3a30a0989192854c3b2a0109adb811530eca84026b6e0254c3b2a1081adb805530eca8042677d0454c3b2a10099df409530eca8420677d0154bb42a19081d889152ed0a846207622254bb42a10981d8885350cea86420811844d433aa1188204609350cea84260811814d343aa190821451134d0ea84620851424d343aa1098214505241121082c02a209404c038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0x33b2b23b128bc3a9a891b11a0b89a010544bb2a0109e943210f34ca68043a38c43c54b29820968e3098114092031050c0c20a4098068054007e06b) a1bZ)
 (a1bU 0x70cca8c84f06e4aca864ea86208e604221730ec8a6421449845cc3b2291884f0609730ec8a42613c1815cc3b229081cf06034ed308a64214486453b4c2291884f01894ed308a42613c06153b4c229081cf0183811481241120c20b008c05402a007e10a) (a1bN a1bZ
 (a1bU 0x6a0caf090e6a86ec8a42628442c174d0e8a6421c89285cc33aa1900f1e4838034052091210c0c08a2094089064051038007e04d) a1bZ)))
 (a1bU 0x904e2a702eec24ac27090ec6448ea6c6a84021881441300d00a406801c007e008) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x33a1b283aa1421baa2b929090a198b05cc3b29a081581809730eca68025606015cc3b29a009653409730eca6820594d0154c3b2a190866a4a134cf0a86421549224d33c2a1890552485241121082c02a209108c061054038007e0eb) a1bZ)
 (a1bU 0xeca0c8a0c6aee4c42cee902626844268a1530eca864213b6015cc3b29a10845c891730eca8642108a2154c3b2a1900ce6883350eca86420f31484d3c329a10849c51134f0ca64280de1414d433aa19084a84a1350cea68420f012454c3b2a10983884854032111090c0c08a2094064038007e14a) (a1bN a1bZ
 (a1bU 0xccc0ae4ac864b08ac6a862464822e1530eca86421bd94854c3b29a1086b851152f0ca64209c0140dcc33aa18906b84a1730cea68241bd9245cbb429180a7004838034052111090c0c08a2094088464038007e0cc) a1bZ))
 (a1bU 0xe08cad0a80cad086e4d084e664246228a1350eca84602e86024dc3b2a1180b9f805350eca46820e144254bc328992036d10552f0ca84602ddc40dcc33a92188356891750eca46820d1a225d43b289a10328885570cea48602e69244dc3b290a1838c4854212110c0c02a4092060854038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x1a333a2ab9aa33922ab109209898054c3b2a19086df40974cf0a64821af1225cb3c2a10986dc4858112211050c0c02a409088a061054038007e06c) a1bZ)
 (a1bU 0x33024183a2bb2311b93a3290a19098a84d43b2892185ecc21530cea426817ab045cc3b2a09185e092172f0ca48621632445cbc3298210dd0903350cea842615e9284d433a990a05a6485809403221141090a048c064050838007e0eb) a1bZ)))
 (a1bU 0x6ac2e4f29100cae8e8ad06ecaa912604826421172eca684204f50245cbb29a09013d405172eca682044f500dcc3b2a190811492174f0ca486203d2425d3c32920980f490574f0ca482063d240c5d3b292188130609174eca482604c18145d3b292081930602f750ca864204a14845d3b2a1188120509174eca842604814145d3b2a1081920503881221140c10a404c038007e1c8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xcf0a20e84c8aca82cee4c48626a642012d70ea8642193f004db43aa190851b803730eca6840354d015cc3b292098533403530cea8604354b0254c33aa1188532c032091410a0a049108c064052049038007e0cb) a1bZ)
 (a1bU 0x3a294032a2bc31a39422a39b318989090043cdb2a19084bdc0156f0ca6804322e0255bc3291a00b4380556f0ca46820d0e00dcc3b29a100b35405730eca68420cd500d4c3b2a1900b80c05530eca86420e0300dcb43aa19084b84a1570cea682411292155c33a9a08144a4832211110c0a4092089060854038007e16a) (a1bN a1bZ
 (a1bU 0xc2aa8c8c6c28e6aca84068206a4421805481221140c20b008c064050829018207e00c) a1bZ))
 (a1bU 0x31c3bb2a29c3b3893c121c2a308a9118a0054c3b2a1810b05809530eca86402c160154c3b2a1908305803530eca486207944254c3b2920981e5105530eca4820679440dcc33aa11881e4889730cea84260792215cc33aa10819e4883730eca648208d1425cc3b2990a0234505730eca642088d140d4c33a91a08234489530cea462808d12154c33a918822344834112210c0c20a1094064038007e1e9) (a1bN (a1bN a1bZ
 (a1bU 0xc6cac8e4caa4ca6e8a2844862620156ed0a86241ab92455bb42a09906bc4894052111090c0c02a409048a062054038007e04c) a1bZ)
 (a1bU 0xa6e2ca0ec86cec4ee84248c482626a152f0ca846036660454bc32a1180d9780552f0ca846036550254bc32a1180d9340552f0ca846216412254bc32a118858e4852211030c0c02a409088a061054038007e0cb) a1bZ))
 (a1bU 0x2a41b932c03b219933a0c1bc0b0b0a119285cc33aa1900a79809730cea860429e6015cc33aa1908277411730cea860429d5025cc33aa1900a7540552cf0a684209cc2454bb42a11881ff08952ed0a842607fc2154bb42a1908239083530eca864209a18454c3b2a1188266609530eca842609998154bc32a190825e52152f0ca846209094254bc32a1098242505221140c02a409108a04c038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x1020ca08c6ce4e8c6ae4864ac284a621350cea84621a14824d433aa1009e8320372cf0a86241a12245cb3c2a0091e8288356f0ca82461a114155bc32a0901e825038054111210c0c08a209406404a038007e0cb) a1bZ)
 (a1bU 0xc08b2704ee6cac4eb04c670c2428a6280156cf08642a12b60855b3c2190a845f80956cf08642a13950455b3c2190a8429409350cea642813049054bb41a10a835322152ed06248a0c8c824d3b42190a845320352cf06842a0d14484d33c1920a84b511152cf06248a0d04424d33c2190a847d103084c02a109048c06045404a038007e18a) (a1bN a1bZ
 (a1bU 0x28a2b11a1a8ab11b1210b1aa08054c3b2a19087238094032211110c0c04a109408a064052048838007e02d) a1bZ))
 (a1bU 0xb086cb0068ec90ee26c26c824e26844a1530cea2684106d0254c33a8a190423405530eca68420c794454bc329a1083a250952f0ca86240cb14154bb42a18903364a152ed0a68240f492454c33a9a1083164892111210c0c02a0894088464038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0x33b1832a213b923a1aa12988a918b054c3b2a11886e8c0552f0ca84621b61224d3c32a10986ba4858114032051210c0a089408a064051038007e06c) a1bZ)
 (a1bU 0xce6ecca8e84cc2502ea826a44a82601530eca8640388d0154bc32a190860e891530eca8642168a214d3c32a190861e491350eca86421861214d43b2a1900e1a4838032111090c0c08a4092062054038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRRLR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xc0ca0a8e2ace4f06d06428624a462c8152cf0a864039122854bb4289201e42883530eca684218f9844d433a918a062e60534f0ca86403611484d343a92098546505805403221141088c08a409104c038007e0cb) a1bZ)
 (a1bU 0x301b883a9a3b2a949c2c10b9a1290a18b054c3b2a188149f811530eca860252760254c3b2a188149d805530eca8602526d0254c3b2a188149b40552f0ca8642125a2454bc32a190847488952f0ca862411d2214d3c32a190848e4a134f0ca86421141224d3c32a18904504852031210c0c02a2094064051038007e16a) (a1bN a1bZ
 (a1bU 0xc0c80ca4e8e68a8e4668a4242a62c1730eca86403c2a444d433aa09906de485805409221141090c02a088c064052038007e04c) a1bZ))
 (a1bU 0x180a433c2b832a12ba9c23422991338a118854c3b2a19082f3803530eca860249fc4854c3b2a1900a8d109530eca460287a440dcc33a9a08127e891730cea68042a32215cc33a990821e8883370eca862406814855c3b29a10826c511730eca6420863940cdc33aa189026c4a1570cea684206812454c33a9180a18e4834052110c0c08a2094064038007e1a9) (a1bN (a1bN a1bZ
 (a1bU 0xe0c428acaac426ae6868a62c484201730cea68421ab6025cc33a9a0906ab8052111210c0c02a2094089064050848438007e04c) a1bZ)
 (a1bU 0xaec6ca0ec86eaa2f0e28284284646c1530eca648215350154bc32a19085324a152f0ca684215292454c3b29a0905144852211110c0c02a4090488860854038007e08b) (a1bN a1bZ
 (a1bU 0xec8684c6242c6428a2a48ca6018034052211110c0c08a109408a064052049038007e00e) a1bZ)))
 (a1bU 0x60e30acaed0ea8c86acc2e4650a48428620172cf0a204686c6085cb3c28091a1b181172cf0a204868760155bc32881921b342156f0ca026486cd0455bc328819221d40952ed0a8264084c2854bb428a19021309134cf0a42860854224d43b29209821a921350eca8426086a444d43b2a1890218905530eca486208598854c3b2a1188216611241102c02a088c054048438007e1c9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xcaccb086ea4c2e86ce24264848a6201530eca864219e50254c33aa1188645405530eca846219c94254bc32a109857c50552f0ca8420798940d4c33a2918866e4a172ed0a862414f1215cbb42a1081dc24838032111210c0c10a2094088864038007e10b) a1bZ)
 (a1bU 0xc70e4aca0ea902c4cf0c2e882268446a1730eca86403406025cc3b2a1810d018057152ca682053fd205cbc32a1810cd340972f0ca8640334d0154bc329a1084c5091530eca84620ccc2254c3b2a1098333085530eca8642123420d4c3b2a19084c24a1350eca86420d11224d43b2a1890344485241120c02a209108c061054038007e18a) (a1bN a1bZ
 (a1bU 0x8042caac4c6826ac624e6a8824018094032111210c0a2094089064050448838007e00d) a1bZ))
 (a1bU 0x1ac323ab243ac1a92bb1b921092188b005d43b2a11883f1811750eca84602f0e015cc3b2a19083ef409730eca84602fa50154c33a9a1083e5091530cea84260dac2154c33aa19083dd083350eca84620ec1424d43b2a0918350505241120c02a209408886104c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x3bb1832a1338bb1ba1291a321089a854c3b2a19086f8c0952f0ca48621bc12254c3b29a0816da4838034052091110c0a4092089062054038007e06c) a1bZ)
 (a1bU 0x3a3032832a139b9aa43929a9092089b05cbb4299200e04889370eca86403801444dc3b2a09905fa505805241121090c02a209406084c038007e06b) a1bZ)))
 (a1bU 0xd0b284e0870eacea86ca8a70d08e6462422400f374ca8642059f004dbc328821914b811370eca680423a6024dc3b29a1008e9805370eca684203a600cbdd32a1908161481750cea8604232d025d433aa19008cb405750cea8642032d00cd43b2a190815f091530eca846203842254c3b2a10980e1085530eca8420638420cd43b2a18108ecc09350eca864023b3014d43b2a19080ecc03730eca864205a2445d43b2a11880fe909750eca842603fa415d43b2a10818fe903370eca86420569284dc33aa11880ba489370cea842602e9214dc33aa10818ba483241120a208c061054038007e308) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x310ab2232ab921b8b33a9982288119084bdb429a108658191572d0a62481958613cdc32a081964a183805481221140c10b008c064052028807e06b) a1bZ)
 (a1bU 0x32ba43102b22bb421bb3c2999208a989054c33a9a0904d1091350eca84026d2420cd43b2a1900cd4c03750cea8620531a285cc3b2a1810ca8885730eca8420703a20d5c3b29a0094d251136f0ca86403271424dbc32a1009b82503809405241120a109406204c038007e12a) (a1bN a1bZ
 (a1bU 0xe6ca0a4b0ee8cae4882ac6842c261530eca86403c4e0154c3b2a190871380336f0c8a6421c39214dbc3229900f0e4834092111410a0c10a209088c064052038007e08c) a1bZ))
 (a1bU 0x232b2a2a1bb33aa122c390c309b8901819085d3b429a10831249156ed0a84620b392255bb42a10982ce48556ed0a84206b3920cbd4329a1083123112f70ca84620b38c24bdc32a10982ce3052f70ca84206b38c0d3cc32a190830c1a14ed30a864209586453b4c2a11882541894ed30a842609506153b4c2a1081a54183811421281140d00a208c064007e1a9) (a1bN (a1bN a1bZ
 (a1bU 0xceac0ca906eea4e68a64a8282426c172d0e8a6421b292854bc32a18816ac4838034052211110c0a4092089060854038007e04c) a1bZ)
 (a1bU 0x8ace8a0ca6ec82e702e862c424684a1350eca6842173e0254c3b2a09185368a152f0ca2864162a2454bc3291a0854c889350eca82461631284d3c328a1905384914052211110c0c02a0494064050838007e0cb) a1bZ))
 (a1bU 0x80f064c0ecaeca88ea84310a2682a24664c1734eca84206ae6205cc3b2a1900a71809730eca860429c60155c3b2a18812b7411570eca86204abd0255c3b2a18092af405530eca86420a5c2454c3b2a1188177089530eca842605dc214d433aa1908229083530eca8642097a2854c3b2a11881b8889530eca842606e2214d43b2a19082ac511350eca86420a89424d43b2a18902a2505241120c02a109406204c038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x40ca0d0a8eaca2e6e7028628ca428641530eca684039522454c3b2a1900e8c883350eca86403889484d3c329a100e7451134f0ca64281769414d433aa1900e3e4a1350cea684038712454c3b2a10985ea4858054032111090c0c08a2094064038007e10b) a1bZ)
 (a1bU 0x302bb21b24c2b28b213c0ba110a29989004bd432a190850ec81530eca864213830454c3b2a19084e2c03730cea6802536a2454c3b2a1810ce4885530eca860250a220cd43b29a09050051134f0ca864213e9424d3c32a18094f8503350cea862413292854c3b2a19083c8491350eca86420e692254c3b2a18813984838094052111210c0a2094064038007e1aa) (a1bN a1bZ
 (a1bU 0x390329ba3a1c290b229198aa10b05cc3b2a10987284838094112051210c0c04a109408a064050838007e02d) a1bZ))
 (a1bU 0x2e0caec86b0aecd0a450e86486a268421530eca864211050254c33aa1900c368a1730cea486030a2244d3c329a108386511350eca46820f39424d3c32a190836c505350cea86420fe9284d433a9a1083e8491350cea648210092254c3b2992083da4858052111210c0c02a0894064038007e14a) (a1bN (a1bN a1bZ
 (a1bU 0x183283239b20c3b3898a9321a1092854bb428a1906f689136f0ca62841b79424dbc32a1018efa503803421205141088c04a409206104c038007e06c) a1bZ)
 (a1bU 0xc0aec86ce46ae4aec8ce66a284428201530eca246818a3084d433a90a1862ec11530cea846215822854bb42891825b888336f0ca824615f1484dc3b29a090596511809403221141090a409046084c038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRRL : E19B.Tree :=
  a1bN a1bTRRRLL (a1bU 0x340ca2b82b94233aa1a9bc23b2a41311899080434d3aa19080c5c0156d0ea208642fe0455b43a9a01089780956d0ea6840225e0155b43a9a108097803730eca86042255025cc3b2a1900895405730eca8642025500d4bc32a19080c311152f0ca846203044254bc32a10980c110552f0ca8420630440cd3b42a18108b8c0934ed0a864022e3014d3b42a19080b8c0372ed0a846202f2225cbb42a10980bc88572ed0a842062f220d5c33aa19080ba609570cea862402e98155c33aa18810ba6032210c0a4092054049038007e2a8) a1bTRRRLR

set_option maxRecDepth 100000 in
private def a1bTRRRRL : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xeccac0ea8ac70a42c864648a48622e1730cea6824190600d4c3b29a1085ba51152f0ca642817494154bc32990825b650372ed0a482617f1245cc33a8a011d284834212111090c0c08a2094088464038007e0cb) a1bZ)
 (a1bU 0xcae0a820ca8f0650826e84c4682c624a134d0ea248611fc414d343a89201c7f103730cea486212030254c3b2a19083f4c05530eca86402fd300dcc33a9920847aa09750eca826411e2815d43b2a0981478a0336ed0a268411d9214dbb4289a014764838214112410889108c062054038007e14a) (a1bN a1bZ
 (a1bU 0x3022832ab93931ba9b121a89b0892054bb429a100f0a89152ed0a84207baa20cdc3b2a18906f6505805403221141088c08a409206104c038007e06c) a1bZ))
 (a1bU 0xa50ec070ec30ec8aa2f0a4eca48862486200f174ca86420b97004dc3b2a1900ad5805370eca86420b5600dcbc32a1180ad540572f0ca84620b5500bc5d32a19082e0c8134f0ca6084266b0454c3b29a01099ac09350eca48602673014d43b29218819cc03530eca8642088a2454bc32a118820c88952f0ca864208222154bc32a1900a08883350eca86420831244d3c32a1188222489350eca84620821214d43b2a1180a084832091110c0a2094064052038007e249) (a1bN (a1bN a1bZ
 (a1bU 0xac4e0caae6ceae6ac48626c282841530eca86421a760455c33a98a1069a4894032051210c0c04a409088a061054038007e04c) a1bZ)
 (a1bU 0x303a1ba1abb2a3311a31390a91a88a0054bc3291820d2b81152f0ca460834a50254bc3291820d2740552f0ca84261489284d43b2a10985244852211030c0c02a4090488861054038007e0ab) (a1bN a1bZ
 (a1bU 0x8ac8ce8acca8ca2468624462018054112411090a0c08a109208c060454048238007e00e) a1bZ)))
 (a1bU 0x40b3b2b9b832293c331ac41923a1289218854c3b29a0091e7809530eca6820479e0154c3b29a0811e5411530eca6802478d0254c3b29a0811e3405530cea864207622854c3b2a19081ca889530eca8624072a2154c3b2a190819a511530eca864206014254c3b2a1890180505530eca864206d9284d433aa19081c2491350cea84620699224d433aa10981a64852031210c0c02a1094064038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x420caae8cecac6f086e268ac4286241530eca864039d50154c3b2a190867289152f0ca864215f2214d43b2a19085744a134f0ca86421461214d3c32a1900dc84838032091210c0c08a2094064051038007e0cb) a1bZ)
 (a1bU 0x3c1032832a1c18bb2b89c12ba2b089192054bc32a18904dd40952d0ea6840336a445cbc32a1180c28909350cea684213398454c33aa190833a609530cea86240cf1814d33c2a19084c64a152ed0a86420e392254bb42a18903f8485805241121090c02a208c054038007e12a) (a1bN a1bZ
 (a1bU 0x33832aba3b2b228a91a3a30989905cb43a98a107184898114032051210c0c04a409088a061054038007e02d) a1bZ))
 (a1bU 0xe0a8cc8506ecac2e2caaf0486422a6480134f0ca64820f3e0154c3b291a083cf405530eca86420e9a2854c3b29a1083b4891530eca86420e8a214d3c32a19083b44a134f0ca68420e99244d3c329a1083a24852111210c0c02a4090860854038007e10a) (a1bN (a1bN a1bZ
 (a1bU 0xb32b13b0a1b13a1aa1a91920a8804db43aa1180ef04894052211110c0c02a0894089064052038007e02c) a1bZ)
 (a1bU 0xb9813032b1bba299a43b212b18aa0904d43b2a19085ef0a1530cea684037cc245d3c32a11885d8905370cea684216b92455c33a91a00d44483803405209140c08a108c064052038007e0ab) a1bZ)))
 (a1bU 0xc0af024920a8eeca686d3050aced086246842156d0e0648a24ae1055b4398122892b82156d0e6408a24ae045d34490822995360156cf02648a03551055b3c1892280d542156cf06428a0355044d3b42109a809724134ed04826a025c884d3b410a1a8097211530ce642a80324824d3b42190a80bf20334d0e8426a03a4504d3439209a80e912134d0e4286a03a4444d33c2190a814b10352f0c864a205423054bc31a12881508a152f0c648a205422454c3b2a1908146641530ec8a64205198854c3b21a908146611084c02a0490850448838007e2c8) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xea8ae0ca88cf062ce2686284264c4a1730eca86403956015cbc32a190857452172f0ca68421879445cbc32a109851c50552ed0a684219492454c33aa18905de4854092111410a0c02a209088c064038007e0cb) a1bZ)
 (a1bU 0xe6ac8ac40ca8304c83070ce8422e664a1350cea86240ede024d433aa19083b7805530eca68240edd0254c3b29a1083b7405530cea86420f922254c33aa18903e4885350eca68420f91424d43b29a0903e45052411110a0c02a109406204c038007e10a) (a1bN a1bZ
 (a1bU 0x608a2eccaa6e64ae484ec482a28601730ce8a2407c3e024d433a29900ec780536d0ea84207c3d0454b43aa1180ec7405241121082c02a209108c06085404a038007e08c) a1bZ))
 (a1bU 0xd0a4eb30c2830cae846c8eaeca8062640421314ec8a6420c34844c53b22918830d209314ec8a4260c34814c53b229081b0d203750eca86420c33045d43b2a118830cc09750eca84260c33015d43b2a1081b0cc0312d748a6420c306444b5d22918830c18912d748a4260c306144b5d229081b0c183881421140a409207004c02a007e189) (a1bN (a1bN a1bZ
 (a1bU 0xe0ca8c64ee50ac6a8c642a8242860136ed0a84621b1e015cb3c2290986c7409241121090c02a209088c06045404a038007e04c) a1bZ)
 (a1bU 0x3832a3193a1ab21a2a9b3990a90a0b005cbc328190a5b981172f0ca0624949d025cc3b282109db740552d0ea826416d12254b43aa091854e4852411030a0c02a049088c061054038007e0ab) a1bZ))
 (a1bU 0x382a1832a02933a0c2ab8b432390b1190a1854c3b2a1810a95809530eca86402a560154c3b2a1908295803530cea846208ec2254c33aa109823b085530cea842068ec20dcbc329218828e90972f0ca48260a3a415cbc3292081a8e903730eca486208c1825cc3b292098230605730eca482068c180d5bc329a10821c48956f0ca682408712155bc329a08121c483421241110c10a208c054038007e1e9) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0xe068e0ca88ead0c2aa2e8a628424c461530cea68025a2a845cc33aa1810e44a0552f0ca86241a19444d343aa190857850952cf0a86421a09284d33c2a1908636489809405221141090c029208c064038007e0cb) a1bZ)
 (a1bU 0x64e0caa10e8c6e3042ececa68ca2246481530eca862410e50254bb42a1900c36889350cea68420ed98454c3b2a19083ac609530eca86240f59814d343a9a1083c651152f0ca86420ef94254bc32a18903e6505805241121090c02a209404c038007e10a) (a1bN a1bZ
 (a1bU 0x383232a9b39921291a0b0a9920805cb43a9a090726c058094032211050c0a409108a061054048838007e02d) a1bZ))
 (a1bU 0x39b032282b9b38a1938c291b92a0891a3054c3b2a190843980952ed0a846030d22254bb42a1018c2e885530eca86420ed98454c3b2a190835460934d0ea684210614454bc32a19083e8509405241121090c02a209404c038007e0ea) (a1bN (a1bN a1bZ
 (a1bU 0xcecace84aece7086a46a8424286201530eca64821bb22254c3b2a19086a6883350eca64821bf9224d43b2a19086fa4838114212051090c0c04a2094064051038007e08c) a1bZ)
 (a1bU 0xec6ab00ca88ece4c6c4e482462826a172f0ca8420789e045cbc32a1081e0380572f0ca84207655025cc3b2a188158b40552d0ea846218212254b43aa099058e4852411030a0c02a209088c061054038007e0cb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRRRR : E19B.Tree :=
 (a1bN (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x103280b2ba33b9ab2bc219a28b10a19054c33a9a100e46891530eca8460390220d4bc32a1908622521530eca842617614154c3b2a190863c4a1350cea684037b9244d433a990a05ec4858054032091110c0c08a2094064038007e0eb) a1bZ)
 (a1bU 0xa80caec8a703248f02708c42c464682a152f0ca684212bd0854bc329a100c2d40552cf0a486212b22454b3c2891a0420885350cea68421251844d433a990a0326605350cea64208d9980d4bc32a19084a852134d0ea64280e21414d343a99082478503803241111088c08a209404c038007e14a) (a1bN a1bZ
 (a1bU 0x282b0328b1b213b91a2139b190a0a85cc33aa19086f2891730cea82605ada20cd43b2a10987025058054032091110c0c08a209406404a038007e06c) a1bZ))
 (a1bU 0x3832a3a1c31a992b3b2438aba0b109882a104d43b29a1082f7405350eca68402bdd00d4bc32921882f111152f0ca48620b9c4154bc3292180ae71036f50ca68420b80c44bd432992082c03096f50ca46280af0c15bd432918822bc3038092210c0c10a8094064058007e129) (a1bN (a1bN a1bZ
 (a1bU 0x23b2032a391c1bba9311b28a89892054c3b2a11886b4c0552f0ca84261a61214d43b2a1009ea44838034112051210c0a409108a060854038007e06c) a1bZ)
 (a1bU 0x3b1023832a38b2093b39a2a1889319284d43b2a1908579405730cea864035ba245cc33aa0990560885370eca864215d1484dc3b2a18905705058092411110a0c02a209406084c038007e0ab) a1bZ))
 (a1bU 0xb0e6c0930c2cae86ca86a2ec6ea4826424010f72ca846209470055bb4289021a2b809370cea6480261e014dc33a99208187803730eca8460290d015cc3b2a1188243403350cea806426db044d433aa19009b4c05350cea864206d300d4c33a9a10824c891530cea648208322254c33aa09901f4885530cea826047d220cdc3b29a10824a511370eca86420921414dc3b2a1900a485032111410a0a409206084c038007e209) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x238b0ab2a3a12a39b39319829102188853cb422990867a1a112f74a682419386144bdd29a08164e183811481221140c20b008c064050829007e06b) a1bZ)
 (a1bU 0xa84ca8a10ec90e6ec8a70ac206c2426841370eca68241409844dd3b29a1084f260356f0ca864214094845bd32a18904f2503881405241110c08a209404c038007e08a) (a1bN a1bZ
 (a1bU 0xa0e4cae84a6c6c868c4228a624018034092111210c0a2094088864050449038007e00d) a1bZ))
 (a1bU 0x2b38321832a2b993a0aa13889219289b054b43aa19083c911152d0ea84206e6440d4b43aa1810c0ac03730cea86042e42815cc33aa1081b8ea0336ed0a864030112255b3c2a18094024838094052410a09208c061054038007e0ea) (a1bN (a1bN a1bZ
 (a1bU 0x2813b33b2193ba9aa320998a1290805cbb42a00996a380556cf0a86025a950455b3c2a01896bf4092211030c0c02a1094088864052048438007e06c) a1bZ)
 (a1bU 0x24193281bb23b3b1aba18ab11a0a89054c3b29a0815a5805530eca6820586d0254c3b29a08161940534f0ca86421821284d3c32a18905b44852211030c0c02a1094088864051038007e0ab) a1bZ)))
 (a1bU 0x4c2ea6eca2cb048a68cef0a8508e6c86004221134cea8642046c2444d33aa118811b089134cea8426046c2144d33aa108191b083752eca8642046a445d4bb2a118811a909752eca8426046a415d4bb2a108191a903570eca864204694455c3b2a118811a509570eca842604694155c3b2a108191a503316cea86420468a44c5b3aa118811a289316cea84260468a14c5b3aa108191a283821441300c80a406201c007e208) (a1bN (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x202c193bb329a2bb13a1b3098a9120805d3c32a1081e6180974f0ca84207586015d3c32a1081e63411750eca86205785014d433aa118865d0a152d0ea68421644244d33c298920525085241102c02a109208c062054048838007e0eb) a1bZ)
 (a1bU 0x30b83283c1a2ab3b3923291c11aa0a190854c3b2a18814e1409530eca860253850154c3b2a19084ac889530eca862412b22154c3b2a118849c509530eca842612714154c3b2a1081c9e503350ce8a64213212854c3b2a1188416489530eca842610592154c3b2a1081cb04838032111210c0c10a2094064038007e16a) (a1bN a1bZ
 (a1bU 0xe048ca4ca2eae248ce6a22c868640172f0c8a6403c56025cbc3229810f15805370ec6a8403c55024dc3b1aa010f154052111410a0c02a209108c064052049038007e08c) a1bZ))
 (a1bU 0x3832a03128c2913b39c3131a19098a23a854c3b292180b69809530eca48602ca60154c3b292180b67411530eca48602c9d0154bb42a1188364889530cea82640d8a214d43b2a1908360521350eca86420d79444d43b2a189035c5052411030a0c02a109406084c038007e12a) (a1bN (a1bN a1bZ
 (a1bU 0x18b2bb2329a9b1a38a9231a09090054c3b2a19086d5405350eca84261b19285d33c2a0109ebe4838032211090c0c08a4092088461054038007e06c) a1bZ)
 (a1bU 0xae8cca0e8ca4e8eaae48642482626c152f0ca864217860254bc32a19085df40534ed0a864215712854bc32a19085864912211110c0c02a4092088460854038007e08b) a1bZ))
 (a1bU 0x3b421832a1bcc212ab3b2392b1c1289890805b4c3aa11882cfc0156d0e2a8604b360155b438aa1902cd803730cea86042a15025cc33aa11809cf405730cea8462073d00d4c33aa0190a38c11530cea864027fb0154c33aa19081fec03730eca84620a61485cbc329a10820c51172f0ca842607d1415cbc32a10819f450352ed0a684209392454c33aa118824a48952ed0a842608792154bb42a1081a1e4832111410a0a209088c064038007e229) (a1bN (a1bN (a1bN a1bZ
 (a1bU 0x2a3bb2aa32b939b22b39199308a1180854c3b2a189068f1038054092210c0c20a8094064058031007e02b) a1bZ)
 (a1bU 0xa08eaceac690a4cac28e30642486c64201512eca8240743b2054c3b2a11884eec11530eca864210fb0254c3b292180c40c05730eca486210ca245cc33a992084ac889730cea628410822154c3b291a00cfa509350eca468213d1414d43b28a181506503530cea486032612454c33a91a083f0489350cea46820fb1214d43b292180c7e4838034212091110c0a2094064038007e1ca) (a1bN a1bZ
 (a1bU 0x303432aa3ab0ab22a0991219908054c3b2a190871ec038054092211110c0a089408a064050449038007e02d) a1bZ))
 (a1bU 0x3b41a832a01ac1339b9332398a1118a0a84d433aa1908395805350cea8642116d024d433aa1908415405530cea864211622454bb42a189031e88534f0ca86420cd1444d3c32a19083185052111410a0c02a409086204c038007e0ea) (a1bN (a1bN a1bZ
 (a1bU 0x28b2b13ab109a3aa1a1b11a108a8054c3b2a19086f5803370cea68241b992455bb42a0190ee44834052111090c0c08a4092088462054038007e06c) a1bZ)
 (a1bU 0x283b13b3238aa343191ab9a0989212805cbc32a0901e39805730eca8240774d045cbc32a1081d57409730eca864035350154b43aa190855249152d0ea846217e12254b43aa09905224852411030a0c02a109088c062054038007e0eb) a1bZ))))

set_option maxRecDepth 100000 in
private def a1bTRRRR : E19B.Tree :=
  a1bN a1bTRRRRL (a1bU 0x2a134c381c3b0c31ba8ac2b1a43aa318a1108043dd32a190811bc00f374ca86420456204dbb42a01908c7811370cea68042246024dc33a9a100891805370cea6842024600dd43b2a181090b409750eca8640242d015d43b2a190810b403350cea8642041c244d43b2a11880ab089350eca842602ac214d43b2a10818ab083350eca86042423024d43b2a1900908c05350eca8642042300dd433a9a1080c2891750eca846202c2225d43b2a10980b0885750eca842062c220d5c3b2a118811c509570eca842604714155c3b2a108191c503241120a209406104c038007e2e8) a1bTRRRRR

set_option maxRecDepth 100000 in
private def a1bTRRR : E19B.Tree :=
  a1bN a1bTRRRL (a1bU 0xce5086e090acc68ea4b0ec32a6510ca8e20642814d12ea86420204445344baa11880811094d12ea84260204415344baa1081881103712cea86420222a05b4c3a9a108086a116d30ea6482021a825b4c3a990a0086a056d30ea6420821a80db3cc29a1080829116cf30a6482020a425b3cc2990a00829056cf30a6420820a40db3c4a9a1080628916cf12a6482018a225b3c4a990a00628856cf12a6420818a20cb5bc2a190806e2a12d6f0a68420130a44b5bc29920804c2892d6f0a64280130a14b5bc29908204c2838216010c0c4058034007e2c7) a1bTRRRR

set_option maxRecDepth 100000 in
private def a1bTRR : E19B.Tree :=
  a1bN a1bTRRL (a1bU 0x280a43b3c4b21cb229c1329a39329c22b91890805b54baa1908055c0156cf02460a81460255b3c091a8205180556cf0246a8014600cbdd32a190804d48174cf0a208640c5045cb43a9a01082940972d0ea684020a5015cb43a9a10802940352d0ea684200ec2454bb429218803508952ed0a482600d42154bb4292081835083350eca0286413b0854bc32a181083ec0952f0ca864020fb0154bc32a190803ec03730eca8642014a825cc3b2a1890052a05730eca8620414a80cd3c32a190803c52156f0ca846200d94255bc32a109803650556f0ca842060d940cd433aa190802c4a156cf0a684200b1244d433aa118802a489350cea842600a9214d433aa108182a4832211409108c064038007e3a7) a1bTRRR

set_option maxRecDepth 100000 in
private def a1bTR : E19B.Tree :=
  a1bN a1bTRL (a1bU 0x3cc32a1032ca41198c3b2a29c3b9232a413b0989003cd342a1908025c0156d0e240a860660455b4389282181980956d0e24a8060660155b43892a18019802d172ea8642008d405cc338a821900f411730ce2a806403d025cc338aa18100f405730ce2a864003d00d4c3b29a10801f111530eca6482007c4254c3b2990a001f105530eca6420807c40bb5c4aa190801cc8152ed0a08642043084d433aa019080ac11350cea8604202b024d433aa190080ac05350cea8642002b00d4c3b29a108020a11530eca648200828254c3b2990a0020a05530eca6420808280d4c33aa19080128a1530cea864200322454c33aa118800c889530cea842600322154c33aa108180c88336f0ca86420049484dbc329a10800c51136f0ca64820031424dbc32990a000c50536f0ca6420803140cdc33aa19080164a136ed0a68420051244dbb429920801448936ed0a64280051214dbb42990820144832210c094064038007e4e6) a1bTRR

set_option maxRecDepth 100000 in
private def a1bT : E19B.Tree :=
  a1bN a1bTL (a1bU 0x394b0d2c200c32a1ca1cc3b2c3b2938c232a1399908043dd32a1908009c012d4f6a8642001e204dc3b082a19003821370ec2a086400e044dc3b0aa019003809370ec2a860400e014dc3b0aa190003802d356ea8642001d405cc33882a19003421730ce2a086400d045cc338aa019003409730ce2a860400d015cc338aa19000340334d0ea86420014484d343a9a10800511134d0ea64820014424d343a990a000510534d0ea6420801440d4b3c2a19080050a152cf0a684200142454b3c29920800508952cf0a642800142154b3c2990820050831374ea8642001b8054b43882a19002c2152d0e2a086400b0454b438aa019002c0952d0e2a860400b0154b438aa190002c03750cea86420012885d433a9a108004a11750cea64820012825d433a990a0004a05750cea6420801280dcbb42a19080048a172ed0a68420012245cbb429920800488972ed0a64280012215cbb4299082004883570eca864200118855c3b29a108004611570eca648200118255c3b2990a0004605570eca6420801180cdbc32a190800452136f0ca68420011444dbc329920800450936f0ca64280011414dbc32990820045032409404c038007e625) a1bTR

set_option maxRecDepth 100000 in
private def a1bpre : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,2,205163983024656),(1281,2,204133190873616),(1537,2,204004341854736),(2305,2,171147842040336),(2561,2,171018993021456),(3073,2,167926616568336)]⟩,
   ⟨[63,193,769],[],[(3073,3,205163983024656)]⟩,
   ⟨[63,193,769,3073],[],[(1344,0,203029920030981),(1408,0,203029165056261),(1600,0,202836646502661),(1664,0,202835891527941),(2368,0,153551896781061),(2432,0,153551141806341),(2624,0,153358623252741),(2688,0,153357868278021)]⟩]

set_option maxRecDepth 100000 in
private def a1bstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1bT : a1bT.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
  have ha1bTLLLLL : a1bTLLLLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLLLR : a1bTLLLLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLLL : a1bTLLLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLLLL
    exact E19B.Tree.all_node_of ha1bTLLLLL (by decide +kernel) ha1bTLLLLR
  have ha1bTLLLRL : a1bTLLLRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLLRR : a1bTLLLRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLLR : a1bTLLLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLLLR
    exact E19B.Tree.all_node_of ha1bTLLLRL (by decide +kernel) ha1bTLLLRR
  have ha1bTLLL : a1bTLLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLLL
    exact E19B.Tree.all_node_of ha1bTLLLL (by decide +kernel) ha1bTLLLR
  have ha1bTLLRLL : a1bTLLRLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLRLR : a1bTLLRLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLRL : a1bTLLRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLLRL
    exact E19B.Tree.all_node_of ha1bTLLRLL (by decide +kernel) ha1bTLLRLR
  have ha1bTLLRRL : a1bTLLRRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLRRR : a1bTLLRRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLLRR : a1bTLLRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLLRR
    exact E19B.Tree.all_node_of ha1bTLLRRL (by decide +kernel) ha1bTLLRRR
  have ha1bTLLR : a1bTLLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLLR
    exact E19B.Tree.all_node_of ha1bTLLRL (by decide +kernel) ha1bTLLRR
  have ha1bTLL : a1bTLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLL
    exact E19B.Tree.all_node_of ha1bTLLL (by decide +kernel) ha1bTLLR
  have ha1bTLRLLL : a1bTLRLLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRLLR : a1bTLRLLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRLL : a1bTLRLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLRLL
    exact E19B.Tree.all_node_of ha1bTLRLLL (by decide +kernel) ha1bTLRLLR
  have ha1bTLRLRL : a1bTLRLRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRLRR : a1bTLRLRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRLR : a1bTLRLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLRLR
    exact E19B.Tree.all_node_of ha1bTLRLRL (by decide +kernel) ha1bTLRLRR
  have ha1bTLRL : a1bTLRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLRL
    exact E19B.Tree.all_node_of ha1bTLRLL (by decide +kernel) ha1bTLRLR
  have ha1bTLRRLL : a1bTLRRLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRRLR : a1bTLRRLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRRL : a1bTLRRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLRRL
    exact E19B.Tree.all_node_of ha1bTLRRLL (by decide +kernel) ha1bTLRRLR
  have ha1bTLRRRL : a1bTLRRRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRRRR : a1bTLRRRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTLRRR : a1bTLRRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLRRR
    exact E19B.Tree.all_node_of ha1bTLRRRL (by decide +kernel) ha1bTLRRRR
  have ha1bTLRR : a1bTLRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLRR
    exact E19B.Tree.all_node_of ha1bTLRRL (by decide +kernel) ha1bTLRRR
  have ha1bTLR : a1bTLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTLR
    exact E19B.Tree.all_node_of ha1bTLRL (by decide +kernel) ha1bTLRR
  have ha1bTL : a1bTL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTL
    exact E19B.Tree.all_node_of ha1bTLL (by decide +kernel) ha1bTLR
  have ha1bTRLLLL : a1bTRLLLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLLLR : a1bTRLLLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLLL : a1bTRLLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRLLL
    exact E19B.Tree.all_node_of ha1bTRLLLL (by decide +kernel) ha1bTRLLLR
  have ha1bTRLLRL : a1bTRLLRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLLRR : a1bTRLLRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLLR : a1bTRLLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRLLR
    exact E19B.Tree.all_node_of ha1bTRLLRL (by decide +kernel) ha1bTRLLRR
  have ha1bTRLL : a1bTRLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRLL
    exact E19B.Tree.all_node_of ha1bTRLLL (by decide +kernel) ha1bTRLLR
  have ha1bTRLRLL : a1bTRLRLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLRLR : a1bTRLRLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLRL : a1bTRLRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRLRL
    exact E19B.Tree.all_node_of ha1bTRLRLL (by decide +kernel) ha1bTRLRLR
  have ha1bTRLRRL : a1bTRLRRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLRRR : a1bTRLRRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRLRR : a1bTRLRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRLRR
    exact E19B.Tree.all_node_of ha1bTRLRRL (by decide +kernel) ha1bTRLRRR
  have ha1bTRLR : a1bTRLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRLR
    exact E19B.Tree.all_node_of ha1bTRLRL (by decide +kernel) ha1bTRLRR
  have ha1bTRL : a1bTRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRL
    exact E19B.Tree.all_node_of ha1bTRLL (by decide +kernel) ha1bTRLR
  have ha1bTRRLLL : a1bTRRLLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRLLR : a1bTRRLLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRLL : a1bTRRLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRRLL
    exact E19B.Tree.all_node_of ha1bTRRLLL (by decide +kernel) ha1bTRRLLR
  have ha1bTRRLRL : a1bTRRLRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRLRR : a1bTRRLRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRLR : a1bTRRLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRRLR
    exact E19B.Tree.all_node_of ha1bTRRLRL (by decide +kernel) ha1bTRRLRR
  have ha1bTRRL : a1bTRRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRRL
    exact E19B.Tree.all_node_of ha1bTRRLL (by decide +kernel) ha1bTRRLR
  have ha1bTRRRLL : a1bTRRRLL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRRLR : a1bTRRRLR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRRL : a1bTRRRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRRRL
    exact E19B.Tree.all_node_of ha1bTRRRLL (by decide +kernel) ha1bTRRRLR
  have ha1bTRRRRL : a1bTRRRRL.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRRRR : a1bTRRRRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by decide +kernel
  have ha1bTRRRR : a1bTRRRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRRRR
    exact E19B.Tree.all_node_of ha1bTRRRRL (by decide +kernel) ha1bTRRRRR
  have ha1bTRRR : a1bTRRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRRR
    exact E19B.Tree.all_node_of ha1bTRRRL (by decide +kernel) ha1bTRRRR
  have ha1bTRR : a1bTRR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTRR
    exact E19B.Tree.all_node_of ha1bTRRL (by decide +kernel) ha1bTRRR
  have ha1bTR : a1bTR.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bTR
    exact E19B.Tree.all_node_of ha1bTRL (by decide +kernel) ha1bTRR
  have ha1bT : a1bT.all (E19C.rowD 12 6 3 4096 4096 4096 2 a1bT) = true := by
    unfold a1bT
    exact E19B.Tree.all_node_of ha1bTL (by decide +kernel) ha1bTR
  exact ha1bT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1bpre : a1bpre.all (E19C.preQ 12 3 4 [0,11,11,2] a1bpre a1bT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1bstart : E19C.startP 12 6 a1bpre a1bstart = true := by
  decide +kernel


private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

private theorem ne_of_point {n : ℕ} {b l l' : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (h' : l' ∩ b = {y'}) (hy : y ≠ y') : l ≠ l' := by
  rintro rfl
  exact hy (Finset.singleton_injective (h.symm.trans h'))

private theorem not_on {n : ℕ} {b l : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (hy : y' ≠ y) (hb : y' ∈ b) : y' ∉ l := by
  intro hl
  have : y' ∈ l ∩ b := Finset.mem_inter.mpr ⟨hl, hb⟩
  rw [h, Finset.mem_singleton] at this
  exact hy this

private theorem free_ne {n : ℕ} {b g l : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (h : l ∩ b = {y}) : g ≠ l := by
  rintro rfl
  have : y ∈ g ∩ b := by rw [h]; exact Finset.mem_singleton_self y
  exact Finset.disjoint_left.mp dg (Finset.mem_inter.mp this).1 (Finset.mem_inter.mp this).2

private theorem free_not {n : ℕ} {b g : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (hy : y ∈ b) : y ∉ g := fun h => Finset.disjoint_left.mp dg h hy

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro L b hb hcard hle hsize hlin _hcov hA hf
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 4096 4096 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun _ _ S _ => E19C.card_le_big (by norm_num) S)
      (fun S _ => E19C.card_le_big (by norm_num) S)
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨x0, bx0, hx0⟩ := hA
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, ne_l1_l2, ne_l1_l3, ne_l2_l3⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (L.filter fun a => x0 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨g1, hg1⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx0
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx0
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx0
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have e_g1_l3 := free_ne dg1 il3
  have wsnd : [b, l1, l2, l3, g1].Nodup := by
    simp [List.nodup_cons, e_g1_l1, e_g1_l2, e_g1_l3, ne_l1_l2, ne_l1_l3, ne_l2_l3, bl1, bl2, bl3, bg1, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm e_g1_l3, Ne.symm ne_l1_l2, Ne.symm ne_l1_l3, Ne.symm ne_l2_l3, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bg1]
  refine E19C.solveW (by norm_num) (by norm_num) chk_a1bpre chk_a1bstart chk_a1bT L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2, l3, g1] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 1, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
    | 2, _ =>
      show l3.card = 3 ∧ l3 ∩ b = l1 ∩ b
      rw [il1, il3]; exact ⟨cl3, rfl⟩
    | 3, _ =>
      show g1.card = 3 ∧ Disjoint g1 b
      exact ⟨cg1, dg1⟩
