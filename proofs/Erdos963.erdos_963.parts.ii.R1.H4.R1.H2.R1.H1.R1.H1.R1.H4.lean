import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Sixty-five points in an arbitrary arithmetic progression with 73 terms.

Eight omitted indices can destroy at most eight times the maximum incidence
of a family of templates. A first surviving template either works or fixes
the rational offset of the progression. For each possible offset another
family survives, and binary subset-sum masks certify every row in that family.
The complete finite certificate is included below. -/

open Finset
namespace Erdos963W65Cover

/-- No signed sum on these entries equals the requested integer. -/
def avoids : List ℤ → ℤ → Bool
  | [], z => z != 0
  | a :: l, z => avoids l z && avoids l (z - a) && avoids l (z + a)

/-- Each new entry avoids all signed sums of the remaining entries. -/
def distinctSums : List ℤ → Bool
  | [] => true
  | a :: l => distinctSums l && avoids l a

lemma erase_tail {T S : Finset ℤ} {a : ℤ} (h : T ⊆ insert a S) :
    T.erase a ⊆ S := by
  intro x hx
  exact (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1

lemma in_tail {T S : Finset ℤ} {a : ℤ} (h : T ⊆ insert a S) (hn : a ∉ T) :
    T ⊆ S := by
  intro x hx
  exact (mem_insert.mp (h hx)).resolve_left (fun e => hn (e ▸ hx))

lemma avoids_sound (l : List ℤ) (z : ℤ) (ha : avoids l z = true)
    {T U : Finset ℤ} (ht : T ⊆ l.toFinset) (hu : U ⊆ l.toFinset) (hd : Disjoint T U) :
    T.sum id - U.sum id ≠ z := by
  induction l generalizing T U z with
  | nil =>
    have ht0 : T = ∅ := subset_empty.mp ht
    have hu0 : U = ∅ := subset_empty.mp hu
    have hz : z ≠ 0 := by simpa [avoids] using ha
    simpa only [ht0, hu0, sum_empty, sub_zero] using hz.symm
  | cons a l ih =>
    obtain ⟨⟨hzero, hminus⟩, hplus⟩ := Bool.and_eq_true_iff.mp ha |>.imp_left Bool.and_eq_true_iff.mp
    simp only [List.toFinset_cons] at ht hu
    by_cases hta : a ∈ T
    · have hua : a ∉ U := fun h => disjoint_left.mp hd hta h
      have hsum := add_sum_erase T id hta
      have hn := ih (z - a) hminus (erase_tail ht) (in_tail hu hua) (hd.mono_left (erase_subset _ _))
      change a + (T.erase a).sum id = T.sum id at hsum
      omega
    · by_cases hua : a ∈ U
      · have hsum := add_sum_erase U id hua
        have hn := ih (z + a) hplus (in_tail ht hta) (erase_tail hu) (hd.mono_right (erase_subset _ _))
        change a + (U.erase a).sum id = U.sum id at hsum
        omega
      · exact ih z hzero (in_tail ht hta) (in_tail hu hua) hd

lemma distinctSums_sound (l : List ℤ) (h : distinctSums l = true) :
    AddDissociated (l.toFinset : Set ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hrest, ha⟩ := Bool.and_eq_true_iff.mp h
    have hD := ih hrest
    by_contra hbad
    obtain ⟨T, U, ht, hu, hd, hne, heq⟩ := not_addDissociated_iff_exists_disjoint.mp hbad
    rw [coe_subset, List.toFinset_cons] at ht hu
    change T.sum id = U.sum id at heq
    by_cases hta : a ∈ T
    · have hua : a ∉ U := fun h => disjoint_left.mp hd hta h
      have hsum := add_sum_erase T id hta
      have hn := avoids_sound l a ha (in_tail hu hua) (erase_tail ht)
        (hd.symm.mono_right (erase_subset _ _))
      change a + (T.erase a).sum id = T.sum id at hsum
      omega
    · by_cases hua : a ∈ U
      · have hsum := add_sum_erase U id hua
        have hn := avoids_sound l a ha (in_tail ht hta) (erase_tail hu)
          (hd.mono_right (erase_subset _ _))
        change a + (U.erase a).sum id = U.sum id at hsum
        omega
      · exact hne (hD (coe_subset.mpr (in_tail ht hta)) (coe_subset.mpr (in_tail hu hua)) heq)

end Erdos963W65Cover

open Finset Erdos963W65Cover

namespace Erdos963W65Progressions

abbrev Profile := ℤ × ℤ

/-- Cardinality difference and index-sum difference for every signed sublist. -/
def words : List ℤ → List Profile
  | [] => [(0, 0)]
  | x :: l =>
    let w := words l
    w ++ w.map (fun q => (q.1 + 1, q.2 + x)) ++ w.map (fun q => (q.1 - 1, q.2 - x))

/-- Nonempty signed relations, oriented using their first nonzero coefficient. -/
def relations : List ℤ → List Profile
  | [] => []
  | x :: l => relations l ++ (words l).map (fun q => (q.1 - 1, q.2 - x))

lemma avoids_false (l : List ℤ) (a d z : ℤ)
    (h : avoids (l.map (fun i => a + d * i)) z = false) :
    ∃ q ∈ words l, z = q.1 * a + q.2 * d := by
  induction l generalizing z with
  | nil =>
    have hz : z = 0 := by simpa [avoids] using h
    exact ⟨(0, 0), by simp [words], by simpa using hz⟩
  | cons x l ih =>
    simp only [List.map_cons, avoids, Bool.and_eq_false_iff] at h
    rcases h with (h | h) | h
    · obtain ⟨q, hq, hz⟩ := ih z h
      exact ⟨q, List.mem_append_left _ (List.mem_append_left _ hq), hz⟩
    · obtain ⟨q, hq, hz⟩ := ih _ h
      refine ⟨(q.1 + 1, q.2 + x),
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
      dsimp
      linarith only [hz]
    · obtain ⟨q, hq, hz⟩ := ih _ h
      refine ⟨(q.1 - 1, q.2 - x), List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩), ?_⟩
      dsimp
      linarith only [hz]

lemma failure_relation (l : List ℤ) (a d : ℤ)
    (hb : distinctSums (l.map (fun i => a + d * i)) = false) :
    ∃ q ∈ relations l, q.1 * a + q.2 * d = 0 := by
  induction l with
  | nil => simp [distinctSums] at hb
  | cons x l ih =>
    simp only [List.map_cons, distinctSums, Bool.and_eq_false_iff] at hb
    rcases hb with h | h
    · obtain ⟨q, hq, hz⟩ := ih h
      exact ⟨q, List.mem_append_left _ hq, hz⟩
    · obtain ⟨q, hq, hz⟩ := avoids_false l a d _ h
      refine ⟨(q.1 - 1, q.2 - x), List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩), ?_⟩
      dsimp
      linarith only [hz]

def parameter (q : Profile) : ℤ := -(8 / q.1) * q.2

/-- A balanced relation needs a nonzero index sum. Every other eligible relation
determines a single value of eight times the offset divided by the step. -/
def profileCheck (p : ℤ → Bool) (q : Profile) : Bool :=
  if q.1 % 4 = 0 then
    if q.1 = 0 then q.2 != 0
    else ((8 / q.1) * q.1 == 8) && p (parameter q)
  else true

def verifies (p : ℤ → Bool) (rs : List (List ℤ)) : Bool :=
  rs.all (fun r => (relations r).all (profileCheck p))

lemma parameter_of_failure {a d : ℤ} (ha : a % 4 = 1) (hd : d % 4 = 0) (hd0 : d ≠ 0)
    {p : ℤ → Bool} {q : Profile} (h : profileCheck p q = true)
    (hz : q.1 * a + q.2 * d = 0) :
    ∃ k : ℤ, d * k = 8 * a ∧ k % 4 ≠ 0 ∧ p k = true := by
  have hqa : q.1 * a ≡ q.1 [ZMOD 4] := by
    simpa using (show a ≡ 1 [ZMOD 4] from ha).mul_left q.1
  have hqd : q.2 * d ≡ 0 [ZMOD 4] := by
    simpa using (show d ≡ 0 [ZMOD 4] from hd).mul_left q.2
  have hc := hqa.add hqd
  rw [hz, add_zero] at hc
  have h4 : q.1 % 4 = 0 := hc.symm
  by_cases hn : q.1 = 0
  · have hs : q.2 ≠ 0 := by simpa [profileCheck, h4, hn] using h
    rw [hn, zero_mul, zero_add] at hz
    exact (mul_ne_zero hs hd0 hz).elim
  · have hv : (8 / q.1) * q.1 = 8 ∧ p (parameter q) = true := by
      simpa [profileCheck, h4, hn] using h
    have hk : d * parameter q = 8 * a := by
      calc
        d * parameter q = (8 / q.1) * (q.1 * a) := by
          unfold parameter
          linear_combination -(8 / q.1) * hz
        _ = 8 * a := by rw [← mul_assoc, hv.1]
    refine ⟨parameter q, hk, ?_, hv.2⟩
    intro hk4
    obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hd
    obtain ⟨v, hv'⟩ := Int.dvd_of_emod_eq_zero hk4
    have h16 : (16 : ℤ) ∣ 8 * a := ⟨u * v, by rw [← hk, hu, hv']; ring⟩
    omega

def indices : Finset ℤ := Icc 0 72

/-- A collection of rows survives the removal of eight indices if no index
occurs in more than cap rows and the collection has more than eight times cap rows. -/
abbrev Covers (rs : List (List ℤ)) (cap : ℕ) : Prop :=
  8 * cap < rs.toFinset.card ∧
    (∀ r ∈ rs.toFinset, r.toFinset.card = 8 ∧ r.toFinset ⊆ indices) ∧
    (∀ x ∈ indices, (rs.toFinset.filter (fun r => x ∈ r)).card ≤ cap)

lemma retained {I : Finset ℤ} (hi : I ⊆ indices) (hc : I.card = 65)
    {rs : List (List ℤ)} {cap : ℕ} (h : Covers rs cap) :
    ∃ r ∈ rs, r.toFinset ⊆ I ∧ r.toFinset.card = 8 := by
  classical
  by_contra! hn
  have cover : rs.toFinset ⊆ (indices \ I).biUnion (fun x => rs.toFinset.filter (fun r => x ∈ r)) := by
    intro r hr
    by_contra habs
    have hsub : r.toFinset ⊆ I := by
      intro y hy
      by_contra hyi
      exact habs (mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨(h.2.1 r hr).2 hy, hyi⟩,
        mem_filter.mpr ⟨hr, List.mem_toFinset.mp hy⟩⟩)
    exact hn r (List.mem_toFinset.mp hr) hsub (h.2.1 r hr).1
  have holes : (indices \ I).card = 8 := by
    rw [card_sdiff_of_subset hi, hc]
    decide +kernel
  have count := calc
    rs.toFinset.card ≤ ((indices \ I).biUnion (fun x => rs.toFinset.filter (fun r => x ∈ r))).card :=
      card_le_card cover
    _ ≤ ∑ x ∈ indices \ I, (rs.toFinset.filter (fun r => x ∈ r)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ indices \ I, cap := sum_le_sum (fun x hx => h.2.2 x (mem_sdiff.mp hx).1)
    _ = 8 * cap := by simp [holes]
  exact (not_lt_of_ge count) h.1

lemma find_parameter {a d : ℤ} (ha : a % 4 = 1) (hd : d % 4 = 0) (hd0 : d ≠ 0)
    {W I : Finset ℤ} (hi : I ⊆ indices) (hc : I.card = 65)
    (him : ∀ i ∈ I, a + d * i ∈ W)
    (hn : ∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ))
    {rs : List (List ℤ)} {cap : ℕ} (hcov : Covers rs cap) {p : ℤ → Bool} (hv : verifies p rs = true) :
    ∃ k : ℤ, d * k = 8 * a ∧ k % 4 ≠ 0 ∧ p k = true := by
  obtain ⟨r, hr, hsub, hcard⟩ := retained hi hc hcov
  let f : ℤ → ℤ := fun i => a + d * i
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hd0 (add_left_cancel h)
  have heq : (r.map f).toFinset = r.toFinset.image f := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, mem_image]
  have hbad : distinctSums (r.map f) = false := by
    by_contra! h
    have hgood : distinctSums (r.map f) = true := by cases he : distinctSums (r.map f) <;> simp_all
    have hds := distinctSums_sound _ hgood
    rw [heq] at hds
    have hDW : r.toFinset.image f ⊆ W := by
      intro w hw
      obtain ⟨i, hri, rfl⟩ := mem_image.mp hw
      exact him i (hsub hri)
    exact hn _ hDW ((card_image_of_injective _ hf).trans hcard) hds
  obtain ⟨q, hq, hz⟩ := failure_relation r a d hbad
  have hchecks := List.all_eq_true.mp hv r hr
  exact parameter_of_failure ha hd hd0 (List.all_eq_true.mp hchecks q hq) hz

structure Packet where
  cap : ℕ
  rows : List (List ℤ)
  keys : List ℤ

def possibleKeys (ks : List ℤ) (k : ℤ) : Bool := (k % 4 == 0) || ks.contains k

end Erdos963W65Progressions

namespace Erdos963W65Progressions

open Finset Erdos963W65Cover

def sumMask : List ℕ → ℕ
  | [] => 1
  | x :: l => let b := sumMask l; b ||| (b <<< x)

def maskCheck : List ℕ → Bool
  | [] => true
  | x :: l => let b := sumMask l; maskCheck l && ((b &&& (b <<< x)) == 0)

lemma keep_bit {l : List ℕ} {s : ℕ} (x : ℕ) (h : (sumMask l).testBit s = true) :
    (sumMask (x :: l)).testBit s = true := by
  simp only [sumMask, Nat.testBit_or, h, Bool.true_or]

lemma shift_bit {b s : ℕ} (x : ℕ) (h : b.testBit s = true) :
    (b <<< x).testBit (s + x) = true := by
  simp [Nat.testBit_shiftLeft, h]

lemma add_bit {l : List ℕ} {s : ℕ} (x : ℕ) (h : (sumMask l).testBit s = true) :
    (sumMask (x :: l)).testBit (s + x) = true := by
  simp only [sumMask, Nat.testBit_or, shift_bit x h, Bool.or_true]

lemma failure_difference (l : List ℕ) (z : ℤ)
    (h : avoids (l.map (fun n : ℕ => (n : ℤ))) z = false) :
    ∃ s t : ℕ, (s : ℤ) - t = z ∧ (sumMask l).testBit s = true ∧ (sumMask l).testBit t = true := by
  induction l generalizing z with
  | nil =>
    have hz : z = 0 := by simpa [avoids] using h
    exact ⟨0, 0, by simp [hz], by decide, by decide⟩
  | cons x l ih =>
    simp only [List.map_cons, avoids, Bool.and_eq_false_iff] at h
    rcases h with (h | h) | h
    · obtain ⟨s, t, hz, hs, ht⟩ := ih _ h
      exact ⟨s, t, hz, keep_bit x hs, keep_bit x ht⟩
    · obtain ⟨s, t, hz, hs, ht⟩ := ih _ h
      exact ⟨s + x, t, by push_cast; omega, add_bit x hs, keep_bit x ht⟩
    · obtain ⟨s, t, hz, hs, ht⟩ := ih _ h
      exact ⟨s, t + x, by push_cast; omega, keep_bit x hs, add_bit x ht⟩

lemma maskCheck_sound (l : List ℕ) (h : maskCheck l = true) :
    distinctSums (l.map (fun n : ℕ => (n : ℤ))) = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hh : maskCheck l = true ∧ (sumMask l &&& (sumMask l <<< a)) = 0 := by simpa [maskCheck] using h
    simp only [List.map_cons, distinctSums, ih hh.1, Bool.true_and]
    by_contra! hn
    have hf : avoids (l.map (fun n : ℕ => (n : ℤ))) a = false := by
      cases he : avoids (l.map (fun n : ℕ => (n : ℤ))) a <;> simp_all
    obtain ⟨s, t, hz, hs, ht⟩ := failure_difference l a hf
    have hst : s = t + a := by omega
    subst s
    have hc := congrArg (fun n : ℕ => n.testBit (t + a)) hh.2
    have htf : true = false := by
      simpa only [Nat.testBit_and, hs, shift_bit a ht, Bool.and_self, Nat.zero_testBit] using hc
    cases htf

lemma avoids_neg (l : List ℤ) (z : ℤ) : avoids l (-z) = avoids l z := by
  induction l generalizing z with
  | nil =>
    by_cases hz : z = 0
    · simp [avoids, hz]
    · exact (bne_iff_ne.mpr (neg_ne_zero.mpr hz)).trans (bne_iff_ne.mpr hz).symm
  | cons a l ih =>
    rw [avoids, avoids, show -z - a = -(z + a) by ring, show -z + a = -(z - a) by ring,
      ih z, ih (z + a), ih (z - a)]
    ac_rfl

lemma avoids_abs (l : List ℤ) (z : ℤ) : avoids (l.map abs) z = avoids l z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, avoids, ih]
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_neg ha, sub_neg_eq_add, ← sub_eq_add_neg]
      ac_rfl

lemma distinct_abs (l : List ℤ) : distinctSums (l.map abs) = distinctSums l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, distinctSums, ih, avoids_abs]
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_neg ha, avoids_neg]

def fastCheck (l : List ℤ) : Bool := maskCheck (l.map Int.natAbs)

lemma fastCheck_sound (l : List ℤ) (h : fastCheck l = true) : distinctSums l = true := by
  have hdone := maskCheck_sound _ h
  simpa [List.map_map, Function.comp_def, Int.natCast_natAbs, distinct_abs] using hdone

lemma avoids_scale (c : ℤ) (hc : c ≠ 0) (l : List ℤ) (z : ℤ) :
    avoids (l.map (fun x => c * x)) (c * z) = avoids l z := by
  induction l generalizing z with
  | nil =>
    by_cases hz : z = 0
    · simp [avoids, hz]
    · exact (bne_iff_ne.mpr (mul_ne_zero hc hz)).trans (bne_iff_ne.mpr hz).symm
  | cons x l ih =>
    simp only [List.map_cons, avoids, ← mul_sub, ← mul_add, ih]

lemma distinct_scale (c : ℤ) (hc : c ≠ 0) (l : List ℤ) :
    distinctSums (l.map (fun x => c * x)) = distinctSums l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, distinctSums, ih, avoids_scale c hc]

lemma transfer_row {a d k : ℤ} (hd : d ≠ 0) (he : d * k = 8 * a) (r : List ℤ)
    (h : fastCheck (r.map (fun i => k + 8 * i)) = true) :
    distinctSums (r.map (fun i => a + d * i)) = true := by
  have e (i : ℤ) : 8 * (a + d * i) = d * (k + 8 * i) := by linear_combination -he
  calc
    _ = distinctSums ((r.map (fun i => a + d * i)).map (fun x => 8 * x)) :=
      (distinct_scale 8 (by decide) _).symm
    _ = distinctSums ((r.map (fun i => k + 8 * i)).map (fun x => d * x)) := by
      simp only [List.map_map, Function.comp_def, e]
    _ = _ := (distinct_scale _ hd _).trans (fastCheck_sound _ h)

end Erdos963W65Progressions

namespace Erdos963W65Progressions
open Finset

def rowCheck (r : List ℤ) : Bool :=
  decide r.Nodup && ((r.length == 8) && r.all (fun i => decide (0 ≤ i ∧ i ≤ 72)))

def coverCheck (rs : List (List ℤ)) (cap : ℕ) : Bool :=
  decide rs.Nodup && (decide (8 * cap < rs.length) &&
    (rs.all rowCheck && (List.range 73).all (fun i =>
      decide ((rs.filter (fun r => r.contains (i : ℤ))).length ≤ cap))))

lemma checked_cover {rs : List (List ℤ)} {cap : ℕ} (hc : coverCheck rs cap = true) : Covers rs cap := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨(List.toFinset_card_of_nodup hc.1) ▸ hc.2.1, ?_, ?_⟩
  · intro r hr
    have hrow := List.all_eq_true.mp hc.2.2.1 r (List.mem_toFinset.mp hr)
    simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
    refine ⟨(List.toFinset_card_of_nodup hrow.1).trans hrow.2.1, ?_⟩
    intro y hy
    exact mem_Icc.mpr (of_decide_eq_true (List.all_eq_true.mp hrow.2.2 y (List.mem_toFinset.mp hy)))
  · intro x hx
    obtain ⟨hx0, hx72⟩ := mem_Icc.mp hx
    have hi : x.toNat ∈ List.range 73 := List.mem_range.mpr (by omega)
    have hcount := of_decide_eq_true (List.all_eq_true.mp hc.2.2.2 x.toNat hi)
    rw [Int.toNat_of_nonneg hx0] at hcount
    have he : rs.toFinset.filter (fun r => x ∈ r) = (rs.filter (fun r => r.contains x)).toFinset := by
      ext r
      simp
    rw [he]
    exact le_trans ((rs.filter (fun r => r.contains x)).toFinset_card_le) hcount

end Erdos963W65Progressions

namespace Erdos963W65Progressions

def indexBits : List ℤ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x.toNat ||| indexBits xs

lemma bit_of_mem {x : ℤ} {r : List ℤ} (hx : x ∈ r) :
    (indexBits r).testBit x.toNat = true := by
  induction r with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp [indexBits, Nat.testBit_or, Nat.testBit_two_pow_self]
    · simp [indexBits, Nat.testBit_or, ih h]

def bitCover (rs : List (List ℤ)) (cap : ℕ) : Bool :=
  let bitRows := rs.map indexBits
  decide rs.Nodup && (decide (8 * cap < rs.length) &&
    (rs.all rowCheck && (List.range 73).all (fun i =>
      decide (bitRows.countP (fun b => b.testBit i) ≤ cap))))

lemma standard_cover {rs : List (List ℤ)} {cap : ℕ} (h : bitCover rs cap = true) :
    coverCheck rs cap = true := by
  simp only [bitCover, coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hb := of_decide_eq_true (List.all_eq_true.mp h.2.2.2 i hi)
  rw [List.countP_map] at hb
  apply decide_eq_true
  rw [← List.countP_eq_length_filter]
  refine le_trans (List.countP_mono_left ?_) hb
  intro r hr hx
  have hmem : (i : ℤ) ∈ r := List.contains_iff_mem.mp hx
  simpa using bit_of_mem hmem

end Erdos963W65Progressions

namespace Erdos963W65Progressions
open Finset

lemma few_indices {r s : ℤ} (hr : 0 ≤ r) (hr' : r ≤ 3) (hs : 1 ≤ s) (hs' : s ≤ 3) :
    (indices.filter (fun i => (r + s * i) % 4 = 1)).card ≤ 37 := by
  interval_cases r <;> interval_cases s <;> decide +kernel

lemma step_constraints {W : Finset ℤ} {a d : ℤ} (hw : W.card = 65)
    (hr : ∀ w ∈ W, w % 4 = 1)
    (hfit : ∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = a + d * i) :
    a % 4 = 1 ∧ d % 4 = 0 ∧ d ≠ 0 := by
  have hd0 : d ≠ 0 := by
    intro he
    have hsmall : W ⊆ {a} := by
      intro x hx
      obtain ⟨i, _, _, rfl⟩ := hfit x hx
      simp [he]
    have hs := card_le_card hsmall
    rw [card_singleton, hw] at hs
    omega
  let I := indices.filter (fun i => (a % 4 + (d % 4) * i) % 4 = 1)
  have hsub : W ⊆ I.image (fun i => a + d * i) := by
    intro w hW
    obtain ⟨i, hl, hu, rfl⟩ := hfit w hW
    have he := (Int.mod_modEq a 4).add ((Int.mod_modEq d 4).mul_right i)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu⟩, he.trans (show a + d * i ≡ 1 [ZMOD 4] from hr _ hW)⟩, rfl⟩
  have hl : 65 ≤ I.card := hw ▸ (card_le_card hsub).trans card_image_le
  have hd : d % 4 = 0 := by
    by_contra he
    have hi := few_indices (r := a % 4) (s := d % 4) (by omega) (by omega) (by omega) (by omega)
    change I.card ≤ 37 at hi
    omega
  obtain ⟨w, hW⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨i, _, _, rfl⟩ := hfit w hW
  have hm := (show d ≡ 0 [ZMOD 4] from hd).mul_right i
  have hma : a + d * i ≡ a [ZMOD 4] := by simpa using hm.add_left a
  exact ⟨hma.symm.trans (show a + d * i ≡ 1 [ZMOD 4] from hr _ hW), hd, hd0⟩

end Erdos963W65Progressions

namespace Erdos963W65Progressions
open Finset

/-- A separate bit position for each signed offset. -/
def keyIndex : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

lemma keyIndex_injective : Function.Injective keyIndex := by
  rintro (a | a) (b | b) h <;> simp [keyIndex] at h ⊢ <;> omega

def keyBits : List ℤ → ℕ
  | [] => 0
  | k :: ks => 2 ^ keyIndex k ||| keyBits ks

lemma keyBits_mem (ks : List ℤ) (k : ℤ) :
    (keyBits ks).testBit (keyIndex k) = true ↔ k ∈ ks := by
  induction ks with
  | nil => simp [keyBits]
  | cons x xs ih =>
    simp only [keyBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, keyIndex_injective.eq_iff, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def fastPossible (bits : ℕ) (k : ℤ) : Bool :=
  (k % 4 == 0) || bits.testBit (keyIndex k)

lemma fast_eq (ks : List ℤ) : fastPossible (keyBits ks) = possibleKeys ks := by
  funext k
  apply Bool.eq_iff_iff.mpr
  simp [fastPossible, possibleKeys, keyBits_mem]

lemma verify_cons {p : ℤ → Bool} {r : List ℤ} {rs : List (List ℤ)}
    (h : verifies p [r] = true) (hs : verifies p rs = true) :
    verifies p (r :: rs) = true := by
  simpa [verifies] using And.intro (show (relations r).all (profileCheck p) = true by simpa [verifies] using h)
    (show rs.all (fun s => (relations s).all (profileCheck p)) = true from hs)

end Erdos963W65Progressions

namespace Erdos963W65Progressions
open Finset Erdos963W65Cover

def orientedKeys (ks : List ℤ) (k : ℤ) : Bool := decide (k < -288) || possibleKeys ks k

def orientedBits (bits : ℕ) (k : ℤ) : Bool := decide (k < -288) || fastPossible bits k

lemma oriented_eq (ks : List ℤ) : orientedBits (keyBits ks) = orientedKeys ks := by
  funext k
  simp only [orientedBits, orientedKeys, fast_eq ks]

lemma direction_bound {a d k : ℤ} (hd : d ≠ 0) (hdir : 0 ≤ d * (a + 36*d))
    (hk : d*k = 8*a) : -288 ≤ k := by
  have hprod : (d*d)*(k+288) = 8*(d*(a+36*d)) := by linear_combination d*hk
  have hp : 0 ≤ (d*d)*(k+288) := hprod.symm ▸ mul_nonneg (by decide : (0:ℤ) ≤ 8) hdir
  have h := nonneg_of_mul_nonneg_right hp (mul_self_pos.mpr hd)
  omega

lemma choose_direction {W : Finset ℤ} {a d : ℤ}
    (hfit : ∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = a + d*i) :
    ∃ b s : ℤ, 0 ≤ s*(b+36*s) ∧
      (∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = b+s*i) := by
  by_cases h : 0 ≤ d*(a+36*d)
  · exact ⟨a,d,h,hfit⟩
  · refine ⟨a+72*d,-d,?_,?_⟩
    · calc
        0 ≤ -(d*(a+36*d)) := by omega
        _ = (-d)*(a+72*d+36*(-d)) := by ring
    · intro w hw
      obtain ⟨i,hl,hu,rfl⟩ := hfit w hw
      exact ⟨72-i,by omega,by omega,by ring⟩

end Erdos963W65Progressions

namespace Erdos963W65Progressions
open Erdos963W65Cover Finset

def packetCheck (p : Packet) : Bool :=
  bitCover p.rows p.cap && p.keys.all (fun k => p.rows.all (fun r =>
    fastCheck (r.map (fun i => k + 8 * i))))

lemma check_cons {p : Packet} {ps : List Packet} (hp : packetCheck p = true)
    (hs : ∀ q ∈ ps, packetCheck q = true) : ∀ q ∈ p :: ps, packetCheck q = true := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact hs q hq

lemma dense_progression (baseRows : List (List ℤ)) (baseCap : ℕ) (packets : List Packet)
    (hbase : coverCheck baseRows baseCap = true)
    (hparam : verifies (orientedKeys (packets.flatMap Packet.keys)) baseRows = true)
    (hpackets : ∀ p ∈ packets, packetCheck p = true)
    {W : Finset ℤ} (hw : W.card = 65) {a d : ℤ} (ha : a % 4 = 1)
    (hd : d % 4 = 0) (hd0 : d ≠ 0)
    (hdir : 0 ≤ d * (a + 36*d))
    (hfit : ∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = a + d * i) :
    ∃ D ⊆ W, D.card = 8 ∧ AddDissociated (D : Set ℤ) := by
  classical
  let I := indices.filter (fun i => a + d * i ∈ W)
  let f : ℤ → ℤ := fun i => a + d * i
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hd0 (add_left_cancel h)
  have him : ∀ i ∈ I, a + d * i ∈ W := fun i hi => (mem_filter.mp hi).2
  have himage : I.image f = W := by
    ext w
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact him i hi
    · intro h
      obtain ⟨i, hl, hu, rfl⟩ := hfit w h
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu⟩, h⟩, rfl⟩
  have hic : I.card = 65 := by rw [← hw, ← himage, card_image_of_injective _ hf]
  have hsub : I ⊆ indices := filter_subset _ _
  by_contra! hn
  obtain ⟨k, hk, h4, hkeys⟩ := find_parameter ha hd hd0 hsub hic him hn (checked_cover hbase) hparam
  have hge := direction_bound hd0 hdir hk
  have hklist : k ∈ packets.flatMap Packet.keys := by simpa [orientedKeys, possibleKeys, h4, not_lt.mpr hge] using hkeys
  obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hklist
  obtain ⟨hcover, hkeys'⟩ := Bool.and_eq_true_iff.mp (hpackets p hp)
  obtain ⟨r, hr, hrsub, hrc⟩ := retained hsub hic (checked_cover (standard_cover hcover))
  have hgood := List.all_eq_true.mp (List.all_eq_true.mp hkeys' k hmem) r hr
  have hrow := distinctSums_sound _ (transfer_row hd0 hk r hgood)
  change AddDissociated ((r.map f).toFinset : Set ℤ) at hrow
  have he : (r.map f).toFinset = r.toFinset.image f := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, mem_image]
  rw [he] at hrow
  have hDW : r.toFinset.image f ⊆ W := by
    intro w hw'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw'
    exact him i (hrsub hi)
  exact hn _ hDW ((card_image_of_injective _ hf).trans hrc) hrow

end Erdos963W65Progressions

namespace Erdos963W65Progressions
open Finset

/-- The base family of index templates. -/
def base01 : List ℤ := [31, 55, 61, 62, 67, 2, 70, 72]
def base02 : List ℤ := [35, 27, 25, 48, 22, 10, 64, 3]
def base03 : List ℤ := [32, 20, 15, 11, 7, 4, 1, 71]
def base04 : List ℤ := [39, 30, 44, 18, 16, 60, 6, 5]
def base05 : List ℤ := [37, 45, 53, 56, 63, 65, 69, 0]
def base06 : List ℤ := [34, 21, 12, 61, 9, 8, 66, 68]
def base07 : List ℤ := [43, 47, 49, 51, 54, 15, 59, 71]
def base08 : List ℤ := [29, 26, 50, 21, 19, 17, 13, 72]
def base09 : List ℤ := [33, 40, 41, 52, 14, 63, 5, 0]
def base10 : List ℤ := [37, 42, 46, 23, 58, 12, 4, 1]
def base11 : List ℤ := [38, 41, 28, 24, 54, 7, 65, 2]
def base12 : List ℤ := [36, 46, 50, 57, 8, 64, 69, 70]
def base13 : List ℤ := [35, 25, 23, 51, 11, 6, 67, 3]
def base14 : List ℤ := [36, 52, 56, 58, 13, 59, 60, 68]
def base15 : List ℤ := [38, 44, 26, 57, 10, 62, 66, 70]
def base16 : List ℤ := [32, 31, 28, 18, 55, 16, 63, 1]
def base17 : List ℤ := [34, 29, 45, 24, 53, 14, 61, 7]
def base18 : List ℤ := [40, 42, 27, 47, 54, 9, 68, 71]
def base19 : List ℤ := [33, 39, 22, 19, 59, 6, 5, 4]
def base20 : List ℤ := [30, 43, 28, 48, 17, 9, 8, 66]
def base21 : List ℤ := [36, 31, 49, 20, 52, 19, 62, 72]
def base22 : List ℤ := [37, 33, 29, 43, 53, 58, 69, 0]
def base23 : List ℤ := [38, 42, 22, 20, 12, 11, 65, 2]
def base24 : List ℤ := [35, 27, 26, 57, 13, 60, 64, 3]
def base25 : List ℤ := [40, 18, 17, 55, 16, 14, 10, 67]

def baseRows : List (List ℤ) := [base01, base02, base03, base04, base05, base06, base07, base08, base09, base10, base11, base12, base13, base14, base15, base16, base17, base18, base19, base20, base21, base22, base23, base24, base25]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma baseCover : coverCheck baseRows 3 = true := by decide +kernel

/-- Each base-128 digit records one index from 0 to 72, least significant first. -/
def unpackRow : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, b => ((b%128 : ℕ) : ℤ) :: unpackRow n (b/128)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet01 : {p : Packet // packetCheck p = true} :=
  ⟨⟨3, ([
    36267814683886464, 40243956650905479, 40208596692452744, 36205826230519424,
    35137723455244035, 39144310266366604, 40811377111515779, 33466501745083782,
    38546244114909569, 39131081508947842, 40793676750079877, 35151054477787264,
    35722768884993162, 38010166459157524, 39654584039606410, 37398112935216387,
    36861757152756610, 39685166360577796, 37987829120550920, 40789451854857862,
    38009405146859906, 38546480327673992, 39658881720780684, 40239805021752454,
    39020781342262660] : List ℕ).map (unpackRow 8), [-282, -279, -267, -259, -249, -247, -237, -223, -221, -187, -161, -58, -50, -46, -42, -38, -34, -30, -26, -22, -14, -10, -6, -2, 6, 10, 14, 18, 22, 30, 34, 42, 66, 90]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet02 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    39703000988226442, 40833503468260619, 40744954911738899, 31170405488230784,
    39109194095724677, 35740636733064197, 36290115523560454, 31764109024412163,
    38554764235212161, 37437968067512710, 40222035938789389, 38559681752992906,
    39703136522831238, 38004765501981824, 40780382230267394, 40257430227354887,
    35164250502874754, 40252271977890691, 39109227102915585, 39667816345371781,
    36839869680582913, 35740633499306113, 35709401572803716, 40731449911249553,
    36813102681440900, 39712242100783884, 34605699405382530, 37934812302362372,
    38537377135986568, 36285854108665609, 37411545413797387, 40261792043485184,
    39095966376577027] : List ℕ).map (unpackRow 8), [-278, -74, -66, -62, -54]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet03 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    37371790666058112, 35163972410049537, 39703378085137038, 40217569164396807,
    40234815062411526, 39082596399137665, 39113349992434689, 38541809299228549,
    39650254987397382, 40820239533443844, 34592571833878019, 37402821297145344,
    39659085165249798, 40793473292945539, 36866324808450821, 33980861634593280,
    37983363965373314, 38009924326360578, 38000883654837379, 40806875740441609,
    40248425302083599, 34007461470208384, 36861994959456776, 39100499424920581,
    40226298440257412, 35722763985650689, 39712310308587143, 38541742997604869,
    40722516372932491, 35173116689270538, 35678406110872706, 38572632924472834,
    36875400630387972] : List ℕ).map (unpackRow 8), [-285, -274, -82, -78, -70]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet04 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    75531918465092, 9386440105668, 133085008764360, 53718612303037,
    53505180770627, 2274797854481337, 2899283655891392, 3479963805131078,
    2291971792804800, 6254925246568136, 572231991107399, 5767019115617602,
    7455868713819716, 1782181733932735, 3431208152096189, 4073943825572039,
    4007417168682819, 4007419592973758, 603364353056451, 2850941679000891,
    4003296978133061, 5115385331047749, 7961230671928895, 2340765295419588,
    1750977186111686, 1716143677823550, 1706616857337415, 7385083332600392,
    2376194245548614, 2310016850467906, 3506663739710267, 1197174728530879,
    607761852030535, 2850837786041282, 5736024477883711, 1166108135219265,
    3462372669446984, 709473686479045, 11352364779839942, 1166072395453765,
    2842178853100741, 40309963498312, 6245676808181192, 6822033292680515,
    4601294393024835, 7389516804102469, 1725177594142023, 1724382448476743,
    611992671871174] : List ℕ).map (unpackRow 8), [-218, -130, -126]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet05 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    39047241306211718, 40213174102380551, 36285787549420547, 37930169975375744,
    39676577254393728, 37402577534665217, 39702858138355974, 35168751916239363,
    40807080288424448, 34601404727807491, 38001228332255891, 36870929833494152,
    36307397136222217, 40252889897387917, 40776084553499783, 40208740863330570,
    40833367088023173, 38541878244868609, 37983396143876368, 40776120528145282,
    32899256849992962, 36861896458192261, 37979103913742471, 38555318057716097,
    39082875326762243, 37420310123071112, 36848598998601094, 39047345195042185,
    39096000763760514, 37442506516171150, 35164319512056067, 36254828085219848,
    40278866652367111, 39069231276835331, 39694546311220097, 38550918140643080,
    38559812153393922, 37974705307127302, 40762720223857286, 37438313803926030,
    40749145986075670, 40217638712017536, 39078269485877125, 39583734278015114,
    37354097848240135, 40226229716437895, 38559747500507777, 35700570031588736,
    39694440258176257] : List ℕ).map (unpackRow 8), [-194, -154, -150]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet06 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    2894920277761986, 8515214614814278, 5128922807950275, 7433876578882887,
    1139309137237952, 5687232326164161, 5701014343523514, 3511098035593027,
    79857716175047, 3408770425052736, 4020612377713605, 6813199578551494,
    177551386320836, 607594629390408, 17909003574716, 1720056621571780,
    4011888240008133, 691602293793478, 4570610607610820, 10811337960513345,
    1148307102309062, 7970165571527367, 2288058008100163, 1711572750507079,
    2841728942446013, 581477709011263, 6254715068014024, 75530029031752,
    571852123199281, 5682796648128835, 7385014621609794, 2287853737039816,
    1166143040314432] : List ℕ).map (unpackRow 8), [-266, -94]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet07 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    13887829792839, 682738301295048, 1157311492988996, 80136148737224,
    6250387351608646, 5124833709529795, 1157485440983234, 2841936451491653,
    7953019487231942, 5678746519167300, 1711812454881728, 1706963403168067,
    3462306116591685, 2876842166441922, 5137786521656775, 146488574320582,
    8524558584733503, 589724352618053, 1786715598215496, 2291803771132986,
    7403022888853317, 4667714732694856, 4628234590101187, 4016074983661638,
    1242121047630020, 2296199644847428, 2287713318116801, 612160959832258,
    66975553051843, 1188201149357255, 602983650285244, 5767294540913340,
    2841727581609671] : List ℕ).map (unpackRow 8), [-250, -102]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet08 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    36857600964855177, 40168845979420556, 38576924404352001, 37912545323221893,
    39663278693565314, 40793817966021121, 40828863282381829, 36303168151388675,
    36870932813877379, 31755590778880902, 40261135150450181, 40195062464153349,
    39136063929142276, 39131529249065737, 34605663456464258, 39640906439362434,
    37996730446860171, 37425018218989194, 38564112554673923, 40727223663446283,
    39654689566311555, 35709609367160960, 38537344944719750, 40252890964871310,
    36307743392613376, 35168784929491206, 39711723219125639, 39135581286486144,
    35155384637787524, 32331909646746884, 40832877965034754, 35163970512177158,
    34020615319143937] : List ℕ).map (unpackRow 8), [-234, -110]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet09 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    58006845479873, 1174975900506813, 1152740279866439, 616456463734214,
    2864170708984135, 2318364926810952, 585774844895302, 4020476306070855,
    3502162066627643, 3993982515290306, 2322828717007430, 3998555342494915,
    3444606254390977, 5141944056209221, 11352189988018119, 14063170804294,
    656176600522690, 678273699815620, 5780695646347072, 4544293197618628,
    7389412386738883, 2956769933188540, 5696373352439620, 1768950269452227,
    1166036995775813, 3426600692308802, 53643401777992, 6817636309425727,
    1166525023886661, 2859323586633151, 6254617363782851, 1786715338169416,
    4627751924179656] : List ℕ).map (unpackRow 8), [-206, -138]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet10 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    5142152647285446, 683048075827907, 1746717926793540, 7429583507742399,
    3985012188453826, 124636848102982, 4034154971602374, 1166142469576776,
    3435602377447622, 2292077562847173, 3435397854812996, 6870824668635588,
    3980717200219208, 4592669018792261, 1711672308588231, 2881587879189445,
    2899252559651015, 1196898227364808, 142020178763712, 572443530599367,
    2287367306811585, 124151223131194, 625355898462404, 2331693791417285,
    6817531619630915, 1839630692277825, 7956968973868092, 665527572585794,
    5789111360053056, 5678437820488384, 119787270020540, 2965495691927491,
    1139233117229512] : List ℕ).map (unpackRow 8), [-190, -158]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet11 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    37282967225287425, 40833571891825422, 35155380562822785, 34507625112617217,
    40842337440240520, 40239562366651280, 38568408878958215, 36839871345803904,
    39681146013174031, 40784639849284481, 37424705715733380, 36307951220969868,
    36773415818117633, 38564216435217032, 37402822089852427, 32890353061479813,
    39100433977232275, 40762235414628096, 39140429247746696, 31152436412597123,
    39109194364077450, 36298945984989824, 40793749779451394, 32296377338004224,
    39711550052959366, 36848598998601094, 39135789609223428, 39703069128427656,
    40248392561558917, 40212996892755715, 40749006911013507, 36875088725248646,
    35736205423840519, 36201185492926850, 34038485883406466, 35726576872392324,
    38576962285440394, 35740428963874049, 36866189280184464, 39100433677337091,
    40186540705811092, 35713521797072000, 39654449323084803, 38577547728424584,
    38577550458833152, 29468399616787074, 39702823216317705, 40234918403737090,
    40190837833288847] : List ℕ).map (unpackRow 8), [-270, -86]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet12 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    1706615779104703, 3431067995119173, 88829151975874, 589652644765116,
    6250248837014088, 2854888196169157, 2353856636526786, 5133251325550407,
    1210642936470726, 3422103056145352, 647448140357959, 1764587131820360,
    1157310139898557, 1742740004970303, 634254825053892, 589724872694848,
    1848496569949253, 6901885848886724, 66804287052227, 2274799215665218,
    3999036630375624, 5696373352439620, 2305132115860423, 4548140678915016,
    3990035184328511, 35635130242375, 3501988367800901, 10802609217445572,
    705109179554498, 1166038887391430, 1161569411849796, 3440034785811519,
    5111120944520512, 1773145160622279, 6339145017220540, 4605761429560897,
    2301255121542846, 12486885744992197, 4016352571236038, 7381065403276358,
    1729230151721413, 23307001634115, 5749356326805443, 6822239153447240,
    572197599433920, 2877500416778051, 3976220161940801, 4565830526899910,
    124151768555974] : List ℕ).map (unpackRow 8), [-262, -90]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet13 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    5092017821767, 9104929206477123, 1245792128655040, 3467048312087112,
    2296336804763205, 5124972503440836, 572127842081343, 1795338818772803,
    106419190586949, 1215108637122246, 1197273491906754, 7948312207269312,
    3418565093644612, 7965555112285764, 1848946765766083, 5696474812620479,
    2841384269553344, 6343714856082623, 6813717401330248, 3422583574733768,
    5146479566855618, 571855380043317, 2318983662281285, 4561501783269192,
    5687436303392579, 5709359435570755, 53643401777992, 106699982495551,
    53748112858566, 620684903440449, 2846197896060348, 62233617603383,
    1148482124241602, 3989552826966470, 581166848070583, 2287476316757320,
    2274624971481159, 4605659956616389, 5115828780260930, 9654442851442374,
    10789274967252678, 4011642036278983, 6254612233918535, 1724487417240389,
    2274587088559169, 5146650273129159, 1711950170709190, 1724590488083777,
    3418321331132865] : List ℕ).map (unpackRow 8), [-258, -98]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet14 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    3413335375124670, 8563969764614728, 3976529632337347, 2943957269962563,
    2274106895293628, 2345062445636931, 1206070387907266, 1733698528502341,
    5705100992339266, 5125075588947269, 93259687631941, 6281246419033536,
    31271733041608, 48970517568828, 4663315599793088, 1245618717252417,
    581096513821126, 6246442176814912, 71477731515840, 4003021261365573,
    2398184478171462, 1139581588822087, 633907710728519, 3408838047456200,
    7975009734500550, 4011888240008133, 5687368101862598, 8524318064337352,
    2978864603995334, 3533157522399168, 589621258673340, 155630137434055,
    5115728653967815, 5150840286322884, 1175249977400129, 2908009710476482,
    7380857615178180, 2309771466872773, 1139581613987911, 607557291499208,
    1711083881044673, 10221857696144967, 6866427408391876, 4574627708411587,
    607591953506240, 576357294431812, 1706650398971590, 2863823325944520,
    9628583468866] : List ℕ).map (unpackRow 8), [-246, -106]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet15 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    5137511670946623, 4654554699210431, 2859254586056392, 1258984668340292,
    3471305668943298, 2841382367089732, 2855166851046725, 5128851129606210,
    2318845950532039, 6290007363854146, 2296825684861126, 4016460245328454,
    2868464336002497, 1747066364435650, 674046898102337, 660681509428806,
    572168377948610, 2851147554134592, 1742181621142471, 6866460696484936,
    3431273354500799, 5776126071676606, 27293828144443, 3981168476003270,
    3497798388310471, 612610605849285, 9658945617469118, 2362756098301637,
    2402685073300802, 571851607284291, 598516628592197, 1206138828399044,
    1750980943977543, 35915681210312, 5687506631401032, 22374148480327,
    4007417168682819, 4632182166233032, 5704926765261252, 7385014619316040,
    5164242169437894, 10784741887188933, 1152671027877316, 2345267232432325,
    4618957185981888, 98281028639942, 17973392021191, 124188277726785,
    1733354956185795] : List ℕ).map (unpackRow 8), [-230, -114]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet16 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    6281207758217539, 2274001089631944, 5137715388210501, 4038516229741506,
    13406032453182, 62577791884608, 2358738437463873, 695966005895880,
    2309497943578950, 2309772025028931, 2309466293590854, 1795514958798398,
    4552709471411902, 5678536869191879, 2921411342228935, 5687439803522119,
    4570440146854341, 7402709601261764, 10784841717602504, 2886230753599168,
    665422876416702, 4552603407818044, 1192811305933368, 1139443372122696,
    9650082140708421, 6245676787325632, 79894533561543, 3994019835927232,
    62234720853828, 3431482465819848, 612303255706683, 678269635321543,
    4069234653846600, 5705098555597252, 1706617110794692, 2850249354371014,
    3994226290319685, 6835259084512453, 4543534584340934, 4711095129796,
    8519782314614471, 2890731076116417, 5128783213109186, 1799844537391935,
    652053964330819, 3524256187932225, 1161606982128966, 1139759339429574,
    119961482451776] : List ℕ).map (unpackRow 8), [-226, -118]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet17 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    1139477173556040, 2287505565965627, 1227922929950146, 111095594047805,
    2278916166180806, 4038273822417477, 2842215110795330, 2872410016211010,
    2890145092084294, 31447566687172, 1165900888497601, 3466841604120387,
    53855782837436, 4592462612782917, 1183733030461379, 7389343678161348,
    4543530836861128, 5128713680034884, 1733285156691646, 2282971688869575,
    625217651726143, 1140103198858305, 696416977378623, 1759844961657415,
    2283590990470466, 4561369442212933, 2881482885094599, 6272550972284487,
    3989549039328838, 5683145381535938, 607866799775553, 1751185766538951,
    119855981109315, 4020750099734854, 3519962566958140, 585771883682629,
    6290385866219335, 3502127704793800, 89000128568131, 2952579129367481,
    5128711522132038, 4583596682336584, 713800842812353, 603086773770694,
    6826466758025285, 8550773429115848, 3431273341984190, 5735957098421960,
    102335207151679] : List ℕ).map (unpackRow 8), [-222, -122]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet18 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    3497556521541956, 1720606668971457, 1746821515565895, 6822202901946436,
    13407366226243, 2903479600193991, 1724593466171201, 2301082527964608,
    7957278471428805, 1170509675847622, 3457766036366152, 4002949834070471,
    3457529305423176, 2297200663813191, 6263550637891522, 6822033292680515,
    2327470261738946, 6254681775808072, 66594909510717, 1148895512697029,
    1183733030461379, 75944499519300, 683082974583994, 705142192939208,
    1148584394005690, 673944911633732, 22338198951366, 1725109411502919,
    57733305851969, 5691697991031237, 621338250042949, 5111639842872774,
    4016353380703938, 3466634908901317, 1166072143679688, 7403022888853317,
    2868047142966984, 2296165828370243, 1241323473131836, 2309632698572737,
    5128750216634052, 594292824037572, 3519616545200574, 3976428474228166,
    5133214262632000, 5128684452143171, 2850323478552647, 31309846779836,
    4596759175995718] : List ℕ).map (unpackRow 8), [-214, -134]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet19 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    1813104420428869, 7389377765104581, 581064578571971, 2332073671925054,
    665594687922760, 2872652971383750, 7996586574340039, 3994020112965570,
    6281246419033536, 2420450939347784, 5749356326805443, 1245688510618945,
    5125836430918, 9100390449190984, 40622155847876, 2274864130710851,
    3993882925456196, 11356590748622919, 4570124991177159, 7956968973868092,
    26945633754430, 1165871134203718, 27083863089477, 4583734668910920,
    1795754912701758, 2859633080163779, 1711363891027649, 3479756004466247,
    1214661400401736, 1161954637733567, 3985051122015174, 1215247407684805,
    2863892056054974, 3502162066627643, 5705099085799749, 7416185118220616,
    4570371425247297, 638722390368450, 8524143017155782, 1725043116383295,
    1148515129417667, 633948815106244, 133604192361792, 17941224249796,
    1817951851076541, 2296202344078020, 638862257610309, 4113594688921799,
    6254682561992391] : List ℕ).map (unpackRow 8), [-202, -142]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet20 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    4557103702957123, 3453234086584390, 696035784433858, 7978923514961478,
    7956724708188230, 1786439635967175, 1813588973804351, 5133248613736003,
    2881448250595395, 1706790042295495, 1197032168332346, 102577350745403,
    7957278471428805, 2389421947969085, 1201395563238088, 611885825924036,
    2287681124819016, 4552395340747841, 31273603816903, 4002880573546176,
    647346965487036, 2943748133461823, 4096037674131263, 1241601331224257,
    2287400601181383, 2846162432973508, 8533010790653640, 2283107785776964,
    691810622922436, 6844330837662785, 3506351790366152, 1800290958352840,
    1839907455606981, 88897328357312, 9649974462223942, 4552638293858503,
    6817531061674307, 5678331243503942, 603160595915462, 3484224678846530,
    5181903905611970, 146419837918917, 5173178407117381, 2885742406329032,
    4544256155738052, 674183267638587, 115873485167166, 1804689256241596,
    2841520890239559] : List ℕ).map (unpackRow 8), [-198, -146]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet21 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    35718159000700677, 40235060708329988, 35124110505886081, 36285681192109701,
    40815978900474258, 35155454974299009, 39069508868706433, 32881387879499778,
    40807013737400840, 40841886166518534, 38005422932266633, 36259086763050243,
    39118127589902976, 37380728514151941, 40824326429345409, 33471102187816711,
    38541812004720647, 37987829120550920, 38559608987814158, 38550642459496711,
    39131495445007244, 36853059808428676, 39685574913051524, 36764446043145866,
    40266082424326022, 40744610227947530, 36263552484852738, 34029417098038016,
    36210291377473155, 39091602440375681, 35696240195292672, 39641115846559104,
    40208221170042371, 39685304092918658, 39135717907450509, 37960711716094982,
    39667846907134465, 36857672636974988, 39681043212993800, 38573083122453523,
    40257290359849732, 37996759129245442, 34587998194713344, 39091499365437570,
    40235162443238534, 40212964680533511, 37424845088473474, 38528718471333000,
    38550743636527239] : List ℕ).map (unpackRow 8), [-186, -162]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet22 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    48864705336904, 2349459686956868, 1742354212789568, 1839700760125506,
    5119849653770566, 3417703957044668, 7961228759209798, 3976427113177031,
    4641430338133179, 1148098466582725, 660748328902082, 10784841988101960,
    5186647699022019, 5110981362161724, 629615719423808, 4619060542053700,
    2345405755580486, 2300735713697991, 4060439097727802, 1751289084599111,
    2845855114534856, 2384919995932610, 2868291755221704, 1187993690611400,
    4029724459146429, 3448969957809732, 53369113616451, 7389586343715013,
    616320128097342, 682842986930372, 4587962833526591, 7956763096407366,
    4885060361923, 6281380361885638, 1760019178413767, 3555041697685703,
    4610127276466241, 115459564034614, 2344923643617093, 2376469127699910,
    3985463172502471, 1804689256241596, 2841389392747720, 1148515129417667,
    1152636433390533, 49003256078659, 9664023207618, 2859182622482756,
    5173075067544133] : List ℕ).map (unpackRow 8), [-182, -166]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet23 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    37398180004087305, 38537170457494914, 40811515374801161, 35704895608964738,
    36861996022679814, 37934812302362372, 37384951788030211, 39681250724270854,
    40802404394240640, 34605872586673152, 40820204604999178, 35172906460005378,
    39131629878428674, 40221796779377670, 36826574127402369, 36272277687550721,
    38542053864884355, 39711963728906375, 40727053200523648, 39118126534953231,
    40230730037006471, 37433469108310017, 40217606783405832, 37956352632818563,
    35722766456308609, 35128894072112644, 38564144462743309, 38413542231492613,
    40226159657043077, 39091602987865354, 39609741349241476, 38009994409201924,
    39702791551403527] : List ℕ).map (unpackRow 8), [-210]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet24 : {p : Packet // packetCheck p = true} :=
  ⟨⟨4, ([
    7961231743622728, 115805306788666, 150749179797700, 4632359098834760,
    7965695005434311, 2287408681655493, 603193082780869, 3435570469231286,
    2855098940972349, 611917773938118, 13054338174705605, 585326843126343,
    2841589328698304, 5722657453302086, 84292028489028, 1768916989550915,
    634773442419651, 3519684191117636, 1720190835203262, 1156967360913861,
    2287296133321277, 4055969395875782, 1756104047288135, 6263407779599944,
    1166211736656961, 7384874470741824, 5736369155350210, 66701190928832,
    2349735892195656, 5767294540913340, 1768916173495745, 2867980313320381,
    1143873840159430] : List ℕ).map (unpackRow 8), [-178]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet25 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    3453610674150981, 2398184478171462, 4570266183950143, 120479313403204,
    4570333827586759, 2429246493302468, 1822040943157059, 1711222655767488,
    5678398865825864, 1706618472193343, 3422236179110081, 2872411652071108,
    6813375452389573, 2305342298513733, 4002954179632454, 35497406044487,
    1790912895050056, 4020750099734854, 7482740185095617, 2974397575946307,
    607591921818688, 1165901695851460, 576354614435394, 4064904508972103,
    6343714856082623, 10288521521521092, 3981063519657798, 5709323720873672,
    572237101603262, 4574698051182791, 9146462919747, 40171406184763,
    1156964361179066, 7424977151206086, 6848592814595267, 1148657148337734,
    4570128224952903, 656486911679811, 79858540206143, 2841730578389576,
    3431482465819848, 700848049971138, 4011681817336391, 6254543231425733,
    2278504643910720, 1174972108906047, 7429582717116101, 13545623199422,
    638375541887944] : List ℕ).map (unpackRow 8), [-254]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet26 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    2310118306537286, 5789251221151560, 4636927333408448, 5740525591241286,
    2331865363947457, 616836316929599, 3976151415020098, 2903514511549126,
    3418563732544200, 22200999024066, 4012128487759560, 1161399215282487,
    718232991293509, 13716882807619, 9087062392037447, 1720121293132740,
    5678537380419144, 1728815121030468, 4502783038914, 4548376902197447,
    1773280143531714, 1188063758836293, 13339995217341, 1232496277495230,
    7424873530859972, 12486885744992197, 6866251285174471, 4853674663358,
    2407324980240451, 4034154971602374, 3546176350329280, 8532972928687175,
    5701014343523514, 572133206497730, 1148100929183044, 133191626154437,
    7952291714241863, 1148167477843009, 2863822784731208, 3524256187932225,
    4020579645235142, 2309635934461894, 7517889654250951, 2282934630210617,
    6821965349018824, 7947935873343045, 629897335545278, 7974456205992001,
    2850251774466627] : List ℕ).map (unpackRow 8), [-242]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet27 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    4587995546657736, 2358670795939528, 67011252870597, 705073477688259,
    3985913370698309, 6339145017220540, 4650086024633666, 5691940134526402,
    6813059434307140, 2854887898142530, 656106809302984, 7956726568131399,
    3430996568152775, 2371829474483526, 44711493146823, 13924911767749,
    2943853112745276, 5146411092762567, 2974744138735681, 3413266934634952,
    602880059792829, 84293653944900, 9127475115204933, 3985084414549057,
    3989583099043910, 580929037573955, 10239728004571846, 2894992746814656,
    3506317971626564, 744794136255426, 10226290907831741, 5124802877563078,
    6822034360246982, 1188132442347968, 6866460696484936, 1711536513752130,
    1742740004970303, 3976149250642755, 1139303500045640, 9658945617469118,
    571956810600120, 8515208126013126, 8900288500932, 2283108301198788,
    18046467891009, 11923972579662535, 6294678914719939, 1139856732919619,
    1152530873029813] : List ℕ).map (unpackRow 8), [-238]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet28 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    5678642087369415, 2288269311025351, 5704960025745861, 1746510157749316,
    1192494776672063, 3444508315344961, 1764348778176198, 1707101934821442,
    2305061479358017, 1715968089347016, 1161744163233859, 119998277067080,
    2845955194459079, 4038416669827397, 4561400310193728, 2899421092978118,
    22965308513604, 2863579859327936, 57902948556482, 1250331143938244,
    2349630931852990, 71170398215620, 603227960219587, 6281172556912712,
    2885916109331391, 5186647699022019, 5709359435570755, 7407246448155967,
    1831250963635650, 625284749988168, 1742875818532420, 3488967121787963,
    598795579400774, 3418080267523143, 625042371761606, 9044755356860,
    1245930649887176, 1152603149490879, 53228681713093, 8630630326755654,
    2282898367977399, 2322828979135174, 8528577300208965, 4552603390843336,
    705072936623299, 4042638043684032, 5110917246132167, 585293548510149,
    3431519247768894] : List ℕ).map (unpackRow 8), [-174]⟩, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def packet29 : {p : Packet // packetCheck p = true} :=
  ⟨⟨6, ([
    38541812254050828, 39060571261503114, 32890321943922436, 33448768886211978,
    40784917961180290, 36299081263860622, 37939069405447680, 35722768884993162,
    38492671077139333, 34601401477106578, 37965356215813383, 40735710791436172,
    40806838696100869, 36298809097587584, 39711996742289412, 39016316465907984,
    37890416290661765, 40119670971384322, 40235092106808321, 36237061120214917,
    35718433341753217, 35713933532856962, 36857531448149760, 30625294468123264,
    40252895052779650, 40172862830856465, 36844372450624260, 38577548825400320,
    37331552713328395, 40230866926372102, 40824777692596611, 38568610131723010,
    40194819775235337, 36857534126377227, 37983328276171905, 40757908799391234,
    38550608611231883, 39681183036195585, 40842475923080840, 39712316254343427,
    35137793529695617, 36237097922987139, 35683012780281091, 39131289282233859,
    38009989780128515, 36781901593495693, 39685406906256384, 39135860721140609,
    35128685768494980] : List ℕ).map (unpackRow 8), [-170]⟩, by decide +kernel⟩

def certificates : List Packet := [packet01.val, packet02.val, packet03.val, packet04.val, packet05.val, packet06.val, packet07.val, packet08.val, packet09.val, packet10.val, packet11.val, packet12.val, packet13.val, packet14.val, packet15.val, packet16.val, packet17.val, packet18.val, packet19.val, packet20.val, packet21.val, packet22.val, packet23.val, packet24.val, packet25.val, packet26.val, packet27.val, packet28.val, packet29.val]

def offsetMask : ℕ := 1963050605059593707986382578566099829451821750833463782565127848136173917172471847745997412185049438616119139172310278811906028591853664044788679977888609674369096815745032

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma offsetMask_eq : keyBits (certificates.flatMap Packet.keys) = offsetMask := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base01_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base01, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base02_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base02, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base03_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base03, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base04_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base04, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base05_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base05, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base06_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base06, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base07_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base07, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base08_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base08, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base09_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base09, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base10_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base11_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base11, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base12_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base12, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base13_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base13, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base14_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base14, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base15_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base15, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base16_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base16, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base17_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base17, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base18_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base18, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base19_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base19, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base20_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base21_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base21, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base22_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base22, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base23_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base23, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base24_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base24, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def base25_offsets : {r : List ℤ // verifies (orientedBits offsetMask) [r] = true} :=
  ⟨base25, by decide +kernel⟩

lemma baseParameters :
    verifies (orientedKeys (certificates.flatMap Packet.keys)) baseRows = true := by
  rw [← oriented_eq, offsetMask_eq]
  unfold baseRows
  apply verify_cons base01_offsets.property
  apply verify_cons base02_offsets.property
  apply verify_cons base03_offsets.property
  apply verify_cons base04_offsets.property
  apply verify_cons base05_offsets.property
  apply verify_cons base06_offsets.property
  apply verify_cons base07_offsets.property
  apply verify_cons base08_offsets.property
  apply verify_cons base09_offsets.property
  apply verify_cons base10_offsets.property
  apply verify_cons base11_offsets.property
  apply verify_cons base12_offsets.property
  apply verify_cons base13_offsets.property
  apply verify_cons base14_offsets.property
  apply verify_cons base15_offsets.property
  apply verify_cons base16_offsets.property
  apply verify_cons base17_offsets.property
  apply verify_cons base18_offsets.property
  apply verify_cons base19_offsets.property
  apply verify_cons base20_offsets.property
  apply verify_cons base21_offsets.property
  apply verify_cons base22_offsets.property
  apply verify_cons base23_offsets.property
  apply verify_cons base24_offsets.property
  apply verify_cons base25_offsets.property
  rfl

lemma all_packets : ∀ p ∈ certificates, packetCheck p = true := by
  unfold certificates
  apply check_cons packet01.property
  apply check_cons packet02.property
  apply check_cons packet03.property
  apply check_cons packet04.property
  apply check_cons packet05.property
  apply check_cons packet06.property
  apply check_cons packet07.property
  apply check_cons packet08.property
  apply check_cons packet09.property
  apply check_cons packet10.property
  apply check_cons packet11.property
  apply check_cons packet12.property
  apply check_cons packet13.property
  apply check_cons packet14.property
  apply check_cons packet15.property
  apply check_cons packet16.property
  apply check_cons packet17.property
  apply check_cons packet18.property
  apply check_cons packet19.property
  apply check_cons packet20.property
  apply check_cons packet21.property
  apply check_cons packet22.property
  apply check_cons packet23.property
  apply check_cons packet24.property
  apply check_cons packet25.property
  apply check_cons packet26.property
  apply check_cons packet27.property
  apply check_cons packet28.property
  apply check_cons packet29.property
  simp

theorem progression {W : Finset ℤ} {a d : ℤ} (hw : W.card = 65)
    (hr : ∀ w ∈ W, w % 4 = 1)
    (hfit : ∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = a + d * i) :
    ∃ D ⊆ W, D.card = 8 ∧ AddDissociated (D : Set ℤ) := by
  obtain ⟨b,s,hdir,hfit'⟩ := choose_direction hfit
  obtain ⟨ha, hd, hd0⟩ := step_constraints hw hr hfit'
  exact dense_progression baseRows 3 certificates baseCover baseParameters all_packets hw ha hd hd0 hdir hfit'

end Erdos963W65Progressions

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro W a d hw hr hfit
  exact Erdos963W65Progressions.progression hw hr hfit
