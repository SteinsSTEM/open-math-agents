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
open Erdos963W65Cover Finset

def packetCheck (p : Packet) : Bool :=
  coverCheck p.rows p.cap && p.keys.all (fun k => p.rows.all (fun r =>
    fastCheck (r.map (fun i => k + 8 * i))))

lemma check_cons {p : Packet} {ps : List Packet} (hp : packetCheck p = true)
    (hs : ∀ q ∈ ps, packetCheck q = true) : ∀ q ∈ p :: ps, packetCheck q = true := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact hs q hq

lemma dense_progression (baseRows : List (List ℤ)) (baseCap : ℕ) (packets : List Packet)
    (hbase : coverCheck baseRows baseCap = true)
    (hparam : verifies (possibleKeys (packets.flatMap Packet.keys)) baseRows = true)
    (hpackets : ∀ p ∈ packets, packetCheck p = true)
    {W : Finset ℤ} (hw : W.card = 65) {a d : ℤ} (ha : a % 4 = 1)
    (hd : d % 4 = 0) (hd0 : d ≠ 0)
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
  have hklist : k ∈ packets.flatMap Packet.keys := by simpa [possibleKeys, h4] using hkeys
  obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hklist
  obtain ⟨hcover, hkeys'⟩ := Bool.and_eq_true_iff.mp (hpackets p hp)
  obtain ⟨r, hr, hrsub, hrc⟩ := retained hsub hic (checked_cover hcover)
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

/-- The base family of index templates. -/
def baseRows : List (List ℤ) := [
  [31, 55, 61, 62, 67, 2, 70, 72],
  [35, 27, 25, 48, 22, 10, 64, 3],
  [32, 20, 15, 11, 7, 4, 1, 71],
  [39, 30, 44, 18, 16, 60, 6, 5],
  [37, 45, 53, 56, 63, 65, 69, 0],
  [34, 21, 12, 61, 9, 8, 66, 68],
  [43, 47, 49, 51, 54, 15, 59, 71],
  [29, 26, 50, 21, 19, 17, 13, 72],
  [33, 40, 41, 52, 14, 63, 5, 0],
  [37, 42, 46, 23, 58, 12, 4, 1],
  [38, 41, 28, 24, 54, 7, 65, 2],
  [36, 46, 50, 57, 8, 64, 69, 70],
  [35, 25, 23, 51, 11, 6, 67, 3],
  [36, 52, 56, 58, 13, 59, 60, 68],
  [38, 44, 26, 57, 10, 62, 66, 70],
  [32, 31, 28, 18, 55, 16, 63, 1],
  [34, 29, 45, 24, 53, 14, 61, 7],
  [40, 42, 27, 47, 54, 9, 68, 71],
  [33, 39, 22, 19, 59, 6, 5, 4],
  [30, 43, 28, 48, 17, 9, 8, 66],
  [36, 31, 49, 20, 52, 19, 62, 72],
  [37, 33, 29, 43, 53, 58, 69, 0],
  [38, 42, 22, 20, 12, 11, 65, 2],
  [35, 27, 26, 57, 13, 60, 64, 3],
  [40, 18, 17, 55, 16, 14, 10, 67]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma baseCover : coverCheck baseRows 3 = true := by decide +kernel

def packet01 : Packet := ⟨3, [
  [0, 7, 13, 24, 42, 44, 54, 64],
  [7, 31, 34, 36, 37, 53, 62, 71],
  [8, 11, 21, 22, 23, 48, 54, 71],
  [0, 13, 20, 26, 29, 32, 40, 64],
  [3, 14, 16, 38, 44, 50, 53, 62],
  [12, 21, 30, 35, 47, 49, 68, 69],
  [3, 5, 27, 28, 51, 55, 63, 72],
  [6, 11, 16, 35, 50, 51, 57, 59],
  [1, 19, 20, 31, 45, 51, 60, 68],
  [2, 15, 18, 40, 46, 48, 65, 69],
  [5, 15, 21, 30, 32, 52, 59, 72],
  [0, 1, 4, 29, 42, 54, 56, 62],
  [10, 25, 34, 46, 52, 53, 58, 63],
  [20, 24, 27, 45, 56, 65, 66, 67],
  [10, 17, 22, 27, 37, 52, 56, 70],
  [3, 10, 24, 38, 43, 44, 55, 66],
  [2, 7, 12, 39, 42, 50, 61, 65],
  [4, 14, 25, 30, 45, 46, 63, 70],
  [8, 16, 19, 36, 43, 55, 61, 67],
  [6, 13, 17, 35, 37, 57, 58, 72],
  [2, 19, 28, 31, 36, 43, 66, 67],
  [8, 17, 23, 26, 29, 58, 60, 68],
  [12, 15, 32, 41, 47, 49, 57, 70],
  [6, 25, 28, 33, 59, 60, 61, 71],
  [4, 11, 14, 22, 26, 38, 40, 69]], [-646, -630, -626, -602, -598, -590, -586, -582, -578, -574, -570, -566, -554, -534, -389, -373, -282, -279, -267, -259, -249, -247, -237, -223, -221, -187, -161, -58, -50, -46, -42, -38, -34, -30, -26, -22, -14, -10, -6, -2, 6, 10, 14, 18, 22, 30, 34, 42, 66, 90]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet01_ok : packetCheck packet01 = true := by decide +kernel

def packet02 : Packet := ⟨3, [
  [72, 65, 59, 48, 30, 28, 18, 8],
  [65, 41, 38, 36, 35, 19, 10, 1],
  [64, 61, 51, 50, 49, 24, 18, 1],
  [72, 59, 52, 46, 43, 40, 32, 8],
  [69, 58, 56, 34, 28, 22, 19, 10],
  [60, 51, 42, 37, 25, 23, 4, 3],
  [69, 67, 45, 44, 21, 17, 9, 0],
  [66, 61, 56, 37, 22, 21, 15, 13],
  [71, 53, 52, 41, 27, 21, 12, 4],
  [70, 57, 54, 32, 26, 24, 7, 3],
  [67, 57, 51, 42, 40, 20, 13, 0],
  [72, 71, 68, 43, 30, 18, 16, 10],
  [62, 47, 38, 26, 20, 19, 14, 9],
  [52, 48, 45, 27, 16, 7, 6, 5],
  [62, 55, 50, 45, 35, 20, 16, 2],
  [69, 62, 48, 34, 29, 28, 17, 6],
  [70, 65, 60, 33, 30, 22, 11, 7],
  [68, 58, 47, 42, 27, 26, 9, 2],
  [64, 56, 53, 36, 29, 17, 11, 5],
  [66, 59, 55, 37, 35, 15, 14, 0],
  [70, 53, 44, 41, 36, 29, 6, 5],
  [64, 55, 49, 46, 43, 14, 12, 4],
  [60, 57, 40, 31, 25, 23, 15, 2],
  [66, 47, 44, 39, 13, 12, 11, 1],
  [68, 61, 58, 50, 46, 34, 32, 3]], [-562, -558, -546, -542, -538, -530, -526, -518, -341, -294]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet02_ok : packetCheck packet02 = true := by decide +kernel

def packet03 : Packet := ⟨4, [
  [62, 33, 26, 21, 20, 19, 5, 2],
  [61, 46, 36, 31, 26, 13, 4, 0],
  [53, 48, 43, 41, 39, 30, 24, 0],
  [72, 69, 66, 51, 47, 30, 25, 17],
  [67, 55, 44, 28, 27, 21, 12, 3],
  [67, 64, 51, 36, 17, 11, 10, 9],
  [66, 64, 57, 35, 25, 19, 13, 8],
  [69, 68, 65, 48, 41, 31, 18, 16],
  [71, 61, 58, 51, 31, 29, 10, 4],
  [66, 53, 45, 42, 37, 20, 8, 6],
  [59, 56, 47, 38, 32, 17, 15, 1],
  [62, 47, 32, 28, 16, 14, 9, 4],
  [66, 61, 34, 33, 27, 15, 5, 2],
  [72, 63, 54, 44, 40, 36, 7, 5],
  [70, 60, 57, 35, 30, 23, 16, 0],
  [65, 62, 50, 38, 18, 11, 7, 1],
  [70, 59, 55, 40, 23, 18, 13, 10],
  [69, 65, 52, 35, 34, 33, 8, 1],
  [71, 48, 37, 33, 32, 20, 12, 3],
  [67, 63, 40, 22, 21, 19, 13, 2],
  [71, 70, 64, 57, 31, 19, 16, 7],
  [71, 55, 48, 42, 29, 11, 10, 9],
  [68, 63, 58, 41, 25, 24, 17, 9],
  [55, 51, 50, 47, 45, 39, 27, 0],
  [68, 67, 39, 37, 34, 30, 22, 7],
  [60, 50, 45, 43, 26, 6, 3, 2],
  [70, 65, 60, 38, 20, 18, 12, 11],
  [68, 58, 43, 41, 28, 24, 23, 5],
  [64, 57, 56, 50, 35, 23, 14, 4],
  [63, 58, 53, 36, 28, 15, 14, 8],
  [61, 60, 59, 49, 37, 21, 14, 6],
  [72, 56, 49, 34, 25, 12, 6, 1],
  [69, 56, 45, 40, 24, 22, 15, 3]], [-522, -514, -510, -502, -298, -285]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet03_ok : packetCheck packet03 = true := by decide +kernel

def packet04 : Packet := ⟨4, [
  [10, 39, 46, 51, 52, 53, 67, 70],
  [11, 26, 36, 41, 46, 59, 68, 72],
  [19, 24, 29, 31, 33, 42, 48, 72],
  [0, 3, 6, 21, 25, 42, 47, 55],
  [5, 17, 28, 44, 45, 51, 60, 69],
  [5, 8, 21, 36, 55, 61, 62, 63],
  [6, 8, 15, 37, 47, 53, 59, 64],
  [3, 4, 7, 24, 31, 41, 54, 56],
  [1, 11, 14, 21, 41, 43, 62, 68],
  [6, 19, 27, 30, 35, 52, 64, 66],
  [13, 16, 25, 34, 40, 55, 57, 71],
  [10, 25, 40, 44, 56, 58, 63, 68],
  [6, 11, 38, 39, 45, 57, 67, 70],
  [0, 9, 18, 28, 32, 36, 65, 67],
  [2, 12, 15, 37, 42, 49, 56, 72],
  [7, 10, 22, 34, 54, 61, 65, 71],
  [2, 13, 17, 32, 49, 54, 59, 62],
  [3, 7, 20, 37, 38, 39, 64, 71],
  [1, 24, 35, 39, 40, 52, 60, 69],
  [5, 9, 32, 50, 51, 53, 59, 70],
  [1, 2, 8, 15, 41, 53, 56, 65],
  [1, 17, 24, 30, 43, 61, 62, 63],
  [4, 9, 14, 31, 47, 48, 55, 63],
  [17, 21, 22, 25, 27, 33, 45, 72],
  [4, 5, 33, 35, 38, 42, 50, 65],
  [12, 22, 27, 29, 46, 66, 69, 70],
  [2, 7, 12, 34, 52, 54, 60, 61],
  [4, 14, 29, 31, 44, 48, 49, 67],
  [8, 15, 16, 22, 37, 49, 58, 68],
  [9, 14, 19, 36, 44, 57, 58, 64],
  [11, 12, 13, 23, 35, 51, 58, 66],
  [0, 16, 23, 38, 47, 60, 66, 71],
  [3, 16, 27, 32, 48, 50, 57, 69]], [-278, -74, -66, -62, -54]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet04_ok : packetCheck packet04 = true := by decide +kernel

def packet05 : Packet := ⟨4, [
  [0, 19, 21, 26, 33, 46, 49, 66],
  [1, 8, 18, 35, 37, 46, 59, 62],
  [14, 21, 23, 25, 49, 64, 67, 70],
  [7, 18, 24, 30, 40, 53, 56, 71],
  [6, 18, 24, 27, 30, 43, 60, 71],
  [1, 7, 21, 26, 33, 45, 54, 69],
  [1, 24, 25, 34, 39, 44, 61, 69],
  [5, 15, 32, 34, 36, 50, 59, 68],
  [6, 18, 28, 30, 38, 54, 55, 70],
  [4, 22, 38, 40, 42, 57, 65, 72],
  [3, 12, 26, 32, 44, 56, 57, 61],
  [0, 12, 14, 40, 47, 53, 56, 66],
  [6, 10, 17, 27, 37, 55, 57, 70],
  [3, 17, 31, 38, 42, 46, 59, 72],
  [5, 6, 7, 19, 34, 55, 62, 65],
  [0, 4, 17, 23, 30, 45, 46, 60],
  [2, 23, 31, 36, 49, 53, 60, 67],
  [2, 12, 38, 43, 50, 58, 66, 67],
  [3, 9, 23, 27, 35, 51, 64, 67],
  [9, 24, 28, 39, 50, 52, 62, 72],
  [15, 16, 25, 39, 44, 55, 63, 71],
  [0, 3, 20, 37, 50, 51, 52, 60],
  [8, 20, 21, 26, 32, 57, 61, 65],
  [5, 8, 13, 22, 39, 54, 58, 69],
  [4, 31, 36, 41, 47, 51, 58, 71],
  [1, 8, 10, 14, 34, 53, 58, 63],
  [7, 13, 29, 41, 44, 68, 69, 70],
  [5, 20, 22, 35, 45, 48, 59, 68],
  [11, 15, 19, 22, 27, 29, 43, 72],
  [10, 14, 33, 47, 54, 56, 61, 62],
  [2, 9, 16, 19, 36, 42, 48, 63],
  [2, 12, 15, 28, 47, 51, 66, 68],
  [4, 10, 25, 28, 52, 63, 64, 65]], [-274, -82, -78, -70]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet05_ok : packetCheck packet05 = true := by decide +kernel

def packet06 : Packet := ⟨4, [
  [72, 53, 51, 46, 39, 26, 23, 6],
  [71, 64, 54, 37, 35, 26, 13, 10],
  [58, 51, 49, 47, 23, 8, 5, 2],
  [65, 54, 48, 42, 32, 19, 16, 1],
  [66, 54, 48, 45, 42, 29, 12, 1],
  [71, 65, 51, 46, 39, 27, 18, 3],
  [71, 48, 47, 38, 33, 28, 11, 3],
  [67, 57, 40, 38, 36, 22, 13, 4],
  [66, 54, 44, 42, 34, 18, 17, 2],
  [68, 50, 34, 32, 30, 15, 7, 0],
  [69, 60, 46, 40, 28, 16, 15, 11],
  [72, 60, 58, 32, 25, 19, 16, 6],
  [66, 62, 55, 45, 35, 17, 15, 2],
  [69, 55, 41, 34, 30, 26, 13, 0],
  [67, 66, 65, 53, 38, 17, 10, 7],
  [72, 68, 55, 49, 42, 27, 26, 12],
  [70, 49, 41, 36, 23, 19, 12, 5],
  [70, 60, 34, 29, 22, 14, 6, 5],
  [69, 63, 49, 45, 37, 21, 8, 5],
  [63, 48, 44, 33, 22, 20, 10, 0],
  [57, 56, 47, 33, 28, 17, 9, 1],
  [72, 69, 52, 35, 22, 21, 20, 12],
  [64, 52, 51, 46, 40, 15, 11, 7],
  [67, 64, 59, 50, 33, 18, 14, 3],
  [68, 41, 36, 31, 25, 21, 14, 1],
  [71, 64, 62, 58, 38, 19, 14, 9],
  [65, 59, 43, 31, 28, 4, 3, 2],
  [67, 52, 50, 37, 27, 24, 13, 4],
  [61, 57, 53, 50, 45, 43, 29, 0],
  [62, 58, 39, 25, 18, 16, 11, 10],
  [70, 63, 56, 53, 36, 30, 24, 9],
  [70, 60, 57, 44, 25, 21, 6, 4],
  [68, 62, 47, 44, 20, 9, 8, 7]], [-506, -498, -494, -302]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet06_ok : packetCheck packet06 = true := by decide +kernel

def packet07 : Packet := ⟨6, [
  [4, 24, 27, 31, 38, 50, 55, 72],
  [4, 11, 18, 45, 49, 55, 70, 72],
  [0, 13, 24, 35, 36, 39, 42, 72],
  [11, 15, 17, 18, 19, 45, 60, 72],
  [5, 6, 28, 30, 46, 51, 60, 72],
  [15, 17, 19, 24, 30, 43, 67, 68],
  [8, 21, 34, 37, 39, 44, 53, 67],
  [2, 6, 10, 21, 37, 40, 49, 66],
  [8, 17, 26, 36, 52, 55, 63, 68],
  [0, 27, 28, 29, 36, 46, 58, 61],
  [1, 10, 12, 36, 54, 58, 70, 71],
  [6, 14, 22, 26, 28, 38, 41, 62],
  [4, 12, 17, 23, 29, 38, 41, 59],
  [9, 11, 20, 31, 32, 44, 51, 69],
  [11, 13, 15, 16, 34, 51, 60, 66],
  [1, 7, 13, 20, 25, 33, 42, 65],
  [5, 10, 15, 34, 48, 49, 57, 65],
  [10, 13, 16, 30, 39, 49, 57, 65],
  [5, 11, 12, 25, 45, 48, 63, 71],
  [13, 14, 19, 24, 31, 43, 64, 67],
  [3, 8, 9, 22, 37, 41, 58, 65],
  [3, 14, 25, 28, 33, 59, 61, 63],
  [9, 12, 21, 23, 33, 50, 54, 58],
  [4, 7, 10, 41, 42, 43, 52, 68],
  [2, 7, 8, 31, 54, 56, 58, 69],
  [10, 20, 21, 22, 27, 46, 66, 69],
  [1, 12, 22, 44, 61, 67, 68, 69],
  [0, 4, 20, 35, 45, 50, 57, 59],
  [2, 20, 23, 25, 27, 36, 44, 68],
  [6, 16, 24, 26, 29, 42, 59, 68],
  [13, 18, 19, 20, 28, 31, 43, 66],
  [9, 17, 18, 21, 25, 46, 56, 70],
  [1, 12, 23, 30, 47, 48, 62, 71],
  [6, 17, 22, 28, 34, 46, 64, 67],
  [9, 14, 19, 29, 36, 44, 48, 62],
  [7, 8, 27, 31, 45, 54, 63, 70],
  [0, 18, 29, 32, 33, 40, 53, 66],
  [3, 7, 11, 16, 21, 32, 39, 71],
  [2, 5, 8, 24, 34, 43, 51, 52],
  [3, 30, 33, 49, 50, 55, 63, 70],
  [3, 15, 19, 33, 35, 42, 66, 67],
  [0, 2, 16, 32, 50, 51, 63, 72],
  [0, 29, 38, 44, 57, 59, 60, 61],
  [5, 14, 15, 16, 34, 53, 57, 60],
  [5, 6, 18, 26, 35, 45, 50, 64],
  [3, 22, 26, 39, 41, 49, 56, 59],
  [1, 14, 23, 27, 37, 39, 64, 69],
  [1, 4, 23, 46, 55, 62, 64, 69],
  [2, 7, 9, 26, 30, 53, 61, 71]], [-450, -446, -358]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet07_ok : packetCheck packet07 = true := by decide +kernel

def packet08 : Packet := ⟨6, [
  [68, 48, 45, 41, 34, 22, 17, 0],
  [68, 61, 54, 27, 23, 17, 2, 0],
  [72, 59, 48, 37, 36, 33, 30, 0],
  [61, 57, 55, 54, 53, 27, 12, 0],
  [67, 66, 44, 42, 26, 21, 12, 0],
  [57, 55, 53, 48, 42, 29, 5, 4],
  [64, 51, 38, 35, 33, 28, 19, 5],
  [70, 66, 62, 51, 35, 32, 23, 6],
  [64, 55, 46, 36, 20, 17, 9, 4],
  [72, 45, 44, 43, 36, 26, 14, 11],
  [71, 62, 60, 36, 18, 14, 2, 1],
  [66, 58, 50, 46, 44, 34, 31, 10],
  [68, 60, 55, 49, 43, 34, 31, 13],
  [63, 61, 52, 41, 40, 28, 21, 3],
  [61, 59, 57, 56, 38, 21, 12, 6],
  [71, 65, 59, 52, 47, 39, 30, 7],
  [67, 62, 57, 38, 24, 23, 15, 7],
  [62, 59, 56, 42, 33, 23, 15, 7],
  [67, 61, 60, 47, 27, 24, 9, 1],
  [59, 58, 53, 48, 41, 29, 8, 5],
  [69, 64, 63, 50, 35, 31, 14, 7],
  [69, 58, 47, 44, 39, 13, 11, 9],
  [63, 60, 51, 49, 39, 22, 18, 14],
  [68, 65, 62, 31, 30, 29, 20, 4],
  [70, 65, 64, 41, 18, 16, 14, 3],
  [62, 52, 51, 50, 45, 26, 6, 3],
  [71, 60, 50, 28, 11, 5, 4, 3],
  [72, 68, 52, 37, 27, 22, 15, 13],
  [70, 52, 49, 47, 45, 36, 28, 4],
  [66, 56, 48, 46, 43, 30, 13, 4],
  [59, 54, 53, 52, 44, 41, 29, 6],
  [63, 55, 54, 51, 47, 26, 16, 2],
  [71, 60, 49, 42, 25, 24, 10, 1],
  [66, 55, 50, 44, 38, 26, 8, 5],
  [63, 58, 53, 43, 36, 28, 24, 10],
  [65, 64, 45, 41, 27, 18, 9, 2],
  [72, 54, 43, 40, 39, 32, 19, 6],
  [69, 65, 61, 56, 51, 40, 33, 1],
  [70, 67, 64, 48, 38, 29, 21, 20],
  [69, 42, 39, 23, 22, 17, 9, 2],
  [69, 57, 53, 39, 37, 30, 6, 5],
  [72, 70, 56, 40, 22, 21, 9, 0],
  [72, 43, 34, 28, 15, 13, 12, 11],
  [67, 58, 57, 56, 38, 19, 15, 12],
  [67, 66, 54, 46, 37, 27, 22, 8],
  [69, 50, 46, 33, 31, 23, 16, 13],
  [71, 58, 49, 45, 35, 33, 8, 3],
  [71, 68, 49, 26, 17, 10, 8, 3],
  [70, 65, 63, 46, 42, 19, 11, 1]], [-218, -130, -126]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet08_ok : packetCheck packet08 = true := by decide +kernel

def packet09 : Packet := ⟨6, [
  [6, 11, 16, 28, 37, 40, 46, 69],
  [7, 32, 39, 45, 51, 53, 55, 71],
  [3, 24, 29, 42, 52, 55, 58, 64],
  [0, 15, 28, 29, 30, 41, 48, 67],
  [0, 15, 27, 41, 48, 52, 61, 70],
  [1, 4, 13, 29, 35, 46, 56, 66],
  [6, 18, 30, 31, 32, 49, 67, 70],
  [3, 20, 37, 41, 50, 57, 60, 62],
  [0, 36, 38, 39, 44, 58, 62, 72],
  [3, 28, 31, 44, 53, 57, 59, 61],
  [19, 21, 23, 30, 39, 61, 64, 67],
  [8, 13, 14, 26, 37, 61, 63, 65],
  [9, 16, 24, 40, 42, 44, 63, 64],
  [13, 15, 17, 28, 36, 57, 64, 71],
  [7, 9, 18, 25, 32, 52, 55, 72],
  [10, 18, 25, 32, 48, 52, 54, 71],
  [5, 13, 15, 34, 50, 55, 68, 72],
  [1, 4, 12, 14, 37, 52, 59, 68],
  [16, 18, 19, 20, 41, 54, 60, 67],
  [2, 23, 24, 27, 38, 53, 55, 72],
  [2, 26, 44, 47, 50, 54, 56, 58],
  [5, 11, 13, 33, 49, 54, 61, 65],
  [7, 33, 42, 45, 51, 57, 59, 67],
  [1, 19, 33, 40, 56, 59, 62, 68],
  [3, 26, 28, 37, 48, 53, 54, 69],
  [8, 13, 21, 34, 46, 50, 60, 66],
  [6, 27, 33, 46, 48, 51, 58, 65],
  [9, 11, 23, 30, 40, 43, 46, 69],
  [2, 31, 38, 45, 48, 51, 57, 69],
  [14, 19, 22, 35, 46, 56, 65, 66],
  [3, 34, 35, 42, 50, 56, 59, 62],
  [8, 36, 38, 43, 47, 50, 51, 64],
  [7, 18, 20, 22, 39, 45, 70, 71],
  [3, 4, 29, 31, 36, 40, 51, 69],
  [1, 23, 26, 35, 44, 63, 65, 70],
  [8, 14, 39, 44, 49, 59, 61, 68],
  [2, 6, 9, 16, 30, 62, 63, 68],
  [6, 28, 32, 34, 49, 57, 58, 67],
  [6, 21, 22, 24, 38, 47, 52, 72],
  [14, 20, 23, 26, 43, 62, 64, 66],
  [22, 24, 26, 27, 30, 36, 49, 72],
  [0, 5, 10, 41, 43, 55, 56, 71],
  [5, 15, 18, 25, 42, 47, 53, 69],
  [10, 17, 25, 36, 37, 38, 40, 70],
  [7, 16, 25, 41, 42, 43, 45, 66],
  [7, 23, 27, 39, 47, 49, 58, 71],
  [1, 5, 22, 35, 45, 60, 63, 68],
  [0, 11, 12, 24, 43, 47, 53, 63],
  [1, 10, 22, 25, 33, 60, 65, 70]], [-194, -154, -150]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet09_ok : packetCheck packet09 = true := by decide +kernel

def packet10 : Packet := ⟨6, [
  [66, 61, 56, 44, 35, 32, 26, 3],
  [65, 40, 33, 27, 21, 19, 17, 1],
  [69, 48, 43, 30, 20, 17, 14, 8],
  [72, 57, 44, 43, 42, 31, 24, 5],
  [72, 57, 45, 31, 24, 20, 11, 2],
  [71, 68, 59, 43, 37, 26, 16, 6],
  [66, 54, 42, 41, 40, 23, 5, 2],
  [69, 52, 35, 31, 22, 15, 12, 10],
  [72, 36, 34, 33, 28, 14, 10, 0],
  [69, 44, 41, 28, 19, 15, 13, 11],
  [53, 51, 49, 42, 33, 11, 8, 5],
  [64, 59, 58, 46, 35, 11, 9, 7],
  [63, 56, 48, 32, 30, 28, 9, 8],
  [59, 57, 55, 44, 36, 15, 8, 1],
  [65, 63, 54, 47, 40, 20, 17, 0],
  [62, 54, 47, 40, 24, 20, 18, 1],
  [67, 59, 57, 38, 22, 17, 4, 0],
  [71, 68, 60, 58, 35, 20, 13, 4],
  [56, 54, 53, 52, 31, 18, 12, 5],
  [70, 49, 48, 45, 34, 19, 17, 0],
  [70, 46, 28, 25, 22, 18, 16, 14],
  [67, 61, 59, 39, 23, 18, 11, 7],
  [65, 39, 30, 27, 21, 15, 13, 5],
  [71, 53, 39, 32, 16, 13, 10, 4],
  [69, 46, 44, 35, 24, 19, 18, 3],
  [64, 59, 51, 38, 26, 22, 12, 6],
  [66, 45, 39, 26, 24, 21, 14, 7],
  [63, 61, 49, 42, 32, 29, 26, 3],
  [70, 41, 34, 27, 24, 21, 15, 3],
  [58, 53, 50, 37, 26, 16, 7, 6],
  [69, 38, 37, 30, 22, 16, 13, 10],
  [64, 36, 34, 29, 25, 22, 21, 8],
  [65, 54, 52, 50, 33, 27, 2, 1],
  [69, 68, 43, 41, 36, 32, 21, 3],
  [71, 49, 46, 37, 28, 9, 7, 2],
  [64, 58, 33, 28, 23, 13, 11, 4],
  [70, 66, 63, 56, 42, 10, 9, 4],
  [66, 44, 40, 38, 23, 15, 14, 5],
  [66, 51, 50, 48, 34, 25, 20, 0],
  [58, 52, 49, 46, 29, 10, 8, 6],
  [50, 48, 46, 45, 42, 36, 23, 0],
  [72, 67, 62, 31, 29, 17, 16, 1],
  [67, 57, 54, 47, 30, 25, 19, 3],
  [62, 55, 47, 36, 35, 34, 32, 2],
  [65, 56, 47, 31, 30, 29, 27, 6],
  [65, 49, 45, 33, 25, 23, 14, 1],
  [71, 67, 50, 37, 27, 12, 9, 4],
  [72, 61, 60, 48, 29, 25, 19, 9],
  [71, 62, 50, 47, 39, 12, 7, 2]], [-426, -422, -382]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet10_ok : packetCheck packet10 = true := by decide +kernel

def packet11 : Packet := ⟨4, [
  [6, 9, 12, 18, 38, 43, 54, 67],
  [2, 12, 19, 22, 26, 55, 56, 57],
  [5, 17, 23, 24, 34, 49, 58, 63],
  [1, 30, 33, 34, 36, 38, 46, 59],
  [8, 25, 32, 37, 39, 66, 69, 70],
  [7, 11, 15, 20, 41, 56, 59, 62],
  [14, 15, 16, 18, 27, 39, 56, 62],
  [5, 10, 13, 15, 21, 30, 42, 66],
  [1, 7, 16, 50, 51, 52, 54, 72],
  [8, 12, 15, 22, 37, 64, 65, 66],
  [3, 17, 18, 36, 44, 49, 54, 65],
  [2, 31, 33, 35, 46, 54, 59, 60],
  [4, 9, 10, 14, 18, 25, 32, 72],
  [0, 8, 19, 24, 30, 53, 62, 71],
  [12, 13, 25, 42, 44, 63, 68, 72],
  [4, 11, 24, 41, 42, 60, 65, 69],
  [3, 17, 22, 29, 32, 47, 56, 65],
  [2, 3, 24, 32, 37, 40, 43, 71],
  [4, 17, 23, 27, 37, 42, 57, 64],
  [7, 10, 13, 19, 28, 45, 46, 53],
  [2, 19, 20, 33, 55, 60, 67, 70],
  [1, 3, 4, 11, 28, 46, 52, 58],
  [5, 14, 23, 34, 40, 41, 64, 68],
  [1, 16, 20, 26, 31, 51, 67, 69],
  [11, 29, 34, 39, 47, 55, 66, 67],
  [9, 22, 31, 38, 43, 45, 68, 71],
  [0, 13, 21, 26, 51, 52, 58, 61],
  [0, 6, 21, 36, 45, 50, 55, 72],
  [23, 26, 29, 51, 61, 69, 70, 71],
  [5, 6, 29, 44, 53, 57, 60, 62],
  [6, 10, 14, 31, 45, 52, 57, 59],
  [0, 25, 27, 30, 33, 47, 64, 68],
  [8, 16, 21, 27, 43, 53, 63, 70]], [-482, -310]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet11_ok : packetCheck packet11 = true := by decide +kernel

def packet12 : Packet := ⟨4, [
  [66, 63, 60, 54, 34, 29, 18, 5],
  [70, 60, 53, 50, 46, 17, 16, 15],
  [67, 55, 49, 48, 38, 23, 14, 9],
  [71, 42, 39, 38, 36, 34, 26, 13],
  [64, 47, 40, 35, 33, 6, 3, 2],
  [65, 61, 57, 52, 31, 16, 13, 10],
  [58, 57, 56, 54, 45, 33, 16, 10],
  [67, 62, 59, 57, 51, 42, 30, 6],
  [71, 65, 56, 22, 21, 20, 18, 0],
  [64, 60, 57, 50, 35, 8, 7, 6],
  [69, 55, 54, 36, 28, 23, 18, 7],
  [70, 41, 39, 37, 26, 18, 13, 12],
  [68, 63, 62, 58, 54, 47, 40, 0],
  [72, 64, 53, 48, 42, 19, 10, 1],
  [60, 59, 47, 30, 28, 9, 4, 0],
  [68, 61, 48, 31, 30, 12, 7, 3],
  [69, 55, 50, 43, 40, 25, 16, 7],
  [70, 69, 48, 40, 35, 32, 29, 1],
  [68, 55, 49, 45, 35, 30, 15, 8],
  [65, 62, 59, 53, 44, 27, 26, 19],
  [70, 53, 52, 39, 17, 12, 5, 2],
  [71, 69, 68, 61, 44, 26, 20, 14],
  [67, 58, 49, 38, 32, 31, 8, 4],
  [71, 56, 52, 46, 41, 21, 5, 3],
  [61, 43, 38, 33, 25, 17, 6, 5],
  [63, 50, 41, 34, 29, 27, 4, 1],
  [72, 59, 51, 46, 21, 20, 14, 11],
  [72, 66, 51, 36, 27, 22, 17, 0],
  [49, 46, 43, 21, 11, 3, 2, 1],
  [67, 66, 43, 28, 19, 15, 12, 10],
  [66, 62, 58, 41, 27, 20, 15, 13],
  [72, 47, 45, 42, 39, 25, 8, 4],
  [64, 56, 51, 45, 29, 19, 9, 2]], [-266, -94]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet12_ok : packetCheck packet12 = true := by decide +kernel

def packet13 : Packet := ⟨4, [
  [1, 24, 35, 47, 48, 52, 69, 72],
  [0, 21, 23, 25, 34, 42, 45, 71],
  [4, 8, 12, 37, 47, 54, 65, 70],
  [0, 15, 17, 19, 38, 44, 54, 72],
  [2, 14, 20, 26, 45, 50, 59, 61],
  [5, 19, 32, 34, 35, 40, 59, 63],
  [6, 7, 29, 36, 39, 49, 65, 70],
  [3, 26, 31, 35, 42, 49, 66, 67],
  [2, 9, 18, 29, 30, 33, 56, 58],
  [4, 6, 27, 32, 37, 47, 61, 62],
  [8, 21, 26, 30, 34, 44, 67, 69],
  [5, 22, 31, 46, 50, 57, 68, 69],
  [3, 8, 13, 23, 25, 42, 53, 66],
  [6, 25, 41, 45, 56, 57, 58, 67],
  [1, 13, 16, 36, 38, 47, 56, 63],
  [2, 9, 10, 13, 24, 33, 39, 72],
  [9, 10, 11, 22, 33, 39, 54, 57],
  [3, 12, 18, 20, 42, 61, 66, 71],
  [0, 22, 25, 36, 38, 40, 50, 69],
  [14, 16, 23, 27, 38, 60, 63, 68],
  [3, 10, 17, 28, 31, 40, 53, 59],
  [0, 14, 16, 20, 24, 32, 35, 64],
  [5, 11, 16, 19, 27, 29, 44, 64],
  [2, 8, 29, 50, 51, 53, 55, 65],
  [4, 7, 9, 10, 11, 18, 46, 70],
  [4, 14, 32, 39, 46, 60, 62, 68],
  [7, 13, 22, 43, 44, 51, 64, 68],
  [6, 7, 15, 36, 43, 48, 61, 71],
  [5, 15, 23, 24, 41, 43, 57, 72],
  [1, 15, 17, 45, 46, 51, 58, 70],
  [12, 27, 41, 54, 55, 59, 63, 71],
  [12, 19, 20, 21, 26, 30, 41, 62],
  [1, 11, 21, 48, 52, 55, 66, 67]], [-474, -326]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet13_ok : packetCheck packet13 = true := by decide +kernel

def packet14 : Packet := ⟨4, [
  [71, 48, 37, 25, 24, 20, 3, 0],
  [72, 51, 49, 47, 38, 30, 27, 1],
  [68, 64, 60, 35, 25, 18, 7, 2],
  [72, 57, 55, 53, 34, 28, 18, 0],
  [70, 58, 52, 46, 27, 22, 13, 11],
  [67, 53, 40, 38, 37, 32, 13, 9],
  [66, 65, 43, 36, 33, 23, 7, 2],
  [69, 46, 41, 37, 30, 23, 6, 5],
  [70, 63, 54, 43, 42, 39, 16, 14],
  [68, 66, 45, 40, 35, 25, 11, 10],
  [64, 51, 46, 42, 38, 28, 5, 3],
  [67, 50, 41, 26, 22, 15, 4, 3],
  [69, 64, 59, 49, 47, 30, 19, 6],
  [66, 47, 31, 27, 16, 15, 14, 5],
  [71, 59, 56, 36, 34, 25, 16, 9],
  [70, 63, 62, 59, 48, 39, 33, 0],
  [63, 62, 61, 50, 39, 33, 18, 15],
  [69, 60, 54, 52, 30, 11, 6, 1],
  [72, 50, 47, 36, 34, 32, 22, 3],
  [58, 56, 49, 45, 34, 12, 9, 4],
  [69, 62, 55, 44, 41, 32, 19, 13],
  [72, 58, 56, 52, 48, 40, 37, 8],
  [67, 61, 56, 53, 45, 43, 28, 8],
  [70, 64, 43, 22, 21, 19, 17, 7],
  [68, 65, 63, 62, 61, 54, 26, 2],
  [68, 58, 40, 33, 26, 12, 10, 4],
  [65, 59, 50, 29, 28, 21, 8, 4],
  [66, 65, 57, 36, 29, 24, 11, 1],
  [67, 57, 49, 48, 31, 29, 15, 0],
  [71, 57, 55, 27, 26, 21, 14, 2],
  [60, 45, 31, 18, 17, 13, 9, 1],
  [60, 53, 52, 51, 46, 42, 31, 10],
  [71, 61, 51, 24, 20, 17, 6, 5]], [-250, -102]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet14_ok : packetCheck packet14 = true := by decide +kernel

def packet15 : Packet := ⟨4, [
  [9, 11, 34, 38, 47, 57, 60, 65],
  [12, 15, 16, 29, 36, 43, 45, 71],
  [1, 8, 24, 29, 34, 48, 67, 68],
  [5, 7, 22, 36, 37, 40, 44, 67],
  [2, 7, 33, 41, 43, 49, 58, 70],
  [1, 20, 22, 39, 46, 56, 59, 72],
  [5, 8, 30, 36, 40, 52, 67, 72],
  [3, 4, 10, 15, 32, 49, 62, 64],
  [3, 33, 34, 39, 48, 61, 63, 65],
  [6, 7, 8, 32, 42, 49, 52, 56],
  [5, 12, 22, 23, 32, 41, 66, 71],
  [5, 14, 26, 31, 36, 38, 51, 71],
  [4, 24, 29, 35, 47, 65, 66, 69],
  [9, 22, 34, 35, 50, 61, 65, 69],
  [2, 27, 40, 44, 46, 53, 60, 61],
  [2, 15, 18, 23, 28, 38, 53, 70],
  [11, 31, 37, 39, 51, 58, 63, 67],
  [10, 13, 31, 37, 49, 59, 61, 66],
  [3, 14, 25, 47, 50, 59, 64, 68],
  [11, 18, 23, 25, 27, 38, 44, 72],
  [3, 9, 29, 42, 46, 55, 56, 70],
  [0, 17, 23, 43, 53, 54, 55, 63],
  [6, 15, 17, 32, 45, 48, 58, 68],
  [14, 17, 19, 25, 40, 57, 64, 71],
  [0, 8, 13, 28, 52, 54, 63, 64],
  [6, 18, 30, 39, 45, 58, 60, 62],
  [7, 11, 20, 31, 33, 51, 69, 70],
  [0, 33, 35, 37, 41, 51, 66, 69],
  [4, 27, 28, 42, 45, 52, 57, 62],
  [4, 10, 30, 43, 53, 54, 55, 57],
  [2, 10, 13, 18, 20, 41, 68, 72],
  [6, 16, 21, 26, 30, 46, 59, 62],
  [1, 12, 13, 25, 28, 50, 55, 60]], [-234, -110]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet15_ok : packetCheck packet15 = true := by decide +kernel

def packet16 : Packet := ⟨4, [
  [63, 61, 38, 34, 25, 15, 12, 7],
  [60, 57, 56, 43, 36, 29, 27, 1],
  [71, 64, 48, 43, 38, 24, 5, 4],
  [67, 65, 50, 36, 35, 32, 28, 5],
  [70, 65, 39, 31, 29, 23, 14, 2],
  [71, 52, 50, 33, 26, 16, 13, 0],
  [67, 64, 42, 36, 32, 20, 5, 0],
  [69, 68, 62, 57, 40, 23, 10, 8],
  [69, 39, 38, 33, 24, 11, 9, 7],
  [66, 65, 64, 40, 30, 23, 20, 16],
  [67, 60, 50, 49, 40, 31, 6, 1],
  [67, 58, 46, 41, 36, 34, 21, 1],
  [68, 48, 43, 37, 25, 7, 6, 3],
  [63, 50, 38, 37, 22, 11, 7, 3],
  [70, 45, 32, 28, 26, 19, 12, 11],
  [70, 57, 54, 49, 44, 34, 19, 2],
  [61, 41, 35, 33, 21, 14, 9, 5],
  [62, 59, 41, 35, 23, 13, 11, 6],
  [69, 58, 47, 25, 22, 13, 8, 4],
  [61, 54, 49, 47, 45, 34, 28, 0],
  [69, 63, 43, 30, 26, 17, 16, 2],
  [72, 55, 49, 29, 19, 18, 17, 9],
  [66, 57, 55, 40, 27, 24, 14, 4],
  [58, 55, 53, 47, 32, 15, 8, 1],
  [72, 64, 59, 44, 20, 18, 9, 8],
  [66, 54, 42, 33, 27, 14, 12, 10],
  [65, 61, 52, 41, 39, 21, 3, 2],
  [72, 39, 37, 35, 31, 21, 6, 3],
  [68, 45, 44, 30, 27, 20, 15, 10],
  [68, 62, 42, 29, 19, 18, 17, 15],
  [70, 62, 59, 54, 52, 31, 4, 0],
  [66, 56, 51, 46, 42, 26, 13, 10],
  [71, 60, 59, 47, 44, 22, 17, 12]], [-466, -342]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet16_ok : packetCheck packet16 = true := by decide +kernel

def packet17 : Packet := ⟨4, [
  [7, 17, 27, 29, 44, 48, 59, 72],
  [11, 19, 27, 31, 34, 52, 61, 70],
  [1, 32, 47, 49, 52, 59, 66, 70],
  [2, 29, 31, 36, 41, 51, 60, 71],
  [1, 6, 11, 27, 29, 42, 61, 67],
  [0, 18, 24, 25, 34, 55, 57, 68],
  [2, 8, 23, 28, 35, 48, 67, 71],
  [1, 14, 20, 24, 39, 53, 54, 65],
  [13, 16, 19, 25, 30, 34, 44, 66],
  [6, 7, 8, 32, 48, 56, 60, 65],
  [2, 4, 20, 36, 45, 53, 56, 68],
  [5, 15, 17, 18, 37, 51, 59, 65],
  [7, 11, 12, 39, 42, 45, 57, 66],
  [3, 10, 21, 33, 38, 54, 55, 63],
  [1, 25, 38, 43, 45, 48, 51, 52],
  [2, 20, 21, 22, 35, 47, 69, 72],
  [6, 9, 12, 31, 40, 47, 51, 71],
  [4, 7, 8, 17, 26, 44, 46, 71],
  [8, 10, 16, 20, 23, 24, 38, 62],
  [4, 13, 22, 26, 29, 40, 63, 64],
  [5, 35, 36, 37, 46, 52, 56, 59],
  [12, 13, 21, 28, 30, 35, 40, 67],
  [4, 10, 16, 23, 36, 46, 57, 62],
  [5, 9, 10, 37, 43, 45, 54, 69],
  [3, 14, 18, 33, 54, 56, 63, 70],
  [6, 18, 19, 32, 46, 57, 61, 66],
  [0, 34, 39, 41, 43, 47, 60, 72],
  [9, 12, 15, 21, 30, 53, 58, 60],
  [3, 14, 26, 27, 28, 42, 63, 70],
  [9, 13, 17, 19, 38, 55, 62, 67],
  [5, 15, 22, 23, 31, 55, 58, 61],
  [0, 16, 25, 32, 39, 40, 50, 69],
  [0, 3, 22, 28, 33, 43, 44, 64]], [-438, -370]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet17_ok : packetCheck packet17 = true := by decide +kernel

def packet18 : Packet := ⟨4, [
  [65, 55, 45, 43, 28, 24, 13, 0],
  [61, 53, 45, 41, 38, 20, 11, 2],
  [71, 40, 25, 23, 20, 13, 6, 2],
  [70, 43, 41, 36, 31, 21, 12, 1],
  [71, 66, 61, 45, 43, 30, 11, 5],
  [72, 54, 48, 47, 38, 17, 15, 4],
  [70, 64, 49, 44, 37, 24, 5, 1],
  [71, 58, 52, 48, 33, 19, 18, 7],
  [59, 56, 53, 47, 42, 38, 28, 6],
  [66, 65, 64, 40, 24, 16, 12, 7],
  [70, 68, 52, 36, 27, 19, 16, 4],
  [67, 57, 55, 54, 35, 21, 13, 7],
  [65, 61, 60, 33, 30, 27, 15, 6],
  [69, 62, 51, 39, 34, 18, 17, 9],
  [71, 47, 34, 29, 27, 24, 21, 20],
  [70, 52, 51, 50, 37, 25, 3, 0],
  [66, 63, 60, 41, 32, 25, 21, 1],
  [68, 65, 64, 55, 46, 28, 26, 1],
  [64, 62, 56, 52, 49, 48, 34, 10],
  [68, 59, 50, 46, 43, 32, 9, 8],
  [67, 37, 36, 35, 26, 20, 16, 13],
  [60, 59, 51, 44, 42, 37, 32, 5],
  [68, 62, 56, 49, 36, 26, 15, 10],
  [67, 63, 62, 35, 29, 27, 18, 3],
  [69, 58, 54, 39, 18, 16, 9, 2],
  [66, 54, 53, 40, 26, 15, 11, 6],
  [72, 38, 33, 31, 29, 25, 12, 0],
  [63, 60, 57, 51, 42, 19, 14, 12],
  [69, 58, 46, 45, 44, 30, 9, 2],
  [63, 59, 55, 53, 34, 17, 10, 5],
  [67, 57, 50, 49, 41, 17, 14, 11],
  [72, 56, 47, 40, 33, 32, 22, 3],
  [72, 69, 50, 44, 39, 29, 28, 8]], [-206, -138]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet18_ok : packetCheck packet18 = true := by decide +kernel

def packet19 : Packet := ⟨4, [
  [2, 19, 24, 25, 29, 48, 55, 63],
  [5, 19, 22, 25, 32, 33, 45, 71],
  [4, 6, 22, 28, 49, 52, 59, 69],
  [9, 11, 13, 26, 29, 35, 47, 59],
  [6, 17, 28, 41, 57, 61, 62, 65],
  [2, 12, 14, 16, 20, 29, 44, 72],
  [2, 13, 20, 24, 26, 39, 51, 65],
  [0, 24, 40, 43, 45, 53, 63, 70],
  [2, 23, 24, 46, 48, 51, 59, 66],
  [3, 9, 15, 33, 42, 52, 63, 68],
  [4, 18, 23, 34, 42, 57, 59, 66],
  [4, 5, 8, 11, 32, 41, 46, 60],
  [0, 16, 26, 51, 57, 58, 63, 65],
  [3, 6, 10, 29, 39, 40, 52, 64],
  [1, 11, 21, 41, 44, 48, 67, 69],
  [3, 17, 18, 25, 41, 47, 57, 67],
  [1, 7, 14, 17, 27, 45, 53, 67],
  [0, 1, 22, 27, 31, 54, 56, 70],
  [8, 9, 15, 22, 30, 35, 40, 72],
  [1, 17, 26, 30, 34, 52, 70, 71],
  [7, 23, 28, 42, 53, 61, 64, 68],
  [14, 16, 18, 28, 37, 43, 44, 72],
  [4, 7, 10, 39, 40, 48, 58, 71],
  [3, 33, 34, 39, 44, 51, 54, 68],
  [5, 10, 13, 21, 36, 56, 58, 60],
  [7, 12, 15, 25, 34, 36, 38, 69],
  [12, 16, 20, 31, 37, 46, 55, 58],
  [6, 14, 19, 20, 21, 31, 49, 71],
  [8, 10, 15, 23, 32, 35, 36, 62],
  [8, 19, 27, 31, 35, 56, 61, 62],
  [12, 13, 18, 27, 38, 42, 45, 72],
  [5, 9, 21, 30, 36, 37, 38, 67],
  [0, 37, 53, 62, 66, 68, 69, 70]], [-418, -386]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet19_ok : packetCheck packet19 = true := by decide +kernel

def packet20 : Packet := ⟨4, [
  [70, 53, 48, 47, 43, 24, 17, 9],
  [67, 53, 50, 47, 40, 39, 27, 1],
  [68, 66, 50, 44, 23, 20, 13, 3],
  [63, 61, 59, 46, 43, 37, 25, 13],
  [66, 55, 44, 31, 15, 11, 10, 7],
  [70, 60, 58, 56, 52, 43, 28, 0],
  [70, 59, 52, 48, 46, 33, 21, 7],
  [72, 48, 32, 29, 27, 19, 9, 2],
  [70, 49, 48, 26, 24, 21, 13, 6],
  [69, 63, 57, 39, 30, 20, 9, 4],
  [68, 54, 49, 38, 30, 15, 13, 6],
  [68, 67, 64, 61, 40, 31, 26, 12],
  [72, 56, 46, 21, 15, 14, 9, 7],
  [69, 66, 62, 43, 33, 32, 20, 8],
  [71, 61, 51, 31, 28, 24, 5, 3],
  [69, 55, 54, 47, 31, 25, 15, 5],
  [71, 65, 58, 55, 45, 27, 19, 5],
  [72, 71, 50, 45, 41, 18, 16, 2],
  [64, 63, 57, 50, 42, 37, 32, 0],
  [71, 55, 46, 42, 38, 20, 2, 1],
  [65, 49, 44, 30, 19, 11, 8, 4],
  [58, 56, 54, 44, 35, 29, 28, 0],
  [68, 65, 62, 33, 32, 24, 14, 1],
  [69, 39, 38, 33, 28, 21, 18, 4],
  [67, 62, 59, 51, 36, 16, 14, 12],
  [65, 60, 57, 47, 38, 36, 34, 3],
  [60, 56, 52, 41, 35, 26, 17, 14],
  [66, 58, 53, 52, 51, 41, 23, 1],
  [64, 62, 57, 49, 40, 37, 36, 10],
  [64, 53, 45, 41, 37, 16, 11, 10],
  [60, 59, 54, 45, 34, 30, 27, 0],
  [67, 63, 51, 42, 36, 35, 34, 5],
  [72, 35, 19, 10, 6, 4, 3, 2]], [-190, -158]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet20_ok : packetCheck packet20 = true := by decide +kernel

def packet21 : Packet := ⟨6, [
  [1, 6, 11, 13, 20, 21, 29, 66],
  [14, 22, 23, 28, 45, 61, 68, 72],
  [1, 13, 16, 19, 30, 52, 57, 62],
  [1, 2, 5, 7, 9, 16, 38, 61],
  [8, 39, 48, 55, 59, 60, 70, 72],
  [16, 23, 32, 38, 51, 53, 61, 71],
  [7, 13, 33, 54, 55, 56, 65, 68],
  [0, 5, 13, 41, 47, 53, 56, 65],
  [15, 18, 21, 35, 44, 57, 62, 70],
  [1, 7, 9, 20, 31, 45, 57, 72],
  [4, 7, 10, 16, 37, 50, 61, 66],
  [12, 35, 49, 56, 58, 60, 63, 64],
  [1, 4, 17, 24, 33, 39, 41, 65],
  [8, 37, 38, 45, 53, 62, 64, 68],
  [11, 12, 13, 34, 50, 53, 56, 66],
  [5, 11, 17, 22, 33, 51, 54, 58],
  [19, 23, 27, 46, 51, 52, 58, 69],
  [0, 14, 15, 17, 24, 33, 52, 72],
  [8, 37, 44, 45, 53, 64, 67, 69],
  [3, 7, 11, 18, 29, 31, 43, 55],
  [10, 11, 23, 44, 46, 51, 60, 69],
  [0, 21, 32, 41, 47, 54, 61, 64],
  [2, 28, 36, 37, 48, 54, 59, 72],
  [0, 6, 14, 22, 37, 44, 47, 57],
  [6, 9, 12, 19, 28, 46, 69, 70],
  [6, 27, 33, 46, 48, 51, 58, 65],
  [4, 10, 38, 45, 49, 57, 66, 69],
  [8, 17, 18, 31, 50, 55, 67, 70],
  [5, 11, 38, 43, 50, 54, 63, 71],
  [3, 14, 22, 25, 31, 48, 55, 71],
  [3, 5, 6, 15, 24, 32, 49, 72],
  [6, 21, 30, 36, 42, 54, 64, 65],
  [7, 26, 34, 47, 59, 60, 61, 63],
  [2, 3, 4, 14, 21, 25, 39, 64],
  [2, 17, 23, 30, 41, 58, 59, 60],
  [4, 13, 20, 28, 30, 36, 59, 63],
  [10, 27, 38, 44, 47, 49, 67, 68],
  [1, 10, 12, 36, 49, 55, 62, 63],
  [16, 17, 18, 34, 41, 51, 62, 65],
  [3, 4, 27, 31, 50, 52, 58, 69],
  [20, 21, 22, 28, 34, 46, 49, 71],
  [0, 9, 18, 35, 36, 40, 56, 63],
  [3, 24, 42, 45, 47, 48, 56, 70],
  [8, 29, 34, 37, 52, 66, 67, 68],
  [0, 18, 29, 59, 62, 66, 67, 68],
  [2, 5, 8, 26, 39, 43, 44, 52],
  [9, 10, 14, 19, 30, 48, 67, 70],
  [2, 12, 22, 24, 31, 46, 60, 71],
  [15, 25, 29, 34, 42, 43, 50, 71]], [-270, -86]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet21_ok : packetCheck packet21 = true := by decide +kernel

def packet22 : Packet := ⟨6, [
  [71, 66, 61, 59, 52, 51, 43, 6],
  [58, 50, 49, 44, 27, 11, 4, 0],
  [71, 59, 56, 53, 42, 20, 15, 10],
  [71, 70, 67, 65, 63, 56, 34, 11],
  [64, 33, 24, 17, 13, 12, 2, 0],
  [56, 49, 40, 34, 21, 19, 11, 1],
  [65, 59, 39, 18, 17, 16, 7, 4],
  [72, 67, 59, 31, 25, 19, 16, 7],
  [57, 54, 51, 37, 28, 15, 10, 2],
  [71, 65, 63, 52, 41, 27, 15, 0],
  [68, 65, 62, 56, 35, 22, 11, 6],
  [60, 37, 23, 16, 14, 12, 9, 8],
  [71, 68, 55, 48, 39, 33, 31, 7],
  [64, 35, 34, 27, 19, 10, 8, 4],
  [61, 60, 59, 38, 22, 19, 16, 6],
  [67, 61, 55, 50, 39, 21, 18, 14],
  [53, 49, 45, 26, 21, 20, 14, 3],
  [72, 58, 57, 55, 48, 39, 20, 0],
  [64, 35, 28, 27, 19, 8, 5, 3],
  [69, 65, 61, 54, 43, 41, 29, 17],
  [62, 61, 49, 28, 26, 21, 12, 3],
  [72, 51, 40, 31, 25, 18, 11, 8],
  [70, 44, 36, 35, 24, 18, 13, 0],
  [72, 66, 58, 50, 35, 28, 25, 15],
  [66, 63, 60, 53, 44, 26, 3, 2],
  [66, 45, 39, 26, 24, 21, 14, 7],
  [68, 62, 34, 27, 23, 15, 6, 3],
  [64, 55, 54, 41, 22, 17, 5, 2],
  [67, 61, 34, 29, 22, 18, 9, 1],
  [69, 58, 50, 47, 41, 24, 17, 1],
  [69, 67, 66, 57, 48, 40, 23, 0],
  [66, 51, 42, 36, 30, 18, 8, 7],
  [65, 46, 38, 25, 13, 12, 11, 9],
  [70, 69, 68, 58, 51, 47, 33, 8],
  [70, 55, 49, 42, 31, 14, 13, 12],
  [68, 59, 52, 44, 42, 36, 13, 9],
  [62, 45, 34, 28, 25, 23, 5, 4],
  [71, 62, 60, 36, 23, 17, 10, 9],
  [56, 55, 54, 38, 31, 21, 10, 7],
  [69, 68, 45, 41, 22, 20, 14, 3],
  [52, 51, 50, 44, 38, 26, 23, 1],
  [72, 63, 54, 37, 36, 32, 16, 9],
  [69, 48, 30, 27, 25, 24, 16, 2],
  [64, 43, 38, 35, 20, 6, 5, 4],
  [72, 54, 43, 13, 10, 6, 5, 4],
  [70, 67, 64, 46, 33, 29, 28, 20],
  [63, 62, 58, 53, 42, 24, 5, 2],
  [70, 60, 50, 48, 41, 26, 12, 1],
  [57, 47, 43, 38, 30, 29, 22, 1]], [-490, -306]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet22_ok : packetCheck packet22 = true := by decide +kernel

def packet23 : Packet := ⟨6, [
  [9, 25, 40, 46, 65, 67, 68, 69],
  [3, 12, 22, 32, 44, 55, 60, 66],
  [6, 21, 22, 24, 38, 47, 52, 72],
  [12, 13, 14, 37, 53, 63, 66, 71],
  [0, 4, 8, 27, 49, 54, 59, 61],
  [3, 13, 15, 34, 49, 56, 63, 67],
  [6, 7, 24, 35, 41, 46, 49, 68],
  [1, 10, 19, 26, 37, 51, 57, 63],
  [2, 15, 18, 23, 28, 38, 53, 70],
  [0, 17, 25, 32, 33, 60, 62, 66],
  [1, 6, 30, 37, 44, 45, 53, 71],
  [0, 22, 29, 31, 41, 44, 55, 69],
  [11, 19, 38, 42, 52, 54, 65, 70],
  [9, 10, 14, 17, 20, 40, 60, 69],
  [4, 11, 27, 28, 41, 45, 56, 71],
  [8, 16, 19, 28, 40, 61, 66, 71],
  [3, 16, 26, 29, 30, 34, 36, 69],
  [4, 13, 18, 22, 32, 33, 39, 60],
  [5, 21, 22, 26, 39, 48, 57, 72],
  [6, 8, 11, 15, 25, 43, 67, 68],
  [0, 15, 24, 26, 36, 37, 59, 65],
  [4, 10, 16, 23, 36, 46, 57, 62],
  [1, 17, 20, 33, 50, 56, 60, 68],
  [0, 1, 16, 28, 32, 56, 62, 64],
  [9, 10, 18, 26, 33, 43, 61, 65],
  [1, 30, 42, 46, 57, 59, 64, 72],
  [3, 20, 26, 35, 37, 39, 44, 66],
  [4, 11, 18, 32, 33, 43, 48, 53],
  [6, 19, 21, 23, 24, 31, 40, 71],
  [2, 7, 19, 27, 47, 56, 63, 70],
  [4, 12, 21, 39, 57, 58, 64, 70],
  [9, 16, 23, 45, 48, 50, 58, 66],
  [8, 14, 19, 38, 47, 55, 62, 63],
  [1, 7, 12, 13, 32, 51, 53, 69],
  [12, 13, 15, 17, 21, 27, 39, 61],
  [7, 12, 17, 25, 34, 43, 49, 64],
  [10, 11, 14, 24, 29, 41, 61, 68],
  [3, 9, 15, 31, 46, 48, 49, 50],
  [2, 11, 20, 38, 41, 45, 55, 65],
  [2, 16, 20, 29, 37, 39, 58, 59],
  [3, 5, 18, 33, 44, 49, 63, 69],
  [5, 14, 18, 28, 31, 34, 67, 72],
  [5, 9, 25, 28, 35, 40, 45, 62],
  [0, 6, 7, 30, 35, 47, 57, 60],
  [8, 31, 41, 51, 54, 59, 70, 71],
  [5, 10, 13, 23, 36, 38, 58, 67],
  [7, 14, 20, 22, 42, 61, 64, 65],
  [2, 27, 36, 51, 52, 53, 58, 64],
  [2, 5, 8, 24, 35, 43, 44, 72]], [-486, -314]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet23_ok : packetCheck packet23 = true := by decide +kernel

def packet24 : Packet := ⟨6, [
  [63, 47, 32, 26, 7, 5, 4, 3],
  [69, 60, 50, 40, 28, 17, 12, 6],
  [66, 51, 50, 48, 34, 25, 20, 0],
  [60, 59, 58, 35, 19, 9, 6, 1],
  [72, 68, 64, 45, 23, 18, 13, 11],
  [69, 59, 57, 38, 23, 16, 9, 5],
  [66, 65, 48, 37, 31, 26, 23, 4],
  [71, 62, 53, 46, 35, 21, 15, 9],
  [70, 57, 54, 49, 44, 34, 19, 2],
  [72, 55, 47, 40, 39, 12, 10, 6],
  [71, 66, 42, 35, 28, 27, 19, 1],
  [72, 50, 43, 41, 31, 28, 17, 3],
  [61, 53, 34, 30, 20, 18, 7, 2],
  [63, 62, 58, 55, 52, 32, 12, 3],
  [68, 61, 45, 44, 31, 27, 16, 1],
  [64, 56, 53, 44, 32, 11, 6, 1],
  [69, 56, 46, 43, 42, 38, 36, 3],
  [68, 59, 54, 50, 40, 39, 33, 12],
  [67, 51, 50, 46, 33, 24, 15, 0],
  [66, 64, 61, 57, 47, 29, 5, 4],
  [72, 57, 48, 46, 36, 35, 13, 7],
  [68, 62, 56, 49, 36, 26, 15, 10],
  [71, 55, 52, 39, 22, 16, 12, 4],
  [72, 71, 56, 44, 40, 16, 10, 8],
  [63, 62, 54, 46, 39, 29, 11, 7],
  [71, 42, 30, 26, 15, 13, 8, 0],
  [69, 52, 46, 37, 35, 33, 28, 6],
  [68, 61, 54, 40, 39, 29, 24, 19],
  [66, 53, 51, 49, 48, 41, 32, 1],
  [70, 65, 53, 45, 25, 16, 9, 2],
  [68, 60, 51, 33, 15, 14, 8, 2],
  [63, 56, 49, 27, 24, 22, 14, 6],
  [64, 58, 53, 34, 25, 17, 10, 9],
  [71, 65, 60, 59, 40, 21, 19, 3],
  [60, 59, 57, 55, 51, 45, 33, 11],
  [65, 60, 55, 47, 38, 29, 23, 8],
  [62, 61, 58, 48, 43, 31, 11, 4],
  [69, 63, 57, 41, 26, 24, 23, 22],
  [70, 61, 52, 34, 31, 27, 17, 7],
  [70, 56, 52, 43, 35, 33, 14, 13],
  [69, 67, 54, 39, 28, 23, 9, 3],
  [67, 58, 54, 44, 41, 38, 5, 0],
  [67, 63, 47, 44, 37, 32, 27, 10],
  [72, 66, 65, 42, 37, 25, 15, 12],
  [64, 41, 31, 21, 18, 13, 2, 1],
  [67, 62, 59, 49, 36, 34, 14, 5],
  [65, 58, 52, 50, 30, 11, 8, 7],
  [70, 45, 36, 21, 20, 19, 14, 8],
  [70, 67, 64, 48, 37, 29, 28, 0]], [-262, -90]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet24_ok : packetCheck packet24 = true := by decide +kernel

def packet25 : Packet := ⟨6, [
  [1, 24, 33, 41, 47, 52, 71, 72],
  [5, 6, 14, 16, 32, 44, 50, 56],
  [8, 11, 29, 30, 31, 39, 45, 70],
  [0, 4, 10, 16, 23, 32, 52, 66],
  [3, 28, 39, 44, 47, 56, 62, 68],
  [4, 13, 20, 28, 30, 36, 59, 63],
  [9, 20, 28, 34, 58, 61, 70, 71],
  [5, 10, 27, 36, 42, 45, 48, 69],
  [3, 12, 19, 24, 46, 47, 48, 72],
  [2, 11, 17, 19, 32, 36, 52, 70],
  [6, 7, 12, 31, 41, 43, 56, 70],
  [8, 13, 18, 27, 30, 42, 57, 58],
  [4, 22, 23, 24, 29, 35, 63, 66],
  [4, 28, 40, 49, 51, 52, 53, 58],
  [5, 13, 14, 15, 17, 21, 36, 69],
  [9, 11, 18, 27, 42, 43, 57, 62],
  [8, 11, 14, 40, 51, 65, 66, 67],
  [9, 15, 18, 20, 21, 22, 38, 61],
  [0, 4, 15, 30, 37, 39, 59, 60],
  [0, 1, 10, 23, 35, 46, 62, 66],
  [6, 13, 20, 21, 38, 50, 54, 63],
  [19, 28, 31, 34, 49, 69, 70, 71],
  [3, 4, 16, 29, 33, 37, 57, 68],
  [0, 10, 12, 29, 50, 51, 59, 64],
  [5, 10, 25, 36, 49, 50, 59, 62],
  [5, 12, 19, 32, 43, 52, 54, 62],
  [0, 34, 39, 41, 43, 47, 60, 72],
  [9, 10, 17, 20, 24, 39, 48, 72],
  [2, 13, 22, 31, 37, 44, 60, 72],
  [7, 8, 9, 15, 33, 56, 59, 71],
  [12, 13, 16, 20, 39, 53, 65, 67],
  [17, 18, 26, 35, 42, 53, 58, 72],
  [6, 19, 25, 32, 43, 55, 67, 70],
  [2, 5, 7, 16, 38, 57, 61, 65],
  [17, 33, 37, 44, 49, 54, 68, 71],
  [0, 14, 29, 30, 31, 58, 64, 68],
  [1, 8, 24, 29, 34, 48, 67, 68],
  [3, 15, 26, 27, 28, 46, 49, 64],
  [6, 12, 17, 31, 45, 46, 61, 63],
  [2, 11, 32, 35, 38, 51, 53, 55],
  [2, 11, 14, 26, 43, 47, 51, 53],
  [1, 27, 33, 52, 53, 54, 56, 65],
  [1, 24, 36, 37, 50, 55, 58, 61],
  [3, 18, 22, 41, 48, 59, 64, 69],
  [7, 16, 22, 45, 47, 49, 67, 68],
  [1, 3, 8, 30, 42, 45, 54, 63],
  [2, 15, 23, 26, 33, 40, 67, 69],
  [7, 14, 21, 45, 48, 56, 64, 69],
  [7, 21, 26, 35, 41, 42, 63, 66]], [-478, -318]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet25_ok : packetCheck packet25 = true := by decide +kernel

def packet26 : Packet := ⟨6, [
  [71, 48, 39, 31, 25, 20, 1, 0],
  [67, 66, 58, 56, 40, 28, 22, 16],
  [64, 61, 43, 42, 41, 33, 27, 2],
  [72, 68, 62, 56, 49, 40, 20, 6],
  [69, 44, 33, 28, 25, 16, 10, 4],
  [68, 59, 52, 44, 42, 36, 13, 9],
  [63, 52, 44, 38, 14, 11, 2, 1],
  [67, 62, 45, 36, 30, 27, 24, 3],
  [69, 60, 53, 48, 26, 25, 24, 0],
  [70, 61, 55, 53, 40, 36, 20, 2],
  [66, 65, 60, 41, 31, 29, 16, 2],
  [64, 59, 54, 45, 42, 30, 15, 14],
  [68, 50, 49, 48, 43, 37, 9, 6],
  [68, 44, 32, 23, 21, 20, 19, 14],
  [67, 59, 58, 57, 55, 51, 36, 3],
  [63, 61, 54, 45, 30, 29, 15, 10],
  [64, 61, 58, 32, 21, 7, 6, 5],
  [63, 57, 54, 52, 51, 50, 34, 11],
  [72, 68, 57, 42, 35, 33, 13, 12],
  [72, 71, 62, 49, 37, 26, 10, 6],
  [66, 59, 52, 51, 34, 22, 18, 9],
  [53, 44, 41, 38, 23, 3, 2, 1],
  [69, 68, 56, 43, 39, 35, 15, 4],
  [72, 62, 60, 43, 22, 21, 13, 8],
  [67, 62, 47, 36, 23, 22, 13, 10],
  [67, 60, 53, 40, 29, 20, 18, 10],
  [72, 38, 33, 31, 29, 25, 12, 0],
  [63, 62, 55, 52, 48, 33, 24, 0],
  [70, 59, 50, 41, 35, 28, 12, 0],
  [65, 64, 63, 57, 39, 16, 13, 1],
  [60, 59, 56, 52, 33, 19, 7, 5],
  [55, 54, 46, 37, 30, 19, 14, 0],
  [66, 53, 47, 40, 29, 17, 5, 2],
  [70, 67, 65, 56, 34, 15, 11, 7],
  [55, 39, 35, 28, 23, 18, 4, 1],
  [72, 58, 43, 42, 41, 14, 8, 4],
  [71, 64, 48, 43, 38, 24, 5, 4],
  [69, 57, 46, 45, 44, 26, 23, 8],
  [66, 60, 55, 41, 27, 26, 11, 9],
  [70, 61, 40, 37, 34, 21, 19, 17],
  [70, 61, 58, 46, 29, 25, 21, 19],
  [71, 45, 39, 20, 19, 18, 16, 7],
  [71, 48, 36, 35, 22, 17, 14, 11],
  [69, 54, 50, 31, 24, 13, 8, 3],
  [65, 56, 50, 27, 25, 23, 5, 4],
  [71, 69, 64, 42, 30, 27, 18, 9],
  [70, 57, 49, 46, 39, 32, 5, 3],
  [65, 58, 51, 27, 24, 16, 8, 3],
  [65, 51, 46, 37, 31, 30, 9, 6]], [-258, -98]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet26_ok : packetCheck packet26 = true := by decide +kernel

def packet27 : Packet := ⟨6, [
  [10, 23, 38, 52, 55, 59, 64, 66],
  [0, 4, 9, 11, 31, 44, 45, 57],
  [5, 13, 22, 39, 41, 52, 64, 65],
  [5, 10, 11, 14, 17, 24, 43, 67],
  [12, 15, 21, 27, 44, 63, 67, 68],
  [5, 14, 23, 24, 34, 46, 51, 68],
  [6, 19, 26, 32, 38, 43, 54, 70],
  [3, 4, 7, 33, 38, 47, 62, 69],
  [6, 14, 15, 24, 35, 48, 55, 62],
  [3, 14, 20, 25, 30, 33, 59, 63],
  [3, 16, 18, 20, 45, 46, 51, 72],
  [8, 13, 18, 28, 30, 48, 52, 61],
  [0, 21, 32, 36, 56, 58, 65, 72],
  [12, 14, 17, 22, 43, 55, 61, 72],
  [8, 17, 20, 26, 28, 32, 36, 64],
  [7, 18, 29, 31, 37, 44, 45, 70],
  [2, 21, 35, 46, 55, 56, 68, 71],
  [8, 10, 12, 16, 22, 37, 60, 61],
  [8, 13, 25, 34, 37, 40, 56, 72],
  [3, 6, 9, 38, 40, 49, 58, 65],
  [2, 6, 19, 25, 27, 36, 39, 68],
  [1, 24, 27, 42, 48, 58, 69, 70],
  [1, 22, 28, 41, 54, 55, 56, 71],
  [0, 17, 31, 33, 41, 62, 65, 66],
  [2, 7, 16, 22, 30, 33, 51, 58],
  [3, 17, 22, 29, 32, 47, 56, 65],
  [2, 15, 28, 45, 47, 52, 59, 62],
  [0, 5, 19, 23, 33, 46, 54, 57],
  [2, 15, 16, 20, 25, 32, 35, 67],
  [8, 9, 13, 16, 19, 28, 37, 66],
  [12, 15, 21, 27, 42, 64, 66, 71],
  [1, 9, 13, 16, 17, 23, 37, 72],
  [1, 5, 9, 31, 34, 49, 61, 63],
  [4, 7, 10, 28, 49, 51, 53, 63],
  [7, 18, 21, 29, 37, 44, 61, 70],
  [6, 15, 25, 26, 44, 46, 51, 67],
  [4, 21, 31, 38, 43, 45, 58, 59],
  [3, 25, 26, 42, 47, 49, 59, 68],
  [1, 24, 27, 30, 48, 58, 69, 70],
  [0, 11, 31, 36, 41, 54, 62, 71],
  [7, 19, 36, 49, 60, 65, 67, 69],
  [1, 12, 23, 33, 45, 49, 52, 54],
  [4, 11, 18, 20, 29, 41, 47, 60],
  [5, 11, 32, 44, 48, 53, 56, 64],
  [8, 9, 14, 20, 40, 53, 62, 71],
  [4, 12, 23, 42, 46, 66, 69, 71],
  [2, 27, 35, 50, 64, 66, 68, 69],
  [0, 19, 29, 40, 43, 52, 61, 67],
  [6, 10, 24, 38, 43, 48, 70, 72]], [-470, -330]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet27_ok : packetCheck packet27 = true := by decide +kernel

def packet28 : Packet := ⟨6, [
  [62, 49, 34, 20, 17, 13, 8, 6],
  [72, 68, 63, 61, 41, 28, 27, 15],
  [67, 59, 50, 33, 31, 20, 8, 7],
  [67, 62, 61, 58, 55, 48, 29, 5],
  [60, 57, 51, 45, 28, 9, 5, 4],
  [67, 58, 49, 48, 38, 26, 21, 4],
  [66, 53, 46, 40, 34, 29, 18, 2],
  [69, 68, 65, 39, 34, 25, 10, 3],
  [66, 58, 57, 48, 37, 24, 17, 10],
  [69, 58, 52, 47, 42, 39, 13, 9],
  [69, 56, 54, 52, 27, 26, 21, 0],
  [64, 59, 54, 44, 42, 24, 20, 11],
  [72, 51, 40, 36, 16, 14, 7, 0],
  [60, 58, 55, 50, 29, 17, 11, 0],
  [64, 55, 52, 46, 44, 40, 36, 8],
  [65, 54, 43, 41, 35, 28, 27, 2],
  [70, 51, 37, 26, 17, 16, 4, 1],
  [64, 62, 60, 56, 50, 35, 12, 11],
  [64, 59, 47, 38, 35, 32, 16, 0],
  [69, 66, 63, 34, 32, 23, 14, 7],
  [70, 66, 53, 47, 45, 36, 33, 4],
  [71, 48, 45, 30, 24, 14, 3, 2],
  [71, 50, 44, 31, 18, 17, 16, 1],
  [72, 55, 41, 39, 31, 10, 7, 6],
  [70, 65, 56, 50, 42, 39, 21, 14],
  [69, 55, 50, 43, 40, 25, 16, 7],
  [70, 57, 44, 27, 25, 20, 13, 10],
  [72, 67, 53, 49, 39, 26, 18, 15],
  [70, 57, 56, 52, 47, 40, 37, 5],
  [64, 63, 59, 56, 53, 44, 35, 6],
  [60, 57, 51, 45, 30, 8, 6, 1],
  [71, 63, 59, 56, 55, 49, 35, 0],
  [71, 67, 63, 41, 38, 23, 11, 9],
  [68, 65, 62, 44, 23, 21, 19, 9],
  [65, 54, 51, 43, 35, 28, 11, 2],
  [66, 57, 47, 46, 28, 26, 21, 5],
  [68, 51, 41, 34, 29, 27, 14, 13],
  [69, 47, 46, 30, 25, 23, 13, 4],
  [71, 48, 45, 42, 24, 14, 3, 2],
  [72, 61, 41, 36, 31, 18, 10, 1],
  [65, 53, 36, 23, 12, 7, 5, 3],
  [71, 60, 49, 39, 27, 23, 20, 18],
  [68, 61, 54, 52, 43, 31, 25, 12],
  [67, 61, 40, 28, 24, 19, 16, 8],
  [64, 63, 58, 52, 32, 19, 10, 1],
  [68, 60, 49, 30, 26, 6, 3, 1],
  [70, 45, 37, 22, 8, 6, 4, 3],
  [72, 53, 43, 32, 29, 20, 11, 5],
  [66, 62, 48, 34, 29, 24, 2, 0]], [-246, -106]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet28_ok : packetCheck packet28 = true := by decide +kernel

def packet29 : Packet := ⟨6, [
  [9, 18, 20, 23, 38, 55, 56, 63],
  [9, 11, 12, 13, 25, 31, 38, 64],
  [0, 11, 22, 25, 39, 57, 62, 67],
  [4, 8, 12, 25, 37, 39, 42, 70],
  [6, 13, 17, 30, 35, 36, 51, 66],
  [4, 32, 35, 51, 58, 65, 66, 67],
  [3, 14, 15, 25, 35, 48, 63, 67],
  [6, 8, 10, 27, 45, 51, 58, 63],
  [1, 21, 26, 31, 34, 41, 57, 68],
  [6, 10, 14, 20, 33, 49, 50, 61],
  [2, 7, 14, 16, 18, 42, 62, 68],
  [2, 4, 19, 23, 24, 42, 55, 65],
  [7, 13, 23, 26, 34, 45, 60, 67],
  [6, 15, 20, 24, 31, 42, 59, 69],
  [7, 8, 23, 25, 28, 39, 47, 71],
  [2, 12, 17, 19, 26, 44, 50, 71],
  [6, 21, 27, 33, 35, 60, 70, 71],
  [8, 20, 30, 31, 32, 37, 64, 67],
  [1, 33, 34, 35, 52, 56, 60, 69],
  [0, 16, 18, 19, 33, 40, 47, 60],
  [9, 19, 24, 29, 47, 49, 60, 66],
  [10, 11, 16, 19, 22, 29, 39, 62],
  [13, 14, 15, 17, 27, 46, 66, 72],
  [2, 17, 18, 34, 40, 45, 63, 65],
  [1, 5, 15, 21, 30, 33, 45, 66],
  [3, 19, 24, 28, 32, 35, 61, 71],
  [10, 11, 12, 21, 32, 48, 52, 55],
  [3, 11, 16, 25, 40, 43, 47, 68],
  [6, 14, 20, 22, 29, 33, 38, 68],
  [5, 20, 30, 41, 63, 69, 70, 71],
  [3, 28, 32, 48, 56, 61, 64, 71],
  [4, 5, 30, 37, 39, 41, 54, 70],
  [1, 16, 22, 31, 40, 56, 58, 69],
  [0, 9, 26, 29, 36, 51, 64, 72],
  [0, 12, 24, 37, 43, 48, 59, 62],
  [1, 14, 24, 47, 50, 61, 67, 72],
  [5, 10, 15, 34, 48, 49, 57, 65],
  [0, 9, 18, 36, 41, 42, 43, 64],
  [4, 5, 8, 30, 44, 53, 55, 62],
  [0, 10, 26, 32, 45, 52, 57, 59],
  [2, 11, 28, 40, 43, 45, 50, 63],
  [3, 9, 16, 31, 34, 51, 52, 53],
  [4, 29, 37, 47, 54, 61, 66, 70],
  [3, 7, 29, 38, 39, 40, 51, 68],
  [8, 13, 18, 22, 28, 43, 46, 64],
  [2, 15, 21, 26, 27, 28, 50, 72],
  [1, 27, 50, 59, 60, 61, 68, 72],
  [7, 12, 17, 23, 27, 42, 44, 72],
  [5, 7, 13, 21, 38, 57, 62, 69]], [-462, -346]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet29_ok : packetCheck packet29 = true := by decide +kernel

def packet30 : Packet := ⟨6, [
  [63, 54, 52, 49, 34, 17, 16, 9],
  [63, 61, 60, 59, 47, 41, 34, 8],
  [72, 61, 50, 47, 33, 15, 10, 5],
  [68, 64, 60, 47, 35, 33, 30, 2],
  [66, 59, 55, 42, 37, 36, 21, 6],
  [68, 40, 37, 21, 14, 7, 6, 5],
  [69, 58, 57, 47, 37, 24, 9, 5],
  [66, 64, 62, 45, 27, 21, 14, 9],
  [71, 51, 46, 41, 38, 31, 15, 4],
  [66, 62, 58, 52, 39, 23, 22, 11],
  [70, 65, 58, 56, 54, 30, 10, 4],
  [70, 68, 53, 49, 48, 30, 17, 7],
  [65, 59, 49, 46, 38, 27, 12, 5],
  [66, 57, 52, 48, 41, 30, 13, 3],
  [65, 64, 49, 47, 44, 33, 25, 1],
  [70, 60, 55, 53, 46, 28, 22, 1],
  [66, 51, 45, 39, 37, 12, 2, 1],
  [64, 52, 42, 41, 40, 35, 8, 5],
  [71, 39, 38, 37, 20, 16, 12, 3],
  [72, 56, 54, 53, 39, 32, 25, 12],
  [63, 53, 48, 43, 25, 23, 12, 6],
  [62, 61, 56, 53, 50, 43, 33, 10],
  [59, 58, 57, 55, 45, 26, 6, 0],
  [70, 55, 54, 38, 32, 27, 9, 7],
  [71, 67, 57, 51, 42, 39, 27, 6],
  [69, 53, 48, 44, 40, 37, 11, 1],
  [62, 61, 60, 51, 40, 24, 20, 17],
  [69, 61, 56, 47, 32, 29, 25, 4],
  [66, 58, 52, 50, 43, 39, 34, 4],
  [67, 52, 42, 31, 9, 3, 2, 1],
  [69, 44, 40, 24, 16, 11, 8, 1],
  [68, 67, 42, 35, 33, 31, 18, 2],
  [71, 56, 50, 41, 32, 16, 14, 3],
  [72, 63, 46, 43, 36, 21, 8, 0],
  [72, 60, 48, 35, 29, 24, 13, 10],
  [71, 58, 48, 25, 22, 11, 5, 0],
  [67, 62, 57, 38, 24, 23, 15, 7],
  [72, 63, 54, 36, 31, 30, 29, 8],
  [68, 67, 64, 42, 28, 19, 17, 10],
  [72, 62, 46, 40, 27, 20, 15, 13],
  [70, 61, 44, 32, 29, 27, 22, 9],
  [69, 63, 56, 41, 38, 21, 20, 19],
  [68, 43, 35, 25, 18, 11, 6, 2],
  [69, 65, 43, 34, 33, 32, 21, 4],
  [64, 59, 54, 50, 44, 29, 26, 8],
  [70, 57, 51, 46, 45, 44, 22, 0],
  [71, 45, 22, 13, 12, 11, 4, 0],
  [65, 60, 55, 49, 45, 30, 28, 0],
  [67, 65, 59, 51, 34, 15, 10, 3]], [-230, -114]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet30_ok : packetCheck packet30 = true := by decide +kernel

def packet31 : Packet := ⟨6, [
  [5, 6, 7, 31, 46, 49, 52, 61],
  [0, 27, 30, 47, 54, 66, 67, 68],
  [3, 14, 25, 35, 47, 49, 56, 63],
  [6, 17, 28, 30, 35, 40, 50, 65],
  [10, 12, 19, 26, 51, 66, 69, 72],
  [8, 14, 15, 16, 40, 43, 58, 72],
  [7, 10, 13, 19, 31, 32, 48, 68],
  [0, 3, 14, 20, 37, 41, 42, 71],
  [2, 22, 35, 36, 42, 57, 59, 68],
  [5, 6, 7, 32, 45, 49, 59, 68],
  [2, 18, 21, 24, 32, 58, 59, 68],
  [10, 12, 13, 14, 26, 40, 48, 69],
  [10, 11, 12, 18, 36, 51, 61, 64],
  [1, 7, 14, 33, 50, 53, 61, 62],
  [1, 13, 25, 30, 39, 40, 48, 67],
  [1, 16, 26, 31, 36, 50, 59, 62],
  [3, 5, 26, 29, 32, 47, 57, 64],
  [4, 23, 38, 39, 46, 49, 53, 59],
  [0, 23, 35, 44, 46, 48, 52, 53],
  [8, 11, 13, 18, 25, 40, 56, 67],
  [10, 19, 22, 23, 27, 34, 49, 71],
  [12, 14, 20, 33, 47, 54, 61, 64],
  [16, 20, 22, 23, 24, 45, 57, 70],
  [0, 4, 9, 29, 51, 62, 69, 70],
  [3, 12, 21, 24, 27, 50, 54, 55],
  [8, 19, 31, 54, 57, 59, 60, 61],
  [1, 15, 29, 30, 42, 51, 54, 72],
  [8, 19, 25, 28, 37, 55, 60, 65],
  [4, 10, 17, 21, 38, 53, 58, 72],
  [0, 15, 18, 29, 36, 43, 60, 66],
  [13, 16, 20, 24, 25, 44, 61, 71],
  [1, 11, 21, 35, 41, 44, 46, 71],
  [0, 16, 21, 24, 32, 42, 43, 65],
  [4, 5, 6, 34, 44, 48, 55, 62],
  [4, 37, 40, 51, 60, 67, 68, 69],
  [2, 9, 33, 38, 50, 63, 64, 67],
  [3, 6, 9, 15, 36, 49, 60, 65],
  [3, 15, 16, 27, 44, 52, 54, 60],
  [2, 5, 22, 33, 39, 62, 63, 64],
  [4, 27, 45, 47, 58, 63, 71, 72],
  [1, 11, 20, 21, 34, 50, 55, 57],
  [7, 9, 13, 17, 28, 37, 55, 67],
  [6, 9, 24, 28, 42, 53, 58, 63],
  [9, 18, 19, 22, 25, 42, 47, 69],
  [5, 26, 28, 33, 38, 39, 52, 71],
  [7, 12, 17, 23, 27, 31, 39, 66],
  [2, 30, 33, 44, 45, 57, 64, 70],
  [2, 11, 15, 20, 26, 53, 69, 70],
  [8, 18, 23, 28, 29, 37, 45, 72]], [-458, -350]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet31_ok : packetCheck packet31 = true := by decide +kernel

def packet32 : Packet := ⟨6, [
  [67, 66, 65, 41, 26, 23, 20, 11],
  [72, 45, 42, 25, 18, 6, 5, 4],
  [69, 58, 47, 37, 25, 23, 16, 9],
  [66, 55, 44, 42, 37, 32, 22, 7],
  [62, 60, 53, 46, 21, 6, 3, 0],
  [64, 58, 57, 56, 32, 29, 14, 0],
  [65, 62, 59, 53, 41, 40, 24, 4],
  [72, 69, 58, 52, 35, 31, 30, 1],
  [70, 50, 37, 36, 30, 15, 13, 4],
  [67, 66, 65, 40, 27, 23, 13, 4],
  [70, 54, 51, 48, 40, 14, 13, 4],
  [62, 60, 59, 58, 46, 32, 24, 3],
  [62, 61, 60, 54, 36, 21, 11, 8],
  [71, 65, 58, 39, 22, 19, 11, 10],
  [71, 59, 47, 42, 33, 32, 24, 5],
  [71, 56, 46, 41, 36, 22, 13, 10],
  [69, 67, 46, 43, 40, 25, 15, 8],
  [68, 49, 34, 33, 26, 23, 19, 13],
  [72, 49, 37, 28, 26, 24, 20, 19],
  [64, 61, 59, 54, 47, 32, 16, 5],
  [62, 53, 50, 49, 45, 38, 23, 1],
  [60, 58, 52, 39, 25, 18, 11, 8],
  [56, 52, 50, 49, 48, 27, 15, 2],
  [72, 68, 63, 43, 21, 10, 3, 2],
  [69, 60, 51, 48, 45, 22, 18, 17],
  [64, 53, 41, 18, 15, 13, 12, 11],
  [71, 57, 43, 42, 30, 21, 18, 0],
  [64, 53, 47, 44, 35, 17, 12, 7],
  [68, 62, 55, 51, 34, 19, 14, 0],
  [72, 57, 54, 43, 36, 29, 12, 6],
  [59, 56, 52, 48, 47, 28, 11, 1],
  [71, 61, 51, 37, 31, 28, 26, 1],
  [72, 56, 51, 48, 40, 30, 29, 7],
  [68, 67, 66, 38, 28, 24, 17, 10],
  [68, 35, 32, 21, 12, 5, 4, 3],
  [70, 63, 39, 34, 22, 9, 8, 5],
  [69, 66, 63, 57, 36, 23, 12, 7],
  [69, 57, 56, 45, 28, 20, 18, 12],
  [70, 67, 50, 39, 33, 10, 9, 8],
  [68, 45, 27, 25, 14, 9, 1, 0],
  [71, 61, 52, 51, 38, 22, 17, 15],
  [65, 63, 59, 55, 44, 35, 17, 5],
  [66, 63, 48, 44, 30, 19, 14, 9],
  [63, 54, 53, 50, 47, 30, 25, 3],
  [67, 46, 44, 39, 34, 33, 20, 1],
  [65, 60, 55, 49, 45, 41, 33, 6],
  [70, 42, 39, 28, 27, 15, 8, 2],
  [70, 61, 57, 52, 46, 19, 3, 2],
  [64, 54, 49, 44, 43, 35, 27, 0]], [-226, -118]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet32_ok : packetCheck packet32 = true := by decide +kernel

def packet33 : Packet := ⟨6, [
  [0, 34, 37, 39, 53, 61, 69, 70],
  [13, 14, 15, 35, 50, 57, 64, 68],
  [6, 13, 20, 24, 39, 47, 49, 70],
  [11, 22, 27, 29, 33, 39, 47, 72],
  [2, 9, 13, 36, 48, 51, 66, 68],
  [3, 4, 5, 35, 42, 47, 50, 65],
  [6, 8, 17, 24, 28, 41, 66, 67],
  [6, 8, 31, 51, 55, 58, 59, 67],
  [2, 4, 8, 12, 35, 54, 55, 67],
  [4, 17, 30, 32, 41, 53, 65, 72],
  [7, 13, 19, 38, 49, 60, 63, 70],
  [5, 10, 15, 22, 25, 38, 52, 66],
  [12, 15, 16, 18, 20, 41, 60, 72],
  [3, 10, 17, 19, 40, 46, 52, 64],
  [5, 9, 32, 50, 51, 53, 59, 70],
  [4, 5, 11, 32, 46, 54, 56, 59],
  [0, 7, 14, 28, 53, 62, 63, 64],
  [4, 16, 18, 32, 45, 55, 58, 63],
  [10, 11, 12, 24, 42, 59, 62, 69],
  [1, 11, 24, 36, 44, 61, 65, 68],
  [9, 26, 33, 40, 43, 52, 58, 71],
  [7, 16, 21, 23, 25, 43, 69, 70],
  [9, 14, 19, 20, 21, 28, 42, 71],
  [1, 4, 22, 26, 43, 54, 56, 69],
  [6, 14, 22, 26, 41, 43, 65, 68],
  [3, 16, 29, 30, 31, 55, 59, 64],
  [1, 15, 29, 42, 48, 50, 57, 67],
  [1, 12, 33, 36, 39, 45, 54, 61],
  [2, 12, 18, 30, 52, 57, 61, 65],
  [6, 7, 23, 27, 34, 47, 60, 62],
  [7, 10, 25, 35, 40, 45, 62, 71],
  [1, 11, 21, 28, 45, 50, 58, 69],
  [5, 8, 18, 31, 38, 40, 45, 72],
  [2, 6, 21, 29, 43, 45, 54, 65],
  [12, 16, 20, 21, 22, 28, 40, 66],
  [3, 18, 25, 32, 46, 48, 67, 71],
  [1, 10, 15, 16, 31, 38, 50, 61],
  [0, 3, 19, 26, 30, 35, 44, 66],
  [5, 18, 23, 32, 41, 42, 52, 72],
  [15, 17, 19, 23, 26, 29, 41, 67],
  [2, 8, 14, 37, 53, 55, 58, 63],
  [0, 22, 27, 40, 44, 48, 54, 64],
  [7, 17, 20, 27, 29, 34, 38, 71],
  [2, 21, 27, 33, 55, 56, 63, 71],
  [3, 8, 13, 23, 30, 52, 56, 60],
  [0, 17, 24, 34, 39, 44, 48, 57],
  [10, 13, 20, 35, 47, 49, 60, 66],
  [0, 11, 23, 30, 31, 46, 48, 62],
  [9, 24, 26, 27, 28, 38, 49, 72]], [-454, -354]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet33_ok : packetCheck packet33 = true := by decide +kernel

def packet34 : Packet := ⟨6, [
  [72, 38, 35, 33, 19, 11, 3, 2],
  [59, 58, 57, 37, 22, 15, 8, 4],
  [66, 59, 52, 48, 33, 25, 23, 2],
  [61, 50, 45, 43, 39, 33, 25, 0],
  [70, 63, 59, 36, 24, 21, 6, 4],
  [69, 68, 67, 37, 30, 25, 22, 7],
  [66, 64, 55, 48, 44, 31, 6, 5],
  [66, 64, 41, 21, 17, 14, 13, 5],
  [70, 68, 64, 60, 37, 18, 17, 5],
  [68, 55, 42, 40, 31, 19, 7, 0],
  [65, 59, 53, 34, 23, 12, 9, 2],
  [67, 62, 57, 50, 47, 34, 20, 6],
  [60, 57, 56, 54, 52, 31, 12, 0],
  [69, 62, 55, 53, 32, 26, 20, 8],
  [67, 63, 40, 22, 21, 19, 13, 2],
  [68, 67, 61, 40, 26, 18, 16, 13],
  [72, 65, 58, 44, 19, 10, 9, 8],
  [68, 56, 54, 40, 27, 17, 14, 9],
  [62, 61, 60, 48, 30, 13, 10, 3],
  [71, 61, 48, 36, 28, 11, 7, 4],
  [63, 46, 39, 32, 29, 20, 14, 1],
  [65, 56, 51, 49, 47, 29, 3, 2],
  [63, 58, 53, 52, 51, 44, 30, 1],
  [71, 68, 50, 46, 29, 18, 16, 3],
  [66, 58, 50, 46, 31, 29, 7, 4],
  [69, 56, 43, 42, 41, 17, 13, 8],
  [71, 57, 43, 30, 24, 22, 15, 5],
  [71, 60, 39, 36, 33, 27, 18, 11],
  [70, 60, 54, 42, 20, 15, 11, 7],
  [66, 65, 49, 45, 38, 25, 12, 10],
  [65, 62, 47, 37, 32, 27, 10, 1],
  [71, 61, 51, 44, 27, 22, 14, 3],
  [67, 64, 54, 41, 34, 32, 27, 0],
  [70, 66, 51, 43, 29, 27, 18, 7],
  [60, 56, 52, 51, 50, 44, 32, 6],
  [69, 54, 47, 40, 26, 24, 5, 1],
  [71, 62, 57, 56, 41, 34, 22, 11],
  [72, 69, 53, 46, 42, 37, 28, 6],
  [67, 54, 49, 40, 31, 30, 20, 0],
  [57, 55, 53, 49, 46, 43, 31, 5],
  [70, 64, 58, 35, 19, 17, 14, 9],
  [72, 50, 45, 32, 28, 24, 18, 8],
  [65, 55, 52, 45, 43, 38, 34, 1],
  [70, 51, 45, 39, 17, 16, 9, 1],
  [69, 64, 59, 49, 42, 20, 16, 12],
  [72, 55, 48, 38, 33, 28, 24, 15],
  [62, 59, 52, 37, 25, 23, 12, 6],
  [72, 61, 49, 42, 41, 26, 24, 10],
  [63, 48, 46, 45, 44, 34, 23, 0]], [-222, -122]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet34_ok : packetCheck packet34 = true := by decide +kernel

def packet35 : Packet := ⟨6, [
  [4, 6, 23, 24, 35, 40, 45, 66],
  [7, 13, 19, 30, 41, 44, 65, 69],
  [1, 18, 25, 41, 47, 49, 59, 69],
  [4, 8, 15, 36, 42, 48, 57, 60],
  [5, 6, 20, 30, 46, 66, 69, 72],
  [1, 5, 14, 23, 24, 50, 52, 67],
  [7, 10, 13, 33, 37, 56, 64, 69],
  [8, 13, 18, 19, 32, 46, 61, 68],
  [3, 19, 28, 35, 36, 37, 55, 58],
  [2, 9, 11, 29, 32, 54, 62, 70],
  [0, 2, 7, 38, 42, 46, 54, 66],
  [1, 21, 33, 49, 50, 51, 58, 65],
  [0, 14, 21, 24, 28, 53, 54, 66],
  [1, 16, 27, 28, 29, 31, 62, 68],
  [6, 9, 17, 18, 32, 51, 56, 61],
  [5, 14, 15, 16, 34, 53, 57, 60],
  [6, 13, 20, 23, 34, 46, 55, 68],
  [0, 12, 16, 29, 47, 53, 58, 61],
  [11, 16, 21, 25, 51, 54, 57, 72],
  [3, 23, 28, 33, 39, 43, 67, 70],
  [5, 9, 32, 50, 51, 53, 59, 70],
  [4, 10, 30, 33, 37, 38, 55, 72],
  [14, 15, 19, 24, 30, 32, 45, 71],
  [0, 7, 20, 25, 29, 30, 40, 71],
  [14, 15, 22, 34, 46, 52, 67, 70],
  [4, 14, 15, 16, 24, 42, 47, 71],
  [2, 29, 33, 37, 56, 62, 67, 72],
  [1, 18, 25, 27, 35, 41, 64, 69],
  [7, 8, 9, 31, 39, 56, 59, 72],
  [3, 21, 22, 33, 45, 54, 58, 62],
  [3, 12, 17, 27, 31, 37, 59, 71],
  [2, 13, 17, 32, 34, 40, 62, 63],
  [6, 11, 22, 36, 38, 45, 55, 65],
  [3, 9, 10, 22, 27, 44, 52, 66],
  [0, 39, 40, 41, 51, 55, 63, 70],
  [3, 10, 17, 28, 31, 40, 53, 59],
  [0, 27, 41, 47, 52, 57, 60, 67],
  [5, 10, 26, 36, 44, 61, 62, 68],
  [12, 22, 29, 35, 38, 41, 46, 70],
  [7, 9, 11, 36, 52, 53, 59, 68],
  [4, 11, 17, 18, 37, 54, 58, 63],
  [4, 23, 27, 35, 47, 56, 65, 71],
  [10, 21, 24, 25, 31, 38, 40, 66],
  [2, 13, 15, 19, 34, 55, 64, 65],
  [8, 12, 16, 35, 47, 52, 57, 63],
  [5, 8, 11, 17, 26, 56, 58, 63],
  [1, 8, 12, 21, 30, 61, 64, 67],
  [12, 25, 26, 38, 42, 57, 65, 72],
  [2, 6, 18, 26, 34, 49, 51, 64]], [-442, -362]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet35_ok : packetCheck packet35 = true := by decide +kernel

def packet36 : Packet := ⟨6, [
  [68, 66, 49, 48, 37, 32, 27, 6],
  [65, 59, 53, 42, 31, 28, 7, 3],
  [71, 54, 47, 31, 25, 23, 13, 3],
  [68, 64, 57, 36, 30, 24, 15, 12],
  [67, 66, 52, 42, 26, 6, 3, 0],
  [71, 67, 58, 49, 48, 22, 20, 5],
  [65, 62, 59, 39, 35, 16, 8, 3],
  [64, 59, 54, 53, 40, 26, 11, 4],
  [69, 53, 44, 37, 36, 35, 17, 14],
  [70, 63, 61, 43, 40, 18, 10, 2],
  [72, 70, 65, 34, 30, 26, 18, 6],
  [71, 51, 39, 23, 22, 21, 14, 7],
  [72, 58, 51, 48, 44, 19, 18, 6],
  [71, 56, 45, 44, 43, 41, 10, 4],
  [66, 63, 55, 54, 40, 21, 16, 11],
  [67, 58, 57, 56, 38, 19, 15, 12],
  [66, 59, 52, 49, 38, 26, 17, 4],
  [72, 60, 56, 43, 25, 19, 14, 11],
  [61, 56, 51, 47, 21, 18, 15, 0],
  [69, 49, 44, 39, 33, 29, 5, 2],
  [67, 63, 40, 22, 21, 19, 13, 2],
  [68, 62, 42, 39, 35, 34, 17, 0],
  [58, 57, 53, 48, 42, 40, 27, 1],
  [72, 65, 52, 47, 43, 42, 32, 1],
  [58, 57, 50, 38, 26, 20, 5, 2],
  [68, 58, 57, 56, 48, 30, 25, 1],
  [70, 43, 39, 35, 16, 10, 5, 0],
  [71, 54, 47, 45, 37, 31, 8, 3],
  [65, 64, 63, 41, 33, 16, 13, 0],
  [69, 51, 50, 39, 27, 18, 14, 10],
  [69, 60, 55, 45, 41, 35, 13, 1],
  [70, 59, 55, 40, 38, 32, 10, 9],
  [66, 61, 50, 36, 34, 27, 17, 7],
  [69, 63, 62, 50, 45, 28, 20, 6],
  [72, 33, 32, 31, 21, 17, 9, 2],
  [69, 62, 55, 44, 41, 32, 19, 13],
  [72, 45, 31, 25, 20, 15, 12, 5],
  [67, 62, 46, 36, 28, 11, 10, 4],
  [60, 50, 43, 37, 34, 31, 26, 2],
  [65, 63, 61, 36, 20, 19, 13, 4],
  [68, 61, 55, 54, 35, 18, 14, 9],
  [68, 49, 45, 37, 25, 16, 7, 1],
  [62, 51, 48, 47, 41, 34, 32, 6],
  [70, 59, 57, 53, 38, 17, 8, 7],
  [64, 60, 56, 37, 25, 20, 15, 9],
  [67, 64, 61, 55, 46, 16, 14, 9],
  [71, 64, 60, 51, 42, 11, 8, 5],
  [60, 47, 46, 34, 30, 15, 7, 0],
  [70, 66, 54, 46, 38, 23, 21, 8]], [-214, -134]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet36_ok : packetCheck packet36 = true := by decide +kernel

def packet37 : Packet := ⟨6, [
  [3, 16, 26, 33, 36, 40, 44, 69],
  [3, 17, 21, 34, 47, 53, 56, 59],
  [5, 11, 24, 42, 46, 57, 68, 71],
  [10, 14, 16, 18, 37, 40, 54, 68],
  [0, 4, 8, 17, 27, 29, 49, 71],
  [2, 17, 24, 41, 46, 51, 59, 67],
  [1, 9, 17, 23, 34, 45, 46, 58],
  [6, 9, 12, 24, 36, 55, 60, 65],
  [8, 13, 18, 28, 30, 48, 52, 61],
  [0, 2, 10, 21, 22, 28, 34, 68],
  [5, 9, 25, 28, 35, 40, 45, 62],
  [7, 14, 20, 31, 33, 42, 45, 70],
  [2, 12, 37, 43, 49, 51, 71, 72],
  [0, 24, 30, 40, 44, 48, 51, 56],
  [4, 23, 27, 31, 39, 42, 63, 72],
  [5, 14, 23, 37, 39, 41, 67, 68],
  [4, 18, 25, 32, 35, 59, 60, 65],
  [1, 8, 15, 29, 35, 48, 50, 52],
  [1, 5, 18, 35, 54, 56, 57, 64],
  [12, 16, 20, 31, 37, 46, 55, 58],
  [10, 14, 18, 33, 44, 56, 66, 72],
  [2, 10, 13, 18, 32, 61, 63, 70],
  [3, 6, 33, 40, 41, 52, 66, 72],
  [0, 6, 11, 35, 42, 44, 54, 64],
  [10, 14, 21, 27, 28, 33, 48, 69],
  [5, 13, 15, 25, 37, 46, 62, 67],
  [7, 11, 15, 34, 41, 57, 67, 69],
  [1, 12, 20, 36, 43, 46, 49, 66],
  [0, 26, 28, 30, 34, 49, 52, 70],
  [9, 11, 19, 29, 30, 47, 64, 70],
  [2, 17, 32, 36, 40, 60, 62, 65],
  [3, 15, 22, 24, 27, 32, 52, 70],
  [10, 15, 20, 35, 43, 50, 61, 67],
  [13, 16, 19, 25, 30, 34, 44, 66],
  [3, 6, 29, 37, 42, 48, 55, 62],
  [0, 6, 11, 12, 22, 41, 50, 59],
  [7, 8, 28, 30, 32, 49, 57, 64],
  [6, 7, 8, 31, 38, 43, 55, 71],
  [2, 15, 19, 36, 45, 51, 54, 57],
  [9, 16, 22, 23, 26, 43, 64, 69],
  [5, 9, 13, 38, 48, 54, 67, 70],
  [4, 7, 16, 25, 29, 54, 56, 71],
  [8, 14, 20, 21, 22, 24, 42, 72],
  [4, 21, 23, 38, 52, 62, 68, 72],
  [11, 17, 19, 22, 26, 27, 43, 69],
  [4, 19, 20, 32, 36, 60, 62, 68],
  [3, 12, 21, 25, 29, 39, 55, 71],
  [1, 7, 13, 23, 26, 31, 33, 65],
  [1, 27, 31, 38, 44, 53, 58, 61]], [-434, -374]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet37_ok : packetCheck packet37 = true := by decide +kernel

def packet38 : Packet := ⟨6, [
  [69, 56, 46, 39, 36, 32, 28, 3],
  [69, 55, 51, 38, 25, 19, 16, 13],
  [67, 61, 48, 30, 26, 15, 4, 1],
  [62, 58, 56, 54, 35, 32, 18, 4],
  [72, 68, 64, 55, 45, 43, 23, 1],
  [70, 55, 48, 31, 26, 21, 13, 5],
  [71, 63, 55, 49, 38, 27, 26, 14],
  [66, 63, 60, 48, 36, 17, 12, 7],
  [64, 59, 54, 44, 42, 24, 20, 11],
  [72, 70, 62, 51, 50, 44, 38, 4],
  [67, 63, 47, 44, 37, 32, 27, 10],
  [65, 58, 52, 41, 39, 30, 27, 2],
  [70, 60, 35, 29, 23, 21, 1, 0],
  [72, 48, 42, 32, 28, 24, 21, 16],
  [68, 49, 45, 41, 33, 30, 9, 0],
  [67, 58, 49, 35, 33, 31, 5, 4],
  [68, 54, 47, 40, 37, 13, 12, 7],
  [71, 64, 57, 43, 37, 24, 22, 20],
  [71, 67, 54, 37, 18, 16, 15, 8],
  [60, 56, 52, 41, 35, 26, 17, 14],
  [62, 58, 54, 39, 28, 16, 6, 0],
  [70, 62, 59, 54, 40, 11, 9, 2],
  [69, 66, 39, 32, 31, 20, 6, 0],
  [72, 66, 61, 37, 30, 28, 18, 8],
  [62, 58, 51, 45, 44, 39, 24, 3],
  [67, 59, 57, 47, 35, 26, 10, 5],
  [65, 61, 57, 38, 31, 15, 5, 3],
  [71, 60, 52, 36, 29, 26, 23, 6],
  [72, 46, 44, 42, 38, 23, 20, 2],
  [63, 61, 53, 43, 42, 25, 8, 2],
  [70, 55, 40, 36, 32, 12, 10, 7],
  [69, 57, 50, 48, 45, 40, 20, 2],
  [62, 57, 52, 37, 29, 22, 11, 5],
  [59, 56, 53, 47, 42, 38, 28, 6],
  [69, 66, 43, 35, 30, 24, 17, 10],
  [72, 66, 61, 60, 50, 31, 22, 13],
  [65, 64, 44, 42, 40, 23, 15, 8],
  [66, 65, 64, 41, 34, 29, 17, 1],
  [70, 57, 53, 36, 27, 21, 18, 15],
  [63, 56, 50, 49, 46, 29, 8, 3],
  [67, 63, 59, 34, 24, 18, 5, 2],
  [68, 65, 56, 47, 43, 18, 16, 1],
  [64, 58, 52, 51, 50, 48, 30, 0],
  [68, 51, 49, 34, 20, 10, 4, 0],
  [61, 55, 53, 50, 46, 45, 29, 3],
  [68, 53, 52, 40, 36, 12, 10, 4],
  [69, 60, 51, 47, 43, 33, 17, 1],
  [71, 65, 59, 49, 46, 41, 39, 7],
  [71, 45, 41, 34, 28, 19, 14, 11]], [-202, -142]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet38_ok : packetCheck packet38 = true := by decide +kernel

def packet39 : Packet := ⟨6, [
  [5, 16, 27, 45, 50, 51, 60, 64],
  [2, 8, 14, 16, 29, 50, 55, 66],
  [6, 7, 14, 27, 33, 39, 42, 71],
  [2, 12, 22, 26, 42, 47, 50, 58],
  [2, 8, 14, 26, 51, 53, 55, 58],
  [1, 15, 32, 41, 42, 48, 50, 69],
  [9, 18, 19, 20, 23, 26, 44, 69],
  [5, 12, 31, 39, 47, 51, 57, 63],
  [5, 24, 31, 45, 49, 51, 57, 67],
  [1, 15, 19, 23, 56, 62, 68, 69],
  [14, 16, 18, 31, 44, 50, 56, 70],
  [13, 14, 18, 20, 22, 31, 49, 72],
  [3, 19, 28, 35, 36, 37, 55, 58],
  [11, 12, 19, 21, 30, 35, 41, 68],
  [0, 35, 40, 42, 45, 51, 55, 70],
  [4, 17, 24, 30, 44, 56, 61, 71],
  [0, 8, 17, 34, 36, 52, 64, 68],
  [7, 32, 34, 47, 54, 60, 61, 64],
  [1, 13, 25, 40, 49, 58, 65, 72],
  [8, 11, 32, 51, 52, 53, 58, 65],
  [12, 13, 22, 25, 37, 48, 53, 71],
  [9, 10, 18, 26, 28, 30, 43, 67],
  [9, 10, 18, 20, 23, 30, 37, 65],
  [7, 11, 21, 22, 27, 33, 46, 70],
  [1, 15, 29, 38, 57, 60, 64, 68],
  [4, 19, 31, 34, 43, 54, 65, 67],
  [0, 11, 30, 32, 34, 49, 52, 57],
  [4, 10, 16, 36, 49, 57, 65, 68],
  [4, 11, 15, 21, 29, 34, 43, 71],
  [7, 16, 17, 38, 41, 44, 52, 60],
  [0, 13, 24, 33, 38, 40, 43, 66],
  [0, 5, 6, 16, 26, 29, 47, 69],
  [3, 7, 10, 22, 27, 28, 38, 69],
  [8, 9, 18, 27, 40, 45, 52, 72],
  [2, 28, 34, 41, 44, 53, 54, 55],
  [1, 23, 25, 38, 45, 53, 61, 64],
  [5, 6, 20, 31, 38, 56, 58, 60],
  [2, 6, 10, 35, 48, 59, 61, 62],
  [2, 3, 9, 32, 36, 54, 63, 71],
  [6, 8, 21, 22, 36, 44, 48, 66],
  [6, 7, 17, 28, 40, 43, 46, 63],
  [3, 11, 19, 21, 24, 35, 39, 72],
  [3, 4, 5, 30, 33, 41, 48, 63],
  [0, 3, 29, 48, 52, 54, 56, 67],
  [4, 9, 15, 25, 39, 41, 63, 64],
  [13, 14, 15, 23, 32, 35, 47, 71],
  [10, 20, 24, 25, 26, 28, 46, 72],
  [12, 21, 23, 24, 25, 29, 46, 69],
  [1, 20, 37, 46, 54, 61, 66, 67]], [-430, -378]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet39_ok : packetCheck packet39 = true := by decide +kernel

def packet40 : Packet := ⟨6, [
  [67, 56, 45, 27, 22, 21, 12, 8],
  [70, 64, 58, 56, 43, 22, 17, 6],
  [66, 65, 58, 45, 39, 33, 30, 1],
  [70, 60, 50, 46, 30, 25, 22, 14],
  [70, 64, 58, 46, 21, 19, 17, 14],
  [71, 57, 40, 31, 30, 24, 22, 3],
  [63, 54, 53, 52, 49, 46, 28, 3],
  [67, 60, 41, 33, 25, 21, 15, 9],
  [67, 48, 41, 27, 23, 21, 15, 5],
  [71, 57, 53, 49, 16, 10, 4, 3],
  [58, 56, 54, 41, 28, 22, 16, 2],
  [59, 58, 54, 52, 50, 41, 23, 0],
  [69, 53, 44, 37, 36, 35, 17, 14],
  [61, 60, 53, 51, 42, 37, 31, 4],
  [72, 37, 32, 30, 27, 21, 17, 2],
  [68, 55, 48, 42, 28, 16, 11, 1],
  [72, 64, 55, 38, 36, 20, 8, 4],
  [65, 40, 38, 25, 18, 12, 11, 8],
  [71, 59, 47, 32, 23, 14, 7, 0],
  [64, 61, 40, 21, 20, 19, 14, 7],
  [60, 59, 50, 47, 35, 24, 19, 1],
  [63, 62, 54, 46, 44, 42, 29, 5],
  [63, 62, 54, 52, 49, 42, 35, 7],
  [65, 61, 51, 50, 45, 39, 26, 2],
  [71, 57, 43, 34, 15, 12, 8, 4],
  [68, 53, 41, 38, 29, 18, 7, 5],
  [72, 61, 42, 40, 38, 23, 20, 15],
  [68, 62, 56, 36, 23, 15, 7, 4],
  [68, 61, 57, 51, 43, 38, 29, 1],
  [65, 56, 55, 34, 31, 28, 20, 12],
  [72, 59, 48, 39, 34, 32, 29, 6],
  [72, 67, 66, 56, 46, 43, 25, 3],
  [69, 65, 62, 50, 45, 44, 34, 3],
  [64, 63, 54, 45, 32, 27, 20, 0],
  [70, 44, 38, 31, 28, 19, 18, 17],
  [71, 49, 47, 34, 27, 19, 11, 8],
  [67, 66, 52, 41, 34, 16, 14, 12],
  [70, 66, 62, 37, 24, 13, 11, 10],
  [70, 69, 63, 40, 36, 18, 9, 1],
  [66, 64, 51, 50, 36, 28, 24, 6],
  [66, 65, 55, 44, 32, 29, 26, 9],
  [69, 61, 53, 51, 48, 37, 33, 0],
  [69, 68, 67, 42, 39, 31, 24, 9],
  [72, 69, 43, 24, 20, 18, 16, 5],
  [68, 63, 57, 47, 33, 31, 9, 8],
  [59, 58, 57, 49, 40, 37, 25, 1],
  [62, 52, 48, 47, 46, 44, 26, 0],
  [60, 51, 49, 48, 47, 43, 26, 3],
  [71, 52, 35, 26, 18, 11, 6, 5]], [-198, -146]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet40_ok : packetCheck packet40 = true := by decide +kernel

def packet41 : Packet := ⟨6, [
  [5, 14, 18, 26, 31, 47, 57, 63],
  [4, 20, 37, 40, 49, 50, 60, 71],
  [1, 3, 5, 14, 20, 38, 50, 62],
  [5, 13, 14, 15, 40, 52, 58, 64],
  [18, 19, 23, 28, 42, 61, 64, 72],
  [1, 23, 36, 45, 51, 54, 57, 62],
  [1, 33, 44, 45, 46, 48, 51, 69],
  [2, 16, 30, 34, 43, 46, 52, 58],
  [8, 20, 38, 49, 52, 56, 62, 72],
  [6, 22, 38, 39, 42, 47, 70, 72],
  [9, 29, 42, 43, 49, 55, 65, 67],
  [3, 10, 17, 19, 40, 46, 52, 64],
  [0, 21, 25, 26, 45, 55, 62, 69],
  [5, 12, 32, 36, 49, 50, 51, 66],
  [1, 13, 16, 24, 35, 48, 66, 72],
  [7, 14, 21, 33, 36, 57, 58, 59],
  [7, 32, 42, 44, 46, 50, 59, 68],
  [8, 16, 19, 36, 43, 55, 61, 67],
  [14, 18, 22, 35, 41, 56, 63, 68],
  [7, 34, 37, 45, 46, 51, 61, 68],
  [12, 23, 30, 44, 52, 60, 65, 69],
  [4, 5, 18, 22, 26, 53, 59, 65],
  [4, 23, 25, 27, 31, 58, 63, 70],
  [10, 13, 16, 22, 26, 34, 39, 65],
  [6, 15, 24, 27, 30, 57, 67, 71],
  [10, 16, 24, 25, 29, 32, 48, 72],
  [2, 8, 29, 33, 36, 48, 53, 64],
  [0, 22, 43, 48, 49, 50, 57, 60],
  [3, 13, 18, 22, 23, 34, 41, 64],
  [1, 27, 35, 41, 47, 51, 56, 69],
  [0, 28, 33, 37, 41, 49, 52, 63],
  [0, 11, 35, 36, 40, 44, 53, 70],
  [3, 12, 16, 31, 32, 37, 54, 71],
  [2, 7, 12, 42, 46, 50, 63, 70],
  [13, 21, 29, 31, 38, 55, 66, 69],
  [6, 8, 9, 10, 15, 34, 55, 67],
  [1, 4, 30, 31, 37, 54, 59, 70],
  [12, 15, 25, 38, 58, 59, 60, 65],
  [8, 10, 28, 40, 45, 54, 62, 70],
  [19, 24, 31, 43, 60, 64, 66, 68],
  [4, 6, 19, 28, 45, 57, 65, 71],
  [2, 14, 15, 20, 30, 59, 63, 67],
  [0, 6, 13, 15, 30, 51, 56, 61],
  [2, 33, 40, 43, 47, 48, 56, 69],
  [6, 25, 35, 39, 44, 53, 60, 71],
  [7, 12, 24, 25, 39, 47, 55, 71],
  [2, 3, 23, 42, 44, 54, 61, 66],
  [8, 9, 10, 17, 37, 53, 56, 68],
  [7, 17, 33, 34, 39, 54, 61, 68]], [-186, -162]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet41_ok : packetCheck packet41 = true := by decide +kernel

def packet42 : Packet := ⟨6, [
  [67, 58, 54, 46, 41, 25, 15, 9],
  [68, 52, 35, 32, 23, 22, 12, 1],
  [71, 69, 67, 58, 52, 34, 22, 10],
  [67, 59, 58, 57, 32, 20, 14, 8],
  [54, 53, 49, 44, 30, 11, 8, 0],
  [71, 49, 36, 27, 21, 18, 15, 10],
  [71, 39, 28, 27, 26, 24, 21, 3],
  [70, 56, 42, 38, 29, 26, 20, 14],
  [64, 52, 34, 23, 20, 16, 10, 0],
  [66, 50, 34, 33, 30, 25, 2, 0],
  [63, 43, 30, 29, 23, 17, 7, 5],
  [69, 62, 55, 53, 32, 26, 20, 8],
  [72, 51, 47, 46, 27, 17, 10, 3],
  [67, 60, 40, 36, 23, 22, 21, 6],
  [71, 59, 56, 48, 37, 24, 6, 0],
  [65, 58, 51, 39, 36, 15, 14, 13],
  [65, 40, 30, 28, 26, 22, 13, 4],
  [64, 56, 53, 36, 29, 17, 11, 5],
  [58, 54, 50, 37, 31, 16, 9, 4],
  [65, 38, 35, 27, 26, 21, 11, 4],
  [60, 49, 42, 28, 20, 12, 7, 3],
  [68, 67, 54, 50, 46, 19, 13, 7],
  [68, 49, 47, 45, 41, 14, 9, 2],
  [62, 59, 56, 50, 46, 38, 33, 7],
  [66, 57, 48, 45, 42, 15, 5, 1],
  [62, 56, 48, 47, 43, 40, 24, 0],
  [70, 64, 43, 39, 36, 24, 19, 8],
  [72, 50, 29, 24, 23, 22, 15, 12],
  [69, 59, 54, 50, 49, 38, 31, 8],
  [71, 45, 37, 31, 25, 21, 16, 3],
  [72, 44, 39, 35, 31, 23, 20, 9],
  [72, 61, 37, 36, 32, 28, 19, 2],
  [69, 60, 56, 41, 40, 35, 18, 1],
  [70, 65, 60, 30, 26, 22, 9, 2],
  [59, 51, 43, 41, 34, 17, 6, 3],
  [66, 64, 63, 62, 57, 38, 17, 5],
  [71, 68, 42, 41, 35, 18, 13, 2],
  [60, 57, 47, 34, 14, 13, 12, 7],
  [64, 62, 44, 32, 27, 18, 10, 2],
  [53, 48, 41, 29, 12, 8, 6, 4],
  [68, 66, 53, 44, 27, 15, 7, 1],
  [70, 58, 57, 52, 42, 13, 9, 5],
  [72, 66, 59, 57, 42, 21, 16, 11],
  [70, 39, 32, 29, 25, 24, 16, 3],
  [66, 47, 37, 33, 28, 19, 12, 1],
  [65, 60, 48, 47, 33, 25, 17, 1],
  [70, 69, 49, 30, 28, 18, 11, 6],
  [64, 63, 62, 55, 35, 19, 16, 4],
  [65, 55, 39, 38, 33, 18, 11, 4]], [-414, -390]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet42_ok : packetCheck packet42 = true := by decide +kernel

def packet43 : Packet := ⟨6, [
  [0, 28, 43, 45, 53, 58, 61, 72],
  [4, 10, 16, 24, 37, 46, 50, 68],
  [8, 14, 20, 41, 49, 51, 60, 69],
  [6, 8, 21, 22, 29, 34, 38, 69],
  [2, 22, 30, 41, 42, 57, 60, 63],
  [12, 13, 14, 22, 37, 60, 63, 66],
  [2, 26, 28, 39, 40, 50, 54, 58],
  [1, 9, 15, 28, 39, 55, 64, 65],
  [13, 15, 17, 20, 21, 29, 41, 64],
  [3, 39, 54, 62, 64, 66, 67, 70],
  [6, 13, 16, 29, 33, 42, 50, 71],
  [0, 26, 37, 43, 45, 48, 52, 53],
  [5, 7, 21, 27, 32, 33, 45, 63],
  [12, 24, 26, 36, 55, 59, 62, 63],
  [8, 10, 20, 30, 43, 52, 57, 71],
  [4, 14, 16, 18, 27, 40, 46, 64],
  [2, 8, 31, 33, 35, 36, 51, 68],
  [1, 7, 9, 17, 44, 56, 61, 68],
  [14, 18, 19, 24, 30, 42, 45, 65],
  [1, 18, 35, 42, 44, 47, 58, 69],
  [0, 9, 12, 15, 36, 63, 65, 67],
  [6, 9, 21, 31, 33, 38, 42, 68],
  [0, 3, 14, 15, 37, 50, 60, 67],
  [0, 11, 22, 25, 51, 57, 58, 70],
  [11, 15, 16, 17, 19, 40, 52, 65],
  [4, 12, 20, 31, 42, 46, 56, 66],
  [5, 8, 12, 16, 41, 55, 60, 72],
  [3, 7, 17, 32, 38, 47, 56, 59],
  [10, 16, 18, 22, 37, 55, 60, 71],
  [4, 7, 23, 27, 28, 39, 45, 71],
  [9, 10, 11, 17, 35, 49, 53, 64],
  [2, 14, 23, 25, 36, 52, 55, 58],
  [5, 11, 34, 38, 50, 58, 71, 72],
  [2, 25, 27, 31, 43, 44, 52, 61],
  [1, 11, 19, 25, 34, 49, 56, 69],
  [1, 7, 19, 28, 30, 31, 32, 66],
  [7, 8, 13, 19, 26, 44, 48, 64],
  [18, 20, 21, 22, 32, 40, 46, 72],
  [3, 10, 18, 34, 39, 50, 51, 68],
  [2, 13, 20, 23, 27, 28, 44, 68],
  [1, 33, 34, 35, 41, 48, 62, 65],
  [12, 21, 23, 24, 25, 29, 46, 69],
  [0, 15, 23, 29, 32, 65, 66, 67],
  [5, 9, 13, 38, 48, 54, 67, 70],
  [3, 17, 29, 31, 55, 62, 66, 70],
  [5, 6, 25, 27, 49, 54, 61, 72],
  [6, 11, 26, 35, 39, 47, 70, 72],
  [4, 6, 10, 36, 51, 59, 62, 67],
  [3, 4, 24, 26, 34, 44, 48, 63]], [-410, -394]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet43_ok : packetCheck packet43 = true := by decide +kernel

def packet44 : Packet := ⟨6, [
  [72, 44, 29, 27, 19, 14, 11, 0],
  [68, 62, 56, 48, 35, 26, 22, 4],
  [64, 58, 52, 31, 23, 21, 12, 3],
  [66, 64, 51, 50, 43, 38, 34, 3],
  [70, 50, 42, 31, 30, 15, 12, 9],
  [60, 59, 58, 50, 35, 12, 9, 6],
  [70, 46, 44, 33, 32, 22, 18, 14],
  [71, 63, 57, 44, 33, 17, 8, 7],
  [59, 57, 55, 52, 51, 43, 31, 8],
  [69, 33, 18, 10, 8, 6, 5, 2],
  [66, 59, 56, 43, 39, 30, 22, 1],
  [72, 46, 35, 29, 27, 24, 20, 19],
  [67, 65, 51, 45, 40, 39, 27, 9],
  [60, 48, 46, 36, 17, 13, 10, 9],
  [64, 62, 52, 42, 29, 20, 15, 1],
  [68, 58, 56, 54, 45, 32, 26, 8],
  [70, 64, 41, 39, 37, 36, 21, 4],
  [71, 65, 63, 55, 28, 16, 11, 4],
  [58, 54, 53, 48, 42, 30, 27, 7],
  [71, 54, 37, 30, 28, 25, 14, 3],
  [72, 63, 60, 57, 36, 9, 7, 5],
  [66, 63, 51, 41, 39, 34, 30, 4],
  [72, 69, 58, 57, 35, 22, 12, 5],
  [72, 61, 50, 47, 21, 15, 14, 2],
  [61, 57, 56, 55, 53, 32, 20, 7],
  [68, 60, 52, 41, 30, 26, 16, 6],
  [67, 64, 60, 56, 31, 17, 12, 0],
  [69, 65, 55, 40, 34, 25, 16, 13],
  [62, 56, 54, 50, 35, 17, 12, 1],
  [68, 65, 49, 45, 44, 33, 27, 1],
  [63, 62, 61, 55, 37, 23, 19, 8],
  [70, 58, 49, 47, 36, 20, 17, 14],
  [67, 61, 38, 34, 22, 14, 1, 0],
  [70, 47, 45, 41, 29, 28, 20, 11],
  [71, 61, 53, 47, 38, 23, 16, 3],
  [71, 65, 53, 44, 42, 41, 40, 6],
  [65, 64, 59, 53, 46, 28, 24, 8],
  [54, 52, 51, 50, 40, 32, 26, 0],
  [69, 62, 54, 38, 33, 22, 21, 4],
  [70, 59, 52, 49, 45, 44, 28, 4],
  [71, 39, 38, 37, 31, 24, 10, 7],
  [60, 51, 49, 48, 47, 43, 26, 3],
  [72, 57, 49, 43, 40, 7, 6, 5],
  [67, 63, 59, 34, 24, 18, 5, 2],
  [69, 55, 43, 41, 17, 10, 6, 2],
  [67, 66, 47, 45, 23, 18, 11, 0],
  [66, 61, 46, 37, 33, 25, 2, 0],
  [68, 66, 62, 36, 21, 13, 10, 5],
  [69, 68, 48, 46, 38, 28, 24, 9]], [-182, -166]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet44_ok : packetCheck packet44 = true := by decide +kernel

def packet45 : Packet := ⟨6, [
  [12, 20, 28, 35, 47, 50, 59, 68],
  [10, 13, 16, 22, 31, 44, 49, 69],
  [4, 14, 16, 32, 45, 50, 54, 58],
  [10, 11, 12, 29, 38, 47, 53, 59],
  [2, 9, 20, 26, 43, 53, 57, 72],
  [14, 23, 31, 35, 39, 58, 61, 64],
  [0, 12, 21, 24, 31, 44, 50, 67],
  [10, 25, 34, 46, 52, 53, 58, 63],
  [5, 7, 9, 16, 22, 28, 48, 68],
  [18, 23, 24, 30, 41, 57, 59, 61],
  [7, 10, 15, 24, 37, 41, 56, 67],
  [12, 15, 22, 27, 28, 29, 46, 72],
  [5, 8, 13, 39, 40, 51, 62, 72],
  [0, 23, 32, 48, 49, 50, 61, 64],
  [4, 16, 21, 25, 28, 59, 69, 70],
  [16, 18, 20, 27, 33, 36, 39, 69],
  [5, 11, 22, 27, 32, 36, 39, 67],
  [2, 4, 5, 6, 13, 20, 34, 71],
  [1, 24, 32, 36, 38, 51, 60, 71],
  [5, 15, 25, 30, 36, 45, 47, 64],
  [1, 15, 19, 26, 29, 55, 57, 63],
  [2, 5, 8, 14, 34, 52, 56, 63],
  [0, 14, 15, 42, 44, 55, 60, 65],
  [0, 21, 40, 47, 48, 49, 51, 54],
  [2, 33, 53, 54, 55, 57, 64, 71],
  [17, 18, 19, 21, 24, 32, 46, 71],
  [4, 6, 17, 31, 47, 56, 57, 65],
  [0, 40, 44, 48, 56, 66, 67, 68],
  [11, 14, 17, 19, 23, 27, 40, 66],
  [6, 10, 28, 33, 42, 56, 59, 71],
  [3, 19, 27, 35, 52, 61, 66, 72],
  [2, 6, 7, 19, 37, 62, 65, 68],
  [9, 10, 14, 20, 28, 31, 51, 71],
  [11, 18, 25, 39, 54, 55, 60, 65],
  [1, 25, 39, 42, 44, 52, 60, 67],
  [2, 12, 26, 30, 34, 35, 51, 72],
  [11, 17, 23, 33, 48, 50, 61, 68],
  [1, 6, 15, 25, 54, 58, 62, 70],
  [8, 13, 18, 41, 63, 64, 70, 72],
  [3, 34, 49, 60, 66, 68, 69, 70],
  [1, 27, 29, 44, 49, 52, 53, 62],
  [3, 9, 16, 43, 45, 46, 47, 64],
  [3, 26, 35, 42, 45, 48, 49, 63],
  [3, 12, 21, 42, 52, 54, 65, 69],
  [3, 6, 11, 22, 38, 60, 66, 67],
  [13, 17, 19, 21, 29, 30, 43, 65],
  [0, 24, 40, 43, 45, 53, 63, 70],
  [1, 7, 13, 34, 58, 59, 66, 69],
  [4, 31, 33, 37, 40, 43, 51, 62]], [-406, -170]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet45_ok : packetCheck packet45 = true := by decide +kernel

def packet46 : Packet := ⟨3, [
  [41, 17, 11, 10, 5, 70, 2, 0],
  [37, 45, 47, 24, 50, 62, 8, 69],
  [40, 52, 57, 61, 65, 68, 71, 1],
  [33, 42, 28, 54, 56, 12, 66, 67],
  [35, 27, 19, 16, 9, 7, 3, 72],
  [38, 51, 60, 11, 63, 64, 6, 4],
  [29, 25, 23, 21, 18, 57, 13, 1],
  [43, 46, 22, 51, 53, 55, 59, 0],
  [39, 32, 31, 20, 58, 9, 67, 72],
  [35, 30, 26, 49, 14, 60, 68, 71],
  [34, 31, 44, 48, 18, 65, 7, 70],
  [36, 26, 22, 15, 64, 8, 3, 2],
  [37, 47, 49, 21, 61, 66, 5, 69],
  [36, 20, 16, 14, 59, 13, 12, 4],
  [34, 28, 46, 15, 62, 10, 6, 2],
  [40, 41, 44, 54, 17, 56, 9, 71],
  [38, 43, 27, 48, 19, 58, 11, 65],
  [32, 30, 45, 25, 18, 63, 4, 1],
  [39, 33, 50, 53, 13, 66, 67, 68],
  [42, 29, 44, 24, 55, 63, 64, 6],
  [36, 41, 23, 52, 20, 53, 10, 0],
  [35, 39, 43, 29, 19, 14, 3, 72],
  [34, 30, 50, 52, 60, 61, 7, 70],
  [37, 45, 46, 15, 59, 12, 8, 69],
  [32, 54, 55, 17, 56, 58, 62, 5]], [-290]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet46_ok : packetCheck packet46 = true := by decide +kernel

def packet47 : Packet := ⟨4, [
  [9, 12, 15, 19, 37, 46, 55, 66],
  [2, 11, 18, 30, 35, 43, 58, 68],
  [9, 34, 36, 37, 54, 59, 63, 72],
  [2, 13, 15, 28, 29, 45, 54, 63],
  [6, 18, 19, 21, 36, 57, 61, 65],
  [4, 14, 29, 31, 44, 48, 49, 67],
  [3, 18, 21, 26, 38, 45, 52, 66],
  [6, 38, 39, 45, 50, 60, 62, 70],
  [0, 21, 26, 31, 33, 50, 61, 72],
  [0, 24, 47, 53, 57, 59, 60, 61],
  [10, 12, 15, 25, 40, 56, 65, 72],
  [2, 8, 17, 26, 39, 50, 61, 62],
  [2, 8, 11, 19, 41, 64, 65, 69],
  [6, 8, 13, 42, 45, 48, 57, 71],
  [1, 27, 34, 41, 47, 50, 53, 65],
  [1, 6, 11, 22, 28, 46, 55, 64],
  [3, 17, 31, 44, 51, 57, 59, 68],
  [7, 17, 20, 27, 33, 58, 69, 70],
  [0, 3, 16, 22, 32, 33, 44, 72],
  [15, 18, 20, 35, 41, 55, 62, 69],
  [7, 33, 36, 39, 44, 52, 59, 71],
  [1, 32, 37, 39, 43, 49, 63, 66],
  [8, 30, 42, 48, 52, 54, 56, 71],
  [3, 23, 24, 29, 32, 35, 54, 67],
  [1, 7, 23, 40, 43, 53, 58, 63],
  [4, 12, 21, 36, 48, 49, 51, 62],
  [13, 14, 19, 30, 41, 60, 64, 68],
  [5, 16, 23, 26, 28, 29, 30, 68],
  [5, 9, 37, 40, 42, 47, 58, 71],
  [10, 42, 43, 46, 49, 51, 56, 69],
  [4, 5, 17, 22, 25, 27, 46, 70],
  [4, 34, 51, 53, 55, 60, 66, 67],
  [7, 12, 13, 24, 40, 47, 67, 70]], [-210]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet47_ok : packetCheck packet47 = true := by decide +kernel

def packet48 : Packet := ⟨4, [
  [63, 60, 57, 53, 35, 26, 17, 6],
  [70, 61, 54, 42, 37, 29, 14, 4],
  [63, 38, 36, 35, 18, 13, 9, 0],
  [70, 59, 57, 44, 43, 27, 18, 9],
  [66, 54, 53, 51, 36, 15, 11, 7],
  [68, 58, 43, 41, 28, 24, 23, 5],
  [69, 54, 51, 46, 34, 27, 20, 6],
  [66, 34, 33, 27, 22, 12, 10, 2],
  [72, 51, 46, 41, 39, 22, 11, 0],
  [72, 48, 25, 19, 15, 13, 12, 11],
  [62, 60, 57, 47, 32, 16, 7, 0],
  [70, 64, 55, 46, 33, 22, 11, 10],
  [70, 64, 61, 53, 31, 8, 7, 3],
  [66, 64, 59, 30, 27, 24, 15, 1],
  [71, 45, 38, 31, 25, 22, 19, 7],
  [71, 66, 61, 50, 44, 26, 17, 8],
  [69, 55, 41, 28, 21, 15, 13, 4],
  [65, 55, 52, 45, 39, 14, 3, 2],
  [72, 69, 56, 50, 40, 39, 28, 0],
  [57, 54, 52, 37, 31, 17, 10, 3],
  [65, 39, 36, 33, 28, 20, 13, 1],
  [71, 40, 35, 33, 29, 23, 9, 6],
  [64, 42, 30, 24, 20, 18, 16, 1],
  [69, 49, 48, 43, 40, 37, 18, 5],
  [71, 65, 49, 32, 29, 19, 14, 9],
  [68, 60, 51, 36, 24, 23, 21, 10],
  [59, 58, 53, 42, 31, 12, 8, 4],
  [67, 56, 49, 46, 44, 43, 42, 4],
  [67, 63, 35, 32, 30, 25, 14, 1],
  [62, 30, 29, 26, 23, 21, 16, 3],
  [68, 67, 55, 50, 47, 45, 26, 2],
  [68, 38, 21, 19, 17, 12, 6, 5],
  [65, 60, 59, 48, 32, 25, 5, 2]], [-366]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet48_ok : packetCheck packet48 = true := by decide +kernel

def packet49 : Packet := ⟨4, [
  [0, 12, 18, 24, 29, 50, 54, 58],
  [14, 18, 22, 23, 24, 30, 46, 72],
  [4, 7, 9, 14, 24, 37, 38, 72],
  [0, 10, 13, 20, 22, 37, 43, 64],
  [1, 5, 8, 31, 42, 48, 53, 58],
  [3, 15, 20, 25, 27, 60, 64, 68],
  [3, 15, 16, 29, 43, 53, 63, 71],
  [18, 19, 27, 29, 39, 52, 59, 66],
  [11, 14, 21, 23, 32, 50, 63, 67],
  [2, 13, 24, 28, 53, 55, 61, 71],
  [3, 9, 15, 27, 41, 45, 48, 49],
  [1, 4, 9, 20, 40, 61, 67, 71],
  [8, 17, 37, 52, 55, 59, 66, 67],
  [2, 6, 21, 35, 40, 49, 51, 62],
  [4, 14, 31, 37, 44, 51, 53, 72],
  [5, 6, 22, 34, 39, 46, 54, 69],
  [5, 17, 23, 28, 29, 30, 56, 71],
  [4, 6, 13, 25, 35, 36, 40, 66],
  [10, 15, 18, 43, 54, 56, 65, 69],
  [3, 5, 7, 36, 49, 64, 65, 70],
  [11, 36, 49, 60, 62, 63, 64, 68],
  [2, 9, 10, 16, 41, 44, 46, 65],
  [1, 10, 19, 25, 27, 35, 57, 69],
  [0, 28, 35, 42, 52, 55, 56, 61],
  [7, 16, 25, 38, 43, 51, 63, 70],
  [8, 26, 32, 44, 55, 56, 57, 59],
  [6, 11, 16, 26, 32, 34, 48, 62],
  [8, 21, 30, 34, 39, 51, 57, 72],
  [0, 22, 26, 31, 32, 38, 50, 68],
  [12, 19, 20, 21, 26, 30, 41, 62],
  [7, 13, 38, 39, 42, 46, 54, 69],
  [11, 17, 23, 42, 45, 59, 60, 67],
  [2, 19, 36, 57, 58, 61, 68, 70]], [-398]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet49_ok : packetCheck packet49 = true := by decide +kernel

def packet50 : Packet := ⟨4, [
  [72, 60, 54, 48, 43, 22, 18, 14],
  [58, 54, 50, 49, 48, 42, 26, 0],
  [68, 65, 63, 58, 48, 35, 34, 0],
  [72, 62, 59, 52, 50, 35, 29, 8],
  [71, 67, 64, 41, 30, 24, 19, 14],
  [69, 57, 52, 47, 45, 12, 8, 4],
  [69, 57, 56, 43, 29, 19, 9, 1],
  [54, 53, 45, 43, 33, 20, 13, 6],
  [61, 58, 51, 49, 40, 22, 9, 5],
  [70, 59, 48, 44, 19, 17, 11, 1],
  [69, 63, 57, 45, 31, 27, 24, 23],
  [71, 68, 63, 52, 32, 11, 5, 1],
  [64, 55, 35, 20, 17, 13, 6, 5],
  [70, 66, 51, 37, 32, 23, 21, 10],
  [68, 58, 41, 35, 28, 21, 19, 0],
  [67, 66, 50, 38, 33, 26, 18, 3],
  [67, 55, 49, 44, 43, 42, 16, 1],
  [68, 66, 59, 47, 37, 36, 32, 6],
  [62, 57, 54, 29, 18, 16, 7, 3],
  [69, 67, 65, 36, 23, 8, 7, 2],
  [61, 36, 23, 12, 10, 9, 8, 4],
  [70, 63, 62, 56, 31, 28, 26, 7],
  [71, 62, 53, 47, 45, 37, 15, 3],
  [72, 44, 37, 30, 20, 17, 16, 11],
  [65, 56, 47, 34, 29, 21, 9, 2],
  [64, 46, 40, 28, 17, 16, 15, 13],
  [66, 61, 56, 46, 40, 38, 24, 10],
  [64, 51, 42, 38, 33, 21, 15, 0],
  [72, 50, 46, 41, 40, 34, 22, 4],
  [60, 53, 52, 51, 46, 42, 31, 10],
  [65, 59, 34, 33, 30, 26, 18, 3],
  [61, 55, 49, 30, 27, 13, 12, 5],
  [70, 53, 36, 15, 14, 11, 4, 2]], [-178]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet50_ok : packetCheck packet50 = true := by decide +kernel

def packet51 : Packet := ⟨6, [
  [3, 12, 21, 29, 34, 39, 55, 66],
  [2, 6, 19, 25, 27, 36, 39, 68],
  [9, 10, 23, 37, 40, 52, 57, 64],
  [4, 14, 18, 19, 20, 22, 45, 72],
  [1, 19, 23, 38, 44, 50, 57, 64],
  [4, 11, 16, 22, 24, 28, 32, 68],
  [5, 10, 13, 15, 25, 36, 42, 69],
  [8, 33, 43, 52, 55, 61, 67, 69],
  [0, 8, 31, 46, 52, 57, 61, 62],
  [9, 14, 19, 42, 55, 67, 68, 69],
  [7, 23, 28, 42, 49, 56, 62, 66],
  [4, 11, 26, 39, 49, 58, 59, 67],
  [3, 7, 10, 12, 31, 49, 59, 60],
  [3, 6, 33, 34, 35, 50, 60, 68],
  [2, 14, 17, 25, 34, 51, 58, 65],
  [1, 22, 44, 54, 58, 63, 64, 72],
  [0, 6, 13, 17, 18, 46, 49, 69],
  [2, 6, 21, 29, 43, 45, 54, 65],
  [7, 13, 17, 19, 21, 24, 35, 59],
  [5, 8, 11, 17, 26, 34, 36, 67],
  [8, 16, 28, 35, 40, 53, 62, 71],
  [4, 17, 22, 37, 46, 60, 63, 70],
  [6, 12, 13, 40, 56, 66, 69, 71],
  [1, 16, 18, 30, 35, 40, 44, 65],
  [9, 15, 18, 20, 21, 22, 38, 61],
  [4, 5, 17, 20, 23, 29, 37, 54],
  [2, 10, 29, 33, 47, 48, 63, 65],
  [0, 27, 31, 38, 48, 53, 54, 62],
  [10, 21, 28, 31, 35, 58, 70, 71],
  [1, 7, 26, 38, 42, 51, 56, 64],
  [5, 16, 23, 43, 47, 62, 70, 72],
  [13, 38, 51, 53, 54, 55, 63, 72],
  [14, 41, 56, 58, 60, 64, 65, 70],
  [2, 3, 8, 28, 37, 41, 48, 59],
  [5, 15, 21, 25, 36, 48, 51, 60],
  [2, 12, 26, 30, 31, 50, 67, 70],
  [1, 4, 20, 29, 42, 56, 57, 64],
  [5, 14, 26, 31, 36, 38, 51, 71],
  [9, 24, 25, 41, 48, 52, 54, 72],
  [0, 20, 24, 27, 41, 55, 66, 67],
  [0, 15, 18, 29, 36, 43, 60, 66],
  [6, 9, 11, 16, 26, 27, 41, 71],
  [1, 20, 22, 27, 33, 53, 56, 65],
  [3, 15, 30, 44, 51, 57, 58, 61],
  [8, 16, 27, 41, 45, 63, 66, 68],
  [9, 12, 24, 47, 48, 52, 61, 70],
  [3, 11, 13, 19, 32, 35, 47, 59],
  [10, 11, 12, 24, 43, 62, 69, 72],
  [0, 33, 39, 45, 50, 53, 55, 71]], [-322]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet51_ok : packetCheck packet51 = true := by decide +kernel

def packet52 : Packet := ⟨6, [
  [69, 60, 51, 43, 38, 33, 17, 6],
  [70, 66, 53, 47, 45, 36, 33, 4],
  [63, 62, 49, 35, 32, 20, 15, 8],
  [68, 58, 54, 53, 52, 50, 27, 0],
  [71, 53, 49, 34, 28, 22, 15, 8],
  [68, 61, 56, 50, 48, 44, 40, 4],
  [67, 62, 59, 57, 47, 36, 30, 3],
  [64, 39, 29, 20, 17, 11, 5, 3],
  [72, 64, 41, 26, 20, 15, 11, 10],
  [63, 58, 53, 30, 17, 5, 4, 3],
  [65, 49, 44, 30, 23, 16, 10, 6],
  [68, 61, 46, 33, 23, 14, 13, 5],
  [69, 65, 62, 60, 41, 23, 13, 12],
  [69, 66, 39, 38, 37, 22, 12, 4],
  [70, 58, 55, 47, 38, 21, 14, 7],
  [71, 50, 28, 18, 14, 9, 8, 0],
  [72, 66, 59, 55, 54, 26, 23, 3],
  [70, 66, 51, 43, 29, 27, 18, 7],
  [65, 59, 55, 53, 51, 48, 37, 13],
  [67, 64, 61, 55, 46, 38, 36, 5],
  [64, 56, 44, 37, 32, 19, 10, 1],
  [68, 55, 50, 35, 26, 12, 9, 2],
  [66, 60, 59, 32, 16, 6, 3, 1],
  [71, 56, 54, 42, 37, 32, 28, 7],
  [63, 57, 54, 52, 51, 50, 34, 11],
  [68, 67, 55, 52, 49, 43, 35, 18],
  [70, 62, 43, 39, 25, 24, 9, 7],
  [72, 45, 41, 34, 24, 19, 18, 10],
  [62, 51, 44, 41, 37, 14, 2, 1],
  [71, 65, 46, 34, 30, 21, 16, 8],
  [67, 56, 49, 29, 25, 10, 2, 0],
  [59, 34, 21, 19, 18, 17, 9, 0],
  [58, 31, 16, 14, 12, 8, 7, 2],
  [70, 69, 64, 44, 35, 31, 24, 13],
  [67, 57, 51, 47, 36, 24, 21, 12],
  [70, 60, 46, 42, 41, 22, 5, 2],
  [71, 68, 52, 43, 30, 16, 15, 8],
  [67, 58, 46, 41, 36, 34, 21, 1],
  [63, 48, 47, 31, 24, 20, 18, 0],
  [72, 52, 48, 45, 31, 17, 6, 5],
  [72, 57, 54, 43, 36, 29, 12, 6],
  [66, 63, 61, 56, 46, 45, 31, 1],
  [71, 52, 50, 45, 39, 19, 16, 7],
  [69, 57, 42, 28, 21, 15, 14, 11],
  [64, 56, 45, 31, 27, 9, 6, 4],
  [63, 60, 48, 25, 24, 20, 11, 2],
  [69, 61, 59, 53, 40, 37, 25, 13],
  [62, 61, 60, 48, 29, 10, 3, 0],
  [72, 39, 33, 27, 22, 19, 17, 1]], [-254]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet52_ok : packetCheck packet52 = true := by decide +kernel

def packet53 : Packet := ⟨6, [
  [2, 10, 21, 32, 35, 39, 59, 68],
  [0, 10, 19, 20, 23, 31, 36, 62],
  [8, 11, 14, 20, 28, 32, 42, 64],
  [2, 4, 6, 35, 36, 41, 47, 62],
  [7, 9, 14, 19, 45, 46, 54, 68],
  [9, 12, 16, 28, 34, 40, 60, 71],
  [6, 20, 31, 35, 42, 63, 64, 65],
  [2, 3, 10, 16, 22, 49, 52, 67],
  [0, 19, 26, 33, 34, 35, 63, 66],
  [6, 29, 36, 51, 55, 66, 67, 72],
  [0, 11, 15, 30, 33, 40, 56, 65],
  [17, 22, 27, 43, 51, 63, 64, 70],
  [3, 8, 9, 22, 30, 33, 37, 71],
  [5, 18, 19, 25, 45, 57, 69, 72],
  [1, 8, 17, 25, 31, 52, 54, 56],
  [4, 33, 49, 51, 57, 58, 65, 69],
  [0, 28, 43, 45, 48, 53, 61, 62],
  [4, 14, 25, 47, 54, 61, 63, 69],
  [6, 29, 38, 50, 66, 69, 71, 72],
  [1, 7, 11, 28, 48, 49, 62, 64],
  [6, 11, 29, 32, 41, 47, 53, 69],
  [3, 4, 5, 22, 46, 55, 58, 70],
  [11, 13, 20, 27, 41, 68, 69, 72],
  [10, 13, 14, 18, 26, 42, 48, 70],
  [4, 5, 12, 30, 39, 44, 48, 59],
  [3, 9, 15, 31, 46, 48, 49, 50],
  [1, 23, 30, 34, 45, 46, 47, 60],
  [10, 13, 17, 28, 39, 59, 71, 72],
  [5, 8, 15, 22, 24, 26, 37, 68],
  [2, 13, 20, 24, 26, 39, 51, 65],
  [8, 21, 24, 27, 32, 33, 34, 66],
  [1, 16, 29, 38, 47, 50, 52, 57],
  [14, 15, 16, 18, 27, 39, 56, 62],
  [6, 21, 34, 36, 38, 61, 70, 71],
  [4, 14, 21, 40, 55, 66, 67, 70],
  [3, 5, 7, 12, 23, 36, 42, 72],
  [1, 30, 44, 50, 53, 54, 56, 58],
  [7, 32, 37, 51, 63, 64, 67, 70],
  [0, 24, 38, 42, 45, 52, 61, 67],
  [7, 12, 17, 23, 27, 31, 39, 66],
  [2, 9, 26, 28, 38, 50, 54, 65],
  [2, 9, 12, 29, 40, 53, 59, 68],
  [1, 13, 19, 22, 23, 25, 27, 59],
  [15, 16, 17, 43, 54, 62, 65, 68],
  [0, 15, 23, 30, 31, 55, 57, 60],
  [3, 12, 18, 21, 24, 53, 57, 58],
  [10, 13, 16, 17, 18, 44, 57, 71],
  [7, 8, 11, 29, 44, 49, 51, 58],
  [5, 20, 34, 36, 41, 63, 64, 67]], [-334]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet53_ok : packetCheck packet53 = true := by decide +kernel

def packet54 : Packet := ⟨6, [
  [70, 62, 51, 40, 37, 33, 13, 4],
  [72, 62, 53, 52, 49, 41, 36, 10],
  [64, 61, 58, 52, 44, 40, 30, 8],
  [70, 68, 66, 37, 36, 31, 25, 10],
  [65, 63, 58, 53, 27, 26, 18, 4],
  [63, 60, 56, 44, 38, 32, 12, 1],
  [66, 52, 41, 37, 30, 9, 8, 7],
  [70, 69, 62, 56, 50, 23, 20, 5],
  [72, 53, 46, 39, 38, 37, 9, 6],
  [66, 43, 36, 21, 17, 6, 5, 0],
  [72, 61, 57, 42, 39, 32, 16, 7],
  [55, 50, 45, 29, 21, 9, 8, 2],
  [69, 64, 63, 50, 42, 39, 35, 1],
  [67, 54, 53, 47, 27, 15, 3, 0],
  [71, 64, 55, 47, 41, 20, 18, 16],
  [68, 39, 23, 21, 15, 14, 7, 3],
  [72, 44, 29, 27, 24, 19, 11, 10],
  [68, 58, 47, 25, 18, 11, 9, 3],
  [66, 43, 34, 22, 6, 3, 1, 0],
  [71, 65, 61, 44, 24, 23, 10, 8],
  [66, 61, 43, 40, 31, 25, 19, 3],
  [69, 68, 67, 50, 26, 17, 14, 2],
  [61, 59, 52, 45, 31, 4, 3, 0],
  [62, 59, 58, 54, 46, 30, 24, 2],
  [68, 67, 60, 42, 33, 28, 24, 13],
  [69, 63, 57, 41, 26, 24, 23, 22],
  [71, 49, 42, 38, 27, 26, 25, 12],
  [62, 59, 55, 44, 33, 13, 1, 0],
  [67, 64, 57, 50, 48, 46, 35, 4],
  [70, 59, 52, 48, 46, 33, 21, 7],
  [64, 51, 48, 45, 40, 39, 38, 6],
  [71, 56, 43, 34, 25, 22, 20, 15],
  [58, 57, 56, 54, 45, 33, 16, 10],
  [66, 51, 38, 36, 34, 11, 2, 1],
  [68, 58, 51, 32, 17, 6, 5, 2],
  [69, 67, 65, 60, 49, 36, 30, 0],
  [71, 42, 28, 22, 19, 18, 16, 14],
  [65, 40, 35, 21, 9, 8, 5, 2],
  [72, 48, 34, 30, 27, 20, 11, 5],
  [65, 60, 55, 49, 45, 41, 33, 6],
  [70, 63, 46, 44, 34, 22, 18, 7],
  [70, 63, 60, 43, 32, 19, 13, 4],
  [71, 59, 53, 50, 49, 47, 45, 13],
  [57, 56, 55, 29, 18, 10, 7, 4],
  [72, 57, 49, 42, 41, 17, 15, 12],
  [69, 60, 54, 51, 48, 19, 15, 14],
  [62, 59, 56, 55, 54, 28, 15, 1],
  [65, 64, 61, 43, 28, 23, 21, 14],
  [67, 52, 38, 36, 31, 9, 8, 5]], [-242]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet54_ok : packetCheck packet54 = true := by decide +kernel

def packet55 : Packet := ⟨6, [
  [0, 1, 32, 34, 41, 48, 53, 64],
  [0, 11, 12, 17, 27, 34, 48, 68],
  [3, 13, 23, 25, 36, 42, 57, 72],
  [5, 17, 18, 23, 29, 32, 40, 71],
  [3, 4, 5, 20, 28, 35, 62, 65],
  [12, 13, 15, 17, 21, 27, 39, 61],
  [6, 14, 23, 27, 32, 33, 39, 64],
  [6, 13, 20, 26, 39, 47, 58, 62],
  [4, 12, 31, 45, 56, 58, 59, 60],
  [6, 26, 29, 48, 50, 56, 63, 67],
  [0, 9, 18, 30, 44, 49, 51, 71],
  [1, 18, 28, 35, 44, 53, 55, 58],
  [1, 19, 26, 43, 54, 57, 60, 66],
  [2, 14, 27, 30, 31, 35, 45, 68],
  [1, 23, 30, 35, 37, 51, 62, 72],
  [3, 7, 27, 29, 38, 51, 69, 72],
  [12, 14, 15, 16, 21, 27, 43, 67],
  [1, 9, 19, 32, 37, 52, 54, 63],
  [7, 8, 9, 11, 15, 24, 36, 67],
  [0, 21, 34, 47, 54, 61, 64, 66],
  [11, 13, 15, 42, 57, 62, 63, 71],
  [4, 20, 21, 30, 38, 51, 53, 72],
  [3, 6, 8, 9, 10, 28, 45, 56],
  [7, 16, 17, 33, 44, 59, 62, 65],
  [2, 8, 26, 45, 53, 56, 61, 65],
  [5, 10, 22, 33, 39, 61, 68, 71],
  [2, 3, 12, 22, 33, 41, 48, 54],
  [8, 15, 20, 22, 24, 41, 54, 67],
  [4, 20, 28, 31, 36, 41, 43, 66],
  [6, 17, 24, 25, 26, 28, 31, 71],
  [11, 13, 15, 33, 42, 48, 51, 54],
  [2, 7, 10, 16, 22, 41, 59, 63],
  [2, 3, 8, 19, 30, 53, 57, 60],
  [8, 21, 24, 39, 46, 53, 58, 70],
  [0, 16, 18, 19, 33, 40, 47, 60],
  [6, 16, 24, 25, 38, 52, 67, 69],
  [9, 10, 14, 17, 20, 40, 60, 69],
  [5, 34, 38, 43, 50, 63, 64, 65],
  [0, 14, 35, 37, 60, 66, 69, 70],
  [10, 11, 12, 21, 32, 48, 52, 55],
  [16, 43, 49, 52, 55, 66, 70, 71],
  [2, 11, 32, 44, 50, 55, 56, 57],
  [4, 31, 37, 52, 68, 69, 70, 72],
  [4, 29, 45, 46, 47, 57, 65, 68],
  [7, 10, 13, 30, 44, 59, 68, 72],
  [1, 19, 24, 25, 37, 47, 49, 51],
  [5, 7, 9, 35, 38, 41, 49, 61],
  [5, 26, 36, 43, 47, 50, 69, 70],
  [19, 31, 42, 62, 64, 65, 66, 70]], [-338]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet55_ok : packetCheck packet55 = true := by decide +kernel

def packet56 : Packet := ⟨6, [
  [72, 71, 40, 38, 31, 24, 19, 8],
  [72, 61, 60, 55, 45, 38, 24, 4],
  [69, 59, 49, 47, 36, 30, 15, 0],
  [67, 55, 54, 49, 43, 40, 32, 1],
  [69, 68, 67, 52, 44, 37, 10, 7],
  [60, 59, 57, 55, 51, 45, 33, 11],
  [66, 58, 49, 45, 40, 39, 33, 8],
  [66, 59, 52, 46, 33, 25, 14, 10],
  [68, 60, 41, 27, 16, 14, 13, 12],
  [66, 46, 43, 24, 22, 16, 9, 5],
  [72, 63, 54, 42, 28, 23, 21, 1],
  [71, 54, 44, 37, 28, 19, 17, 14],
  [71, 53, 46, 29, 18, 15, 12, 6],
  [70, 58, 45, 42, 41, 37, 27, 4],
  [71, 49, 42, 37, 35, 21, 10, 0],
  [69, 65, 45, 43, 34, 21, 3, 0],
  [60, 58, 57, 56, 51, 45, 29, 5],
  [71, 63, 53, 40, 35, 20, 18, 9],
  [65, 64, 63, 61, 57, 48, 36, 5],
  [72, 51, 38, 25, 18, 11, 8, 6],
  [61, 59, 57, 30, 15, 10, 9, 1],
  [68, 52, 51, 42, 34, 21, 19, 0],
  [69, 66, 64, 63, 62, 44, 27, 16],
  [65, 56, 55, 39, 28, 13, 10, 7],
  [70, 64, 46, 27, 19, 16, 11, 7],
  [67, 62, 50, 39, 33, 11, 4, 1],
  [70, 69, 60, 50, 39, 31, 24, 18],
  [64, 57, 52, 50, 48, 31, 18, 5],
  [68, 52, 44, 41, 36, 31, 29, 6],
  [66, 55, 48, 47, 46, 44, 41, 1],
  [61, 59, 57, 39, 30, 24, 21, 18],
  [70, 65, 62, 56, 50, 31, 13, 9],
  [70, 69, 64, 53, 42, 19, 15, 12],
  [64, 51, 48, 33, 26, 19, 14, 2],
  [72, 56, 54, 53, 39, 32, 25, 12],
  [66, 56, 48, 47, 34, 20, 5, 3],
  [63, 62, 58, 55, 52, 32, 12, 3],
  [67, 38, 34, 29, 22, 9, 8, 7],
  [72, 58, 37, 35, 12, 6, 3, 2],
  [62, 61, 60, 51, 40, 24, 20, 17],
  [56, 29, 23, 20, 17, 6, 2, 1],
  [70, 61, 40, 28, 22, 17, 16, 15],
  [68, 41, 35, 20, 4, 3, 2, 0],
  [68, 43, 27, 26, 25, 15, 7, 4],
  [65, 62, 59, 42, 28, 13, 4, 0],
  [71, 53, 48, 47, 35, 25, 23, 21],
  [67, 65, 63, 37, 34, 31, 23, 11],
  [67, 46, 36, 29, 25, 22, 3, 2],
  [53, 41, 30, 10, 8, 7, 6, 2]], [-238]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet56_ok : packetCheck packet56 = true := by decide +kernel

def packet57 : Packet := ⟨6, [
  [1, 19, 22, 37, 42, 50, 61, 62],
  [1, 7, 12, 13, 21, 35, 64, 68],
  [3, 21, 29, 42, 48, 52, 55, 62],
  [4, 16, 22, 28, 55, 58, 59, 69],
  [9, 10, 11, 44, 51, 54, 57, 70],
  [7, 8, 9, 20, 23, 48, 57, 66],
  [2, 11, 13, 23, 33, 51, 55, 69],
  [6, 8, 26, 37, 46, 53, 68, 69],
  [7, 12, 34, 51, 57, 58, 60, 68],
  [0, 33, 35, 37, 41, 51, 66, 69],
  [5, 8, 27, 39, 46, 53, 64, 70],
  [0, 6, 18, 19, 20, 36, 45, 72],
  [1, 33, 34, 37, 47, 60, 65, 67],
  [3, 6, 11, 16, 22, 43, 50, 65],
  [8, 12, 29, 31, 44, 54, 59, 64],
  [2, 13, 20, 38, 39, 40, 53, 67],
  [4, 14, 15, 16, 24, 44, 67, 72],
  [8, 17, 20, 38, 54, 59, 61, 67],
  [6, 11, 16, 35, 47, 51, 59, 72],
  [4, 7, 10, 11, 18, 35, 44, 70],
  [10, 11, 25, 32, 39, 41, 50, 68],
  [4, 13, 17, 22, 30, 49, 56, 72],
  [5, 25, 34, 38, 41, 52, 63, 71],
  [0, 24, 44, 48, 49, 50, 52, 61],
  [9, 17, 23, 36, 45, 49, 56, 67],
  [5, 7, 21, 27, 32, 33, 45, 63],
  [5, 12, 19, 32, 43, 52, 54, 62],
  [9, 14, 15, 30, 41, 45, 52, 59],
  [6, 13, 14, 15, 19, 24, 40, 69],
  [0, 38, 40, 45, 49, 50, 58, 71],
  [4, 12, 20, 24, 26, 36, 60, 69],
  [13, 16, 19, 25, 33, 34, 47, 66],
  [2, 4, 18, 26, 41, 53, 64, 71],
  [1, 32, 37, 39, 43, 49, 63, 66],
  [2, 29, 33, 36, 56, 57, 58, 71],
  [12, 15, 16, 29, 42, 65, 70, 72],
  [0, 5, 20, 26, 27, 35, 45, 70],
  [9, 19, 29, 30, 51, 63, 66, 70],
  [3, 29, 31, 35, 52, 59, 60, 72],
  [2, 6, 7, 18, 21, 24, 30, 57],
  [17, 25, 40, 54, 61, 63, 65, 68],
  [2, 3, 21, 39, 44, 53, 56, 68],
  [3, 14, 28, 37, 38, 50, 53, 57],
  [0, 21, 32, 41, 47, 54, 61, 64],
  [5, 15, 18, 25, 31, 32, 40, 71],
  [8, 15, 22, 36, 40, 48, 49, 65],
  [1, 9, 14, 17, 38, 61, 62, 63],
  [3, 17, 23, 24, 36, 62, 67, 71],
  [10, 14, 18, 26, 27, 42, 60, 66]], [-402]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet57_ok : packetCheck packet57 = true := by decide +kernel

def packet58 : Packet := ⟨6, [
  [71, 53, 50, 35, 30, 22, 11, 10],
  [71, 65, 60, 59, 51, 37, 8, 4],
  [69, 51, 43, 30, 24, 20, 17, 10],
  [68, 56, 50, 44, 17, 14, 13, 3],
  [63, 62, 61, 28, 21, 18, 15, 2],
  [65, 64, 63, 52, 49, 24, 15, 6],
  [70, 61, 59, 49, 39, 21, 17, 3],
  [66, 64, 46, 35, 26, 19, 4, 3],
  [65, 60, 38, 21, 15, 14, 12, 4],
  [72, 39, 37, 35, 31, 21, 6, 3],
  [67, 64, 45, 33, 26, 19, 8, 2],
  [72, 66, 54, 53, 52, 36, 27, 0],
  [71, 39, 38, 35, 25, 12, 7, 5],
  [69, 66, 61, 56, 50, 29, 22, 7],
  [64, 60, 43, 41, 28, 18, 13, 8],
  [70, 59, 52, 34, 33, 32, 19, 5],
  [68, 58, 57, 56, 48, 28, 5, 0],
  [64, 55, 52, 34, 18, 13, 11, 5],
  [66, 61, 56, 37, 25, 21, 13, 0],
  [68, 65, 62, 61, 54, 37, 28, 2],
  [62, 61, 47, 40, 33, 31, 22, 4],
  [68, 59, 55, 50, 42, 23, 16, 0],
  [67, 47, 38, 34, 31, 20, 9, 1],
  [72, 48, 28, 24, 23, 22, 20, 11],
  [63, 55, 49, 36, 27, 23, 16, 5],
  [67, 65, 51, 45, 40, 39, 27, 9],
  [67, 60, 53, 40, 29, 20, 18, 10],
  [63, 58, 57, 42, 31, 27, 20, 13],
  [66, 59, 58, 57, 53, 48, 32, 3],
  [72, 34, 32, 27, 23, 22, 14, 1],
  [68, 60, 52, 48, 46, 36, 12, 3],
  [59, 56, 53, 47, 39, 38, 25, 6],
  [70, 68, 54, 46, 31, 19, 8, 1],
  [71, 40, 35, 33, 29, 23, 9, 6],
  [70, 43, 39, 36, 16, 15, 14, 1],
  [60, 57, 56, 43, 30, 7, 2, 0],
  [72, 67, 52, 46, 45, 37, 27, 2],
  [63, 53, 43, 42, 21, 9, 6, 2],
  [69, 43, 41, 37, 20, 13, 12, 0],
  [70, 66, 65, 54, 51, 48, 42, 15],
  [55, 47, 32, 18, 11, 9, 7, 4],
  [70, 69, 51, 33, 28, 19, 16, 4],
  [69, 58, 44, 35, 34, 22, 19, 15],
  [72, 51, 40, 31, 25, 18, 11, 8],
  [67, 57, 54, 47, 41, 40, 32, 1],
  [64, 57, 50, 36, 32, 24, 23, 7],
  [71, 63, 58, 55, 34, 11, 10, 9],
  [69, 55, 49, 48, 36, 10, 5, 1],
  [62, 58, 54, 46, 45, 30, 12, 6]], [-174]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma packet58_ok : packetCheck packet58 = true := by decide +kernel

def certificates : List Packet := [packet01, packet02, packet03, packet04, packet05, packet06, packet07, packet08, packet09, packet10, packet11, packet12, packet13, packet14, packet15, packet16, packet17, packet18, packet19, packet20, packet21, packet22, packet23, packet24, packet25, packet26, packet27, packet28, packet29, packet30, packet31, packet32, packet33, packet34, packet35, packet36, packet37, packet38, packet39, packet40, packet41, packet42, packet43, packet44, packet45, packet46, packet47, packet48, packet49, packet50, packet51, packet52, packet53, packet54, packet55, packet56, packet57, packet58]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma baseParameters :
    verifies (possibleKeys (certificates.flatMap Packet.keys)) baseRows = true := by decide +kernel

lemma all_packets : ∀ p ∈ certificates, packetCheck p = true := by
  unfold certificates
  apply check_cons packet01_ok
  apply check_cons packet02_ok
  apply check_cons packet03_ok
  apply check_cons packet04_ok
  apply check_cons packet05_ok
  apply check_cons packet06_ok
  apply check_cons packet07_ok
  apply check_cons packet08_ok
  apply check_cons packet09_ok
  apply check_cons packet10_ok
  apply check_cons packet11_ok
  apply check_cons packet12_ok
  apply check_cons packet13_ok
  apply check_cons packet14_ok
  apply check_cons packet15_ok
  apply check_cons packet16_ok
  apply check_cons packet17_ok
  apply check_cons packet18_ok
  apply check_cons packet19_ok
  apply check_cons packet20_ok
  apply check_cons packet21_ok
  apply check_cons packet22_ok
  apply check_cons packet23_ok
  apply check_cons packet24_ok
  apply check_cons packet25_ok
  apply check_cons packet26_ok
  apply check_cons packet27_ok
  apply check_cons packet28_ok
  apply check_cons packet29_ok
  apply check_cons packet30_ok
  apply check_cons packet31_ok
  apply check_cons packet32_ok
  apply check_cons packet33_ok
  apply check_cons packet34_ok
  apply check_cons packet35_ok
  apply check_cons packet36_ok
  apply check_cons packet37_ok
  apply check_cons packet38_ok
  apply check_cons packet39_ok
  apply check_cons packet40_ok
  apply check_cons packet41_ok
  apply check_cons packet42_ok
  apply check_cons packet43_ok
  apply check_cons packet44_ok
  apply check_cons packet45_ok
  apply check_cons packet46_ok
  apply check_cons packet47_ok
  apply check_cons packet48_ok
  apply check_cons packet49_ok
  apply check_cons packet50_ok
  apply check_cons packet51_ok
  apply check_cons packet52_ok
  apply check_cons packet53_ok
  apply check_cons packet54_ok
  apply check_cons packet55_ok
  apply check_cons packet56_ok
  apply check_cons packet57_ok
  apply check_cons packet58_ok
  simp

theorem progression {W : Finset ℤ} {a d : ℤ} (hw : W.card = 65)
    (hr : ∀ w ∈ W, w % 4 = 1)
    (hfit : ∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = a + d * i) :
    ∃ D ⊆ W, D.card = 8 ∧ AddDissociated (D : Set ℤ) := by
  obtain ⟨ha, hd, hd0⟩ := step_constraints hw hr hfit
  exact dense_progression baseRows 3 certificates baseCover baseParameters all_packets hw ha hd hd0 hfit

end Erdos963W65Progressions

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro W a d hw hr hfit
  exact Erdos963W65Progressions.progression hw hr hfit
