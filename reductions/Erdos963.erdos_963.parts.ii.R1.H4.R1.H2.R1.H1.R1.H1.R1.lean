import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1

/-! A concentration bound for individual residue classes and the remaining mixed case. -/
namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1

open Finset

/-- Bounds on a single residue class in a set with no dissociated eight-set. -/
def H1 : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) →
    (∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) →
    ∀ r : ℤ, r % 4 = 1 →
      (W.filter (fun x => x % 8 = r % 8)).card ≤ 52 ∧
      ((∃ u ∈ W, u % 16 = (r + 8) % 16) →
        (W.filter (fun x => x % 16 = r % 16)).card ≤ 26)

/-- Eight dissociated points in a set whose pair sums have at most two
unordered representations by distinct elements. -/
def H2 : Prop :=
  ∀ S : Finset ℤ, S.card = 63 → (∀ x ∈ S, x % 4 = 1) →
    (∀ t : ℤ, ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = t)).card ≤ 4) →
    ∃ D ⊆ S, D.card = 8 ∧ AddDissociated (D : Set ℤ)

/-- The mixed configurations that remain after residue, pair-sum and interval bounds. -/
def H3 : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) → W.card = 65 →
    (∀ r ∈ ({1, 5} : Finset ℤ),
      13 ≤ (W.filter (fun x => x % 8 = r)).card ∧
      (W.filter (fun x => x % 8 = r)).card ≤ 52) →
    (∀ r ∈ ({1, 5, 9, 13} : Finset ℤ), (∃ u ∈ W, u % 16 = (r + 8) % 16) →
      (W.filter (fun x => x % 16 = r)).card ≤ 26) →
    (∀ S ⊆ W, S.card = 63 → ∃ t : ℤ,
      4 < ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = t)).card) →
    (∀ E ⊆ W, E.card = 8 →
      (∀ T ⊆ E, ∀ U ⊆ E, Disjoint T U → T.card = U.card → T.sum id = U.sum id → T = U) →
      ∀ c : ℤ, 4 * |c| ≤ ∑ x ∈ E, |x - c|) →
    (∀ a d : ℤ, ¬ (∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = a + d * i)) →
    ∃ D ⊆ W, D.card = 8 ∧ AddDissociated (D : Set ℤ)

/-- A 65-element subset of an arbitrary 73-term integer arithmetic progression. -/
def H4 : Prop :=
  ∀ (W : Finset ℤ) (a d : ℤ), W.card = 65 → (∀ w ∈ W, w % 4 = 1) →
    (∀ w ∈ W, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 72 ∧ w = a + d * i) →
    ∃ D ⊆ W, D.card = 8 ∧ AddDissociated (D : Set ℤ)

/-- The absolute-deviation criterion for affine dissociation, here for signed
integers in the class one modulo four. The center argument also appears in the
Erdős 963 research note on graded pivot certificates. -/
lemma collision_budget {E : Finset ℤ} (hr : ∀ x ∈ E, x % 4 = 1)
    (hbad : ¬ AddDissociated (E : Set ℤ))
    (haff : ∀ T ⊆ E, ∀ U ⊆ E, Disjoint T U → T.card = U.card → T.sum id = U.sum id → T = U)
    (c : ℤ) : 4 * |c| ≤ ∑ x ∈ E, |x - c| := by
  obtain ⟨T, U, hT, hU, hd, hne, hs⟩ := not_addDissociated_iff_exists_disjoint.mp hbad
  rw [coe_subset] at hT hU
  have hm (S : Finset ℤ) (hS : S ⊆ E) : (∑ x ∈ S, x) ≡ (S.card : ℤ) [ZMOD 4] := by
    simpa using Int.ModEq.sum (s := S) (f := id) (g := fun _ => (1 : ℤ))
      (fun x hx => show x ≡ 1 [ZMOD 4] from hr x (hS hx))
  have hc := (hm T hT).symm.trans (hs ▸ hm U hU)
  change (T.card : ℤ) % 4 = (U.card : ℤ) % 4 at hc
  have hdiff : T.card ≠ U.card := fun h => hne (haff T hT U hU hd h hs)
  have hfour : (4 : ℤ) ≤ |(T.card : ℤ) - U.card| := by
    by_cases hsign : 0 ≤ (T.card : ℤ) - U.card
    · rw [abs_of_nonneg hsign]; omega
    · rw [abs_of_neg (lt_of_not_ge hsign)]; omega
  have hid : ((T.card : ℤ) - U.card) * c = (∑ x ∈ U, (x - c)) - ∑ x ∈ T, (x - c) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hs]
    ring
  calc
    4 * |c| ≤ |(T.card : ℤ) - U.card| * |c| := mul_le_mul_of_nonneg_right hfour (abs_nonneg _)
    _ = |(∑ x ∈ U, (x - c)) - ∑ x ∈ T, (x - c)| := by rw [← abs_mul, hid]
    _ ≤ |∑ x ∈ U, (x - c)| + |∑ x ∈ T, (x - c)| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (∑ x ∈ U, (x - c)) (-(∑ x ∈ T, (x - c)))
    _ ≤ (∑ x ∈ U, |x - c|) + ∑ x ∈ T, |x - c| :=
      add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x ∈ E, |x - c| := by
      rw [← sum_union hd.symm]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hU hT) (fun _ _ _ => abs_nonneg _)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro hcon hsparse hmixed hprogression W hW hnone
  by_contra hbig
  obtain ⟨X, hXW, hcard⟩ := exists_subset_card_eq (show 65 ≤ W.card by omega)
  have hres : ∀ x ∈ X, x % 4 = 1 := fun x hx => hW x (hXW hx)
  have hno : ∀ D ⊆ X, D.card = 8 → ¬ AddDissociated (D : Set ℤ) :=
    fun D hD => hnone D (hD.trans hXW)
  have caps := hcon X hres hno
  have cap1 := (caps 1 (by decide)).1
  have cap5 := (caps 5 (by decide)).1
  norm_num at cap1 cap5
  have other : X.filter (fun x => ¬ x % 8 = 1) = X.filter (fun x => x % 8 = 5) := by
    ext x
    simp only [mem_filter]
    constructor <;> rintro ⟨hx, hm⟩ <;> have := hres x hx <;> exact ⟨hx, by omega⟩
  have count := card_filter_add_card_filter_not (s := X) (fun x => x % 8 = 1)
  rw [other, hcard] at count
  obtain ⟨D, hDX, hDc, hDd⟩ := hmixed X hres hcard (by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> omega) (by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    have hr4 : r % 4 = 1 := by rcases hr with rfl | rfl | rfl | rfl <;> decide
    have hr16 : r % 16 = r := by rcases hr with rfl | rfl | rfl | rfl <;> decide
    simpa only [hr16] using (caps r hr4).2) (by
    intro S hSX hSc
    by_contra! hsmall
    obtain ⟨D, hDS, hDc, hDd⟩ := hsparse S hSc (fun x hx => hres x (hSX hx)) hsmall
    exact hno D (hDS.trans hSX) hDc hDd) (by
    intro E hEX hEc haff c
    exact collision_budget (fun x hx => hres x (hEX hx)) (hno E hEX hEc) haff c) (by
    intro a d hfit
    obtain ⟨D, hDX, hDc, hd⟩ := hprogression X a d hcard hres hfit
    exact hno D hDX hDc hd)
  exact hno D hDX hDc hDd

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1
