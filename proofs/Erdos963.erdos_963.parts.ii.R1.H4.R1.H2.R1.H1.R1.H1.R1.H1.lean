import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Affine extraction through six points is reused from the merged W33 proof by
@jleguina, including the original lemmas by @dasante78 in PR 11523.
Source blob c0034f03184492055084a5ccf96a64a49ce1201a.
The new bounds for seven and eight points and the residue-class argument follow. -/

open Finset
namespace Erdos963W65
def Aff (M : Finset ℤ) : Prop :=
  ∀ T ⊆ M, ∀ S ⊆ M, Disjoint T S → T.card = S.card → T.sum id = S.sum id → T = S
lemma aff_of_card_le_three {M : Finset ℤ} (hM : M.card ≤ 3) : Aff M := by
  intro T hT S hS hdisj hc hsum
  have hle : T.card + S.card ≤ M.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hT hS)
  by_cases h0 : T.card = 0
  · rw [card_eq_zero.mp h0, card_eq_zero.mp (by omega : S.card = 0)]
  · have h1 : T.card = 1 := by omega
    obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
    simp only [sum_singleton, id_eq] at hsum
    rw [hsum]
lemma Aff.mono {M N : Finset ℤ} (h : M ⊆ N) (hN : Aff N) : Aff M :=
  fun T hT S hS hd hc hs => hN T (hT.trans h) S (hS.trans h) hd hc hs
lemma mod_two_split {x r q : ℤ} (h : x ≡ r [ZMOD q]) :
    (x ≡ r [ZMOD 2 * q]) ∨ (x ≡ r + q [ZMOD 2 * q]) := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  by_cases hk0 : k % 2 = 0
  · left
    refine Int.modEq_iff_dvd.mpr ⟨-(k / 2), ?_⟩
    have he : k = 2 * (k / 2) := by omega
    rw [show r - x = -(x - r) by ring, hk]
    nth_rw 1 [he]
    ring
  · right
    refine Int.modEq_iff_dvd.mpr ⟨-(k / 2), ?_⟩
    have he : k = 2 * (k / 2) + 1 := by omega
    rw [show r + q - x = q - (x - r) by ring, hk]
    nth_rw 1 [he]
    ring
lemma two_adic_split {X : Finset ℤ} (hX : 2 ≤ X.card) :
    ∃ (X₀ X₁ : Finset ℤ) (q r : ℤ), 0 < q ∧ X₀ ⊆ X ∧ X₁ ⊆ X ∧ Disjoint X₀ X₁ ∧
      X₀ ∪ X₁ = X ∧ X₀.Nonempty ∧ X₁.Nonempty ∧ X₁.card ≤ X₀.card ∧
      (∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) ∧ (∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q]) := by
  classical
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := one_lt_card.mp (show 1 < X.card by omega)
  let bad (m : ℕ) : Prop := ¬ (∀ x ∈ X, x ≡ x₀ [ZMOD (2 : ℤ) ^ m])
  have hex : ∃ m, bad m := by
    refine ⟨(x₀ - x₁).natAbs, ?_⟩
    intro hall
    have hd := (hall x₁ hx₁).dvd
    have hd' : (2 : ℕ) ^ (x₀ - x₁).natAbs ∣ (x₀ - x₁).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hp : 0 < (x₀ - x₁).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hle := Nat.le_of_dvd hp hd'
    have hlt : (x₀ - x₁).natAbs < 2 ^ (x₀ - x₁).natAbs := Nat.lt_two_pow_self
    omega
  let m := Nat.find hex
  have hm0 : 0 < m := by
    by_contra h
    have hm : m = 0 := by omega
    have hf : bad m := Nat.find_spec hex
    rw [hm] at hf
    exact hf (fun x _ ↦ by simp [Int.ModEq])
  let q : ℤ := (2 : ℤ) ^ (m - 1)
  have hq : 0 < q := by positivity
  have hXq : ∀ x ∈ X, x ≡ x₀ [ZMOD q] := by
    by_contra hh
    exact Nat.find_min hex (show m - 1 < m by omega) hh
  have hnot : ¬ (∀ x ∈ X, x ≡ x₀ [ZMOD 2 * q]) := by
    have hpow : 2 * q = (2 : ℤ) ^ m := by
      dsimp only [q]
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow]
    exact Nat.find_spec hex
  let A := X.filter (fun x ↦ x ≡ x₀ [ZMOD 2 * q])
  let B := X.filter (fun x ↦ ¬ (x ≡ x₀ [ZMOD 2 * q]))
  have hA : A ⊆ X := filter_subset _ _
  have hB : B ⊆ X := filter_subset _ _
  have hdisj : Disjoint A B := disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
  have hunion : A ∪ B = X := filter_union_filter_not_eq _ _
  have hAne : A.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, Int.ModEq.refl _⟩⟩
  have hBne : B.Nonempty := by
    push Not at hnot
    obtain ⟨y, hyX, hyn⟩ := hnot
    exact ⟨y, mem_filter.mpr ⟨hyX, hyn⟩⟩
  have hAmod : ∀ x ∈ A, x ≡ x₀ [ZMOD 2 * q] := fun x hx ↦ (mem_filter.mp hx).2
  have hBmod : ∀ x ∈ B, x ≡ x₀ + q [ZMOD 2 * q] := fun x hx ↦
    (mod_two_split (hXq x (hB hx))).resolve_left (mem_filter.mp hx).2
  by_cases hle : B.card ≤ A.card
  · exact ⟨A, B, q, x₀, hq, hA, hB, hdisj, hunion, hAne, hBne, hle, hAmod, hBmod⟩
  · refine ⟨B, A, q, x₀ + q, hq, hB, hA, hdisj.symm, by rw [union_comm, hunion],
      hBne, hAne, by omega, hBmod, ?_⟩
    intro x hx
    exact (hAmod x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
lemma subset_sum_congr {F T : Finset ℤ} (hT : T ⊆ F) {q r : ℤ}
    (hF : ∀ x ∈ F, x ≡ r [ZMOD q]) : T.sum id ≡ (T.card : ℤ) * r [ZMOD q] := by
  simpa using (Int.ModEq.sum (s := T) (f := id) (g := fun _ ↦ r)
    (fun x hx ↦ hF x (hT hx)))
lemma split_parity {A B : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (hA : ∀ x ∈ A, x ≡ r [ZMOD 2 * q]) (hB : ∀ x ∈ B, x ≡ r + q [ZMOD 2 * q]) :
    Disjoint A B ∧
    ∀ T ⊆ A ∪ B, ∀ S ⊆ A ∪ B, T.card = S.card → T.sum id = S.sum id →
      (T ∩ B).card % 2 = (S ∩ B).card % 2 := by
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    have h := (hA x hxA).symm.trans (hB x hxB)
    obtain ⟨k, hk⟩ := h.dvd
    have : q = 2 * q * k := by linarith
    have : 2 * k = 1 := mul_left_cancel₀ (ne_of_gt hq) (by linarith)
    omega
  refine ⟨hAB, ?_⟩
  have hdecomp : ∀ U ⊆ A ∪ B,
      U.sum id ≡ (U.card : ℤ) * r + ((U ∩ B).card : ℤ) * q [ZMOD 2 * q] := by
    intro U hU
    have he : (U ∩ A) ∪ (U ∩ B) = U := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hz
        rcases mem_union.mp (hU hz) with h1 | h1
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, h1⟩
    have hd : Disjoint (U ∩ A) (U ∩ B) := hAB.mono inter_subset_right inter_subset_right
    have hsumU : U.sum id = (U ∩ A).sum id + (U ∩ B).sum id := by
      rw [← sum_union hd, he]
    have hcardU : U.card = (U ∩ A).card + (U ∩ B).card := by
      rw [← card_union_of_disjoint hd, he]
    have h1 := subset_sum_congr (inter_subset_right : U ∩ A ⊆ A) hA
    have h2 := subset_sum_congr (inter_subset_right : U ∩ B ⊆ B) hB
    have h3 := h1.add h2
    rw [← hsumU] at h3
    convert h3 using 1
    rw [hcardU]
    push_cast
    ring
  intro T hT S hS hc hsum
  have h1 := (hdecomp T hT).symm.trans (hsum ▸ hdecomp S hS)
  rw [hc] at h1
  have h2 := Int.ModEq.add_left_cancel' ((S.card : ℤ) * r) h1
  obtain ⟨k, hk⟩ := h2.dvd
  have hmul : ((S ∩ B).card : ℤ) - ((T ∩ B).card : ℤ) = 2 * k := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    linarith
  omega
lemma aff_insert_of_split {F : Finset ℤ} {a q r : ℤ} (hq : 0 < q)
    (hF : ∀ x ∈ F, x ≡ r [ZMOD 2 * q]) (hA : a ≡ r + q [ZMOD 2 * q]) (haff : Aff F) :
    a ∉ F ∧ Aff (insert a F) := by
  have hB : ∀ x ∈ ({a} : Finset ℤ), x ≡ r + q [ZMOD 2 * q] := by
    intro x hx; rw [mem_singleton.mp hx]; exact hA
  obtain ⟨hdisj, hpar⟩ := split_parity hq hF hB
  have hna : a ∉ F := fun hm ↦ disjoint_left.mp hdisj hm (mem_singleton_self a)
  refine ⟨hna, ?_⟩
  intro T hT S hS hTS hc hsum
  have hU : insert a F = F ∪ {a} := by rw [union_comm, singleton_union]
  rw [hU] at hT hS
  have hp := hpar T hT S hS hc hsum
  have hle : (T ∩ {a}).card + (S ∩ {a}).card ≤ 1 := by
    rw [← card_union_of_disjoint (hTS.mono inter_subset_left inter_subset_left)]
    exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by simp)
  have hT0 : (T ∩ {a}).card = 0 := by omega
  have hS0 : (S ∩ {a}).card = 0 := by omega
  have hTa : a ∉ T := by
    intro hm
    have : a ∈ T ∩ {a} := mem_inter.mpr ⟨hm, mem_singleton_self a⟩
    rw [card_eq_zero.mp hT0] at this
    exact notMem_empty a this
  have hSa : a ∉ S := by
    intro hm
    have : a ∈ S ∩ {a} := mem_inter.mpr ⟨hm, mem_singleton_self a⟩
    rw [card_eq_zero.mp hS0] at this
    exact notMem_empty a this
  have hT' : T ⊆ F := fun x hx ↦
    (mem_union.mp (hT hx)).resolve_right (fun h ↦ hTa (mem_singleton.mp h ▸ hx))
  have hS' : S ⊆ F := fun x hx ↦
    (mem_union.mp (hS hx)).resolve_right (fun h ↦ hSa (mem_singleton.mp h ▸ hx))
  exact haff T hT' S hS' hTS hc hsum
lemma exists_aff_four {X : Finset ℤ} (hX : 5 ≤ X.card) :
    ∃ D ⊆ X, D.card = 4 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (show 3 ≤ X₀.card by omega)
  obtain ⟨a, ha⟩ := hX₁ne
  obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha)
    (aff_of_card_le_three (by omega))
  exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
    by rw [card_insert_of_notMem hna, hFc], haff⟩
lemma sorted_list_strict {M : Finset ℤ} :
    (M.sort (· ≤ ·)).length = M.card ∧
    (M.sort (· ≤ ·)).Pairwise (· < ·) ∧
    ∀ x, x ∈ M.sort (· ≤ ·) ↔ x ∈ M := by
  refine ⟨length_sort (· ≤ ·), ?_, fun x ↦ mem_sort (· ≤ ·)⟩
  have hp := pairwise_sort M (· ≤ ·)
  have hnd := sort_nodup M (· ≤ ·)
  exact (hp.and hnd).imp (fun h ↦ lt_of_le_of_ne h.1 h.2)
lemma finset_card_three_sorted {M : Finset ℤ} (hM : M.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ M = {a, b, c} := by
  obtain ⟨hlen, hp, hmem⟩ := sorted_list_strict (M := M)
  rw [hM] at hlen
  match hl : M.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    refine ⟨a, b, c, hp.1.1, hp.2.1, ?_⟩
    ext x
    rw [← hmem]
    simp [List.mem_cons]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen
lemma finset_card_four_sorted {M : Finset ℤ} (hM : M.card = 4) :
    ∃ a b c d : ℤ, a < b ∧ b < c ∧ c < d ∧ M = {a, b, c, d} := by
  obtain ⟨hlen, hp, hmem⟩ := sorted_list_strict (M := M)
  rw [hM] at hlen
  match hl : M.sort (· ≤ ·) with
  | [a, b, c, d] =>
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    refine ⟨a, b, c, d, hp.1.1, hp.2.1.1, hp.2.2.1, ?_⟩
    ext x
    rw [← hmem]
    simp [List.mem_cons]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen
lemma aff_four_iff {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Aff ({a, b, c, d} : Finset ℤ) ↔ a + d ≠ b + c := by
  constructor
  · intro haff heq
    have hdisj : Disjoint ({a, d} : Finset ℤ) ({b, c} : Finset ℤ) := by
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1 hx2
      omega
    have hT : ({a, d} : Finset ℤ) ⊆ {a, b, c, d} := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hS : ({b, c} : Finset ℤ) ⊆ {a, b, c, d} := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hc : ({a, d} : Finset ℤ).card = ({b, c} : Finset ℤ).card := by
      rw [card_pair (by omega), card_pair (by omega)]
    have hs : ({a, d} : Finset ℤ).sum id = ({b, c} : Finset ℤ).sum id := by
      rw [sum_pair (by omega), sum_pair (by omega)]
      simpa using heq
    have hEq := haff _ hT _ hS hdisj hc hs
    have ha : a ∈ ({b, c} : Finset ℤ) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at ha
    omega
  · intro hne T hT S hS hdisj hc hsum
    have hMcard : ({a, b, c, d} : Finset ℤ).card = 4 := by
      simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega,
        show b ≠ c by omega, show b ≠ d by omega, show c ≠ d by omega]
    have hle : T.card + S.card ≤ 4 := by
      rw [← card_union_of_disjoint hdisj, ← hMcard]
      exact card_le_card (union_subset hT hS)
    by_cases h0 : T.card = 0
    · rw [card_eq_zero.mp h0, card_eq_zero.mp (by omega : S.card = 0)]
    by_cases h1 : T.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
      simp only [sum_singleton, id_eq] at hsum
      rw [hsum]
    · have h2T : T.card = 2 := by omega
      have h2S : S.card = 2 := by omega
      obtain ⟨x₁, x₂, hxne, rfl⟩ := card_eq_two.mp h2T
      obtain ⟨y₁, y₂, hyne, rfl⟩ := card_eq_two.mp h2S
      have hx₁ : x₁ ∈ ({a, b, c, d} : Finset ℤ) := hT (by simp)
      have hx₂ : x₂ ∈ ({a, b, c, d} : Finset ℤ) := hT (by simp)
      have hy₁ : y₁ ∈ ({a, b, c, d} : Finset ℤ) := hS (by simp)
      have hy₂ : y₂ ∈ ({a, b, c, d} : Finset ℤ) := hS (by simp)
      have hd11 : x₁ ≠ y₁ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₁ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd12 : x₁ ≠ y₂ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₁ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd21 : x₂ ≠ y₁ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₂ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd22 : x₂ ≠ y₂ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₂ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      rw [sum_pair hxne, sum_pair hyne] at hsum
      simp only [id_eq] at hsum
      simp only [mem_insert, mem_singleton] at hx₁ hx₂ hy₁ hy₂
      exfalso
      rcases hx₁ with rfl | rfl | rfl | rfl <;>
        rcases hx₂ with rfl | rfl | rfl | rfl <;>
        rcases hy₁ with rfl | rfl | rfl | rfl <;>
        rcases hy₂ with rfl | rfl | rfl | rfl <;>
        omega
lemma aff_neg {M : Finset ℤ} (hM : Aff M) : Aff (M.image Neg.neg) := by
  intro T hT S hS hdisj hc hsum
  have hinj : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
  let T' := T.image Neg.neg
  let S' := S.image Neg.neg
  have hT' : T' ⊆ M := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hT hy)
    simpa using hz
  have hS' : S' ⊆ M := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hS hy)
    simpa using hz
  have hd' : Disjoint T' S' := by
    rw [disjoint_left]
    intro x hxT hxS
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hxT
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hxS
    have : y = z := neg_injective hzy.symm
    exact disjoint_left.mp hdisj hy (this ▸ hz)
  have hc' : T'.card = S'.card := by
    simp only [T', S', card_image_of_injective _ hinj, hc]
  have hs' : T'.sum id = S'.sum id := by
    simp only [T', S', sum_image (fun _ _ _ _ h ↦ hinj h), id_eq]
    have h1 : (∑ x ∈ T, -x) = -(∑ x ∈ T, x) := sum_neg_distrib (f := fun x : ℤ ↦ x)
    have h2 : (∑ x ∈ S, -x) = -(∑ x ∈ S, x) := sum_neg_distrib (f := fun x : ℤ ↦ x)
    change (∑ x ∈ T, x) = (∑ x ∈ S, x) at hsum
    omega
  have heq := hM T' hT' S' hS' hd' hc' hs'
  ext x
  have : -x ∈ T' ↔ -x ∈ S' := by rw [heq]
  simp only [T', S', mem_image] at this
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := this.mp ⟨x, hx, rfl⟩
    exact (neg_injective hyx) ▸ hy
  · intro hx
    obtain ⟨y, hy, hyx⟩ := this.mpr ⟨x, hx, rfl⟩
    exact (neg_injective hyx) ▸ hy
lemma aff_union_of_split_le_three {T₀ T₁ : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ T₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ T₁, y ≡ r + q [ZMOD 2 * q])
    (hc0 : T₀.card ≤ 3) (hc1 : T₁.card ≤ 3)
    (hdiff : ∀ x ∈ T₀, ∀ x' ∈ T₀, x ≠ x' → ∀ y ∈ T₁, ∀ y' ∈ T₁, y ≠ y' → |x - x'| ≠ |y - y'|)
    (hsum : ∀ x ∈ T₀, ∀ x' ∈ T₀, x ≠ x' → ∀ y ∈ T₁, ∀ y' ∈ T₁, y ≠ y' → x + x' ≠ y + y') :
    Disjoint T₀ T₁ ∧ Aff (T₀ ∪ T₁) := by
  obtain ⟨hdisj, hpar⟩ := split_parity hq h0 h1
  refine ⟨hdisj, ?_⟩
  intro U hU V hV hUV hc hs
  have hp := hpar U hU V hV hc hs
  have hsplit : ∀ W ⊆ T₀ ∪ T₁, W.card = (W ∩ T₀).card + (W ∩ T₁).card ∧
      W.sum id = (W ∩ T₀).sum id + (W ∩ T₁).sum id := by
    intro W hW
    have he : (W ∩ T₀) ∪ (W ∩ T₁) = W := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        rcases mem_union.mp (hW hz) with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
    have hd := hdisj.mono (inter_subset_right (s₁ := W)) (inter_subset_right (s₁ := W))
    exact ⟨by rw [← card_union_of_disjoint hd, he], by rw [← sum_union hd, he]⟩
  obtain ⟨hUc, hUs⟩ := hsplit U hU
  obtain ⟨hVc, hVs⟩ := hsplit V hV
  have hle0 : (U ∩ T₀).card + (V ∩ T₀).card ≤ T₀.card := by
    rw [← card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hle1 : (U ∩ T₁).card + (V ∩ T₁).card ≤ T₁.card := by
    rw [← card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  by_cases hcard0 : U.card = 0
  · rw [card_eq_zero.mp hcard0, card_eq_zero.mp (by omega : V.card = 0)]
  by_cases hcard1 : U.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hcard1
    obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : V.card = 1)
    simp only [sum_singleton, id_eq] at hs
    rw [hs]
  · have hcard2 : U.card = 2 := by omega
    exfalso
    by_cases hu1 : (U ∩ T₁).card = 1
    · have hv1 : (V ∩ T₁).card = 1 := by omega
      have hu0 : (U ∩ T₀).card = 1 := by omega
      have hv0 : (V ∩ T₀).card = 1 := by omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hu0
      obtain ⟨x', hx'⟩ := card_eq_one.mp hv0
      obtain ⟨y, hy⟩ := card_eq_one.mp hu1
      obtain ⟨y', hy'⟩ := card_eq_one.mp hv1
      have hxU : x ∈ U ∩ T₀ := hx ▸ mem_singleton_self x
      have hx'V : x' ∈ V ∩ T₀ := hx' ▸ mem_singleton_self x'
      have hyU : y ∈ U ∩ T₁ := hy ▸ mem_singleton_self y
      have hy'V : y' ∈ V ∩ T₁ := hy' ▸ mem_singleton_self y'
      have hxx' : x ≠ x' := fun h ↦
        disjoint_left.mp hUV (mem_inter.mp hxU).1 (h ▸ (mem_inter.mp hx'V).1)
      have hyy' : y ≠ y' := fun h ↦
        disjoint_left.mp hUV (mem_inter.mp hyU).1 (h ▸ (mem_inter.mp hy'V).1)
      rw [hx, hy] at hUs
      rw [hx', hy'] at hVs
      simp only [sum_singleton, id_eq] at hUs hVs hs
      have heq : x - x' = -(y - y') := by omega
      exact hdiff x (mem_inter.mp hxU).2 x' (mem_inter.mp hx'V).2 hxx'
        y (mem_inter.mp hyU).2 y' (mem_inter.mp hy'V).2 hyy' (by rw [heq, abs_neg])
    · by_cases hu2 : (U ∩ T₁).card = 0
      · have hv1 : (V ∩ T₁).card = 2 := by omega
        have hu0 : (U ∩ T₀).card = 2 := by omega
        have hv0 : (V ∩ T₀).card = 0 := by omega
        obtain ⟨x, x', hxx', hx⟩ := card_eq_two.mp hu0
        obtain ⟨y, y', hyy', hy⟩ := card_eq_two.mp hv1
        have hx0 : x ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x ∈ ({x, x'} : Finset ℤ)))).2
        have hx'0 : x' ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x' ∈ ({x, x'} : Finset ℤ)))).2
        have hy1 : y ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y ∈ ({y, y'} : Finset ℤ)))).2
        have hy'1 : y' ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y' ∈ ({y, y'} : Finset ℤ)))).2
        rw [hx, card_eq_zero.mp hu2, sum_pair hxx', sum_empty, add_zero] at hUs
        rw [hy, card_eq_zero.mp hv0, sum_pair hyy', sum_empty, zero_add] at hVs
        simp only [id_eq] at hUs hVs hs
        exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
      · have hu1' : (U ∩ T₁).card = 2 := by omega
        have hv1 : (V ∩ T₁).card = 0 := by omega
        have hu0 : (U ∩ T₀).card = 0 := by omega
        have hv0 : (V ∩ T₀).card = 2 := by omega
        obtain ⟨x, x', hxx', hx⟩ := card_eq_two.mp hv0
        obtain ⟨y, y', hyy', hy⟩ := card_eq_two.mp hu1'
        have hx0 : x ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x ∈ ({x, x'} : Finset ℤ)))).2
        have hx'0 : x' ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x' ∈ ({x, x'} : Finset ℤ)))).2
        have hy1 : y ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y ∈ ({y, y'} : Finset ℤ)))).2
        have hy'1 : y' ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y' ∈ ({y, y'} : Finset ℤ)))).2
        rw [hy, card_eq_zero.mp hu0, sum_pair hyy', sum_empty, zero_add] at hUs
        rw [hx, card_eq_zero.mp hv1, sum_pair hxx', sum_empty, add_zero] at hVs
        simp only [id_eq] at hUs hVs hs
        exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
lemma pair_diff_sum_three {x y z u v : ℤ} (h1 : x < y) (h2 : y < z)
    (hu : u ∈ ({x, y, z} : Finset ℤ)) (hv : v ∈ ({x, y, z} : Finset ℤ)) (hne : u ≠ v) :
    (|u - v| = y - x ∨ |u - v| = z - y ∨ |u - v| = z - x) ∧
    (u + v = x + y ∨ u + v = x + z ∨ u + v = y + z) := by
  simp only [mem_insert, mem_singleton] at hu hv
  have hxy : |x - y| = y - x := by rw [abs_of_nonpos (by omega)]; ring
  have hyx : |y - x| = y - x := abs_of_nonneg (by omega)
  have hxz : |x - z| = z - x := by rw [abs_of_nonpos (by omega)]; ring
  have hzx : |z - x| = z - x := abs_of_nonneg (by omega)
  have hyz : |y - z| = z - y := by rw [abs_of_nonpos (by omega)]; ring
  have hzy : |z - y| = z - y := abs_of_nonneg (by omega)
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    exact ⟨by omega, by omega⟩
lemma pair_diff_sum_two {x y u v : ℤ} (h1 : x < y)
    (hu : u ∈ ({x, y} : Finset ℤ)) (hv : v ∈ ({x, y} : Finset ℤ)) (hne : u ≠ v) :
    |u - v| = y - x ∧ u + v = x + y := by
  simp only [mem_insert, mem_singleton] at hu hv
  have hxy : |x - y| = y - x := by rw [abs_of_nonpos (by omega)]; ring
  have hyx : |y - x| = y - x := abs_of_nonneg (by omega)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    exact ⟨by omega, by omega⟩
lemma exists_aff_five_of_four_four_aux {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {p₀ a b q₀ c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {p₀, p₀ + a, p₀ + b, p₀ + a + b})
    (hX₁ : X₁ = {q₀, q₀ + c, q₀ + d, q₀ + c + d})
    (hord : 2 * p₀ + a + b < 2 * q₀ + c + d ∨
      (2 * p₀ + a + b = 2 * q₀ + c + d ∧ a + b ≤ c + d)) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 5 ∧ Aff D := by
  have hdisj : Disjoint X₀ X₁ := (split_parity hq h0 h1).1
  have finish (u₁ u₂ u₃ v₁ v₂ : ℤ)
      (hu12 : u₁ < u₂) (hu23 : u₂ < u₃) (hv12 : v₁ < v₂)
      (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) (hV : ({v₁, v₂} : Finset ℤ) ⊆ X₁)
      (hd1 : u₂ - u₁ ≠ v₂ - v₁) (hd2 : u₃ - u₂ ≠ v₂ - v₁) (hd3 : u₃ - u₁ ≠ v₂ - v₁)
      (hs1 : u₁ + u₂ ≠ v₁ + v₂) (hs2 : u₁ + u₃ ≠ v₁ + v₂) (hs3 : u₂ + u₃ ≠ v₁ + v₂) :
      ∃ D ⊆ X₀ ∪ X₁, D.card = 5 ∧ Aff D := by
    have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
      simp [show u₁ ≠ u₂ by omega, show u₁ ≠ u₃ by omega, show u₂ ≠ u₃ by omega]
    have hVc : ({v₁, v₂} : Finset ℤ).card = 2 := card_pair (by omega)
    obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
      (fun x hx ↦ h0 x (hU hx)) (fun y hy ↦ h1 y (hV hy)) (by omega) (by omega)
      (by
        intro x hx x' hx' hxx' y hy y' hy' hyy'
        have hpx := (pair_diff_sum_three hu12 hu23 hx hx' hxx').1
        have hpy := (pair_diff_sum_two hv12 hy hy' hyy').1
        omega)
      (by
        intro x hx x' hx' hxx' y hy y' hy' hyy'
        have hpx := (pair_diff_sum_three hu12 hu23 hx hx' hxx').2
        have hpy := (pair_diff_sum_two hv12 hy hy' hyy').2
        omega)
    refine ⟨{u₁, u₂, u₃} ∪ {v₁, v₂}, union_subset_union hU hV, ?_, haff⟩
    rw [card_union_of_disjoint hUVd, hUc, hVc]
  have hTa : ({p₀, p₀ + a, p₀ + b} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hTb : ({p₀, p₀ + a, p₀ + a + b} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV13 : ({q₀ + c, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV23 : ({q₀ + d, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV03 : ({q₀, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  by_cases hd : d ≠ a ∧ d ≠ b - a ∧ d ≠ b
  · exact finish p₀ (p₀ + a) (p₀ + b) (q₀ + c) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hc' : c ≠ a ∧ c ≠ b - a ∧ c ≠ b
  · exact finish p₀ (p₀ + a) (p₀ + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcab : c = a ∧ d = b
  · have hlt : 2 * p₀ + a + b < 2 * q₀ + c + d := by
      rcases hord with h | ⟨heq, _⟩
      · exact h
      · exfalso
        have hpq : p₀ = q₀ := by omega
        have hp : p₀ ∈ X₀ := by rw [hX₀]; simp
        have hq' : p₀ ∈ X₁ := by rw [hX₁, hpq]; simp
        exact disjoint_left.mp hdisj hp hq'
    exact finish p₀ (p₀ + a) (p₀ + b) q₀ (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV03 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcbab : c = b - a ∧ d = b
  · exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcaba : c = a ∧ d = b - a
  · exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + c) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hcb : c = b - a ∧ d = a := by omega
    exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma exists_aff_five {X : Finset ℤ} (hX : 8 ≤ X.card) :
    ∃ D ⊆ X, D.card = 5 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h5 : 5 ≤ X₀.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four h5
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
      by rw [card_insert_of_notMem hna, hFc], haff⟩
  · have hc0 : X₀.card = 4 := by omega
    have hc1 : X₁.card = 4 := by omega
    by_cases haff0 : Aff X₀
    · obtain ⟨a, ha⟩ := hX₁ne
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq h0 (h1 a ha) haff0
      exact ⟨insert a X₀, insert_subset (hX₁ ha) hX₀,
        by rw [card_insert_of_notMem hna, hc0], haff⟩
    by_cases haff1 : Aff X₁
    · obtain ⟨a, ha⟩ := hX₀ne
      have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
        (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq h1 (h0' a ha) haff1
      exact ⟨insert a X₁, insert_subset (hX₀ ha) hX₁,
        by rw [card_insert_of_notMem hna, hc1], haff⟩
    · obtain ⟨p₀, p₁, p₂, p₃, hp1, hp2, hp3, hpEq⟩ := finset_card_four_sorted hc0
      obtain ⟨q₀, q₁, q₂, q₃, hq1, hq2, hq3, hqEq⟩ := finset_card_four_sorted hc1
      have hpeq : p₀ + p₃ = p₁ + p₂ := by
        by_contra hne
        exact haff0 (hpEq ▸ (aff_four_iff hp1 hp2 hp3).mpr hne)
      have hqeq : q₀ + q₃ = q₁ + q₂ := by
        by_contra hne
        exact haff1 (hqEq ▸ (aff_four_iff hq1 hq2 hq3).mpr hne)
      let a := p₁ - p₀
      let b := p₂ - p₀
      let c := q₁ - q₀
      let d := q₂ - q₀
      have hpEq' : X₀ = {p₀, p₀ + a, p₀ + b, p₀ + a + b} := by
        have h1 : p₁ = p₀ + a := by omega
        have h2 : p₂ = p₀ + b := by omega
        have h3 : p₃ = p₀ + a + b := by omega
        rw [hpEq, h1, h2, h3]
      have hqEq' : X₁ = {q₀, q₀ + c, q₀ + d, q₀ + c + d} := by
        have h1 : q₁ = q₀ + c := by omega
        have h2 : q₂ = q₀ + d := by omega
        have h3 : q₃ = q₀ + c + d := by omega
        rw [hqEq, h1, h2, h3]
      by_cases hord : 2 * p₀ + a + b < 2 * q₀ + c + d ∨
          (2 * p₀ + a + b = 2 * q₀ + c + d ∧ a + b ≤ c + d)
      · obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five_of_four_four_aux hq h0 h1
          (by omega) (by omega) (by omega) (by omega) hpEq' hqEq' hord
        exact ⟨D, hD.trans (by rw [hunion]), hDc, hDa⟩
      · have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
          (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
        have hord' : 2 * q₀ + c + d < 2 * p₀ + a + b ∨
            (2 * q₀ + c + d = 2 * p₀ + a + b ∧ c + d ≤ a + b) := by omega
        obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five_of_four_four_aux hq h1 h0'
          (by omega) (by omega) (by omega) (by omega) hqEq' hpEq' hord'
        exact ⟨D, hD.trans (by rw [union_comm, hunion]), hDc, hDa⟩
lemma c7_seven_eq_A (x s t : ℤ) :
    ({x - (s + t), x - s, x + s, x + (s + t)} : Finset ℤ) ∪ {x - t, x, x + t} =
      {x, x - s, x + s, x - t, x + t, x - (s + t), x + (s + t)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_seven_eq_B (x s t : ℤ) :
    ({x - (t + s), x - s, x + s, x + (t + s)} : Finset ℤ) ∪ {x - t, x, x + t} =
      {x, x - t, x + t, x - s, x + s, x - (t + s), x + (t + s)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_seven_eq_C (x s t : ℤ) :
    ({x - t, x - s, x + s, x + t} : Finset ℤ) ∪ {x - (s + t), x, x + (s + t)} =
      {x, x - s, x + s, x - t, x + t, x - (s + t), x + (s + t)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_check_triple {X X₀ X₁ : Finset ℤ} {q r u v u₁ u₂ u₃ : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    (hunion : X₀ ∪ X₁ = X) (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F)
    (huv : u < v) (hu : u ∈ X₁) (hv : v ∈ X₁) (h12 : u₁ < u₂) (h23 : u₂ < u₃)
    (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) :
    (v - u = u₂ - u₁ ∨ v - u = u₃ - u₂ ∨ v - u = u₃ - u₁) ∨
      (u + v = u₁ + u₂ ∨ u + v = u₁ + u₃ ∨ u + v = u₂ + u₃) := by
  by_contra hok
  simp only [not_or] at hok
  obtain ⟨⟨hd1, hd2, hd3⟩, hs1, hs2, hs3⟩ := hok
  have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem, card_pair (ne_of_lt h23)]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_lt h12, ne_of_lt (h12.trans h23)⟩
  have hVc : ({u, v} : Finset ℤ).card = 2 := card_pair (ne_of_lt huv)
  have hV : ({u, v} : Finset ℤ) ⊆ X₁ := insert_subset hu (singleton_subset_iff.mpr hv)
  obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
    (fun x hx ↦ h0 x (hU hx)) (fun y hy ↦ h1 y (hV hy)) (by rw [hUc]) (by rw [hVc]; omega)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      have hpx := (pair_diff_sum_three h12 h23 hx hx' hxx').1
      have hpy := (pair_diff_sum_two huv hy hy' hyy').1
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hd1 h
      · exact hd2 h
      · exact hd3 h)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      have hpx := (pair_diff_sum_three h12 h23 hx hx' hxx').2
      have hpy := (pair_diff_sum_two huv hy hy' hyy').2
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hs1 h
      · exact hs2 h
      · exact hs3 h)
  exact hno ({u₁, u₂, u₃} ∪ {u, v}) ((union_subset_union hU hV).trans (by rw [hunion]))
    (by rw [card_union_of_disjoint hUVd, hUc, hVc]) haff
lemma c7_pair_contra {u v p₀ p₁ p₂ p₃ a b : ℤ} (ha : 0 < a) (hab : a < b)
    (hp1 : p₁ = p₀ + a) (hp2 : p₂ = p₀ + b) (hp3 : p₃ = p₀ + a + b)
    (hs : u + v ≠ 2 * p₀ + a + b) (hda : v - u ≠ a) (hdb : v - u ≠ b)
    (c1 : (v - u = p₁ - p₀ ∨ v - u = p₂ - p₁ ∨ v - u = p₂ - p₀) ∨
      (u + v = p₀ + p₁ ∨ u + v = p₀ + p₂ ∨ u + v = p₁ + p₂))
    (c2 : (v - u = p₂ - p₁ ∨ v - u = p₃ - p₂ ∨ v - u = p₃ - p₁) ∨
      (u + v = p₁ + p₂ ∨ u + v = p₁ + p₃ ∨ u + v = p₂ + p₃))
    (c3 : (v - u = p₁ - p₀ ∨ v - u = p₃ - p₁ ∨ v - u = p₃ - p₀) ∨
      (u + v = p₀ + p₁ ∨ u + v = p₀ + p₃ ∨ u + v = p₁ + p₃))
    (c4 : (v - u = p₂ - p₀ ∨ v - u = p₃ - p₂ ∨ v - u = p₃ - p₀) ∨
      (u + v = p₀ + p₂ ∨ u + v = p₀ + p₃ ∨ u + v = p₂ + p₃)) : False := by
  subst hp1 hp2 hp3
  by_cases hD : v - u = b - a
  · clear c1 c2
    rcases c3 with (h | h | h) | (h | h | h)
    · exact hda (by linarith)
    · exact hdb (by linarith)
    · linarith
    · rcases c4 with (h' | h' | h') | (h' | h' | h')
      · exact hdb (by linarith)
      · exact hda (by linarith)
      · linarith
      · linarith
      · exact hs (by linarith)
      · linarith
    · exact hs (by linarith)
    · rcases c4 with (h' | h' | h') | (h' | h' | h')
      · exact hdb (by linarith)
      · exact hda (by linarith)
      · linarith
      · linarith
      · exact hs (by linarith)
      · linarith
  · clear c3 c4
    rcases c1 with (h | h | h) | (h | h | h)
    · exact hda (by linarith)
    · exact hD (by linarith)
    · exact hdb (by linarith)
    · rcases c2 with (h' | h' | h') | (h' | h' | h')
      · exact hD (by linarith)
      · exact hda (by linarith)
      · exact hdb (by linarith)
      · exact hs (by linarith)
      · linarith
      · linarith
    · rcases c2 with (h' | h' | h') | (h' | h' | h')
      · exact hD (by linarith)
      · exact hda (by linarith)
      · exact hdb (by linarith)
      · exact hs (by linarith)
      · linarith
      · linarith
    · exact hs (by linarith)
lemma c7_classify {y₀ y₁ y₂ a b S : ℤ} (hy1 : y₀ < y₁) (hy2 : y₁ < y₂) (ha : 0 < a) (hab : a < b)
    (h01 : y₀ + y₁ = S ∨ y₁ - y₀ = a ∨ y₁ - y₀ = b)
    (h12 : y₁ + y₂ = S ∨ y₂ - y₁ = a ∨ y₂ - y₁ = b)
    (h02 : y₀ + y₂ = S ∨ y₂ - y₀ = a ∨ y₂ - y₀ = b) :
    (y₁ - y₀ = a ∧ y₂ - y₁ = a ∧ y₀ + y₂ = S) ∨ (y₁ - y₀ = b ∧ y₂ - y₁ = b ∧ y₀ + y₂ = S) ∨
      (y₁ - y₀ = a ∧ y₂ - y₁ = a ∧ y₂ - y₀ = b) ∨ (y₀ + y₁ = S ∧ y₁ - y₀ = b - a) ∨
      (y₁ + y₂ = S ∧ y₂ - y₁ = b - a) ∨ (y₀ + y₂ = S ∧ y₂ - y₀ = a + b) := by
  rcases h02 with h02 | h02 | h02
  · rcases h01 with h01 | h01 | h01
    · exfalso; linarith
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inl ⟨h01, h12, h02⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02, by linarith⟩))))
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02, by linarith⟩))))
      · exact Or.inr (Or.inl ⟨h01, h12, h02⟩)
  · exfalso
    rcases h01 with h01 | h01 | h01 <;> rcases h12 with h12 | h12 | h12 <;> linarith
  · rcases h01 with h01 | h01 | h01
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, by linarith⟩)))
      · exfalso; linarith
    · rcases h12 with h12 | h12 | h12
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, by linarith⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨h01, h12, h02⟩))
      · exfalso; linarith
    · exfalso; linarith
lemma c7_center_a {X X₀ X₁ : Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b : ℤ}
    (hunion : X₀ ∪ X₁ = X) (hpEq : X₀ = {p₀, p₁, p₂, p₃}) (hyEq : X₁ = {y₀, y₁, y₂})
    (ha : 0 < a) (hab : a < b) (hp1' : p₁ = p₀ + a) (hp2' : p₂ = p₀ + b)
    (hp3' : p₃ = p₀ + a + b) (hn01 : y₀ ≠ p₁)
    (hd1 : y₁ - y₀ = a) (hd2 : y₂ - y₁ = a) (hsum : y₀ + y₂ = 2 * p₀ + a + b) :
    ∃ x a' b' : ℤ, 0 < a' ∧ a' < b' ∧
      X = {x, x - a', x + a', x - b', x + b', x - (a' + b'), x + (a' + b')} := by
  have h2y1 : 2 * y₁ = 2 * p₀ + a + b := by linear_combination hsum + hd1 - hd2
  obtain ⟨u, hu0⟩ : ∃ u, y₁ = p₀ + a + u := ⟨y₁ - p₀ - a, by ring⟩
  have hu : 2 * u = b - a := by linear_combination h2y1 - 2 * hu0
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ a := fun heq ↦ hn01 (by linear_combination -hd1 + hu0 - hp1' + heq)
  have ep1 : p₁ = y₁ - u := by linear_combination hp1' - hu0
  have ep2 : p₂ = y₁ + u := by linear_combination hp2' - hu0 - hu
  have ey0 : y₀ = y₁ - a := by linear_combination -hd1
  have ey2 : y₂ = y₁ + a := by linear_combination hd2
  rcases lt_or_gt_of_ne hu_ne with hua | hua
  · refine ⟨y₁, u, a, hu_pos, hua, ?_⟩
    have ep0 : p₀ = y₁ - (u + a) := by linear_combination -hu0
    have ep3 : p₃ = y₁ + (u + a) := by linear_combination hp3' - hu0 - hu
    rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
    exact c7_seven_eq_A y₁ u a
  · refine ⟨y₁, a, u, ha, hua, ?_⟩
    have ep0 : p₀ = y₁ - (a + u) := by linear_combination -hu0
    have ep3 : p₃ = y₁ + (a + u) := by linear_combination hp3' - hu0 - hu
    rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
    exact c7_seven_eq_B y₁ u a
lemma c7_center_b {X X₀ X₁ : Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b : ℤ}
    (hunion : X₀ ∪ X₁ = X) (hpEq : X₀ = {p₀, p₁, p₂, p₃}) (hyEq : X₁ = {y₀, y₁, y₂})
    (ha : 0 < a) (hab : a < b) (hp1' : p₁ = p₀ + a) (hp2' : p₂ = p₀ + b)
    (hp3' : p₃ = p₀ + a + b)
    (hd1 : y₁ - y₀ = b) (hd2 : y₂ - y₁ = b) (hsum : y₀ + y₂ = 2 * p₀ + a + b) :
    ∃ x a' b' : ℤ, 0 < a' ∧ a' < b' ∧
      X = {x, x - a', x + a', x - b', x + b', x - (a' + b'), x + (a' + b')} := by
  have h2y1 : 2 * y₁ = 2 * p₀ + a + b := by linear_combination hsum + hd1 - hd2
  obtain ⟨v, hv0⟩ : ∃ v, y₁ = p₀ + v := ⟨y₁ - p₀, by ring⟩
  obtain ⟨u, hu0⟩ : ∃ u, v = a + u := ⟨v - a, by ring⟩
  have hv : 2 * v = a + b := by linear_combination h2y1 - 2 * hv0
  have hu : 2 * u = b - a := by linear_combination hv - 2 * hu0
  refine ⟨y₁, u, v, by linarith, by linarith, ?_⟩
  have ep0 : p₀ = y₁ - v := by linear_combination -hv0
  have ep1 : p₁ = y₁ - u := by linear_combination hp1' - hv0 - hu0
  have ep2 : p₂ = y₁ + u := by linear_combination hp2' - hv0 - hv + hu0
  have ep3 : p₃ = y₁ + v := by linear_combination hp3' - hv0 - hv
  have ey0 : y₀ = y₁ - (u + v) := by linear_combination -hd1 + hv - hu0
  have ey2 : y₂ = y₁ + (u + v) := by linear_combination hd2 - hv + hu0
  rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
  exact c7_seven_eq_C y₁ u v
lemma c7_hbad03 {X X₀ X₁ : Finset ℤ} {q r p₀ p₁ p₃ y₀ y₁ y₂ a b : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    (hunion : X₀ ∪ X₁ = X) (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F)
    (hyEq : X₁ = {y₀, y₁, y₂}) (hy1 : y₀ < y₁) (hy2 : y₁ < y₂) (hc1 : X₁.card = 3)
    (hm0 : p₀ ∈ X₀) (hm3 : p₃ ∈ X₀) (ha : 0 < a) (hab : a < b)
    (hp1' : p₁ = p₀ + a) (hp3' : p₃ = p₀ + a + b) (hn00 : y₀ ≠ p₀) (hn01 : y₀ ≠ p₁)
    (e1 : y₁ - y₀ = a) (e2 : y₂ - y₁ = a) (e3 : y₂ - y₀ = b) :
    y₀ + y₂ = 2 * p₀ + a + b := by
  by_contra hne
  have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
    (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
  have hV : ({p₀, p₃} : Finset ℤ) ⊆ X₀ := insert_subset hm0 (singleton_subset_iff.mpr hm3)
  have hp03 : p₀ < p₃ := by linarith
  have hVc : ({p₀, p₃} : Finset ℤ).card = 2 := card_pair (ne_of_lt hp03)
  obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
    h1 (fun x hx ↦ h0' x (hV hx)) (by rw [hc1]) (by rw [hVc]; omega)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      rw [hyEq] at hx hx'
      have hpx := (pair_diff_sum_three hy1 hy2 hx hx' hxx').1
      have hpy := (pair_diff_sum_two hp03 hy hy' hyy').1
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h <;> linarith)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      rw [hyEq] at hx hx'
      have hpx := (pair_diff_sum_three hy1 hy2 hx hx' hxx').2
      have hpy := (pair_diff_sum_two hp03 hy hy' hyy').2
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hn01 (by linarith)
      · exact hne (by linarith)
      · exact hn00 (by linarith))
  exact hno (X₁ ∪ {p₀, p₃})
    ((union_subset_union (Subset.refl X₁) hV).trans (by rw [union_comm, hunion]))
    (by rw [card_union_of_disjoint hUVd, hc1, hVc]) haff
lemma classify_seven_no_aff_five {X : Finset ℤ} (hXc : X.card = 7)
    (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F) :
    ∃ x a b : ℤ, 0 < a ∧ a < b ∧
      X = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)} := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = 7 := by rw [← card_union_of_disjoint hdisj, hunion, hXc]
  have hnot5 : ¬ (5 ≤ X₀.card) := by
    intro h5
    obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four h5
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact hno (insert a F) (insert_subset (hX₁ ha) (hF.trans hX₀))
      (by rw [card_insert_of_notMem hna, hFc]) haff
  have hc0 : X₀.card = 4 := by omega
  have hc1 : X₁.card = 3 := by omega
  have haff0 : ¬ Aff X₀ := by
    intro haff
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff'⟩ := aff_insert_of_split hq h0 (h1 a ha) haff
    exact hno (insert a X₀) (insert_subset (hX₁ ha) hX₀)
      (by rw [card_insert_of_notMem hna, hc0]) haff'
  obtain ⟨p₀, p₁, p₂, p₃, hp1, hp2, hp3, hpEq⟩ := finset_card_four_sorted hc0
  obtain ⟨y₀, y₁, y₂, hy1, hy2, hyEq⟩ := finset_card_three_sorted hc1
  have hpeq : p₀ + p₃ = p₁ + p₂ := by
    by_contra hne
    exact haff0 (hpEq ▸ (aff_four_iff hp1 hp2 hp3).mpr hne)
  let a := p₁ - p₀
  let b := p₂ - p₀
  have ha : 0 < a := by omega
  have hab : a < b := by omega
  have hp1' : p₁ = p₀ + a := by omega
  have hp2' : p₂ = p₀ + b := by omega
  have hp3' : p₃ = p₀ + a + b := by omega
  have hm0 : p₀ ∈ X₀ := by rw [hpEq]; exact mem_insert_self _ _
  have hm1 : p₁ ∈ X₀ := by rw [hpEq]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hm2 : p₂ ∈ X₀ := by
    rw [hpEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hm3 : p₃ ∈ X₀ := by
    rw [hpEq]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hpair_bad : ∀ u v : ℤ, u < v → u ∈ X₁ → v ∈ X₁ →
      u + v = 2 * p₀ + a + b ∨ v - u = a ∨ v - u = b := by
    intro u v huv hu hv
    by_contra hbad
    simp only [not_or] at hbad
    obtain ⟨hs, hda, hdb⟩ := hbad
    exact c7_pair_contra ha hab hp1' hp2' hp3' hs hda hdb
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp1 hp2
        (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm2))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp2 hp3
        (insert_subset hm1 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp1 (hp2.trans hp3)
        (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm3))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv (hp1.trans hp2) hp3
        (insert_subset hm0 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
  have hy0X : y₀ ∈ X₁ := by rw [hyEq]; exact mem_insert_self _ _
  have hy1X : y₁ ∈ X₁ := by rw [hyEq]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hy2X : y₂ ∈ X₁ := by
    rw [hyEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hnot_in : ∀ y ∈ X₁, y ≠ p₀ ∧ y ≠ p₁ ∧ y ≠ p₂ ∧ y ≠ p₃ := by
    intro y hy
    have hn : y ∉ X₀ := fun hm ↦ disjoint_left.mp hdisj hm hy
    rw [hpEq] at hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact hn
  obtain ⟨hn00, hn01, -, -⟩ := hnot_in y₀ hy0X
  obtain ⟨-, hn11, -, -⟩ := hnot_in y₁ hy1X
  rcases c7_classify hy1 hy2 ha hab (hpair_bad y₀ y₁ hy1 hy0X hy1X)
      (hpair_bad y₁ y₂ hy2 hy1X hy2X) (hpair_bad y₀ y₂ (hy1.trans hy2) hy0X hy2X) with
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact c7_center_a hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2 e3
  · exact c7_center_b hunion hpEq hyEq ha hab hp1' hp2' hp3' e1 e2 e3
  · exact c7_center_a hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2
      (c7_hbad03 hq h0 h1 hunion hno hyEq hy1 hy2 hc1 hm0 hm3 ha hab hp1' hp3' hn00 hn01
        e1 e2 e3)
  · exact absurd (by linarith : y₀ = p₁) hn01
  · exact absurd (by linarith : y₁ = p₁) hn11
  · exact absurd (by linarith : y₀ = p₀) hn00
lemma exists_aff_six_of_h3_pair_aux {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {x a b y c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)})
    (hX₁ : X₁ = {y, y - c, y + c, y - d, y + d, y - (c + d), y + (c + d)})
    (hle : a + b ≤ c + d) (hxy : x < y) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
  have finish (u₁ u₂ u₃ v₁ v₂ v₃ : ℤ)
      (hu12 : u₁ < u₂) (hu23 : u₂ < u₃) (hv12 : v₁ < v₂) (hv23 : v₂ < v₃)
      (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) (hV : ({v₁, v₂, v₃} : Finset ℤ) ⊆ X₁)
      (hdiff : ∀ du dv : ℤ,
        (du = u₂ - u₁ ∨ du = u₃ - u₂ ∨ du = u₃ - u₁) →
        (dv = v₂ - v₁ ∨ dv = v₃ - v₂ ∨ dv = v₃ - v₁) → du ≠ dv)
      (hsum : ∀ su sv : ℤ,
        (su = u₁ + u₂ ∨ su = u₁ + u₃ ∨ su = u₂ + u₃) →
        (sv = v₁ + v₂ ∨ sv = v₁ + v₃ ∨ sv = v₂ + v₃) → su ≠ sv) :
      ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
    have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
      simp [show u₁ ≠ u₂ by omega, show u₁ ≠ u₃ by omega, show u₂ ≠ u₃ by omega]
    have hVc : ({v₁, v₂, v₃} : Finset ℤ).card = 3 := by
      simp [show v₁ ≠ v₂ by omega, show v₁ ≠ v₃ by omega, show v₂ ≠ v₃ by omega]
    obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
      (fun z hz ↦ h0 z (hU hz)) (fun z hz ↦ h1 z (hV hz)) (by omega) (by omega)
      (by
        intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
        exact hdiff _ _ (pair_diff_sum_three hu12 hu23 hz₁ hz₂ hne).1
          (pair_diff_sum_three hv12 hv23 hw₁ hw₂ hne').1)
      (by
        intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
        exact hsum _ _ (pair_diff_sum_three hu12 hu23 hz₁ hz₂ hne).2
          (pair_diff_sum_three hv12 hv23 hw₁ hw₂ hne').2)
    refine ⟨{u₁, u₂, u₃} ∪ {v₁, v₂, v₃}, union_subset_union hU hV, ?_, haff⟩
    rw [card_union_of_disjoint hUVd, hUc, hVc]
  have hT1 : ({y - (c + d), y, y + (c + d)} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have hU_bot : ({x - (a + b), x - b, x - a} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  by_cases hneq : 2 * y - (c + d) ≠ 2 * x - (a + b)
  · by_cases heq : a + b = c + d
    · exact finish (x - (a + b)) (x - b) (x - a) (y - (c + d)) y (y + (c + d))
        (by omega) (by omega) (by omega) (by omega) hU_bot hT1
        (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
    · have hlt : a + b < c + d := by omega
      let s := 2 * y - (c + d)
      have hU3 : ({x - b, x - a, x} : Finset ℤ) ⊆ X₀ := by
        rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      by_cases hs1 : s ≠ 2 * x - (a + 2 * b) ∧ s ≠ 2 * x - (2 * a + b)
      · exact finish (x - (a + b)) (x - b) (x - a) (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU_bot hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
      · exact finish (x - b) (x - a) x (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU3 hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
  · push Not at hneq
    by_cases h2k : 2 * (y - x) ≠ a
    · have hUa : ({x - a, x, x + a} : Finset ℤ) ⊆ X₀ := by
        rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      exact finish (x - a) x (x + a) (y - (c + d)) y (y + (c + d))
        (by omega) (by omega) (by omega) (by omega) hUa hT1
        (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
    · push Not at h2k
      by_cases hb2a : b ≠ 2 * a
      · have hUb : ({x - b, x, x + b} : Finset ℤ) ⊆ X₀ := by
          rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
        exact finish (x - b) x (x + b) (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hUb hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
      · push Not at hb2a
        have hT1' : ({y - d, y, y + (c + d)} : Finset ℤ) ⊆ X₁ := by
          rw [hX₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
        exact finish (x - (a + b)) (x - b) (x - a) (y - d) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU_bot hT1'
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
lemma exists_aff_six_of_h3_pair {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {x a b y c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)})
    (hX₁ : X₁ = {y, y - c, y + c, y - d, y + d, y - (c + d), y + (c + d)}) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
  have hdisj : Disjoint X₀ X₁ := (split_parity hq h0 h1).1
  have hxy_ne : x ≠ y := by
    intro h
    have hx : x ∈ X₀ := by rw [hX₀]; simp
    have hy : x ∈ X₁ := by rw [hX₁, h]; simp
    exact disjoint_left.mp hdisj hx hy
  have solve_ordered {A B : Finset ℤ} {r' : ℤ}
      (hA : ∀ z ∈ A, z ≡ r' [ZMOD 2 * q]) (hB : ∀ z ∈ B, z ≡ r' + q [ZMOD 2 * q])
      {x' a' b' y' c' d' : ℤ} (ha' : 0 < a') (hab' : a' < b') (hc' : 0 < c') (hcd' : c' < d')
      (hAeq : A = {x', x' - a', x' + a', x' - b', x' + b', x' - (a' + b'), x' + (a' + b')})
      (hBeq : B = {y', y' - c', y' + c', y' - d', y' + d', y' - (c' + d'), y' + (c' + d')})
      (hle : a' + b' ≤ c' + d') (hne : x' ≠ y') :
      ∃ D ⊆ A ∪ B, D.card = 6 ∧ Aff D := by
    by_cases hlt : x' < y'
    · exact exists_aff_six_of_h3_pair_aux hq hA hB ha' hab' hc' hcd' hAeq hBeq hle hlt
    · have hgt : -x' < -y' := by omega
      let A' := A.image Neg.neg
      let B' := B.image Neg.neg
      have hA' : ∀ z ∈ A', z ≡ -r' [ZMOD 2 * q] := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (hA w hw).neg
      have hB' : ∀ z ∈ B', z ≡ -r' + q [ZMOD 2 * q] := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (hB w hw).neg.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      have hA'eq : A' = {-x', -x' - a', -x' + a', -x' - b', -x' + b',
          -x' - (a' + b'), -x' + (a' + b')} := by
        dsimp only [A']; rw [hAeq]
        ext z; simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (by ring)))
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
        · intro hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨x', Or.inl rfl, by ring⟩
          · exact ⟨x' + a', Or.inr (Or.inr (Or.inl rfl)), by ring⟩
          · exact ⟨x' - a', Or.inr (Or.inl rfl), by ring⟩
          · exact ⟨x' + b', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
          · exact ⟨x' - b', Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
          · exact ⟨x' + (a' + b'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
              by ring⟩
          · exact ⟨x' - (a' + b'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              by ring⟩
      have hB'eq : B' = {-y', -y' - c', -y' + c', -y' - d', -y' + d',
          -y' - (c' + d'), -y' + (c' + d')} := by
        dsimp only [B']; rw [hBeq]
        ext z; simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (by ring)))
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
        · intro hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨y', Or.inl rfl, by ring⟩
          · exact ⟨y' + c', Or.inr (Or.inr (Or.inl rfl)), by ring⟩
          · exact ⟨y' - c', Or.inr (Or.inl rfl), by ring⟩
          · exact ⟨y' + d', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
          · exact ⟨y' - d', Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
          · exact ⟨y' + (c' + d'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
              by ring⟩
          · exact ⟨y' - (c' + d'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              by ring⟩
      obtain ⟨D', hD', hD'c, hD'a⟩ :=
        exists_aff_six_of_h3_pair_aux hq hA' hB' ha' hab' hc' hcd' hA'eq hB'eq hle hgt
      refine ⟨D'.image Neg.neg, ?_, ?_, aff_neg hD'a⟩
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        rcases mem_union.mp (hD' hw) with hwA | hwB
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hwA
          simpa using mem_union_left B hu
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hwB
          simpa using mem_union_right A hu
      · rw [card_image_of_injective _ neg_injective, hD'c]
  by_cases hle : a + b ≤ c + d
  · exact solve_ordered h0 h1 ha hab hc hcd hX₀ hX₁ hle hxy_ne
  · have h0' : ∀ z ∈ X₀, z ≡ (r + q) + q [ZMOD 2 * q] := fun z hz ↦
      (h0 z hz).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    obtain ⟨D, hD, hDc, hDa⟩ :=
      solve_ordered h1 h0' hc hcd ha hab hX₁ hX₀ (by omega) hxy_ne.symm
    exact ⟨D, by rwa [union_comm] at hD, hDc, hDa⟩
lemma exists_aff_six {X : Finset ℤ} (hX : 14 ≤ X.card) :
    ∃ D ⊆ X, D.card = 6 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h8 : 8 ≤ X₀.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_five h8
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
      by rw [card_insert_of_notMem hna, hFc], haff⟩
  · have hc0 : X₀.card = 7 := by omega
    have hc1 : X₁.card = 7 := by omega
    by_cases h50 : ∃ F ⊆ X₀, F.card = 5 ∧ Aff F
    · obtain ⟨F, hF, hFc, hFaff⟩ := h50
      obtain ⟨a, ha⟩ := hX₁ne
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
      exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
        by rw [card_insert_of_notMem hna, hFc], haff⟩
    by_cases h51 : ∃ F ⊆ X₁, F.card = 5 ∧ Aff F
    · obtain ⟨F, hF, hFc, hFaff⟩ := h51
      obtain ⟨a, ha⟩ := hX₀ne
      have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
        (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h1 x (hF hx)) (h0' a ha) hFaff
      exact ⟨insert a F, insert_subset (hX₀ ha) (hF.trans hX₁),
        by rw [card_insert_of_notMem hna, hFc], haff⟩
    · push Not at h50 h51
      obtain ⟨x, a, b, ha, hab, hX₀eq⟩ := classify_seven_no_aff_five hc0 h50
      obtain ⟨y, c, d, hc, hcd, hX₁eq⟩ := classify_seven_no_aff_five hc1 h51
      obtain ⟨D, hD, hDc, hDa⟩ :=
        exists_aff_six_of_h3_pair hq h0 h1 ha hab hc hcd hX₀eq hX₁eq
      exact ⟨D, hD.trans (by rw [hunion]), hDc, hDa⟩
lemma exists_two_aff_four {X : Finset ℤ} (hX : 5 ≤ X.card) :
    ∃ D ⊆ X, ∃ E ⊆ X, D.card = 4 ∧ E.card = 4 ∧ Aff D ∧ Aff E ∧ D.sum id ≠ E.sum id := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h2 : 2 ≤ X₁.card
  · obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (show 3 ≤ X₀.card by omega)
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp (show 1 < X₁.card by omega)
    have hFaff := aff_of_card_le_three (by omega : F.card ≤ 3)
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₁ ha₁) hFaff
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₂ ha₂) hFaff
    refine ⟨insert a₁ F, insert_subset (hX₁ ha₁) (hF.trans hX₀),
      insert a₂ F, insert_subset (hX₁ ha₂) (hF.trans hX₀),
      by rw [card_insert_of_notMem hn1, hFc], by rw [card_insert_of_notMem hn2, hFc],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    simp only [id_eq]
    omega
  · obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨G, hG, hGc⟩ := exists_subset_card_eq (show 4 ≤ X₀.card by omega)
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
    let F₁ := G.erase x₁
    let F₂ := G.erase x₂
    have hF₁c : F₁.card = 3 := by rw [card_erase_of_mem hx₁, hGc]
    have hF₂c : F₂.card = 3 := by rw [card_erase_of_mem hx₂, hGc]
    have hF₁ : F₁ ⊆ X₀ := (erase_subset _ _).trans hG
    have hF₂ : F₂ ⊆ X₀ := (erase_subset _ _).trans hG
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₁ hx)) (h1 a ha)
      (aff_of_card_le_three (by omega))
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₂ hx)) (h1 a ha)
      (aff_of_card_le_three (by omega))
    have hs1 := sum_erase_add G id hx₁
    have hs2 := sum_erase_add G id hx₂
    refine ⟨insert a F₁, insert_subset (hX₁ ha) (hF₁.trans hX₀),
      insert a F₂, insert_subset (hX₁ ha) (hF₂.trans hX₀),
      by rw [card_insert_of_notMem hn1, hF₁c], by rw [card_insert_of_notMem hn2, hF₂c],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    dsimp only [F₁, F₂]
    simp only [id_eq] at hs1 hs2 ⊢
    omega
lemma exists_two_aff_five {X : Finset ℤ} (hX : 9 ≤ X.card) :
    ∃ D ⊆ X, ∃ E ⊆ X, D.card = 5 ∧ E.card = 5 ∧ Aff D ∧ Aff E ∧ D.sum id ≠ E.sum id := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h2 : 2 ≤ X₁.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four (show 5 ≤ X₀.card by omega)
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp (show 1 < X₁.card by omega)
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₁ ha₁) hFaff
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₂ ha₂) hFaff
    refine ⟨insert a₁ F, insert_subset (hX₁ ha₁) (hF.trans hX₀),
      insert a₂ F, insert_subset (hX₁ ha₂) (hF.trans hX₀),
      by rw [card_insert_of_notMem hn1, hFc], by rw [card_insert_of_notMem hn2, hFc],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    simp only [id_eq]
    omega
  · obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨F₁, hF₁, F₂, hF₂, hF₁c, hF₂c, hF₁a, hF₂a, hFsum⟩ :=
      exists_two_aff_four (show 5 ≤ X₀.card by omega)
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₁ hx)) (h1 a ha) hF₁a
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₂ hx)) (h1 a ha) hF₂a
    refine ⟨insert a F₁, insert_subset (hX₁ ha) (hF₁.trans hX₀),
      insert a F₂, insert_subset (hX₁ ha) (hF₂.trans hX₀),
      by rw [card_insert_of_notMem hn1, hF₁c], by rw [card_insert_of_notMem hn2, hF₂c],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    simp only [id_eq] at hFsum ⊢
    omega

/-- Extend an affinely dissociated set across the first binary split and avoid
one prescribed total. Two points in the smaller part give two different totals.
With only one point there, use the avoidance hypothesis in the larger part. -/
lemma avoid_step {k m n : ℕ}
    (usual : ∀ {Y : Finset ℤ}, m ≤ Y.card → ∃ F ⊆ Y, F.card = k ∧ Aff F)
    (avoid : ∀ {Y : Finset ℤ}, n ≤ Y.card → ∀ z : ℤ,
      ∃ F ⊆ Y, F.card = k ∧ Aff F ∧ F.sum id ≠ z)
    {X : Finset ℤ} (hX : 2 ≤ X.card) (hm : 2 * m ≤ X.card + 1)
    (hn : n < X.card) (z : ℤ) :
    ∃ D ⊆ X, D.card = k + 1 ∧ Aff D ∧ D.sum id ≠ z := by
  obtain ⟨A, B, q, r, hq, hAX, hBX, hdis, hU, _, hBne, hle, hA, hB⟩ :=
    two_adic_split hX
  have hc : A.card + B.card = X.card := by rw [← card_union_of_disjoint hdis, hU]
  have extend (F : Finset ℤ) (hF : F ⊆ A) (hFc : F.card = k) (hf : Aff F)
      (b : ℤ) (hb : b ∈ B) (hz : b + F.sum id ≠ z) :
      ∃ D ⊆ X, D.card = k + 1 ∧ Aff D ∧ D.sum id ≠ z := by
    obtain ⟨hnF, hnew⟩ := aff_insert_of_split hq (fun x hx => hA x (hF hx)) (hB b hb) hf
    exact ⟨insert b F, insert_subset (hBX hb) (hF.trans hAX),
      by rw [card_insert_of_notMem hnF, hFc], hnew, by simpa [sum_insert hnF] using hz⟩
  by_cases hlarge : 1 < B.card
  · obtain ⟨F, hF, hFc, hf⟩ := usual (show m ≤ A.card by omega)
    obtain ⟨b, hb, c, hcB, hbc⟩ := one_lt_card.mp hlarge
    by_cases hz : b + F.sum id = z
    · exact extend F hF hFc hf c hcB (by omega)
    · exact extend F hF hFc hf b hb hz
  · obtain ⟨b, hb⟩ := hBne
    obtain ⟨F, hF, hFc, hf, hz⟩ := avoid (show n ≤ A.card by omega) (z - b)
    exact extend F hF hFc hf b hb (by omega)

lemma avoid_six {X : Finset ℤ} (hX : 15 ≤ X.card) (z : ℤ) :
    ∃ F ⊆ X, F.card = 6 ∧ Aff F ∧ F.sum id ≠ z := by
  apply avoid_step (k := 5) (m := 8) (n := 9) (fun h => exists_aff_five h) _ (by omega)
    (by omega) (by omega) z
  intro Y hY t
  obtain ⟨D, hD, E, hE, hDc, hEc, hd, he, hne⟩ := exists_two_aff_five hY
  by_cases h : D.sum id = t
  · exact ⟨E, hE, hEc, he, by omega⟩
  · exact ⟨D, hD, hDc, hd, h⟩

lemma avoid_seven {X : Finset ℤ} (hX : 27 ≤ X.card) (z : ℤ) :
    ∃ F ⊆ X, F.card = 7 ∧ Aff F ∧ F.sum id ≠ z :=
  avoid_step (k := 6) (m := 14) (n := 15) (fun h => exists_aff_six h)
    (fun h => avoid_six h) (by omega) (by omega) (by omega) z

lemma avoid_eight {X : Finset ℤ} (hX : 53 ≤ X.card) (z : ℤ) :
    ∃ F ⊆ X, F.card = 8 ∧ Aff F ∧ F.sum id ≠ z := by
  apply avoid_step (k := 7) (m := 27) (n := 27) _ (fun h => avoid_seven h)
    (by omega) (by omega) (by omega) z
  intro Y hY
  obtain ⟨F, hF, hFc, hf, _⟩ := avoid_seven hY 0
  exact ⟨F, hF, hFc, hf⟩

/-- In a single eligible residue class, unequal sizes in a collision on eight
points can only be zero and eight. A nonzero total excludes that collision. -/
lemma dissociated_eight {F : Finset ℤ} {r : ℤ} (hr : r = 1 ∨ r = 5)
    (hm : ∀ x ∈ F, x % 8 = r) (hc : F.card = 8) (hf : Aff F)
    (hz : F.sum id ≠ 0) : AddDissociated (F : Set ℤ) := by
  by_contra h
  obtain ⟨T, S, hT, hS, hd, hne, hs⟩ := not_addDissociated_iff_exists_disjoint.mp h
  rw [coe_subset] at hT hS
  change T.sum id = S.sum id at hs
  have hsum (U : Finset ℤ) (hU : U ⊆ F) :
      U.sum id ≡ (U.card : ℤ) * r [ZMOD 8] := by
    apply subset_sum_congr hU
    intro x hx
    change x % 8 = r % 8
    rw [hm x hx]
    rcases hr with rfl | rfl <;> decide
  have hprod := (hsum T hT).symm.trans (hs ▸ hsum S hS)
  have hmod : (T.card : ℤ) ≡ (S.card : ℤ) [ZMOD 8] := by
    rcases hr with rfl | rfl
    all_goals
      have hcancel := Int.ModEq.cancel_right_div_gcd (by decide : (0 : ℤ) < 8) hprod
      norm_num at hcancel
      exact hcancel
  change (T.card : ℤ) % 8 = (S.card : ℤ) % 8 at hmod
  have hsize : T.card + S.card ≤ 8 := by
    rw [← hc, ← card_union_of_disjoint hd]
    exact card_le_card (union_subset hT hS)
  by_cases he : T.card = S.card
  · exact hne (hf T hT S hS hd he hs)
  rcases (show (T.card = 8 ∧ S.card = 0) ∨ (T.card = 0 ∧ S.card = 8) by omega)
    with ⟨ht, hzero⟩ | ⟨hzero, ht⟩
  · have hTF := eq_of_subset_of_card_le hT (by omega)
    rw [hTF, card_eq_zero.mp hzero, sum_empty] at hs
    exact hz hs
  · have hSF := eq_of_subset_of_card_le hS (by omega)
    rw [hSF, card_eq_zero.mp hzero, sum_empty] at hs
    exact hz hs.symm

theorem concentration : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro W _ hno r hr
  have hr8 : r % 8 = 1 ∨ r % 8 = 5 := by omega
  constructor
  · by_contra h
    let A := W.filter (fun x => x % 8 = r % 8)
    change ¬ A.card ≤ 52 at h
    obtain ⟨D, hD, hDc, hd, hz⟩ := avoid_eight (X := A) (by omega) 0
    exact hno D (hD.trans (filter_subset _ _)) hDc
      (dissociated_eight hr8 (fun x hx => (mem_filter.mp (hD hx)).2) hDc hd hz)
  · rintro ⟨u, hu, hur⟩
    by_contra h
    let A := W.filter (fun x => x % 16 = r % 16)
    change ¬ A.card ≤ 26 at h
    obtain ⟨D, hD, hDc, hd, hz⟩ := avoid_seven (X := A) (by omega) (-u)
    have hDr : ∀ x ∈ D, x ≡ r [ZMOD 2 * 8] := fun x hx => (mem_filter.mp (hD hx)).2
    obtain ⟨huD, hnew⟩ := aff_insert_of_split (by decide : (0 : ℤ) < 8) hDr hur hd
    have hcard : (insert u D).card = 8 := by rw [card_insert_of_notMem huD, hDc]
    refine hno _ (insert_subset hu (hD.trans (filter_subset _ _))) hcard
      (dissociated_eight hr8 ?_ hcard hnew ?_)
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · have hm := (mem_filter.mp (hD hx)).2
        change x % 16 = r % 16 at hm
        omega
    · rw [sum_insert huD]
      change u + D.sum id ≠ 0
      intro he
      exact hz (by linarith only [he])

end Erdos963W65

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := Erdos963W65.concentration
