import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! A counting bound for eight samples from a set with bounded pair-sum multiplicities.
The random-extraction counting argument is adapted from the Erdős 963 research note
on repeated pair sums. The residue condition permits just 792 oriented patterns.
-/

open Finset

namespace Erdos963W65Pairs

abbrev Slot := Fin 8
abbrev Sample (W : Finset ℤ) := Slot ↪ W

def pairReps (W : Finset ℤ) (t : ℤ) : Finset (ℤ × ℤ) :=
  (W ×ˢ W).filter fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = t

def weight {W : Finset ℤ} (e : Sample W) (I : Finset Slot) : ℤ :=
  ∑ i ∈ I, (e i : ℤ)

noncomputable def bad (W : Finset ℤ) (P N : Finset Slot) : Finset (Sample W) := by
  classical
  exact univ.filter fun e => weight e P = weight e N

lemma mem_bad {W : Finset ℤ} {P N : Finset Slot} {e : Sample W} :
    e ∈ bad W P N ↔ weight e P = weight e N := by classical simp [bad]

lemma weight_congr {W : Finset ℤ} {e f : Sample W} {S : Finset Slot}
    (h : ∀ k ∈ S, e k = f k) : weight e S = weight f S :=
  sum_congr rfl fun k hk => congrArg Subtype.val (h k hk)

lemma forced_sum {W : Finset ℤ} {P N : Finset Slot} (hd : Disjoint P N)
    {i j : Slot} (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j)
    {e f : Sample W} (he : weight e P = weight e N) (hf : weight f P = weight f N)
    (hsame : ∀ k, k ≠ i → k ≠ j → e k = f k) :
    (e i : ℤ) + (e j : ℤ) = (f i : ℤ) + (f j : ℤ) := by
  have hj' : j ∈ P.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  have hleft : weight e ((P.erase i).erase j) = weight f ((P.erase i).erase j) :=
    weight_congr fun k hk => hsame k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  have hright : weight e N = weight f N := by
    apply weight_congr
    intro k hk
    exact hsame k (fun h => disjoint_left.mp hd (h ▸ hi) hk)
      (fun h => disjoint_left.mp hd (h ▸ hj) hk)
  have remove (g : Sample W) :
      weight g P = (g i : ℤ) + (g j : ℤ) + weight g ((P.erase i).erase j) := by
    unfold weight
    have h1 := add_sum_erase P (fun k => (g k : ℤ)) hi
    have h2 := add_sum_erase (P.erase i) (fun k => (g k : ℤ)) hj'
    linarith
  linarith [remove e, remove f]

lemma bad_bound_left {W : Finset ℤ} (hW : W.card = 63)
    (hsparse : ∀ t, (pairReps W t).card ≤ 4)
    {P N : Finset Slot} (hd : Disjoint P N) (hp : 2 ≤ P.card) :
    (bad W P N).card ≤ Nat.descFactorial 63 6 * 4 := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < P.card by omega)
  let K : Finset Slot := (univ.erase i).erase j
  have hK : K.card = 6 := by
    simp [K, card_erase_of_mem, hij.symm]
  let restrict (e : Sample W) : K ↪ W :=
    ⟨fun k => e k.val, fun a b h => Subtype.ext (e.injective h)⟩
  have bound (g : K ↪ W) :
      ((bad W P N).filter fun e => restrict e = g).card ≤ 4 := by
    let S := (bad W P N).filter fun e => restrict e = g
    change S.card ≤ 4
    rcases S.eq_empty_or_nonempty with hempty | ⟨f, hf⟩
    · simp [hempty]
    have prop {e : Sample W} (he : e ∈ S) :
        weight e P = weight e N ∧ restrict e = g :=
      ⟨mem_bad.mp (mem_filter.mp he).1, (mem_filter.mp he).2⟩
    have agree {e e' : Sample W} (he : e ∈ S) (he' : e' ∈ S) (k : Slot)
        (hki : k ≠ i) (hkj : k ≠ j) : e k = e' k := by
      have hkg : k ∈ K := by simp [K, hki, hkj]
      exact DFunLike.congr_fun ((prop he).2.trans (prop he').2.symm) ⟨k, hkg⟩
    let t : ℤ := (f i : ℤ) + (f j : ℤ)
    refine (card_le_card_of_injOn (fun e : Sample W => ((e i : ℤ), (e j : ℤ)))
      (t := pairReps W t) ?_ ?_).trans (hsparse t)
    · intro e he
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨(e i).property, (e j).property⟩, ?_, ?_⟩
      · exact fun h => hij (e.injective (Subtype.ext h))
      · exact forced_sum hd hi hj hij (prop he).1 (prop hf).1 (agree he hf)
    · intro e he e' he' h
      apply Function.Embedding.ext
      intro k
      by_cases hki : k = i
      · subst k
        exact Subtype.ext (congrArg Prod.fst h)
      by_cases hkj : k = j
      · subst k
        exact Subtype.ext (congrArg Prod.snd h)
      exact agree he he' k hki hkj
  calc
    (bad W P N).card = ∑ g ∈ (univ : Finset (K ↪ W)), ((bad W P N).filter
        fun e => restrict e = g).card := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _g ∈ (univ : Finset (K ↪ W)), 4 := sum_le_sum fun g _ => bound g
    _ = Nat.descFactorial 63 6 * 4 := by simp [Fintype.card_embedding_eq, hW, hK]


def mark (I : Finset Slot) : Slot := if h : I.Nonempty then I.min' h else 0

lemma mark_mem {I : Finset Slot} (hI : I.Nonempty) : mark I ∈ I := by
  simpa only [mark, dif_pos hI] using I.min'_mem hI

def sides (I : Finset Slot) : Finset (Finset Slot) :=
  I.powerset.filter fun P => mark I ∈ P ∧ (2 * (P.card : ℤ) - I.card) % 4 = 0

/-- A fixed support has one distinguished positive entry. Modulo four the
coefficient sum fixes the sign at a second entry once all others are known. -/
lemma sides_bound {I : Finset Slot} (hI : 2 ≤ I.card) :
    (sides I).card ≤ 2 ^ (I.card - 2) := by
  classical
  let a := mark I
  have ha : a ∈ I := mark_mem (card_pos.mp (by omega))
  obtain ⟨b, hbe⟩ := card_pos.mp (show 0 < (I.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨hba, hb⟩ := mem_erase.mp hbe
  let eraseTwo (P : Finset Slot) := (P.erase a).erase b
  have count {P : Finset Slot} (haP : a ∈ P) :
      P.card = (eraseTwo P).card + (if b ∈ P then 2 else 1) := by
    by_cases hbP : b ∈ P
    · have h2 : 1 < P.card := one_lt_card.mpr ⟨b, hbP, a, haP, hba⟩
      simp only [eraseTwo, if_pos hbP, card_erase_of_mem (mem_erase.mpr ⟨hba, hbP⟩),
        card_erase_of_mem haP]
      omega
    · have hb' : b ∉ P.erase a := fun hx => hbP (mem_erase.mp hx).2
      simp only [eraseTwo, if_neg hbP, erase_eq_of_notMem hb', card_erase_of_mem haP]
      have := card_pos.mpr (show P.Nonempty from ⟨a, haP⟩)
      omega
  have cardK : (eraseTwo I).card = I.card - 2 := by
    have h := count ha
    rw [if_pos hb] at h
    omega
  rw [← cardK, ← card_powerset]
  apply card_le_card_of_injOn eraseTwo
  · intro P hP
    have hsub := mem_powerset.mp (mem_filter.mp hP).1
    exact mem_powerset.mpr (erase_subset_erase _ (erase_subset_erase _ hsub))
  · intro P hP Q hQ heq
    obtain ⟨haP, hmP⟩ := (mem_filter.mp hP).2
    obtain ⟨haQ, hmQ⟩ := (mem_filter.mp hQ).2
    have cP := count haP
    have cQ := count haQ
    rw [heq] at cP
    have hbeq : b ∈ P ↔ b ∈ Q := by
      by_cases hp : b ∈ P <;> by_cases hq : b ∈ Q <;> simp [hp, hq] at cP cQ ⊢ <;> omega
    ext k
    by_cases hka : k = a
    · subst k; exact ⟨fun _ => haQ, fun _ => haP⟩
    by_cases hkb : k = b
    · subst k; exact hbeq
    simpa [eraseTwo, hka, hkb] using (Finset.ext_iff.mp heq k)

noncomputable def covered (W : Finset ℤ) (s : ℕ) : Finset (Sample W) := by
  classical
  exact ((univ : Finset Slot).powersetCard s).biUnion fun I =>
    (sides I).biUnion fun P => bad W P (I \ P)

lemma covered_count {W : Finset ℤ} (hW : W.card = 63)
    (hsparse : ∀ t, (pairReps W t).card ≤ 4) {s : ℕ} (hs : 4 ≤ s) :
    (covered W s).card ≤ Nat.choose 8 s * 2 ^ (s - 2) * (Nat.descFactorial 63 6 * 4) := by
  classical
  let C := Nat.descFactorial 63 6 * 4
  have bound {I : Finset Slot} (hc : I.card = s) {P : Finset Slot} (hP : P ∈ sides I) :
      (bad W P (I \ P)).card ≤ C := by
    have hsub : P ⊆ I := mem_powerset.mp (mem_filter.mp hP).1
    have hd : Disjoint P (I \ P) :=
      disjoint_left.mpr fun k hk hN => (mem_sdiff.mp hN).2 hk
    by_cases hp : 2 ≤ P.card
    · exact bad_bound_left hW hsparse hd hp
    · have hn : 2 ≤ (I \ P).card := by rw [card_sdiff_of_subset hsub]; omega
      have eqbad : bad W P (I \ P) = bad W (I \ P) P := by ext e; simp [mem_bad, eq_comm]
      rw [eqbad]
      exact bad_bound_left hW hsparse hd.symm hn
  have boundI {I : Finset Slot} (hc : I.card = s) :
      ((sides I).biUnion fun P => bad W P (I \ P)).card ≤ 2 ^ (s - 2) * C := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _P ∈ sides I, C := sum_le_sum fun P hP => bound hc hP
      _ = (sides I).card * C := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hc ▸ sides_bound (I := I) (by omega))
  unfold covered
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _I ∈ (univ : Finset Slot).powersetCard s, 2 ^ (s - 2) * C :=
      sum_le_sum fun I hI => boundI (mem_powersetCard.mp hI).2
    _ = _ := by simp [card_powersetCard, C, Nat.mul_assoc]


lemma weight_mod {W : Finset ℤ} (hW : ∀ x ∈ W, x % 4 = 1)
    (e : Sample W) (P : Finset Slot) : weight e P ≡ (P.card : ℤ) [ZMOD 4] := by
  simpa [weight] using (Int.ModEq.sum (s := P) (f := fun i => (e i : ℤ)) (g := fun _ => (1 : ℤ))
    (fun i _ => show (e i : ℤ) ≡ 1 [ZMOD 4] from hW (e i) (e i).property))

lemma oriented_hit {W : Finset ℤ} (hW : ∀ x ∈ W, x % 4 = 1) {e : Sample W}
    {P N : Finset Slot} (hd : Disjoint P N) (heq : weight e P = weight e N)
    (hmark : mark (P ∪ N) ∈ P) : e ∈ covered W (P ∪ N).card := by
  classical
  have hmod := (weight_mod hW e P).symm.trans (heq ▸ weight_mod hW e N)
  change (P.card : ℤ) % 4 = (N.card : ℤ) % 4 at hmod
  have hc := card_union_of_disjoint hd
  have hp : P ∈ sides (P ∪ N) :=
    mem_filter.mpr ⟨mem_powerset.mpr subset_union_left, hmark, by omega⟩
  have hN : (P ∪ N) \ P = N := by
    ext k
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hk | hk, h⟩
      · exact False.elim (h hk)
      · exact hk
    · intro hk; exact ⟨Or.inr hk, fun h => disjoint_left.mp hd h hk⟩
  unfold covered
  apply mem_biUnion.mpr
  refine ⟨P ∪ N, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_biUnion.mpr ⟨P, hp, ?_⟩⟩
  rw [hN]
  exact mem_bad.mpr heq

lemma mem_three_sizes {α : Type*} [DecidableEq α] (family : ℕ → Finset α)
    {x : α} {n : ℕ} (hx : x ∈ family n) (hn : n = 4 ∨ n = 6 ∨ n = 8) :
    x ∈ (family 4 ∪ family 6) ∪ family 8 := by
  simp only [mem_union]
  rcases hn with rfl | rfl | rfl
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

set_option maxRecDepth 5000 in
lemma covers_relation {W : Finset ℤ} (hW : ∀ x ∈ W, x % 4 = 1)
    (e : Sample W) {P N : Finset Slot} (hd : Disjoint P N) (hne : P ≠ N)
    (heq : weight e P = weight e N) :
    e ∈ covered W 4 ∪ covered W 6 ∪ covered W 8 := by
  classical
  have hmod := (weight_mod hW e P).symm.trans (heq ▸ weight_mod hW e N)
  change (P.card : ℤ) % 4 = (N.card : ℤ) % 4 at hmod
  have hc := card_union_of_disjoint hd
  have hub : (P ∪ N).card ≤ 8 := by simpa using card_le_univ (P ∪ N)
  have hnsmall : ¬ (P.card = N.card ∧ P.card ≤ 1) := by
    rintro ⟨hcPN, hp⟩
    rcases Nat.eq_zero_or_pos P.card with hz | hpos
    · exact hne (by rw [card_eq_zero.mp hz, card_eq_zero.mp (by omega : N.card = 0)])
    · obtain ⟨i, rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
      obtain ⟨j, rfl⟩ := card_eq_one.mp (by simpa using hcPN.symm : N.card = 1)
      simp only [weight, sum_singleton] at heq
      exact hne (by rw [e.injective (Subtype.ext heq)])
  have hs : (P ∪ N).card = 4 ∨ (P ∪ N).card = 6 ∨ (P ∪ N).card = 8 := by omega
  have hneI : (P ∪ N).Nonempty := card_pos.mp (by omega)
  have hcover : e ∈ covered W (P ∪ N).card := by
    rcases mem_union.mp (mark_mem hneI) with hP | hN
    · exact oriented_hit hW hd heq hP
    · simpa [union_comm N P] using oriented_hit hW hd.symm heq.symm
        (show mark (N ∪ P) ∈ N by rwa [union_comm N P])
  exact mem_three_sizes (covered W) hcover hs

lemma all_covered {W : Finset ℤ} (hW : ∀ x ∈ W, x % 4 = 1)
    (hno : ∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) :
    (univ : Finset (Sample W)) ⊆ covered W 4 ∪ covered W 6 ∪ covered W 8 := by
  classical
  intro e _
  let g : Slot ↪ ℤ := e.trans (Function.Embedding.subtype (fun z => z ∈ W))
  let D := univ.map g
  have hDW : D ⊆ W := by
    intro x hx; obtain ⟨k, _, rfl⟩ := mem_map.mp hx; exact (e k).property
  have hDc : D.card = 8 := by simp [D]
  obtain ⟨T, U, hT, hU, hd, hne, heq⟩ :=
    not_addDissociated_iff_exists_disjoint.mp (hno D hDW hDc)
  rw [coe_subset] at hT hU
  let pre (S : Finset ℤ) := (univ : Finset Slot).filter (fun k => g k ∈ S)
  have recover (S : Finset ℤ) (hS : S ⊆ D) : (pre S).map g = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hk).2
    · intro hx
      obtain ⟨k, _, rfl⟩ := mem_map.mp (hS hx)
      exact mem_map.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have wk (S : Finset ℤ) (hS : S ⊆ D) : weight e (pre S) = S.sum id := by
    conv_rhs => rw [← recover S hS, sum_map]
    rfl
  apply covers_relation hW e (P := pre T) (N := pre U)
  · exact disjoint_left.mpr fun k ht hu =>
      disjoint_left.mp hd (mem_filter.mp ht).2 (mem_filter.mp hu).2
  · intro hh
    exact hne ((recover T hT).symm.trans ((congrArg (fun S => S.map g) hh).trans (recover U hU)))
  · rw [wk T hT, wk U hU]
    exact heq

theorem sparse_case {W : Finset ℤ} (hW : W.card = 63) (hr : ∀ x ∈ W, x % 4 = 1)
    (hsparse : ∀ t, (pairReps W t).card ≤ 4) :
    ∃ D ⊆ W, D.card = 8 ∧ AddDissociated (D : Set ℤ) := by
  classical
  by_contra hno
  push Not at hno
  have hc := card_le_card (all_covered hr hno)
  have h46 := card_union_le (covered W 4) (covered W 6)
  have h468 := card_union_le (covered W 4 ∪ covered W 6) (covered W 8)
  have h4 := covered_count hW hsparse (s := 4) (by decide)
  have h6 := covered_count hW hsparse (s := 6) (by decide)
  have h8 := covered_count hW hsparse (s := 8) (by decide)
  have ht : (univ : Finset (Sample W)).card = Nat.descFactorial 63 8 := by
    simp [Sample, hW]
  rw [ht] at hc
  rw [show Nat.descFactorial 63 8 = 156155114183040 by decide] at hc
  norm_num [Nat.choose, Nat.descFactorial] at h4 h6 h8
  omega

end Erdos963W65Pairs

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro S hc hr hp
  exact Erdos963W65Pairs.sparse_case hc hr hp
