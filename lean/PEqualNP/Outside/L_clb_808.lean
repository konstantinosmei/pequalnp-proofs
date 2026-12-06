import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_808_aux

-- Exact cover families are classified by their overlap graphs.
-- Each rectangle table is verified by splitting on the top gate of a formula.

namespace UniformExactCover

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def covered (blocks : ι → Finset α) (selected : Finset ι) : Finset α :=
  selected.biUnion blocks

def Independent (blocks : ι → Finset α) (selected : Finset ι) : Prop :=
  ∀ b ∈ selected, ∀ c ∈ selected, b ≠ c → Disjoint (blocks b) (blocks c)

def Exact (blocks : ι → Finset α) (selected : Finset ι) : Prop :=
  Independent blocks selected ∧ covered blocks selected = covered blocks Finset.univ

omit [Fintype ι] in
theorem cardinal_covered {blocks : ι → Finset α} {selected : Finset ι} {k : ℕ}
    (uniform : ∀ b, (blocks b).card = k) (independent : Independent blocks selected) :
    (covered blocks selected).card = selected.card * k := by
  rw [covered, Finset.card_biUnion]
  · simp [uniform, Nat.mul_comm]
  · exact independent


theorem exact_iff_maximum_independent {blocks : ι → Finset α} {reference selected : Finset ι}
    {k : ℕ} (positive : 0 < k) (uniform : ∀ b, (blocks b).card = k)
    (referenceExact : Exact blocks reference) :
    Exact blocks selected ↔
      Independent blocks selected ∧ ∀ other, Independent blocks other → other.card ≤ selected.card := by
  have sharedCard : (covered blocks Finset.univ).card = reference.card * k := by
    rw [← referenceExact.2, cardinal_covered uniform referenceExact.1]
  have subset (s : Finset ι) : covered blocks s ⊆ covered blocks Finset.univ :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ s)
  have atMost (s : Finset ι) (h : Independent blocks s) : s.card ≤ reference.card := by
    have cards := Finset.card_le_card (subset s)
    rw [cardinal_covered uniform h, sharedCard] at cards
    exact Nat.le_of_mul_le_mul_right cards positive
  constructor
  · intro hs
    have equal := cardinal_covered uniform hs.1
    rw [hs.2, sharedCard] at equal
    have atLeast : reference.card ≤ selected.card := Nat.le_of_mul_le_mul_right equal.le positive
    exact ⟨hs.1, fun other h => (atMost other h).trans atLeast⟩
  · rintro ⟨hi, maxCard⟩
    refine ⟨hi, Finset.eq_of_subset_of_card_le (subset selected) ?_⟩
    rw [sharedCard, cardinal_covered uniform hi]
    exact Nat.mul_le_mul_right k (maxCard reference referenceExact.1)

theorem exact_congr {blocks other : ι → Finset α} {refBlocks refOther selected : Finset ι}
    {k l : ℕ} (positiveK : 0 < k) (positiveL : 0 < l)
    (uniformK : ∀ b, (blocks b).card = k) (uniformL : ∀ b, (other b).card = l)
    (someBlocks : Exact blocks refBlocks) (someOther : Exact other refOther)
    (sameOverlap : ∀ b c, b ≠ c → (Disjoint (blocks b) (blocks c) ↔ Disjoint (other b) (other c))) :
    Exact blocks selected ↔ Exact other selected := by
  have same (s : Finset ι) : Independent blocks s ↔ Independent other s := by
    constructor
    · intro hs b hb c hc ne
      exact (sameOverlap b c ne).mp (hs b hb c hc ne)
    · intro hs b hb c hc ne
      exact (sameOverlap b c ne).mpr (hs b hb c hc ne)
  rw [exact_iff_maximum_independent positiveK uniformK someBlocks,
    exact_iff_maximum_independent positiveL uniformL someOther, same]
  simp only [same]

def selectedBy {n : ℕ} (s : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun b => s b = 1

theorem exact_selectedBy_iff {n : ℕ} (blocks : Fin n → Finset α) (s : Fin n → Fin 2) :
    Exact blocks (selectedBy s) ↔
      (∀ b c, s b = 1 → s c = 1 → b ≠ c → Disjoint (blocks b) (blocks c)) ∧
      (∀ p b, p ∈ blocks b → ∃ c, s c = 1 ∧ p ∈ blocks c) := by
  have members (b : Fin n) : b ∈ selectedBy s ↔ s b = 1 := by simp [selectedBy]
  have sub : covered blocks (selectedBy s) ⊆ covered blocks Finset.univ :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)
  constructor
  · intro exactCover
    refine ⟨fun b c hb hc ne => exactCover.1 b ((members b).mpr hb) c ((members c).mpr hc) ne, ?_⟩
    intro p b hp
    have mem : p ∈ covered blocks Finset.univ := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hp⟩
    rw [← exactCover.2] at mem
    obtain ⟨c, hc, hit⟩ := Finset.mem_biUnion.mp mem
    exact ⟨c, (members c).mp hc, hit⟩
  · rintro ⟨hi, fallback⟩
    refine ⟨fun b hb c hc ne => hi b c ((members b).mp hb) ((members c).mp hc) ne,
      Finset.Subset.antisymm sub ?_⟩
    intro p hp
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨c, hc, hit⟩ := fallback p b hb
    exact Finset.mem_biUnion.mpr ⟨c, (members c).mpr hc, hit⟩

def accepts {n : ℕ} (blocks : Fin n → Finset α) (x : Fin (n * 2) → Bool) : Prop :=
  ∃ s : Fin n → Fin 2, Exact blocks (selectedBy s) ∧
    ∀ b, x (finProdFinEquiv (b, s b)) = true

theorem accepts_congr {n k l : ℕ} {blocks other : Fin n → Finset α}
    {refBlocks refOther : Finset (Fin n)} (positiveK : 0 < k) (positiveL : 0 < l)
    (uniformK : ∀ b, (blocks b).card = k) (uniformL : ∀ b, (other b).card = l)
    (someBlocks : Exact blocks refBlocks) (someOther : Exact other refOther)
    (sameOverlap : ∀ b c, b ≠ c → (Disjoint (blocks b) (blocks c) ↔ Disjoint (other b) (other c)))
    (x : Fin (n * 2) → Bool) : accepts blocks x ↔ accepts other x := by
  simp only [accepts, exact_congr positiveK positiveL uniformK uniformL someBlocks someOther sameOverlap]

end UniformExactCover

namespace ExactCoverBand.OverlapSupport

open UniformExactCover

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

def MaxIndependent (overlap : ι → ι → Prop) (s : Finset ι) : Prop :=
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ overlap i j) ∧
  ∀ t : Finset ι, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ overlap i j) → t.card ≤ s.card

def CoverClique (overlap : ι → ι → Prop) (s : Finset ι) : Prop :=
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → overlap i j) ∧
  ∀ t : Finset ι, MaxIndependent overlap t → (s ∩ t).card = 1

def Supports (overlap : ι → ι → Prop) : Prop :=
  (∀ i, ∃ s, i ∈ s ∧ CoverClique overlap s) ∧
  ∀ i j, i ≠ j → overlap i j → ∃ s, i ∈ s ∧ j ∈ s ∧ CoverClique overlap s

def overlaps (blocks : ι → Finset α) (i j : ι) : Prop := ¬ Disjoint (blocks i) (blocks j)

variable {κ : Type*} [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem related_map_iff (p : ι ≃ κ) (r : ι → ι → Prop) (q : κ → κ → Prop)
    (other : ∀ i j, i ≠ j → (r i j ↔ q (p i) (p j))) (s : Finset ι) :
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i j) ↔
    (∀ a ∈ s.map p.toEmbedding, ∀ b ∈ s.map p.toEmbedding, a ≠ b → q a b) := by
  constructor
  · intro h a ha b hb different
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    have ne : i ≠ j := fun eq => different (congrArg p eq)
    exact (other i j ne).mp (h i hi j hj ne)
  · intro h i hi j hj ne
    exact (other i j ne).mpr (h (p i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      (p j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩) (fun eq => ne (p.injective eq)))

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem map_symm_map (p : ι ≃ κ) (s : Finset κ) :
    (s.map p.symm.toEmbedding).map p.toEmbedding = s := by
  ext a
  simp

omit [Fintype ι] [DecidableEq α] in
theorem maxIndependent_map_iff (p : ι ≃ κ) (r : ι → ι → Prop) (q : κ → κ → Prop)
    (other : ∀ i j, i ≠ j → (r i j ↔ q (p i) (p j))) (s : Finset ι) :
    MaxIndependent r s ↔ MaxIndependent q (s.map p.toEmbedding) := by
  have independent := related_map_iff p (fun i j => ¬ r i j) (fun a b => ¬ q a b)
    (fun i j ne => not_congr (other i j ne))
  constructor
  · rintro ⟨hs, maximal⟩
    refine ⟨(independent s).mp hs, ?_⟩
    intro t ht
    have mapped := map_symm_map p t
    simpa only [Finset.card_map] using maximal _ ((independent (t.map p.symm.toEmbedding)).mpr
      (by simpa only [mapped] using ht))
  · rintro ⟨hs, maximal⟩
    refine ⟨(independent s).mpr hs, ?_⟩
    intro t ht
    simpa only [Finset.card_map] using maximal _ ((independent t).mp ht)

omit [Fintype ι] [DecidableEq α] in
theorem coverClique_map_iff (p : ι ≃ κ) (r : ι → ι → Prop) (q : κ → κ → Prop)
    (other : ∀ i j, i ≠ j → (r i j ↔ q (p i) (p j))) (s : Finset ι) :
    CoverClique r s ↔ CoverClique q (s.map p.toEmbedding) := by
  have intersection (t : Finset ι) :
      (s.map p.toEmbedding ∩ t.map p.toEmbedding).card = (s ∩ t).card := by
    rw [← Finset.map_inter, Finset.card_map]
  constructor
  · rintro ⟨hs, meets⟩
    refine ⟨(related_map_iff p r q other s).mp hs, ?_⟩
    intro t ht
    have mapped := map_symm_map p t
    have hm := (maxIndependent_map_iff p r q other (t.map p.symm.toEmbedding)).mpr
      (by simpa only [mapped] using ht)
    simpa only [mapped] using (intersection _).trans (meets _ hm)
  · rintro ⟨hs, meets⟩
    refine ⟨(related_map_iff p r q other s).mpr hs, ?_⟩
    intro t ht
    exact (intersection t).symm.trans (meets _ ((maxIndependent_map_iff p r q other t).mp ht))

omit [Fintype ι] [DecidableEq α] in
theorem supports_of_equiv (p : ι ≃ κ) (r : ι → ι → Prop) (q : κ → κ → Prop)
    (other : ∀ i j, i ≠ j → (r i j ↔ q (p i) (p j))) (hs : Supports r) : Supports q := by
  have liftClique : ∀ s, CoverClique r s → CoverClique q (s.map p.toEmbedding) :=
    fun s => (coverClique_map_iff p r q other s).mp
  constructor
  · intro a
    obtain ⟨s, hm, hc⟩ := hs.1 (p.symm a)
    exact ⟨s.map p.toEmbedding, Finset.mem_map.mpr ⟨_, hm, p.apply_symm_apply a⟩, liftClique s hc⟩
  · intro a b ne edge
    have inverseNe : p.symm a ≠ p.symm b := fun same => ne (p.symm.injective same)
    have inverseEdge : r (p.symm a) (p.symm b) :=
      (other _ _ inverseNe).mpr (by simpa only [p.apply_symm_apply] using edge)
    obtain ⟨s, ha, hb, hc⟩ := hs.2 _ _ inverseNe inverseEdge
    exact ⟨s.map p.toEmbedding, Finset.mem_map.mpr ⟨_, ha, p.apply_symm_apply a⟩,
      Finset.mem_map.mpr ⟨_, hb, p.apply_symm_apply b⟩, liftClique s hc⟩

omit [DecidableEq ι] in
theorem exact_iff_maxIndependent {blocks : ι → Finset α} {reference t : Finset ι}
    {k : ℕ} (positive : 0 < k) (uniform : ∀ b, (blocks b).card = k)
    (referenceExact : Exact blocks reference) : Exact blocks t ↔ MaxIndependent (overlaps blocks) t := by
  classical
  simpa [MaxIndependent, overlaps, Independent] using
    (exact_iff_maximum_independent (selected := t) positive uniform referenceExact)

private def memberships (blocks : ι → Finset α) (p : α) : Finset ι :=
  Finset.univ.filter fun i => p ∈ blocks i

omit [DecidableEq ι] in
private theorem mem_memberships {blocks : ι → Finset α} {p : α} {i : ι} :
    i ∈ memberships blocks p ↔ p ∈ blocks i := by simp [memberships]

private theorem point_meets_cover {blocks : ι → Finset α} {t : Finset ι} {p : α}
    (hp : p ∈ covered blocks Finset.univ) (exactCover : Exact blocks t) :
    (memberships blocks p ∩ t).card = 1 := by
  rw [Finset.card_eq_one_iff_existsUnique]
  rw [← exactCover.2] at hp
  obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp hp
  refine ⟨i, Finset.mem_inter.mpr ⟨mem_memberships.mpr hit, hi⟩, ?_⟩
  intro j hj
  obtain ⟨hjp, hjt⟩ := Finset.mem_inter.mp hj
  by_contra! other
  have disjoint := exactCover.1 j hjt i hi other
  exact Finset.disjoint_left.mp disjoint (mem_memberships.mp hjp) hit

theorem point_coverClique {blocks : ι → Finset α} {reference : Finset ι} {p : α}
    {k : ℕ} (positive : 0 < k) (uniform : ∀ b, (blocks b).card = k)
    (referenceExact : Exact blocks reference) (hp : p ∈ covered blocks Finset.univ) :
    CoverClique (overlaps blocks) (memberships blocks p) := by
  refine ⟨?_, ?_⟩
  · intro i hi j hj _ hdisj
    exact Finset.disjoint_left.mp hdisj (mem_memberships.mp hi) (mem_memberships.mp hj)
  · intro t maximum
    exact point_meets_cover hp ((exact_iff_maxIndependent positive uniform referenceExact).mpr maximum)


theorem uniform_overlap_supports {blocks : ι → Finset α} {reference : Finset ι} {k : ℕ}
    (positive : 0 < k) (uniform : ∀ b, (blocks b).card = k)
    (referenceExact : Exact blocks reference) : Supports (overlaps blocks) := by
  constructor
  · intro i
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [uniform]; exact positive : 0 < (blocks i).card)
    exact ⟨memberships blocks p, mem_memberships.mpr hp,
      point_coverClique positive uniform referenceExact (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)⟩
  · intro i j _ shared
    obtain ⟨p, hp⟩ := Finset.not_disjoint_iff_nonempty_inter.mp shared
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hp
    exact ⟨memberships blocks p, mem_memberships.mpr hi, mem_memberships.mpr hj,
      point_coverClique positive uniform referenceExact (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩

end ExactCoverBand.OverlapSupport

namespace ExactCoverBand

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)

def positiveNames {n : ℕ} : DMFormula n → Finset (Fin n)
  | .lit i true => {i}
  | .lit _ false => ∅
  | .and l r | .or l r => positiveNames l ∪ positiveNames r

theorem positiveNames_card {n : ℕ} (φ : DMFormula n) : (positiveNames φ).card ≤ φ.leaves := by
  induction φ with
  | lit i b => cases b <;> simp [positiveNames, DMFormula.leaves]
  | and l r hl hr | or l r hl hr =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hl hr)

theorem unchanged_true_without_positive_name {n : ℕ} (φ : DMFormula n)
    {x y : Fin n → Bool} {p : Fin n} (hmiss : p ∉ positiveNames φ)
    (equal : ∀ i, i ≠ p → x i = y i) (hy : y p = false) :
    φ.eval x = true → φ.eval y = true := by
  induction φ with
  | lit i b =>
    cases b
    · by_cases hi : i = p
      · subst i
        simp [DMFormula.eval, hy]
      · simp [DMFormula.eval, equal i hi]
    · have hi : i ≠ p := by simpa [positiveNames, ne_comm] using hmiss
      simp [DMFormula.eval, equal i hi]
  | and l r il ir =>
    simp only [positiveNames, Finset.mem_union, not_or] at hmiss
    simp only [DMFormula.eval, Bool.and_eq_true]
    exact fun h => ⟨il hmiss.1 h.1, ir hmiss.2 h.2⟩
  | or l r il ir =>
    simp only [positiveNames, Finset.mem_union, not_or] at hmiss
    simp only [DMFormula.eval, Bool.or_eq_true]
    exact fun h => h.imp (il hmiss.1) (ir hmiss.2)

def accepts {n : ℕ} (valid : (Fin n → Fin 2) → Prop) (x : Fin (n * 2) → Bool) : Prop :=
  ∃ s, valid s ∧ ∀ b, x (finProdFinEquiv (b, s b)) = true

def weight {m : ℕ} (x : Fin m → Bool) : ℕ := ∑ i, (x i).toNat

def assignment {m : ℕ} (active : Finset (Fin m)) : Fin m → Bool := fun i => decide (i ∈ active)

private theorem weight_assignment {m : ℕ} (active : Finset (Fin m)) :
    weight (assignment active) = active.card := by
  have bit (i : Fin m) : (assignment active i).toNat = if i ∈ active then 1 else 0 := by
    by_cases hi : i ∈ active <;> simp [assignment, hi]
  simp only [weight, bit]
  rw [Finset.sum_boole]
  simp

def baseSupport {n : ℕ} (s : Fin n → Fin 2) : Finset (Fin (n * 2)) :=
  Finset.univ.image fun b => finProdFinEquiv (b, s b)

private theorem baseSupport_card {n : ℕ} (s : Fin n → Fin 2) : (baseSupport s).card = n := by
  unfold baseSupport
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)

private theorem indexed_mem_baseSupport {n : ℕ} (s : Fin n → Fin 2) (b : Fin n) (v : Fin 2) :
    finProdFinEquiv (b, v) ∈ baseSupport s ↔ v = s b := by
  simp only [baseSupport, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨rfl, hv⟩ := Prod.mk.inj (finProdFinEquiv.injective hc)
    exact hv.symm
  · rintro rfl
    exact ⟨b, rfl⟩

def usedNames {n : ℕ} (valid : (Fin n → Fin 2) → Prop) [DecidablePred valid] :
    Finset (Fin (n * 2)) := (Finset.univ.filter valid).biUnion baseSupport


theorem usedNames_subset_positiveNames {n : ℕ} (hn : 1 < n)
    (valid : (Fin n → Fin 2) → Prop) [DecidablePred valid] (φ : DMFormula (n * 2))
    (correct : ∀ x, weight x ∈ Finset.Icc n (n + 2) →
      (φ.eval x = true ↔ accepts valid x)) : usedNames valid ⊆ positiveNames φ := by
  intro p hp
  obtain ⟨s, hs, hp⟩ := Finset.mem_biUnion.mp hp
  have good := (Finset.mem_filter.mp hs).2
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨c, hbc⟩ : ∃ c : Fin n, b ≠ c := by
    let a : Fin n := ⟨0, by omega⟩
    let d : Fin n := ⟨1, by omega⟩
    by_cases h : b = a
    · exact ⟨d, fun he => by have := congrArg Fin.val (h.symm.trans he); contradiction⟩
    · exact ⟨a, h⟩
  obtain ⟨alt, halt⟩ : ∃ v : Fin 2, v ≠ s c := by
    by_cases h : s c = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, Ne.symm h⟩
  let p := finProdFinEquiv (b, s b)
  let q := finProdFinEquiv (c, alt)
  let S := insert q (baseSupport s)
  let x := assignment S
  let y := assignment (S.erase p)
  have hq : q ∉ baseSupport s := by simpa only [q, indexed_mem_baseSupport] using halt
  have hpS : p ∈ S := Finset.mem_insert_of_mem
    ((indexed_mem_baseSupport s b (s b)).mpr rfl)
  have hS : S.card = n + 1 := by simp [S, hq, baseSupport_card]
  have hx : weight x ∈ Finset.Icc n (n + 2) := by
    rw [weight_assignment, hS, Finset.mem_Icc]
    omega
  have hy : weight y ∈ Finset.Icc n (n + 2) := by
    rw [weight_assignment, Finset.card_erase_of_mem hpS, hS, Finset.mem_Icc]
    omega
  have xp : φ.eval x = true := (correct x hx).mpr ⟨s, good, fun j => by
    simp [x, assignment, S, indexed_mem_baseSupport]⟩
  have ymiss (v : Fin 2) : y (finProdFinEquiv (b, v)) = false := by
    simp only [y, assignment, decide_eq_false_iff_not, Finset.mem_erase, S, Finset.mem_insert,
      indexed_mem_baseSupport]
    rintro ⟨hp, eq | eq⟩
    · exact hbc (congrArg Prod.fst (finProdFinEquiv.injective eq))
    · exact hp (congrArg (fun u => finProdFinEquiv (b, u)) eq)
  by_contra missing
  have yp := unchanged_true_without_positive_name φ missing (x := x) (y := y)
    (fun j hj => by simp [x, y, p, assignment, hj]) (ymiss (s b)) xp
  obtain ⟨t, _, reads⟩ := (correct y hy).mp yp
  exact Bool.noConfusion ((ymiss (t b)).symm.trans (reads b))

theorem band_leaf_lower_bound {n : ℕ} (hn : 1 < n)
    (valid : (Fin n → Fin 2) → Prop) [DecidablePred valid] (φ : DMFormula (n * 2))
    (correct : ∀ x, weight x ∈ Finset.Icc n (n + 2) →
      (φ.eval x = true ↔ accepts valid x)) : (usedNames valid).card ≤ φ.leaves :=
  (Finset.card_le_card (usedNames_subset_positiveNames hn valid φ correct)).trans (positiveNames_card φ)

private theorem exists_monotone_of_tight_support {n : ℕ} (φ : DMFormula n)
    (tight : φ.leaves ≤ (positiveNames φ).card) :
    ∃ ψ : Formula n, ψ.leaves.length = φ.leaves ∧ ∀ x, ψ.eval x = φ.eval x := by
  induction φ with
  | lit i polarity =>
    cases polarity
    · simp [DMFormula.leaves, positiveNames] at tight
    · exact ⟨.leaf i, rfl, fun _ => rfl⟩
  | and l r il ir | or l r il ir =>
    have total := tight.trans (Finset.card_union_le (positiveNames l) (positiveNames r))
    change l.leaves + r.leaves ≤ (positiveNames l).card + (positiveNames r).card at total
    have left := positiveNames_card l
    have right := positiveNames_card r
    obtain ⟨ψl, lenl, evall⟩ := il (by omega)
    obtain ⟨ψr, lenr, evalr⟩ := ir (by omega)
    first
    | exact ⟨.node .and ψl ψr, by simp [Formula.leaves, DMFormula.leaves, lenl, lenr],
        fun x => by exact congrArg₂ Bool.and (evall x) (evalr x)⟩
    | exact ⟨.node .or ψl ψr, by simp [Formula.leaves, DMFormula.leaves, lenl, lenr],
        fun x => by exact congrArg₂ Bool.or (evall x) (evalr x)⟩


theorem no_separation_within_one_of_support {n : ℕ} (hn : 1 < n)
    (valid : (Fin n → Fin 2) → Prop) [DecidablePred valid]
    (φ : DMFormula (n * 2)) (ψ : Formula (n * 2))
    (correct : ∀ x, weight x ∈ Finset.Icc n (n + 2) → (φ.eval x = true ↔ accepts valid x))
    (correctMono : ∀ x, weight x ∈ Finset.Icc n (n + 2) → (ψ.eval x = true ↔ accepts valid x))
    (cap : ψ.leaves.length ≤ (usedNames valid).card + 1) :
    ∃ ψ' : Formula (n * 2), ψ'.leaves.length ≤ φ.leaves ∧
      ∀ x, weight x ∈ Finset.Icc n (n + 2) → (ψ'.eval x = true ↔ accepts valid x) := by
  by_cases h : ψ.leaves.length ≤ φ.leaves
  · exact ⟨ψ, h, correctMono⟩
  · have active := Finset.card_le_card (usedNames_subset_positiveNames hn valid φ correct)
    obtain ⟨ψ', len, same⟩ := exists_monotone_of_tight_support φ (by omega)
    exact ⟨ψ', len.le, fun x hx => by rw [same]; exact correct x hx⟩

end ExactCoverBand

namespace ExactCoverBand.FormulaRoot

open PEqualNP.MetaComplexity (DMFormula)

def names {n : ℕ} : DMFormula n → Finset (Fin n)
  | .lit i _ => {i}
  | .and l r | .or l r => names l ∪ names r

theorem positive_subset_names {n : ℕ} (φ : DMFormula n) : positiveNames φ ⊆ names φ := by
  induction φ with
  | lit i b => cases b <;> simp [positiveNames, names]
  | and l r il ir | or l r il ir => exact Finset.union_subset_union il ir

private theorem names_card_leaves {n : ℕ} (φ : DMFormula n) : (names φ).card ≤ φ.leaves := by
  induction φ with
  | lit i b => simp [names, DMFormula.leaves]
  | and l r il ir | or l r il ir => exact (Finset.card_union_le _ _).trans (Nat.add_le_add il ir)

private theorem names_nonempty {n : ℕ} (φ : DMFormula n) : (names φ).Nonempty := by
  induction φ with
  | lit i b => exact ⟨i, by simp [names]⟩
  | and l r il _ | or l r il _ => exact il.mono Finset.subset_union_left

theorem names_congr {n : ℕ} (φ : DMFormula n) {x y : Fin n → Bool}
    (h : ∀ i ∈ names φ, x i = y i) : φ.eval x = φ.eval y := by
  induction φ with
  | lit i p => simp [DMFormula.eval, h i (by simp [names])]
  | and l r il ir | or l r il ir =>
    have left := il (fun i hi => h i (Finset.mem_union_left _ hi))
    have right := ir (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [DMFormula.eval, left, right]

private theorem literal_of_leaves_one {n : ℕ} (φ : DMFormula n) (one : φ.leaves = 1) :
    ∃ i b, φ = .lit i b := by
  have positive (τ : DMFormula n) : 0 < τ.leaves :=
    (Finset.card_pos.mpr (names_nonempty τ)).trans_le (names_card_leaves τ)
  cases φ with
  | lit i b => exact ⟨i, b, rfl⟩
  | and l r | or l r =>
    have hl := positive l
    have hr := positive r
    simp only [DMFormula.leaves] at one
    omega

abbrev ProjectionConflict {n : ℕ} (domain : (Fin n → Bool) → Prop) (target : (Fin n → Bool) → Bool)
    (fixed : Bool) (a b : Finset (Fin n)) : Prop :=
  ∃ z : Fin n → Bool, domain z ∧ target z = !fixed ∧
    (∃ x : Fin n → Bool, domain x ∧ target x = fixed ∧ ∀ i ∈ a, x i = z i) ∧
    (∃ y : Fin n → Bool, domain y ∧ target y = fixed ∧ ∀ i ∈ b, y i = z i)

private def combine {n : ℕ} (fixed : Bool) (l r : DMFormula n) : DMFormula n :=
  if fixed then .and l r else .or l r

private theorem combine_eq_iff {n : ℕ} (fixed : Bool) (l r : DMFormula n) (x : Fin n → Bool) :
    (combine fixed l r).eval x = fixed ↔ l.eval x = fixed ∧ r.eval x = fixed := by
  cases fixed <;> simp [combine, DMFormula.eval, Bool.or_eq_false_iff]


theorem lower_by_projections {n : ℕ} (hn : 1 < n)
    (domain : (Fin n → Bool) → Prop) (target : (Fin n → Bool) → Bool)
    (rootCert : ∀ (fixed : Bool) (a b : Finset (Fin n)), a.Nonempty → b.Nonempty →
      a ∪ b = Finset.univ → a.card + b.card ≤ n + 1 →
      (a.card = 1 ∧ b = Finset.univ) ∨ (a = Finset.univ ∧ b.card = 1) ∨
        ProjectionConflict domain target fixed a b)
    (literalCert : ∀ (i : Fin n) (pol fixed : Bool),
      ∃ x, domain x ∧ target x = fixed ∧ (DMFormula.lit i pol).eval x = !fixed)
    (φ : DMFormula n) (full : names φ = Finset.univ)
    (correct : ∀ x, domain x → φ.eval x = target x) : n + 2 ≤ φ.leaves := by
  have root (fixed : Bool) (l r : DMFormula n) (cover : names l ∪ names r = Finset.univ)
      (cap : l.leaves + r.leaves ≤ n + 1)
      (ok : ∀ x, domain x → (combine fixed l r).eval x = target x) : False := by
    have card := Nat.add_le_add (names_card_leaves l) (names_card_leaves r)
    rcases rootCert fixed (names l) (names r) (names_nonempty l) (names_nonempty r) cover
        (card.trans cap) with ⟨leftOne, rightFull⟩ | ⟨leftFull, rightOne⟩ | conflict
    · have leftCard := names_card_leaves l
      have rightCard := names_card_leaves r
      rw [leftOne] at leftCard
      simp [rightFull] at rightCard
      obtain ⟨i, pol, rfl⟩ := literal_of_leaves_one l (by omega)
      obtain ⟨x, domain, val, bad⟩ := literalCert i pol fixed
      have eq := (combine_eq_iff fixed _ _ _).mp ((ok x domain).trans val)
      have clash := eq.1.symm.trans bad
      cases fixed <;> exact Bool.noConfusion clash
    · have leftCard := names_card_leaves l
      have rightCard := names_card_leaves r
      simp [leftFull] at leftCard
      rw [rightOne] at rightCard
      obtain ⟨i, pol, rfl⟩ := literal_of_leaves_one r (by omega)
      obtain ⟨x, domain, val, bad⟩ := literalCert i pol fixed
      have eq := (combine_eq_iff fixed _ _ _).mp ((ok x domain).trans val)
      have clash := eq.2.symm.trans bad
      cases fixed <;> exact Bool.noConfusion clash
    · obtain ⟨z, hz, hzval, ⟨x, hx, hxval, hxproj⟩, ⟨y, hy, hyval, hyproj⟩⟩ := conflict
      have left := (combine_eq_iff fixed l r x).mp ((ok x hx).trans hxval)
      have right := (combine_eq_iff fixed l r y).mp ((ok y hy).trans hyval)
      have zval := (combine_eq_iff fixed l r z).mpr
        ⟨(names_congr l hxproj).symm.trans left.1, (names_congr r hyproj).symm.trans right.2⟩
      have clash := zval.symm.trans ((ok z hz).trans hzval)
      cases fixed <;> exact Bool.noConfusion clash
  by_contra small
  cases φ with
  | lit i b =>
    have card := congrArg Finset.card full
    simp [names] at card
    omega
  | and l r => exact root true l r full (by simp only [DMFormula.leaves] at small; omega) correct
  | or l r => exact root false l r full (by simp only [DMFormula.leaves] at small; omega) correct

def Fits {n : ℕ} (φ : DMFormula n) (value : Bool) (rows : (Fin n → Bool) → Prop) : Prop :=
  ∀ x, rows x → φ.eval x = value

def Blocked {n : ℕ} (support : Finset (Fin n)) (cap : ℕ)
    (positive negative : (Fin n → Bool) → Prop) : Prop :=
  ∀ φ : DMFormula n, names φ = support → φ.leaves ≤ cap →
    Fits φ true positive → Fits φ false negative → False

def forcedRows {n : ℕ} (other : Finset (Fin n))
    (fixed opposite : (Fin n → Bool) → Prop) (x : Fin n → Bool) : Prop :=
  opposite x ∧ ∃ z, fixed z ∧ ∀ i ∈ other, z i = x i

theorem blocked_below_support {n cap : ℕ} {support : Finset (Fin n)}
    {positive negative : (Fin n → Bool) → Prop} (large : cap < support.card) :
    Blocked support cap positive negative := by
  intro φ exactNames bound _ _
  have enough := names_card_leaves φ
  rw [exactNames] at enough
  omega

theorem blocked_of_agreement {n cap : ℕ} {support : Finset (Fin n)}
    {positive negative : (Fin n → Bool) → Prop} {x y : Fin n → Bool}
    (hx : positive x) (hy : negative y) (same : ∀ i ∈ support, x i = y i) :
    Blocked support cap positive negative := by
  intro φ exactNames _ yes no
  have sameEval := names_congr φ (fun i hi => same i (exactNames ▸ hi))
  exact Bool.noConfusion ((yes x hx).symm.trans (sameEval.trans (no y hy)))

private theorem constraints_of_root {n : ℕ} (dir : Bool) (l r : DMFormula n)
    (fixed opposite : (Fin n → Bool) → Prop)
    (same : Fits (combine dir l r) dir fixed) (flip : Fits (combine dir l r) (!dir) opposite) :
    Fits l dir fixed ∧ Fits r dir fixed ∧
      Fits l (!dir) (forcedRows (names r) fixed opposite) ∧
      Fits r (!dir) (forcedRows (names l) fixed opposite) := by
  have fixedL : Fits l dir fixed := fun x hx => ((combine_eq_iff dir l r x).mp (same x hx)).1
  have fixedR : Fits r dir fixed := fun x hx => ((combine_eq_iff dir l r x).mp (same x hx)).2
  refine ⟨fixedL, fixedR, ?_, ?_⟩
  · rintro x ⟨hx, z, hz, eq⟩
    have h := (names_congr r eq).symm.trans (fixedR z hz)
    have output := flip x hx
    cases dir <;> simpa [combine, DMFormula.eval, h] using output
  · rintro x ⟨hx, z, hz, eq⟩
    have h := (names_congr l eq).symm.trans (fixedL z hz)
    have output := flip x hx
    cases dir <;> simpa [combine, DMFormula.eval, h] using output


theorem blocked_by_splits {n cap : ℕ} (support : Finset (Fin n))
    (positive negative : (Fin n → Bool) → Prop)
    (literals : ∀ i p, {i} = support → 1 ≤ cap →
      Fits (.lit i p) true positive → Fits (.lit i p) false negative → False)
    (andSplits : ∀ (a b : Finset (Fin n)) (cl cr : ℕ), a.Nonempty → b.Nonempty →
      a ∪ b = support → a.card ≤ cl → b.card ≤ cr → cl + cr ≤ cap →
      Blocked a cl positive (forcedRows b positive negative) ∨
        Blocked b cr positive (forcedRows a positive negative))
    (orSplits : ∀ (a b : Finset (Fin n)) (cl cr : ℕ), a.Nonempty → b.Nonempty →
      a ∪ b = support → a.card ≤ cl → b.card ≤ cr → cl + cr ≤ cap →
      Blocked a cl (forcedRows b negative positive) negative ∨
        Blocked b cr (forcedRows a negative positive) negative) :
    Blocked support cap positive negative := by
  intro φ namesφ budget yes no
  cases φ with
  | lit i p => exact literals i p namesφ budget yes no
  | and l r =>
    have fit := constraints_of_root true l r positive negative yes no
    rcases andSplits (names l) (names r) l.leaves r.leaves (names_nonempty l) (names_nonempty r)
        namesφ (names_card_leaves l) (names_card_leaves r) budget with reject | reject
    · exact reject l rfl le_rfl fit.1 fit.2.2.1
    · exact reject r rfl le_rfl fit.2.1 fit.2.2.2
  | or l r =>
    have fit := constraints_of_root false l r negative positive no yes
    rcases orSplits (names l) (names r) l.leaves r.leaves (names_nonempty l) (names_nonempty r)
        namesφ (names_card_leaves l) (names_card_leaves r) budget with reject | reject
    · exact reject l rfl le_rfl fit.2.2.1 fit.1
    · exact reject r rfl le_rfl fit.2.2.2 fit.2.1

end ExactCoverBand.FormulaRoot

namespace ExactCoverBand.ProjectionCache

open ExactCoverBand.FormulaRoot (Blocked)


def wordRow (n mask : ℕ) : Fin n → Bool := fun i => mask.testBit i.val

def wordSupport (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => mask.testBit i.val = true

def encode {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Bool) : ℕ :=
  (List.finRange n).foldr (fun i acc => (if i ∈ s ∧ x i = true then 2 ^ i.val else 0) ||| acc) 0

theorem encode_bit {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    (encode s x).testBit i.val = if i ∈ s then x i else false := by
  have h (ys : List (Fin n)) :
      (ys.foldr (fun j acc => (if j ∈ s ∧ x j = true then 2 ^ j.val else 0) ||| acc) 0).testBit i.val =
        if i ∈ ys ∧ i ∈ s then x i else false := by
    induction ys with
    | nil => simp
    | cons j ys ih =>
      rw [List.foldr_cons, Nat.testBit_or, ih]
      by_cases eq : j = i
      · subst j
        by_cases hs : i ∈ s <;> cases hx : x i <;> simp [hs, hx]
      · have hv : j.val ≠ i.val := fun e => eq (Fin.ext e)
        by_cases test : j ∈ s ∧ x j = true <;> simp [test, Nat.testBit_two_pow, hv, Ne.symm eq]
  simpa only [encode, List.mem_finRange, true_and] using h (List.finRange n)

end ExactCoverBand.ProjectionCache

namespace ExactCoverBand.OverlapCodes

open ExactCoverBand.ProjectionCache (encode encode_bit)

abbrev GraphCode := Fin 32768

def edgeAt : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5), (2, 3),
    (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def edgeIndex (i j : Fin 6) : Fin 15 :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  Fin.ofNat _ (lo * (11 - lo) / 2 + (hi - lo - 1))

theorem edgeIndex_comm (i j : Fin 6) : edgeIndex i j = edgeIndex j i := by
  simp [edgeIndex, min_comm, max_comm]

theorem edgeAtIndex {i j : Fin 6} (lt : i < j) : edgeAt (edgeIndex i j) = (i, j) := by
  fin_cases i <;> fin_cases j <;> first | decide +kernel | simp at lt

abbrev adjacent (g : GraphCode) (i j : Fin 6) : Prop :=
  i ≠ j ∧ g.val.testBit (edgeIndex i j).val = true

theorem adjacent_comm (g : GraphCode) (i j : Fin 6) : adjacent g i j ↔ adjacent g j i := by
  unfold adjacent
  rw [edgeIndex_comm i j, ne_comm]

def encodeRelation (e : Fin 6 → Fin 6 → Bool) : GraphCode :=
  ⟨encode Finset.univ (fun k => e (edgeAt k).1 (edgeAt k).2) % 32768, Nat.mod_lt _ (by decide)⟩

theorem encodeRelation_bit (e : Fin 6 → Fin 6 → Bool) (k : Fin 15) :
    (encodeRelation e).val.testBit k.val = e (edgeAt k).1 (edgeAt k).2 := by
  change (encode Finset.univ _ % 2 ^ 15).testBit k.val = _
  rw [Nat.testBit_mod_two_pow]
  simp [k.isLt, encode_bit]

theorem adjacent_encode_of_lt (e : Fin 6 → Fin 6 → Bool) {i j : Fin 6} (lt : i < j) :
    adjacent (encodeRelation e) i j ↔ e i j = true := by
  unfold adjacent
  rw [encodeRelation_bit, edgeAtIndex lt]
  exact and_iff_right (by exact ne_of_lt lt)

theorem adjacent_encode (e : Fin 6 → Fin 6 → Bool) (symm : ∀ a b, e a b = e b a)
    {i j : Fin 6} (distinct : i ≠ j) : adjacent (encodeRelation e) i j ↔ e i j = true := by
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact adjacent_encode_of_lt e lt
  · rw [adjacent_comm, symm i j]
    exact adjacent_encode_of_lt e gt

def relabel (g : GraphCode) (p : Equiv.Perm (Fin 6)) : GraphCode :=
  encodeRelation fun i j => decide (adjacent g (p i) (p j))

theorem relabel_mono_bits {g h : GraphCode} (p : Equiv.Perm (Fin 6))
    (bits : ∀ i, g.val.testBit i = true → h.val.testBit i = true) :
    (relabel g p).val ≤ (relabel h p).val := by
  apply Nat.le_of_testBit
  intro i hi
  by_cases low : i < 15
  · let k : Fin 15 := ⟨i, low⟩
    change (relabel g p).val.testBit k.val = true at hi
    change (relabel h p).val.testBit k.val = true
    rw [relabel, encodeRelation_bit] at hi ⊢
    have edge := of_decide_eq_true hi
    exact decide_eq_true ⟨edge.1, bits _ edge.2⟩
  · have bound : (relabel g p).val < 2 ^ i :=
      (relabel g p).isLt.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 15 ≤ i by omega))
    rw [Nat.testBit_lt_two_pow bound] at hi
    contradiction

theorem adjacent_relabel (g : GraphCode) (p : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    adjacent (relabel g p) i j ↔ adjacent g (p i) (p j) := by
  by_cases same : i = j
  · subst j
    simp [adjacent]
  · have symm (a b : Fin 6) : decide (adjacent g (p a) (p b)) =
        decide (adjacent g (p b) (p a)) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using adjacent_comm g (p a) (p b)
    simpa only [relabel, decide_eq_true_eq] using adjacent_encode _ symm same

def swap (k : Fin 15) : Equiv.Perm (Fin 6) :=
  Equiv.swap (edgeAt k).1 (edgeAt k).2

abbrev Stable (g : GraphCode) : Prop :=
  ∀ k : Fin 15, g.val ≤ (relabel g (swap k)).val

theorem stable_representative (g : GraphCode) :
    ∃ h : GraphCode, ∃ p : Equiv.Perm (Fin 6),
      Stable h ∧ ∀ i j, adjacent h i j ↔ adjacent g (p i) (p j) := by
  induction g using (measure (fun g : GraphCode => g.val)).wf.induction with
  | h g ih =>
    by_cases stable : Stable g
    · exact ⟨g, Equiv.refl _, stable, fun _ _ => Iff.rfl⟩
    · obtain ⟨k, lower⟩ : ∃ k : Fin 15, (relabel g (swap k)).val < g.val := by
        simpa only [Stable, not_forall, not_le] using stable
      obtain ⟨h, p, hs, hp⟩ := ih (relabel g (swap k)) lower
      exact ⟨h, p.trans (swap k), hs, fun i j => (hp i j).trans (adjacent_relabel ..)⟩

open OverlapSupport (MaxIndependent Supports overlaps supports_of_equiv maxIndependent_map_iff)


theorem stable_cover_representative {α : Type*} [DecidableEq α]
    (blocks : Fin 6 → Finset α) {reference : Finset (Fin 6)} {k : ℕ}
    (positive : 0 < k) (uniform : ∀ i, (blocks i).card = k)
    (referenceExact : UniformExactCover.Exact blocks reference) :
    ∃ g : GraphCode, ∃ p : Equiv.Perm (Fin 6), Stable g ∧ Supports (adjacent g) ∧
      ∀ s : Finset (Fin 6), MaxIndependent (adjacent g) s ↔
        UniformExactCover.Exact blocks (s.map p.toEmbedding) := by
  let e : Fin 6 → Fin 6 → Bool := fun i j => decide (¬ Disjoint (blocks i) (blocks j))
  have symmetric : ∀ i j, e i j = e j i := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    simp only [e, decide_eq_true_eq]
    exact not_congr disjoint_comm
  obtain ⟨g, p, stable, orbit⟩ := stable_representative (encodeRelation e)
  have edges (i j : Fin 6) (different : i ≠ j) :
      adjacent g i j ↔ overlaps blocks (p i) (p j) := by
    have moved := fun eq : p i = p j => different (p.injective eq)
    simpa only [e, decide_eq_true_eq, overlaps] using
      (orbit i j).trans (adjacent_encode e symmetric moved)
  have edgesBack (i j : Fin 6) (different : i ≠ j) :
      overlaps blocks i j ↔ adjacent g (p.symm i) (p.symm j) := by
    have moved := fun eq : p.symm i = p.symm j => different (p.symm.injective eq)
    simpa only [p.apply_symm_apply] using (edges _ _ moved).symm
  have supported := supports_of_equiv p.symm _ _ edgesBack
    (OverlapSupport.uniform_overlap_supports positive uniform referenceExact)
  exact ⟨g, p, stable, supported, fun s => (maxIndependent_map_iff p _ _ edges s).trans
    (OverlapSupport.exact_iff_maxIndependent positive uniform referenceExact).symm⟩

end ExactCoverBand.OverlapCodes

namespace ExactCoverBand.OverlapMasks

open OverlapCodes OverlapSupport
open ProjectionCache (encode encode_bit wordSupport)

abbrev VertexMask := Fin 64

abbrev vertices (mask : VertexMask) : Finset (Fin 6) := wordSupport 6 mask.val

theorem mem_vertices (mask : VertexMask) (i : Fin 6) :
    i ∈ vertices mask ↔ mask.val.testBit i.val = true := by
  simp [vertices, wordSupport]

theorem vertices_surjective : Function.Surjective vertices := by
  intro s
  let mask : VertexMask := ⟨encode s (fun _ => true) % 64, Nat.mod_lt _ (by decide)⟩
  refine ⟨mask, Finset.ext fun i => ?_⟩
  rw [mem_vertices]
  change (encode s (fun _ => true) % 2 ^ 6).testBit i.val = true ↔ i ∈ s
  rw [Nat.testBit_mod_two_pow, encode_bit]
  by_cases present : i ∈ s <;> simp [i.isLt, present]

private theorem edgeAt_lt (k : Fin 15) : (edgeAt k).1 < (edgeAt k).2 := by
  fin_cases k <;> decide +kernel

private theorem index_edgeAt (k : Fin 15) : edgeIndex (edgeAt k).1 (edgeAt k).2 = k := by
  fin_cases k <;> decide +kernel

def checksPairs (g : GraphCode) (m : VertexMask) (edge : Bool) : Bool :=
  (List.finRange 15).all fun k =>
    !(m.val.testBit (edgeAt k).1.val && m.val.testBit (edgeAt k).2.val) ||
      (g.val.testBit k.val == edge)

theorem checksPairs_iff (g : GraphCode) (m : VertexMask) (edge : Bool) :
    checksPairs g m edge = true ↔
      ∀ i ∈ vertices m, ∀ j ∈ vertices m, i ≠ j → g.val.testBit (edgeIndex i j).val = edge := by
  simp only [checksPairs, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h i hi j hj distinct
    have ordered (a b : Fin 6) (ha : a ∈ vertices m) (hb : b ∈ vertices m) (lt : a < b) :
        g.val.testBit (edgeIndex a b).val = edge := by
      have check := h (edgeIndex a b)
      rw [edgeAtIndex lt, (mem_vertices _ _).mp ha, (mem_vertices _ _).mp hb] at check
      simpa using check
    rcases lt_or_gt_of_ne distinct with lt | lt
    · exact ordered i j hi hj lt
    · rw [edgeIndex_comm i j]
      exact ordered j i hj hi lt
  · intro h k
    by_cases left : (edgeAt k).1 ∈ vertices m
    · by_cases right : (edgeAt k).2 ∈ vertices m
      · exact Or.inr (by
          simpa only [index_edgeAt] using h _ left _ right (ne_of_lt (edgeAt_lt k)))
      · have bit := (mem_vertices _ _).not.mp right
        exact Or.inl (by simp [bit])
    · have bit := (mem_vertices _ _).not.mp left
      exact Or.inl (by simp [bit])

theorem independent_iff (g : GraphCode) (m : VertexMask) :
    checksPairs g m false = true ↔
      ∀ i ∈ vertices m, ∀ j ∈ vertices m, i ≠ j → ¬ adjacent g i j := by
  rw [checksPairs_iff]
  constructor
  · intro h i hi j hj ne
    simp [adjacent, h i hi j hj ne]
  · intro h i hi j hj ne
    simpa [adjacent, ne] using h i hi j hj ne

theorem clique_iff (g : GraphCode) (m : VertexMask) :
    checksPairs g m true = true ↔
      ∀ i ∈ vertices m, ∀ j ∈ vertices m, i ≠ j → adjacent g i j := by
  rw [checksPairs_iff]
  constructor
  · intro h i hi j hj ne
    exact ⟨ne, h i hi j hj ne⟩
  · intro h i hi j hj ne
    exact (h i hi j hj ne).2

def maskSize (m : VertexMask) : ℕ :=
  ((List.finRange 6).filter fun i => m.val.testBit i.val).length

theorem maskSize_eq (m : VertexMask) : maskSize m = (vertices m).card := by
  simp [maskSize, vertices, wordSupport, ← List.toFinset_card_of_nodup,
    List.Nodup.filter _ (List.nodup_finRange 6)]

def maximumMasks (g : GraphCode) : List VertexMask :=
  let candidates := (List.finRange 64).filter fun m => checksPairs g m false
  let best := (candidates.map maskSize).foldl max 0
  candidates.filter fun m => maskSize m == best

theorem mem_maximumMasks (g : GraphCode) (m : VertexMask) :
    m ∈ maximumMasks g ↔ MaxIndependent (adjacent g) (vertices m) := by
  have foldMax (ns : List ℕ) (base : ℕ) :
      ∀ n : ℕ, ns.foldl max base ≤ n ↔ base ≤ n ∧ ∀ a ∈ ns, a ≤ n := by
    induction ns generalizing base with
    | nil => simp
    | cons a as ih =>
      intro n
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]
      constructor
      · rintro ⟨⟨hb, ha⟩, tail⟩
        exact ⟨hb, fun x hx => hx.elim (fun eq => eq ▸ ha) (tail x)⟩
      · rintro ⟨hb, all⟩
        exact ⟨⟨hb, all a (Or.inl rfl)⟩, fun x hx => all x (Or.inr hx)⟩
  let good := (List.finRange 64).filter fun t => checksPairs g t false
  have le_iff (n : ℕ) : (good.map maskSize).foldl max 0 ≤ n ↔
      ∀ t : VertexMask, checksPairs g t false = true → maskSize t ≤ n := by
    simp [foldMax, good]
  change m ∈ good.filter (fun t => maskSize t == (good.map maskSize).foldl max 0) ↔ _
  simp only [List.mem_filter, beq_iff_eq, good, List.mem_finRange, true_and]
  rw [independent_iff]
  constructor
  · rintro ⟨indep, best⟩
    refine ⟨indep, ?_⟩
    intro t ht
    obtain ⟨mask, rfl⟩ := vertices_surjective t
    have bound : (good.map maskSize).foldl max 0 ≤ maskSize m := best.ge
    simpa only [maskSize_eq] using (le_iff _).mp bound mask ((independent_iff _ _).mpr ht)
  · rintro ⟨indep, maximal⟩
    refine ⟨indep, le_antisymm ?_ ?_⟩
    · exact (le_iff _).mp le_rfl m ((independent_iff _ _).mpr indep)
    · exact (le_iff _).mpr fun t independent => by
        simpa only [maskSize_eq] using maximal _ ((independent_iff _ _).mp independent)

def intersection (a b : VertexMask) : VertexMask :=
  ⟨a.val &&& b.val, Nat.and_lt_two_pow a.val (show b.val < 2 ^ 6 from b.isLt)⟩

theorem vertices_intersection (a b : VertexMask) :
    vertices (intersection a b) = vertices a ∩ vertices b := by
  ext i
  simp [mem_vertices, intersection, Nat.testBit_and, Bool.and_eq_true]

def cliqueCheck (g : GraphCode) (m : VertexMask) (maxima : List VertexMask) : Bool :=
  checksPairs g m true && maxima.all fun t => maskSize (intersection m t) == 1

theorem cliqueCheck_iff (g : GraphCode) (m : VertexMask) :
    cliqueCheck g m (maximumMasks g) = true ↔ CoverClique (adjacent g) (vertices m) := by
  simp only [cliqueCheck, Bool.and_eq_true, clique_iff, List.all_eq_true, beq_iff_eq,
    maskSize_eq, vertices_intersection, mem_maximumMasks, CoverClique]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro meets t maximal
    obtain ⟨mask, rfl⟩ := vertices_surjective t
    exact meets _ maximal
  · exact fun meets mask maximal => meets (vertices mask) maximal

def missingClique (g : GraphCode) (i j : Fin 6) : Bool :=
  let maxima := maximumMasks g
  decide (i = j ∨ adjacent g i j) && (List.finRange 64).all fun m =>
    !(m.val.testBit i.val && m.val.testBit j.val && cliqueCheck g m maxima)

theorem missingClique_sound {g : GraphCode} {i j : Fin 6} (miss : missingClique g i j = true) :
    ¬ Supports (adjacent g) := by
  simp only [missingClique, Bool.and_eq_true, decide_eq_true_eq] at miss
  intro supports
  have clique : ∃ s, i ∈ s ∧ j ∈ s ∧ CoverClique (adjacent g) s := by
    rcases miss.1 with equal | edge
    · subst j
      obtain ⟨s, hi, hc⟩ := supports.1 i
      exact ⟨s, hi, hi, hc⟩
    · exact supports.2 _ _ edge.1 edge
  obtain ⟨s, hi, hj, hc⟩ := clique
  obtain ⟨mask, rfl⟩ := vertices_surjective s
  have excluded := List.all_eq_true.mp miss.2 mask (List.mem_finRange mask)
  rw [(mem_vertices _ _).mp hi, (mem_vertices _ _).mp hj, (cliqueCheck_iff _ _).mpr hc] at excluded
  contradiction

end ExactCoverBand.OverlapMasks

namespace ExactCoverBand.FormulaRestriction

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)

def reindex {m n : ℕ} (map : Fin m → Fin n) : Formula m → Formula n
  | .leaf i => .leaf (map i)
  | .node op l r => .node op (reindex map l) (reindex map r)

theorem reindex_correct {m n : ℕ} (map : Fin m → Fin n) (φ : Formula m)
    (x : Fin n → Bool) : (reindex map φ).eval x = φ.eval (fun i => x (map i)) := by
  induction φ with
  | leaf i => rfl
  | node op l r il ir => cases op <;> simp [reindex, Formula.eval, il, ir]

theorem reindex_size {m n : ℕ} (map : Fin m → Fin n) (φ : Formula m) :
    (reindex map φ).leaves.length = φ.leaves.length := by
  induction φ with
  | leaf i => rfl
  | node op l r il ir => simp [reindex, Formula.leaves, il, ir]

def logic (isAnd x y : Bool) : Bool := if isAnd then x && y else x || y

def applyOp {n : ℕ} (isAnd : Bool) (l r : DMFormula n) : DMFormula n :=
  if isAnd then .and l r else .or l r

def join {n : ℕ} (isAnd : Bool) : Sum Bool (DMFormula n) → Sum Bool (DMFormula n) →
    Sum Bool (DMFormula n)
  | .inl a, .inl b => .inl (logic isAnd a b)
  | .inl a, .inr r => if a = isAnd then .inr r else .inl a
  | .inr l, .inl b => if b = isAnd then .inr l else .inl b
  | .inr l, .inr r => .inr (applyOp isAnd l r)

def evalResult {n : ℕ} (x : Fin n → Bool) : Sum Bool (DMFormula n) → Bool
  | .inl b => b
  | .inr φ => φ.eval x

private def leavesResult {n : ℕ} : Sum Bool (DMFormula n) → ℕ
  | .inl _ => 0
  | .inr φ => φ.leaves

theorem eval_join {n : ℕ} (x : Fin n → Bool) (isAnd : Bool)
    (l r : Sum Bool (DMFormula n)) :
    evalResult x (join isAnd l r) = logic isAnd (evalResult x l) (evalResult x r) := by
  rcases l with a | l <;> rcases r with b | r
  · cases isAnd <;> rfl
  · cases isAnd <;> cases a <;> simp [evalResult, join, logic]
  · cases isAnd <;> cases b <;> simp [evalResult, join, logic]
  · cases isAnd <;> rfl

private theorem leaves_join {n : ℕ} (isAnd : Bool) (l r : Sum Bool (DMFormula n)) :
    leavesResult (join isAnd l r) ≤ leavesResult l + leavesResult r := by
  rcases l with a | l <;> rcases r with b | r
  · simp [leavesResult, join]
  · cases isAnd <;> cases a <;> simp [leavesResult, join]
  · cases isAnd <;> cases b <;> simp [leavesResult, join]
  · cases isAnd <;> simp [leavesResult, join, applyOp, DMFormula.leaves]

private def restrict {n m : ℕ} (mapping : Fin n → Sum Bool (Fin m)) :
    DMFormula n → Sum Bool (DMFormula m)
  | .lit i p => match mapping i with
    | .inl b => .inl (if p then b else !b)
    | .inr j => .inr (.lit j p)
  | .and l r => join true (restrict mapping l) (restrict mapping r)
  | .or l r => join false (restrict mapping l) (restrict mapping r)

private def kept {n m : ℕ} (mapping : Fin n → Sum Bool (Fin m)) : DMFormula n → ℕ
  | .lit i _ => match mapping i with | .inl _ => 0 | .inr _ => 1
  | .and l r | .or l r => kept mapping l + kept mapping r

private theorem restrict_correct {n m : ℕ} (mapping : Fin n → Sum Bool (Fin m))
    (φ : DMFormula n) (x : Fin m → Bool) :
    evalResult x (restrict mapping φ) = φ.eval (fun i => (mapping i).elim id x) := by
  induction φ with
  | lit i p => cases h : mapping i <;> simp [h, restrict, evalResult, DMFormula.eval]
  | and l r il ir | or l r il ir =>
    simp [restrict, eval_join, il, ir, logic, DMFormula.eval]

private theorem restrict_size {n m : ℕ} (mapping : Fin n → Sum Bool (Fin m)) (φ : DMFormula n) :
    leavesResult (restrict mapping φ) ≤ kept mapping φ := by
  induction φ with
  | lit i p => cases h : mapping i <;> simp [h, restrict, leavesResult, kept, DMFormula.leaves]
  | and l r il ir | or l r il ir =>
    exact (leaves_join _ _ _).trans (Nat.add_le_add il ir)

private theorem restrict_nonconstant {n m : ℕ} (mapping : Fin n → Sum Bool (Fin m)) (φ : DMFormula n)
    (valid : (Fin m → Bool) → Prop) (g : (Fin m → Bool) → Bool)
    (correct : ∀ x, valid x → φ.eval (fun i => (mapping i).elim id x) = g x)
    (yes : ∃ x, valid x ∧ g x = true) (no : ∃ x, valid x ∧ g x = false) :
    ∃ ψ : DMFormula m, ψ.leaves ≤ kept mapping φ ∧ ∀ x, valid x → ψ.eval x = g x := by
  cases restricted : restrict mapping φ with
  | inl b =>
    obtain ⟨x, hx, yes⟩ := yes
    obtain ⟨y, hy, no⟩ := no
    have value (z) (h : valid z) : b = g z := by
      simpa [restricted, evalResult] using (restrict_correct mapping φ z).trans (correct z h)
    have btrue := (value x hx).trans yes
    have bfalse := (value y hy).trans no
    exact Bool.noConfusion (bfalse.symm.trans btrue)
  | inr ψ =>
    refine ⟨ψ, ?_, ?_⟩
    · simpa [restricted, leavesResult] using restrict_size mapping φ
    · intro x hx
      simpa [restricted, evalResult] using (restrict_correct mapping φ x).trans (correct x hx)

private def leftMap {m n : ℕ} (y : Fin n → Bool) : Fin (m + n) → Sum Bool (Fin m) :=
  Fin.addCases Sum.inr fun i => Sum.inl (y i)

private def rightMap {m n : ℕ} (x : Fin m → Bool) : Fin (m + n) → Sum Bool (Fin n) :=
  Fin.addCases (fun i => Sum.inl (x i)) Sum.inr

private theorem kept_partition {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool)
    (φ : DMFormula (m + n)) : kept (leftMap y) φ + kept (rightMap x) φ = φ.leaves := by
  induction φ with
  | lit i p =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [kept, leftMap, rightMap, DMFormula.leaves]
  | and l r il ir | or l r il ir =>
    simp only [kept, DMFormula.leaves]
    omega


theorem factor_leaf_bound {m n : ℕ} (φ : DMFormula (m + n))
    (x₀ : Fin m → Bool) (y₀ : Fin n → Bool)
    (admitLeft : (Fin m → Bool) → Prop) (admitRight : (Fin n → Bool) → Prop)
    (f : (Fin m → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (left : ∀ x, admitLeft x → φ.eval (Fin.addCases x y₀) = f x)
    (right : ∀ y, admitRight y → φ.eval (Fin.addCases x₀ y) = g y)
    (ftrue : ∃ x, admitLeft x ∧ f x = true) (ffalse : ∃ x, admitLeft x ∧ f x = false)
    (gtrue : ∃ y, admitRight y ∧ g y = true) (gfalse : ∃ y, admitRight y ∧ g y = false)
    (a b : ℕ)
    (boundf : ∀ ψ : DMFormula m, (∀ x, admitLeft x → ψ.eval x = f x) → a ≤ ψ.leaves)
    (boundg : ∀ ψ : DMFormula n, (∀ y, admitRight y → ψ.eval y = g y) → b ≤ ψ.leaves) :
    a + b ≤ φ.leaves := by
  have lcorrect (x : Fin m → Bool) (h : admitLeft x) :
      φ.eval (fun i => (leftMap y₀ i).elim id x) = f x := by
    convert left x h using 2
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [leftMap]
  have rcorrect (y : Fin n → Bool) (h : admitRight y) :
      φ.eval (fun i => (rightMap x₀ i).elim id y) = g y := by
    convert right y h using 2
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [rightMap]
  obtain ⟨fl, flSize, flGood⟩ := restrict_nonconstant (leftMap y₀) φ admitLeft f lcorrect ftrue ffalse
  obtain ⟨gr, grSize, grGood⟩ := restrict_nonconstant (rightMap x₀) φ admitRight g rcorrect gtrue gfalse
  have hb := Nat.add_le_add ((boundf fl flGood).trans flSize) ((boundg gr grGood).trans grSize)
  exact hb.trans_eq (kept_partition x₀ y₀ φ)

def productFormula {m n : ℕ} (left : Formula m) (right : Formula n) : Formula (m + n) :=
  .node .and (reindex (Fin.castAdd n) left) (reindex (Fin.natAdd m) right)

theorem product_size {m n : ℕ} (left : Formula m) (right : Formula n) :
    (productFormula left right).leaves.length = left.leaves.length + right.leaves.length := by
  simp [productFormula, Formula.leaves, reindex_size]

theorem product_eval {m n : ℕ} (left : Formula m) (right : Formula n)
    (x : Fin m → Bool) (y : Fin n → Bool) :
    (productFormula left right).eval (Fin.addCases x y) = (left.eval x && right.eval y) := by
  simp only [productFormula, Formula.eval, reindex_correct, Fin.addCases_left, Fin.addCases_right]

theorem product_weight {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    weight (Fin.addCases x y) = weight x + weight y := by
  rw [weight, weight, weight, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

abbrev bandAt {n : ℕ} (minimum : ℕ) (x : Fin n → Bool) : Prop :=
  weight x ∈ Finset.Icc minimum (minimum + 2)


theorem band_product_lower {m n p q : ℕ} (φ : DMFormula (m + n))
    (f : (Fin m → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (correct : ∀ x y, bandAt (p + q) (Fin.addCases x y) →
      φ.eval (Fin.addCases x y) = (f x && g y))
    (x₀ : Fin m → Bool) (y₀ : Fin n → Bool)
    (wx : weight x₀ = p) (wy : weight y₀ = q) (fx : f x₀ = true) (gy : g y₀ = true)
    (fno : ∃ x, bandAt p x ∧ f x = false) (gno : ∃ y, bandAt q y ∧ g y = false)
    (a b : ℕ)
    (lowF : ∀ ψ : DMFormula m, (∀ x, bandAt p x → ψ.eval x = f x) → a ≤ ψ.leaves)
    (lowG : ∀ ψ : DMFormula n, (∀ y, bandAt q y → ψ.eval y = g y) → b ≤ ψ.leaves) :
    a + b ≤ φ.leaves := by
  have legalX (x : Fin m → Bool) (hx : bandAt p x) : bandAt (p + q) (Fin.addCases x y₀) := by
    change weight (Fin.addCases x y₀) ∈ Finset.Icc (p + q) (p + q + 2)
    rw [product_weight, wy, Finset.mem_Icc]
    have := Finset.mem_Icc.mp hx
    omega
  have legalY (y : Fin n → Bool) (hy : bandAt q y) : bandAt (p + q) (Fin.addCases x₀ y) := by
    change weight (Fin.addCases x₀ y) ∈ Finset.Icc (p + q) (p + q + 2)
    rw [product_weight, wx, Finset.mem_Icc]
    have := Finset.mem_Icc.mp hy
    omega
  exact factor_leaf_bound φ x₀ y₀ (bandAt p) (bandAt q) f g
    (fun x hx => by rw [correct x y₀ (legalX x hx), gy]; simp)
    (fun y hy => by rw [correct x₀ y (legalY y hy), fx]; simp)
    ⟨x₀, by simp [bandAt, wx], fx⟩ fno ⟨y₀, by simp [bandAt, wy], gy⟩ gno a b lowF lowG

end ExactCoverBand.FormulaRestriction

namespace ExactCoverBand.CoverTransport

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.FormulaRestriction (bandAt reindex reindex_correct reindex_size)

def reindexSigned {m n : Nat} (map : Fin m → Fin n) : DMFormula m → DMFormula n
  | .lit i p => .lit (map i) p
  | .and a b => .and (reindexSigned map a) (reindexSigned map b)
  | .or a b => .or (reindexSigned map a) (reindexSigned map b)

theorem reindexSigned_correct {m n : Nat} (map : Fin m → Fin n)
    (φ : DMFormula m) (x : Fin n → Bool) : (reindexSigned map φ).eval x = φ.eval (x ∘ map) := by
  induction φ with
  | lit i p => rfl
  | and l r hl hr | or l r hl hr => simp [reindexSigned, DMFormula.eval, hl, hr]

theorem reindexSigned_size {m n : Nat} (map : Fin m → Fin n) (φ : DMFormula m) :
    (reindexSigned map φ).leaves = φ.leaves := by
  induction φ with
  | lit i p => rfl
  | and l r hl hr | or l r hl hr => simp [reindexSigned, DMFormula.leaves, hl, hr]

private theorem weight_permutation {n : Nat} (e : Fin n ≃ Fin n) (x : Fin n → Bool) :
    weight (x ∘ e) = weight x := by
  unfold weight
  exact e.sum_comp (fun i => (x i).toNat)


def inputPermutation {n : Nat} (p : Fin n ≃ Fin n) (s : Fin n → Fin 2 ≃ Fin 2) :
    Fin (n * 2) ≃ Fin (n * 2) :=
  finProdFinEquiv.symm.trans
    (({ toFun := fun x : Fin n × Fin 2 => (p x.1, s x.1 x.2)
        invFun := fun x => (p.symm x.1, (s (p.symm x.1)).symm x.2)
        left_inv := by rintro ⟨a,b⟩; simp
        right_inv := by rintro ⟨a,b⟩; simp } : (Fin n × Fin 2) ≃ (Fin n × Fin 2)).trans finProdFinEquiv)

private theorem input_apply {n : Nat} (p : Fin n ≃ Fin n) (s : Fin n → Fin 2 ≃ Fin 2)
    (b : Fin n) (r : Fin 2) :
    inputPermutation p s (finProdFinEquiv (b,r)) = finProdFinEquiv (p b, s b r) := by
  simp [inputPermutation]

def choicesPermutation {n : Nat} (p : Fin n ≃ Fin n) (s : Fin n → Fin 2 ≃ Fin 2) :
    (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun u b := s (p.symm b) (u (p.symm b))
  invFun u b := (s b).symm (u (p b))
  left_inv u := by funext b; simp
  right_inv u := by funext b; simp

theorem accepts_relabel {n : Nat} (p : Fin n ≃ Fin n) (s : Fin n → Fin 2 ≃ Fin 2)
    (source target : (Fin n → Fin 2) → Prop)
    (family : ∀ u, source u ↔ target (choicesPermutation p s u))
    (x : Fin (n * 2) → Bool) : accepts source (x ∘ inputPermutation p s) ↔ accepts target x := by
  constructor
  · rintro ⟨u, hu, one⟩
    refine ⟨choicesPermutation p s u, (family u).mp hu, ?_⟩
    intro b
    simpa [Function.comp_def, input_apply, choicesPermutation] using one (p.symm b)
  · rintro ⟨v, hv, reads⟩
    let u := (choicesPermutation p s).symm v
    have back : choicesPermutation p s u = v := (choicesPermutation p s).apply_symm_apply v
    refine ⟨u, (family u).mpr (back.symm ▸ hv), ?_⟩
    intro b
    simpa [Function.comp_def, input_apply, u, choicesPermutation] using reads (p b)


def HasMonotoneReplacement {n : Nat} (threshold : Nat) (target : (Fin n → Bool) → Prop) : Prop :=
  ∀ φ : DMFormula n, (∀ x, bandAt threshold x → (φ.eval x = true ↔ target x)) →
    ∃ ψ : Formula n, ψ.leaves.length ≤ φ.leaves ∧
      ∀ x, bandAt threshold x → (ψ.eval x = true ↔ target x)

theorem transfer {n : Nat} (threshold : Nat) (e : Fin n ≃ Fin n)
    (source target : (Fin n → Bool) → Prop)
    (agree : ∀ x, source (x ∘ e) ↔ target x)
    (known : HasMonotoneReplacement threshold source) : HasMonotoneReplacement threshold target := by
  intro φ correct
  have back (x : Fin n → Bool) : (x ∘ e.symm) ∘ e = x := by
    funext i
    simp [Function.comp_def]
  let signed := reindexSigned e.symm φ
  have signedCorrect (x : Fin n → Bool) (hx : bandAt threshold x) :
      signed.eval x = true ↔ source x := by
    have admissible : bandAt threshold (x ∘ e.symm) := by
      simpa only [bandAt, weight_permutation] using hx
    rw [show signed.eval x = φ.eval (x ∘ e.symm) from reindexSigned_correct _ _ _]
    exact (correct _ admissible).trans (by simpa only [back] using (agree (x ∘ e.symm)).symm)
  obtain ⟨ψ, size, fits⟩ := known signed signedCorrect
  refine ⟨reindex e ψ, ?_, ?_⟩
  · rw [reindex_size]
    exact size.trans_eq (reindexSigned_size _ _)
  · intro x hx
    have admissible : bandAt threshold (x ∘ e) := by simpa only [bandAt, weight_permutation] using hx
    rw [reindex_correct]
    exact (fits _ admissible).trans (agree x)


theorem cover_family_transfer {n : Nat} (p : Fin n ≃ Fin n) (s : Fin n → Fin 2 ≃ Fin 2)
    (source target : (Fin n → Fin 2) → Prop)
    (family : ∀ u, source u ↔ target (choicesPermutation p s u))
    (known : HasMonotoneReplacement n (accepts source)) :
    HasMonotoneReplacement n (accepts target) :=
  transfer n (inputPermutation p s) (accepts source) (accepts target)
    (accepts_relabel p s source target family) known

end ExactCoverBand.CoverTransport

namespace ExactCoverBand.ClosedFamilies

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula Op)

def selection (mask : ℕ) (b : Fin 6) : Fin 2 := if mask.testBit b.val then 1 else 0

abbrev isChoice (masks : List ℕ) (s : Fin 6 → Fin 2) : Prop :=
  ∃ m ∈ masks, selection m = s

def evaluateChoices (masks : List ℕ) (x : Fin 12 → Bool) : Bool :=
  masks.any fun m => (List.finRange 6).all fun b => x (finProdFinEquiv (b, selection m b))

theorem evaluateChoices_iff (masks : List ℕ) (x : Fin 12 → Bool) :
    evaluateChoices masks x = true ↔ accepts (isChoice masks) x := by
  simp only [evaluateChoices, List.any_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, accepts]
  constructor
  · rintro ⟨m, hm, hx⟩
    exact ⟨selection m, ⟨m, hm, rfl⟩, hx⟩
  · rintro ⟨s, ⟨m, hm, rfl⟩, hx⟩
    exact ⟨m, hm, hx⟩


def clauses {n : Nat} : Formula n → Finset (Finset (Fin n))
  | .leaf i => {{i}}
  | .node .and l r => ((clauses l) ×ˢ (clauses r)).image (fun pair => pair.1 ∪ pair.2)
  | .node .or l r => clauses l ∪ clauses r

theorem eval_clauses {n : Nat} (f : Formula n) (x : Fin n → Bool) :
    f.eval x = true ↔ ∃ s ∈ clauses f, ∀ i ∈ s, x i = true := by
  induction f with
  | leaf i => simp [clauses, Formula.eval]
  | node op l r il ir =>
    cases op
    · simp only [Formula.eval, Bool.and_eq_true, il, ir, clauses, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩
        exact ⟨s ∪ t, ⟨s, t, ⟨hs, ht⟩, rfl⟩,
          fun i h => (Finset.mem_union.mp h).elim (hxs i) (hxt i)⟩
      · rintro ⟨_, ⟨s, t, ⟨hs, ht⟩, rfl⟩, hx⟩
        exact ⟨⟨s, hs, fun i h => hx i (Finset.mem_union_left _ h)⟩,
          ⟨t, ht, fun i h => hx i (Finset.mem_union_right _ h)⟩⟩
    · simp only [Formula.eval, Bool.or_eq_true, il, ir, clauses, Finset.mem_union]
      constructor
      · rintro (⟨s, hs, hxs⟩ | ⟨s, hs, hxs⟩)
        · exact ⟨s, Or.inl hs, hxs⟩
        · exact ⟨s, Or.inr hs, hxs⟩
      · rintro ⟨s, hs | hs, hx⟩
        · exact Or.inl ⟨s, hs, hx⟩
        · exact Or.inr ⟨s, hs, hx⟩

def familyClauses (masks : List Nat) : Finset (Finset (Fin 12)) :=
  masks.toFinset.image (baseSupport ∘ selection)

theorem verify (f : Formula 12) (masks : List Nat) (agrees : clauses f = familyClauses masks)
    (x : Fin 12 → Bool) : f.eval x = evaluateChoices masks x := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_clauses, agrees, evaluateChoices_iff]
  simp only [familyClauses, Finset.mem_image, List.mem_toFinset, Function.comp_apply, accepts, isChoice]
  constructor
  · rintro ⟨s, ⟨m, hm, rfl⟩, hx⟩
    exact ⟨selection m, ⟨m, hm, rfl⟩, fun b => hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, hx⟩
    refine ⟨baseSupport (selection m), ⟨m, hm, rfl⟩, ?_⟩
    rintro _ h
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
    exact hx b

private def conjoin (first : Formula 12) (rest : List (Formula 12)) : Formula 12 :=
  rest.foldl (Formula.node .and) first

private def allOf (first : Fin 12) (rest : List (Fin 12)) : Formula 12 :=
  conjoin (.leaf first) (rest.map Formula.leaf)

private def opposite (first0 : Fin 12) (rest0 : List (Fin 12))
    (first1 : Fin 12) (rest1 : List (Fin 12)) : Formula 12 :=
  .node .or (allOf first0 rest0) (allOf first1 rest1)

def representatives : List (List ℕ × Formula 12) :=
  [ ([0], allOf 0 [2, 4, 6, 8, 10]),
    ([0, 3], conjoin (opposite 0 [2] 1 [3]) [.leaf 4, .leaf 6, .leaf 8, .leaf 10]),
    ([0, 15], conjoin (opposite 0 [2, 4, 6] 1 [3, 5, 7]) [.leaf 8, .leaf 10]),
    ([0, 63], opposite 0 [2, 4, 6, 8, 10] 1 [3, 5, 7, 9, 11]),
    ([0, 3, 12, 15], conjoin (opposite 0 [2] 1 [3]) [opposite 4 [6] 5 [7], .leaf 8, .leaf 10]),
    ([0, 3, 60, 63], conjoin (opposite 0 [2] 1 [3]) [opposite 4 [6, 8, 10] 5 [7, 9, 11]]),
    ([0, 3, 12, 15, 48, 51, 60, 63],
       conjoin (opposite 0 [2] 1 [3]) [opposite 4 [6] 5 [7], opposite 8 [10] 9 [11]]) ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem representatives_correct (i : Fin representatives.length) :
    let (masks, ψ) := representatives[i.val]
    ψ.leaves.length = (usedNames (isChoice masks)).card ∧
      ∀ x : Fin 12 → Bool, ψ.eval x = evaluateChoices masks x := by
  fin_cases i <;> exact ⟨by decide +kernel, verify _ _ (by decide +kernel)⟩


theorem representatives_optimal (i : Fin representatives.length) (φ : DMFormula 12)
    (correct : ∀ x, weight x ∈ Finset.Icc 6 8 →
      (φ.eval x = true ↔ accepts (isChoice representatives[i.val].1) x)) :
    representatives[i.val].2.leaves.length ≤ φ.leaves ∧
      ∀ x, representatives[i.val].2.eval x = true ↔ accepts (isChoice representatives[i.val].1) x := by
  have verified := representatives_correct i
  change representatives[i.val].2.leaves.length = (usedNames (isChoice representatives[i.val].1)).card ∧
    ∀ x, representatives[i.val].2.eval x = evaluateChoices representatives[i.val].1 x at verified
  refine ⟨verified.1.le.trans (band_leaf_lower_bound (n := 6) (by decide) _ φ correct), ?_⟩
  intro x
  rw [verified.2 x, evaluateChoices_iff]

end ExactCoverBand.ClosedFamilies

namespace ExactCoverBand.OverlapNormalization

open OverlapCodes OverlapMasks OverlapSupport
open ClosedFamilies (selection isChoice)
open CoverTransport (choicesPermutation)
open UniformExactCover (selectedBy)
open ProjectionCache (encode encode_bit)

def choiceMask (choice : Fin 6 → Fin 2) : VertexMask :=
  ⟨encode Finset.univ (fun i => decide (choice i = 1)) % 64, Nat.mod_lt _ (by decide)⟩

theorem choiceMask_bit (choice : Fin 6 → Fin 2) (i : Fin 6) :
    (choiceMask choice).val.testBit i.val = decide (choice i = 1) := by
  change (encode Finset.univ _ % 2 ^ 6).testBit i.val = _
  rw [Nat.testBit_mod_two_pow, encode_bit]
  simp [i.isLt]

theorem selection_choiceMask (choice : Fin 6 → Fin 2) :
    selection (choiceMask choice).val = choice := by
  funext i
  have oneOrZero : choice i = 0 ∨ choice i = 1 := by
    generalize choice i = a
    fin_cases a <;> decide +kernel
  rcases oneOrZero with zero | one
  · simp [selection, choiceMask_bit, zero]
  · simp [selection, choiceMask_bit, one]

theorem choiceMask_selection (m : VertexMask) : choiceMask (selection m.val) = m := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases below : i < 6
  · let k : Fin 6 := ⟨i, below⟩
    change (choiceMask (selection m.val)).val.testBit k.val = m.val.testBit k.val
    rw [choiceMask_bit]
    cases bit : m.val.testBit k.val <;> simp [selection, bit]
  · have pow : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow ((choiceMask (selection m.val)).isLt.trans_le pow),
      Nat.testBit_lt_two_pow (m.isLt.trans_le pow)]

theorem selectedBy_selection (m : VertexMask) : selectedBy (selection m.val) = vertices m := by
  ext i
  rw [mem_vertices]
  cases bit : m.val.testBit i.val <;> simp [selectedBy, selection, bit]

theorem isChoice_iff_mem (masks : List VertexMask) (u : Fin 6 → Fin 2) :
    isChoice (masks.map Fin.val) u ↔ choiceMask u ∈ masks := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    simpa only [choiceMask_selection] using hm
  · intro h
    exact ⟨(choiceMask u).val, List.mem_map_of_mem h, selection_choiceMask u⟩

def flips (p : Fin 6 → Fin 6) (base : VertexMask) (i : Fin 6) : Equiv.Perm (Fin 2) :=
  if base.val.testBit (p i).val then Equiv.swap 0 1 else Equiv.refl _

def checkFamily (g : GraphCode) (p : Fin 6 → Fin 6) (base : VertexMask)
    (masks : List VertexMask) : Bool :=
  let maxima := maximumMasks g
  (List.finRange 64).all fun m =>
    decide (m ∈ maxima) ==
      decide (choiceMask (fun i => (flips p base i).symm (selection m.val (p i))) ∈ masks)

theorem checkFamily_sound {g : GraphCode} (p : Equiv.Perm (Fin 6)) {base : VertexMask}
    {masks : List VertexMask} (checked : checkFamily g p base masks = true) (u : Fin 6 → Fin 2) :
    isChoice (masks.map Fin.val) u ↔
      MaxIndependent (adjacent g) (selectedBy (choicesPermutation p (flips p base) u)) := by
  let choice := choicesPermutation p (flips p base)
  let m := choiceMask (choice u)
  have reading : selection m.val = choice u := selection_choiceMask _
  have back : (fun i => (flips p base i).symm (selection m.val (p i))) = u := by
    rw [reading]
    exact choice.symm_apply_apply u
  have ok := List.all_eq_true.mp checked m (List.mem_finRange m)
  simp only [beq_iff_eq, back] at ok
  rw [isChoice_iff_mem, ← reading, selectedBy_selection, ← mem_maximumMasks]
  simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp ok).symm

end ExactCoverBand.OverlapNormalization

namespace ExactCoverBand.OverlapIntervals

open OverlapCodes

private theorem interval_bits {start width g i : Nat}
    (aligned : start % 2 ^ width = 0)
    (lower : start ≤ g) (upper : g < start + 2 ^ width)
    (bit : g.testBit i = true) : (start + 2 ^ width - 1).testBit i = true := by
  let size := 2 ^ width
  let q := start / size
  have positive : 0 < size := Nat.two_pow_pos width
  have startEq : q * size = start := by
    have eq := Nat.mod_add_div start size
    change start % size = 0 at aligned
    rw [aligned, Nat.zero_add, Nat.mul_comm] at eq
    exact eq
  have stopEq : start + size - 1 = q * size + (size - 1) := by omega
  by_cases low : i < width
  · have lastMod : (start + size - 1) % size = size - 1 := by
      rw [stopEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have lastBit := congrArg (fun n : Nat => n.testBit i) lastMod
    simpa [size, Nat.testBit_mod_two_pow, low] using lastBit
  · have step : (q + 1) * size = start + size := by rw [Nat.add_mul, startEq, Nat.one_mul]
    have quotient (x : Nat) (lo : start ≤ x) (hi : x < start + size) : x / size = q := by
      exact Nat.div_eq_of_lt_le (startEq ▸ lo) (step ▸ hi)
    have high : g >>> width = (start + size - 1) >>> width := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        quotient _ lower upper, quotient _ (by omega) (by omega)]
    have same := congrArg (fun n : Nat => n.testBit (i - width)) high
    have index : width + (i - width) = i := by omega
    simpa only [Nat.testBit_shiftRight, index, bit] using same.symm

abbrev Interval := ℕ × Option (Fin 15)

def representatives : Nat → List Interval → List Nat
  | _, [] => []
  | start, (width, action) :: rest =>
    let tail := representatives (start + 2 ^ width) rest
    match action with
    | none => start :: tail
    | some _ => tail

def check : Nat → List Interval → Bool
  | start, [] => start == 32768
  | start, (width, action) :: rest =>
    let stop := start + 2 ^ width
    (start % 2 ^ width == 0) && (stop ≤ 32768) &&
      (match action with
      | none => width == 0
      | some k => (relabel (Fin.ofNat _ (stop - 1)) (swap k)).val < start) &&
      check stop rest

theorem stable_mem_representatives {start : Nat} {intervals : List Interval} {g : GraphCode}
    (valid : check start intervals = true) (inside : start ≤ g.val) (stable : Stable g) :
    g.val ∈ representatives start intervals := by
  induction intervals generalizing start with
  | nil =>
    have full : start = 32768 := beq_iff_eq.mp valid
    exact False.elim (g.isLt.not_ge (full ▸ inside))
  | cons item rest ih =>
    obtain ⟨width, action⟩ := item
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨aligned, stopBound⟩, this⟩, tail⟩ := valid
    by_cases over : start + 2 ^ width ≤ g.val
    · have next := ih tail over
      cases action <;> simp [representatives, next]
    · cases action with
      | none =>
        have single : width = 0 := beq_iff_eq.mp this
        have same : g.val = start := by simp [single] at over; omega
        simp [representatives, same]
      | some k =>
        let upper : GraphCode := Fin.ofNat _ (start + 2 ^ width - 1)
        have upperVal : upper.val = start + 2 ^ width - 1 := by
          change (start + 2 ^ width - 1) % 32768 = _
          rw [Nat.mod_eq_of_lt (by have := Nat.two_pow_pos width; omega)]
        have bitMono : ∀ i, g.val.testBit i = true → upper.val.testBit i = true := by
          intro i h
          rw [upperVal]
          exact interval_bits aligned inside (by omega) h
        have shrinks : (relabel upper (swap k)).val < start := of_decide_eq_true this
        exact False.elim (Nat.not_lt_of_ge (stable k)
          (((relabel_mono_bits (swap k) bitMono).trans_lt shrinks).trans_le inside))

end ExactCoverBand.OverlapIntervals

namespace ExactCoverBand.OverlapIntervalData

open OverlapIntervals OverlapCodes

def table : List Interval :=
  [(0, none), (0, none), (0, some 5), (0, none), (1, some 9), (0, some 5),
   (0, none), (2, some 12), (1, some 9), (0, some 5), (0, none), (3, some 14),
   (2, some 12), (1, some 9), (0, some 5), (0, none), (1, some 0), (0, some 1),
   (0, none), (0, none), (0, none), (0, some 5), (0, none), (2, some 12),
   (0, none), (0, none), (0, some 5), (0, none), (3, some 14), (2, some 12),
   (0, none), (0, none), (0, some 5), (0, none), (5, some 9), (2, some 0),
   (1, some 0), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (1, some 9), (0, none), (0, none), (3, some 14), (0, none),
   (0, none), (0, none), (0, none), (1, some 9), (0, none), (0, none),
   (6, some 12), (5, some 9), (3, some 0), (2, some 0), (1, some 0), (0, none),
   (0, none), (0, none), (0, none), (0, none), (0, none), (1, some 9),
   (0, none), (0, none), (2, some 12), (1, some 9), (0, none), (0, none),
   (7, some 14), (6, some 12), (5, some 9), (4, some 0), (3, some 0), (2, some 0),
   (1, some 0), (0, none), (0, none), (6, some 5), (5, some 6), (2, some 0),
   (1, some 0), (0, some 1), (0, none), (0, none), (0, none), (0, some 5),
   (0, none), (1, some 9), (0, some 5), (0, none), (3, some 14), (0, none),
   (0, none), (0, some 5), (0, none), (1, some 9), (0, some 5), (0, none),
   (3, some 0), (0, some 3), (0, none), (0, some 7), (0, none), (1, some 9),
   (0, some 7), (0, none), (0, none), (0, none), (0, none), (0, none),
   (1, some 9), (0, none), (0, none), (0, some 7), (0, none), (0, some 7),
   (0, none), (1, some 9), (0, some 7), (0, none), (3, some 0), (1, some 0),
   (0, none), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (0, none), (0, none), (0, none), (5, some 9), (3, some 0),
   (2, some 0), (1, some 0), (0, none), (0, none), (0, none), (0, none),
   (0, none), (0, none), (1, some 9), (0, none), (0, none), (0, none),
   (0, none), (0, none), (0, none), (1, some 9), (0, none), (0, none),
   (7, some 14), (4, some 0), (3, some 0), (0, none), (0, none), (0, none),
   (0, none), (1, some 9), (0, none), (0, none), (4, some 0), (3, some 0),
   (1, some 0), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (5, some 9), (4, some 0), (3, some 0), (2, some 0), (1, some 0),
   (0, none), (0, none), (9, some 12), (7, some 5), (6, some 5), (3, some 0),
   (2, some 0), (0, none), (0, none), (0, some 5), (0, none), (0, none),
   (0, none), (0, some 5), (0, none), (0, none), (0, none), (0, some 5),
   (0, none), (2, some 12), (0, none), (0, none), (0, some 5), (0, none),
   (3, some 0), (2, some 0), (1, some 0), (0, some 1), (0, none), (0, none),
   (0, none), (0, some 5), (0, none), (0, none), (0, none), (0, some 5),
   (0, none), (2, some 12), (0, none), (0, none), (0, some 5), (0, none),
   (4, some 0), (0, some 4), (0, none), (0, some 8), (0, none), (0, some 8),
   (0, none), (0, some 8), (0, none), (2, some 12), (0, some 8), (0, none),
   (0, some 8), (0, none), (4, some 0), (1, some 0), (0, none), (0, none),
   (0, none), (0, none), (0, none), (0, none), (2, some 12), (0, none),
   (0, none), (0, none), (0, none), (4, some 0), (2, some 0), (0, none),
   (0, none), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (0, none), (0, none), (0, none), (0, none), (4, some 0),
   (2, some 0), (1, some 0), (0, none), (0, none), (0, none), (0, none),
   (0, none), (0, none), (0, none), (0, none), (0, none), (0, none),
   (6, some 12), (4, some 0), (3, some 0), (2, some 0), (0, none), (0, none),
   (0, none), (0, none), (4, some 0), (3, some 0), (2, some 0), (1, some 0),
   (0, none), (0, none), (10, some 14), (9, some 12), (8, some 5), (7, some 5),
   (6, some 5), (4, some 0), (3, some 0), (2, some 0), (0, none), (0, none),
   (0, some 5), (0, none), (4, some 0), (3, some 0), (2, some 0), (1, some 0),
   (0, some 1), (0, none), (10, some 9), (9, some 10), (7, some 5), (6, some 5),
   (5, some 6), (3, some 0), (2, some 0), (1, some 0), (0, some 1), (0, none),
   (0, none), (0, none), (0, some 5), (0, none), (1, some 9), (0, some 5),
   (0, none), (2, some 12), (1, some 9), (0, some 5), (0, none), (4, some 0),
   (0, some 4), (0, none), (0, some 8), (0, none), (1, some 9), (0, some 8),
   (0, none), (2, some 12), (1, some 9), (0, some 8), (0, none), (4, some 0),
   (1, some 0), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (2, some 12), (0, none), (0, none), (0, none), (0, none),
   (5, some 9), (4, some 0), (2, some 0), (1, some 0), (0, none), (0, none),
   (0, none), (0, none), (0, none), (0, none), (1, some 9), (0, none),
   (0, none), (6, some 12), (5, some 9), (4, some 0), (3, some 0), (2, some 0),
   (1, some 0), (0, none), (0, none), (8, some 5), (5, some 8), (4, some 0),
   (1, some 0), (0, some 1), (0, none), (1, some 11), (0, some 5), (0, none),
   (2, some 12), (1, some 11), (0, some 5), (0, none), (5, some 11), (4, some 0),
   (2, some 0), (1, some 0), (0, none), (0, none), (1, some 11), (0, none),
   (0, none), (1, some 11), (0, none), (0, none), (6, some 12), (5, some 11),
   (4, some 0), (3, some 0), (2, some 0), (1, some 0), (0, none), (0, none),
   (8, some 5), (6, some 5), (4, some 0), (2, some 0), (0, none), (0, none),
   (0, some 5), (0, none), (0, none), (0, none), (0, some 5), (0, none),
   (0, none), (0, none), (0, some 5), (0, none), (4, some 0), (2, some 0),
   (1, some 0), (0, some 1), (0, none), (0, none), (0, none), (0, some 5),
   (0, none), (0, none), (0, none), (0, some 5), (0, none), (4, some 0),
   (3, some 0), (0, none), (0, none), (0, none), (0, none), (0, none),
   (0, none), (0, none), (0, none), (4, some 0), (3, some 0), (1, some 0),
   (0, none), (0, none), (0, none), (0, none), (0, none), (0, none),
   (4, some 0), (3, some 0), (2, some 0), (0, none), (0, none), (0, none),
   (0, none), (4, some 0), (3, some 0), (2, some 0), (1, some 0), (0, none),
   (0, none), (9, some 12), (8, some 5), (7, some 5), (6, some 5), (4, some 0),
   (3, some 0), (2, some 0), (0, none), (0, none), (0, some 5), (0, none),
   (4, some 0), (3, some 0), (2, some 0), (1, some 0), (0, some 1), (0, none),
   (12, some 14), (11, some 9), (10, some 9), (8, some 5), (7, some 5), (4, some 0),
   (3, some 0), (0, none), (0, none), (0, some 5), (0, none), (1, some 9),
   (0, some 5), (0, none), (4, some 0), (3, some 0), (1, some 0), (0, some 1),
   (0, none), (0, none), (0, none), (0, some 5), (0, none), (5, some 9),
   (4, some 0), (3, some 0), (2, some 0), (1, some 0), (0, none), (0, none),
   (8, some 5), (7, some 5), (6, some 5), (5, some 6), (4, some 0), (3, some 0),
   (2, some 0), (1, some 0), (0, some 1), (0, none), (13, some 12), (12, some 13),
   (11, some 9), (10, some 9), (9, some 10), (8, some 5), (7, some 5), (6, some 5),
   (5, some 6), (4, some 0), (3, some 0), (2, some 0), (1, some 0), (0, some 1),
   (0, none)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem table_checked : check 0 table = true := by decide +kernel

theorem stable_graph_in_table (g : GraphCode) (h : Stable g) :
    g.val ∈ representatives 0 table :=
  stable_mem_representatives table_checked (Nat.zero_le _) h

end ExactCoverBand.OverlapIntervalData

namespace ExactCoverBand.OverlapCatalogue

open OverlapCodes OverlapMasks OverlapSupport OverlapNormalization
open ClosedFamilies (isChoice)
open CoverTransport (choicesPermutation)
open UniformExactCover (Exact selectedBy)

abbrev catalogue : List (List VertexMask) :=
  [[0], [0, 3], [0, 15], [0, 63], [0, 3, 5], [0, 3, 29], [0, 15, 51],
   [0, 3, 5, 9], [0, 3, 5, 57], [0, 3, 12, 15], [0, 3, 29, 45], [0, 3, 60, 63],
   [0, 3, 5, 9, 17], [0, 3, 12, 15, 53], [0, 3, 5, 9, 17, 33],
   [0, 3, 5, 24, 27, 29], [0, 3, 5, 9, 48, 51, 53, 57], [0, 3, 12, 15, 48, 51, 60, 63],
   [0, 3, 5, 24, 27, 29, 40, 43, 45]]

abbrev Entry := GraphCode × (Fin 6 × Fin 6 ⊕ ℕ × VertexMask × Fin catalogue.length)

private def permutationWord (code : ℕ) (i : Fin 6) : Fin 6 :=
  Fin.ofNat _ (code / 6 ^ i.val)

def checkEntry (entry : Entry) : Bool :=
  match entry.2 with
  | .inl (i, j) => missingClique entry.1 i j
  | .inr (perm, base, which) =>
    let p := permutationWord perm
    decide (∀ i j : Fin 6, p i = p j → i = j) && checkFamily entry.1 p base catalogue[which.val]

def HasCatalogueFamily (g : GraphCode) : Prop :=
  ∃ masks ∈ catalogue, ∃ p : Equiv.Perm (Fin 6), ∃ flips : Fin 6 → Equiv.Perm (Fin 2),
    ∀ u, isChoice (masks.map Fin.val) u ↔
      MaxIndependent (adjacent g) (selectedBy (choicesPermutation p flips u))

theorem checkEntry_sound (entry : Entry) (check : checkEntry entry = true)
    (support : Supports (adjacent entry.1)) : HasCatalogueFamily entry.1 := by
  obtain ⟨graph, entry⟩ := entry
  rcases entry with ⟨i, j⟩ | ⟨code, base, which⟩
  · exact False.elim (missingClique_sound check support)
  · simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at check
    let p := Equiv.ofBijective (permutationWord code)
      (Finite.injective_iff_bijective.mp check.1)
    exact ⟨catalogue[which.val], List.getElem_mem which.isLt, p,
      flips p base, checkFamily_sound p check.2⟩

theorem selectedBy_trans (p q : Equiv.Perm (Fin 6)) (flips : Fin 6 → Equiv.Perm (Fin 2))
    (u : Fin 6 → Fin 2) :
    (selectedBy (choicesPermutation q flips u)).map p.toEmbedding =
      selectedBy (choicesPermutation (q.trans p) flips u) := by
  ext a
  rw [Finset.mem_map_equiv]
  simp only [selectedBy, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem catalogue_complete_of_table
    (entries : List Entry)
    (checked : entries.all checkEntry = true)
    (complete : entries.map (fun e => e.1.val) = OverlapIntervals.representatives 0 OverlapIntervalData.table)
    {α : Type*} [DecidableEq α] (blocks : Fin 6 → Finset α)
    {reference : Finset (Fin 6)} {k : ℕ}
    (positive : 0 < k) (uniform : ∀ i, (blocks i).card = k) (existsCover : Exact blocks reference) :
    ∃ masks ∈ catalogue, ∃ p : Equiv.Perm (Fin 6), ∃ flips : Fin 6 → Equiv.Perm (Fin 2),
      ∀ u, isChoice (masks.map Fin.val) u ↔ Exact blocks (selectedBy (choicesPermutation p flips u)) := by
  obtain ⟨g, p, stable, supported, exact_iff⟩ :=
    stable_cover_representative blocks positive uniform existsCover
  have listed := OverlapIntervalData.stable_graph_in_table g stable
  rw [← complete] at listed
  obtain ⟨entry, listed, same⟩ := List.mem_map.mp listed
  have graph : entry.1 = g := Fin.ext same
  have certificate := List.all_eq_true.mp checked entry listed
  have classified := checkEntry_sound entry certificate (by rw [graph]; exact supported)
  rw [graph] at classified
  obtain ⟨masks, member, q, flip, family⟩ := classified
  refine ⟨masks, member, q.trans p, flip, fun u => (family u).trans ?_⟩
  simpa only [selectedBy_trans] using exact_iff (selectedBy (choicesPermutation q flip u))

end ExactCoverBand.OverlapCatalogue

namespace ExactCoverBand.OverlapCatalogueData

open OverlapCatalogue OverlapCodes

def chunk0 : List Entry :=
  [(0, .inr (44790, 63, 0)), (1, .inr (44790, 61, 1)), (3, .inr (44790, 62, 0)),
   (7, .inr (44790, 62, 0)), (15, .inr (44790, 62, 0)), (31, .inr (44790, 62, 0)),
   (35, .inr (44790, 57, 4)), (36, .inr (44550, 51, 9)), (37, .inl (0, 1)),
   (39, .inr (44725, 58, 1)), (44, .inr (44725, 58, 1)), (45, .inr (44725, 58, 1)),
   (47, .inr (44725, 58, 1)), (60, .inr (44725, 58, 1)), (61, .inr (44725, 58, 1)),
   (63, .inr (44725, 58, 1))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk0_checked : chunk0.all checkEntry = true := by decide +kernel

def chunk1 : List Entry :=
  [(102, .inr (44790, 51, 2)), (103, .inr (44790, 60, 0)), (104, .inr (43260, 45, 1)),
   (105, .inr (43260, 45, 1)), (106, .inr (44790, 60, 0)), (107, .inr (44790, 60, 0)),
   (110, .inr (44790, 60, 0)), (111, .inr (44790, 60, 0)), (120, .inr (44790, 60, 0)),
   (121, .inr (44790, 60, 0)), (122, .inr (44790, 60, 0)), (123, .inr (44790, 60, 0)),
   (126, .inr (44790, 60, 0)), (127, .inr (44790, 60, 0)), (238, .inr (44790, 60, 0)),
   (239, .inr (44790, 60, 0))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk1_checked : chunk1.all checkEntry = true := by decide +kernel

def chunk2 : List Entry :=
  [(240, .inr (35490, 29, 1)), (241, .inr (35490, 29, 1)), (242, .inr (44790, 60, 0)),
   (243, .inr (44790, 60, 0)), (246, .inr (44790, 60, 0)), (247, .inr (44790, 60, 0)),
   (254, .inr (44790, 60, 0)), (255, .inr (44790, 60, 0)), (510, .inr (44790, 60, 0)),
   (511, .inr (44790, 60, 0)), (615, .inr (44790, 49, 7)), (616, .inr (44185, 35, 15)),
   (617, .inl (0, 1)), (619, .inl (0, 1)), (623, .inr (44185, 50, 4)),
   (632, .inr (44185, 50, 4))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk2_checked : chunk2.all checkEntry = true := by decide +kernel

def chunk3 : List Entry :=
  [(633, .inr (44185, 50, 4)), (635, .inr (44185, 50, 4)), (639, .inr (44185, 50, 4)),
   (649, .inr (43350, 37, 15)), (651, .inl (0, 2)), (655, .inr (39625, 38, 9)),
   (656, .inr (26850, 7, 17)), (657, .inl (0, 1)), (658, .inl (0, 2)),
   (659, .inl (0, 1)), (662, .inr (39625, 38, 9)), (663, .inr (39625, 38, 9)),
   (665, .inr (39625, 38, 9)), (667, .inr (39625, 38, 9)), (671, .inr (39625, 38, 9)),
   (682, .inr (44790, 43, 0))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk3_checked : chunk3.all checkEntry = true := by decide +kernel

def chunk4 : List Entry :=
  [(683, .inl (0, 2)), (684, .inl (0, 0)), (685, .inl (0, 3)),
   (686, .inl (0, 4)), (687, .inl (1, 2)), (688, .inl (1, 2)),
   (689, .inl (0, 1)), (690, .inl (0, 2)), (691, .inl (0, 1)),
   (692, .inl (0, 3)), (693, .inl (0, 1)), (694, .inl (1, 2)),
   (695, .inl (0, 1)), (696, .inl (0, 4)), (697, .inl (1, 2)),
   (698, .inl (0, 2))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk4_checked : chunk4.all checkEntry = true := by decide +kernel

def chunk5 : List Entry :=
  [(699, .inl (0, 2)), (700, .inl (0, 3)), (701, .inl (0, 3)),
   (702, .inl (0, 4)), (703, .inl (1, 2)), (750, .inr (44300, 52, 5)),
   (751, .inr (44300, 52, 1)), (752, .inr (33150, 21, 9)), (753, .inr (33150, 21, 9)),
   (754, .inl (0, 2)), (755, .inl (0, 1)), (758, .inr (44300, 52, 1)),
   (759, .inr (44300, 52, 1)), (760, .inr (44300, 52, 1)), (761, .inr (44300, 52, 1)),
   (762, .inr (44300, 52, 1))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk5_checked : chunk5.all checkEntry = true := by decide +kernel

def chunk6 : List Entry :=
  [(763, .inr (44300, 52, 1)), (766, .inr (44300, 52, 1)), (767, .inr (44300, 52, 1)),
   (920, .inr (44300, 7, 11)), (921, .inr (44300, 52, 1)), (922, .inl (0, 2)),
   (923, .inr (44300, 52, 1)), (926, .inr (44300, 52, 1)), (927, .inr (44300, 52, 1)),
   (954, .inl (0, 2)), (955, .inr (44300, 52, 1)), (956, .inr (44300, 52, 1)),
   (957, .inr (44300, 52, 1)), (958, .inr (44300, 52, 1)), (959, .inr (44300, 52, 1)),
   (1022, .inr (44300, 52, 1))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk6_checked : chunk6.all checkEntry = true := by decide +kernel

def chunk7 : List Entry :=
  [(1023, .inr (44300, 52, 1)), (1740, .inr (44790, 39, 0)), (1741, .inr (44790, 37, 5)),
   (1743, .inr (39865, 38, 2)), (1744, .inr (35490, 7, 11)), (1745, .inl (0, 1)),
   (1747, .inl (0, 1)), (1748, .inl (0, 3)), (1749, .inr (39865, 38, 2)),
   (1751, .inr (39865, 38, 2)), (1756, .inl (0, 3)), (1757, .inr (39865, 38, 2)),
   (1759, .inr (39865, 38, 2)), (1775, .inr (44790, 56, 0)), (1776, .inr (35490, 25, 1)),
   (1777, .inr (35490, 25, 1))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk7_checked : chunk7.all checkEntry = true := by decide +kernel

def chunk8 : List Entry :=
  [(1779, .inr (35490, 25, 1)), (1780, .inr (44790, 56, 0)), (1781, .inr (44790, 56, 0)),
   (1783, .inr (44790, 56, 0)), (1788, .inr (44790, 56, 0)), (1789, .inr (44790, 56, 0)),
   (1791, .inr (44790, 56, 0)), (1809, .inr (35610, 25, 4)), (1811, .inr (35610, 25, 4)),
   (1813, .inr (35455, 26, 1)), (1815, .inr (35455, 26, 1)), (1821, .inr (35455, 26, 1)),
   (1823, .inr (35455, 26, 1)), (1842, .inr (44790, 27, 0)), (1843, .inr (35610, 25, 4)),
   (1844, .inl (0, 5))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk8_checked : chunk8.all checkEntry = true := by decide +kernel

def chunk9 : List Entry :=
  [(1845, .inr (35455, 26, 1)), (1846, .inl (0, 5)), (1847, .inr (35455, 26, 1)),
   (1852, .inr (35455, 26, 1)), (1853, .inr (35455, 26, 1)), (1854, .inr (35455, 26, 1)),
   (1855, .inr (35455, 26, 1)), (1876, .inl (2, 3)), (1877, .inr (44790, 56, 0)),
   (1878, .inr (34890, 19, 2)), (1879, .inr (44790, 56, 0)), (1880, .inr (44790, 7, 3)),
   (1881, .inr (44790, 56, 0)), (1882, .inr (44790, 56, 0)), (1883, .inr (44790, 56, 0)),
   (1884, .inr (44790, 7, 3))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk9_checked : chunk9.all checkEntry = true := by decide +kernel

def chunk10 : List Entry :=
  [(1885, .inr (44790, 56, 0)), (1886, .inr (44790, 56, 0)), (1887, .inr (44790, 56, 0)),
   (1910, .inr (34890, 19, 2)), (1911, .inr (44790, 56, 0)), (1912, .inr (44790, 56, 0)),
   (1913, .inr (44790, 56, 0)), (1914, .inr (44790, 56, 0)), (1915, .inr (44790, 56, 0)),
   (1916, .inr (44790, 56, 0)), (1917, .inr (44790, 56, 0)), (1918, .inr (44790, 56, 0)),
   (1919, .inr (44790, 56, 0)), (2012, .inr (44790, 7, 3)), (2013, .inr (44790, 56, 0)),
   (2014, .inr (44790, 56, 0))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk10_checked : chunk10.all checkEntry = true := by decide +kernel

def chunk11 : List Entry :=
  [(2015, .inr (44790, 56, 0)), (2046, .inr (44790, 56, 0)), (2047, .inr (44790, 56, 0)),
   (4060, .inr (44790, 7, 3)), (4061, .inr (44790, 56, 0)), (4063, .inr (44790, 56, 0)),
   (4095, .inr (44790, 56, 0)), (5871, .inr (44790, 33, 12)), (5872, .inr (39865, 3, 16)),
   (5873, .inl (0, 1)), (5875, .inl (0, 1)), (5879, .inl (0, 1)),
   (5887, .inr (39865, 34, 7)), (5905, .inr (35610, 5, 18)), (5907, .inl (0, 2)),
   (5911, .inl (0, 2))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk11_checked : chunk11.all checkEntry = true := by decide +kernel

def chunk12 : List Entry :=
  [(5919, .inr (6860, 6, 15)), (5938, .inr (41715, 11, 1)), (5939, .inl (0, 2)),
   (5940, .inr (44790, 19, 0)), (5941, .inl (0, 3)), (5942, .inr (44790, 19, 0)),
   (5943, .inl (0, 2)), (5948, .inl (0, 0)), (5949, .inl (0, 3)),
   (5950, .inl (0, 5)), (5951, .inl (1, 2)), (6006, .inr (44790, 19, 0)),
   (6007, .inl (0, 2)), (6008, .inl (0, 0)), (6009, .inl (0, 4)),
   (6010, .inl (0, 0))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk12_checked : chunk12.all checkEntry = true := by decide +kernel

def chunk13 : List Entry :=
  [(6011, .inl (0, 2)), (6014, .inl (0, 5)), (6015, .inl (1, 2)),
   (6142, .inr (40340, 36, 8)), (6143, .inr (40340, 36, 4)), (6451, .inr (36150, 9, 16)),
   (6455, .inl (0, 3)), (6463, .inr (6025, 10, 15)), (6518, .inr (44790, 19, 0)),
   (6519, .inl (0, 3)), (6522, .inl (0, 0)), (6523, .inl (0, 4)),
   (6526, .inl (0, 2)), (6527, .inl (1, 3)), (6654, .inr (8780, 12, 13)),
   (6655, .inr (8780, 12, 9))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk13_checked : chunk13.all checkEntry = true := by decide +kernel

def chunk14 : List Entry :=
  [(6996, .inr (44790, 23, 0)), (6997, .inr (44790, 21, 1)), (6999, .inr (44790, 22, 0)),
   (7000, .inr (43260, 7, 1)), (7001, .inr (44790, 22, 0)), (7003, .inr (44790, 22, 0)),
   (7004, .inr (43260, 7, 1)), (7005, .inr (44790, 22, 0)), (7007, .inr (44790, 22, 0)),
   (7031, .inl (0, 3)), (7032, .inl (0, 0)), (7033, .inl (0, 0)),
   (7035, .inl (0, 4)), (7036, .inl (0, 5)), (7037, .inl (0, 1)),
   (7039, .inl (1, 3))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk14_checked : chunk14.all checkEntry = true := by decide +kernel

def chunk15 : List Entry :=
  [(7064, .inr (44300, 7, 1)), (7065, .inl (0, 0)), (7066, .inr (44790, 11, 0)),
   (7067, .inl (0, 0)), (7068, .inr (44790, 7, 0)), (7069, .inl (0, 0)),
   (7070, .inl (0, 0)), (7071, .inl (0, 0)), (7098, .inr (44790, 11, 0)),
   (7099, .inl (0, 4)), (7100, .inl (0, 5)), (7101, .inl (0, 1)),
   (7102, .inl (0, 2)), (7103, .inl (1, 4)), (7132, .inr (44790, 7, 0)),
   (7133, .inl (0, 5))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk15_checked : chunk15.all checkEntry = true := by decide +kernel

def chunk16 : List Entry :=
  [(7134, .inl (0, 3)), (7135, .inl (1, 5)), (7166, .inl (2, 3)),
   (7167, .inl (2, 3)), (8156, .inr (44790, 7, 0)), (8157, .inr (36150, 5, 10)),
   (8159, .inr (6975, 40, 5)), (8191, .inr (41715, 40, 1)), (15768, .inr (44790, 15, 0)),
   (15769, .inr (44790, 13, 1)), (15771, .inr (44790, 14, 0)), (15775, .inr (44790, 14, 0)),
   (15803, .inr (44790, 9, 8)), (15804, .inr (44550, 3, 13)), (15805, .inl (0, 1)),
   (15807, .inr (7465, 10, 5))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk16_checked : chunk16.all checkEntry = true := by decide +kernel

def chunk17 : List Entry :=
  [(15870, .inr (44790, 3, 6)), (15871, .inr (9020, 12, 2)), (16383, .inr (44790, 48, 0)),
   (32767, .inr (44790, 1, 14))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chunk17_checked : chunk17.all checkEntry = true := by decide +kernel

def entries : List Entry :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17

theorem entries_checked : entries.all checkEntry = true := by
  simp only [entries, List.all_append, Bool.true_and, chunk0_checked, chunk1_checked, chunk2_checked, chunk3_checked, chunk4_checked, chunk5_checked, chunk6_checked, chunk7_checked, chunk8_checked, chunk9_checked, chunk10_checked, chunk11_checked, chunk12_checked, chunk13_checked, chunk14_checked, chunk15_checked, chunk16_checked, chunk17_checked]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem entries_complete :
    entries.map (fun e => e.1.val) = OverlapIntervals.representatives 0 OverlapIntervalData.table := by
  decide +kernel

theorem complete {α : Type*} [DecidableEq α] (blocks : Fin 6 → Finset α)
    {reference : Finset (Fin 6)} {k : ℕ}
    (positive : 0 < k) (uniform : ∀ i, (blocks i).card = k)
    (existsCover : UniformExactCover.Exact blocks reference) :
    ∃ masks ∈ catalogue, ∃ p : Equiv.Perm (Fin 6), ∃ flips : Fin 6 → Equiv.Perm (Fin 2),
      ∀ u, ClosedFamilies.isChoice (masks.map Fin.val) u ↔
        UniformExactCover.Exact blocks (UniformExactCover.selectedBy (CoverTransport.choicesPermutation p flips u)) :=
  catalogue_complete_of_table entries entries_checked entries_complete blocks positive uniform existsCover

end ExactCoverBand.OverlapCatalogueData

namespace ExactCoverBand.LiteralSupport

open PEqualNP.MetaComplexity (DMFormula)
open FormulaRoot (names Fits Blocked)

def literals {n : Nat} (polarity : Bool) : DMFormula n → Finset (Fin n)
  | .lit i pol => if pol = polarity then {i} else ∅
  | .and l r | .or l r => literals polarity l ∪ literals polarity r

theorem names_eq_union {n : Nat} (f : DMFormula n) :
    names f = literals true f ∪ literals false f := by
  induction f with
  | lit i pol => cases pol <;> simp [names, literals]
  | and l r hl hr | or l r hl hr =>
    simp [names, literals, hl, hr, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]

theorem literal_cards_le {n : Nat} (f : DMFormula n) :
    (literals true f).card + (literals false f).card ≤ f.leaves := by
  induction f with
  | lit i pol => cases pol <;> simp [literals, DMFormula.leaves]
  | and l r hl hr | or l r hl hr =>
    simp only [literals, DMFormula.leaves]
    have hp := Finset.card_union_le (literals true l) (literals true r)
    have hn := Finset.card_union_le (literals false l) (literals false r)
    omega

theorem preserves_true_of_absent {n : Nat} (f : DMFormula n) (i : Fin n) (pol : Bool)
    (missing : i ∉ literals pol f) {x y : Fin n → Bool} (atI : x i = pol)
    (agree : ∀ j, j ≠ i → x j = y j) (yes : f.eval x = true) :
    f.eval y = true := by
  induction f with
  | lit j p =>
    by_cases same : j = i
    · subst j
      have diff : p ≠ pol := fun e => by simp [literals, e] at missing
      cases p <;> cases pol <;> simp_all [DMFormula.eval]
    · simpa only [DMFormula.eval, agree j same] using yes
  | and l r hl hr =>
    simp only [literals, Finset.mem_union, not_or] at missing
    simp only [DMFormula.eval, Bool.and_eq_true] at yes ⊢
    exact ⟨hl missing.1 yes.1, hr missing.2 yes.2⟩
  | or l r hl hr =>
    simp only [literals, Finset.mem_union, not_or] at missing
    simp only [DMFormula.eval, Bool.or_eq_true] at yes ⊢
    exact yes.imp (hl missing.1) (hr missing.2)

theorem required_literal {n : Nat} (f : DMFormula n) (i : Fin n) (pol : Bool)
    {x y : Fin n → Bool} (atI : x i = pol)
    (agree : ∀ j, j ≠ i → x j = y j)
    (yes : f.eval x = true) (no : f.eval y = false) :
    i ∈ literals pol f := by
  by_contra missing
  have result := preserves_true_of_absent f i pol missing atI agree yes
  rw [no] at result
  contradiction

theorem blocked_by_both_signs {n cap : Nat} {support both : Finset (Fin n)}
    {good bad : (Fin n → Bool) → Prop}
    (over : cap < support.card + both.card)
    (witness : ∀ i ∈ both, ∀ pol, ∃ x y, good x ∧ bad y ∧ x i = pol ∧
      ∀ j, j ≠ i → x j = y j) :
    Blocked support cap good bad := by
  intro f exactNames budget yes no
  have double : both ⊆ literals true f ∩ literals false f := by
    intro i hi
    have has (p : Bool) : i ∈ literals p f := by
      obtain ⟨x, y, hx, hy, set, agree⟩ := witness i hi p
      exact required_literal f i p set agree (yes x hx) (no y hy)
    exact Finset.mem_inter.mpr ⟨has true, has false⟩
  have count := Finset.card_le_card double
  have split := Finset.card_union_add_card_inter (literals true f) (literals false f)
  have enough := literal_cards_le f
  have union := names_eq_union f
  rw [exactNames] at union
  rw [← union] at split
  omega

end ExactCoverBand.LiteralSupport

namespace ExactCoverBand.OneHotCuts

open PEqualNP.MetaComplexity (DMFormula)
open LiteralSupport (literals required_literal)

def one {n : Nat} (i : Fin n) (j : Fin n) : Bool := decide (j = i)
def two {n : Nat} (i j : Fin n) (k : Fin n) : Bool := decide (k = i ∨ k = j)

theorem two_comm {n : Nat} (i j : Fin n) : two i j = two j i := by
  funext k
  simp [two, or_comm]

def occurrences {n : Nat} (pol : Bool) (s : Finset (Fin n)) : DMFormula n → Nat
  | .lit i p => if i ∈ s ∧ p = pol then 1 else 0
  | .and l r | .or l r => occurrences pol s l + occurrences pol s r

theorem occurrences_mono {n : Nat} (pol : Bool) {s t : Finset (Fin n)}
    (sub : s ⊆ t) (f : DMFormula n) : occurrences pol s f ≤ occurrences pol t f := by
  induction f with
  | lit i p =>
    by_cases h : i ∈ s ∧ p = pol
    · simp [occurrences, h, sub h.1]
    · simp [occurrences, h]
  | and a b ha hb | or a b ha hb => exact Nat.add_le_add ha hb

theorem occurrences_union {n : Nat} (pol : Bool) {s t : Finset (Fin n)}
    (disjoint : Disjoint s t) (f : DMFormula n) :
    occurrences pol (s ∪ t) f = occurrences pol s f + occurrences pol t f := by
  induction f with
  | lit i p =>
    by_cases a : i ∈ s
    · have b : i ∉ t := fun h => Finset.disjoint_left.mp disjoint a h
      simp [occurrences, a, b]
    · simp [occurrences, a]
  | and a b ha hb | or a b ha hb =>
    simp only [occurrences, ha, hb]
    omega

theorem card_literals_inter_le {n : Nat} (pol : Bool) (s : Finset (Fin n)) (f : DMFormula n) :
    (literals pol f ∩ s).card ≤ occurrences pol s f := by
  induction f with
  | lit i p =>
    by_cases h : p = pol
    · by_cases hi : i ∈ s <;> simp [literals, occurrences, h, hi]
    · simp [literals, occurrences, h]
  | and a b ha hb | or a b ha hb =>
    simp only [literals, occurrences, Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)

theorem count_leaves {n : Nat} (f : DMFormula n) :
    occurrences true Finset.univ f + occurrences false Finset.univ f = f.leaves := by
  induction f with
  | lit i p => cases p <;> simp [occurrences, DMFormula.leaves]
  | and a b ha hb | or a b ha hb =>
    simp only [occurrences, DMFormula.leaves] at *
    omega

theorem negative_at_edge {n : Nat} (f : DMFormula n) {i j : Fin n} (ne : i ≠ j)
    (yes : f.eval (one i) = true) (no : f.eval (two i j) = false) :
    j ∈ literals false f := by
  refine required_literal f j false (by simp [one, Ne.symm ne]) ?_ yes no
  intro k different
  simp [one, two, different]

abbrev Cut (n : Nat) := Finset (Fin n) × Finset (Fin n)
abbrev Edges (n : Nat) := Finset (Fin n × Fin n)

def separates {n : Nat} (c : Cut n) (i j : Fin n) : Prop :=
  (i ∈ c.1 ∧ j ∈ c.2) ∨ (j ∈ c.1 ∧ i ∈ c.2)

def cost {n : Nat} (cuts : List (Cut n)) : Nat :=
  (cuts.map fun c => c.1.card + c.2.card).sum

def Covers {n : Nat} (cuts : List (Cut n)) (vertices : Finset (Fin n)) (edges : Edges n) : Prop :=
  (∀ c ∈ cuts, Disjoint c.1 c.2) ∧
  ∀ i j, i ∈ vertices → j ∈ vertices → i ≠ j → (i, j) ∈ edges →
    ∃ c ∈ cuts, separates c i j

theorem cover_of_formula {n : Nat} (f : DMFormula n) (vertices : Finset (Fin n)) (edges : Edges n)
    (yes : ∀ i ∈ vertices, f.eval (one i) = true)
    (no : ∀ i j, (i, j) ∈ edges → f.eval (two i j) = false) :
    ∃ cuts : List (Cut n), Covers cuts vertices edges ∧
      cost cuts ≤ occurrences false vertices f := by
  classical
  induction f generalizing vertices edges with
  | lit k pol =>
    refine ⟨[], ⟨by simp, ?_⟩, by simp [cost]⟩
    intro i j vi vj ne edge
    have hi := yes i vi
    have hj := yes j vj
    have hij := no i j edge
    cases pol
    · simp [DMFormula.eval, one, two] at hi hj hij
      exact False.elim (hj (hij hi))
    · simp [DMFormula.eval, one, two] at hi hj hij
      exact False.elim (ne (hi.symm.trans hj))
  | and left right ihLeft ihRight =>
    let eLeft := edges.filter fun e => left.eval (two e.1 e.2) = false
    let eRight := edges.filter fun e => left.eval (two e.1 e.2) = true
    have yLeft : ∀ i ∈ vertices, left.eval (one i) = true := by
      intro i hi
      have h := yes i hi
      simp only [DMFormula.eval, Bool.and_eq_true] at h
      exact h.1
    have yRight : ∀ i ∈ vertices, right.eval (one i) = true := by
      intro i hi
      have h := yes i hi
      simp only [DMFormula.eval, Bool.and_eq_true] at h
      exact h.2
    obtain ⟨lc, ⟨ld, lcover⟩, lcost⟩ := ihLeft vertices eLeft yLeft (fun i j h =>
      (Finset.mem_filter.mp h).2)
    obtain ⟨rc, ⟨rd, rcover⟩, rcost⟩ := ihRight vertices eRight yRight (by
      intro i j h
      obtain ⟨member, leftValue⟩ := Finset.mem_filter.mp h
      simpa [DMFormula.eval, leftValue] using no i j member)
    refine ⟨lc ++ rc, ⟨?_, ?_⟩, ?_⟩
    · intro c h
      exact (List.mem_append.mp h).elim (ld c) (rd c)
    · intro i j hi hj ne present
      cases h : left.eval (two i j)
      · obtain ⟨c, member, separated⟩ :=
          lcover i j hi hj ne (Finset.mem_filter.mpr ⟨present, h⟩)
        exact ⟨c, List.mem_append_left _ member, separated⟩
      · obtain ⟨c, member, separated⟩ :=
          rcover i j hi hj ne (Finset.mem_filter.mpr ⟨present, h⟩)
        exact ⟨c, List.mem_append_right _ member, separated⟩
    · simp only [cost, List.map_append, List.sum_append, occurrences] at *
      omega
  | or left right ihLeft ihRight =>
    let l := vertices.filter fun i => left.eval (one i) = true
    let r := vertices.filter fun i => left.eval (one i) = false
    have lsub : l ⊆ vertices := Finset.filter_subset _ _
    have rsub : r ⊆ vertices := Finset.filter_subset _ _
    have lr : Disjoint l r := by
      apply Finset.disjoint_left.mpr
      intro i li ri
      have a := (Finset.mem_filter.mp li).2
      have b := (Finset.mem_filter.mp ri).2
      rw [a] at b
      contradiction
    have split (i : Fin n) (hi : i ∈ vertices) : i ∈ l ∨ i ∈ r := by
      cases h : left.eval (one i) <;> simp [l, r, hi, h]
    have nl : ∀ i j, (i, j) ∈ edges → left.eval (two i j) = false := by
      intro i j h
      have both := no i j h
      simp only [DMFormula.eval, Bool.or_eq_false_iff] at both
      exact both.1
    have nr : ∀ i j, (i, j) ∈ edges → right.eval (two i j) = false := by
      intro i j h
      have both := no i j h
      simp only [DMFormula.eval, Bool.or_eq_false_iff] at both
      exact both.2
    have yl : ∀ i ∈ l, left.eval (one i) = true := fun _ hi => (Finset.mem_filter.mp hi).2
    have yr : ∀ i ∈ r, right.eval (one i) = true := by
      intro i hi
      obtain ⟨member, leftValue⟩ := Finset.mem_filter.mp hi
      simpa [DMFormula.eval, leftValue] using yes i member
    obtain ⟨lc, ⟨ld, lcover⟩, lcost⟩ := ihLeft l edges yl nl
    obtain ⟨rc, ⟨rd, rcover⟩, rcost⟩ := ihRight r edges yr nr
    let touchedL := l.filter fun i => ∃ j ∈ r, (i, j) ∈ edges ∨ (j, i) ∈ edges
    let touchedR := r.filter fun j => ∃ i ∈ l, (i, j) ∈ edges ∨ (j, i) ∈ edges
    have tl : touchedL ⊆ l := Finset.filter_subset _ _
    have tr : touchedR ⊆ r := Finset.filter_subset _ _
    have crossedL : touchedR.card ≤ occurrences false touchedR left := by
      apply (Finset.card_le_card (show touchedR ⊆ literals false left ∩ touchedR from ?_)).trans
        (card_literals_inter_le false touchedR left)
      intro j hj
      obtain ⟨jr, i, il, edge⟩ := Finset.mem_filter.mp hj
      have ne : i ≠ j := fun h => Finset.disjoint_left.mp lr (h ▸ il) jr
      have rejected : left.eval (two i j) = false := edge.elim (nl i j)
        (fun h => by rw [two_comm]; exact nl j i h)
      exact Finset.mem_inter.mpr ⟨negative_at_edge left ne (yl i il) rejected, hj⟩
    have crossedR : touchedL.card ≤ occurrences false touchedL right := by
      apply (Finset.card_le_card (show touchedL ⊆ literals false right ∩ touchedL from ?_)).trans
        (card_literals_inter_le false touchedL right)
      intro i hi
      obtain ⟨il, j, jr, edge⟩ := Finset.mem_filter.mp hi
      have ne : j ≠ i := fun h => Finset.disjoint_left.mp lr il (h ▸ jr)
      have rejected : right.eval (two j i) = false := edge.elim
        (fun h => by rw [two_comm]; exact nr i j h) (nr j i)
      exact Finset.mem_inter.mpr ⟨negative_at_edge right ne (yr j jr) rejected, hi⟩
    have sepL : Disjoint l touchedR := lr.mono_right tr
    have sepR : Disjoint r touchedL := lr.symm.mono_right tl
    have addL := occurrences_mono false (Finset.union_subset lsub (tr.trans rsub)) left
    have addR := occurrences_mono false (Finset.union_subset rsub (tl.trans lsub)) right
    rw [occurrences_union false sepL] at addL
    rw [occurrences_union false sepR] at addR
    refine ⟨(touchedL, touchedR) :: (lc ++ rc), ⟨?_, ?_⟩, ?_⟩
    · intro c member
      rcases List.mem_cons.mp member with rfl | tail
      · exact lr.mono tl tr
      · exact (List.mem_append.mp tail).elim (ld c) (rd c)
    · intro i j hi hj ne present
      rcases split i hi with il | ir
      · rcases split j hj with jl | jr
        · obtain ⟨c, member, sep⟩ := lcover i j il jl ne present
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_left _ member), sep⟩
        · refine ⟨(touchedL, touchedR), by simp, Or.inl ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨il, j, jr, Or.inl present⟩
          · exact Finset.mem_filter.mpr ⟨jr, i, il, Or.inl present⟩
      · rcases split j hj with jl | jr
        · refine ⟨(touchedL, touchedR), by simp, Or.inr ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨jl, i, ir, Or.inr present⟩
          · exact Finset.mem_filter.mpr ⟨ir, j, jl, Or.inr present⟩
        · obtain ⟨c, member, sep⟩ := rcover i j ir jr ne present
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_right _ member), sep⟩
    · simp only [cost, List.map_cons, List.sum_cons, List.map_append, List.sum_append, occurrences] at *
      omega

end ExactCoverBand.OneHotCuts

namespace ExactCoverBand.OneHotEntropy

open PEqualNP.MetaComplexity (DMFormula)
open OneHotCuts
open LiteralSupport (literals required_literal)

private def consBit (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ eq => (List.cons.inj eq).2⟩

private theorem consBit_apply (b : Bool) (xs : List Bool) : consBit b xs = b :: xs := rfl

private theorem opposite_heads (a b : Finset (List Bool)) :
    Disjoint (a.map (consBit false)) (b.map (consBit true)) := by
  apply Finset.disjoint_left.mpr
  intro _ ha hb
  obtain ⟨xs, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨ys, _, impossible⟩ := Finset.mem_map.mp hb
  change true :: ys = false :: xs at impossible
  simp at impossible

private def extend (s : Finset (List Bool)) : Finset (List Bool) :=
  s.map (consBit false) ∪ s.map (consBit true)

private theorem card_extend (s : Finset (List Bool)) : (extend s).card = s.card * 2 := by
  rw [extend, Finset.card_union_of_disjoint (opposite_heads _ _), Finset.card_map, Finset.card_map]
  omega

private def cube {n : Nat} : List (Cut n) → Finset (List Bool)
  | [] => {[]}
  | _ :: tail => extend (cube tail)

private def compatible {n : Nat} (i : Fin n) : List (Cut n) → Finset (List Bool)
  | [] => {[]}
  | cut :: tail =>
    if i ∈ cut.1 then (compatible i tail).map (consBit false)
    else if i ∈ cut.2 then (compatible i tail).map (consBit true)
    else extend (compatible i tail)

private def memberships {n : Nat} (i : Fin n) : List (Cut n) → Nat
  | [] => 0
  | cut :: tail => (if i ∈ cut.1 ∪ cut.2 then 1 else 0) + memberships i tail

private theorem cube_card {n : Nat} (cuts : List (Cut n)) : (cube cuts).card = 2 ^ cuts.length := by
  induction cuts with
  | nil => simp [cube]
  | cons cut tail h => simp [cube, card_extend, h, Nat.pow_succ]

private theorem mem_compatible {n : Nat} {i : Fin n} {cut : Cut n} {tail : List (Cut n)}
    {seq : List Bool} (disjoint : Disjoint cut.1 cut.2) :
    seq ∈ compatible i (cut :: tail) ↔
      ∃ b xs, b :: xs = seq ∧ xs ∈ compatible i tail ∧
        (i ∈ cut.1 → b = false) ∧ (i ∈ cut.2 → b = true) := by
  by_cases left : i ∈ cut.1
  · have right : i ∉ cut.2 := fun h => Finset.disjoint_left.mp disjoint left h
    simp [compatible, left, right, Finset.mem_map, consBit_apply, and_comm]
  · by_cases right : i ∈ cut.2
    · simp [compatible, left, right, Finset.mem_map, consBit_apply, and_comm]
    · simp only [compatible, left, right, ite_false, extend, Finset.mem_union, Finset.mem_map,
        consBit_apply, false_implies, and_true]
      constructor
      · rintro (⟨xs, hm, same⟩ | ⟨xs, hm, same⟩)
        · exact ⟨false, xs, same, hm⟩
        · exact ⟨true, xs, same, hm⟩
      · rintro ⟨b, xs, same, hm⟩
        cases b
        · exact Or.inl ⟨xs, hm, same⟩
        · exact Or.inr ⟨xs, hm, same⟩

private theorem compatible_subset {n : Nat} (i : Fin n) (cuts : List (Cut n)) :
    compatible i cuts ⊆ cube cuts := by
  induction cuts with
  | nil => rfl
  | cons cut tail ih =>
    have f : (compatible i tail).map (consBit false) ⊆ (cube tail).map (consBit false) :=
      Finset.map_subset_map.mpr ih
    have t : (compatible i tail).map (consBit true) ⊆ (cube tail).map (consBit true) :=
      Finset.map_subset_map.mpr ih
    by_cases left : i ∈ cut.1
    · simpa [compatible, cube, left, extend] using f.trans (Finset.subset_union_left (s₂ := (cube tail).map (consBit true)))
    · by_cases right : i ∈ cut.2
      · simpa [compatible, cube, left, right, extend] using t.trans (Finset.subset_union_right (s₁ := (cube tail).map (consBit false)))
      · simpa [compatible, cube, left, right, extend] using Finset.union_subset_union f t

private theorem card_times_pow {n : Nat} (i : Fin n) (cuts : List (Cut n)) :
    (compatible i cuts).card * 2 ^ memberships i cuts = 2 ^ cuts.length := by
  induction cuts with
  | nil => simp [compatible, memberships]
  | cons cut tail ih =>
    by_cases left : i ∈ cut.1
    · have h : i ∈ cut.1 ∪ cut.2 := Finset.mem_union_left _ left
      simp [compatible, memberships, left, h, Nat.pow_add, Nat.pow_succ,
        Nat.mul_comm, Nat.mul_left_comm, ih]
    · by_cases right : i ∈ cut.2
      · have h : i ∈ cut.1 ∪ cut.2 := Finset.mem_union_right _ right
        simp [compatible, memberships, left, right, h, Nat.pow_add, Nat.pow_succ,
          Nat.mul_comm, Nat.mul_left_comm, ih]
      · have h : i ∉ cut.1 ∪ cut.2 := by simp [left, right]
        simp [compatible, memberships, left, right, h, card_extend, Nat.pow_succ,
          Nat.mul_comm, Nat.mul_assoc, ih]

private theorem compatible_disjoint {n : Nat} {i j : Fin n} {cuts : List (Cut n)}
    (proper : ∀ c ∈ cuts, Disjoint c.1 c.2)
    (separated : ∃ c ∈ cuts, separates c i j) : Disjoint (compatible i cuts) (compatible j cuts) := by
  induction cuts with
  | nil => simp at separated
  | cons cut tail ih =>
    apply Finset.disjoint_left.mpr
    intro seq iMem jMem
    have h := proper cut (List.mem_cons_self ..)
    obtain ⟨b, xi, first, ix, iLeft, iRight⟩ := (mem_compatible h).mp iMem
    obtain ⟨d, xj, second, jx, jLeft, jRight⟩ := (mem_compatible h).mp jMem
    obtain ⟨rfl, rfl⟩ := List.cons.inj (first.trans second.symm)
    obtain ⟨c, member, agree⟩ := separated
    rcases List.mem_cons.mp member with rfl | tailMember
    · rcases agree with ⟨a, b⟩ | ⟨a, b⟩
      · exact Bool.noConfusion ((iLeft a).symm.trans (jRight b))
      · exact Bool.noConfusion ((jLeft a).symm.trans (iRight b))
    · exact Finset.disjoint_left.mp (ih (fun h hm => proper h (List.mem_cons_of_mem _ hm))
        ⟨c, tailMember, agree⟩) ix jx

private theorem sum_cards_below {n : Nat} (cuts : List (Cut n))
    (proper : ∀ c ∈ cuts, Disjoint c.1 c.2)
    (complete : ∀ i j, i ≠ j → ∃ c ∈ cuts, separates c i j) :
    ∑ i : Fin n, (compatible i cuts).card ≤ 2 ^ cuts.length := by
  have disjoint : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun i => compatible i cuts) :=
    fun i _ j _ distinct => compatible_disjoint proper (complete i j distinct)
  have sub : (Finset.univ : Finset (Fin n)).biUnion (fun i => compatible i cuts) ⊆ cube cuts :=
    Finset.biUnion_subset.mpr fun i _ => compatible_subset i cuts
  have bound := Finset.card_le_card sub
  rw [Finset.card_biUnion disjoint, cube_card] at bound
  exact bound

private theorem sum_memberships_eq_cost {n : Nat} (cuts : List (Cut n))
    (proper : ∀ c ∈ cuts, Disjoint c.1 c.2) :
    ∑ i : Fin n, memberships i cuts = cost cuts := by
  induction cuts with
  | nil => simp [memberships, cost]
  | cons cut tail ih =>
    simp only [memberships, Finset.sum_add_distrib, cost, List.map_cons, List.sum_cons]
    have total : ∑ i : Fin n, (if i ∈ cut.1 ∪ cut.2 then (1 : Nat) else 0) =
        (cut.1 ∪ cut.2).card := by
      have same : (Finset.univ.filter fun i : Fin n => i ∈ cut.1 ∪ cut.2) = cut.1 ∪ cut.2 := by
        ext i
        simp
      rw [Finset.sum_boole, same]
      rfl
    rw [total, Finset.card_union_of_disjoint (proper cut (List.mem_cons_self ..))]
    rw [ih (fun c member => proper c (List.mem_cons_of_mem _ member))]
    rfl

private theorem pow_ge_succ (d : Nat) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem weighted_inequality (q k area volume : Nat) (product : area * 2 ^ k = volume) :
    (q + 1) * volume ≤ 2 ^ q * area + k * volume := by
  by_cases enough : q + 1 ≤ k
  · exact (Nat.mul_le_mul_right _ enough).trans (Nat.le_add_left _ _)
  · have qk : k ≤ q := by omega
    have add : k + (q - k) = q := by omega
    have bound := Nat.mul_le_mul_right volume (pow_ge_succ (q - k))
    have eq : 2 ^ q * area = 2 ^ (q - k) * volume := by
      calc
        2 ^ q * area = 2 ^ (k + (q - k)) * area := congrArg (fun d => 2 ^ d * area) add.symm
        _ = 2 ^ k * 2 ^ (q - k) * area := by rw [Nat.pow_add]
        _ = 2 ^ (q - k) * (area * 2 ^ k) := by ac_rfl
        _ = _ := by rw [product]
    rw [eq]
    have rearrange : (q + 1) * volume = (q - k + 1) * volume + k * volume := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [rearrange]
    exact Nat.add_le_add_right bound _

theorem cost_lower {n : Nat} (cuts : List (Cut n)) (q : Nat)
    (proper : ∀ c ∈ cuts, Disjoint c.1 c.2)
    (complete : ∀ i j, i ≠ j → ∃ c ∈ cuts, separates c i j) :
    (q + 1) * n ≤ 2 ^ q + cost cuts := by
  let volume := 2 ^ cuts.length
  have combined := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => weighted_inequality q (memberships i cuts) (compatible i cuts).card volume
      (card_times_pow i cuts))
  have lower : n * ((q + 1) * volume) ≤
      2 ^ q * (∑ i : Fin n, (compatible i cuts).card) + cost cuts * volume := by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_memberships_eq_cost cuts proper] using combined
  have bound := Nat.mul_le_mul_left (2 ^ q) (sum_cards_below cuts proper complete)
  have total : ((q + 1) * n) * volume ≤ (2 ^ q + cost cuts) * volume := calc
    _ = n * ((q + 1) * volume) := by ac_rfl
    _ ≤ 2 ^ q * (∑ i : Fin n, (compatible i cuts).card) + cost cuts * volume := lower
    _ ≤ 2 ^ q * volume + cost cuts * volume := Nat.add_le_add_right bound _
    _ = _ := (Nat.add_mul ..).symm
  exact Nat.le_of_mul_le_mul_right total (Nat.two_pow_pos _)

theorem one_hot_lower {n : Nat} (f : DMFormula n) (q : Nat)
    (yes : ∀ i, f.eval (one i) = true)
    (zero : f.eval (fun _ => false) = false)
    (pairs : ∀ i j, i ≠ j → f.eval (two i j) = false) :
    (q + 2) * n ≤ f.leaves + 2 ^ q := by
  let edges : Edges n := Finset.univ.filter fun e => e.1 ≠ e.2
  obtain ⟨cuts, ⟨proper, covers⟩, size⟩ := cover_of_formula f Finset.univ edges
    (fun i _ => yes i) (fun i j h => pairs i j (Finset.mem_filter.mp h).2)
  have all : ∀ i j, i ≠ j → ∃ c ∈ cuts, separates c i j := by
    intro i j ne
    exact covers i j (Finset.mem_univ _) (Finset.mem_univ _) ne
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)
  have upper := cost_lower cuts q proper all
  have pos : Finset.univ ⊆ literals true f := by
    intro i _
    exact required_literal f i true (by simp [one]) (fun j h => by simp [one, h])
      (yes i) zero
  have positive : n ≤ occurrences true Finset.univ f := by
    have h := (Finset.card_le_card pos).trans
      (show (literals true f).card ≤ occurrences true Finset.univ f by
        simpa using card_literals_inter_le true Finset.univ f)
    simpa using h
  have both := count_leaves f
  rw [show q + 2 = (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

end ExactCoverBand.OneHotEntropy

namespace ExactCoverBand.OneHotRestriction

open PEqualNP.MetaComplexity (DMFormula)
open OneHotCuts (one two)
open FormulaRestriction (bandAt)

private def name {n : Nat} (i : Fin (n * 2)) : Fin n :=
  (finProdFinEquiv.symm i).1

private def increasing {n : Nat} (flip : Fin n → Bool) (i : Fin (n * 2)) : Bool :=
  let (block, rail) := finProdFinEquiv.symm i
  if flip block then decide (rail = 0) else decide (rail = 1)

def lift {n : Nat} (flip : Fin n → Bool) (x : Fin n → Bool) (i : Fin (n * 2)) : Bool :=
  if increasing flip i then x (name i) else !x (name i)

def flipFirst {n : Nat} (i : Fin n) : Bool := decide (i.val = 0)

private theorem lift_rail {n : Nat} (flip : Fin n → Bool) (x : Fin n → Bool)
    (i : Fin n) (j : Fin 2) :
    lift flip x (finProdFinEquiv (i, j)) =
      (if (if flip i then decide (j = 0) else decide (j = 1)) then x i else !x i) := by
  simp [lift, increasing, name]

theorem lift_weight {n : Nat} (flip : Fin n → Bool) (x : Fin n → Bool) :
    weight (lift flip x) = n := by
  unfold weight
  let e : (Fin n × Fin 2) ≃ Fin (n * 2) := finProdFinEquiv
  calc
    ∑ i, (lift flip x i).toNat =
        ∑ p : Fin n × Fin 2, (lift flip x (e p)).toNat := (e.sum_comp _).symm
    _ = ∑ i : Fin n, ∑ j : Fin 2, (lift flip x (e (i, j))).toNat := Fintype.sum_prod_type _
    _ = n := by
      have pair (i : Fin n) : ∑ j : Fin 2, (lift flip x (e (i, j))).toNat = 1 := by
        rw [Fin.sum_univ_two]
        change (lift flip x (finProdFinEquiv (i, 0))).toNat +
          (lift flip x (finProdFinEquiv (i, 1))).toNat = 1
        rw [lift_rail, lift_rail]
        cases flip i <;> cases x i <;> decide
      simp [pair]

def restrict {n : Nat} (flip : Fin n → Bool) : DMFormula (n * 2) → DMFormula n
  | .lit i p => .lit (name i) (p == increasing flip i)
  | .and l r => .and (restrict flip l) (restrict flip r)
  | .or l r => .or (restrict flip l) (restrict flip r)

theorem restrict_eval {n : Nat} (flip : Fin n → Bool) (f : DMFormula (n * 2))
    (x : Fin n → Bool) : (restrict flip f).eval x = f.eval (lift flip x) := by
  induction f with
  | lit i p => cases p <;> cases h : increasing flip i <;> simp [DMFormula.eval, restrict, lift, h]
  | and l r ihL ihR | or l r ihL ihR => simp [restrict, DMFormula.eval, ihL, ihR]

theorem restrict_leaves {n : Nat} (flip : Fin n → Bool) (f : DMFormula (n * 2)) :
    (restrict flip f).leaves = f.leaves := by
  induction f with
  | lit _ _ => rfl
  | and l r ihL ihR | or l r ihL ihR => simp [restrict, DMFormula.leaves, ihL, ihR]

def SampleLabels {n : Nat} (flip : Fin n → Bool) (target : (Fin (n * 2) → Bool) → Bool) : Prop :=
  (∀ i, target (lift flip (one i)) = true) ∧
    target (lift flip (fun _ => false)) = false ∧
    ∀ i j, i ≠ j → target (lift flip (two i j)) = false

theorem leaf_bound {n : Nat} (flip : Fin n → Bool)
    (target : (Fin (n * 2) → Bool) → Bool) (q : Nat) (rows : SampleLabels flip target)
    (f : DMFormula (n * 2)) (correct : ∀ x, bandAt n x → f.eval x = target x) :
    (q + 2) * n ≤ f.leaves + 2 ^ q := by
  have test (x : Fin n → Bool) : (restrict flip f).eval x = target (lift flip x) := by
    rw [restrict_eval]
    apply correct
    simp [bandAt, lift_weight]
  have bound := OneHotEntropy.one_hot_lower (restrict flip f) q
    (fun i => (test _).trans (rows.1 i))
    ((test _).trans rows.2.1)
    (fun i j distinct => (test _).trans (rows.2.2 i j distinct))
  simpa only [restrict_leaves] using bound

end ExactCoverBand.OneHotRestriction

namespace ExactCoverBand.ThreeChoice

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)

def target (x : Fin 6 → Bool) : Bool :=
  (x 0 && x 2 && x 4) || (x 1 && x 3 && x 4) || (x 1 && x 2 && x 5)

abbrev inBand (x : Fin 6 → Bool) : Prop := weight x ∈ Finset.Icc 3 5

private theorem labels :
    OneHotRestriction.SampleLabels (n := 3) OneHotRestriction.flipFirst target := by
  unfold OneHotRestriction.SampleLabels
  decide +kernel

theorem needs_eight (φ : DMFormula 6) (correct : ∀ x, inBand x → φ.eval x = target x) :
    8 ≤ φ.leaves := by
  have bound := OneHotRestriction.leaf_bound (n := 3) OneHotRestriction.flipFirst target 2 labels φ correct
  norm_num at bound
  omega

def optimal : Formula 6 :=
  .node .or (.node .and (.node .and (.leaf 0) (.leaf 2)) (.leaf 4))
    (.node .and (.leaf 1) (.node .or (.node .and (.leaf 3) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5))))

theorem optimal_correct : optimal.leaves.length = 8 ∧ ∀ x, optimal.eval x = target x := by
  decide +kernel

end ExactCoverBand.ThreeChoice

namespace ExactCoverBand.ProductCases

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.ClosedFamilies (evaluateChoices)
open ExactCoverBand.FormulaRestriction (factor_leaf_bound reindex reindex_correct reindex_size)

private theorem weight_add {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    weight (Fin.addCases x y) = weight x + weight y := by
  rw [weight, weight, weight, Fin.sum_univ_add]
  simp

private abbrev inBand (x : Fin 6 → Bool) : Prop := weight x ∈ Finset.Icc 3 5

private def fixedAssignment (a : ℕ) : Fin 6 → Bool := fun i => a.testBit i.val

private def fixed : Formula 6 := .node .and (.leaf 0) (.node .and (.leaf 2) (.leaf 4))

private def opposite : Formula 6 :=
  .node .and (.node .or (.node .and (.leaf 0) (.leaf 2)) (.node .and (.leaf 1) (.leaf 3))) (.leaf 4)

private def choice (s : ℕ) (i : Fin 3) : Fin 2 := if s.testBit i.val then 1 else 0

private abbrev valid (masks : List ℕ) (s : Fin 3 → Fin 2) : Prop := ∃ b ∈ masks, choice b = s

private theorem fixed_properties : fixed.leaves.length = 3 ∧ (usedNames (valid [0])).card = 3 ∧
    ∀ x, fixed.eval x = true ↔ (∃ s, valid [0] s ∧ ∀ b, x (finProdFinEquiv (b, s b)) = true) := by
  decide +kernel

private theorem opposite_properties : opposite.leaves.length = 5 ∧ (usedNames (valid [0, 3])).card = 5 ∧
    ∀ x, opposite.eval x = true ↔ (∃ s, valid [0, 3] s ∧ ∀ b, x (finProdFinEquiv (b, s b)) = true) := by
  decide +kernel

private def familyMasks : Fin 3 → List ℕ
  | 0 => [0, 3, 5]
  | 1 => [0, 3, 5, 24, 27, 29]
  | _ => [0, 3, 5, 24, 27, 29, 40, 43, 45]

private def rightFormula : Fin 3 → Formula 6
  | 0 => fixed
  | 1 => opposite
  | _ => ThreeChoice.optimal

private theorem right_bound (i : Fin 3) (φ : DMFormula 6)
    (h : ∀ x, inBand x → φ.eval x = (rightFormula i).eval x) :
    (rightFormula i).leaves.length ≤ φ.leaves := by
  fin_cases i
  · have b := band_leaf_lower_bound (n := 3) (by decide) (valid [0]) φ (by
      intro x hx
      rw [h x hx]
      exact fixed_properties.2.2 x)
    rw [fixed_properties.2.1] at b
    exact b
  · have b := band_leaf_lower_bound (n := 3) (by decide) (valid [0, 3]) φ (by
      intro x hx
      rw [h x hx]
      exact opposite_properties.2.2 x)
    rw [opposite_properties.2.1] at b
    exact b
  · change ThreeChoice.optimal.leaves.length ≤ φ.leaves
    rw [ThreeChoice.optimal_correct.1]
    exact ThreeChoice.needs_eight φ (fun x hx => (h x hx).trans (ThreeChoice.optimal_correct.2 x))

private theorem right_samples (i : Fin 3) :
    (rightFormula i).eval (fixedAssignment 21) = true ∧
    (rightFormula i).eval (fixedAssignment 7) = false := by
  fin_cases i <;> decide +kernel

private def witness (i : Fin 3) : Formula 12 :=
  .node .and (reindex (Fin.castAdd 6) ThreeChoice.optimal) (reindex (Fin.natAdd 6) (rightFormula i))

private def paired (x y : Fin 6 → Bool) : Fin (6 + 6) → Bool := Fin.addCases x y


private theorem witness_correct (i : Fin 3) :
    ∀ x, (witness i).eval x = evaluateChoices (familyMasks i) x := by
  intro x
  fin_cases i <;> exact ClosedFamilies.verify _ _ (by decide +kernel) x


theorem product_cases_optimal (i : Fin 3) (φ : DMFormula 12)
    (h : ∀ x, weight x ∈ Finset.Icc 6 8 → φ.eval x = evaluateChoices (familyMasks i) x) :
    ∃ ψ : Formula 12, ψ.leaves.length ≤ φ.leaves ∧ ∀ x, ψ.eval x = evaluateChoices (familyMasks i) x := by
  let yes := fixedAssignment 21
  let no := fixedAssignment 7
  have hy : weight yes = 3 := by decide +kernel
  have yband : inBand yes := by decide +kernel
  have nband : inBand no := by decide +kernel
  have leftTrue : ThreeChoice.target yes = true := by decide +kernel
  have leftFalse : ThreeChoice.target no = false := by decide +kernel
  have right := right_samples i
  have fitLeft (x : Fin 6 → Bool) (hx : inBand x) : weight (paired x yes) ∈ Finset.Icc 6 8 := by
    rw [show weight (paired x yes) = weight x + weight yes from weight_add x yes, hy, Finset.mem_Icc]
    have := Finset.mem_Icc.mp hx
    omega
  have fitRight (y : Fin 6 → Bool) (hyb : inBand y) : weight (paired yes y) ∈ Finset.Icc 6 8 := by
    rw [show weight (paired yes y) = weight yes + weight y from weight_add yes y, hy, Finset.mem_Icc]
    have := Finset.mem_Icc.mp hyb
    omega
  have formulaAt (x y : Fin 6 → Bool) : (witness i).eval (paired x y) =
      (ThreeChoice.target x && (rightFormula i).eval y) := by
    simp only [witness, Formula.eval, reindex_correct, paired, Fin.addCases_left,
      Fin.addCases_right, ThreeChoice.optimal_correct.2]
  have leftOK (x : Fin 6 → Bool) (hx : inBand x) : φ.eval (paired x yes) = ThreeChoice.target x := by
    rw [h _ (fitLeft x hx), ← witness_correct i, formulaAt, right.1]
    simp
  have rightOK (y : Fin 6 → Bool) (hyb : inBand y) : φ.eval (paired yes y) = (rightFormula i).eval y := by
    rw [h _ (fitRight y hyb), ← witness_correct i, formulaAt, leftTrue]
    simp
  refine ⟨witness i, ?_, witness_correct i⟩
  simp only [witness, Formula.leaves, List.length_append, reindex_size, ThreeChoice.optimal_correct.1]
  exact factor_leaf_bound φ yes yes inBand inBand ThreeChoice.target (rightFormula i).eval
    leftOK rightOK ⟨yes, yband, leftTrue⟩ ⟨no, nband, leftFalse⟩
    ⟨yes, yband, right.1⟩ ⟨no, nband, right.2⟩ 8 (rightFormula i).leaves.length
    ThreeChoice.needs_eight (right_bound i)

end ExactCoverBand.ProductCases

namespace ExactCoverBand.FiveChoice

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.FormulaRoot (names positive_subset_names ProjectionConflict lower_by_projections)

def target (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 2 && x 4 && x 6 && x 8) || (x 1 && x 3 && x 4 && x 6 && x 8) ||
    (x 1 && x 2 && x 5 && x 7 && x 9)

abbrev inBand (x : Fin 10 → Bool) : Prop := weight x ∈ Finset.Icc 5 7

private def select (mask : ℕ) (b : Fin 5) : Fin 2 := if mask.testBit b.val then 1 else 0

private abbrev valid (s : Fin 5 → Fin 2) : Prop :=
  s = select 0 ∨ s = select 3 ∨ s = select 29

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem target_iff : ∀ x : Fin 10 → Bool, target x = true ↔ accepts valid x := by
  unfold accepts
  decide +kernel

private theorem all_used : usedNames valid = Finset.univ := by decide +kernel

private def bits (mask : ℕ) : Fin 10 → Bool := fun i => mask.testBit i.val


private def samples : Bool → List (ℕ × ℕ × ℕ)
  | true =>
      [(339, 343, 347), (348, 349, 350), (342, 343, 350), (345, 347, 349),
       (245, 501, 758), (246, 501, 758), (502, 501, 758), (630, 758, 890),
       (982, 950, 986), (438, 506, 950), (485, 501, 743), (250, 506, 758),
       (663, 471, 695), (791, 695, 855), (870, 885, 998), (629, 758, 885),
       (886, 885, 998), (311, 375, 950), (918, 855, 950), (359, 375, 935),
       (502, 375, 950), (407, 471, 695), (711, 471, 743), (839, 743, 855)]
  | false =>
      [(343, 87, 279), (679, 167, 551), (343, 87, 327), (343, 279, 339),
       (679, 167, 647), (679, 551, 675), (343, 87, 342), (347, 283, 339),
       (679, 167, 677), (347, 91, 345), (343, 279, 327), (343, 279, 342),
       (347, 91, 339), (679, 551, 647)]

private abbrev correctSamples (dir : Bool) (triple : ℕ × ℕ × ℕ) : Prop :=
  inBand (bits triple.1) ∧ target (bits triple.1) = !dir ∧
    inBand (bits triple.2.1) ∧ target (bits triple.2.1) = dir ∧
    inBand (bits triple.2.2) ∧ target (bits triple.2.2) = dir

private theorem samples_checked (dir : Bool) : (samples dir).Forall (correctSamples dir) := by
  cases dir <;> decide +kernel

private def conflictBit (dir : Bool) (a b : Finset (Fin 10)) : Bool :=
  (samples dir).any fun (z, x, y) =>
    decide ((∀ i ∈ a, bits x i = bits z i) ∧ (∀ i ∈ b, bits y i = bits z i) ∨
      (∀ i ∈ a, bits y i = bits z i) ∧ (∀ i ∈ b, bits x i = bits z i))

private theorem conflictBit_sound {dir : Bool} {a b : Finset (Fin 10)}
    (yes : conflictBit dir a b = true) : ProjectionConflict inBand target dir a b := by
  obtain ⟨⟨z, x, y⟩, mem, found⟩ := List.any_eq_true.mp yes
  obtain ⟨zb, zval, xb, xval, yb, yval⟩ := List.forall_iff_forall_mem.mp (samples_checked dir) _ mem
  rcases of_decide_eq_true found with ⟨left, right⟩ | ⟨left, right⟩
  · exact ⟨bits z, zb, zval, ⟨bits x, xb, xval, left⟩, ⟨bits y, yb, yval, right⟩⟩
  · exact ⟨bits z, zb, zval, ⟨bits y, yb, yval, left⟩, ⟨bits x, xb, xval, right⟩⟩

private def otherSupport (a : Finset (Fin 10)) : Option (Fin 10) → Finset (Fin 10)
  | none => aᶜ
  | some j => insert j aᶜ

private def coveredRoot (dir : Bool) (a : Finset (Fin 10)) (overlap : Option (Fin 10)) : Bool :=
  let b := otherSupport a overlap
  if a = ∅ ∨ b = ∅ then true
  else decide ((a.card = 1 ∧ b = Finset.univ) ∨ (a = Finset.univ ∧ b.card = 1) ∨
    conflictBit dir a b = true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem coveredRoot_checked (dir : Bool) (overlap : Option (Fin 10)) :
    ∀ a : Finset (Fin 10), coveredRoot dir a overlap = true := by
  cases dir <;> cases overlap with
  | none => decide +kernel
  | some i => fin_cases i <;> decide +kernel

private theorem root_cert (dir : Bool) (a b : Finset (Fin 10))
    (ha : a.Nonempty) (hb : b.Nonempty) (cover : a ∪ b = Finset.univ)
    (cap : a.card + b.card ≤ 10 + 1) :
    (a.card = 1 ∧ b = Finset.univ) ∨ (a = Finset.univ ∧ b.card = 1) ∨
      ProjectionConflict inBand target dir a b := by
  have counting := Finset.card_union_add_card_inter a b
  rw [cover, Finset.card_univ, Fintype.card_fin] at counting
  have sop : (a ∩ b).card ≤ 1 := by omega
  have bParts : aᶜ ∪ (a ∩ b) = b := by
    ext j
    by_cases h : j ∈ a
    · simp [h]
    · have hmem : j ∈ a ∪ b := cover ▸ Finset.mem_univ j
      have hb := (Finset.mem_union.mp hmem).resolve_left h
      simp [h, hb]
  have shape : ∃ o : Option (Fin 10), b = otherSupport a o := by
    rcases Finset.eq_empty_or_nonempty (a ∩ b) with empty | ⟨j, hj⟩
    · exact ⟨none, by simpa [otherSupport, empty] using bParts.symm⟩
    · have unique : a ∩ b = {j} := by
        ext x
        exact ⟨fun hm => Finset.mem_singleton.mpr (Finset.card_le_one.mp sop x hm j hj),
          fun hm => Finset.mem_singleton.mp hm ▸ hj⟩
      exact ⟨some j, by simpa [otherSupport, unique, Finset.union_comm] using bParts.symm⟩
  obtain ⟨o, rfl⟩ := shape
  have tested := coveredRoot_checked dir o a
  have nonempty : ¬(a = ∅ ∨ otherSupport a o = ∅) := not_or.mpr ⟨ha.ne_empty, hb.ne_empty⟩
  unfold coveredRoot at tested
  rw [ite_eq_right nonempty] at tested
  exact (of_decide_eq_true tested).imp id (Or.imp id conflictBit_sound)

private theorem literal_cert : ∀ (i : Fin 10) (pol dir : Bool),
    ∃ x : Fin 10 → Bool, inBand x ∧ target x = dir ∧ (DMFormula.lit i pol).eval x = !dir := by
  decide +kernel

theorem needs_twelve (φ : DMFormula 10) (correct : ∀ x, inBand x → φ.eval x = target x) :
    12 ≤ φ.leaves := by
  have used := usedNames_subset_positiveNames (n := 5) (by decide) valid φ (by
    intro x hx
    rw [correct x hx, target_iff x])
  have full : names φ = Finset.univ := by
    rw [all_used] at used
    exact Finset.Subset.antisymm (Finset.subset_univ _) (used.trans (positive_subset_names φ))
  exact lower_by_projections (by decide) inBand target root_cert literal_cert φ full correct

def optimal : Formula 10 :=
  .node .or
    (.node .and (.node .or (.node .and (.leaf 0) (.leaf 2)) (.node .and (.leaf 1) (.leaf 3)))
      (.node .and (.leaf 4) (.node .and (.leaf 6) (.leaf 8))))
    (.node .and (.leaf 1) (.node .and (.leaf 2) (.node .and (.leaf 5) (.node .and (.leaf 7) (.leaf 9)))))

theorem optimal_correct : optimal.leaves.length = 12 ∧ ∀ x, optimal.eval x = target x := by
  decide +kernel

end ExactCoverBand.FiveChoice

namespace ExactCoverBand.FiveChoiceProduct

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.ClosedFamilies (evaluateChoices)
open ExactCoverBand.FormulaRestriction (factor_leaf_bound reindex reindex_correct reindex_size)

private def witness : Formula 12 := .node .and (reindex (Fin.castAdd 2) FiveChoice.optimal) (.leaf 10)

private def paired (x : Fin 10 → Bool) (y : Fin 2 → Bool) : Fin (10 + 2) → Bool := Fin.addCases x y

private theorem paired_weight (x : Fin 10 → Bool) (y : Fin 2 → Bool) :
    weight (paired x y) = weight x + weight y := by
  rw [weight, weight, weight, Fin.sum_univ_add]
  simp only [paired, Fin.addCases_left, Fin.addCases_right]

private theorem paired_eval (x : Fin 10 → Bool) (y : Fin 2 → Bool) :
    witness.eval (paired x y) = (FiveChoice.target x && y 0) := by
  have right : (10 : Fin 12) = Fin.natAdd 10 (0 : Fin 2) := rfl
  simp only [witness, Formula.eval, reindex_correct, paired, Fin.addCases_left,
    right, Fin.addCases_right, FiveChoice.optimal_correct.2]


private theorem witness_correct : ∀ x, witness.eval x = evaluateChoices [0, 3, 29] x :=
  ClosedFamilies.verify _ _ (by decide +kernel)

private abbrev rightBand (y : Fin 2 → Bool) : Prop := weight y ∈ Finset.Icc 1 3

private def inputBits {n : ℕ} (mask : ℕ) : Fin n → Bool := fun i => mask.testBit i.val

private theorem leaf_positive {n : ℕ} (φ : DMFormula n) : 1 ≤ φ.leaves := by
  induction φ with
  | lit i p => rfl
  | and l r il ir | or l r il ir => simp only [DMFormula.leaves]; omega


theorem case_optimal (φ : DMFormula 12)
    (h : ∀ x, weight x ∈ Finset.Icc 6 8 → φ.eval x = evaluateChoices [0, 3, 29] x) :
    ∃ ψ : Formula 12, ψ.leaves.length ≤ φ.leaves ∧ ∀ x, ψ.eval x = evaluateChoices [0, 3, 29] x := by
  let x₀ := inputBits (n := 10) 341
  let x₁ := inputBits (n := 10) 31
  let y₀ := inputBits (n := 2) 1
  let y₁ := inputBits (n := 2) 2
  have weights : weight x₀ = 5 ∧ weight y₀ = 1 := by decide +kernel
  have xgood : FiveChoice.inBand x₀ ∧ FiveChoice.target x₀ = true := by decide +kernel
  have xbad : FiveChoice.inBand x₁ ∧ FiveChoice.target x₁ = false := by decide +kernel
  have ygood : rightBand y₀ ∧ y₀ 0 = true := by decide +kernel
  have ybad : rightBand y₁ ∧ y₁ 0 = false := by decide +kernel
  have leftCorrect (x : Fin 10 → Bool) (domain : FiveChoice.inBand x) :
      φ.eval (paired x y₀) = FiveChoice.target x := by
    have fit : weight (paired x y₀) ∈ Finset.Icc 6 8 := by
      rw [paired_weight, weights.2, Finset.mem_Icc]
      have := Finset.mem_Icc.mp domain
      omega
    rw [h _ fit, ← witness_correct, paired_eval, ygood.2]
    simp
  have rightCorrect (y : Fin 2 → Bool) (domain : rightBand y) : φ.eval (paired x₀ y) = y 0 := by
    have fit : weight (paired x₀ y) ∈ Finset.Icc 6 8 := by
      rw [paired_weight, weights.1, Finset.mem_Icc]
      have := Finset.mem_Icc.mp domain
      omega
    rw [h _ fit, ← witness_correct, paired_eval, xgood.2]
    simp
  refine ⟨witness, ?_, witness_correct⟩
  simp only [witness, Formula.leaves, List.length_append, reindex_size, FiveChoice.optimal_correct.1,
    List.length_cons, List.length_nil]
  exact factor_leaf_bound φ x₀ y₀ FiveChoice.inBand rightBand FiveChoice.target (fun y => y 0)
    leftCorrect rightCorrect ⟨x₀, xgood⟩ ⟨x₁, xbad⟩ ⟨y₀, ygood⟩ ⟨y₁, ybad⟩ 12 1
    FiveChoice.needs_twelve (fun formula _ => leaf_positive formula)

end ExactCoverBand.FiveChoiceProduct

namespace ExactCoverBand.FourChoice

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)

def target (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 2 && x 4 && x 6) || (x 1 && x 3 && x 4 && x 6) ||
    (x 1 && x 2 && x 5 && x 6) || (x 1 && x 2 && x 4 && x 7)

abbrev inBand (x : Fin 8 → Bool) : Prop := weight x ∈ Finset.Icc 4 6

private theorem labels :
    OneHotRestriction.SampleLabels (n := 4) OneHotRestriction.flipFirst target := by
  unfold OneHotRestriction.SampleLabels
  decide +kernel

theorem needs_twelve (φ : DMFormula 8) (correct : ∀ x, inBand x → φ.eval x = target x) :
    12 ≤ φ.leaves := by
  have bound := OneHotRestriction.leaf_bound (n := 4) OneHotRestriction.flipFirst target 2 labels φ correct
  norm_num at bound
  omega

def optimal : Formula 8 :=
  .node .or
    (.node .and (.node .or (.node .and (.leaf 0) (.leaf 2)) (.node .and (.leaf 1) (.leaf 3)))
      (.node .and (.leaf 4) (.leaf 6)))
    (.node .and (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 5) (.leaf 6)))
      (.node .and (.leaf 1) (.leaf 2)))

theorem optimal_correct : optimal.leaves.length = 12 ∧ ∀ x, optimal.eval x = target x := by
  decide +kernel

end ExactCoverBand.FourChoice

namespace ExactCoverBand.FourChoiceProduct

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.ClosedFamilies (evaluateChoices)
open ExactCoverBand.FormulaRestriction (bandAt band_product_lower productFormula product_eval product_size)

private def choices : Bool → List ℕ
  | false => [0, 3, 5, 9]
  | true => [0, 3, 5, 9, 48, 51, 53, 57]

private def rightFormula : Bool → Formula 4
  | false => .node .and (.leaf 0) (.leaf 2)
  | true => .node .or (.node .and (.leaf 0) (.leaf 2)) (.node .and (.leaf 1) (.leaf 3))

private def select (mask : ℕ) (b : Fin 2) : Fin 2 := if mask.testBit b.val then 1 else 0

private abbrev valid (b : Bool) (s : Fin 2 → Fin 2) : Prop :=
  s = select 0 ∨ (b = true ∧ s = select 3)

private theorem right_exact (b : Bool) :
    (rightFormula b).leaves.length = (usedNames (valid b)).card ∧
    ∀ x : Fin 4 → Bool, (rightFormula b).eval x = true ↔
      ∃ s, valid b s ∧ ∀ i, x (finProdFinEquiv (i, s i)) = true := by
  cases b <;> decide +kernel

private theorem right_lower (b : Bool) (φ : DMFormula 4)
    (correct : ∀ x, bandAt 2 x → φ.eval x = (rightFormula b).eval x) :
    (rightFormula b).leaves.length ≤ φ.leaves := by
  rw [(right_exact b).1]
  exact band_leaf_lower_bound (by decide : 1 < 2) (valid b) φ (fun x hx => by
    rw [correct x hx]
    exact (right_exact b).2 x)

private def defaultRow {n : ℕ} (mask : ℕ) : Fin n → Bool := fun i => mask.testBit i.val

private theorem right_yes (b : Bool) : (rightFormula b).eval (defaultRow 5) = true := by
  cases b <;> decide +kernel

private theorem right_no (b : Bool) : (rightFormula b).eval (defaultRow 3) = false := by
  cases b <;> decide +kernel

private def witness (b : Bool) : Formula 12 := productFormula FourChoice.optimal (rightFormula b)


private theorem witness_correct (b : Bool) : ∀ x, (witness b).eval x = evaluateChoices (choices b) x := by
  intro x
  cases b <;> exact ClosedFamilies.verify _ _ (by decide +kernel) x

theorem cases_optimal (b : Bool) (φ : DMFormula 12)
    (h : ∀ x, bandAt 6 x → φ.eval x = evaluateChoices (choices b) x) :
    ∃ ψ : Formula 12, ψ.leaves.length ≤ φ.leaves ∧ ∀ x, ψ.eval x = evaluateChoices (choices b) x := by
  refine ⟨witness b, ?_, witness_correct b⟩
  rw [witness, product_size, FourChoice.optimal_correct.1]
  apply band_product_lower (p := 4) (q := 2) φ FourChoice.target (rightFormula b).eval
    _ (defaultRow 85) (defaultRow 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (right_yes b) ⟨defaultRow 15, by decide +kernel⟩
    ⟨defaultRow 3, by decide +kernel, right_no b⟩ _ _ FourChoice.needs_twelve (right_lower b)
  intro x y legal
  rw [h _ legal, ← witness_correct b]
  simp only [witness, product_eval, FourChoice.optimal_correct.2]

end ExactCoverBand.FourChoiceProduct

namespace ExactCoverBand.VerifiedCoverFamilies

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.CoverTransport (HasMonotoneReplacement choicesPermutation cover_family_transfer)
open ExactCoverBand.FormulaRestriction (bandAt)
open ClosedFamilies (isChoice evaluateChoices evaluateChoices_iff)

def verifiedFamilies : List (List Nat) :=
  ClosedFamilies.representatives.map Prod.fst ++
    [[0, 3, 5], [0, 3, 5, 24, 27, 29], [0, 3, 5, 24, 27, 29, 40, 43, 45],
     [0, 3, 29], [0, 3, 5, 9], [0, 3, 5, 9, 48, 51, 53, 57]]

theorem verified_count : verifiedFamilies.length = 13 ∧ verifiedFamilies.Nodup := by
  decide +kernel

private theorem from_evaluation (masks : List Nat)
    (bound : ∀ φ : DMFormula 12, (∀ x, bandAt 6 x → φ.eval x = evaluateChoices masks x) →
      ∃ ψ : Formula 12, ψ.leaves.length ≤ φ.leaves ∧ ∀ x, ψ.eval x = evaluateChoices masks x) :
    HasMonotoneReplacement 6 (accepts (isChoice masks)) := by
  intro φ correct
  have evaluated (x : Fin 12 → Bool) (hx : bandAt 6 x) : φ.eval x = evaluateChoices masks x := by
    have agree := (correct x hx).trans (evaluateChoices_iff masks x).symm
    cases p : φ.eval x <;> cases q : evaluateChoices masks x <;> simp_all
  obtain ⟨ψ, size, eval⟩ := bound φ evaluated
  exact ⟨ψ, size, fun x _ => (by rw [eval x, evaluateChoices_iff])⟩

theorem verified_replacement {masks : List Nat} (member : masks ∈ verifiedFamilies) :
    HasMonotoneReplacement 6 (accepts (isChoice masks)) := by
  rw [verifiedFamilies, List.mem_append] at member
  rcases member with core | product
  · obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp core
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem entryMember
    intro φ correct
    obtain ⟨size, agrees⟩ := ClosedFamilies.representatives_optimal ⟨i, hi⟩ φ correct
    exact ⟨_, size, fun x _ => agrees x⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at product
    rcases product with rfl | rfl | rfl | rfl | rfl | rfl
    · exact from_evaluation _ (ProductCases.product_cases_optimal 0)
    · exact from_evaluation _ (ProductCases.product_cases_optimal 1)
    · exact from_evaluation _ (ProductCases.product_cases_optimal 2)
    · exact from_evaluation _ FiveChoiceProduct.case_optimal
    · exact from_evaluation _ (FourChoiceProduct.cases_optimal false)
    · exact from_evaluation _ (FourChoiceProduct.cases_optimal true)


theorem verified_cover_replacement (blocks : Fin 6 → Finset (Fin 18)) (masks : List Nat)
    (member : masks ∈ verifiedFamilies) (p : Fin 6 ≃ Fin 6) (s : Fin 6 → Fin 2 ≃ Fin 2)
    (family : ∀ u, isChoice masks u ↔
      UniformExactCover.Exact blocks (UniformExactCover.selectedBy (choicesPermutation p s u))) :
    HasMonotoneReplacement 6 (UniformExactCover.accepts blocks) :=
  cover_family_transfer p s (isChoice masks)
    (fun u => UniformExactCover.Exact blocks (UniformExactCover.selectedBy u)) family
    (verified_replacement member)

end ExactCoverBand.VerifiedCoverFamilies

namespace ExactCoverBand.AssignmentReduction

open UniformExactCover (Exact selectedBy)
open CoverTransport (HasMonotoneReplacement cover_family_transfer)
open OverlapCatalogue (catalogue)
open ClosedFamilies (isChoice)

def pendingFamilies : List (List Nat) :=
  [[0, 15, 51], [0, 3, 5, 57], [0, 3, 29, 45], [0, 3, 5, 9, 17],
   [0, 3, 12, 15, 53], [0, 3, 5, 9, 17, 33]]

private theorem catalogue_split :
    ∀ i : Fin catalogue.length,
      let masks := catalogue[i.val].map Fin.val
      masks ∈ VerifiedCoverFamilies.verifiedFamilies ∨ masks ∈ pendingFamilies := by
  decide +kernel

theorem replacement_of_pending
    (pending : ∀ masks ∈ pendingFamilies,
      HasMonotoneReplacement 6 (ExactCoverBand.accepts (isChoice masks)))
    (blocks : Fin 6 → Finset (Fin 18)) (uniform : ∀ i, (blocks i).card = 3)
    {reference : Finset (Fin 6)} (existsCover : Exact blocks reference) :
    HasMonotoneReplacement 6 (UniformExactCover.accepts blocks) := by
  obtain ⟨masks, member, p, flip, family⟩ :=
    OverlapCatalogueData.complete blocks (by decide) uniform existsCover
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
  rcases catalogue_split ⟨i, hi⟩ with verified | remaining
  · exact VerifiedCoverFamilies.verified_cover_replacement blocks _ verified p flip family
  · exact cover_family_transfer p flip (isChoice _) (Exact blocks ∘ selectedBy) family
      (pending _ remaining)

theorem posted_statement_of_pending
    (pending : ∀ masks ∈ pendingFamilies,
      HasMonotoneReplacement 6 (ExactCoverBand.accepts (isChoice masks))) :
    ¬ (∃ (T : Fin 6 → Finset (Fin 18)) (φ : PEqualNP.MetaComplexity.DMFormula (6 * 2)),
      (∀ b : Fin 6, (T b).card = 3) ∧
      (∃ s : Fin 6 → Fin 2, (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
        ∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
      (∀ x : Fin (6 * 2) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 6 8 →
        (φ.eval x = true ↔ ∃ s : Fin 6 → Fin 2,
          (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
          (∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
          ∀ b : Fin 6, x (finProdFinEquiv (b, s b)) = true)) ∧
      ∀ ψ : PEqualNP.ReadOnceFormula.Formula (6 * 2),
        (∀ x : Fin (6 * 2) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 6 8 →
          (ψ.eval x = true ↔ ∃ s : Fin 6 → Fin 2,
            (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
            (∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
            ∀ b : Fin 6, x (finProdFinEquiv (b, s b)) = true)) →
        φ.leaves < ψ.leaves.length) := by
  rintro ⟨T, φ, uniform, ⟨s, exact⟩, computes, strict⟩
  have replacement := replacement_of_pending pending T uniform
    ((UniformExactCover.exact_selectedBy_iff T s).mpr exact)
  obtain ⟨ψ, size, computesψ⟩ := replacement φ (by
    intro x hx
    simpa only [UniformExactCover.accepts, UniformExactCover.exact_selectedBy_iff, and_assoc]
      using computes x (by simpa [FormulaRestriction.bandAt, weight] using hx))
  have smaller := strict ψ (by
    intro x hx
    simpa only [UniformExactCover.accepts, UniformExactCover.exact_selectedBy_iff, and_assoc]
      using computesψ x (by simpa [FormulaRestriction.bandAt, weight] using hx))
  exact (Nat.not_lt_of_ge size) smaller

end ExactCoverBand.AssignmentReduction

namespace ExactCoverBand.RemainingCoverWitnesses

open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.ClosedFamilies (evaluateChoices)

private def input (a : Fin 12) : Formula 12 := .leaf a
private def conj (a b : Formula 12) : Formula 12 := .node .and a b
private def disj (a b : Formula 12) : Formula 12 := .node .or a b
private def pair (a b : Fin 12) : Formula 12 := conj (input a) (input b)

private def firstPair : Formula 12 := disj (pair 0 2) (pair 1 3)

def fourA : Formula 12 :=
  disj
    (conj (pair 6 8) (conj (input 10)
      (disj (conj (pair 0 2) (input 4))
        (conj (input 1) (disj (pair 3 4) (pair 2 5))))))
    (conj (pair 1 2) (conj (pair 4 7) (pair 9 11)))

def fourB : Formula 12 :=
  disj
    (conj (conj (pair 4 6) (pair 8 10)) firstPair)
    (conj (conj (pair 1 2) (pair 5 7)) (disj (pair 9 10) (pair 8 11)))

def fiveA : Formula 12 :=
  conj (input 10)
    (disj (conj (conj (pair 4 6) (input 8)) firstPair)
      (conj (pair 1 2)
        (disj (conj (pair 5 6) (input 8))
          (conj (input 4) (disj (pair 7 8) (pair 6 9)))) ))

def fiveB : Formula 12 :=
  disj
    (conj (pair 8 10) (conj firstPair (disj (pair 4 6) (pair 5 7))))
    (conj (pair 1 2) (conj (pair 5 6) (pair 9 11)))

def six : Formula 12 :=
  disj
    (conj (conj (pair 4 6) (pair 8 10)) firstPair)
    (conj (pair 1 2)
      (disj (conj (pair 8 10) (disj (pair 5 6) (pair 4 7)))
        (conj (pair 4 6) (disj (pair 9 10) (pair 8 11)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem fourA_correct : fourA.leaves.length = 17 ∧
    ∀ x, fourA.eval x = evaluateChoices [0, 3, 5, 57] x :=
  ⟨by decide +kernel, ClosedFamilies.verify fourA [0, 3, 5, 57] (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem fourB_correct : fourB.leaves.length = 16 ∧
    ∀ x, fourB.eval x = evaluateChoices [0, 3, 29, 45] x :=
  ⟨by decide +kernel, ClosedFamilies.verify fourB [0, 3, 29, 45] (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem fiveA_correct : fiveA.leaves.length = 18 ∧
    ∀ x, fiveA.eval x = evaluateChoices [0, 3, 5, 9, 17] x :=
  ⟨by decide +kernel, ClosedFamilies.verify fiveA [0, 3, 5, 9, 17] (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem fiveB_correct : fiveB.leaves.length = 16 ∧
    ∀ x, fiveB.eval x = evaluateChoices [0, 3, 12, 15, 53] x :=
  ⟨by decide +kernel, ClosedFamilies.verify fiveB [0, 3, 12, 15, 53] (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem six_correct : six.leaves.length = 22 ∧
    ∀ x, six.eval x = evaluateChoices [0, 3, 5, 9, 17, 33] x :=
  ⟨by decide +kernel, ClosedFamilies.verify six [0, 3, 5, 9, 17, 33] (by decide +kernel)⟩

end ExactCoverBand.RemainingCoverWitnesses

namespace ExactCoverBand.FiveStarProduct

open PEqualNP.MetaComplexity (DMFormula)
open ClosedFamilies (evaluateChoices evaluateChoices_iff)
open CoverTransport (HasMonotoneReplacement)
open ProjectionCache (wordRow)
open FormulaRestriction (bandAt band_product_lower)
open OneHotRestriction (SampleLabels flipFirst leaf_bound)

def masks : List Nat := [0, 3, 5, 9, 17]

private def selection (m : Nat) (i : Fin 5) : Fin 2 := if m.testBit i.val then 1 else 0

private def target (x : Fin 10 → Bool) : Bool :=
  masks.any fun m => (List.finRange 5).all fun i => x (finProdFinEquiv (i, selection m i))

private theorem labels : SampleLabels (n := 5) flipFirst target := by
  unfold SampleLabels
  decide +kernel

private def paired (x : Fin 10 → Bool) (y : Fin 2 → Bool) : Fin (10 + 2) → Bool :=
  Fin.addCases x y

private theorem any_factor (l : List Nat) (a b : Nat → Bool) (fixed : Bool)
    (same : ∀ m ∈ l, a m = (b m && fixed)) :
    l.any a = (l.any b && fixed) := by
  induction l with
  | nil => simp
  | cons m rest ih =>
    rw [List.any_cons, List.any_cons, same m (List.mem_cons_self),
      ih (fun i hi => same i (List.mem_cons_of_mem _ hi))]
    exact (Bool.and_or_distrib_right ..).symm

private theorem product_correct (x : Fin 10 → Bool) (y : Fin 2 → Bool) :
    evaluateChoices masks (paired x y) = (target x && y 0) := by
  apply any_factor
  intro m hm
  have last : ClosedFamilies.selection m (5 : Fin 6) = 0 := by
    simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have list : List.finRange 6 = (List.finRange 5).map (Fin.castAdd 1) ++ [5] := by
    decide +kernel
  rw [list, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true, last]
  have final : finProdFinEquiv ((5 : Fin 6), (0 : Fin 2)) = Fin.natAdd 10 (0 : Fin 2) := rfl
  rw [final, paired, Fin.addCases_right]
  apply congrArg (fun t : Bool => t && y 0)
  apply List.all_congr rfl
  intro i
  have index (i : Fin 5) (r : Fin 2) :
      finProdFinEquiv (Fin.castAdd 1 i, r) = Fin.castAdd 2 (finProdFinEquiv (i, r)) := by
    revert i r
    decide +kernel
  simp only [Function.comp_apply, ClosedFamilies.selection, selection,
    Fin.val_castAdd, index, paired, Fin.addCases_left]

private theorem has_leaf {n : Nat} (φ : DMFormula n) : 1 ≤ φ.leaves := by
  induction φ with
  | lit _ _ => exact Nat.le_refl 1
  | and a b ha hb | or a b ha hb => simp only [DMFormula.leaves]; omega

theorem replacement :
    HasMonotoneReplacement 6 (accepts (ClosedFamilies.isChoice masks)) := by
  intro φ correct
  have computes (x : Fin 12 → Bool) (legal : bandAt 6 x) :
      φ.eval x = evaluateChoices masks x := by
    apply Bool.eq_iff_iff.mpr
    exact (correct x legal).trans (evaluateChoices_iff masks x).symm
  have factorBound (ψ : DMFormula 10)
      (ok : ∀ x, bandAt 5 x → ψ.eval x = target x) : 17 ≤ ψ.leaves := by
    have bound := leaf_bound (n := 5) flipFirst target 3 labels ψ ok
    norm_num at bound
    omega
  refine ⟨RemainingCoverWitnesses.fiveA, ?_, ?_⟩
  · rw [RemainingCoverWitnesses.fiveA_correct.1]
    apply band_product_lower (m := 10) (n := 2) (p := 5) (q := 1) φ target
      (fun y : Fin 2 → Bool => y 0)
      _ (wordRow 10 341) (wordRow 2 1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      ⟨wordRow 10 31, by decide +kernel⟩ ⟨wordRow 2 2, by decide +kernel⟩ 17 1 factorBound
      (fun ψ _ => has_leaf ψ)
    intro x y admissible
    exact (computes _ admissible).trans (product_correct x y)
  · intro x _
    rw [RemainingCoverWitnesses.fiveA_correct.2 x, evaluateChoices_iff]
    rfl

end ExactCoverBand.FiveStarProduct

namespace ExactCoverBand.RectangleLower

open PEqualNP.MetaComplexity (DMFormula)
open ProjectionCache (encode encode_bit)

abbrev Mask (n : Nat) := Fin (2 ^ n)
abbrev Rows (n m : Nat) := Fin m → Fin n → Bool
abbrev Costs (a b : Nat) := Mask a → Mask b → Nat

def bit {n : Nat} (s : Mask n) (i : Fin n) : Bool := s.val.testBit i.val

def part {n : Nat} (s : Mask n) (choose : Fin n → Bool) : Mask n :=
  ⟨encode Finset.univ (fun i => bit s i && choose i) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem bit_part {n : Nat} (s : Mask n) (choose : Fin n → Bool) (i : Fin n) :
    bit (part s choose) i = (bit s i && choose i) := by
  simp [bit, part, encode_bit, i.isLt]

def remaining {n : Nat} (s t : Mask n) : Mask n :=
  ⟨(s.val ^^^ t.val) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem bit_remaining {n : Nat} (s t : Mask n) (i : Fin n) :
    bit (remaining s t) i = (bit s i ^^ bit t i) := by
  simp [bit, remaining, i.isLt]

theorem part_subset {n : Nat} (s : Mask n) (choose : Fin n → Bool) :
    (part s choose).val &&& s.val = (part s choose).val := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases within : j < n
  · let i : Fin n := ⟨j, within⟩
    change ((bit (part s choose) i && bit s i) = bit (part s choose) i)
    rw [bit_part]
    cases bit s i <;> cases choose i <;> decide
  · have hi : n ≤ j := by omega
    have below : (part s choose).val < 2 ^ j :=
      (part s choose).isLt.trans_le (Nat.pow_le_pow_right (by decide) hi)
    simp [Nat.testBit_lt_two_pow below]

def weighted {n : Nat} (weight : Fin n → Nat) : DMFormula n → Nat
  | .lit i _ => weight i
  | .and l r | .or l r => weighted weight l + weighted weight r

def fits {n m : Nat} (rows : Rows n m) (mask : Mask m)
    (f : DMFormula n) (value : Bool) : Bool :=
  (List.finRange m).all fun i => !bit mask i || (f.eval (rows i) == value)

theorem fits_iff {n m : Nat} {rows : Rows n m} {mask : Mask m}
    {f : DMFormula n} {value : Bool} :
    fits rows mask f value = true ↔ ∀ i, bit mask i = true → f.eval (rows i) = value := by
  simp only [fits, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h i active
    simpa [active] using h i
  · intro h i
    cases active : bit mask i
    · simp
    · exact Or.inr (h i active)

private def subwords : Nat → Nat → List Nat
  | 0, _ => [0]
  | n + 1, mask =>
    let lower := subwords n mask
    if mask.testBit n then lower ++ lower.map (· ||| 2 ^ n) else lower

private theorem split_word {n w : Nat} (bound : w < 2 ^ (n + 1)) :
    (w % 2 ^ n) ||| (if w.testBit n then 2 ^ n else 0) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases below : i < n
  · by_cases bit : w.testBit n = true <;>
      simp [Nat.testBit_mod_two_pow, below, Nat.ne_of_gt below, bit]
  by_cases eq : i = n
  · subst i
    cases bit : w.testBit n <;> simp [Nat.testBit_mod_two_pow, bit]
  have high : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases bit : w.testBit n = true <;>
    simp [Nat.testBit_mod_two_pow, below, Ne.symm eq, bit,
      Nat.testBit_lt_two_pow (bound.trans_le high)]

private theorem subwords_iff {n mask w : Nat} : w ∈ subwords n mask ↔ w < 2 ^ n ∧ w &&& mask = w := by
  induction n generalizing w with
  | zero =>
    simp [subwords]
    intro eq
    subst w
    simp
  | succ n ih =>
    have widen : 2 ^ n < 2 ^ (n + 1) := by simp [Nat.pow_succ]
    have lift : ∀ v, v < 2 ^ n → v &&& mask = v → mask.testBit n = true →
        v ||| 2 ^ n < 2 ^ (n + 1) ∧ (v ||| 2 ^ n) &&& mask = v ||| 2 ^ n := by
      intro v hlt heq hm
      refine ⟨Nat.or_lt_two_pow (hlt.trans widen) widen, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun q : Nat => q.testBit i) heq
      simp only [Nat.testBit_and] at hb
      by_cases same : i = n
      · subst i
        simp [hm]
      · simp [Ne.symm same, hb]
    constructor
    · intro mem
      by_cases hm : mask.testBit n = true
      · simp only [subwords, hm, ite_true, List.mem_append, List.mem_map, ih] at mem
        rcases mem with ⟨lt, eq⟩ | ⟨v, ⟨lt, eq⟩, rfl⟩
        · exact ⟨lt.trans widen, eq⟩
        · exact lift v lt eq hm
      · have good : w ∈ subwords n mask := by simpa [subwords, hm] using mem
        exact ⟨(ih.mp good).1.trans widen, (ih.mp good).2⟩
    · rintro ⟨hbound, heq⟩
      let low := w % 2 ^ n
      have good : low ∈ subwords n mask := by
        apply ih.mpr
        refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
        apply Nat.eq_of_testBit_eq
        intro i
        have hb := congrArg (fun q : Nat => q.testBit i) heq
        simp only [Nat.testBit_and] at hb
        simp only [low, Nat.testBit_and, Nat.testBit_mod_two_pow]
        simpa [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm] using
          congrArg (fun bit => bit && decide (i < n)) hb
      have unroll := split_word hbound
      by_cases bit : w.testBit n = true
      · have hm := congrArg (fun q : Nat => q.testBit n) heq
        simp [bit] at hm
        have rep : low ||| 2 ^ n = w := by simpa [low, bit] using unroll
        simp only [subwords, hm, ite_true, List.mem_append, List.mem_map]
        exact Or.inr ⟨low, good, rep⟩
      · have rep : low = w := by simpa [low, bit] using unroll
        rw [← rep]
        simp only [subwords]
        split
        · exact List.mem_append_left _ good
        · exact good

private theorem mem_subwords {n mask w : Nat} (lt : w < 2 ^ n) (eq : w &&& mask = w) :
    w ∈ subwords n mask := subwords_iff.mpr ⟨lt, eq⟩

private def bounded (n v : Nat) : Mask n :=
  ⟨v % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def check {n m k : Nat} (weight : Fin n → Nat) (yes : Rows n m) (no : Rows n k)
    (cost : Costs m k) (a : Mask m) (b : Mask k) : Bool :=
  ((List.finRange n).all fun i => [false, true].all fun p =>
    !(fits yes a (.lit i p) true && fits no b (.lit i p) false) || decide (cost a b ≤ weight i)) &&
  ((subwords m a.val).all fun v =>
    let s := bounded m v
    decide (cost a b ≤ cost s b + cost (remaining a s) b)) &&
  ((subwords k b.val).all fun v =>
    let s := bounded k v
    decide (cost a b ≤ cost a s + cost a (remaining b s)))

theorem sound {n m k : Nat} (weight : Fin n → Nat) (yes : Rows n m) (no : Rows n k)
    (cost : Costs m k) (checked : ∀ a b, check weight yes no cost a b = true)
    (f : DMFormula n) (a : Mask m) (b : Mask k)
    (accepts : ∀ i, bit a i = true → f.eval (yes i) = true)
    (rejects : ∀ j, bit b j = true → f.eval (no j) = false) :
    cost a b ≤ weighted weight f := by
  have bounded_val {d : Nat} (s : Mask d) : bounded d s.val = s := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt s.isLt
  have clauses (a b) := checked a b
  simp only [check, Bool.and_eq_true] at clauses
  induction f generalizing a b with
  | lit i p =>
    have h := List.all_eq_true.mp (clauses a b).1.1 i (List.mem_finRange i)
    have chosen := List.all_eq_true.mp h p (by cases p <;> decide)
    simpa [weighted, fits_iff.mpr accepts, fits_iff.mpr rejects] using chosen
  | and l r ihL ihR =>
    let choose (i : Fin k) := !(l.eval (no i))
    let s := part b choose
    have split := List.all_eq_true.mp (clauses a b).2 s.val (mem_subwords s.isLt (part_subset b choose))
    have budget : cost a b ≤ cost a s + cost a (remaining b s) := by
      simpa [bounded_val] using split
    have leftRows (i : Fin m) (h : bit a i = true) : l.eval (yes i) = true :=
      (Bool.and_eq_true .. ▸ accepts i h).1
    have rightRows (i : Fin m) (h : bit a i = true) : r.eval (yes i) = true :=
      (Bool.and_eq_true .. ▸ accepts i h).2
    have leftNeg (j : Fin k) (h : bit s j = true) : l.eval (no j) = false := by
      simp [s, bit_part, choose] at h
      exact h.2
    have rightNeg (j : Fin k) (h : bit (remaining b s) j = true) : r.eval (no j) = false := by
      cases bBit : bit b j
      · simp [bit_remaining, s, bit_part, bBit] at h
      · have lTrue : l.eval (no j) = true := by
          simpa [bit_remaining, s, bit_part, bBit, choose] using h
        simpa [DMFormula.eval, lTrue] using rejects j bBit
    exact budget.trans (Nat.add_le_add (ihL a s leftRows leftNeg) (ihR a _ rightRows rightNeg))
  | or l r ihL ihR =>
    let choose (i : Fin m) := l.eval (yes i)
    let s := part a choose
    have split := List.all_eq_true.mp (clauses a b).1.2 s.val (mem_subwords s.isLt (part_subset a choose))
    have budget : cost a b ≤ cost s b + cost (remaining a s) b := by
      simpa [bounded_val] using split
    have leftRows (i : Fin m) (h : bit s i = true) : l.eval (yes i) = true := by
      simp [s, bit_part, choose] at h
      exact h.2
    have rightRows (i : Fin m) (h : bit (remaining a s) i = true) : r.eval (yes i) = true := by
      cases aBit : bit a i
      · simp [bit_remaining, s, bit_part, aBit] at h
      · have lFalse : l.eval (yes i) = false := by
          simpa [bit_remaining, s, bit_part, aBit, choose] using h
        simpa [DMFormula.eval, lFalse] using accepts i aBit
    have leftNeg (i : Fin k) (h : bit b i = true) : l.eval (no i) = false := by
      have x := rejects i h
      simp only [DMFormula.eval, Bool.or_eq_false_iff] at x
      exact x.1
    have rightNeg (i : Fin k) (h : bit b i = true) : r.eval (no i) = false := by
      have x := rejects i h
      simp only [DMFormula.eval, Bool.or_eq_false_iff] at x
      exact x.2
    exact budget.trans (Nat.add_le_add (ihL s b leftRows leftNeg) (ihR _ b rightRows rightNeg))

end ExactCoverBand.RectangleLower

namespace ExactCoverBand.WeightedRestriction

open PEqualNP.MetaComplexity (DMFormula)
open FormulaRestriction (join logic applyOp evalResult eval_join)
open RectangleLower (weighted)
open OneHotCuts (occurrences card_literals_inter_le)

abbrev Mapping (n m : Nat) := Fin n → Sum Bool (Fin m × Bool)

def splice {n m : Nat} (map : Mapping n m) (x : Fin m → Bool) (i : Fin n) : Bool :=
  match map i with
  | .inl b => b
  | .inr (j, p) => if p then x j else !(x j)

def charge {n m : Nat} (map : Mapping n m) (w : Fin m → Nat) (i : Fin n) : Nat :=
  match map i with
  | .inl _ => 0
  | .inr (j, _) => w j

def onSet {n : Nat} (s : Finset (Fin n)) (i : Fin n) : Nat := if i ∈ s then 1 else 0

theorem weighted_add {n : Nat} (a b : Fin n → Nat) (f : DMFormula n) :
    weighted (fun i => a i + b i) f = weighted a f + weighted b f := by
  induction f with
  | lit => rfl
  | and l r il ir | or l r il ir =>
    simp only [weighted, il, ir]
    omega

theorem weighted_unit {n : Nat} (f : DMFormula n) : weighted (fun _ => 1) f = f.leaves := by
  induction f <;> simp_all [weighted, DMFormula.leaves]

private theorem onSet_eq {n : Nat} (s : Finset (Fin n)) (f : DMFormula n) :
    weighted (onSet s) f = occurrences true s f + occurrences false s f := by
  induction f with
  | lit i p => cases p <;> simp [weighted, onSet, occurrences]
  | and l r il ir | or l r il ir =>
    simp only [weighted, occurrences, il, ir]
    omega

private theorem positive_eq {n : Nat} (f : DMFormula n) :
    LiteralSupport.literals true f = positiveNames f := by
  induction f with
  | lit i p => cases p <;> simp [LiteralSupport.literals, positiveNames]
  | and l r il ir | or l r il ir => simp [LiteralSupport.literals, positiveNames, il, ir]

theorem weight_of_required_names {n : Nat} (s : Finset (Fin n)) (f : DMFormula n)
    (required : s ⊆ positiveNames f) : s.card ≤ weighted (onSet s) f := by
  have size := card_literals_inter_le true s f
  rw [positive_eq, Finset.inter_eq_right.mpr required] at size
  rw [onSet_eq]
  omega

private def resultCost {m : Nat} (w : Fin m → Nat) : Sum Bool (DMFormula m) → Nat
  | .inl _ => 0
  | .inr f => weighted w f

private theorem cost_join {m : Nat} (w : Fin m → Nat) (op : Bool)
    (l r : Sum Bool (DMFormula m)) :
    resultCost w (join op l r) ≤ resultCost w l + resultCost w r := by
  rcases l with a | l <;> rcases r with b | r
  · simp [join, resultCost]
  · cases op <;> cases a <;> simp [join, resultCost]
  · cases op <;> cases b <;> simp [join, resultCost]
  · cases op <;> simp [join, resultCost, applyOp, weighted]

private def restrict {n m : Nat} (map : Mapping n m) : DMFormula n → Sum Bool (DMFormula m)
  | .lit i p => match map i with
    | .inl b => .inl (if p then b else !b)
    | .inr (j, q) => .inr (.lit j (p == q))
  | .and l r => join true (restrict map l) (restrict map r)
  | .or l r => join false (restrict map l) (restrict map r)

private theorem restrict_eval {n m : Nat} (map : Mapping n m) (f : DMFormula n)
    (x : Fin m → Bool) : evalResult x (restrict map f) = f.eval (splice map x) := by
  induction f with
  | lit i p =>
    rcases h : map i with b | ⟨j, q⟩
    · simp [restrict, splice, evalResult, DMFormula.eval, h]
    · cases p <;> cases q <;> simp [restrict, splice, evalResult, DMFormula.eval, h]
  | and l r il ir | or l r il ir => simp [restrict, eval_join, il, ir, logic, DMFormula.eval]

private theorem restrict_cost {n m : Nat} (map : Mapping n m) (w : Fin m → Nat)
    (f : DMFormula n) : resultCost w (restrict map f) ≤ weighted (charge map w) f := by
  induction f with
  | lit i p => rcases h : map i with b | ⟨j, q⟩ <;> simp [restrict, charge, resultCost, weighted, h]
  | and l r il ir | or l r il ir =>
    exact (cost_join _ _ _ _).trans (Nat.add_le_add il ir)

theorem reduce {n m : Nat} (map : Mapping n m) (w : Fin m → Nat) (f : DMFormula n)
    (yes no : Fin m → Bool) (accepts : f.eval (splice map yes) = true)
    (rejects : f.eval (splice map no) = false) :
    ∃ g : DMFormula m, weighted w g ≤ weighted (charge map w) f ∧
      ∀ x, g.eval x = f.eval (splice map x) := by
  cases h : restrict map f with
  | inl b =>
    have bt : b = true := by simpa [h, evalResult, accepts] using restrict_eval map f yes
    have bf : b = false := by simpa [h, evalResult, rejects] using restrict_eval map f no
    exact Bool.noConfusion (bf.symm.trans bt)
  | inr g =>
    exact ⟨g, by simpa [h, resultCost] using restrict_cost map w f,
      fun x => by simpa [h, evalResult] using restrict_eval map f x⟩

end ExactCoverBand.WeightedRestriction

namespace ExactCoverBand.WeightedStar

open PEqualNP.MetaComplexity (DMFormula)
open RectangleLower (Mask Rows weighted bit check sound)
open ProjectionCache (wordRow)

def positive : Rows 4 4 := fun i => wordRow 4 (![1, 2, 4, 8] i)
def negative : Rows 4 7 := fun i => wordRow 4 (![0, 3, 5, 6, 9, 10, 12] i)
def weights : Fin 4 → Nat := ![1, 1, 1, 2]

private def packed : Mask 4 → Nat :=
  ![0x0, 0x54434333544343323222221132222211544343335443433232212211322122115443433354434332322221113222211154434333544343323221211132212110, 0x54435443433343325443544343334332322232222211221132213221221122115443544343334332544354434333433232223222211121113221322121112110, 0x75537553755364427553755375536442755375537553644253315331533143217553755375536442755375537553644275537553755364425331533153314220, 0x54544343434333325454434343433332545443434343333254544343434333323232222222221111323221212222111132322222212111113232212121211110, 0x75755353756453427575535375645342757553537564534275755353756453427575535375645342535331315343312175755353756453425353313153423120, 0x75757564535353427575756453535342757575645353534275757564535353427575756453535342757575645353534253535343313131215353534231313120, 0xa785857485747452a785857485747452a785857485747452a785857485747452a785857485747452a785857485747452a7858574857474528563635263525230, 0x53535353535353534242424242424242424242424242424232313231323132314242424242424242323231313232313132323232313131312221212121212120, 0x85858585858585855252525252525252857485748574857452415241524152418585747485857474525241415252414185747464857474635241413152414130, 0x85858585858585858574857485748574525252525252525252415241524152418585858574747474857485747464746352525252414141415241524141314130, 0xb795b795b795b795958495849584958495849584958495847351735173517351b795b795b795a684958495849584847395849584958484737351735173516240, 0x85858585858585858585747485857474858585857474747485857474747464635252525252525252525241415252414152525252414141415252414141413130, 0xb7b79595b7b795959595848495958484b7b79595b7a6958495958484958484739595848495958484737351517373515195958484958484737373515173625140, 0xb7b7b7b795959595b7b7b7a695959584959595958484848495959584848484739595959584848484959595848484847373737373515151517373736251515140, 0xfad8d8c7d8c7c7a5c7c7c7b6a5a5a594c7c7a5a5c7b6a594c7a5a594a594a583c7a5c7a5c7a5b694c7a5a594a5a59483c7a5a5a5a5949483a583837283727250]

private def cost (a : Mask 4) (b : Mask 7) : Nat :=
  ((packed a) >>> (4 * b.val)) &&& 15

private def rowCheck (a : Mask 4) : Bool :=
  (List.finRange (2 ^ 7)).all fun b => check weights positive negative cost a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row0 : rowCheck 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row1 : rowCheck 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row2 : rowCheck 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row3 : rowCheck 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row4 : rowCheck 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row5 : rowCheck 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row6 : rowCheck 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row7 : rowCheck 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row8 : rowCheck 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row9 : rowCheck 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row10 : rowCheck 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row11 : rowCheck 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row12 : rowCheck 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row13 : rowCheck 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row14 : rowCheck 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row15 : rowCheck 15 = true := by decide +kernel

private theorem checked (a : Mask 4) (b : Mask 7) :
    check weights positive negative cost a b = true := by
  have good : ∀ a : Mask 4, rowCheck a = true := by
    intro x
    fin_cases x
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
  exact List.all_eq_true.mp (good a) b (List.mem_finRange b)

theorem lower (f : DMFormula 4)
    (yes : ∀ i, f.eval (positive i) = true)
    (no : ∀ j, f.eval (negative j) = false) : 15 ≤ weighted weights f := by
  have result := sound weights positive negative cost checked f (15 : Mask 4)
    (127 : Mask 7) (fun i _ => yes i) (fun j _ => no j)
  have root : cost (15 : Mask 4) (127 : Mask 7) = 15 := by decide +kernel
  rwa [root] at result

end ExactCoverBand.WeightedStar

namespace ExactCoverBand.DoubleSwitch

open PEqualNP.MetaComplexity (DMFormula)
open RectangleLower (Mask Rows weighted bit check sound)
open ProjectionCache (wordRow)

def positive : Rows 4 5 := fun i => wordRow 4 (![0, 3, 5, 12, 15] i)
def negative : Rows 4 6 := fun i => wordRow 4 (![1, 4, 7, 11, 13, 14] i)
def weights : Fin 4 → Nat := ![1, 1, 1, 1]

private def packed : Mask 5 → Nat :=
  ![0x0, 0x2222222121212121222122212121212122112211211121112211221121112110, 0x3232222121212121323222212121212132322221212111113232222121211110, 0x4242423131313131424242313131313142424231313131214242423131313120, 0x4332322143323221322122213221212143323221433232213221221132212110, 0x6442533164425331533143315331423164425331644253315331432153314220, 0x6453423164534231645342315342313164534231645342316453423153423120, 0x7463634174636341746363416352524174636341746363417463634163525230, 0x3322332233223322222122212221222122112211221122112211221111111110, 0x4422442244224422432143214321432133113311331133113311331132113210, 0x6554554354435443545344424342434254434432433233225443443232322220, 0x6554654354435443645364425342534254435432433243225443543242324220, 0x6543654365436543432143214321432165435432654354324321331143213210, 0x7643764376437643643164316431643176436532764365326431542164315320, 0x8664755386647553755364426442534286646442866464427553543264424220, 0x8664865386648653856385527452745286647542866475428563754274526330, 0x4444333333332222333322222222212133332222222211112222221111111110, 0x6666555454544343555444434343424255444433433332224433442232223220, 0x6666444444442222656543434343212155553333333311115454333232321110, 0x7676655454544343757564535353424265655443434332226464544242423220, 0x6666444465654343444422224343212166554433655443324433221143322110, 0x8776655486756453655444436453424287656543866464426543442264424220, 0x9797646476764343767643436464313197866453766543327665433264533120, 0xa7a78574868664538686645374745252a7968563867564428675644274635230, 0x6666665555555544444444333333333244444433333333222222221111111110, 0x7766775566556644655465435443544255445533443344224433442232223220, 0x8888776666665544767665545454434266665544444433225454443232322220, 0x8888886666666644868686646464644266666644444444226464644242424220, 0x9977776698767665664444336543433277666644766565434433331143323210, 0xaa778866a9768765875465438653644288667744876576436543552264425320, 0xcaa89786a98776659876655486645342a8978664877665437665543264534220, 0xcaa8a886a9878765a886866496747452a8979764877676438675754274636330]

private def cost (a : Mask 5) (b : Mask 6) : Nat :=
  ((packed a) >>> (4 * b.val)) &&& 15

private def rowCheck (a : Mask 5) : Bool :=
  (List.finRange (2 ^ 6)).all fun b => check weights positive negative cost a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row0 : rowCheck 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row1 : rowCheck 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row2 : rowCheck 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row3 : rowCheck 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row4 : rowCheck 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row5 : rowCheck 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row6 : rowCheck 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row7 : rowCheck 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row8 : rowCheck 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row9 : rowCheck 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row10 : rowCheck 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row11 : rowCheck 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row12 : rowCheck 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row13 : rowCheck 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row14 : rowCheck 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row15 : rowCheck 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row16 : rowCheck 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row17 : rowCheck 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row18 : rowCheck 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row19 : rowCheck 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row20 : rowCheck 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row21 : rowCheck 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row22 : rowCheck 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row23 : rowCheck 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row24 : rowCheck 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row25 : rowCheck 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row26 : rowCheck 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row27 : rowCheck 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row28 : rowCheck 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row29 : rowCheck 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row30 : rowCheck 30 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row31 : rowCheck 31 = true := by decide +kernel

private theorem checked (a : Mask 5) (b : Mask 6) :
    check weights positive negative cost a b = true := by
  have good : ∀ a : Mask 5, rowCheck a = true := by
    intro x
    fin_cases x
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
  exact List.all_eq_true.mp (good a) b (List.mem_finRange b)

theorem lower (f : DMFormula 4)
    (yes : ∀ i, f.eval (positive i) = true)
    (no : ∀ j, f.eval (negative j) = false) : 12 ≤ weighted weights f := by
  have result := sound weights positive negative cost checked f (31 : Mask 5)
    (63 : Mask 6) (fun i _ => yes i) (fun j _ => no j)
  have root : cost (31 : Mask 5) (63 : Mask 6) = 12 := by decide +kernel
  rwa [root] at result

end ExactCoverBand.DoubleSwitch

namespace ExactCoverBand.PairedChoice

open PEqualNP.MetaComplexity (DMFormula)
open RectangleLower (Mask Rows weighted bit check sound)
open ProjectionCache (wordRow)

def positive : Rows 4 3 := fun i => wordRow 4 (![1, 2, 12] i)
def negative : Rows 4 10 := fun i => wordRow 4 (![0, 3, 4, 5, 6, 8, 9, 10, 13, 14] i)
def weights : Fin 4 → Nat := ![1, 1, 1, 1]

private def packed : Mask 3 → Nat :=
  ![0x0, 0x4332433233223222433243323322322143324332332232224332433233223221332233223322322233223322332232213222322232223222322232223222322143324332332232224332433233223221433243323322322243324332332232213322332233223222332233223322322132213221322132213221322132213221433243323322322243324332332232214332433233223222433243323322322133223322221122113322332222112211322232222211211132223222221121114332433233223222433243323322322143324332332232224332433233223221332233222211221133223322221122113221322122112111322132212211211143324332332232224332433233223221433243323322322243324332332232213322332233223222332233223322322132223222322232223222322232223221433243323322322243324332332232214332433233223222433243323322322133223322332232223322332233223221322132213221322132213221322132214332433233223222433243323322322143324332332232224332433233223221332233222211221133223322221122113222322222112111322232222211211143324332332232224332433233223221433243323322322243324332332232213322332222112211332233222211221132213221221121113221322122112110, 0x4332433243324332332232223322322143324332433243323322322233223221433243324332433233223222332232214332433243324332332232223322322133223322332233223322322233223221322232223222322232223222322232213322332233223322332232223322322132213221322132213221322132213221433243324332433233223222332232214332433243324332332232223322322143324332433243323322322233223221433243324332433233223222332232213322332233223322332232223322322132223222322232223222322232223221332233223322332233223222332232213221322132213221322132213221322143324332433243323322322233223221433243324332433233223222332232214332433243324332332232223322322143324332433243323322322233223221332233223322332222112211221122113222322232223222221121112211211133223322332233222211221122112211322132213221322122112111221121114332433243324332332232223322322143324332433243323322322233223221433243324332433233223222332232214332433243324332332232223322322133223322332233222211221122112211322232223222322222112111221121113322332233223322221122112211221132213221322132212211211122112110, 0x6442644264426442644264425432533164426442644264426442644254325331644264426442644264426442543253316442644264426442644264425432533164426442644264426442644254325331644264426442644264426442543253315432543254325432543254325432533153315331533153315331533153315331644264426442644264426442543253316442644264426442644264425432533164426442644264426442644254325331644264426442644264426442543253316442644264426442644264425432533164426442644264426442644254325331543254325432543254325432543253315331533153315331533153315331533164426442644264426442644254325331644264426442644264426442543253316442644264426442644264425432533164426442644264426442644254325331644264426442644264426442543253316442644264426442644264425432533154325432543254325432543254325331533153315331533153315331533153316442644264426442644264425432533164426442644264426442644254325331644264426442644264426442543253316442644264426442644264425432533164426442644264426442644254325331644264426442644264426442543253315432543254325432543254324422432153315331533153315331533143214220, 0x4444333344443333444433334444333333333232333332323333323233333232444433334444333344443333444433333333323233333232333332323333323244443333444433334444333344443333333332323333323233333232333332324444333344443333444433334444333333333232333332323333323233333232333333333333222233333333333322223333323233332222333332323333222233333333333322223333333333332222222222222222212122222222222221213333333333332222333333333333222233333232333322223333323233332222333333333333222233333333333322222222222222222121222222222222212133333333333333333333222233332222333332323333323233332222333322223333333333333333333322223333222233333232333332323333222233332222333333333333333333332222333322222222222222222222222221212222212133333333333333333333222233332222222222222222222222222121222221212222222222222222222222222222111122222222222222222222222222221111222222222222222222222222222211112222222222222121222222222222111122222222222222222222222222221111222222222222222222222121222211112222222222222222222222222222111111111111111111111111111111111110, 0x7676656566665454767665656666545465656464555553536565646455555353666655556666545466665555666654545454535354545353545453535454535376766565666654547676656566665454656564645555535365656464555553536666555566665454666655556666545454545353545453535454535354545353656565655555434365656565555543436565646455554343656564645555434355555555444433335555555544443333434343433333313143434343333331316565656555554343656565655555434365656464555543436565646455554343555555554444333355555555444433334343434333333131434343433333313176656565665554547665655466555443656564645555535365656454555553436655555566555454665555446655544354545353545453535454534354545343766565656655545476656554665554436554645455445343655464535544534266555555665554546655554466555443544353435443534354435342544353426554655455444343655465545544433265546454554443436554645455444332554455444433333355445544443333224343434333333131434343433333312165546554554443436554655455444332655464545544434365546453554443325544554444333333554455444433332243324332332231214332433233223120, 0x7676656576766565666654546666545465656464656564645555535355555353767665657676656566665454666654546565646465656464555553535555535366665555666655556666545466665454545453535454535354545353545453536666555566665555666654546666545454545353545453535454535354545353766565657665655466555454665554436565646465656454555553535555534376656565766565546655545466555443655464546554645355445343554453426655555566555544665554546655544354545353545453435454535354545343665555556655554466555454665554435443534354435342544353435443534265656565656565655555434355554343656564646565646455554343555543436565656565656565555543435555434365656464656564645555434355554343555555555555555544443333444433334343434343434343333331313333313155555555555555554444333344443333434343434343434333333131333331316554655465546554554443435544433265546454655464545544434355444332655465546554655455444343554443326554645465546453554443435544433255445544554455444433333344333322434343434343434333333131333331215544554455445544443333334433332243324332433243323322312133223120, 0xa886977598868675988686759876866497759674977586749775867487658563988697759886867598868675987686648675867486758674867585748665856398869775988686759886867598768664867586748675857486758674866585639876876598768665987686659876866486648563866485638664856386648563977597758775756497758675876575539775967487757564977586748765755387758775877575648775867577656553756475647564746375647564655463529775977587757564977586758765755386758674867575648675867486657553876587657765655487658665776565537553755365536352755375536553635297759775977586758775756487657553977596749775867487757564876575539775977597758675877575648765755386758674867586748675756486657553877587758775867587757564776565537564756475647564756474636554635287658765876586657765655477656553755375537553755365536352655363528664866486647564866475647654644286648664866475648664756476546442866486648664756486647564765464427564756475647463756475646554634286648664866475648664756476546442756475647564756475647463655463427654765476546554765465546644543264426442644263426442634254325230]

private def cost (a : Mask 3) (b : Mask 10) : Nat :=
  ((packed a) >>> (4 * b.val)) &&& 15

private def rowCheck (a : Mask 3) : Bool :=
  (List.finRange (2 ^ 10)).all fun b => check weights positive negative cost a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row0 : rowCheck 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row1 : rowCheck 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row2 : rowCheck 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row3 : rowCheck 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row4 : rowCheck 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row5 : rowCheck 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row6 : rowCheck 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row7 : rowCheck 7 = true := by decide +kernel

private theorem checked (a : Mask 3) (b : Mask 10) :
    check weights positive negative cost a b = true := by
  have good : ∀ a : Mask 3, rowCheck a = true := by
    intro x
    fin_cases x
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
  exact List.all_eq_true.mp (good a) b (List.mem_finRange b)

theorem lower (f : DMFormula 4)
    (yes : ∀ i, f.eval (positive i) = true)
    (no : ∀ j, f.eval (negative j) = false) : 10 ≤ weighted weights f := by
  have result := sound weights positive negative cost checked f (7 : Mask 3)
    (1023 : Mask 10) (fun i _ => yes i) (fun j _ => no j)
  have root : cost (7 : Mask 3) (1023 : Mask 10) = 10 := by decide +kernel
  rwa [root] at result

end ExactCoverBand.PairedChoice

namespace ExactCoverBand.ThreeCoverWitness

open PEqualNP.ReadOnceFormula (Formula)
open ExactCoverBand.ClosedFamilies (evaluateChoices)

private def pair (a b : Fin 12) : Formula 12 := .node .and (.leaf a) (.leaf b)


def witness : Formula 12 :=
  .node .or
    (.node .and (pair 0 2) (.node .and (pair 4 6) (pair 8 10)))
    (.node .and (pair 1 3)
      (.node .or (.node .and (pair 5 7) (pair 8 10))
        (.node .and (pair 4 6) (pair 9 11))))


theorem witness_correct : witness.leaves.length = 16 ∧
    ∀ x, witness.eval x = evaluateChoices [0, 15, 51] x :=
  ⟨by decide +kernel, ClosedFamilies.verify witness [0, 15, 51] (by decide +kernel)⟩

end ExactCoverBand.ThreeCoverWitness

namespace ExactCoverBand.FrozenFamilies

open PEqualNP.MetaComplexity (DMFormula)
open PEqualNP.ReadOnceFormula (Formula)
open ClosedFamilies (evaluateChoices evaluateChoices_iff isChoice)
open CoverTransport (HasMonotoneReplacement)
open FormulaRestriction (bandAt)
open OneHotCuts (one two)
open RectangleLower (weighted)
open WeightedRestriction (Mapping splice charge onSet weighted_add weighted_unit
  weight_of_required_names reduce)

private def makeMap (positions : Fin 6 → Option (Fin 4)) (flip : Fin 6 → Bool) : Mapping 12 4 :=
  fun i =>
    let (block, rail) := (finProdFinEquiv : Fin 6 × Fin 2 ≃ Fin 12).symm i
    match positions block with
    | none => .inl true
    | some j => .inr (j, if flip block then decide (rail = 0) else decide (rail = 1))

private def mapA (keep : Fin 3) : Mapping 12 4 :=
  makeMap (fun b => if h : b.val < 3 then some ⟨b.val, by omega⟩
    else if b.val = 3 + keep.val then some 3 else none) (· == 0)

private def mapB : Mapping 12 4 :=
  makeMap ![some 0, some 1, none, none, some 2, some 3] (· == 0)

private def mapC : Mapping 12 4 :=
  makeMap ![some 0, some 1, some 2, some 3, none, none] (fun _ => false)

private def masksA : List Nat := [0, 3, 5, 57]
private def masksB : List Nat := [0, 3, 29, 45]
private def masksC : List Nat := [0, 3, 12, 15, 53]

private abbrev Correct (masks : List Nat) (f : DMFormula 12) :=
  ∀ x, bandAt 6 x → f.eval x = evaluateChoices masks x

private def unit : Fin 4 → Nat := fun _ => 1
private def rails0 : Finset (Fin 12) := {6, 7}
private def rails1 : Finset (Fin 12) := {8, 9}
private def rails2 : Finset (Fin 12) := {10, 11}

private theorem legalA : ∀ k x, bandAt 6 (splice (mapA k) x) := by decide +kernel
private theorem legalB : ∀ x, bandAt 6 (splice mapB x) := by decide +kernel
private theorem legalC : ∀ x, bandAt 6 (splice mapC x) := by decide +kernel

private def StarLabels (masks : List Nat) (map : Mapping 12 4) : Prop :=
  (∀ i, evaluateChoices masks (splice map (one i)) = true) ∧
  evaluateChoices masks (splice map (fun _ => false)) = false ∧
  (∀ i j, i ≠ j → evaluateChoices masks (splice map (two i j)) = false)

private theorem labelsA (k : Fin 3) : StarLabels masksA (mapA k) := by
  unfold StarLabels
  fin_cases k <;> decide +kernel

private theorem labelsB : StarLabels masksB mapB := by
  unfold StarLabels
  decide +kernel

private theorem star_bound (masks : List Nat) (f : DMFormula 12) (map : Mapping 12 4)
    (correct : Correct masks f) (legal : ∀ x, bandAt 6 (splice map x))
    (labels : StarLabels masks map) : 12 ≤ weighted (charge map unit) f := by
  have values (x : Fin 4 → Bool) := correct (splice map x) (legal x)
  obtain ⟨g, budget, eval⟩ := reduce map unit f (one 0) (fun _ => false)
    ((values _).trans (labels.1 0)) ((values _).trans labels.2.1)
  have goal := OneHotEntropy.one_hot_lower g 2
    (fun i => (eval _).trans ((values _).trans (labels.1 i)))
    ((eval _).trans ((values _).trans labels.2.1))
    (fun i j ne => (eval _).trans ((values _).trans (labels.2.2 i j ne)))
  rw [show weighted unit g = g.leaves from weighted_unit g] at budget
  norm_num at goal
  omega

private theorem accounting (f : DMFormula 12) (keep drop : Fin 12 → Nat)
    (partition : ∀ i, keep i + drop i = 1) : weighted keep f + weighted drop f = f.leaves := by
  rw [← weighted_add, show (fun i => keep i + drop i) = (fun _ => 1) from funext partition]
  exact weighted_unit f

private theorem all_positive (masks : List Nat)
    (used : usedNames (isChoice masks) = Finset.univ)
    (f : DMFormula 12) (correct : Correct masks f) : Finset.univ ⊆ positiveNames f := by
  rw [← used]
  apply usedNames_subset_positiveNames (n := 6) (by decide)
  intro x legal
  rw [correct x legal, evaluateChoices_iff]

private theorem lowerA (f : DMFormula 12) (correct : Correct masksA f) : 17 ≤ f.leaves := by
  have pos := all_positive masksA (by decide +kernel) f correct
  let a := weighted (onSet rails0) f
  let b := weighted (onSet rails1) f
  let c := weighted (onSet rails2) f
  have ra : 2 ≤ a := weight_of_required_names rails0 f ((Finset.subset_univ _).trans pos)
  have rb : 2 ≤ b := weight_of_required_names rails1 f ((Finset.subset_univ _).trans pos)
  have rc : 2 ≤ c := weight_of_required_names rails2 f ((Finset.subset_univ _).trans pos)
  have ordinary (k : Fin 3) := star_bound masksA f (mapA k) correct (legalA k) (labelsA k)
  have bill0 := accounting f (charge (mapA 0) unit)
    (fun i => onSet rails1 i + onSet rails2 i) (by decide +kernel)
  have bill1 := accounting f (charge (mapA 1) unit)
    (fun i => onSet rails0 i + onSet rails2 i) (by decide +kernel)
  rw [weighted_add] at bill0 bill1
  change weighted (charge (mapA 0) unit) f + (b + c) = f.leaves at bill0
  change weighted (charge (mapA 1) unit) f + (a + c) = f.leaves at bill1
  by_contra! small
  have base : weighted (charge (mapA 0) unit) f ≤ 12 := by omega
  have capA : a ≤ 2 := by have := ordinary 1; omega
  have accepts (i : Fin 4) : f.eval (splice (mapA 0) (WeightedStar.positive i)) = true := by
    rw [correct _ (legalA 0 _)]
    revert i
    decide +kernel
  have rejects (j : Fin 7) : f.eval (splice (mapA 0) (WeightedStar.negative j)) = false := by
    rw [correct _ (legalA 0 _)]
    revert j
    decide +kernel
  obtain ⟨g, budget, eval⟩ := reduce (mapA 0) WeightedStar.weights f
    (WeightedStar.positive 0) (WeightedStar.negative 0) (accepts 0) (rejects 0)
  have exactWeight : charge (mapA 0) WeightedStar.weights =
      (fun i => charge (mapA 0) unit i + onSet rails0 i) := funext (by decide +kernel)
  rw [exactWeight, weighted_add] at budget
  change weighted WeightedStar.weights g ≤ weighted (charge (mapA 0) unit) f + a at budget
  have limit := WeightedStar.lower g (fun i => (eval _).trans (accepts i))
    (fun j => (eval _).trans (rejects j))
  omega

private theorem lowerB (f : DMFormula 12) (correct : Correct masksB f) : 16 ≤ f.leaves := by
  let removed : Finset (Fin 12) := {4, 5, 6, 7}
  have pos := all_positive masksB (by decide +kernel) f correct
  have missing : 4 ≤ weighted (onSet removed) f :=
    weight_of_required_names removed f ((Finset.subset_univ _).trans pos)
  have retained := star_bound masksB f mapB correct legalB labelsB
  have bill := accounting f (charge mapB unit) (onSet removed) (by decide +kernel)
  omega

private theorem lowerC (f : DMFormula 12) (correct : Correct masksC f) : 16 ≤ f.leaves := by
  let removed : Finset (Fin 12) := {8, 9, 10, 11}
  have pos := all_positive masksC (by decide +kernel) f correct
  have missing : 4 ≤ weighted (onSet removed) f :=
    weight_of_required_names removed f ((Finset.subset_univ _).trans pos)
  have accepts (i : Fin 5) : f.eval (splice mapC (DoubleSwitch.positive i)) = true := by
    rw [correct _ (legalC _)]
    revert i
    decide +kernel
  have rejects (j : Fin 6) : f.eval (splice mapC (DoubleSwitch.negative j)) = false := by
    rw [correct _ (legalC _)]
    revert j
    decide +kernel
  obtain ⟨g, budget, eval⟩ := reduce mapC DoubleSwitch.weights f
    (DoubleSwitch.positive 0) (DoubleSwitch.negative 0) (accepts 0) (rejects 0)
  have retained := DoubleSwitch.lower g (fun i => (eval _).trans (accepts i))
    (fun j => (eval _).trans (rejects j))
  have bill := accounting f (charge mapC DoubleSwitch.weights) (onSet removed) (by decide +kernel)
  omega

private def group (i : Fin 6) : Nat := i.val / 2

private def pairedMap (i j : Fin 6) : Mapping 12 4 :=
  makeMap (fun k =>
    if k = i ∨ k = j then none
    else if group k = group i then some 0
    else if group k = group j then some 1
    else if k.val % 2 = 0 then some 2 else some 3)
    (fun k => group k == 0)

private def pairedMasks : List Nat := [0, 15, 51]

private def blockNames (i : Fin 6) : Finset (Fin 12) :=
  Finset.univ.image fun r : Fin 2 => finProdFinEquiv (i, r)

private theorem block_card (i : Fin 6) : (blockNames i).card = 2 := by
  rw [blockNames, Finset.card_image_of_injective]
  · decide +kernel
  · exact fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2

private theorem paired_positive : ∀ i j : Fin 6, group i ≠ group j →
    ∀ r : Fin 3, let x := splice (pairedMap i j) (PairedChoice.positive r)
      bandAt 6 x ∧ evaluateChoices pairedMasks x = true := by
  decide +kernel

private theorem paired_negative : ∀ i j : Fin 6, group i ≠ group j →
    ∀ r : Fin 10, let x := splice (pairedMap i j) (PairedChoice.negative r)
      bandAt 6 x ∧ evaluateChoices pairedMasks x = false := by
  decide +kernel

private theorem paired_accounting : ∀ i j : Fin 6, group i ≠ group j →
    ∀ k, charge (pairedMap i j) PairedChoice.weights k +
      (onSet (blockNames i) k + onSet (blockNames j) k) = 1 := by
  decide +kernel

private def count (f : DMFormula 12) (i : Fin 6) : Nat := weighted (onSet (blockNames i)) f

private theorem paired_bound (f : DMFormula 12) (correct : Correct pairedMasks f)
    (i j : Fin 6) (cross : group i ≠ group j) : 10 + (count f i + count f j) ≤ f.leaves := by
  let map := pairedMap i j
  have yes (r) : f.eval (splice map (PairedChoice.positive r)) = true :=
    (correct _ (paired_positive i j cross r).1).trans (paired_positive i j cross r).2
  have no (r) : f.eval (splice map (PairedChoice.negative r)) = false :=
    (correct _ (paired_negative i j cross r).1).trans (paired_negative i j cross r).2
  obtain ⟨g, budget, eval⟩ := reduce map PairedChoice.weights f
    (PairedChoice.positive 0) (PairedChoice.negative 0) (yes 0) (no 0)
  have enough := PairedChoice.lower g (fun r => (eval _).trans (yes r))
    (fun r => (eval _).trans (no r))
  have bill := accounting f (charge map PairedChoice.weights)
    (fun k => onSet (blockNames i) k + onSet (blockNames j) k) (paired_accounting i j cross)
  rw [weighted_add] at bill
  change weighted (charge map PairedChoice.weights) f + (count f i + count f j) = f.leaves at bill
  omega

private theorem all_counts (f : DMFormula 12) :
    count f 0 + count f 1 + count f 2 + count f 3 + count f 4 + count f 5 = f.leaves := by
  have partition : (fun k => onSet (blockNames 0) k + onSet (blockNames 1) k +
      onSet (blockNames 2) k + onSet (blockNames 3) k + onSet (blockNames 4) k +
      onSet (blockNames 5) k) = (fun _ => 1) := funext (by decide +kernel)
  have total := weighted_unit f
  rw [← partition, weighted_add, weighted_add, weighted_add, weighted_add, weighted_add] at total
  exact total

private theorem lowerPaired (f : DMFormula 12) (correct : Correct pairedMasks f) : 16 ≤ f.leaves := by
  have needed := all_positive pairedMasks (by decide +kernel) f correct
  have each (i : Fin 6) : 2 ≤ count f i := by
    have h := weight_of_required_names (blockNames i) f ((Finset.subset_univ _).trans needed)
    simpa [count, block_card] using h
  have c0 := each 0
  have c1 := each 1
  have c2 := each 2
  have c3 := each 3
  have c4 := each 4
  have c5 := each 5
  have h02 := paired_bound f correct 0 2 (by decide)
  have h03 := paired_bound f correct 0 3 (by decide)
  have h04 := paired_bound f correct 0 4 (by decide)
  have h05 := paired_bound f correct 0 5 (by decide)
  have h12 := paired_bound f correct 1 2 (by decide)
  have h13 := paired_bound f correct 1 3 (by decide)
  have h14 := paired_bound f correct 1 4 (by decide)
  have h15 := paired_bound f correct 1 5 (by decide)
  have h24 := paired_bound f correct 2 4 (by decide)
  have h25 := paired_bound f correct 2 5 (by decide)
  have h34 := paired_bound f correct 3 4 (by decide)
  have h35 := paired_bound f correct 3 5 (by decide)
  have sum := all_counts f
  by_contra! small
  have atMostFourteen : f.leaves ≤ 14 := by
    by_cases high : 3 ≤ count f 0 ∨ 3 ≤ count f 1 ∨
        3 ≤ count f 2 ∨ 3 ≤ count f 3 ∨ 3 ≤ count f 4 ∨ 3 ≤ count f 5
    · rcases high with h | h | h | h | h | h <;> omega
    · simp only [not_or, not_le] at high
      omega
  omega

private theorem replacement (masks : List Nat) (upper : Formula 12) (size : Nat)
    (witness : upper.leaves.length = size ∧ ∀ x, upper.eval x = evaluateChoices masks x)
    (lower : ∀ f : DMFormula 12, Correct masks f → size ≤ f.leaves) :
    HasMonotoneReplacement 6 (accepts (isChoice masks)) := by
  intro f correct
  have equality (x : Fin 12 → Bool) (legal : bandAt 6 x) : f.eval x = evaluateChoices masks x :=
    Bool.eq_iff_iff.mpr ((correct x legal).trans (evaluateChoices_iff masks x).symm)
  refine ⟨upper, witness.1 ▸ lower f equality, ?_⟩
  intro x _
  rw [witness.2 x, evaluateChoices_iff]

theorem fourA : HasMonotoneReplacement 6 (accepts (isChoice [0, 3, 5, 57])) :=
  replacement masksA _ 17 RemainingCoverWitnesses.fourA_correct lowerA

theorem fourB : HasMonotoneReplacement 6 (accepts (isChoice [0, 3, 29, 45])) :=
  replacement masksB _ 16 RemainingCoverWitnesses.fourB_correct lowerB

theorem fiveB : HasMonotoneReplacement 6 (accepts (isChoice [0, 3, 12, 15, 53])) :=
  replacement masksC _ 16 RemainingCoverWitnesses.fiveB_correct lowerC

theorem pairedCover : HasMonotoneReplacement 6 (accepts (isChoice [0, 15, 51])) :=
  replacement pairedMasks _ 16 ThreeCoverWitness.witness_correct lowerPaired

end ExactCoverBand.FrozenFamilies

namespace ExactCoverBand.SixStar

open PEqualNP.MetaComplexity (DMFormula)
open ClosedFamilies (evaluateChoices evaluateChoices_iff isChoice)
open CoverTransport (HasMonotoneReplacement)
open FormulaRestriction (bandAt)
open OneHotRestriction (SampleLabels flipFirst leaf_bound)

def masks : List Nat := [0, 3, 5, 9, 17, 33]

private theorem labels : SampleLabels (n := 6) flipFirst (evaluateChoices masks) := by
  unfold SampleLabels
  decide +kernel

theorem needs_twenty_two (f : DMFormula 12)
    (correct : ∀ x, bandAt 6 x → f.eval x = evaluateChoices masks x) : 22 ≤ f.leaves := by
  have bound := leaf_bound (n := 6) flipFirst (evaluateChoices masks) 3 labels f correct
  norm_num at bound
  omega

theorem replacement : HasMonotoneReplacement 6 (accepts (isChoice masks)) := by
  intro f correct
  have equality (x : Fin 12 → Bool) (legal : bandAt 6 x) : f.eval x = evaluateChoices masks x :=
    Bool.eq_iff_iff.mpr ((correct x legal).trans (evaluateChoices_iff masks x).symm)
  refine ⟨RemainingCoverWitnesses.six, ?_, ?_⟩
  · rw [RemainingCoverWitnesses.six_correct.1]
    exact needs_twenty_two f equality
  · intro x _
    rw [RemainingCoverWitnesses.six_correct.2 x, evaluateChoices_iff]
    rfl

end ExactCoverBand.SixStar

namespace ExactCoverBand.CompleteCoverFamilies

open AssignmentReduction (pendingFamilies posted_statement_of_pending)
open ClosedFamilies (isChoice)
open CoverTransport (HasMonotoneReplacement)

theorem pending : ∀ masks ∈ pendingFamilies,
    HasMonotoneReplacement 6 (accepts (isChoice masks)) := by
  intro masks member
  simp only [pendingFamilies, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact FrozenFamilies.pairedCover
  · exact FrozenFamilies.fourA
  · exact FrozenFamilies.fourB
  · exact FiveStarProduct.replacement
  · exact FrozenFamilies.fiveB
  · exact SixStar.replacement

end ExactCoverBand.CompleteCoverFamilies

end PEqualNP.Outside.L_clb_808_aux

theorem PEqualNP.Outside.L_clb_808 :
¬ (∃ (T : Fin 6 → Finset (Fin 18)) (φ : PEqualNP.MetaComplexity.DMFormula (6 * 2)),
  (∀ b : Fin 6, (T b).card = 3) ∧
  (∃ s : Fin 6 → Fin 2, (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
    ∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
  (∀ x : Fin (6 * 2) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 6 8 →
    (φ.eval x = true ↔ ∃ s : Fin 6 → Fin 2,
      (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
      (∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
      ∀ b : Fin 6, x (finProdFinEquiv (b, s b)) = true)) ∧
  ∀ ψ : PEqualNP.ReadOnceFormula.Formula (6 * 2),
    (∀ x : Fin (6 * 2) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 6 8 →
      (ψ.eval x = true ↔ ∃ s : Fin 6 → Fin 2,
        (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
        (∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
        ∀ b : Fin 6, x (finProdFinEquiv (b, s b)) = true)) →
    φ.leaves < ψ.leaves.length) :=
  PEqualNP.Outside.L_clb_808_aux.ExactCoverBand.AssignmentReduction.posted_statement_of_pending
    PEqualNP.Outside.L_clb_808_aux.ExactCoverBand.CompleteCoverFamilies.pending
