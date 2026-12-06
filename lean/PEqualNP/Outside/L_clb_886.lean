import PEqualNP.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding

/-!
A bounded-filling circuit using a family of hashes into the ambiguous-slot budget.
Two scans share the parity offers of all other entries in each bucket.
-/

namespace PEqualNP.Outside.L_clb_886

namespace FillingHash

variable {A H : Type*}
variable (good : A → H → Prop) [DecidableRel good]

def eliminated (s : Finset A) (h : H) : Finset A :=
  s.filter fun a => good a h

def after (s : Finset A) (h : H) : Finset A :=
  s.filter fun a => ¬ good a h

def remaining (s : Finset A) (hashes : List H) : Finset A :=
  hashes.foldl (after good) s

theorem partition (s : Finset A) (h : H) :
    (eliminated good s h).card + (after good s h).card = s.card :=
  Finset.card_filter_add_card_filter_not (s := s) (fun a => good a h)

theorem after_le (s : Finset A) (h : H) : (after good s h).card ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem remaining_append (s : Finset A) (hs new : List H) :
    remaining good s (hs ++ new) = remaining good (remaining good s hs) new :=
  List.foldl_append

theorem member_remaining (s : Finset A) (hs : List H) (a : A) :
    a ∈ remaining good s hs ↔ a ∈ s ∧ ∀ h ∈ hs, ¬ good a h := by
  induction hs generalizing s with
  | nil => simp [remaining]
  | cons h hs ih =>
    change a ∈ remaining good (after good s h) hs ↔
      a ∈ s ∧ ∀ j ∈ h :: hs, ¬ good a j
    rw [ih]
    simp [after, and_assoc]

variable [Fintype H] [Nonempty H]

theorem select_large (R : Nat) (s : Finset A)
    (density : ∀ a ∈ s, Fintype.card H ≤ R * (Finset.univ.filter (good a)).card) :
    ∃ h : H, s.card ≤ R * (eliminated good s h).card := by
  classical
  have exchange : (∑ a ∈ s, (Finset.univ.filter (good a)).card) =
      ∑ h : H, (eliminated good s h).card := by
    simp only [eliminated, Finset.card_filter]
    exact Finset.sum_comm
  have first : (∑ _ ∈ s, Fintype.card H) ≤
      ∑ a ∈ s, R * (Finset.univ.filter (good a)).card :=
    Finset.sum_le_sum density
  rw [← Finset.mul_sum, exchange] at first
  by_contra! low
  have second : (∑ h : H, R * (eliminated good s h).card) <
      ∑ _ : H, s.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => low h)
  rw [← Finset.mul_sum] at second
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at first second
  rw [Nat.mul_comm (Fintype.card H) s.card] at second
  exact (not_lt_of_ge first) second

omit [Fintype H] [Nonempty H] in
theorem multiply_drop (R : Nat) (s : Finset A) (h : H)
    (dense : s.card ≤ R * (eliminated good s h).card) :
    R * (after good s h).card + s.card ≤ R * s.card := by
  have whole := congrArg (fun n : Nat => R * n) (partition good s h)
  change R * ((eliminated good s h).card + (after good s h).card) =
    R * s.card at whole
  rw [Nat.mul_add] at whole
  omega

theorem rounds (R : Nat) (s : Finset A)
    (density : ∀ a ∈ s, Fintype.card H ≤ R * (Finset.univ.filter (good a)).card)
    (j : Nat) :
    ∃ hs : List H, hs.length = j ∧
      R * (remaining good s hs).card + j * (remaining good s hs).card ≤ R * s.card := by
  classical
  induction j with
  | zero => exact ⟨[], by simp, by simp [remaining]⟩
  | succ j ih =>
    obtain ⟨hs, len, bound⟩ := ih
    let prev := remaining good s hs
    have sub : prev ⊆ s := fun a ha => ((member_remaining good s hs a).mp ha).1
    obtain ⟨h, dense⟩ := select_large good R prev (fun a ha => density a (sub ha))
    have step := multiply_drop good R prev h dense
    have smaller := Nat.mul_le_mul_left j (after_le good prev h)
    refine ⟨hs ++ [h], by simp [len], ?_⟩
    rw [remaining_append]
    change R * (after good prev h).card + (j + 1) * (after good prev h).card ≤ R * s.card
    rw [Nat.add_mul, Nat.one_mul]
    change R * prev.card + j * prev.card ≤ R * s.card at bound
    have prevBound := after_le good prev h
    omega

theorem halve (R : Nat) (positive : 0 < R) (s : Finset A)
    (density : ∀ a ∈ s, Fintype.card H ≤ R * (Finset.univ.filter (good a)).card) :
    ∃ hs : List H, hs.length = R ∧
      2 * (remaining good s hs).card ≤ s.card := by
  obtain ⟨hs, len, bound⟩ := rounds good R s density R
  rw [← Nat.mul_add] at bound
  have two := Nat.le_of_mul_le_mul_left bound positive
  exact ⟨hs, len, by omega⟩

theorem shrink (R : Nat) (positive : 0 < R) (s : Finset A)
    (density : ∀ a ∈ s, Fintype.card H ≤ R * (Finset.univ.filter (good a)).card)
    (d : Nat) (size : s.card ≤ 2 ^ d) :
    ∃ hs : List H, hs.length = R * d ∧ (remaining good s hs).card ≤ 1 := by
  induction d generalizing s with
  | zero => exact ⟨[], by simp, by simpa [remaining] using size⟩
  | succ d ih =>
    obtain ⟨first, len, half⟩ := halve good R positive s density
    have nextSize : (remaining good s first).card ≤ 2 ^ d := by
      rw [pow_succ] at size
      omega
    obtain ⟨later, lenLater, small⟩ := ih (remaining good s first)
      (fun a ha => density a ((member_remaining good s first a).mp ha).1) nextSize
    refine ⟨first ++ later, ?_, ?_⟩
    · simp [len, lenLater, Nat.mul_add, Nat.add_comm]
    · rw [remaining_append]
      exact small

theorem hitting (R : Nat) (positive : 0 < R) (s : Finset A)
    (density : ∀ a ∈ s, Fintype.card H ≤ R * (Finset.univ.filter (good a)).card)
    (d : Nat) (size : s.card ≤ 2 ^ d) :
    ∃ hs : List H, hs.length = R * d + 1 ∧ ∀ a ∈ s, ∃ h ∈ hs, good a h := by
  classical
  obtain ⟨early, len, small⟩ := shrink good R positive s density d size
  let prev := remaining good s early
  have incl : prev ⊆ s := fun a ha => ((member_remaining good s early a).mp ha).1
  obtain ⟨h, dense⟩ := select_large good R prev (fun a ha => density a (incl ha))
  have residual : after good prev h = ∅ := by
    apply Finset.card_eq_zero.mp
    have whole := partition good prev h
    by_contra nonzero
    have noHit : (eliminated good prev h).card = 0 := by
      change prev.card ≤ 1 at small
      omega
    rw [noHit, Nat.mul_zero] at dense
    omega
  refine ⟨early ++ [h], by simp [len], ?_⟩
  intro a ha
  by_contra! missed
  have remains := (member_remaining good s (early ++ [h]) a).mpr ⟨ha, missed⟩
  rw [remaining_append] at remains
  change a ∈ after good prev h at remains
  simp [residual] at remains

end FillingHash

namespace FillingHash

private theorem full_factorial (k : Nat) : k ^ k ≤ 3 ^ k * k.factorial := by
  have series := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  have expBound : Real.exp (k : ℝ) ≤ (3 : ℝ)^k := by
    rw [show (k : ℝ) = (k : ℝ) * 1 by simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  have factorial : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact_mod_cast (div_le_iff₀ factorial).mp (series.trans expBound)

private theorem falling (k s : Nat) (positive : 0 < k) (size : s ≤ k) :
    k ^ s ≤ 3 ^ k * k.descFactorial s := by
  have shorter : (k - s).factorial ≤ k ^ (k - s) := by
    rw [← Nat.descFactorial_self]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have product : k ^ s * k ^ (k - s) ≤ (3 ^ k * k.descFactorial s) * k ^ (k - s) := by
    calc
      k ^ s * k ^ (k - s) = k ^ k := by rw [← pow_add, show s + (k - s) = k by omega]
      _ ≤ 3 ^ k * k.factorial := full_factorial k
      _ = (3 ^ k * k.descFactorial s) * (k - s).factorial := by
        rw [← Nat.factorial_mul_descFactorial size]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ shorter
  exact Nat.le_of_mul_le_mul_right product (Nat.pow_pos positive)

private abbrev Exterior {X : Type*} (s : Finset X) := {x : X // x ∉ s}

private def joinFunctions {X Y : Type*} [DecidableEq X] (s : Finset X)
    (a : s → Y) (b : Exterior s → Y) (x : X) : Y :=
  if h : x ∈ s then a ⟨x,h⟩ else b ⟨x,h⟩

private def splitFunctions {X Y : Type*} [DecidableEq X] (s : Finset X) :
    (X → Y) ≃ (s → Y) × (Exterior s → Y) where
  toFun f := (fun x => f x, fun x => f x)
  invFun p := joinFunctions s p.1 p.2
  left_inv f := by
    funext x
    by_cases hx : x ∈ s <;> simp [joinFunctions, hx]
  right_inv p := by
    apply Prod.ext <;> funext x
    · simp [joinFunctions, x.property]
    · simp [joinFunctions, x.property]

private def splitInjective {X Y : Type*} [DecidableEq X] (s : Finset X) :
    {f : X → Y // Set.InjOn f (↑s : Set X)} ≃ (s ↪ Y) × (Exterior s → Y) where
  toFun f :=
    (⟨fun x => f.val x, fun a b h => Subtype.ext (f.property a.property b.property h)⟩,
      fun x => f.val x)
  invFun p := ⟨joinFunctions s p.1 p.2, by
    intro a ha b hb eq
    have ea : a ∈ s := ha
    have eb : b ∈ s := hb
    have same : p.1 ⟨a,ea⟩ = p.1 ⟨b,eb⟩ := by
      simpa [joinFunctions, ea, eb] using eq
    exact congrArg Subtype.val (p.1.injective same)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change joinFunctions s (fun t : s => f.val t) (fun t : Exterior s => f.val t) x = f.val x
    by_cases hx : x ∈ s <;> simp [joinFunctions, hx]
  right_inv p := by
    apply Prod.ext
    · ext x
      simp [joinFunctions]
    · funext x
      simp [joinFunctions, x.property]

private theorem many_injections (m k : Nat) (positive : 0 < k)
    (s : Finset (Fin m)) (size : s.card ≤ k) :
    Fintype.card (Fin m → Fin k) ≤ 3 ^ k *
      (Finset.univ.filter (fun h : Fin m → Fin k => Set.InjOn h (↑s : Set (Fin m)))).card := by
  classical
  let G := (Finset.univ.filter (fun h : Fin m → Fin k => Set.InjOn h (↑s : Set (Fin m))))
  let same : {h : Fin m → Fin k // Set.InjOn h (↑s : Set (Fin m))} ≃ ↥G :=
    ⟨fun h => ⟨h.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.property⟩⟩,
      fun h => ⟨h.val, (Finset.mem_filter.mp h.property).2⟩, fun _ => rfl, fun _ => rfl⟩
  change Fintype.card (Fin m → Fin k) ≤ 3^k * G.card
  rw [Fintype.card_congr (splitFunctions (Y := Fin k) s),
    ← Fintype.card_coe G, ← Fintype.card_congr same,
    Fintype.card_congr (splitInjective (Y := Fin k) s)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_embedding_eq]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (falling k s.card positive size)

private def imageOfTuple {m k : Nat} (u : Fin k → Fin m) : Finset (Fin m) :=
  Finset.univ.image u

abbrev separates {m k : Nat} (s : Finset (Fin m)) (h : Fin m → Fin k) : Prop :=
  Set.InjOn h (↑s : Set (Fin m))

private theorem tuple_covers {m k : Nat} {s : Finset (Fin m)} (bound : s.card ≤ k)
    (populated : s.Nonempty) : ∃ u : Fin k → Fin m, s ⊆ imageOfTuple u := by
  classical
  obtain ⟨x₀, _⟩ := populated
  let e : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let u (i : Fin k) : Fin m := if hi : i.val < s.card then e.symm ⟨i.val, hi⟩ else x₀
  refine ⟨u, ?_⟩
  intro x hx
  let j := e ⟨x, hx⟩
  let i : Fin k := ⟨j.val, j.isLt.trans_le bound⟩
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  simp [u, i, j.isLt, j]

theorem perfect_family (m k : Nat) (positive : 0 < k) :
    ∃ Hs : List (Fin m → Fin k),
      Hs.length = 3 ^ k * k * Nat.clog 2 m + 1 ∧
      ∀ s : Finset (Fin m), s.card ≤ k → ∃ h ∈ Hs, separates s h := by
  classical
  let good (u : Fin k → Fin m) (h : Fin m → Fin k) := separates (imageOfTuple u) h
  let _ : Nonempty (Fin m → Fin k) := ⟨fun _ => ⟨0, positive⟩⟩
  have imageBound (u : Fin k → Fin m) : (imageOfTuple u).card ≤ k := by
    simpa [imageOfTuple] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := u))
  have den (u : Fin k → Fin m) :
      Fintype.card (Fin m → Fin k) ≤ 3 ^ k * (Finset.univ.filter (good u)).card :=
    many_injections m k positive (imageOfTuple u) (imageBound u)
  have rowCount : (Finset.univ : Finset (Fin k → Fin m)).card ≤ 2 ^ (k * Nat.clog 2 m) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) m) _
  obtain ⟨hs, length, covers⟩ :=
    hitting good (3^k) (Nat.pow_pos (by decide)) Finset.univ (fun u _ => den u)
      (k * Nat.clog 2 m) rowCount
  refine ⟨hs, by simpa [Nat.mul_assoc] using length, ?_⟩
  intro s size
  by_cases inhabited : s.Nonempty
  · obtain ⟨u, present⟩ := tuple_covers size inhabited
    obtain ⟨h, mem, inj⟩ := covers u (Finset.mem_univ u)
    exact ⟨h, mem, fun x hx y hy equal => inj (present hx) (present hy) equal⟩
  · have empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp inhabited
    cases hs with
    | nil => simp at length
    | cons h rest =>
      exact ⟨h, by simp, by simp [empty, separates, Set.InjOn]⟩

end FillingHash

namespace FillingParity

def permitted {A : Type*} (p q : A → Bool) (i : A) (b : Bool) : Prop :=
  (b = true → p i = true) ∧ (b = false → q i = true)

def fits {A : Type*} (p q z : A → Bool) (slots : List A) : Prop :=
  ∀ i ∈ slots, permitted p q i (z i)

def parity {A : Type*} (z : A → Bool) : List A → Bool
  | [] => false
  | i :: tail => xor (z i) (parity z tail)

def pick (a : Bool × Bool) (b : Bool) : Bool := if b then a.2 else a.1

def combine (a b : Bool × Bool) : Bool × Bool :=
  ((a.1 && b.1) || (a.2 && b.2), (a.1 && b.2) || (a.2 && b.1))

def neutral : Bool × Bool := (true, false)

theorem combine_neutral_left : ∀ a : Bool × Bool, combine neutral a = a := by decide +kernel
theorem combine_neutral_right : ∀ a : Bool × Bool, combine a neutral = a := by decide +kernel
theorem combine_assoc : ∀ a b c : Bool × Bool,
    combine (combine a b) c = combine a (combine b c) := by decide +kernel

private theorem combine_spec : ∀ (a b : Bool × Bool) (t : Bool),
    pick (combine a b) t = true ↔
      ∃ u v : Bool, xor u v = t ∧ pick a u = true ∧ pick b v = true := by decide +kernel

private theorem flip_xor : ∀ a b c : Bool, xor a (xor b c) = xor b (xor a c) := by decide +kernel

def available {A : Type*} (p q : A → Bool) : List A → Bool × Bool
  | [] => neutral
  | i :: is => combine (q i, p i) (available p q is)

theorem available_append {A : Type*} (p q : A → Bool) (s t : List A) :
    available p q (s ++ t) = combine (available p q s) (available p q t) := by
  induction s with
  | nil => simp [available, combine_neutral_left]
  | cons i rest ih => simp [available, ih, combine_assoc]

theorem parity_congr {A : Type*} (r z : A → Bool) {s : List A}
    (same : ∀ i ∈ s, r i = z i) : parity r s = parity z s := by
  induction s with
  | nil => rfl
  | cons t tail ih =>
    rw [parity, parity, same t (List.mem_cons_self), ih (fun i hi => same i (List.mem_cons_of_mem _ hi))]

theorem parity_erase {A : Type*} [DecidableEq A] (z : A → Bool)
    (s : List A) (i : A) (on : i ∈ s) :
    parity z s = xor (z i) (parity z (s.erase i)) := by
  induction s with
  | nil => simp at on
  | cons t tail ih =>
    by_cases same : t = i
    · subst t
      simp [parity]
    · have later : i ∈ tail := (List.mem_cons.mp on).resolve_left (Ne.symm same)
      simp [parity, List.erase_cons_tail, same, ih later, flip_xor]

private theorem leaf_spec {A : Type*} (p q : A → Bool) (i : A) (r : Bool) :
    pick (q i, p i) r = true ↔ permitted p q i r := by
  cases r <;> simp [permitted, pick]

theorem available_spec {A : Type*} [DecidableEq A] (p q : A → Bool) (s : List A)
    (unique : s.Nodup) (b : Bool) :
    pick (available p q s) b = true ↔ ∃ z : A → Bool, fits p q z s ∧ parity z s = b := by
  induction s generalizing b with
  | nil =>
    cases b
    · constructor
      · intro _
        exact ⟨fun _ => false, by simp [fits], rfl⟩
      · intro _
        rfl
    · simp [available, pick, neutral, parity]
  | cons i rest ih =>
    have node := List.nodup_cons.mp unique
    rw [available, combine_spec]
    constructor
    · rintro ⟨left, right, tag, one, more⟩
      obtain ⟨r, fit, restParity⟩ := (ih node.2 right).mp more
      let z (t : A) := if t = i then left else r t
      have atIndex : z i = left := by simp [z]
      have elsewhere (t : A) (member : t ∈ rest) : z t = r t := by
        have different : t ≠ i := fun eq => node.1 (eq ▸ member)
        simp [z, different]
      refine ⟨z, ?_, ?_⟩
      · intro t member
        rcases List.mem_cons.mp member with rfl | later
        · simpa [atIndex] using (leaf_spec p q t left).mp one
        · simpa [elsewhere t later] using fit t later
      · change xor (z i) (parity z rest) = b
        rwa [atIndex, parity_congr z r elsewhere, restParity]
    · rintro ⟨z, fit, tag⟩
      refine ⟨z i, parity z rest, tag, ?_, ?_⟩
      · exact (leaf_spec p q i _).mpr (fit i List.mem_cons_self)
      · exact (ih node.2 _).mpr ⟨z, fun t member => fit t (List.mem_cons_of_mem _ member), rfl⟩

end FillingParity

namespace FillingParity

abbrev Values (m : Nat) := Fin m → Bool
abbrev Hash (m k : Nat) := Fin m → Fin k

def classList {m k : Nat} (h : Hash m k) (c : Fin k) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (h i = c)

theorem class_mem {m k : Nat} {h : Hash m k} {c : Fin k} {i : Fin m} :
    i ∈ classList h c ↔ h i = c := by simp [classList]

theorem class_nodup {m k : Nat} (h : Hash m k) (c : Fin k) : (classList h c).Nodup :=
  (List.nodup_finRange _).filter _

def others {m k : Nat} (h : Hash m k) (i : Fin m) : List (Fin m) :=
  (classList h (h i)).erase i

theorem others_nodup {m k : Nat} (h : Hash m k) (i : Fin m) : (others h i).Nodup :=
  (class_nodup h (h i)).erase _

theorem others_mem {m k : Nat} {h : Hash m k} {i j : Fin m} :
    j ∈ others h i ↔ h j = h i ∧ j ≠ i := by
  rw [others, (class_nodup h (h i)).erase_eq_filter]
  simp [class_mem]

def stars {m : Nat} (p q : Values m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => p i = true ∧ q i = true)

abbrev goodHash {m k : Nat} (p q : Values m) (h : Hash m k) :=
  Set.InjOn h (↑(stars p q) : Set (Fin m))

theorem star_mem {m : Nat} {p q : Values m} {i : Fin m} :
    i ∈ stars p q ↔ p i = true ∧ q i = true := by simp [stars]

def plus {m k : Nat} (p q : Values m) (h : Hash m k) (a : Values k) (i : Fin m) : Bool :=
  p i && pick (available p q (others h i)) (!(a (h i)))

def minus {m k : Nat} (p q : Values m) (h : Hash m k) (a : Values k) (i : Fin m) : Bool :=
  q i && pick (available p q (others h i)) (a (h i))

def palette {m k : Nat} (h : Hash m k) (r : Values m) : Values k :=
  fun c => parity r (classList h c)

theorem masks_dominate {m k : Nat} (p q r : Values m) (h : Hash m k)
    (fit : ∀ i, permitted p q i (r i)) (i : Fin m) :
    r i ≤ plus p q h (palette h r) i ∧ (!r i) ≤ minus p q h (palette h r) i := by
  have realizable : pick (available p q (others h i)) (parity r (others h i)) = true :=
    (available_spec p q _ (others_nodup h i) _).mpr ⟨r, fun j _ => fit j, rfl⟩
  have split : palette h r (h i) = xor (r i) (parity r (others h i)) :=
    parity_erase r _ _ (class_mem.mpr rfl)
  cases value : r i
  · have same : palette h r (h i) = parity r (others h i) := by simpa [value] using split
    have admitted := (fit i).2 value
    simp [plus, minus, admitted, same, realizable]
  · have same : Bool.not (palette h r (h i)) = parity r (others h i) := by rw [split]; simp [value]
    have admitted := (fit i).1 value
    simp [plus, minus, admitted, same, realizable]

private theorem equal_if_fixed : ∀ p q x y : Bool,
    ¬ (p = true ∧ q = true) →
    ((x = true → p = true) ∧ (x = false → q = true)) →
    ((y = true → p = true) ∧ (y = false → q = true)) → x = y := by decide +kernel

theorem masks_exclusive {m k : Nat} (p q : Values m) (h : Hash m k) (a : Values k)
    (separate : goodHash p q h) (i : Fin m) :
    ¬ (plus p q h a i = true ∧ minus p q h a i = true) := by
  simp only [plus, minus, Bool.and_eq_true]
  rintro ⟨⟨positive, odd⟩, ⟨negative, even⟩⟩
  have here : i ∈ stars p q := star_mem.mpr ⟨positive, negative⟩
  obtain ⟨r, fitR, parR⟩ := (available_spec p q _ (others_nodup h i) _).mp odd
  obtain ⟨s, fitS, parS⟩ := (available_spec p q _ (others_nodup h i) _).mp even
  have same (j) (member : j ∈ others h i) : r j = s j := by
    have sound : ¬ (p j = true ∧ q j = true) := by
      intro both
      obtain ⟨equal, different⟩ := others_mem.mp member
      exact different (separate (star_mem.mpr both) here equal)
    exact equal_if_fixed _ _ _ _ sound (fitR j member) (fitS j member)
  have tag := parity_congr r s same
  rw [parR, parS] at tag
  cases hval : a (h i) <;> simp [hval] at tag

private def choose (p P Q : Bool) : Bool := P || (!Q && p)

private theorem choose_spec : ∀ p q P Q : Bool, (p = true ∨ q = true) → P ≤ p → Q ≤ q →
    ¬ (P = true ∧ Q = true) →
    ((choose p P Q = true → p = true) ∧ (choose p P Q = false → q = true)) ∧
      P ≤ choose p P Q ∧ Q ≤ !(choose p P Q) := by decide +kernel

theorem masks_below_filling {m k : Nat} (p q : Values m) (h : Hash m k) (a : Values k)
    (present : ∀ i, p i = true ∨ q i = true) (separate : goodHash p q h) :
    ∃ r : Values m, (∀ i, permitted p q i (r i)) ∧
      (∀ i, plus p q h a i ≤ r i) ∧ (∀ i, minus p q h a i ≤ !r i) := by
  let r i := choose (p i) (plus p q h a i) (minus p q h a i)
  have possible (i : Fin m) :=
    choose_spec (p i) (q i) (plus p q h a i) (minus p q h a i) (present i)
      (Bool.le_iff_imp.mpr (fun e => ((show p i = true ∧ _ from
        by simpa only [plus, Bool.and_eq_true] using e)).1))
      (Bool.le_iff_imp.mpr (fun e => ((show q i = true ∧ _ from
        by simpa only [minus, Bool.and_eq_true] using e)).1))
      (masks_exclusive p q h a separate i)
  exact ⟨r, fun i => (possible i).1, fun i => (possible i).2.1, fun i => (possible i).2.2⟩

theorem detects_fillings {m k : Nat} (p q : Values m) (Hs : List (Hash m k))
    (test : Values m → Values m → Bool) (g : Values m → Bool)
    (monotone : ∀ {a b c d : Values m}, (∀ i, a i ≤ c i) → (∀ i, b i ≤ d i) →
      test a b ≤ test c d)
    (agrees : ∀ r, test r (fun i => !r i) = g r)
    (present : ∀ i, p i = true ∨ q i = true)
    (hits : ∃ h ∈ Hs, goodHash p q h) :
    (∀ h ∈ Hs, ∃ a : Values k, test (plus p q h a) (minus p q h a) = true)
      ↔ ∃ r : Values m, (∀ i, permitted p q i (r i)) ∧ g r = true := by
  constructor
  · intro accepted
    obtain ⟨h, member, separate⟩ := hits
    obtain ⟨a, value⟩ := accepted h member
    obtain ⟨r, fit, positive, negative⟩ := masks_below_filling p q h a present separate
    have yes := (Bool.le_iff_imp.mp (monotone positive negative)) value
    exact ⟨r, fit, (agrees r).symm.trans yes⟩
  · rintro ⟨r, fit, value⟩ h _
    have below (i : Fin m) := masks_dominate p q r h fit i
    refine ⟨palette h r, (Bool.le_iff_imp.mp (monotone (fun i => (below i).1)
      (fun i => (below i).2))) ((agrees r).trans value)⟩

end FillingParity

-- The gate append and replay lemmas adapt the project's Apache-2.0
-- implementation in PEqualNP/Outside/L_clb_527.lean.
namespace FillingCircuit

open PEqualNP CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w


def legal (t : Bool) (op : GateOp) :=
  op = .and ∨ op = .or ∨ t = true ∧ op = .not
def ok (t : Bool) (gs : List Gate) :=
  ∀ g ∈ gs, legal t g.op ∧ g.inputs.length ≤ 2
lemma okAppend {t gs hs} (h : ok t gs) (h' : ok t hs) : ok t (gs++hs) := by
  intro g hg
  rcases List.mem_append.mp hg with hg|hg
  · exact h g hg
  · exact h' g hg

theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

def Grows (t : Bool) (c d : List Gate) (k : ℕ) :=
  ∃ r, d = c ++ r ∧ ok t r ∧ r.length ≤ k
lemma idle {t : Bool} (c : List Gate) (k : ℕ) : Grows t c c k :=
  ⟨[], by simp, by simp [ok], by simp⟩
lemma compose {t c d e k l m} (h : Grows t c d k) (h' : Grows t d e l)
    (hle : k+l ≤ m) : Grows t c e m := by
  obtain ⟨t,rfl,ht,hk⟩ := h
  obtain ⟨s,rfl,hs,hl⟩ := h'
  exact ⟨t++s, by simp, okAppend ht hs, by simp; omega⟩
lemma batch {t : Bool} {α : Type} [DecidableEq α] (s : Finset α) (c : List Gate) (k : ℕ)
    (P : List Gate → α → Prop)
    (liftP : ∀ {a b l i}, P a i → Grows t a b l → P b i)
    (one : ∀ i ∈ s, ∀ d l, Grows t c d l → ∃ e, Grows t d e k ∧ P e i) :
    ∃ e, Grows t c e (s.card*k) ∧ ∀ i ∈ s, P e i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hp⟩ := ih (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨e,he,hq⟩ := one a (Finset.mem_insert_self ..) d _ hd
    refine ⟨e,compose hd he (by simp [ha,Nat.add_mul]),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hq
    · exact liftP (hp i hi) he
lemma appRead {α} (s : List α) (d b : α) (j : ℕ) :
    (s++[b]).getD j d = if j=s.length then b else s.getD j d := by
  by_cases hj : j < s.length
  · rw [List.getD_append _ _ _ _ hj]; simp [Nat.ne_of_lt hj]
  · have h := Nat.le_of_not_gt hj
    by_cases h' : j = s.length
    · simp [h',List.getD_eq_getElem?_getD]
    · have hl : (s++[b]).length ≤ j := by simp; omega
      simp [h',List.getD_eq_getElem?_getD,List.getElem?_eq_none h,List.getElem?_eq_none hl]
def Read {α : Type} {m : ℕ} (I : α → Fin m → Bool) (c : List Gate) (f : α → Bool) :=
  ∃ j, ∀ x, (run c (List.ofFn (I x))).getD j false = f x
lemma Read.lift {α m t c d k} {I : α → Fin m → Bool} {f} (h : Read I c f)
    (hd : Grows t c d k) : Read I d f := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,rfl,_,_⟩ := hd
  by_cases hlt : j < m+c.length
  · exact ⟨j,fun x => by rw [runAppend,runOld _ _ (by simpa [runLength] using hlt),hj]⟩
  · refine ⟨m+(c++r).length,fun x => ?_⟩
    rw [← hj,List.getD_eq_default _ _ (by simp [runLength]),
      List.getD_eq_default _ _ (by simp [runLength]; omega)]
lemma zeroRead {α m} (I : α → Fin m → Bool) (c : List Gate) : Read I c (fun _ => false) :=
  ⟨m+c.length,fun x => List.getD_eq_default _ _ (by simp [runLength])⟩
lemma inputRead {α m} (I : α → Fin m → Bool) (j : Fin m) :
    Read I [] (fun x => I x j) :=
  ⟨j, fun x => by simp [run,List.getD_eq_getElem?_getD]⟩
lemma emit {α m t} (I : α → Fin m → Bool) (c : List Gate) (g : Gate)
    (hg : legal t g.op ∧ g.inputs.length ≤ 2) (f : α → Bool)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn (I x))).getD j false) = f x) :
    ∃ d, Grows t c d 1 ∧ Read I d f := by
  refine ⟨c++[g],⟨[g],rfl,by simpa [ok] using hg,by simp⟩,m+c.length,fun x => ?_⟩
  rw [runAppend]
  change ((_ ++ [_]) : List Bool).getD _ false = _
  rw [appRead]
  simpa [runLength] using hf x
lemma applyGate {α m t c} {I : α → Fin m → Bool} (op : GateOp) (ho : legal t op)
    (fs : List (α → Bool)) (hl : fs.length ≤ 2) (hf : ∀ f ∈ fs, Read I c f) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => op.eval (fs.map fun f => f x)) := by
  classical
  let idx (f : α → Bool) := if h : Read I c f then h.choose else 0
  apply emit I c ⟨op,fs.map idx⟩ ⟨ho,by simpa using hl⟩
  intro x
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro f h
  exact (by simpa [idx,hf f h] using (hf f h).choose_spec x)
lemma trueGate {α m t} (I : α → Fin m → Bool) (c : List Gate) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun _ => true) :=
  emit I c ⟨.and,[]⟩ ⟨Or.inl rfl,by simp⟩ _ (fun _ => rfl)
lemma orGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x || g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.or,[j,k]⟩ ⟨Or.inr (Or.inl rfl),by simp⟩ _ (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,id_eq,List.any_nil,Bool.or_false,hj,hk])
lemma sim {α m t} (I : α → Fin m → Bool) (gs : List Gate) (hg : ok t gs)
    (c : List Gate) (w : α → List Bool) (l : ℕ) (hl : ∀ x, (w x).length=l)
    (hw : ∀ j, Read I c (fun x => (w x).getD j false)) :
    ∃ d, Grows t c d gs.length ∧ ∀ j, Read I d (fun x => (run gs (w x)).getD j false) := by
  induction gs generalizing c w l with
  | nil => exact ⟨c,idle c _,hw⟩
  | cons g gs ih =>
    let v := fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)
    have hg' := hg g (by simp)
    obtain ⟨e,he,hv⟩ := applyGate g.op hg'.1 (g.inputs.map fun j x => (w x).getD j false)
      (by simpa using hg'.2) (fun _ h => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact hw j)
    have hr : Read I e v := by simpa [v,List.map_map,Function.comp_def] using hv
    obtain ⟨d,hd,h⟩ := ih (fun q hq => hg q (by simp [hq])) e (fun x => w x ++ [v x])
      (l+1) (by simp [hl]) (fun j => by
        by_cases hj : j=l
        · simpa only [appRead,hl,hj,ite_true] using hr
        · simpa only [appRead,hl,ite_eq_right_iff.mpr (fun h => (hj h).elim)] using (hw j).lift he)
    exact ⟨d,compose he hd (by simp; omega),h⟩
lemma monoOk {N : Circuit} : ok false N.gates ↔ MetaComplexity.Monotone2 N := by
  simp [ok,legal,MetaComplexity.Monotone2]
lemma ofFnReads {α m n c} {I : α → Fin m → Bool} (f : α → Fin n → Bool)
    (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k<n
  · simpa [List.getD_eq_getElem?_getD,hk] using h ⟨k,hk⟩
  · simpa [List.getD_eq_getElem?_getD,hk] using zeroRead I c
theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

theorem inputs {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

theorem gatesMono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) {x y : List Bool}
    (h : List.Forall₂ (· ≤ ·) x y) :
    List.Forall₂ (· ≤ ·) (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
    apply List.rel_append h
    apply List.Forall₂.cons _ .nil
    apply Bool.le_iff_imp.mpr
    rcases hm g (by simp) with ha | ho
    · simp [ha, GateOp.eval, List.all_eq_true]
      intro hall i hi
      exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
    · simp [ho, GateOp.eval, List.any_eq_true]
      intro i hi hv
      exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

theorem evalMono (D : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 D)
    {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y) : D.eval x ≤ D.eval y := by
  apply lookup (gatesMono D.gates _ h)
  intro g hg
  simpa using (hm g hg).1


lemma falseGate {α m t} (I : α → Fin m → Bool) (c : List Gate) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun _ => false) :=
  emit I c ⟨.or,[]⟩ ⟨Or.inr (Or.inl rfl),by simp⟩ _ (fun _ => rfl)

lemma andGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x && g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.and,[j,k]⟩ ⟨Or.inl rfl, by simp⟩ _ (fun x => by
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, id_eq,
      List.all_nil, Bool.and_true, hj, hk])

lemma Grows.weaken {t c d n k} (h : Grows t c d n) (bound : n ≤ k) : Grows t c d k := by
  obtain ⟨more, hd, valid, size⟩ := h
  exact ⟨more, hd, valid, size.trans bound⟩

lemma Grows.extract {d n} (h : Grows false [] d n) : ok false d ∧ d.length ≤ n := by
  obtain ⟨more, rfl, valid, size⟩ := h
  simpa using And.intro valid size

lemma orList {α m t} (I : α → Fin m → Bool) (c : List Gate) {ι : Type}
    (xs : List ι) (f : ι → α → Bool) (base : Read I c fun _ => false)
    (ready : ∀ i ∈ xs, Read I c (f i)) :
    ∃ d, Grows t c d xs.length ∧ Read I d (fun x => xs.any (fun i => f i x)) := by
  induction xs generalizing c with
  | nil => exact ⟨c, idle c 0, base⟩
  | cons i tail ih =>
    obtain ⟨d, hd, ht⟩ := ih c base (fun j hj => ready j (List.mem_cons_of_mem _ hj))
    obtain ⟨e, he, hv⟩ := orGate ((ready i (List.mem_cons_self)).lift hd) ht
    exact ⟨e, compose hd he (by simp), by simpa only [List.any_cons] using hv⟩

end FillingCircuit

namespace FillingParity

open PEqualNP CircuitLowerBounds FillingCircuit

abbrev Rails (m : ℕ) := Values m × Values m

def railsInput {m : ℕ} (x : Rails m) : Fin (m + m) → Bool :=
  Fin.addCases x.1 x.2

theorem railsInput_list {m : ℕ} (x : Rails m) :
    List.ofFn (railsInput x) = List.ofFn x.1 ++ List.ofFn x.2 := by
  have left (i : Fin m) :
      railsInput x (i.castLE (Nat.le_add_right m m)) = x.1 i :=
    Fin.addCases_left i
  have right (i : Fin m) : railsInput x (i.natAdd m) = x.2 i :=
    Fin.addCases_right i
  simp only [List.ofFn_add, left, right]

abbrev PairRead {m : ℕ} (c : List Gate) (f : Rails m → Bool × Bool) :=
  Read railsInput c (fun x => (f x).1) ∧ Read railsInput c (fun x => (f x).2)

theorem PairRead.lift {m c d n} {f : Rails m → Bool × Bool}
    (h : PairRead c f) (ext : Grows false c d n) : PairRead d f :=
  ⟨h.1.lift ext, h.2.lift ext⟩

theorem andPair {m c} {a b : Rails m → Bool × Bool} (ha : PairRead c a) (hb : PairRead c b) :
    ∃ d, Grows false c d 2 ∧ PairRead d (fun x => ((a x).1 && (b x).1, (a x).2 && (b x).2)) := by
  obtain ⟨d, hd, h₁⟩ := andGate ha.1 hb.1
  obtain ⟨e, he, h₂⟩ := andGate (ha.2.lift hd) (hb.2.lift hd)
  exact ⟨e, compose hd he (by decide), h₁.lift he, h₂⟩

theorem combinePair {m c} {a b : Rails m → Bool × Bool} (ha : PairRead c a) (hb : PairRead c b) :
    ∃ d, Grows false c d 6 ∧ PairRead d (fun x => combine (a x) (b x)) := by
  obtain ⟨d, hd, even⟩ := andPair ha hb
  have right : PairRead d (fun x => ((b x).2, (b x).1)) := ⟨hb.2.lift hd, hb.1.lift hd⟩
  obtain ⟨e, he, odd⟩ := andPair (ha.lift hd) right
  obtain ⟨f, hf, eRead⟩ := orGate (even.1.lift he) (even.2.lift he)
  obtain ⟨g, hg, oRead⟩ := orGate (odd.1.lift hf) (odd.2.lift hf)
  have de : Grows false c e 4 := compose hd he (by decide)
  have df : Grows false c f 5 := compose de hf (by decide)
  exact ⟨g, compose df hg (by decide), eRead.lift hg, oRead⟩

theorem railsRead {m c} (i : Fin m) (hg : ∃ n, Grows false [] c n) :
    PairRead c (fun x => (x.2 i, x.1 i)) := by
  obtain ⟨n, h⟩ := hg
  constructor
  · simpa only [railsInput, Fin.addCases_right] using
      (inputRead (@railsInput m) (Fin.natAdd m i)).lift h
  · simpa only [railsInput, Fin.addCases_left] using
      (inputRead (@railsInput m) (Fin.castAdd m i)).lift h

theorem combine_comm : ∀ a b : Bool × Bool, combine a b = combine b a :=
  by decide +kernel

theorem available_reverse {A : Type*} (p q : A → Bool) (L : List A) :
    available p q L.reverse = available p q L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.reverse_cons, available_append, ih, combine_comm]
    simp [available, combine_neutral_right]

def members {m k : ℕ} (h : Hash m k) (a : Fin k) (L : List (Fin m)) :=
  L.filter (fun j => decide (h j = a))

theorem readPrefix {m k : ℕ} (h : Hash m k) (rest done : List (Fin m)) (c : List Gate)
    (base : ∃ n, Grows false [] c n)
    (carry : ∀ a, PairRead c (fun x => available x.1 x.2 (members h a done))) :
    ∃ d, Grows false c d (6 * rest.length) ∧
      ∀ pre i post, rest = pre ++ i :: post →
        PairRead d (fun x => available x.1 x.2 (members h (h i) (done ++ pre))) := by
  induction rest generalizing c done with
  | nil =>
    refine ⟨c, idle c _, ?_⟩
    intro pre i post eq
    simp at eq
  | cons j rest ih =>
    obtain ⟨d, hd, new⟩ := combinePair (carry (h j)) (railsRead j base)
    have valid : ∃ n, Grows false [] d n := by
      obtain ⟨n, hn⟩ := base
      exact ⟨n + 6, compose hn hd le_rfl⟩
    have carry' (a : Fin k) :
        PairRead d (fun x => available x.1 x.2 (members h a (done ++ [j]))) := by
      by_cases eq : h j = a
      · subst a
        simpa [members, available_append, available, combine_neutral_right] using new
      · simpa [members, eq] using (carry a).lift hd
    obtain ⟨e, he, read⟩ := ih (done ++ [j]) d valid carry'
    refine ⟨e, compose hd he (by simp [Nat.mul_add]; omega), ?_⟩
    intro pre i post eq
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, _⟩ := eq
      simpa only [List.append_nil] using ((carry (h j)).lift hd).lift he
    | cons v pre =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      simpa only [List.append_assoc, List.singleton_append] using read pre i post eq

theorem others_split {m k : ℕ} (h : Hash m k) (i : Fin m) {pre post : List (Fin m)}
    (eq : List.finRange m = pre ++ i :: post) :
    others h i = members h (h i) pre ++ members h (h i) post := by
  have distinct : (pre ++ i :: post).Nodup := eq ▸ List.nodup_finRange m
  have not_left : i ∉ pre := by
    exact fun hi => (List.nodup_append.mp distinct).2.2 i hi i (List.mem_cons_self) rfl
  have not_filtered : i ∉ members h (h i) pre := fun hi => not_left (List.mem_of_mem_filter hi)
  rw [others, classList, eq, List.filter_append]
  have filtered : (i :: post).filter (fun j => decide (h j = h i)) =
      i :: members h (h i) post := by simp [members]
  rw [filtered]
  change (members h (h i) pre ++ i :: members h (h i) post).erase i = _
  rw [List.erase_append_right _ not_filtered]
  simp

theorem sharedOffers {m k c} (h : Hash m k) (base : ∃ n, Grows false [] c n)
    (zero : PairRead c (fun _ : Rails m => neutral)) :
    ∃ e, Grows false c e (18 * m) ∧
      ∀ i, PairRead e (fun x => available x.1 x.2 (others h i)) := by
  classical
  let L := List.finRange m
  obtain ⟨d, hd, preRead⟩ := readPrefix h L [] c base (fun _ => zero)
  have base' : ∃ n, Grows false [] d n := by
    obtain ⟨n, hn⟩ := base
    exact ⟨_, compose hn hd le_rfl⟩
  obtain ⟨e, he, postRead⟩ := readPrefix h L.reverse [] d base' (fun _ => zero.lift hd)
  obtain ⟨f, hf, ready⟩ := batch Finset.univ e 6
    (fun w (i : Fin m) => PairRead w (fun x => available x.1 x.2 (others h i)))
    (fun h₁ h₂ => h₁.lift h₂) (fun i _ w _ extension => by
      obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp (List.mem_finRange i)
      have revSplit : L.reverse = post.reverse ++ i :: pre.reverse := by
        change (List.finRange m).reverse = _
        simp [split, List.reverse_cons, List.append_assoc]
      have before := (((preRead pre i post split).lift he).lift extension)
      have after : PairRead w (fun x => available x.1 x.2 (members h (h i) post)) := by
        simpa [members, available_reverse] using (postRead post.reverse i pre.reverse revSplit).lift extension
      obtain ⟨z, hz, joined⟩ := combinePair before after
      refine ⟨z, hz, ?_⟩
      simpa only [List.nil_append, others_split h i split, available_append] using joined)
  have dsize : Grows false c d (6 * m) := by simpa [L] using hd
  have esize : Grows false d e (6 * m) := by simpa [L] using he
  have fsize : Grows false e f (m * 6) := by simpa using hf
  have ce : Grows false c e (12 * m) := compose dsize esize (by omega)
  exact ⟨f, compose ce fsize (by omega), fun i => ready i (Finset.mem_univ i)⟩

end FillingParity

namespace FillingParity

open PEqualNP CircuitLowerBounds FillingCircuit

theorem selectRead {m c} {f : Rails m → Bool × Bool}
    (ready : PairRead c f) (b : Bool) :
    Read railsInput c (fun x => pick (f x) b) := by
  cases b
  · exact ready.1
  · exact ready.2

def test {m : ℕ} (D : Circuit) (p q : Values m) : Bool :=
  D.eval (List.ofFn p ++ List.ofFn q)

def branch {m k : ℕ} (D : Circuit) (h : Hash m k) (a : Values k) (x : Rails m) : Bool :=
  test D (plus x.1 x.2 h a) (minus x.1 x.2 h a)

theorem buildBranch {m k c} (D : Circuit) (h : Hash m k) (a : Values k)
    (mono : MetaComplexity.Monotone2 D) (base : ∃ n, Grows false [] c n)
    (offers : ∀ i, PairRead c (fun x => available x.1 x.2 (others h i))) :
    ∃ e, Grows false c e (D.size + 2 * m) ∧ Read railsInput e (branch D h a) := by
  classical
  obtain ⟨d, hd, masks⟩ := batch Finset.univ c 2
    (fun w (i : Fin m) => PairRead w (fun x => (minus x.1 x.2 h a i, plus x.1 x.2 h a i)))
    (fun h₁ h₂ => h₁.lift h₂) (fun i _ w _ growth => by
      have valid : ∃ n, Grows false [] w n := by
        obtain ⟨n, hn⟩ := base
        exact ⟨_, compose hn growth le_rfl⟩
      have ready := (offers i).lift growth
      have permitted : PairRead w (fun x => (pick (available x.1 x.2 (others h i)) (a (h i)),
          pick (available x.1 x.2 (others h i)) (!(a (h i))))) :=
        ⟨selectRead ready _, selectRead ready _⟩
      exact andPair (railsRead i valid) permitted)
  let adjusted (x : Rails m) : Rails m := (plus x.1 x.2 h a, minus x.1 x.2 h a)
  have input (i : Fin (m + m)) : Read railsInput d (fun x => railsInput (adjusted x) i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [railsInput, Fin.addCases_left] using (masks j (Finset.mem_univ j)).2
    · simpa only [railsInput, Fin.addCases_right] using (masks j (Finset.mem_univ j)).1
  obtain ⟨e, he, reads⟩ := sim (@railsInput m) D.gates (monoOk.mpr mono) d
    (fun x => List.ofFn (railsInput (adjusted x))) (m + m)
    (by simp) (ofFnReads (fun x => railsInput (adjusted x)) input)
  refine ⟨e, compose hd he (by simp [Circuit.size]; omega), ?_⟩
  change Read railsInput e (fun x => test D (plus x.1 x.2 h a) (minus x.1 x.2 h a))
  simpa only [railsInput_list, test, adjusted, Circuit.eval, Circuit.wires, run] using
    reads D.output

noncomputable def hashValue {m k : ℕ} (D : Circuit) (h : Hash m k) (x : Rails m) : Bool :=
  Finset.univ.toList.any (fun a : Values k => branch D h a x)

theorem hash_true {m k : ℕ} (D : Circuit) (h : Hash m k) (x : Rails m) :
    hashValue D h x = true ↔ ∃ a : Values k, branch D h a x = true := by
  simp [hashValue, List.any_eq_true]

theorem buildHash {m k c} (D : Circuit) (h : Hash m k)
    (mono : MetaComplexity.Monotone2 D) (base : ∃ n, Grows false [] c n)
    (constants : PairRead c (fun _ : Rails m => neutral)) :
    ∃ e, Grows false c e (2 ^ k * (D.size + 2 * m + 1) + 18 * m) ∧
      Read railsInput e (hashValue D h) := by
  classical
  obtain ⟨d, hd, offers⟩ := sharedOffers h base constants
  obtain ⟨e, he, branches⟩ := batch Finset.univ d (D.size + 2 * m)
    (fun w (a : Values k) => Read railsInput w (branch D h a))
    (fun h₁ h₂ => h₁.lift h₂) (fun a _ w _ growth => by
      have valid : ∃ n, Grows false [] w n := by
        obtain ⟨n, hn⟩ := base
        exact ⟨_, compose (compose hn hd le_rfl) growth le_rfl⟩
      exact buildBranch D h a mono valid (fun i => (offers i).lift growth))
  let all : Finset (Values k) := Finset.univ
  have number : all.card = 2 ^ k := by
    simp [all]
  have no : Read railsInput e (fun _ : Rails m => false) := (constants.2.lift hd).lift he
  obtain ⟨f, hf, out⟩ := orList (@railsInput m) e all.toList (branch D h) no
    (fun a ha => branches a (Finset.mem_toList.mp ha))
  have esize : Grows false d e (2 ^ k * (D.size + 2 * m)) := by
    rw [← number]
    exact he
  have fsize : Grows false e f (2 ^ k) := by simpa [Finset.length_toList, number] using hf
  have ds : Grows false d f (2 ^ k * (D.size + 2 * m + 1)) :=
    compose esize fsize (by simp only [Nat.mul_add, Nat.mul_one]; exact le_rfl)
  exact ⟨f, compose hd ds (Nat.add_comm _ _).le, out⟩

theorem buildAll {m k c} (D : Circuit) (hs : List (Hash m k))
    (mono : MetaComplexity.Monotone2 D) (base : ∃ n, Grows false [] c n)
    (constants : PairRead c (fun _ : Rails m => neutral)) :
    ∃ e, Grows false c e (hs.length * (2 ^ k * (D.size + 2 * m + 1) + 18 * m + 1)) ∧
      Read railsInput e (fun x => hs.all (fun h => hashValue D h x)) := by
  induction hs generalizing c with
  | nil => exact ⟨c, idle c _, constants.1⟩
  | cons h tail ih =>
    obtain ⟨d, hd, head⟩ := buildHash D h mono base constants
    have valid : ∃ n, Grows false [] d n := by
      obtain ⟨n, hn⟩ := base
      exact ⟨_, compose hn hd le_rfl⟩
    obtain ⟨e, he, rest⟩ := ih valid (constants.lift hd)
    obtain ⟨f, hf, joined⟩ := andGate (head.lift he) rest
    refine ⟨f, compose hd (compose he hf le_rfl) ?_, joined⟩
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem test_mono {m : ℕ} (D : Circuit) (hm : MetaComplexity.Monotone2 D)
    {a b c d : Values m} (h₁ : ∀ i, a i ≤ c i) (h₂ : ∀ i, b i ≤ d i) :
    test D a b ≤ test D c d :=
  evalMono D hm (List.rel_append (inputs h₁) (inputs h₂))

end FillingParity

end PEqualNP.Outside.L_clb_886

open PEqualNP CircuitLowerBounds PEqualNP.Outside.L_clb_886 in
theorem PEqualNP.Outside.L_clb_886 :
    ∀ (m k S : ℕ) (g : (Fin m → Bool) → Bool) (D : PEqualNP.CircuitLowerBounds.Circuit),
      1 ≤ k →
      PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ S →
      (∀ z : Fin m → Bool, D.eval (List.ofFn z ++ List.ofFn (fun t : Fin m => !z t)) = g z) →
      ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 M ∧
        M.size ≤ (3 ^ k * k * Nat.clog 2 m + 1) *
            (2 ^ k * (S + 2 * m + 1) + 18 * m + 1) + 2 ∧
        ∀ p q : Fin m → Bool,
          (∀ t : Fin m, p t = true ∨ q t = true) →
          (Finset.univ.filter (fun t : Fin m => p t = true ∧ q t = true)).card ≤ k →
          (M.eval (List.ofFn p ++ List.ofFn q) = true ↔
            ∃ r : Fin m → Bool,
              (∀ t : Fin m, (r t = true → p t = true) ∧ (r t = false → q t = true)) ∧
              g r = true) := by
  intro m k S g D positive mono size agrees
  obtain ⟨hs, number, hits⟩ := FillingHash.perfect_family m k (by omega)
  obtain ⟨b, hb, yes⟩ := FillingCircuit.trueGate (t := false) (@FillingParity.railsInput m) []
  obtain ⟨c, hc, no⟩ := FillingCircuit.falseGate (@FillingParity.railsInput m) b
  have hc₂ : FillingCircuit.Grows false [] c 2 := FillingCircuit.compose hb hc (by decide)
  have constants : FillingParity.PairRead c (fun _ : FillingParity.Rails m => FillingParity.neutral) :=
    ⟨yes.lift hc, no⟩
  obtain ⟨e, he, out⟩ := FillingParity.buildAll D hs mono ⟨2, hc₂⟩ constants
  have cost : D.size + 2 * m + 1 ≤ S + 2 * m + 1 := by omega
  have mulcost := Nat.mul_le_mul_left (2 ^ k) cost
  have hashcost : 2 ^ k * (D.size + 2 * m + 1) + 18 * m + 1 ≤
      2 ^ k * (S + 2 * m + 1) + 18 * m + 1 := by omega
  have total := Nat.mul_le_mul_left hs.length hashcost
  obtain ⟨legal, length⟩ := (FillingCircuit.compose hc₂ he
    (show 2 + hs.length * (2 ^ k * (D.size + 2 * m + 1) + 18 * m + 1) ≤
        hs.length * (2 ^ k * (S + 2 * m + 1) + 18 * m + 1) + 2 by omega)).extract
  obtain ⟨index, eval⟩ := out
  refine ⟨⟨e, index⟩, FillingCircuit.monoOk.mp legal, ?_, ?_⟩
  · simpa only [Circuit.size, number] using length
  · intro p q present few
    have compute : (Circuit.mk e index).eval (List.ofFn p ++ List.ofFn q) =
        hs.all (fun h => FillingParity.hashValue D h (p,q)) := by
      simpa only [FillingParity.railsInput_list, FillingCircuit.run, Circuit.eval, Circuit.wires] using
        eval (p,q)
    rw [compute, List.all_eq_true]
    simp only [FillingParity.hash_true, FillingParity.branch]
    exact FillingParity.detects_fillings p q hs (FillingParity.test D) g
      (FillingParity.test_mono D mono) agrees present
      (hits (FillingParity.stars p q) few)
