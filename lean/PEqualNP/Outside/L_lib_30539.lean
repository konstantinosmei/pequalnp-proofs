import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30539

abbrev Graph := List (List ℕ)

def Included (n : ℕ) (G M : Graph) : Prop :=
  ∀ r < n, ∀ w ∈ G.getD r [], w ∈ M.getD r []

def OutDegree (n : ℕ) (M : Graph) : Prop :=
  ∀ r < n, (∀ w ∈ M.getD r [], w < n ∧ w ≠ r) ∧
    3 ≤ (M.getD r []).toFinset.card

def PairExists (first second : ℕ) (M : Graph) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = first ∧ q 0 = second ∧
    (∀ i, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j, p i ≠ q j)

def add (G : Graph) (r w : ℕ) : Graph := G.modify r (fun targets => w :: targets)

theorem add_included {n : ℕ} {G M : Graph} {r w : ℕ} (size : G.length = n)
    (old : Included n G M) (edge : w ∈ M.getD r []) : Included n (add G r w) M := by
  intro v bounded u present
  by_cases same : r = v
  · subst v
    have valid : r < G.length := by simpa only [size] using bounded
    have changed : (add G r w).getD r [] = w :: G.getD r [] := by
      simp only [add, List.getD_eq_getElem?_getD, List.getElem?_modify_eq,
        List.getElem?_eq_getElem valid, Option.getD_some]
      rfl
    rw [changed] at present
    rcases List.mem_cons.mp present with rfl | original
    · exact edge
    · exact old r bounded u original
  · have unchanged : (add G r w).getD v [] = G.getD v [] := by
      simp only [add, List.getD_eq_getElem?_getD, List.getElem?_modify_ne _ _ same]
    exact old v bounded u (unchanged ▸ present)

def closed (n : ℕ) (G : Graph) (zone root : ℕ) : Bool :=
  zone.testBit root && (List.range n).all fun v =>
    !(zone.testBit v) || (G.getD v []).any (fun w => decide (w < n) && zone.testBit w)

theorem walk_in_zone {n : ℕ} {G M : Graph} {zone root : ℕ} (incl : Included n G M)
    (bound : root < n) (legal : closed n G zone root = true) :
    ∃ p : ℕ → ℕ, p 0 = root ∧
      (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ (∀ i, zone.testBit (p i) = true) := by
  classical
  simp only [closed, Bool.and_eq_true, List.all_eq_true] at legal
  let State := {v : ℕ // v < n ∧ zone.testBit v = true}
  have follow (v : State) : ∃ w : State, w.val ∈ M.getD v.val [] := by
    have next := legal.2 v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at next
    obtain ⟨w, arc, fits, active⟩ := next
    exact ⟨⟨w, fits, active⟩, incl v.val v.property.1 w arc⟩
  let visit : ℕ → State := Nat.rec ⟨root, bound, legal.1⟩
    (fun _ v => Classical.choose (follow v))
  exact ⟨fun i => (visit i).val, rfl, fun i => Classical.choose_spec (follow (visit i)),
    fun i => (visit i).property.2⟩

theorem two_walks {n first second : ℕ} {G M : Graph} {left right : ℕ} (incl : Included n G M)
    (firstIn : first < n) (secondIn : second < n)
    (hasLeft : closed n G left first = true) (hasRight : closed n G right second = true)
    (disjoint : left &&& right = 0) : PairExists first second M := by
  obtain ⟨p, startsP, edgesP, containsP⟩ := walk_in_zone incl firstIn hasLeft
  obtain ⟨q, startsQ, edgesQ, containsQ⟩ := walk_in_zone incl secondIn hasRight
  refine ⟨p, q, startsP, startsQ, fun i => ⟨edgesP i, edgesQ i⟩, ?_⟩
  intro i j eq
  have bit := congrArg (fun n : ℕ => n.testBit (p i)) disjoint
  rw [Nat.testBit_and, containsP i, eq, containsQ j] at bit
  simp at bit

abbrev Node := ℕ × List ℕ

def check (n first second : ℕ) (data : ℕ → Option Node) : ℕ → Graph → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, G, index =>
    match data index with
    | none => false
    | some (r, args) =>
      if r = n then
        match args with
        | [left, right] => closed n G left first && (closed n G right second && (left &&& right == 0))
        | _ => false
      else
        decide (r < n) && (decide ((G.getD r []).toFinset.card < 3) &&
          (List.range n).all fun w =>
            if w = r ∨ w ∈ G.getD r [] then true
            else check n first second data fuel (add G r w) (args.getD w 0))

theorem sound {n first second : ℕ} (data : ℕ → Option Node) {M : Graph} (enough : OutDegree n M)
    (firstIn : first < n) (secondIn : second < n)
    {fuel : ℕ} {G : Graph} {index : ℕ} (size : G.length = n)
    (incl : Included n G M) (checked : check n first second data fuel G index = true) :
    PairExists first second M := by
  induction fuel generalizing G index with
  | zero => simp [check] at checked
  | succ fuel ih =>
    cases lookup : data index with
    | none => simp [check, lookup] at checked
    | some node =>
      obtain ⟨r, args⟩ := node
      simp only [check, lookup] at checked
      split at checked
      · cases args with
        | nil => simp at checked
        | cons left rest =>
          cases rest with
          | nil => simp at checked
          | cons right tail =>
            cases tail with
            | nil =>
              simp only [Bool.and_eq_true, beq_iff_eq] at checked
              exact two_walks incl firstIn secondIn checked.1 checked.2.1 checked.2.2
            | cons x tail => simp at checked
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
        obtain ⟨bounded, lacking, casesCover⟩ := checked
        obtain ⟨legal, full⟩ := enough r bounded
        have missing : ∃ w ∈ M.getD r [], w ∉ G.getD r [] := by
          by_contra! allPresent
          have subset : (M.getD r []).toFinset ⊆ (G.getD r []).toFinset := by
            simpa only [Finset.subset_iff, List.mem_toFinset] using allPresent
          have compare := Finset.card_le_card subset
          omega
        obtain ⟨w, inM, outG⟩ := missing
        obtain ⟨inside, distinct⟩ := legal w inM
        have subcase := casesCover w (List.mem_range.mpr inside)
        simp only [distinct, outG, or_self, ite_false] at subcase
        have size' : (add G r w).length = n := by simp only [add, List.length_modify, size]
        exact ih size' (add_included size incl inM) subcase

def base : Graph :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 7], [7, 8], [8, 9], [16, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [9, 10, 17], [9, 10], [0, 1]]

def data0 : Array Node := #[
  (19, [70997, 453290]),
  (19, [66388, 457771]),
  (19, [66384, 457775]),
  (19, [66368, 457791]),
  (19, [66432, 457791]),
  (19, [66304, 457791]),
  (19, [111915, 150228]),
  (19, [70484, 453675]),
  (19, [74580, 449579]),
  (19, [82772, 441387]),
  (19, [197376, 326719]),
  (9, [0, 0, 1, 0, 2, 0, 3, 4, 5, 0, 0, 6, 7, 8, 9, 0, 5, 10, 0]),
  (19, [70485, 453674]),
  (19, [70401, 453694]),
  (19, [337238, 187049]),
  (19, [70481, 453678]),
  (19, [337246, 170657]),
  (19, [70465, 453694]),
  (19, [70529, 453694]),
  (19, [71425, 321598]),
  (19, [337726, 6145]),
  (19, [345430, 178857]),
  (19, [201473, 322622]),
  (19, [332545, 59454]),
  (12, [13, 0, 0, 14, 15, 16, 17, 18, 13, 13, 19, 20, 0, 21, 14, 16, 13, 22, 23]),
  (19, [70405, 453690]),
  (19, [70457, 420870]),
  (19, [70449, 420870]),
  (19, [337670, 55353]),
  (19, [78649, 412678]),
  (19, [86841, 404486]),
  (19, [103217, 420870]),
  (12, [13, 0, 0, 26, 27, 27, 17, 18, 13, 13, 19, 28, 0, 29, 30, 31, 13, 22, 23]),
  (19, [337242, 187045]),
  (19, [70469, 453690]),
  (19, [70533, 453690]),
  (19, [71429, 321594]),
  (19, [78651, 18436]),
  (19, [86843, 10244]),
  (19, [201477, 322618]),
  (19, [332549, 59450]),
  (2, [25, 32, 0, 0, 0, 33, 34, 35, 25, 25, 36, 37, 25, 38, 37, 33, 25, 39, 40]),
  (19, [369962, 154325]),
  (19, [370474, 22741]),
  (19, [70485, 453802]),
  (19, [111403, 18644]),
  (19, [119595, 10452]),
  (19, [136021, 388266]),
]

def data1 : Array Node := #[
  (7, [43, 44, 45, 44, 45, 44, 45, 0, 0, 0, 44, 45, 43, 46, 45, 44, 47, 44, 44]),
  (19, [374058, 150229]),
  (5, [11, 12, 24, 12, 41, 0, 0, 0, 42, 48, 12, 12, 49, 12, 12, 12, 42, 12, 12]),
]

def certificate (i : Nat) : Option Node :=
  if i < 48 then
    data0[i - 0]?
  else
    data1[i - 48]?

def root : Nat := 50

theorem verified : check 19 8 11 certificate 4 base root = true := by decide +kernel

end PEqualNP.Outside.L_lib_30539

theorem PEqualNP.Outside.L_lib_30539 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 7], [7, 8], [8, 9], [16, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [9, 10, 17], [9, 10], [0, 1]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hypotheses
  exact L_lib_30539.sound (n := 19) (first := 8) (second := 11) L_lib_30539.certificate
    (fun v hv => (hypotheses v hv).2) (by decide) (by decide) rfl
    (fun v hv => (hypotheses v hv).1) L_lib_30539.verified
