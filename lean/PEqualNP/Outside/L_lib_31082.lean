import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31082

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

abbrev Pattern := ℕ × List (ℕ × ℕ)

def blueOf (n red : ℕ) : ℕ :=
  (2^n - 1) &&& ((2^n - 1) ^^^ red)

theorem blueAt {n red v : ℕ} (bound : v < n) :
    (blueOf n red).testBit v = !(red.testBit v) := by
  cases h : red.testBit v <;>
    simp [blueOf, Nat.testBit_and, Nat.testBit_xor, bound, h]

theorem colorsDisjoint (n red : ℕ) : red &&& blueOf n red = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases inRange : i < n
  · rw [blueAt inRange]
    cases red.testBit i <;> simp
  · simp [blueOf, Nat.testBit_and, Nat.testBit_xor, inRange]

def colorAt (n red v : ℕ) : ℕ := if red.testBit v then red else blueOf n red

def hasArc (n : ℕ) (G : Graph) (zone v : ℕ) : Bool :=
  (G.getD v []).any fun w => decide (w < n) && zone.testBit w

def needed (n : ℕ) (G : Graph) (red : ℕ) : List (ℕ × ℕ) :=
  (List.range n).filterMap fun v =>
    let zone := colorAt n red v
    if hasArc n G zone v then none else some (v, zone)

def validPattern (n first second : ℕ) (G : Graph) (p : Pattern) : Bool :=
  p.1.testBit first && (blueOf n p.1).testBit second && (p.2 == needed n G p.1)

def Matches (parts : List (ℕ × ℕ)) (choice : ℕ → ℕ) : Prop :=
  ∀ part ∈ parts, part.2.testBit (choice part.1) = true

theorem patternSeparates {n first second : ℕ} {G M : Graph} {p : Pattern}
    (base : Included n G M) (enough : OutDegree n M)
    (firstIn : first < n) (secondIn : second < n)
    {choice : ℕ → ℕ} (extra : ∀ r < n, choice r ∈ M.getD r [])
    (verified : validPattern n first second G p = true) (matched : Matches p.2 choice) :
    PairExists first second M := by
  obtain ⟨red, parts⟩ := p
  simp only [validPattern, Bool.and_eq_true, beq_iff_eq] at verified
  obtain ⟨⟨redStart, blueStart⟩, correct⟩ := verified
  subst parts
  have successor (v : ℕ) (bound : v < n) :
      hasArc n M (colorAt n red v) v = true := by
    cases h : hasArc n G (colorAt n red v) v with
    | true =>
      obtain ⟨w, present, hw⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨w, base v bound w present, hw⟩
    | false =>
      have required : (v,colorAt n red v) ∈ needed n G red := by
        apply List.mem_filterMap.mpr
        exact ⟨v, List.mem_range.mpr bound, by simp [h]⟩
      have present := extra v bound
      have inRange := ((enough v bound).1 (choice v) present).1
      exact List.any_eq_true.mpr ⟨choice v, present, by
        simp [inRange, matched _ required]⟩
  have onlyRed : closed n M red first = true := by
    rw [closed, Bool.and_eq_true]
    refine ⟨redStart, List.all_eq_true.mpr ?_⟩
    intro v present
    have bound := List.mem_range.mp present
    cases h : red.testBit v
    · simp
    · simpa [colorAt, h, hasArc] using successor v bound
  have onlyBlue : closed n M (blueOf n red) second = true := by
    rw [closed, Bool.and_eq_true]
    refine ⟨blueStart, List.all_eq_true.mpr ?_⟩
    intro v present
    have bound := List.mem_range.mp present
    rw [blueAt bound]
    cases h : red.testBit v
    · simpa [colorAt, h, hasArc] using successor v bound
    · simp
  exact two_walks (fun _ _ _ h => h) firstIn secondIn onlyRed onlyBlue (colorsDisjoint n red)

def maskOf (entries : List ℕ) : ℕ :=
  entries.foldr (fun i m => 2^i ||| m) 0

theorem in_maskOf (entries : List ℕ) (w : ℕ) :
    (maskOf entries).testBit w = true ↔ w ∈ entries := by
  induction entries with
  | nil => simp [maskOf]
  | cons x xs ih =>
    simp only [maskOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    rw [eq_comm (a := x) (b := w)]
    exact or_congr Iff.rfl ih

def choices (n : ℕ) (G : Graph) : List ℕ :=
  (List.range n).map fun r =>
    maskOf ((List.range n).filter fun w => decide (w ≠ r ∧ w ∉ G.getD r []))

def Fits (n : ℕ) (domain : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ v < n, (domain.getD v 0).testBit (f v) = true

theorem choices_length (n : ℕ) (G : Graph) : (choices n G).length = n := by
  simp [choices]

theorem chooseExtras {n : ℕ} {G M : Graph} (enough : OutDegree n M)
    (small : ∀ v < n, (G.getD v []).toFinset.card < 3) :
    ∃ f : ℕ → ℕ, (∀ v < n, f v ∈ M.getD v []) ∧ Fits n (choices n G) f := by
  classical
  have existsExtra (v : ℕ) (bound : v < n) : ∃ w ∈ M.getD v [], w ∉ G.getD v [] := by
    by_contra! allOld
    have covered : (M.getD v []).toFinset ⊆ (G.getD v []).toFinset := by
      simpa only [Finset.subset_iff, List.mem_toFinset] using allOld
    have cards := Finset.card_le_card covered
    have atLeast := (enough v bound).2
    have atMost := small v bound
    omega
  let f := fun v => if h : v < n then Classical.choose (existsExtra v h) else 0
  have chosen (v : ℕ) (h : v < n) :
      f v ∈ M.getD v [] ∧ f v ∉ G.getD v [] := by
    simpa [f, h] using Classical.choose_spec (existsExtra v h)
  refine ⟨f, fun v h => (chosen v h).1, ?_⟩
  intro v bounded
  have valid := (enough v bounded).1 (f v) (chosen v bounded).1
  have entry : (choices n G).getD v 0 =
      maskOf ((List.range n).filter fun w => decide (w ≠ v ∧ w ∉ G.getD v [])) := by
    simp [choices, List.getD_eq_getElem?_getD, bounded]
  rw [entry, in_maskOf]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨valid.1, valid.2, (chosen v bounded).2⟩



def contained (x y : ℕ) : Bool := (x &&& y) == x

private theorem contained_bit {x y i : ℕ} (check : contained x y = true)
    (present : x.testBit i = true) : y.testBit i = true := by
  have eq := congrArg (fun m : ℕ => m.testBit i) (beq_iff_eq.mp check)
  rwa [Nat.testBit_and, present, Bool.true_and] at eq

def forced (n : ℕ) (D : List ℕ) (parts : List (ℕ × ℕ)) (skip : ℕ) : Bool :=
  (List.range parts.length).all fun j =>
    let part := parts.getD j (0,0)
    decide (part.1 < n) && (j == skip || contained (D.getD part.1 0) part.2)

private theorem forced_matches {n : ℕ} {D : List ℕ} {parts : List (ℕ×ℕ)} {skip : ℕ}
    {f : ℕ → ℕ} (fits : Fits n D f) (checks : forced n D parts skip = true)
    (skipped : ∀ j < parts.length, j = skip →
      let part := parts.getD j (0,0)
      part.2.testBit (f part.1) = true) : Matches parts f := by
  intro part member
  obtain ⟨j, bound, equal⟩ := List.mem_iff_getElem.mp member
  have get : parts.getD j (0,0) = part := (List.getD_eq_getElem _ _ bound).trans equal
  have passed := List.all_eq_true.mp checks j (List.mem_range.mpr bound)
  rw [get] at passed
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at passed
  rcases passed.2 with skipHere | subset
  · simpa only [get] using skipped j bound skipHere
  · exact contained_bit subset (fits part.1 passed.1)

private theorem forced_all {n : ℕ} {D : List ℕ} {parts : List (ℕ×ℕ)} {f : ℕ → ℕ}
    (fits : Fits n D f) (checks : forced n D parts parts.length = true) : Matches parts f :=
  forced_matches fits checks (fun _ h eq => (h.ne eq).elim)

def removeBits (d mask : ℕ) : ℕ := d ^^^ (d &&& mask)

private theorem remove_keeps {d mask i : ℕ} (haveD : d.testBit i = true)
    (out : mask.testBit i = false) : (removeBits d mask).testBit i = true := by
  simp [removeBits, haveD, out]

private theorem changed_fits {n r : ℕ} {D : List ℕ} {f : ℕ → ℕ} {modify : ℕ → ℕ}
    (length : D.length = n) (inRange : r < n) (fits : Fits n D f)
    (kept : (modify (D.getD r 0)).testBit (f r) = true) : Fits n (D.modify r modify) f := by
  intro v bounded
  by_cases same : r = v
  · subst v
    have inside : r < D.length := by simpa [length] using inRange
    simpa [List.getD_eq_getElem?_getD, List.getElem?_modify_eq, List.getElem?_eq_getElem inside]
      using kept
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_modify_ne _ _ same] using fits v bounded

def pruneRule (n : ℕ) (D : List ℕ) (p : Pattern) (slot : ℕ) : Option (List ℕ) :=
  if slot < p.2.length then
    if forced n D p.2 slot then
      let part := p.2.getD slot (0,0)
      some (D.modify part.1 (fun d => removeBits d part.2))
    else none
  else none

theorem prune_preserves {n : ℕ} {D newD : List ℕ} {p : Pattern} {slot : ℕ} {f : ℕ → ℕ}
    (length : D.length = n) (fit : Fits n D f) (notMatched : ¬ Matches p.2 f)
    (checked : pruneRule n D p slot = some newD) :
    newD.length = n ∧ Fits n newD f := by
  by_cases inSlot : slot < p.2.length
  · by_cases allowed : forced n D p.2 slot = true
    · simp only [pruneRule, inSlot, allowed, ite_true, Option.some.injEq] at checked
      subst newD
      refine ⟨by simp [length], ?_⟩
      let part := p.2.getD slot (0,0)
      have here := List.all_eq_true.mp allowed slot (List.mem_range.mpr inSlot)
      have inRange : part.1 < n := by
        simpa [part, Bool.and_eq_true] using here
      have outside : part.2.testBit (f part.1) = false := by
        cases test : part.2.testBit (f part.1)
        · rfl
        · exact (notMatched (forced_matches fit allowed (by
            intro j _ eq
            subst j
            exact test))).elim
      have restrict := remove_keeps (fit part.1 inRange) outside
      exact changed_fits (modify := fun d => removeBits d part.2) length inRange fit restrict
    · simp [pruneRule, inSlot, allowed] at checked
  · simp [pruneRule, inSlot] at checked

def pruneSteps (n : ℕ) (patterns : ℕ → Option Pattern) :
    List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | [], D => some D
  | (rule,slot) :: tail, D => do
    let p ← patterns rule
    let smaller ← pruneRule n D p slot
    pruneSteps n patterns tail smaller

theorem steps_preserve {n : ℕ} {patterns : ℕ → Option Pattern} {f : ℕ → ℕ}
    (noMatch : ∀ i p, patterns i = some p → ¬ Matches p.2 f)
    {steps : List (ℕ×ℕ)} {D newD : List ℕ}
    (length : D.length = n) (fit : Fits n D f)
    (checked : pruneSteps n patterns steps D = some newD) :
    newD.length = n ∧ Fits n newD f := by
  induction steps generalizing D newD with
  | nil =>
    simp only [pruneSteps, Option.some.injEq] at checked
    exact checked ▸ ⟨length, fit⟩
  | cons step tail ih =>
    obtain ⟨rule,slot⟩ := step
    cases p : patterns rule with
    | none => simp [pruneSteps, p] at checked
    | some pattern =>
      cases found : pruneRule n D pattern slot with
      | none => simp [pruneSteps, p, found] at checked
      | some next =>
        have properties := prune_preserves length fit (noMatch _ _ p) found
        apply ih properties.1 properties.2
        simpa [pruneSteps, p, found] using checked

abbrev Block := List (ℕ×ℕ) × List ℕ

def checkBoxes (n : ℕ) (patterns : ℕ → Option Pattern) (program : ℕ → Option Block) :
    ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, D, i =>
    match program i with
    | none => false
    | some (steps, next) =>
      match pruneSteps n patterns steps D with
      | none => false
      | some refined =>
        match next with
        | [rule] =>
          match patterns rule with
          | none => false
          | some pattern => forced n refined pattern.2 pattern.2.length
        | [row,mask,no,yes] => decide (row < n) &&
          (checkBoxes n patterns program fuel (refined.modify row (fun d => removeBits d mask)) no &&
           checkBoxes n patterns program fuel (refined.modify row (fun d => d &&& mask)) yes)
        | _ => false

theorem checkedBoxes_contradiction {n : ℕ} {patterns : ℕ → Option Pattern}
    {program : ℕ → Option Block} {f : ℕ → ℕ}
    (noMatch : ∀ i p, patterns i = some p → ¬ Matches p.2 f)
    {fuel i : ℕ} {D : List ℕ} (length : D.length = n) (fit : Fits n D f)
    (checked : checkBoxes n patterns program fuel D i = true) : False := by
  induction fuel generalizing i D with
  | zero => simp [checkBoxes] at checked
  | succ fuel ih =>
    cases h : program i with
    | none => simp [checkBoxes, h] at checked
    | some node =>
      obtain ⟨steps, next⟩ := node
      cases evaluated : pruneSteps n patterns steps D with
      | none => simp [checkBoxes, h, evaluated] at checked
      | some refined =>
        obtain ⟨len, restricted⟩ := steps_preserve noMatch length fit evaluated
        simp only [checkBoxes, h, evaluated] at checked
        rcases next with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
        · contradiction
        · cases found : patterns a with
          | none => simp [found] at checked
          | some p =>
            exact noMatch a p found (forced_all restricted (by simpa [found] using checked))
        · contradiction
        · contradiction
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
          obtain ⟨bounded, no, yes⟩ := checked
          cases choice : b.testBit (f a)
          · have preserved := changed_fits (modify := fun d => removeBits d b) len bounded restricted
              (remove_keeps (restricted a bounded) choice)
            exact ih (by simp [len]) preserved no
          · have preserved := changed_fits (modify := fun d => d &&& b) len bounded restricted (by
              rw [Nat.testBit_and, restricted a bounded, choice]
              rfl)
            exact ih (by simp [len]) preserved yes
        · contradiction



def baseGraph : Graph :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]

def patternData0 : Array Pattern := #[
  (0x2aaaaaaab, [(33, 0x2aaaaaaab), (35, 0xd55555554)]),
  (0xaaaaaaab, [(31, 0xaaaaaaab), (35, 0xf55555554)]),
  (0x2aaaaaab, [(29, 0x2aaaaaab), (35, 0xfd5555554)]),
  (0xaaaaaab, [(27, 0xaaaaaab), (35, 0xff5555554)]),
  (0x2aaaaab, [(25, 0x2aaaaab), (35, 0xffd555554)]),
  (0xaaaaab, [(23, 0xaaaaab), (35, 0xfff555554)]),
  (0xaaaab, [(19, 0xaaaab), (35, 0xffff55554)]),
  (0x2aaab, [(17, 0x2aaab), (35, 0xffffd5554)]),
  (0xaaab, [(15, 0xaaab), (35, 0xfffff5554)]),
  (0x2aab, [(13, 0x2aab), (35, 0xfffffd554)]),
  (0x1555, [(12, 0x1555)]),
  (0x1557, [(12, 0x1557), (35, 0xfffffeaa8)]),
  (0x2aaaaafff, [(33, 0x2aaaaafff), (35, 0xd55555000)]),
  (0xaaaaafff, [(31, 0xaaaaafff), (35, 0xf55555000)]),
  (0x2aaaafff, [(29, 0x2aaaafff), (35, 0xfd5555000)]),
  (0xaaaafff, [(27, 0xaaaafff), (35, 0xff5555000)]),
  (0x40aaaafff, [(27, 0x40aaaafff), (35, 0xbf5555000)]),
  (0xc0aaaafff, [(27, 0xc0aaaafff), (33, 0x3f5555000)]),
  (0xcaaaabfff, [(31, 0xcaaaabfff), (33, 0x355554000)]),
  (0xf0aaabfff, [(27, 0xf0aaabfff), (31, 0xf5554000)]),
  (0x2aaafff, [(25, 0x2aaafff), (35, 0xffd555000)]),
  (0x402aaafff, [(25, 0x402aaafff), (35, 0xbfd555000)]),
  (0x400aaafff, [(23, 0x400aaafff), (35, 0xbff555000)]),
  (0x52aaaafff, [(29, 0x52aaaafff), (35, 0xad5555000)]),
  (0xff0aabfff, [(23, 0xff0aabfff), (27, 0xf554000)]),
  (0x4000aafff, [(19, 0x4000aafff), (35, 0xbfff55000)]),
  (0xf000abfff, [(19, 0xf000abfff), (31, 0xfff54000)]),
  (0xff00abfff, [(19, 0xff00abfff), (27, 0xff54000)]),
  (0x55542afff, [(17, 0x55542afff), (35, 0xaaabd5000)]),
  (0xafff, [(15, 0xafff), (35, 0xfffff5000)]),
  (0xffffcbfff, [(15, 0xffffcbfff), (17, 0x34000)]),
  (0x2fff, [(13, 0x2fff), (35, 0xfffffd000)]),
]

def patternData1 : Array Pattern := #[
  (0xffcaabfff, [(23, 0xffcaabfff), (25, 0x3554000)]),
  (0xfffff3fff, [(13, 0xfffff3fff), (15, 0xc000)]),
  (0xcaaaaaaaf, [(31, 0xcaaaaaaaf), (33, 0x355555550)]),
  (0xfffc2afff, [(17, 0xfffc2afff), (21, 0x3d5000)]),
  (0xffff2afff, [(17, 0xffff2afff), (19, 0xd5000)]),
  (0xf5554bfff, [(15, 0xf5554bfff), (31, 0xaaab4000)]),
  (0xf2aaaafff, [(29, 0xf2aaaafff), (31, 0xd5555000)]),
  (0xf2aaaaaab, [(29, 0xf2aaaaaab), (31, 0xd5555554)]),
  (0xffffcafff, [(15, 0xffffcafff), (17, 0x35000)]),
  (0x2aaaa3fff, [(13, 0x2aaaa3fff), (33, 0x2aaaa3fff), (35, 0xd5555c000)]),
  (0x502aabfff, [(25, 0x502aabfff), (35, 0xafd554000)]),
  (0xfffff2fff, [(13, 0xfffff2fff), (15, 0xd000)]),
  (0x540001555, [(12, 0x540001555)]),
  (0xc00001fff, [(12, 0xc00001fff), (33, 0x3ffffe000)]),
  (0xaaaaa1555, [(12, 0xaaaaa1555), (34, 0x55555eaaa)]),
  (0x555501555, [(12, 0x555501555)]),
  (0x555541555, [(12, 0x555541555)]),
  (0x555551555, [(12, 0x555551555)]),
  (0xaaaaaaaaf, [(34, 0x555555550)]),
  (0x800aabfff, [(23, 0x800aabfff), (34, 0x7ff554000)]),
  (0x80000bfff, [(15, 0x80000bfff), (34, 0x7ffff4000)]),
  (0xaaaaaaaab, [(34, 0x555555554)]),
  (0xeaaaabfff, [(32, 0x155554000)]),
  (0x8aaaabfff, [(31, 0x8aaaabfff), (34, 0x755554000)]),
  (0x82aaabfff, [(29, 0x82aaabfff), (34, 0x7d5554000)]),
  (0x80aaabfff, [(27, 0x80aaabfff), (34, 0x7f5554000)]),
  (0xfaaaabfff, [(30, 0x55554000)]),
  (0x8002abfff, [(21, 0x8002abfff), (34, 0x7ffd54000)]),
  (0xf802abfff, [(21, 0xf802abfff), (30, 0x7fd54000)]),
  (0x9aaaabfff, [(30, 0x655554000), (32, 0x9aaaabfff), (34, 0x655554000)]),
  (0xe2aaabfff, [(29, 0xe2aaabfff), (32, 0x1d5554000)]),
  (0xe00aabfff, [(23, 0xe00aabfff), (32, 0x1ff554000)]),
]

def patternData2 : Array Pattern := #[
  (0xeaaaaaaaf, [(32, 0x155555550)]),
  (0x92aaabfff, [(29, 0x92aaabfff), (32, 0x92aaabfff), (34, 0x6d5554000)]),
  (0x8000abfff, [(19, 0x8000abfff), (34, 0x7fff54000)]),
  (0x8400abfff, [(19, 0x8400abfff), (30, 0x8400abfff), (34, 0x7bff54000)]),
  (0xfeaa2bfff, [(17, 0xfeaa2bfff), (28, 0x155d4000)]),
  (0x96aaabfff, [(28, 0x695554000), (32, 0x96aaabfff), (34, 0x695554000)]),
  (0x86aaabfff, [(28, 0x795554000), (30, 0x86aaabfff), (34, 0x795554000)]),
  (0xffaaabfff, [(26, 0x5554000)]),
  (0xff8aabfff, [(23, 0xff8aabfff), (26, 0x7554000)]),
  (0x95aaabfff, [(26, 0x6a5554000), (32, 0x95aaabfff), (34, 0x6a5554000)]),
  (0xff82abfff, [(21, 0xff82abfff), (26, 0x7d54000)]),
  (0x801aabfff, [(22, 0x7fe554000), (24, 0x801aabfff), (34, 0x7fe554000)]),
  (0x956aabfff, [(24, 0x6a9554000), (32, 0x956aabfff), (34, 0x6a9554000)]),
  (0xfffa8bfff, [(15, 0xfffa8bfff), (22, 0x574000)]),
  (0x87feabfff, [(20, 0x780154000), (30, 0x87feabfff), (34, 0x780154000)]),
  (0xfffe2bfff, [(17, 0xfffe2bfff), (20, 0x1d4000)]),
  (0x800003fff, [(13, 0x800003fff), (34, 0x7ffffc000)]),
  (0x4aaaa1555, [(12, 0x4aaaa1555), (31, 0x4aaaa1555)]),
  (0xfe2aabfff, [(25, 0xfe2aabfff), (28, 0x1d554000)]),
  (0xffffaaaaf, [(18, 0x55550)]),
  (0xf00001fff, [(12, 0xf00001fff), (31, 0xffffe000)]),
  (0xaaaaa9557, [(12, 0xaaaaa9557), (34, 0x555556aa8)]),
  (0xa8000bfff, [(15, 0xa8000bfff), (34, 0x57fff4000)]),
  (0x81aaabfff, [(26, 0x7e5554000), (28, 0x81aaabfff), (34, 0x7e5554000)]),
  (0xf8aaabfff, [(27, 0xf8aaabfff), (30, 0x75554000)]),
  (0xfa2aabfff, [(25, 0xfa2aabfff), (30, 0x5d554000)]),
  (0xfcaaaafff, [(27, 0xfcaaaafff), (29, 0x35555000)]),
  (0xaaaaa9555, [(12, 0xaaaaa9555), (34, 0x555556aaa)]),
  (0xea2aabfff, [(25, 0xea2aabfff), (32, 0x15d554000)]),
  (0xeaaaaaaab, [(32, 0x155555554)]),
  (0x157f, [(12, 0x157f), (35, 0xfffffea80)]),
  (0xf80001fff, [(12, 0xf80001fff), (30, 0x7fffe000)]),
]

def patternData3 : Array Pattern := #[
  (0x55400000f, [(3, 0x55400000f), (35, 0xaabfffff0)]),
  (0x2aaaaaa8f, [(3, 0x2aaaaaa8f), (33, 0x2aaaaaa8f), (35, 0xd55555570)]),
  (0xaa800000f, [(3, 0xaa800000f), (34, 0x557fffff0)]),
  (0x3, [(1, 0x3), (35, 0xffffffffc)]),
  (0x2aaaaaabd, [(1, 0xd55555542), (33, 0x2aaaaaabd)]),
  (0xaaaaaaa03, [(1, 0xaaaaaaa03), (34, 0x5555555fc)]),
  (0xaaaaaaaa3, [(1, 0xaaaaaaaa3), (34, 0x55555555c)]),
  (0x2aaaaaaad, [(1, 0xd55555552), (33, 0x2aaaaaaad)]),
  (0xe000017ff, [(12, 0xe000017ff), (32, 0x1ffffe800)]),
  (0x52aaaaffd, [(1, 0xad5555002), (29, 0x52aaaaffd)]),
  (0xfe554bfff, [(15, 0xfe554bfff), (26, 0xfe554bfff), (28, 0x1aab4000)]),
  (0xfeaa8bfff, [(15, 0xfeaa8bfff), (28, 0x15574000)]),
  (0x50aaaaafd, [(1, 0xaf5555502), (27, 0x50aaaaafd)]),
  (0xfaaaaabff, [(30, 0x55555400)]),
  (0xcaaaaaaff, [(31, 0xcaaaaaaff), (33, 0x355555500)]),
  (0xfeaaaafff, [(28, 0x15555000)]),
  (0xfeaaaaaab, [(28, 0x15555554)]),
  (0xfaaaaaabf, [(30, 0x55555540)]),
  (0xf4aaaaaff, [(27, 0xf4aaaaaff), (31, 0xb5555500)]),
  (0xffeaabfff, [(24, 0x1554000)]),
  (0xfe4aabfff, [(23, 0xfe4aabfff), (26, 0xfe4aabfff), (28, 0x1b554000)]),
  (0xfffeaaaff, [(20, 0x155500)]),
  (0xfcaaaabff, [(27, 0xfcaaaabff), (29, 0x35555400)]),
  (0xfaaaaaaaf, [(30, 0x55555550)]),
  (0xf54aaaaaf, [(23, 0xf54aaaaaf), (31, 0xab555550)]),
  (0xf4aaaaaab, [(27, 0xf4aaaaaab), (31, 0xb5555554)]),
  (0xf94aabfff, [(23, 0xf94aabfff), (28, 0xf94aabfff), (30, 0x6b554000)]),
  (0xff90abfff, [(19, 0xff90abfff), (24, 0xff90abfff), (26, 0x6f54000)]),
  (0xcaaaaaaab, [(31, 0xcaaaaaaab), (33, 0x355555554)]),
  (0x55554bfff, [(15, 0x55554bfff), (35, 0xaaaab4000)]),
  (0xfffaabfff, [(22, 0x554000)]),
  (0xffaaaafff, [(26, 0x5555000)]),
]

def patternData4 : Array Pattern := #[
  (0xfaaaaaaab, [(30, 0x55555554)]),
  (0xe552abfff, [(21, 0xe552abfff), (30, 0xe552abfff), (32, 0x1aad54000)]),
  (0xfaa0abfff, [(19, 0xfaa0abfff), (30, 0x55f54000)]),
  (0xeaa2abfff, [(21, 0xeaa2abfff), (32, 0x155d54000)]),
  (0xffaaaaabf, [(26, 0x5555540)]),
  (0xfea2abfff, [(21, 0xfea2abfff), (28, 0x15d54000)]),
  (0xfcaaaaabf, [(27, 0xfcaaaaabf), (29, 0x35555540)]),
  (0xe554abfff, [(19, 0xe554abfff), (30, 0xe554abfff), (32, 0x1aab54000)]),
  (0xfffeaaaab, [(20, 0x155554)]),
  (0xff2aaaaab, [(25, 0xff2aaaaab), (27, 0xd555554)]),
  (0xffaaaaaaf, [(26, 0x5555550)]),
  (0xc2aaaaabf, [(29, 0xc2aaaaabf), (33, 0x3d5555540)]),
  (0xff4aabfff, [(23, 0xff4aabfff), (27, 0xb554000)]),
  (0xfcaaaaaab, [(27, 0xfcaaaaaab), (29, 0x35555554)]),
  (0xfd4aabfff, [(23, 0xfd4aabfff), (29, 0x2b554000)]),
  (0xff4aaafff, [(23, 0xff4aaafff), (27, 0xb555000)]),
  (0xfaa2abfff, [(21, 0xfaa2abfff), (30, 0x55d54000)]),
  (0xfe8aabfff, [(23, 0xfe8aabfff), (28, 0x17554000)]),
  (0x2aa8abfff, [(19, 0x2aa8abfff), (33, 0x2aa8abfff), (35, 0xd55754000)]),
  (0xfaa8abfff, [(19, 0xfaa8abfff), (30, 0x55754000)]),
  (0xfa94abfff, [(19, 0xfa94abfff), (24, 0xfa94abfff), (30, 0x56b54000)]),
  (0x955553fff, [(13, 0x955553fff), (32, 0x955553fff), (34, 0x6aaaac000)]),
  (0xfe1003fff, [(13, 0xfe1003fff), (24, 0xfe1003fff), (28, 0x1effc000)]),
  (0x1fff, [(12, 0x1fff), (35, 0xfffffe000)]),
  (0x800001fff, [(12, 0x800001fff), (34, 0x7ffffe000)]),
  (0xfe00017ff, [(12, 0xfe00017ff), (28, 0x1fffe800)]),
  (0xff00017ff, [(12, 0xff00017ff), (27, 0xfffe800)]),
  (0x552aab555, [(11, 0xaad554aaa), (25, 0x552aab555)]),
  (0x55400b555, [(11, 0xaabff4aaa), (15, 0x55400b555)]),
  (0xaaaaab555, [(11, 0x555554aaa), (34, 0x555554aaa)]),
  (0x555003555, [(11, 0xaaaffcaaa), (13, 0x555003555)]),
  (0x555003d55, [(9, 0xaaaffc2aa), (13, 0x555003d55)]),
]

def patternData5 : Array Pattern := #[
  (0x5555500ff, [(7, 0x5555500ff), (35, 0xaaaaaff00)]),
  (0xaaaaaab55, [(7, 0x5555554aa), (34, 0x5555554aa)]),
  (0xc000000ff, [(7, 0xc000000ff), (33, 0x3ffffff00)]),
  (0x4aaaaa8ff, [(7, 0x4aaaaa8ff), (31, 0x4aaaaa8ff), (35, 0xb55555700)]),
  (0xc000017ff, [(12, 0xc000017ff), (33, 0x3ffffe800)]),
  (0xffcaaafff, [(23, 0xffcaaafff), (25, 0x3555000)]),
  (0xcaaaa80ff, [(7, 0xcaaaa80ff), (31, 0xcaaaa80ff), (33, 0x355557f00)]),
  (0xcaaaaa8ff, [(7, 0xcaaaaa8ff), (31, 0xcaaaaa8ff), (33, 0x355555700)]),
  (0x52aaabf55, [(7, 0xad55540aa), (29, 0x52aaabf55)]),
  (0xfe00000ff, [(7, 0xfe00000ff), (28, 0x1fffff00)]),
  (0xa800000ff, [(7, 0xa800000ff), (34, 0x57fffff00)]),
  (0xaaabf55, [(7, 0xff55540aa), (27, 0xaaabf55)]),
  (0x40aaabf55, [(7, 0xbf55540aa), (27, 0x40aaabf55)]),
  (0x50aaabf55, [(7, 0xaf55540aa), (27, 0x50aaabf55)]),
  (0x54aaabf55, [(7, 0xab55540aa), (27, 0x54aaabf55)]),
  (0x5554abf55, [(7, 0xaaab540aa), (19, 0x5554abf55)]),
  (0xa000abf55, [(7, 0x5fff540aa), (19, 0xa000abf55), (34, 0x5fff540aa)]),
  (0x55554bf55, [(7, 0xaaaab40aa), (15, 0x55554bf55)]),
  (0xaaaaaad55, [(9, 0x5555552aa), (34, 0x5555552aa)]),
  (0xfc000155f, [(12, 0xfc000155f), (29, 0x3fffeaa0)]),
  (0xff000155f, [(12, 0xff000155f), (27, 0xfffeaa0)]),
  (0xffffc157f, [(12, 0xffffc157f), (17, 0x3ea80)]),
  (0x555553d55, [(9, 0xaaaaac2aa), (13, 0x555553d55)]),
  (0xffffc155f, [(12, 0xffffc155f), (17, 0x3eaa0)]),
  (0x554003f55, [(7, 0xaabffc0aa), (13, 0x554003f55)]),
  (0xf55, [(7, 0xffffff0aa), (11, 0xf55)]),
  (0xd55, [(9, 0xffffff2aa), (11, 0xd55)]),
  (0xd5, [(5, 0xfffffff2a), (7, 0xd5)]),
  (0x35, [(3, 0xfffffffca), (5, 0x35)]),
  (0xeaaaaaaa3, [(1, 0xeaaaaaaa3), (32, 0x15555555c)]),
  (0xf0000155f, [(12, 0xf0000155f), (31, 0xffffeaa0)]),
  (0xffe02bfff, [(17, 0xffe02bfff), (24, 0x1fd4000)]),
]

def patternData6 : Array Pattern := #[
  (0xfff8abfff, [(19, 0xfff8abfff), (22, 0x754000)]),
  (0x802aabfff, [(25, 0x802aabfff), (34, 0x7fd554000)]),
  (0xe4aaabfff, [(27, 0xe4aaabfff), (30, 0xe4aaabfff), (32, 0x1b5554000)]),
  (0xa8aaabfff, [(27, 0xa8aaabfff), (34, 0x575554000)]),
  (0xa80aabfff, [(23, 0xa80aabfff), (34, 0x57f554000)]),
  (0x9552abfff, [(21, 0x9552abfff), (32, 0x9552abfff), (34, 0x6aad54000)]),
  (0x95552bfff, [(17, 0x95552bfff), (32, 0x95552bfff), (34, 0x6aaad4000)]),
  (0xffea2bfff, [(17, 0xffea2bfff), (24, 0x15d4000)]),
  (0x94aaabfff, [(27, 0x94aaabfff), (32, 0x94aaabfff), (34, 0x6b5554000)]),
  (0xffe8abfff, [(19, 0xffe8abfff), (24, 0x1754000)]),
  (0xfffaaaabf, [(22, 0x555540)]),
  (0xa954abfff, [(19, 0xa954abfff), (28, 0xa954abfff), (34, 0x56ab54000)]),
  (0xf954abfff, [(19, 0xf954abfff), (28, 0xf954abfff), (30, 0x6ab54000)]),
  (0xe8aaabfff, [(27, 0xe8aaabfff), (32, 0x175554000)]),
  (0xe5552bfff, [(17, 0xe5552bfff), (30, 0xe5552bfff), (32, 0x1aaad4000)]),
  (0xaaaa8bfff, [(15, 0xaaaa8bfff), (34, 0x555574000)]),
  (0xaa002bfff, [(17, 0xaa002bfff), (34, 0x55ffd4000)]),
  (0xaaaaa3fff, [(13, 0xaaaaa3fff), (34, 0x55555c000)]),
  (0xe8002bfff, [(17, 0xe8002bfff), (32, 0x17ffd4000)]),
  (0xf8002bfff, [(17, 0xf8002bfff), (30, 0x7ffd4000)]),
  (0xf8000bfff, [(15, 0xf8000bfff), (30, 0x7fff4000)]),
  (0xe9554bfff, [(15, 0xe9554bfff), (28, 0xe9554bfff), (32, 0x16aab4000)]),
  (0x2aaaa955f, [(12, 0x2aaaa955f), (33, 0x2aaaa955f), (35, 0xd55556aa0)]),
  (0x91aaabfff, [(26, 0x6e5554000), (28, 0x91aaabfff), (32, 0x91aaabfff), (34, 0x6e5554000)]),
  (0x4aaaaaafd, [(1, 0xb55555502), (31, 0x4aaaaaafd)]),
  (0x4aaaaaabd, [(1, 0xb55555542), (31, 0x4aaaaaabd)]),
  (0x4aaaaaaad, [(1, 0xb55555552), (31, 0x4aaaaaaad)]),
  (0x555550003, [(1, 0x555550003), (35, 0xaaaaafffc)]),
  (0x2aaaaaaa3, [(1, 0x2aaaaaaa3), (33, 0x2aaaaaaa3), (35, 0xd5555555c)]),
  (0xaaaaaaa3, [(1, 0xaaaaaaa3), (31, 0xaaaaaaa3), (35, 0xf5555555c)]),
  (0xff02aafff, [(21, 0xff02aafff), (27, 0xfd55000)]),
  (0x5552aaaab, [(21, 0x5552aaaab), (35, 0xaaad55554)]),
]

def patternData7 : Array Pattern := #[
  (0xfff2aafff, [(21, 0xfff2aafff), (23, 0xd55000)]),
  (0xf2aaaabff, [(29, 0xf2aaaabff), (31, 0xd5555400)]),
  (0xf2aaaaaff, [(29, 0xf2aaaaaff), (31, 0xd5555500)]),
  (0xffcaaabff, [(23, 0xffcaaabff), (25, 0x3555400)]),
  (0xff2aaabff, [(25, 0xff2aaabff), (27, 0xd555400)]),
  (0xfc0aaaaaf, [(23, 0xfc0aaaaaf), (29, 0x3f555550)]),
  (0x872aabfff, [(25, 0x872aabfff), (27, 0x78d554000), (30, 0x872aabfff), (34, 0x78d554000)]),
  (0xfc0001fff, [(12, 0xfc0001fff), (29, 0x3fffe000)]),
  (0xfff8003ff, [(9, 0xfff8003ff), (22, 0x7ffc00)]),
  (0xe000000ff, [(7, 0xe000000ff), (32, 0x1ffffff00)]),
  (0xe0000000f, [(3, 0xe0000000f), (32, 0x1fffffff0)]),
  (0xf8000000f, [(3, 0xf8000000f), (30, 0x7ffffff0)]),
  (0xaaaaaaaad, [(1, 0x555555552), (34, 0x555555552)]),
  (0x72aaaaaad, [(1, 0x8d5555552), (29, 0x72aaaaaad), (31, 0x8d5555552)]),
  (0xc2aaaaaad, [(1, 0x3d5555552), (29, 0xc2aaaaaad), (33, 0x3d5555552)]),
  (0xff00aabff, [(19, 0xff00aabff), (27, 0xff55400)]),
  (0xfd50aaaff, [(19, 0xfd50aaaff), (29, 0x2af55500)]),
  (0xfffcaabff, [(19, 0xfffcaabff), (21, 0x355400)]),
  (0xfffc2abff, [(17, 0xfffc2abff), (21, 0x3d5400)]),
  (0xffff2abff, [(17, 0xffff2abff), (19, 0xd5400)]),
  (0xfc000aaff, [(15, 0xfc000aaff), (29, 0x3fff5500)]),
  (0xff000abff, [(15, 0xff000abff), (27, 0xfff5400)]),
  (0xfd554aaff, [(15, 0xfd554aaff), (29, 0x2aab5500)]),
  (0xffffcabff, [(15, 0xffffcabff), (17, 0x35400)]),
  (0xffc000bff, [(11, 0xffc000bff), (25, 0x3fff400)]),
  (0xfff000bff, [(11, 0xfff000bff), (23, 0xfff400)]),
  (0xffff00bff, [(11, 0xffff00bff), (19, 0xff400)]),
  (0xffffc0bff, [(11, 0xffffc0bff), (17, 0x3f400)]),
  (0xfffff0fff, [(11, 0xfffff0fff), (15, 0xf000)]),
  (0xffffc2bff, [(13, 0xffffc2bff), (17, 0x3d400)]),
  (0xffffc03ff, [(9, 0xffffc03ff), (17, 0x3fc00)]),
  (0x7caaaaaad, [(1, 0x835555552), (27, 0x7caaaaaad), (29, 0x835555552)]),
]

def patternData8 : Array Pattern := #[
  (0xcaaaaa003, [(1, 0xcaaaaa003), (31, 0xcaaaaa003), (33, 0x355555ffc)]),
  (0xcaaaaaaa3, [(1, 0xcaaaaaaa3), (31, 0xcaaaaaaa3), (33, 0x35555555c)]),
  (0xffcaaaaff, [(23, 0xffcaaaaff), (25, 0x3555500)]),
  (0xff2aaaaff, [(25, 0xff2aaaaff), (27, 0xd555500)]),
  (0xd540aaaab, [(19, 0xd540aaaab), (33, 0x2abf55554)]),
  (0xfffcaaaff, [(19, 0xfffcaaaff), (21, 0x355500)]),
  (0xd5542aaab, [(17, 0xd5542aaab), (33, 0x2aabd5554)]),
  (0xffffcaaff, [(15, 0xffffcaaff), (17, 0x35500)]),
  (0xfc00002bf, [(9, 0xfc00002bf), (29, 0x3ffffd40)]),
  (0xff00002ff, [(9, 0xff00002ff), (27, 0xffffd00)]),
  (0xffc0002ff, [(9, 0xffc0002ff), (25, 0x3fffd00)]),
  (0xff0aaaaaf, [(23, 0xff0aaaaaf), (27, 0xf555550)]),
  (0xff0aaaaab, [(23, 0xff0aaaaab), (27, 0xf555554)]),
  (0xd54aaaaab, [(23, 0xd54aaaaab), (33, 0x2ab555554)]),
  (0xffcaaaaaf, [(23, 0xffcaaaaaf), (25, 0x3555550)]),
  (0xffffc02ff, [(9, 0xffffc02ff), (17, 0x3fd00)]),
  (0x402aabffd, [(1, 0xbfd554002), (25, 0x402aabffd)]),
  (0xffeaaaaaf, [(24, 0x1555550)]),
  (0x554aabffd, [(1, 0xaab554002), (23, 0x554aabffd)]),
  (0xfffe0155f, [(12, 0xfffe0155f), (20, 0x1feaa0)]),
  (0x1ffd, [(1, 0xfffffe002), (12, 0x1ffd)]),
  (0xeaa82bfff, [(17, 0xeaa82bfff), (32, 0x1557d4000)]),
  (0xeaaa2bfff, [(17, 0xeaaa2bfff), (32, 0x1555d4000)]),
  (0xfaaa8bfff, [(15, 0xfaaa8bfff), (30, 0x55574000)]),
  (0xfaa82bfff, [(17, 0xfaa82bfff), (30, 0x557d4000)]),
  (0xfaaa2bfff, [(17, 0xfaaa2bfff), (30, 0x555d4000)]),
  (0x815553fff, [(13, 0x815553fff), (28, 0x815553fff), (34, 0x7eaaac000)]),
  (0xffaa8bfff, [(15, 0xffaa8bfff), (26, 0x5574000)]),
  (0xaa2aabfff, [(25, 0xaa2aabfff), (34, 0x55d554000)]),
  (0x2aaaa9557, [(12, 0x2aaaa9557), (33, 0x2aaaa9557), (35, 0xd55556aa8)]),
  (0x2aaa8bfff, [(15, 0x2aaa8bfff), (33, 0x2aaa8bfff), (35, 0xd55574000)]),
  (0x2aa02bfff, [(17, 0x2aa02bfff), (33, 0x2aa02bfff), (35, 0xd55fd4000)]),
]

def patternData9 : Array Pattern := #[
  (0x2aaa2bfff, [(17, 0x2aaa2bfff), (33, 0x2aaa2bfff), (35, 0xd555d4000)]),
  (0x55552bfff, [(17, 0x55552bfff), (35, 0xaaaad4000)]),
  (0x550003fff, [(13, 0x550003fff), (35, 0xaafffc000)]),
  (0x555553fff, [(13, 0x555553fff), (35, 0xaaaaac000)]),
  (0xaaaa955f, [(12, 0xaaaa955f), (31, 0xaaaa955f), (35, 0xf55556aa0)]),
  (0x2aaa955f, [(12, 0x2aaa955f), (29, 0x2aaa955f), (35, 0xfd5556aa0)]),
  (0xf2aaa95ff, [(12, 0xf2aaa95ff), (29, 0xf2aaa95ff), (31, 0xd5556a00)]),
  (0x7eaaa9555, [(12, 0x7eaaa9555), (28, 0x815556aaa)]),
  (0x6aaa9555, [(12, 0x6aaa9555), (28, 0xf95556aaa), (30, 0x6aaa9555)]),
  (0xc0aaa955f, [(12, 0xc0aaa955f), (27, 0xc0aaa955f), (33, 0x3f5556aa0)]),
  (0xe52aabfff, [(25, 0xe52aabfff), (30, 0xe52aabfff), (32, 0x1ad554000)]),
  (0xffa2abfff, [(21, 0xffa2abfff), (26, 0x5d54000)]),
  (0xe55553fff, [(13, 0xe55553fff), (30, 0xe55553fff), (32, 0x1aaaac000)]),
  (0x954aabfff, [(23, 0x954aabfff), (32, 0x954aabfff), (34, 0x6ab554000)]),
  (0x95554bfff, [(15, 0x95554bfff), (32, 0x95554bfff), (34, 0x6aaab4000)]),
  (0xe0154bfff, [(15, 0xe0154bfff), (24, 0xe0154bfff), (32, 0x1feab4000)]),
  (0xaa954bfff, [(15, 0xaa954bfff), (24, 0xaa954bfff), (34, 0x556ab4000)]),
  (0xfe5553fff, [(13, 0xfe5553fff), (26, 0xfe5553fff), (28, 0x1aaac000)]),
  (0xaaa9557, [(12, 0xaaa9557), (27, 0xaaa9557), (35, 0xff5556aa8)]),
  (0x2aa955f, [(12, 0x2aa955f), (25, 0x2aa955f), (35, 0xffd556aa0)]),
  (0xff2aa9fff, [(12, 0xff2aa9fff), (25, 0xff2aa9fff), (27, 0xd556000)]),
  (0xfcaaa97ff, [(12, 0xfcaaa97ff), (27, 0xfcaaa97ff), (29, 0x35556800)]),
  (0xff2aa95ff, [(12, 0xff2aa95ff), (25, 0xff2aa95ff), (27, 0xd556a00)]),
  (0xc2aaa955f, [(12, 0xc2aaa955f), (29, 0xc2aaa955f), (33, 0x3d5556aa0)]),
  (0xc2aaa9557, [(12, 0xc2aaa9557), (29, 0xc2aaa9557), (33, 0x3d5556aa8)]),
  (0x5aaaa1555, [(12, 0x5aaaa1555), (30, 0xa5555eaaa)]),
  (0xaa8aabfff, [(23, 0xaa8aabfff), (34, 0x557554000)]),
  (0x955aabfff, [(22, 0x6aa554000), (32, 0x955aabfff), (34, 0x6aa554000)]),
  (0x915aabfff, [(22, 0x6ea554000), (28, 0x915aabfff), (32, 0x915aabfff), (34, 0x6ea554000)]),
  (0x805aabfff, [(22, 0x7fa554000), (26, 0x805aabfff), (34, 0x7fa554000)]),
  (0xaaa8abfff, [(19, 0xaaa8abfff), (34, 0x555754000)]),
  (0x9555cbfff, [(15, 0x9555cbfff), (17, 0x6aaa34000), (32, 0x9555cbfff), (34, 0x6aaa34000)]),
]

def patternData10 : Array Pattern := #[
  (0xaaa00bfff, [(15, 0xaaa00bfff), (34, 0x555ff4000)]),
  (0xaa82abfff, [(21, 0xaa82abfff), (34, 0x557d54000)]),
  (0xeaaaa3fff, [(13, 0xeaaaa3fff), (32, 0x15555c000)]),
  (0xb80003fff, [(13, 0xb80003fff), (30, 0x47fffc000), (34, 0x47fffc000)]),
  (0xe5554bfff, [(15, 0xe5554bfff), (30, 0xe5554bfff), (32, 0x1aaab4000)]),
  (0x552aabfff, [(25, 0x552aabfff), (35, 0xaad554000)]),
  (0xea8aabfff, [(23, 0xea8aabfff), (32, 0x157554000)]),
  (0xe54aabfff, [(23, 0xe54aabfff), (30, 0xe54aabfff), (32, 0x1ab554000)]),
  (0x2a82abfff, [(21, 0x2a82abfff), (33, 0x2a82abfff), (35, 0xd57d54000)]),
  (0xaaaa2bfff, [(17, 0xaaaa2bfff), (34, 0x5555d4000)]),
  (0xfe52abfff, [(21, 0xfe52abfff), (26, 0xfe52abfff), (28, 0x1ad54000)]),
  (0xa2aaabfff, [(29, 0xa2aaabfff), (34, 0x5d5554000)]),
  (0xa02aabfff, [(25, 0xa02aabfff), (34, 0x5fd554000)]),
  (0xfd552aaaf, [(17, 0xfd552aaaf), (29, 0x2aad5550)]),
  (0xfffc2aaff, [(17, 0xfffc2aaff), (21, 0x3d5500)]),
  (0xffff2aaff, [(17, 0xffff2aaff), (19, 0xd5500)]),
  (0xfc00000bf, [(7, 0xfc00000bf), (29, 0x3fffff40)]),
  (0xfffc000ff, [(7, 0xfffc000ff), (21, 0x3fff00)]),
  (0xffff000ff, [(7, 0xffff000ff), (19, 0xfff00)]),
  (0xff54aaabf, [(19, 0xff54aaabf), (27, 0xab55540)]),
  (0xfff0aaabf, [(19, 0xfff0aaabf), (23, 0xf55540)]),
  (0xffffc00ff, [(7, 0xffffc00ff), (17, 0x3ff00)]),
  (0xff552aabf, [(17, 0xff552aabf), (27, 0xaad5540)]),
  (0xfffff00ff, [(7, 0xfffff00ff), (15, 0xff00)]),
  (0xff554aabf, [(15, 0xff554aabf), (27, 0xaab5540)]),
  (0xffffcaabf, [(15, 0xffffcaabf), (17, 0x35540)]),
  (0xff000003f, [(5, 0xff000003f), (27, 0xfffffc0)]),
  (0xffff2aabf, [(17, 0xffff2aabf), (19, 0xd5540)]),
  (0xfffcaaabf, [(19, 0xfffcaaabf), (21, 0x355540)]),
  (0x8000017ff, [(12, 0x8000017ff), (34, 0x7ffffe800)]),
  (0xa8000b7ff, [(11, 0x57fff4800), (15, 0xa8000b7ff), (34, 0x57fff4800)]),
  (0xaaaa8b555, [(11, 0x555574aaa), (15, 0xaaaa8b555), (34, 0x555574aaa)]),
]

def patternData11 : Array Pattern := #[
  (0xfcaaa957f, [(12, 0xfcaaa957f), (27, 0xfcaaa957f), (29, 0x35556a80)]),
  (0xfcaaa9557, [(12, 0xfcaaa9557), (27, 0xfcaaa9557), (29, 0x35556aa8)]),
  (0x7faaa9555, [(12, 0x7faaa9555), (26, 0x805556aaa)]),
  (0x556aa9555, [(12, 0x556aa9555), (24, 0xaa9556aaa)]),
  (0x6aa9555, [(12, 0x6aa9555), (24, 0xff9556aaa), (26, 0x6aa9555)]),
  (0x1aaa9555, [(12, 0x1aaa9555), (26, 0xfe5556aaa), (28, 0x1aaa9555)]),
  (0xffeaaaaab, [(24, 0x1555554)]),
  (0x554aa9555, [(12, 0x554aa9555), (23, 0x554aa9555)]),
  (0xfc2aa955f, [(12, 0xfc2aa955f), (25, 0xfc2aa955f), (29, 0x3d556aa0)]),
  (0x552aa9555, [(12, 0x552aa9555), (25, 0x552aa9555)]),
  (0xff2aa955f, [(12, 0xff2aa955f), (25, 0xff2aa955f), (27, 0xd556aa0)]),
  (0xffcaa9557, [(12, 0xffcaa9557), (23, 0xffcaa9557), (25, 0x3556aa8)]),
  (0xfc2aa9557, [(12, 0xfc2aa9557), (25, 0xfc2aa9557), (29, 0x3d556aa8)]),
  (0xff2aa9557, [(12, 0xff2aa9557), (25, 0xff2aa9557), (27, 0xd556aa8)]),
  (0xaaaa03fff, [(13, 0xaaaa03fff), (34, 0x5555fc000)]),
  (0xaa8001fff, [(12, 0xaa8001fff), (34, 0x557ffe000)]),
  (0x554aabfff, [(23, 0x554aabfff), (35, 0xaab554000)]),
  (0x2a8aabfff, [(23, 0x2a8aabfff), (33, 0x2a8aabfff), (35, 0xd57554000)]),
  (0x5554abfff, [(19, 0x5554abfff), (35, 0xaaab54000)]),
  (0x6aaaa9555, [(12, 0x6aaaa9555), (32, 0x955556aaa)]),
  (0x8caaabfff, [(27, 0x8caaabfff), (29, 0x735554000), (31, 0x8caaabfff), (34, 0x735554000)]),
  (0x22aaabfff, [(29, 0x22aaabfff), (33, 0x22aaabfff), (35, 0xdd5554000)]),
  (0x50aaabfff, [(27, 0x50aaabfff), (35, 0xaf5554000)]),
  (0xfffa2bfff, [(17, 0xfffa2bfff), (22, 0x5d4000)]),
  (0xffaaaaaab, [(26, 0x5555554)]),
  (0xaaa2abfff, [(21, 0xaaa2abfff), (34, 0x555d54000)]),
  (0xaaa80bfff, [(15, 0xaaa80bfff), (34, 0x5557f4000)]),
  (0xffaaa3fff, [(13, 0xffaaa3fff), (26, 0x555c000)]),
  (0xaaa803fff, [(13, 0xaaa803fff), (34, 0x5557fc000)]),
  (0x2aaaa1fff, [(12, 0x2aaaa1fff), (33, 0x2aaaa1fff), (35, 0xd5555e000)]),
  (0x2aaaa17ff, [(12, 0x2aaaa17ff), (33, 0x2aaaa17ff), (35, 0xd5555e800)]),
  (0x2aaaa15ff, [(12, 0x2aaaa15ff), (33, 0x2aaaa15ff), (35, 0xd5555ea00)]),
]

def patternData12 : Array Pattern := #[
  (0x2aaaa157f, [(12, 0x2aaaa157f), (33, 0x2aaaa157f), (35, 0xd5555ea80)]),
  (0xf2aaa17ff, [(12, 0xf2aaa17ff), (29, 0xf2aaa17ff), (31, 0xd555e800)]),
  (0xffcaaaaab, [(23, 0xffcaaaaab), (25, 0x3555554)]),
  (0xfff2aaabf, [(21, 0xfff2aaabf), (23, 0xd55540)]),
  (0xfffcaaaaf, [(19, 0xfffcaaaaf), (21, 0x355550)]),
  (0x55554b555, [(11, 0xaaaab4aaa), (15, 0x55554b555)]),
  (0xaaaaa3555, [(11, 0x55555caaa), (13, 0xaaaaa3555), (34, 0x55555caaa)]),
  (0x555553555, [(11, 0xaaaaacaaa), (13, 0x555553555)]),
  (0xaaa82b555, [(11, 0x5557d4aaa), (17, 0xaaa82b555), (34, 0x5557d4aaa)]),
  (0xaaaa2b555, [(11, 0x5555d4aaa), (17, 0xaaaa2b555), (34, 0x5555d4aaa)]),
  (0x55552b555, [(11, 0xaaaad4aaa), (17, 0x55552b555)]),
  (0xaaa803555, [(11, 0x5557fcaaa), (13, 0xaaa803555), (34, 0x5557fcaaa)]),
  (0xaaaa03555, [(11, 0x5555fcaaa), (13, 0xaaaa03555), (34, 0x5555fcaaa)]),
  (0x1d55, [(9, 0xfffffe2aa), (12, 0x1d55)]),
  (0xaaaa80d55, [(9, 0x55557f2aa), (11, 0xaaaa80d55), (34, 0x55557f2aa)]),
  (0xaaaaa8d55, [(9, 0x5555572aa), (11, 0xaaaaa8d55), (34, 0x5555572aa)]),
  (0x95caabfff, [(23, 0x95caabfff), (25, 0x6a3554000), (32, 0x95caabfff), (34, 0x6a3554000)]),
  (0x952aabfff, [(25, 0x952aabfff), (32, 0x952aabfff), (34, 0x6ad554000)]),
  (0x8072abfff, [(21, 0x8072abfff), (23, 0x7f8d54000), (26, 0x8072abfff), (34, 0x7f8d54000)]),
  (0xea800bfff, [(15, 0xea800bfff), (32, 0x157ff4000)]),
  (0xfeaaa1fff, [(12, 0xfeaaa1fff), (28, 0x1555e000)]),
  (0x8054abfff, [(19, 0x8054abfff), (26, 0x8054abfff), (34, 0x7fab54000)]),
  (0x8016abfff, [(20, 0x7fe954000), (24, 0x8016abfff), (34, 0x7fe954000)]),
  (0x8546abfff, [(20, 0x7ab954000), (22, 0x8546abfff), (30, 0x8546abfff), (34, 0x7ab954000)]),
  (0x9554abfff, [(19, 0x9554abfff), (32, 0x9554abfff), (34, 0x6aab54000)]),
  (0xffea8bfff, [(15, 0xffea8bfff), (24, 0x1574000)]),
  (0x555a01555, [(12, 0x555a01555), (22, 0xaaa5feaaa)]),
  (0xfcaa015ff, [(12, 0xfcaa015ff), (27, 0xfcaa015ff), (29, 0x355fea00)]),
  (0xffc2a17ff, [(12, 0xffc2a17ff), (21, 0xffc2a17ff), (25, 0x3d5e800)]),
  (0x5552a1555, [(12, 0x5552a1555), (21, 0x5552a1555)]),
  (0xfff2a1fff, [(12, 0xfff2a1fff), (21, 0xfff2a1fff), (23, 0xd5e000)]),
  (0xfc0aa15ff, [(12, 0xfc0aa15ff), (23, 0xfc0aa15ff), (29, 0x3f55ea00)]),
]

def patternData13 : Array Pattern := #[
  (0xfff2a17ff, [(12, 0xfff2a17ff), (21, 0xfff2a17ff), (23, 0xd5e800)]),
  (0xffc2a15ff, [(12, 0xffc2a15ff), (21, 0xffc2a15ff), (25, 0x3d5ea00)]),
  (0xaaa801fff, [(12, 0xaaa801fff), (34, 0x5557fe000)]),
  (0xffa0abfff, [(19, 0xffa0abfff), (26, 0x5f54000)]),
  (0xa2aaab7ff, [(11, 0x5d5554800), (29, 0xa2aaab7ff), (34, 0x5d5554800)]),
  (0x80aaab7ff, [(11, 0x7f5554800), (27, 0x80aaab7ff), (34, 0x7f5554800)]),
  (0xfea0abfff, [(19, 0xfea0abfff), (28, 0x15f54000)]),
  (0x856aabfff, [(24, 0x7a9554000), (30, 0x856aabfff), (34, 0x7a9554000)]),
  (0x846aabfff, [(24, 0x7b9554000), (26, 0x846aabfff), (30, 0x846aabfff), (34, 0x7b9554000)]),
  (0x816aabfff, [(24, 0x7e9554000), (28, 0x816aabfff), (34, 0x7e9554000)]),
  (0x951aabfff, [(22, 0x6ae554000), (24, 0x951aabfff), (32, 0x951aabfff), (34, 0x6ae554000)]),
  (0xaa00abfff, [(19, 0xaa00abfff), (34, 0x55ff54000)]),
  (0x907aabfff, [(22, 0x6f8554000), (26, 0x907aabfff), (32, 0x907aabfff), (34, 0x6f8554000)]),
  (0x2aa2abfff, [(21, 0x2aa2abfff), (33, 0x2aa2abfff), (35, 0xd55d54000)]),
  (0xaa0aabfff, [(23, 0xaa0aabfff), (34, 0x55f554000)]),
  (0xaa0001fff, [(12, 0xaa0001fff), (34, 0x55fffe000)]),
  (0xfea82bfff, [(17, 0xfea82bfff), (28, 0x157d4000)]),
  (0xaaa001fff, [(12, 0xaaa001fff), (34, 0x555ffe000)]),
  (0xffaa2bfff, [(17, 0xffaa2bfff), (26, 0x55d4000)]),
  (0xe000015ff, [(12, 0xe000015ff), (32, 0x1ffffea00)]),
  (0x2b55f, [(11, 0xffffd4aa0), (17, 0x2b55f), (35, 0xffffd4aa0)]),
  (0xaa8aabd55, [(9, 0x5575542aa), (23, 0xaa8aabd55), (34, 0x5575542aa)]),
  (0x550aabd55, [(9, 0xaaf5542aa), (23, 0x550aabd55)]),
  (0x554aabd55, [(9, 0xaab5542aa), (23, 0x554aabd55)]),
  (0xfff0015ff, [(12, 0xfff0015ff), (23, 0xffea00)]),
  (0xfff00157f, [(12, 0xfff00157f), (23, 0xffea80)]),
  (0x5402abd55, [(9, 0xabfd542aa), (21, 0x5402abd55)]),
  (0xffff0157f, [(12, 0xffff0157f), (19, 0xfea80)]),
  (0xaaa00b555, [(11, 0x555ff4aaa), (15, 0xaaa00b555), (34, 0x555ff4aaa)]),
  (0xb55f, [(11, 0xfffff4aa0), (15, 0xb55f), (35, 0xfffff4aa0)]),
  (0xfffff157f, [(12, 0xfffff157f), (15, 0xea80)]),
  (0x555fc0d55, [(9, 0xaaa03f2aa), (11, 0x555fc0d55), (17, 0xaaa03f2aa)]),
]

def patternData14 : Array Pattern := #[
  (0x355f, [(11, 0xfffffcaa0), (13, 0x355f), (35, 0xfffffcaa0)]),
  (0x5555c0d55, [(9, 0xaaaa3f2aa), (11, 0x5555c0d55), (17, 0xaaaa3f2aa)]),
  (0xffffca0ff, [(7, 0xffffca0ff), (15, 0xffffca0ff), (17, 0x35f00)]),
  (0xffffca8ff, [(7, 0xffffca8ff), (15, 0xffffca8ff), (17, 0x35700)]),
  (0x1f55, [(7, 0xfffffe0aa), (12, 0x1f55)]),
  (0x1755, [(7, 0xfffffe8aa), (12, 0x1755)]),
  (0xffffc15ff, [(12, 0xffffc15ff), (17, 0x3ea00)]),
  (0xfffff15ff, [(12, 0xfffff15ff), (15, 0xea00)]),
  (0xaaa80b555, [(11, 0x5557f4aaa), (15, 0xaaa80b555), (34, 0x5557f4aaa)]),
  (0xaaaa80f55, [(7, 0x55557f0aa), (11, 0xaaaa80f55), (34, 0x55557f0aa)]),
  (0x3755, [(7, 0xfffffc8aa), (11, 0xfffffc8aa), (13, 0x3755)]),
  (0xaaaa80355, [(7, 0x55557fcaa), (9, 0xaaaa80355), (34, 0x55557fcaa)]),
  (0xaaaaa0f55, [(7, 0x55555f0aa), (11, 0xaaaaa0f55), (34, 0x55555f0aa)]),
  (0x8000015ff, [(12, 0x8000015ff), (34, 0x7ffffea00)]),
  (0xaaaaa0d55, [(9, 0x55555f2aa), (11, 0xaaaaa0d55), (34, 0x55555f2aa)]),
  (0xaaaaa8355, [(7, 0x555557caa), (9, 0xaaaaa8355), (34, 0x555557caa)]),
  (0xf800017ff, [(12, 0xf800017ff), (30, 0x7fffe800)]),
  (0xf800015ff, [(12, 0xf800015ff), (30, 0x7fffea00)]),
  (0x2aabf5f, [(7, 0xffd5540a0), (25, 0x2aabf5f), (35, 0xffd5540a0)]),
  (0xff000157f, [(12, 0xff000157f), (27, 0xfffea80)]),
  (0xffc00157f, [(12, 0xffc00157f), (25, 0x3ffea80)]),
  (0x5ffff0f55, [(7, 0xa0000f0aa), (11, 0x5ffff0f55), (15, 0xa0000f0aa)]),
  (0x5ffff0355, [(7, 0xa0000fcaa), (9, 0x5ffff0355), (15, 0xa0000fcaa)]),
  (0xaaaaaaad5, [(5, 0x55555552a), (34, 0x55555552a)]),
  (0xaaaaaaab5, [(3, 0x55555554a), (34, 0x55555554a)]),
  (0xf2aaaaa8f, [(3, 0xf2aaaaa8f), (29, 0xf2aaaaa8f), (31, 0xd5555570)]),
  (0x15ff, [(12, 0x15ff), (35, 0xfffffea00)]),
  (0xff8553fff, [(13, 0xff8553fff), (22, 0xff8553fff), (26, 0x7aac000)]),
  (0xffffaaaab, [(18, 0x55554)]),
  (0xcaaaa955f, [(12, 0xcaaaa955f), (31, 0xcaaaa955f), (33, 0x355556aa0)]),
  (0xff0aa97ff, [(12, 0xff0aa97ff), (23, 0xff0aa97ff), (27, 0xf556800)]),
  (0xffcaa97ff, [(12, 0xffcaa97ff), (23, 0xffcaa97ff), (25, 0x3556800)]),
]

def patternData15 : Array Pattern := #[
  (0xffcaa95ff, [(12, 0xffcaa95ff), (23, 0xffcaa95ff), (25, 0x3556a00)]),
  (0xff2aa957f, [(12, 0xff2aa957f), (25, 0xff2aa957f), (27, 0xd556a80)]),
  (0x7ffaa9555, [(12, 0x7ffaa9555), (22, 0x800556aaa)]),
  (0xfffaaaaab, [(22, 0x555554)]),
  (0xc002a955f, [(12, 0xc002a955f), (21, 0xc002a955f), (33, 0x3ffd56aa0)]),
  (0xfff2a957f, [(12, 0xfff2a957f), (21, 0xfff2a957f), (23, 0xd56a80)]),
  (0x7ffea9555, [(12, 0x7ffea9555), (20, 0x800156aaa)]),
  (0x555029555, [(12, 0x555029555), (17, 0x555029555)]),
  (0xfffa81fff, [(12, 0xfffa81fff), (22, 0x57e000)]),
  (0xf2aaa957f, [(12, 0xf2aaa957f), (29, 0xf2aaa957f), (31, 0xd5556a80)]),
  (0xf00aa957f, [(12, 0xf00aa957f), (23, 0xf00aa957f), (31, 0xff556a80)]),
  (0x555aa9555, [(12, 0x555aa9555), (22, 0xaaa556aaa)]),
  (0x1aa9555, [(12, 0x1aa9555), (22, 0xffe556aaa), (24, 0x1aa9555)]),
  (0xff02a155f, [(12, 0xff02a155f), (21, 0xff02a155f), (27, 0xfd5eaa0)]),
  (0xffc2a155f, [(12, 0xffc2a155f), (21, 0xffc2a155f), (25, 0x3d5eaa0)]),
  (0x6a1555, [(12, 0x6a1555), (20, 0xfff95eaaa), (22, 0x6a1555)]),
  (0xfcaaa1fff, [(12, 0xfcaaa1fff), (27, 0xfcaaa1fff), (29, 0x3555e000)]),
  (0xffff21fff, [(12, 0xffff21fff), (17, 0xffff21fff), (19, 0xde000)]),
  (0x1fff1555, [(12, 0x1fff1555), (15, 0xfe000eaaa), (28, 0x1fff1555)]),
  (0x80054bfff, [(15, 0x80054bfff), (22, 0x80054bfff), (34, 0x7ffab4000)]),
  (0xfd5548fff, [(11, 0xfd5548fff), (15, 0xfd5548fff), (29, 0x2aab7000)]),
  (0xffd548fff, [(11, 0xffd548fff), (15, 0xffd548fff), (25, 0x2ab7000)]),
  (0xfff548fff, [(11, 0xfff548fff), (15, 0xfff548fff), (23, 0xab7000)]),
  (0xfffd48fff, [(11, 0xfffd48fff), (15, 0xfffd48fff), (21, 0x2b7000)]),
  (0xffffc8fff, [(11, 0xffffc8fff), (15, 0xffffc8fff), (17, 0x37000)]),
  (0xa82aabfff, [(25, 0xa82aabfff), (34, 0x57d554000)]),
  (0x54aaabfff, [(27, 0x54aaabfff), (35, 0xab5554000)]),
  (0x28aaabfff, [(27, 0x28aaabfff), (33, 0x28aaabfff), (35, 0xd75554000)]),
  (0x8000035ff, [(11, 0x7ffffca00), (13, 0x8000035ff), (34, 0x7ffffca00)]),
  (0x2aaaab557, [(11, 0xd55554aa8), (33, 0x2aaaab557), (35, 0xd55554aa8)]),
  (0xaa0aab557, [(11, 0x55f554aa8), (23, 0xaa0aab557), (34, 0x55f554aa8)]),
  (0x540aab555, [(11, 0xabf554aaa), (23, 0x540aab555)]),
]

def patternData16 : Array Pattern := #[
  (0xaa82ab557, [(11, 0x557d54aa8), (21, 0xaa82ab557), (34, 0x557d54aa8)]),
  (0xaa00ab557, [(11, 0x55ff54aa8), (19, 0xaa00ab557), (34, 0x55ff54aa8)]),
  (0x80aaab5ff, [(11, 0x7f5554a00), (27, 0x80aaab5ff), (34, 0x7f5554a00)]),
  (0x80aaab557, [(11, 0x7f5554aa8), (27, 0x80aaab557), (34, 0x7f5554aa8)]),
  (0x800aab5ff, [(11, 0x7ff554a00), (23, 0x800aab5ff), (34, 0x7ff554a00)]),
  (0x554aab555, [(11, 0xaab554aaa), (23, 0x554aab555)]),
  (0xfff0017ff, [(12, 0xfff0017ff), (23, 0xffe800)]),
  (0xfffc017ff, [(12, 0xfffc017ff), (21, 0x3fe800)]),
  (0x555cab555, [(11, 0xaaa354aaa), (19, 0x555cab555), (21, 0xaaa354aaa)]),
  (0x5542ab555, [(11, 0xaabd54aaa), (21, 0x5542ab555)]),
  (0x5552ab555, [(11, 0xaaad54aaa), (21, 0x5552ab555)]),
  (0x555f2b555, [(11, 0xaaa0d4aaa), (17, 0x555f2b555), (19, 0xaaa0d4aaa)]),
  (0x555fcb555, [(11, 0xaaa034aaa), (15, 0x555fcb555), (17, 0xaaa034aaa)]),
  (0x555fc3555, [(11, 0xaaa03caaa), (13, 0x555fc3555), (17, 0xaaa03caaa)]),
  (0xaaa02bdff, [(9, 0x555fd4200), (17, 0xaaa02bdff), (34, 0x555fd4200)]),
  (0x80aaabdff, [(9, 0x7f5554200), (27, 0x80aaabdff), (34, 0x7f5554200)]),
  (0xaa2aabdff, [(9, 0x55d554200), (25, 0xaa2aabdff), (34, 0x55d554200)]),
  (0x5572abd55, [(9, 0xaa8d542aa), (21, 0x5572abd55), (23, 0xaa8d542aa)]),
  (0x8002ab5ff, [(11, 0x7ffd54a00), (21, 0x8002ab5ff), (34, 0x7ffd54a00)]),
  (0x2aaaaab57, [(7, 0xd555554a8), (33, 0x2aaaaab57), (35, 0xd555554a8)]),
  (0xc0aaaab55, [(7, 0x3f55554aa), (27, 0xc0aaaab55), (33, 0x3f55554aa)]),
  (0x2aaaf55, [(7, 0xffd5550aa), (25, 0x2aaaf55)]),
  (0xaaaf55, [(7, 0xfff5550aa), (23, 0xaaaf55)]),
  (0xaaa8ab5ff, [(11, 0x555754a00), (19, 0xaaa8ab5ff), (34, 0x555754a00)]),
  (0x5400ab555, [(11, 0xabff54aaa), (19, 0x5400ab555)]),
  (0xaaa2ab5ff, [(11, 0x555d54a00), (21, 0xaaa2ab5ff), (34, 0x555d54a00)]),
  (0x55572b555, [(11, 0xaaa8d4aaa), (17, 0x55572b555), (19, 0xaaa8d4aaa)]),
  (0x5557cb555, [(11, 0xaaa834aaa), (15, 0x5557cb555), (17, 0xaaa834aaa)]),
  (0x555703555, [(11, 0xaaa8fcaaa), (13, 0x555703555), (19, 0xaaa8fcaaa)]),
  (0xaaa0035ff, [(11, 0x555ffca00), (13, 0xaaa0035ff), (34, 0x555ffca00)]),
  (0x5557c3555, [(11, 0xaaa83caaa), (13, 0x5557c3555), (17, 0xaaa83caaa)]),
  (0xaaa82bdff, [(9, 0x5557d4200), (17, 0xaaa82bdff), (34, 0x5557d4200)]),
]

def patternData17 : Array Pattern := #[
  (0x55552bd55, [(9, 0xaaaad42aa), (17, 0x55552bd55)]),
  (0xaaaaab55, [(7, 0xf555554aa), (31, 0xaaaaab55)]),
  (0x2aaaaadff, [(9, 0xd55555200), (33, 0x2aaaaadff), (35, 0xd55555200)]),
  (0x2aaaaad5f, [(9, 0xd555552a0), (33, 0x2aaaaad5f), (35, 0xd555552a0)]),
  (0x2aaaaad55, [(9, 0xd555552aa), (33, 0x2aaaaad55)]),
  (0xaa82abd55, [(9, 0x557d542aa), (21, 0xaa82abd55), (34, 0x557d542aa)]),
  (0xaaaa2bd55, [(9, 0x5555d42aa), (17, 0xaaaa2bd55), (34, 0x5555d42aa)]),
  (0x555573d55, [(9, 0xaaaa8c2aa), (13, 0x555573d55), (15, 0xaaaa8c2aa)]),
  (0xaaaaa00d5, [(5, 0x55555ff2a), (7, 0xaaaaa00d5), (34, 0x55555ff2a)]),
  (0xfff00000f, [(3, 0xfff00000f), (23, 0xfffff0)]),
  (0x554aabff5, [(3, 0xaab55400a), (23, 0x554aabff5)]),
  (0xffffc000f, [(3, 0xffffc000f), (17, 0x3fff0)]),
  (0x555570355, [(7, 0xaaaa8fcaa), (9, 0x555570355), (15, 0xaaaa8fcaa)]),
  (0x80aaabd55, [(9, 0x7f55542aa), (27, 0x80aaabd55), (34, 0x7f55542aa)]),
  (0x800aabd55, [(9, 0x7ff5542aa), (23, 0x800aabd55), (34, 0x7ff5542aa)]),
  (0x54aaabd55, [(9, 0xab55542aa), (27, 0x54aaabd55)]),
  (0x8002abd55, [(9, 0x7ffd542aa), (21, 0x8002abd55), (34, 0x7ffd542aa)]),
  (0x5554abd55, [(9, 0xaaab542aa), (19, 0x5554abd55)]),
  (0x57c0abd55, [(9, 0xa83f542aa), (19, 0x57c0abd55), (25, 0xa83f542aa)]),
  (0x57c00bd55, [(9, 0xa83ff42aa), (15, 0x57c00bd55), (25, 0xa83ff42aa)]),
  (0x52aaabd55, [(9, 0xad55542aa), (29, 0x52aaabd55)]),
  (0x570aabd55, [(9, 0xa8f5542aa), (23, 0x570aabd55), (27, 0xa8f5542aa)]),
  (0xa8aaab555, [(11, 0x575554aaa), (27, 0xa8aaab555), (34, 0x575554aaa)]),
  (0x8aaaab555, [(11, 0x755554aaa), (31, 0x8aaaab555), (34, 0x755554aaa)]),
  (0xaa8aab555, [(11, 0x557554aaa), (23, 0xaa8aab555), (34, 0x557554aaa)]),
  (0xa802ab555, [(11, 0x57fd54aaa), (21, 0xa802ab555), (34, 0x57fd54aaa)]),
  (0x555570d55, [(9, 0xaaaa8f2aa), (11, 0x555570d55), (15, 0xaaaa8f2aa)]),
  (0xaaa00bd55, [(9, 0x555ff42aa), (15, 0xaaa00bd55), (34, 0x555ff42aa)]),
  (0xcaaaaaa8f, [(3, 0xcaaaaaa8f), (31, 0xcaaaaaa8f), (33, 0x355555570)]),
  (0xaaa8ab555, [(11, 0x555754aaa), (19, 0xaaa8ab555), (34, 0x555754aaa)]),
  (0x5555cb555, [(11, 0xaaaa34aaa), (15, 0x5555cb555), (17, 0xaaaa34aaa)]),
  (0x55572bd55, [(9, 0xaaa8d42aa), (17, 0x55572bd55), (19, 0xaaa8d42aa)]),
]

def patternData18 : Array Pattern := #[
  (0xaaabd57, [(9, 0xff55542a8), (27, 0xaaabd57), (35, 0xff55542a8)]),
  (0xfffc0155f, [(12, 0xfffc0155f), (21, 0x3feaa0)]),
  (0xa82aabd57, [(9, 0x57d5542a8), (25, 0xa82aabd57), (34, 0x57d5542a8)]),
  (0x2abd57, [(9, 0xfffd542a8), (21, 0x2abd57), (35, 0xfffd542a8)]),
  (0xaa00abd57, [(9, 0x55ff542a8), (19, 0xaa00abd57), (34, 0x55ff542a8)]),
  (0xffff0155f, [(12, 0xffff0155f), (19, 0xfeaa0)]),
  (0x557c2bd55, [(9, 0xaa83d42aa), (17, 0x557c2bd55), (21, 0xaa83d42aa)]),
  (0xaa002bd57, [(9, 0x55ffd42a8), (17, 0xaa002bd57), (34, 0x55ffd42a8)]),
  (0x3575, [(3, 0xfffffca8a), (11, 0xfffffca8a), (13, 0x3575)]),
  (0xaaaaa8ff7, [(3, 0x555557008), (11, 0xaaaaa8ff7), (34, 0x555557008)]),
  (0x2aaaaad, [(1, 0xffd555552), (25, 0x2aaaaad)]),
  (0xffe48bfff, [(15, 0xffe48bfff), (19, 0xffe48bfff), (22, 0xffe48bfff), (24, 0x1b74000)]),
  (0xfcaaaa803, [(1, 0xfcaaaa803), (27, 0xfcaaaa803), (29, 0x355557fc)]),
  (0xf2aaaa803, [(1, 0xf2aaaa803), (29, 0xf2aaaa803), (31, 0xd55557fc)]),
  (0x52aaaaaa3, [(1, 0x52aaaaaa3), (29, 0x52aaaaaa3), (35, 0xad555555c)]),
  (0x50aaaaa03, [(1, 0x50aaaaa03), (27, 0x50aaaaa03), (35, 0xaf55555fc)]),
  (0xffc00000f, [(3, 0xffc00000f), (25, 0x3fffff0)]),
  (0x554aaaaa3, [(1, 0x554aaaaa3), (23, 0x554aaaaa3), (35, 0xaab55555c)]),
  (0xff0aaaaa3, [(1, 0xff0aaaaa3), (23, 0xff0aaaaa3), (27, 0xf55555c)]),
  (0xaaa80bd5f, [(9, 0x5557f42a0), (15, 0xaaa80bd5f), (34, 0x5557f42a0)]),
  (0xaaa8abf5f, [(7, 0x5557540a0), (19, 0xaaa8abf5f), (34, 0x5557540a0)]),
  (0xaaa2ab55f, [(11, 0x555d54aa0), (21, 0xaaa2ab55f), (34, 0x555d54aa0)]),
  (0xaaa00355f, [(11, 0x555ffcaa0), (13, 0xaaa00355f), (34, 0x555ffcaa0)]),
  (0x5555c3555, [(11, 0xaaaa3caaa), (13, 0x5555c3555), (17, 0xaaaa3caaa)]),
  (0x5557c3f55, [(7, 0xaaa83c0aa), (13, 0x5557c3f55), (17, 0xaaa83c0aa)]),
  (0x55572bf55, [(7, 0xaaa8d40aa), (17, 0x55572bf55), (19, 0xaaa8d40aa)]),
  (0x554aabfd5, [(5, 0xaab55402a), (23, 0x554aabfd5)]),
  (0xfff8017ff, [(12, 0xfff8017ff), (22, 0x7fe800)]),
  (0xffff015ff, [(12, 0xffff015ff), (19, 0xfea00)]),
  (0xcaaaaab55, [(7, 0x3555554aa), (31, 0xcaaaaab55), (33, 0x3555554aa)]),
  (0x7caaaab55, [(7, 0x8355554aa), (27, 0x7caaaab55), (29, 0x8355554aa)]),
  (0x7f0aaab55, [(7, 0x80f5554aa), (23, 0x7f0aaab55), (27, 0x80f5554aa)]),
]

def patternData19 : Array Pattern := #[
  (0x2aaaaab55, [(7, 0xd555554aa), (33, 0x2aaaaab55)]),
  (0x7fcaaab55, [(7, 0x8035554aa), (23, 0x7fcaaab55), (25, 0x8035554aa)]),
  (0xfffcaaaab, [(19, 0xfffcaaaab), (21, 0x355554)]),
  (0x5554ab555, [(11, 0xaaab54aaa), (19, 0x5554ab555)]),
  (0x7f2aaad55, [(9, 0x80d5552aa), (25, 0x7f2aaad55), (27, 0x80d5552aa)]),
  (0xc00aaad55, [(9, 0x3ff5552aa), (23, 0xc00aaad55), (33, 0x3ff5552aa)]),
  (0x2aaaaaa3f, [(5, 0x2aaaaaa3f), (33, 0x2aaaaaa3f), (35, 0xd555555c0)]),
  (0xcaaaaaa3f, [(5, 0xcaaaaaa3f), (31, 0xcaaaaaa3f), (33, 0x3555555c0)]),
  (0xffc00355f, [(11, 0x3ffcaa0), (13, 0xffc00355f), (25, 0x3ffcaa0)]),
  (0x15d5, [(5, 0xfffffea2a), (12, 0x15d5)]),
  (0xfcaaaaaa3, [(1, 0xfcaaaaaa3), (27, 0xfcaaaaaa3), (29, 0x3555555c)]),
  (0xfff2aaaab, [(21, 0xfff2aaaab), (23, 0xd55554)]),
  (0xfff02aaab, [(17, 0xfff02aaab), (23, 0xfd5554)]),
  (0xfffc2aaaf, [(17, 0xfffc2aaaf), (21, 0x3d5550)]),
  (0xffff2aaaf, [(17, 0xffff2aaaf), (19, 0xd5550)]),
  (0xfff2aaaa3, [(1, 0xfff2aaaa3), (21, 0xfff2aaaa3), (23, 0xd5555c)]),
  (0x80000357f, [(11, 0x7ffffca80), (13, 0x80000357f), (34, 0x7ffffca80)]),
  (0x8000ab57f, [(11, 0x7fff54a80), (19, 0x8000ab57f), (34, 0x7fff54a80)]),
  (0xc0aaaaa8f, [(3, 0xc0aaaaa8f), (27, 0xc0aaaaa8f), (33, 0x3f5555570)]),
  (0x54aaaaa8f, [(3, 0x54aaaaa8f), (27, 0x54aaaaa8f), (35, 0xab5555570)]),
  (0x54aaabff5, [(3, 0xab555400a), (27, 0x54aaabff5)]),
  (0xaaaaa80d5, [(5, 0x555557f2a), (7, 0xaaaaa80d5), (34, 0x555557f2a)]),
  (0xc02aaa00f, [(3, 0xc02aaa00f), (25, 0xc02aaa00f), (33, 0x3fd555ff0)]),
  (0x80000157f, [(12, 0x80000157f), (34, 0x7ffffea80)]),
  (0x4aaaaabd5, [(5, 0xb5555542a), (31, 0x4aaaaabd5)]),
  (0x2aaaaaad5, [(5, 0xd5555552a), (33, 0x2aaaaaad5)]),
  (0x2aaaaaadf, [(5, 0xd55555520), (33, 0x2aaaaaadf), (35, 0xd55555520)]),
  (0x4aaaaaad5, [(5, 0xb5555552a), (31, 0x4aaaaaad5)]),
  (0x52aaaafd5, [(5, 0xad555502a), (29, 0x52aaaafd5)]),
  (0x52aaaabd5, [(5, 0xad555542a), (29, 0x52aaaabd5)]),
  (0x52aaaaad5, [(5, 0xad555552a), (29, 0x52aaaaad5)]),
  (0x70aaaad55, [(9, 0x8f55552aa), (27, 0x70aaaad55), (31, 0x8f55552aa)]),
]

def patternData20 : Array Pattern := #[
  (0xaaaaad55, [(9, 0xf555552aa), (31, 0xaaaaad55)]),
  (0x7caaaad55, [(9, 0x8355552aa), (27, 0x7caaaad55), (29, 0x8355552aa)]),
  (0xaaaa157f, [(12, 0xaaaa157f), (31, 0xaaaa157f), (35, 0xf5555ea80)]),
  (0xaaa2ab555, [(11, 0x555d54aaa), (21, 0xaaa2ab555), (34, 0x555d54aaa)]),
  (0xaaa02b555, [(11, 0x555fd4aaa), (17, 0xaaa02b555), (34, 0x555fd4aaa)]),
  (0xaaa003555, [(11, 0x555ffcaaa), (13, 0xaaa003555), (34, 0x555ffcaaa)]),
  (0x4aaaabff5, [(3, 0xb5555400a), (31, 0x4aaaabff5)]),
  (0xff800000f, [(3, 0xff800000f), (26, 0x7fffff0)]),
  (0x52aaabff5, [(3, 0xad555400a), (29, 0x52aaabff5)]),
  (0xfcaaaa80f, [(3, 0xfcaaaa80f), (27, 0xfcaaaa80f), (29, 0x355557f0)]),
  (0xfcaaaaa8f, [(3, 0xfcaaaaa8f), (27, 0xfcaaaaa8f), (29, 0x35555570)]),
  (0xf02aaaa8f, [(3, 0xf02aaaa8f), (25, 0xf02aaaa8f), (31, 0xfd555570)]),
  (0x552aaaa8f, [(3, 0x552aaaa8f), (25, 0x552aaaa8f), (35, 0xaad555570)]),
  (0x15f5, [(3, 0xfffffea0a), (12, 0x15f5)]),
  (0x1575, [(3, 0xfffffea8a), (12, 0x1575)]),
  (0x55552bff5, [(3, 0xaaaad400a), (17, 0x55552bff5)]),
  (0xffcaaaaa3, [(1, 0xffcaaaaa3), (23, 0xffcaaaaa3), (25, 0x355555c)]),
  (0x552aaaaa3, [(1, 0x552aaaaa3), (25, 0x552aaaaa3), (35, 0xaad55555c)]),
  (0xff2aaaaa3, [(1, 0xff2aaaaa3), (25, 0xff2aaaaa3), (27, 0xd55555c)]),
  (0x80000155f, [(12, 0x80000155f), (34, 0x7ffffeaa0)]),
  (0xcaaaaaab5, [(3, 0x35555554a), (31, 0xcaaaaaab5), (33, 0x35555554a)]),
  (0xfffff155f, [(12, 0xfffff155f), (15, 0xeaa0)]),
  (0xcaaaaaaad, [(1, 0x355555552), (31, 0xcaaaaaaad), (33, 0x355555552)]),
  (0xc02aaaaad, [(1, 0x3fd555552), (25, 0xc02aaaaad), (33, 0x3fd555552)]),
  (0x7fcaaaaad, [(1, 0x803555552), (23, 0x7fcaaaaad), (25, 0x803555552)]),
  (0x552aaaaad, [(1, 0xaad555552), (25, 0x552aaaaad)]),
  (0x7f2aaaaad, [(1, 0x80d555552), (25, 0x7f2aaaaad), (27, 0x80d555552)]),
  (0xffffcaaaf, [(15, 0xffffcaaaf), (17, 0x35550)]),
  (0xffffc2aaf, [(13, 0xffffc2aaf), (17, 0x3d550)]),
  (0xfffff2aaf, [(13, 0xfffff2aaf), (15, 0xd550)]),
  (0x72aaaab55, [(7, 0x8d55554aa), (29, 0x72aaaab55), (31, 0x8d55554aa)]),
  (0x72aaaad55, [(9, 0x8d55552aa), (29, 0x72aaaad55), (31, 0x8d55552aa)]),
]

def patternData21 : Array Pattern := #[
  (0x4aaaaad55, [(9, 0xb555552aa), (31, 0x4aaaaad55)]),
  (0xaaa82bf5f, [(7, 0x5557d40a0), (17, 0xaaa82bf5f), (34, 0x5557d40a0)]),
  (0xc00aaaab5, [(3, 0x3ff55554a), (23, 0xc00aaaab5), (33, 0x3ff55554a)]),
  (0x5552aaab5, [(3, 0xaaad5554a), (21, 0x5552aaab5)]),
  (0x2aaaaaaf5, [(3, 0xd5555550a), (33, 0x2aaaaaaf5)]),
  (0x2aaaaaab5, [(3, 0xd5555554a), (33, 0x2aaaaaab5)]),
  (0x72aaaaab5, [(3, 0x8d555554a), (29, 0x72aaaaab5), (31, 0x8d555554a)]),
  (0xc2aaaaab5, [(3, 0x3d555554a), (29, 0xc2aaaaab5), (33, 0x3d555554a)]),
  (0x7caaaaab5, [(3, 0x83555554a), (27, 0x7caaaaab5), (29, 0x83555554a)]),
  (0x55552aab5, [(3, 0xaaaad554a), (17, 0x55552aab5)]),
  (0x7fcaaaab5, [(3, 0x80355554a), (23, 0x7fcaaaab5), (25, 0x80355554a)]),
  (0x552aaaab5, [(3, 0xaad55554a), (25, 0x552aaaab5)]),
  (0x7f2aaaab5, [(3, 0x80d55554a), (25, 0x7f2aaaab5), (27, 0x80d55554a)]),
  (0xc0aaaaab5, [(3, 0x3f555554a), (27, 0xc0aaaaab5), (33, 0x3f555554a)]),
  (0xaab5, [(3, 0xfffff554a), (15, 0xaab5)]),
  (0x2ab5, [(3, 0xfffffd54a), (13, 0x2ab5)]),
  (0xaaab5, [(3, 0xffff5554a), (19, 0xaaab5)]),
  (0x802aab55f, [(11, 0x7fd554aa0), (25, 0x802aab55f), (34, 0x7fd554aa0)]),
  (0x800aab55f, [(11, 0x7ff554aa0), (23, 0x800aab55f), (34, 0x7ff554aa0)]),
  (0x3557, [(11, 0xfffffcaa8), (13, 0x3557), (35, 0xfffffcaa8)]),
  (0x6aaaaab55, [(7, 0x9555554aa), (32, 0x9555554aa)]),
  (0xff80017ff, [(12, 0xff80017ff), (26, 0x7ffe800)]),
  (0xc02aaab55, [(7, 0x3fd5554aa), (25, 0xc02aaab55), (33, 0x3fd5554aa)]),
  (0x5aaaaab55, [(7, 0xa555554aa), (30, 0xa555554aa)]),
  (0x1aaaaab55, [(7, 0xe555554aa), (30, 0xe555554aa), (32, 0x1aaaaab55)]),
  (0x7c00aab55, [(7, 0x83ff554aa), (19, 0x7c00aab55), (29, 0x83ff554aa)]),
  (0x55542ab55, [(7, 0xaaabd54aa), (17, 0x55542ab55)]),
  (0x55552ab55, [(7, 0xaaaad54aa), (17, 0x55552ab55)]),
  (0x2b55, [(7, 0xfffffd4aa), (13, 0x2b55)]),
  (0x2aaaab5ff, [(11, 0xd55554a00), (33, 0x2aaaab5ff), (35, 0xd55554a00)]),
  (0x7ff2ab555, [(11, 0x800d54aaa), (21, 0x7ff2ab555), (23, 0x800d54aaa)]),
  (0xab55f, [(11, 0xffff54aa0), (19, 0xab55f), (35, 0xffff54aa0)]),
]

def patternData22 : Array Pattern := #[
  (0x7ff00b555, [(11, 0x800ff4aaa), (15, 0x7ff00b555), (23, 0x800ff4aaa)]),
  (0xaaab57f, [(11, 0xff5554a80), (27, 0xaaab57f), (35, 0xff5554a80)]),
  (0xaaaad7f, [(9, 0xff5555280), (27, 0xaaaad7f), (35, 0xff5555280)]),
  (0x2aaad7f, [(9, 0xffd555280), (25, 0x2aaad7f), (35, 0xffd555280)]),
  (0xfffcaadff, [(9, 0x355200), (19, 0xfffcaadff), (21, 0x355200)]),
  (0x2aaaaad57, [(9, 0xd555552a8), (33, 0x2aaaaad57), (35, 0xd555552a8)]),
  (0xfffc2ad57, [(9, 0x3d52a8), (17, 0xfffc2ad57), (21, 0x3d52a8)]),
  (0xffff2ad57, [(9, 0xd52a8), (17, 0xffff2ad57), (19, 0xd52a8)]),
  (0x5554aad55, [(9, 0xaaab552aa), (19, 0x5554aad55)]),
  (0xaad57, [(9, 0xffff552a8), (19, 0xaad57), (35, 0xffff552a8)]),
  (0xffffcad57, [(9, 0x352a8), (15, 0xffffcad57), (17, 0x352a8)]),
  (0x2d55, [(9, 0xfffffd2aa), (13, 0x2d55)]),
  (0x5554a9555, [(12, 0x5554a9555), (19, 0x5554a9555)]),
  (0xaaaa81fff, [(12, 0xaaaa81fff), (34, 0x55557e000)]),
  (0xfff0a9557, [(12, 0xfff0a9557), (19, 0xfff0a9557), (23, 0xf56aa8)]),
  (0xffff29557, [(12, 0xffff29557), (17, 0xffff29557), (19, 0xd6aa8)]),
  (0xffa8abfff, [(19, 0xffa8abfff), (26, 0x5754000)]),
  (0xfcaaa95ff, [(12, 0xfcaaa95ff), (27, 0xfcaaa95ff), (29, 0x35556a00)]),
  (0x2aaaa957f, [(12, 0x2aaaa957f), (33, 0x2aaaa957f), (35, 0xd55556a80)]),
  (0xfff2a95ff, [(12, 0xfff2a95ff), (21, 0xfff2a95ff), (23, 0xd56a00)]),
  (0x5556a9555, [(12, 0x5556a9555), (20, 0xaaa956aaa)]),
  (0xfffca95ff, [(12, 0xfffca95ff), (19, 0xfffca95ff), (21, 0x356a00)]),
  (0x7c01555, [(12, 0x7c01555), (21, 0xff83feaaa), (26, 0x7c01555)]),
  (0xffa801fff, [(12, 0xffa801fff), (26, 0x57fe000)]),
  (0x1aaaad55, [(9, 0xfe55552aa), (26, 0xfe55552aa), (28, 0x1aaaad55)]),
  (0x6aaaad55, [(9, 0xf955552aa), (28, 0xf955552aa), (30, 0x6aaaad55)]),
  (0x5aaaaad55, [(9, 0xa555552aa), (30, 0xa555552aa)]),
  (0xffcaaad5f, [(9, 0x35552a0), (23, 0xffcaaad5f), (25, 0x35552a0)]),
  (0xc02aaad55, [(9, 0x3fd5552aa), (25, 0xc02aaad55), (33, 0x3fd5552aa)]),
  (0x5502aad55, [(9, 0xaafd552aa), (21, 0x5502aad55)]),
  (0x5552aad55, [(9, 0xaaad552aa), (21, 0x5552aad55)]),
  (0x7ff2aad55, [(9, 0x800d552aa), (21, 0x7ff2aad55), (23, 0x800d552aa)]),
]

def patternData23 : Array Pattern := #[
  (0xaaa8abf57, [(7, 0x5557540a8), (19, 0xaaa8abf57), (34, 0x5557540a8)]),
  (0x2abfd, [(1, 0xffffd5402), (17, 0x2abfd)]),
  (0x55552aaad, [(1, 0xaaaad5552), (17, 0x55552aaad)]),
  (0x7fff2aaad, [(1, 0x8000d5552), (17, 0x7fff2aaad), (19, 0x8000d5552)]),
  (0x5000aaaad, [(1, 0xafff55552), (19, 0x5000aaaad)]),
  (0x5540aaaad, [(1, 0xaabf55552), (19, 0x5540aaaad)]),
  (0x5554aaaad, [(1, 0xaaab55552), (19, 0x5554aaaad)]),
  (0x7ffcaaaad, [(1, 0x800355552), (19, 0x7ffcaaaad), (21, 0x800355552)]),
  (0x5502aaaad, [(1, 0xaafd55552), (21, 0x5502aaaad)]),
  (0x5552aaaad, [(1, 0xaaad55552), (21, 0x5552aaaad)]),
  (0x7ff2aaaad, [(1, 0x800d55552), (21, 0x7ff2aaaad), (23, 0x800d55552)]),
  (0xc000aaaad, [(1, 0x3fff55552), (19, 0xc000aaaad), (33, 0x3fff55552)]),
  (0xc0002aaad, [(1, 0x3fffd5552), (17, 0xc0002aaad), (33, 0x3fffd5552)]),
  (0x7fffcaaad, [(1, 0x800035552), (15, 0x7fffcaaad), (17, 0x800035552)]),
  (0x2aad, [(1, 0xfffffd552), (13, 0x2aad)]),
  (0xb557, [(11, 0xfffff4aa8), (15, 0xb557), (35, 0xfffff4aa8)]),
  (0xd, [(1, 0xffffffff2), (3, 0xd)]),
  (0xb57f, [(11, 0xfffff4a80), (15, 0xb57f), (35, 0xfffff4a80)]),
  (0x80000b57f, [(11, 0x7ffff4a80), (15, 0x80000b57f), (34, 0x7ffff4a80)]),
  (0x55552afd5, [(5, 0xaaaad502a), (17, 0x55552afd5)]),
  (0xcaaaaaad5, [(5, 0x35555552a), (31, 0xcaaaaaad5), (33, 0x35555552a)]),
  (0x7caaaaad5, [(5, 0x83555552a), (27, 0x7caaaaad5), (29, 0x83555552a)]),
  (0x72aaaaad5, [(5, 0x8d555552a), (29, 0x72aaaaad5), (31, 0x8d555552a)]),
  (0x282aabfff, [(25, 0x282aabfff), (33, 0x282aabfff), (35, 0xd7d554000)]),
  (0x2a2aabfff, [(25, 0x2a2aabfff), (33, 0x2a2aabfff), (35, 0xd5d554000)]),
  (0xaaaa9557, [(12, 0xaaaa9557), (31, 0xaaaa9557), (35, 0xf55556aa8)]),
  (0xcaaaa9557, [(12, 0xcaaaa9557), (31, 0xcaaaa9557), (33, 0x355556aa8)]),
  (0xf2aaa9557, [(12, 0xf2aaa9557), (29, 0xf2aaa9557), (31, 0xd5556aa8)]),
  (0xfff2a9557, [(12, 0xfff2a9557), (21, 0xfff2a9557), (23, 0xd56aa8)]),
  (0xfffca9557, [(12, 0xfffca9557), (19, 0xfffca9557), (21, 0x356aa8)]),
  (0x555549555, [(12, 0x555549555), (15, 0x555549555)]),
  (0xf80000fff, [(11, 0xf80000fff), (30, 0x7ffff000)]),
]

def patternData24 : Array Pattern := #[
  (0x2aab55, [(7, 0xfffd554aa), (21, 0x2aab55)]),
  (0xfff2aab5f, [(7, 0xd554a0), (21, 0xfff2aab5f), (23, 0xd554a0)]),
  (0xfffcaab5f, [(7, 0x3554a0), (19, 0xfffcaab5f), (21, 0x3554a0)]),
  (0xffff2ab5f, [(7, 0xd54a0), (17, 0xffff2ab5f), (19, 0xd54a0)]),
  (0xab55, [(7, 0xfffff54aa), (15, 0xab55)]),
  (0x7ff003555, [(11, 0x800ffcaaa), (13, 0x7ff003555), (23, 0x800ffcaaa)]),
  (0x7fc02b555, [(11, 0x803fd4aaa), (17, 0x7fc02b555), (25, 0x803fd4aaa)]),
  (0xc00002b57, [(7, 0x3ffffd4a8), (13, 0xc00002b57), (33, 0x3ffffd4a8)]),
  (0xc00000b57, [(7, 0x3fffff4a8), (11, 0xc00000b57), (33, 0x3fffff4a8)]),
  (0x5557cbd55, [(9, 0xaaa8342aa), (15, 0x5557cbd55), (17, 0xaaa8342aa)]),
  (0x41aaabd55, [(9, 0xbe55542aa), (26, 0xbe55542aa), (28, 0x41aaabd55)]),
  (0xaa0000355, [(7, 0x55ffffcaa), (9, 0xaa0000355), (34, 0x55ffffcaa)]),
  (0x5557c0355, [(7, 0xaaa83fcaa), (9, 0x5557c0355), (17, 0xaaa83fcaa)]),
  (0x5555c0355, [(7, 0xaaaa3fcaa), (9, 0x5555c0355), (17, 0xaaaa3fcaa)]),
  (0x157d, [(1, 0xfffffea82), (12, 0x157d)]),
  (0x155d, [(1, 0xfffffeaa2), (12, 0x155d)]),
  (0x5552aabd5, [(5, 0xaaad5542a), (21, 0x5552aabd5)]),
  (0x5550aabd5, [(5, 0xaaaf5542a), (19, 0x5550aabd5)]),
  (0x2bd5, [(5, 0xfffffd42a), (13, 0x2bd5)]),
  (0xc0aaaaad5, [(5, 0x3f555552a), (27, 0xc0aaaaad5), (33, 0x3f555552a)]),
  (0xc2aaaaad5, [(5, 0x3d555552a), (29, 0xc2aaaaad5), (33, 0x3d555552a)]),
  (0xc00000ab7, [(3, 0x3fffff548), (11, 0xc00000ab7), (33, 0x3fffff548)]),
  (0x7fc0aad55, [(9, 0x803f552aa), (19, 0x7fc0aad55), (25, 0x803f552aa)]),
  (0x2aad5f, [(9, 0xfffd552a0), (21, 0x2aad5f), (35, 0xfffd552a0)]),
  (0xffc2aad5f, [(9, 0x3d552a0), (21, 0xffc2aad5f), (25, 0x3d552a0)]),
  (0x7ffcaad55, [(9, 0x8003552aa), (19, 0x7ffcaad55), (21, 0x8003552aa)]),
  (0x2ad55, [(9, 0xffffd52aa), (17, 0x2ad55)]),
  (0x7ff02ad55, [(9, 0x800fd52aa), (17, 0x7ff02ad55), (23, 0x800fd52aa)]),
  (0x7fff2ad55, [(9, 0x8000d52aa), (17, 0x7fff2ad55), (19, 0x8000d52aa)]),
  (0xad55, [(9, 0xfffff52aa), (15, 0xad55)]),
  (0xc00002d57, [(9, 0x3ffffd2a8), (13, 0xc00002d57), (33, 0x3ffffd2a8)]),
  (0xc00000d57, [(9, 0x3fffff2a8), (11, 0xc00000d57), (33, 0x3fffff2a8)]),
]

def patternData25 : Array Pattern := #[
  (0x80002b57f, [(11, 0x7fffd4a80), (17, 0x80002b57f), (34, 0x7fffd4a80)]),
  (0xaa2aab57f, [(11, 0x55d554a80), (25, 0xaa2aab57f), (34, 0x55d554a80)]),
  (0x7f2aaaad5, [(5, 0x80d55552a), (25, 0x7f2aaaad5), (27, 0x80d55552a)]),
  (0xaaad5, [(5, 0xffff5552a), (19, 0xaaad5)]),
  (0xff00aaad7, [(5, 0xff55528), (19, 0xff00aaad7), (27, 0xff55528)]),
  (0xffff2aad7, [(5, 0xd5528), (17, 0xffff2aad7), (19, 0xd5528)]),
  (0xaad5, [(5, 0xfffff552a), (15, 0xaad5)]),
  (0x2ad5, [(5, 0xfffffd52a), (13, 0x2ad5)]),
  (0xc00000ad7, [(5, 0x3fffff528), (11, 0xc00000ad7), (33, 0x3fffff528)]),
  (0xaaaad5, [(5, 0xfff55552a), (23, 0xaaaad5)]),
  (0x800aab57f, [(11, 0x7ff554a80), (23, 0x800aab57f), (34, 0x7ff554a80)]),
  (0x8002ab57f, [(11, 0x7ffd54a80), (21, 0x8002ab57f), (34, 0x7ffd54a80)]),
  (0xffcaaaadf, [(5, 0x3555520), (23, 0xffcaaaadf), (25, 0x3555520)]),
  (0x7fcaaaad5, [(5, 0x80355552a), (23, 0x7fcaaaad5), (25, 0x80355552a)]),
  (0x2aaad5, [(5, 0xfffd5552a), (21, 0x2aaad5)]),
  (0xfe00015ff, [(12, 0xfe00015ff), (28, 0x1fffea00)]),
  (0x7c02aaad5, [(5, 0x83fd5552a), (21, 0x7c02aaad5), (29, 0x83fd5552a)]),
  (0x7f02aaad5, [(5, 0x80fd5552a), (21, 0x7f02aaad5), (27, 0x80fd5552a)]),
  (0x7ff2aaad5, [(5, 0x800d5552a), (21, 0x7ff2aaad5), (23, 0x800d5552a)]),
  (0x2aad5, [(5, 0xffffd552a), (17, 0x2aad5)]),
  (0xaa0003fff, [(13, 0xaa0003fff), (34, 0x55fffc000)]),
  (0x1fc001555, [(12, 0x1fc001555), (25, 0xe03ffeaaa), (32, 0x1fc001555)]),
  (0x554aa8d55, [(9, 0xaab5572aa), (11, 0x554aa8d55), (23, 0x554aa8d55)]),
  (0x554aa8355, [(7, 0xaab557caa), (9, 0x554aa8355), (23, 0x554aa8355)]),
  (0xfe00003ff, [(9, 0xfe00003ff), (28, 0x1ffffc00)]),
  (0xff80003ff, [(9, 0xff80003ff), (26, 0x7fffc00)]),
  (0xff80000ff, [(7, 0xff80000ff), (26, 0x7ffff00)]),
  (0x554aaaa3f, [(5, 0x554aaaa3f), (23, 0x554aaaa3f), (35, 0xaab5555c0)]),
  (0x85ff2bfff, [(17, 0x85ff2bfff), (19, 0x7a00d4000), (30, 0x85ff2bfff), (34, 0x7a00d4000)]),
  (0xa80001fff, [(12, 0xa80001fff), (34, 0x57fffe000)]),
  (0xe80001fff, [(12, 0xe80001fff), (32, 0x17fffe000)]),
  (0x500000d55, [(9, 0xafffff2aa), (11, 0x500000d55)]),
]

def patternData26 : Array Pattern := #[
  (0xe000003ff, [(9, 0xe000003ff), (32, 0x1fffffc00)]),
  (0x500000f55, [(7, 0xafffff0aa), (11, 0x500000f55)]),
  (0x52aaa8f55, [(7, 0xad55570aa), (11, 0x52aaa8f55), (29, 0x52aaa8f55)]),
  (0x500000355, [(7, 0xafffffcaa), (9, 0x500000355)]),
  (0x52aaa8d55, [(9, 0xad55572aa), (11, 0x52aaa8d55), (29, 0x52aaa8d55)]),
  (0x52aaa8355, [(7, 0xad5557caa), (9, 0x52aaa8355), (29, 0x52aaa8355)]),
  (0x52aaaaa3f, [(5, 0x52aaaaa3f), (29, 0x52aaaaa3f), (35, 0xad55555c0)]),
  (0x7aaaa9555, [(12, 0x7aaaa9555), (30, 0x855556aaa)]),
  (0xffff215ff, [(12, 0xffff215ff), (17, 0xffff215ff), (19, 0xdea00)]),
  (0xffe000fff, [(11, 0xffe000fff), (24, 0x1fff000)]),
  (0x5555a1555, [(12, 0x5555a1555), (18, 0xaaaa5eaaa)]),
  (0xaaaa1fff, [(12, 0xaaaa1fff), (31, 0xaaaa1fff), (35, 0xf5555e000)]),
  (0xcaaa81fff, [(12, 0xcaaa81fff), (31, 0xcaaa81fff), (33, 0x35557e000)]),
  (0xffff2a3ff, [(9, 0xffff2a3ff), (17, 0xffff2a3ff), (19, 0xd5c00)]),
  (0x555528d55, [(9, 0xaaaad72aa), (11, 0x555528d55), (17, 0x555528d55)]),
  (0x55552a8ff, [(7, 0x55552a8ff), (17, 0x55552a8ff), (35, 0xaaaad5700)]),
  (0xfffe81fff, [(12, 0xfffe81fff), (20, 0x17e000)]),
  (0x1aaa81555, [(12, 0x1aaa81555), (30, 0xe5557eaaa), (32, 0x1aaa81555)]),
  (0xffff28fff, [(11, 0xffff28fff), (17, 0xffff28fff), (19, 0xd7000)]),
  (0xfffd2a0ff, [(7, 0xfffd2a0ff), (17, 0xfffd2a0ff), (21, 0x2d5f00)]),
  (0xfffd2a8ff, [(7, 0xfffd2a8ff), (17, 0xfffd2a8ff), (21, 0x2d5700)]),
  (0x555528355, [(7, 0xaaaad7caa), (9, 0x555528355), (17, 0x555528355)]),
  (0x55552aa3f, [(5, 0x55552aa3f), (17, 0x55552aa3f), (35, 0xaaaad55c0)]),
  (0x55552aa8f, [(3, 0x55552aa8f), (17, 0x55552aa8f), (35, 0xaaaad5570)]),
  (0x555548d55, [(9, 0xaaaab72aa), (11, 0x555548d55), (15, 0x555548d55)]),
  (0x1ff01555, [(12, 0x1ff01555), (19, 0xfe00feaaa), (28, 0x1ff01555)]),
  (0x7f01555, [(12, 0x7f01555), (19, 0xff80feaaa), (26, 0x7f01555)]),
  (0xffea03fff, [(13, 0xffea03fff), (24, 0x15fc000)]),
  (0xfffcaaa3f, [(5, 0xfffcaaa3f), (19, 0xfffcaaa3f), (21, 0x3555c0)]),
  (0x5554abfd5, [(5, 0xaaab5402a), (19, 0x5554abfd5)]),
  (0xfffca83ff, [(9, 0xfffca83ff), (19, 0xfffca83ff), (21, 0x357c00)]),
  (0xfffcaa8ff, [(7, 0xfffcaa8ff), (19, 0xfffcaa8ff), (21, 0x355700)]),
]

def patternData27 : Array Pattern := #[
  (0x5554a8355, [(7, 0xaaab57caa), (9, 0x5554a8355), (19, 0x5554a8355)]),
  (0x5554a8fd5, [(5, 0xaaab5702a), (11, 0x5554a8fd5), (19, 0x5554a8fd5)]),
  (0x55540bfd5, [(5, 0xaaabf402a), (15, 0x55540bfd5)]),
  (0x5554a80d5, [(5, 0xaaab57f2a), (7, 0x5554a80d5), (19, 0x5554a80d5)]),
  (0x5554abff5, [(3, 0xaaab5400a), (19, 0x5554abff5)]),
  (0x5554aaa8f, [(3, 0x5554aaa8f), (19, 0x5554aaa8f), (35, 0xaaab55570)]),
  (0x555403f55, [(7, 0xaaabfc0aa), (13, 0x555403f55)]),
  (0x555400f55, [(7, 0xaaabff0aa), (11, 0x555400f55)]),
  (0x555400355, [(7, 0xaaabffcaa), (9, 0x555400355)]),
  (0x555400035, [(3, 0xaaabfffca), (5, 0x555400035)]),
  (0x55540bff5, [(3, 0xaaabf400a), (15, 0x55540bff5)]),
  (0x5554aaaa3, [(1, 0x5554aaaa3), (19, 0x5554aaaa3), (35, 0xaaab5555c)]),
  (0x55552aaa3, [(1, 0x55552aaa3), (17, 0x55552aaa3), (35, 0xaaaad555c)]),
  (0x1aaaa1555, [(12, 0x1aaaa1555), (30, 0xe5555eaaa), (32, 0x1aaaa1555)]),
  (0x55554aaa3, [(1, 0x55554aaa3), (15, 0x55554aaa3), (35, 0xaaaab555c)]),
  (0x55554bffd, [(1, 0xaaaab4002), (15, 0x55554bffd)]),
  (0x555548355, [(7, 0xaaaab7caa), (9, 0x555548355), (15, 0x555548355)]),
  (0x55554aa8f, [(3, 0x55554aa8f), (15, 0x55554aa8f), (35, 0xaaaab5570)]),
  (0x55554bff5, [(3, 0xaaaab400a), (15, 0x55554bff5)]),
  (0x55554bfd5, [(5, 0xaaaab402a), (15, 0x55554bfd5)]),
  (0x7001555, [(12, 0x7001555), (23, 0xff8ffeaaa), (26, 0x7001555)]),
  (0x801cabfff, [(19, 0x801cabfff), (21, 0x7fe354000), (24, 0x801cabfff), (34, 0x7fe354000)]),
  (0xfff009557, [(12, 0xfff009557), (15, 0xfff009557), (23, 0xff6aa8)]),
  (0x554aaaa8f, [(3, 0x554aaaa8f), (23, 0x554aaaa8f), (35, 0xaab555570)]),
  (0x8152abfff, [(21, 0x8152abfff), (28, 0x8152abfff), (34, 0x7ead54000)]),
  (0x5552a8d55, [(9, 0xaaad572aa), (11, 0x5552a8d55), (21, 0x5552a8d55)]),
  (0x5552a8355, [(7, 0xaaad57caa), (9, 0x5552a8355), (21, 0x5552a8355)]),
  (0x5552aaa8f, [(3, 0x5552aaa8f), (21, 0x5552aaa8f), (35, 0xaaad55570)]),
  (0x5552a803f, [(5, 0x5552a803f), (21, 0x5552a803f), (35, 0xaaad57fc0)]),
  (0x5552aaa3f, [(5, 0x5552aaa3f), (21, 0x5552aaa3f), (35, 0xaaad555c0)]),
  (0x2aaaa9555, [(12, 0x2aaaa9555), (33, 0x2aaaa9555)]),
  (0xfa0aabfff, [(23, 0xfa0aabfff), (30, 0x5f554000)]),
]

def patternData28 : Array Pattern := #[
  (0x54aaaaa3f, [(5, 0x54aaaaa3f), (27, 0x54aaaaa3f), (35, 0xab55555c0)]),
  (0x54aaabfd5, [(5, 0xab555402a), (27, 0x54aaabfd5)]),
  (0x552aaaa3f, [(5, 0x552aaaa3f), (25, 0x552aaaa3f), (35, 0xaad5555c0)]),
  (0x552aabfd5, [(5, 0xaad55402a), (25, 0x552aabfd5)]),
  (0xa002abfff, [(21, 0xa002abfff), (34, 0x5ffd54000)]),
  (0xa000abfff, [(19, 0xa000abfff), (34, 0x5fff54000)]),
  (0xa0002bfff, [(17, 0xa0002bfff), (34, 0x5fffd4000)]),
  (0xa00001fff, [(12, 0xa00001fff), (34, 0x5ffffe000)]),
  (0x7fe001555, [(12, 0x7fe001555), (24, 0x801ffeaaa)]),
  (0xcaaaa8fff, [(11, 0xcaaaa8fff), (31, 0xcaaaa8fff), (33, 0x355557000)]),
  (0x4aaaab555, [(11, 0xb55554aaa), (31, 0x4aaaab555)]),
  (0x4aaaaa3ff, [(9, 0x4aaaaa3ff), (31, 0x4aaaaa3ff), (35, 0xb55555c00)]),
  (0xaaaa9fff, [(12, 0xaaaa9fff), (31, 0xaaaa9fff), (35, 0xf55556000)]),
  (0x55554aa3f, [(5, 0x55554aa3f), (15, 0x55554aa3f), (35, 0xaaaab55c0)]),
  (0x4aaaabf55, [(7, 0xb555540aa), (31, 0x4aaaabf55)]),
  (0xcaa0017ff, [(12, 0xcaa0017ff), (31, 0xcaa0017ff), (33, 0x355ffe800)]),
  (0x554aa80ff, [(7, 0x554aa80ff), (23, 0x554aa80ff), (35, 0xaab557f00)]),
  (0x54aaa80ff, [(7, 0x54aaa80ff), (27, 0x54aaa80ff), (35, 0xab5557f00)]),
  (0x54aaa8d55, [(9, 0xab55572aa), (11, 0x54aaa8d55), (27, 0x54aaa8d55)]),
  (0xfcaaa83ff, [(9, 0xfcaaa83ff), (27, 0xfcaaa83ff), (29, 0x35557c00)]),
  (0xf800000ff, [(7, 0xf800000ff), (30, 0x7fffff00)]),
  (0x54aaa8355, [(7, 0xab5557caa), (9, 0x54aaa8355), (27, 0x54aaa8355)]),
  (0x54aaab555, [(11, 0xab5554aaa), (27, 0x54aaab555)]),
  (0x54aaa8fd5, [(5, 0xab555702a), (11, 0x54aaa8fd5), (27, 0x54aaa8fd5)]),
  (0x5400000d5, [(5, 0xabfffff2a), (7, 0x5400000d5)]),
  (0xe0000003f, [(5, 0xe0000003f), (32, 0x1ffffffc0)]),
  (0x54aaabffd, [(1, 0xab5554002), (27, 0x54aaabffd)]),
  (0x52aaa80ff, [(7, 0x52aaa80ff), (29, 0x52aaa80ff), (35, 0xad5557f00)]),
  (0xa00000fff, [(11, 0xa00000fff), (34, 0x5fffff000)]),
  (0x5aaaa9555, [(12, 0x5aaaa9555), (30, 0xa55556aaa)]),
  (0xffffc9557, [(12, 0xffffc9557), (15, 0xffffc9557), (17, 0x36aa8)]),
  (0x855000fff, [(11, 0x855000fff), (30, 0x855000fff), (34, 0x7aafff000)]),
]

def patternData29 : Array Pattern := #[
  (0x84000003f, [(5, 0x84000003f), (30, 0x84000003f), (34, 0x7bfffffc0)]),
  (0xffe0003ff, [(9, 0xffe0003ff), (24, 0x1fffc00)]),
  (0xffe0000ff, [(7, 0xffe0000ff), (24, 0x1ffff00)]),
  (0xff8000fff, [(11, 0xff8000fff), (26, 0x7fff000)]),
  (0x8010003ff, [(9, 0x8010003ff), (24, 0x8010003ff), (34, 0x7fefffc00)]),
  (0x555552a3f, [(5, 0x555552a3f), (13, 0x555552a3f), (35, 0xaaaaad5c0)]),
  (0x555553fd5, [(5, 0xaaaaac02a), (13, 0x555553fd5)]),
  (0x8140003ff, [(9, 0x8140003ff), (28, 0x8140003ff), (34, 0x7ebfffc00)]),
  (0x81400000f, [(3, 0x81400000f), (28, 0x81400000f), (34, 0x7ebfffff0)]),
  (0x8001403ff, [(9, 0x8001403ff), (20, 0x8001403ff), (34, 0x7ffebfc00)]),
  (0x5554000d5, [(5, 0xaaabfff2a), (7, 0x5554000d5)]),
  (0x701555, [(12, 0x701555), (19, 0xfff8feaaa), (22, 0x701555)]),
  (0xff54a8fff, [(11, 0xff54a8fff), (19, 0xff54a8fff), (27, 0xab57000)]),
  (0xffd4a8fff, [(11, 0xffd4a8fff), (19, 0xffd4a8fff), (25, 0x2b57000)]),
  (0xfffca8fff, [(11, 0xfffca8fff), (19, 0xfffca8fff), (21, 0x357000)]),
  (0xffc801fff, [(12, 0xffc801fff), (23, 0xffc801fff), (25, 0x37fe000)]),
  (0xfd52a83ff, [(9, 0xfd52a83ff), (21, 0xfd52a83ff), (29, 0x2ad57c00)]),
  (0x5552a80ff, [(7, 0x5552a80ff), (21, 0x5552a80ff), (35, 0xaaad57f00)]),
  (0x5555000d5, [(5, 0xaaaafff2a), (7, 0x5555000d5)]),
  (0x5555400d5, [(5, 0xaaaabff2a), (7, 0x5555400d5)]),
  (0x5555503d5, [(5, 0xaaaaafc2a), (9, 0x5555503d5)]),
  (0x5555500d5, [(5, 0xaaaaaff2a), (7, 0x5555500d5)]),
  (0x555552a8f, [(3, 0x555552a8f), (13, 0x555552a8f), (35, 0xaaaaad570)]),
  (0x555553ff5, [(3, 0xaaaaac00a), (13, 0x555553ff5)]),
  (0x552aa8d55, [(9, 0xaad5572aa), (11, 0x552aa8d55), (25, 0x552aa8d55)]),
  (0x552aa80ff, [(7, 0x552aa80ff), (25, 0x552aa80ff), (35, 0xaad557f00)]),
  (0xfd2aa83ff, [(9, 0xfd2aa83ff), (25, 0xfd2aa83ff), (29, 0x2d557c00)]),
  (0x552aabf55, [(7, 0xaad5540aa), (25, 0x552aabf55)]),
  (0x5555a9555, [(12, 0x5555a9555), (18, 0xaaaa56aaa)]),
  (0x555503f55, [(7, 0xaaaafc0aa), (13, 0x555503f55)]),
  (0x555543f55, [(7, 0xaaaabc0aa), (13, 0x555543f55)]),
  (0x5555528ff, [(7, 0x5555528ff), (13, 0x5555528ff), (35, 0xaaaaad700)]),
]

def patternData30 : Array Pattern := #[
  (0x555553f55, [(7, 0xaaaaac0aa), (13, 0x555553f55)]),
  (0x2aaa97ff, [(12, 0x2aaa97ff), (29, 0x2aaa97ff), (35, 0xfd5556800)]),
  (0xa97ff, [(12, 0xa97ff), (19, 0xa97ff), (35, 0xffff56800)]),
  (0x5555523ff, [(9, 0x5555523ff), (13, 0x5555523ff), (35, 0xaaaaadc00)]),
  (0x52aaab555, [(11, 0xad5554aaa), (29, 0x52aaab555)]),
  (0xfe0000fff, [(11, 0xfe0000fff), (28, 0x1ffff000)]),
  (0x8040003ff, [(9, 0x8040003ff), (26, 0x8040003ff), (34, 0x7fbfffc00)]),
  (0xfe000003f, [(5, 0xfe000003f), (28, 0x1fffffc0)]),
  (0x80400003f, [(5, 0x80400003f), (26, 0x80400003f), (34, 0x7fbffffc0)]),
  (0x555540035, [(3, 0xaaaabffca), (5, 0x555540035)]),
  (0x555550035, [(3, 0xaaaaaffca), (5, 0x555550035)]),
  (0x555552aa3, [(1, 0x555552aa3), (13, 0x555552aa3), (35, 0xaaaaad55c)]),
  (0x555553ffd, [(1, 0xaaaaac002), (13, 0x555553ffd)]),
]

def pattern (i : ℕ) : Option Pattern :=
  if i < 973 then
    if i < 480 then
      if i < 224 then
        if i < 96 then
          if i < 32 then
            patternData0[i - 0]?
          else
            if i < 64 then
              patternData1[i - 32]?
            else
              patternData2[i - 64]?
        else
          if i < 160 then
            if i < 128 then
              patternData3[i - 96]?
            else
              patternData4[i - 128]?
          else
            if i < 192 then
              patternData5[i - 160]?
            else
              patternData6[i - 192]?
      else
        if i < 352 then
          if i < 288 then
            if i < 256 then
              patternData7[i - 224]?
            else
              patternData8[i - 256]?
          else
            if i < 320 then
              patternData9[i - 288]?
            else
              patternData10[i - 320]?
        else
          if i < 416 then
            if i < 384 then
              patternData11[i - 352]?
            else
              patternData12[i - 384]?
          else
            if i < 448 then
              patternData13[i - 416]?
            else
              patternData14[i - 448]?
    else
      if i < 736 then
        if i < 608 then
          if i < 544 then
            if i < 512 then
              patternData15[i - 480]?
            else
              patternData16[i - 512]?
          else
            if i < 576 then
              patternData17[i - 544]?
            else
              patternData18[i - 576]?
        else
          if i < 672 then
            if i < 640 then
              patternData19[i - 608]?
            else
              patternData20[i - 640]?
          else
            if i < 704 then
              patternData21[i - 672]?
            else
              patternData22[i - 704]?
      else
        if i < 864 then
          if i < 800 then
            if i < 768 then
              patternData23[i - 736]?
            else
              patternData24[i - 768]?
          else
            if i < 832 then
              patternData25[i - 800]?
            else
              patternData26[i - 832]?
        else
          if i < 928 then
            if i < 896 then
              patternData27[i - 864]?
            else
              patternData28[i - 896]?
          else
            if i < 960 then
              patternData29[i - 928]?
            else
              patternData30[i - 960]?
  else none

def programData0 : Array Block := #[
  ([(508, 1), (390, 0), (445, 1), (754, 1), (156, 1), (350, 1), (389, 1), (409, 1), (451, 2), (570, 1), (714, 2), (800, 1), (107, 1), (394, 1), (449, 1), (513, 1), (574, 1), (599, 1), (625, 1), (711, 2), (793, 2), (68, 1), (79, 1), (199, 1), (375, 1), (535, 0), (537, 0), (538, 1), (539, 1), (540, 1), (569, 1), (623, 2), (656, 2), (658, 2), (690, 1), (735, 2), (841, 1), (432, 1), (510, 1), (511, 1), (517, 1), (520, 1), (523, 1), (524, 1), (525, 1), (568, 0), (618, 2), (689, 1)], [731]),
  ([(156, 1), (389, 1), (394, 1), (409, 1), (436, 1), (445, 1), (509, 1), (511, 1), (517, 1), (520, 1), (523, 1), (524, 1), (525, 1), (587, 3), (703, 1), (774, 1), (798, 1)], [799]),
  ([(96, 0), (448, 1)], [11, 0x800000000, 0, 1]),
  ([(220, 1), (221, 1), (257, 1), (590, 1), (593, 1), (657, 1), (689, 0), (713, 1), (798, 1), (799, 1), (875, 1), (876, 1), (878, 1), (971, 1), (68, 1), (72, 1), (79, 1), (107, 1), (145, 1), (199, 1), (375, 1), (409, 1), (449, 1), (508, 1), (535, 0), (540, 1), (570, 1), (599, 1), (656, 1), (690, 0), (708, 2), (735, 1), (773, 1), (793, 1), (795, 1), (796, 1), (800, 0), (191, 1)], [390]),
  ([(458, 2)], [35, 0x8, 2, 3]),
  ([(395, 1), (508, 1), (390, 0), (444, 1), (445, 1), (456, 1), (524, 1)], [570]),
  ([(156, 1), (389, 1), (409, 1), (436, 1), (445, 1), (509, 1), (524, 1), (701, 2), (703, 1), (704, 1), (775, 1)], [776]),
  ([(96, 0), (448, 1)], [11, 0x800000000, 5, 6]),
  ([(220, 1), (221, 1), (590, 1), (593, 1), (623, 1), (657, 1), (710, 1), (713, 1), (714, 1), (775, 1), (776, 1), (875, 1), (876, 1), (878, 1), (971, 1), (106, 2), (350, 0), (390, 1), (409, 1)], [508]),
  ([(545, 1), (608, 1), (670, 1), (692, 1), (694, 1), (696, 1), (697, 1), (698, 1), (699, 1), (700, 1), (708, 2), (729, 1), (772, 1), (68, 1), (79, 1), (199, 1), (375, 1), (449, 1), (532, 1), (535, 0), (537, 0), (540, 1), (546, 2), (599, 1), (605, 1), (607, 1), (609, 1), (728, 1), (735, 1), (793, 1), (795, 1), (796, 1), (72, 1), (116, 2), (191, 1), (422, 1), (516, 0), (525, 1), (773, 1)], [35, 0x8, 7, 8]),
  ([(189, 1)], [7, 0x1400, 4, 9]),
  ([(103, 1), (218, 1), (237, 1), (238, 1), (255, 1), (509, 0), (546, 2), (547, 2), (586, 1), (624, 1), (662, 1), (664, 1), (689, 0), (690, 0), (709, 2), (735, 1), (738, 1), (740, 1), (744, 1), (747, 1), (748, 1), (750, 1), (773, 1), (793, 1), (795, 1), (796, 1), (800, 0), (68, 1), (72, 1), (79, 1), (96, 0), (116, 2), (191, 1), (375, 1), (390, 0), (395, 1), (396, 1), (422, 1), (444, 1), (445, 1), (456, 1), (524, 1), (525, 1)], [570]),
  ([(276, 0), (397, 0), (452, 0), (835, 1), (178, 1), (186, 1), (391, 1), (548, 1), (613, 1), (640, 1), (669, 1), (672, 1), (712, 1), (715, 1), (730, 1), (732, 1), (733, 1), (734, 1), (794, 1), (797, 1), (40, 1), (98, 0), (243, 1), (261, 1), (299, 1), (387, 1), (639, 1), (671, 1), (943, 2), (62, 1), (133, 1), (165, 1), (192, 1), (201, 1), (228, 1), (420, 0), (641, 1), (17, 1), (90, 1), (114, 1), (421, 0), (612, 1), (790, 1), (0, 1), (82, 1), (691, 1)], [1, 0x1550, 10, 11]),
  ([(390, 1)], [508]),
  ([(155, 1), (509, 1), (528, 0), (549, 1), (701, 2), (704, 2), (731, 2), (775, 1)], [776]),
  ([(508, 1), (510, 1), (516, 1), (530, 1), (568, 0), (569, 1), (609, 2), (612, 0), (625, 1), (658, 2), (800, 1), (801, 1), (899, 0)], [155]),
  ([(156, 1), (389, 1), (409, 1), (462, 0), (470, 2), (556, 1), (561, 1), (570, 1), (574, 1), (580, 1), (583, 1), (201, 1), (535, 0), (538, 1), (539, 1), (540, 1), (543, 0), (551, 1), (560, 1), (579, 1), (733, 1), (734, 1), (859, 1), (537, 0), (841, 1), (517, 1), (520, 1), (523, 1), (524, 1), (525, 1), (526, 0), (558, 1), (929, 1)], [11, 0xa000000, 14, 15]),
  ([], [11, 0x80aa20000, 13, 16]),
  ([(439, 1), (442, 1), (529, 1), (537, 0), (546, 2), (561, 1), (575, 1), (576, 1), (579, 1), (582, 1), (612, 1), (709, 1), (713, 1), (730, 1), (775, 1), (776, 1), (777, 1), (790, 1), (928, 0), (929, 1), (447, 1), (508, 1), (525, 1), (551, 1), (563, 1), (570, 1), (598, 0), (609, 1), (625, 1), (690, 1), (729, 1), (735, 1), (751, 1), (754, 1), (769, 1), (770, 1), (771, 1), (778, 1), (785, 0), (800, 1), (803, 0), (810, 1), (811, 1), (819, 0), (868, 0), (875, 2), (936, 0), (96, 0)], [516]),
  ([(452, 0), (453, 0), (463, 2), (545, 1), (608, 1), (692, 1), (694, 1), (695, 1), (696, 1), (698, 1), (699, 1), (700, 1), (768, 1), (772, 1), (781, 1), (831, 1), (79, 1), (98, 0), (158, 1), (182, 1), (199, 1), (497, 2), (532, 1), (605, 1), (669, 1), (670, 1), (697, 1), (40, 1), (247, 1), (335, 1), (348, 1), (387, 1), (449, 1), (599, 1), (606, 1), (607, 1), (165, 1), (227, 1), (228, 1), (514, 0), (527, 0), (915, 2), (3, 1), (17, 1), (38, 1), (39, 1), (110, 1), (691, 1)], [9, 0x800000000, 17, 18]),
  ([(390, 1), (448, 2), (590, 1), (593, 1)], [598]),
  ([(220, 1), (221, 1), (590, 1), (593, 1), (618, 1), (657, 1), (658, 1), (804, 1), (808, 1), (875, 1), (876, 1), (878, 1), (79, 1), (199, 1), (201, 1), (395, 1), (444, 1), (456, 1), (594, 1), (596, 0), (598, 1), (623, 1), (754, 1), (351, 0), (392, 1), (398, 0), (457, 0), (551, 1), (601, 1), (673, 0), (777, 0)], [780]),
  ([(445, 1), (448, 1), (705, 0), (706, 0), (753, 1), (754, 1), (351, 0), (392, 1), (394, 1), (395, 1), (398, 0), (436, 1), (456, 1), (457, 0), (551, 1), (800, 1), (805, 2), (79, 1), (199, 1), (393, 0), (513, 1), (520, 1), (550, 0)], [573]),
  ([(156, 1), (389, 1), (409, 1), (460, 0), (462, 0), (704, 1), (751, 1)], [35, 0x80, 21, 22]),
  ([], [11, 0x8002a0000, 20, 23]),
  ([(97, 1), (448, 1), (572, 1), (626, 1), (651, 1), (804, 1), (808, 1), (812, 1), (855, 1), (869, 1), (881, 1), (891, 1), (79, 1), (199, 1), (201, 1), (390, 0), (395, 1), (409, 1), (444, 1), (456, 1), (460, 0), (462, 0), (473, 1), (754, 1), (351, 0), (392, 1), (398, 0), (457, 0), (551, 1), (800, 1), (805, 2), (393, 0), (520, 1), (550, 0)], [573]),
  ([(584, 2)], [35, 0x20, 24, 25]),
  ([(390, 1), (448, 2), (590, 1), (593, 1)], [598]),
  ([(220, 1), (221, 1), (590, 1), (593, 1), (618, 1), (623, 1), (657, 1), (658, 1), (789, 1), (804, 1), (875, 1), (876, 1), (201, 1), (395, 1), (444, 1), (456, 1), (596, 0), (598, 1), (754, 1), (351, 0), (392, 1), (398, 0), (457, 0), (551, 1), (601, 1), (673, 0), (777, 0)], [780]),
  ([(445, 1), (448, 1), (547, 0), (705, 0), (706, 0), (754, 1), (351, 0), (392, 1), (395, 1), (398, 0), (436, 1), (456, 1), (457, 0), (550, 0), (551, 1), (561, 1), (575, 0), (580, 1), (596, 0)], [601]),
  ([(156, 1), (389, 1), (409, 1), (460, 0), (462, 0), (704, 1), (751, 1)], [35, 0x80, 28, 29]),
  ([(675, 1), (677, 1), (679, 1), (680, 1), (681, 1), (683, 1), (686, 1), (687, 1), (688, 1), (79, 1), (199, 1), (634, 2), (660, 1), (674, 1)], [11, 0x8002a0000, 27, 30]),
]

def programData1 : Array Block := #[
  ([(617, 0), (629, 2), (633, 1), (635, 1), (638, 1), (756, 1), (758, 1), (787, 1), (788, 1), (803, 1), (806, 1), (807, 1), (809, 1), (814, 1), (816, 1), (819, 1), (101, 0), (134, 1), (139, 1), (226, 1), (270, 1), (386, 1), (757, 1), (802, 1), (813, 1), (817, 1), (818, 1), (801, 0), (810, 0), (811, 0), (773, 1)], [3, 0x1540, 26, 31]),
  ([(390, 1), (448, 2), (590, 1), (593, 1)], [598]),
  ([(351, 1), (396, 1), (469, 0), (570, 0)], [595]),
  ([(392, 1), (398, 0), (457, 0), (551, 1), (601, 1), (673, 0), (780, 1), (191, 1), (447, 0), (449, 1), (513, 1), (520, 1), (562, 1), (573, 1), (574, 1), (599, 1)], [600]),
  ([(220, 1), (221, 1), (590, 1), (593, 1), (618, 1), (623, 1), (657, 1), (658, 1), (789, 1), (875, 1), (876, 1), (395, 1), (444, 1), (456, 1), (598, 1)], [11, 0x280000, 34, 35]),
  ([(445, 1), (448, 1), (547, 0), (634, 0), (351, 0), (398, 0), (436, 1), (457, 0), (550, 0), (551, 1), (601, 1), (673, 0), (713, 1), (774, 1), (780, 1), (791, 1), (392, 0), (509, 1), (520, 1), (523, 1), (524, 1), (525, 1), (560, 1), (571, 0), (587, 3), (623, 2), (656, 2), (658, 2)], [702]),
  ([(201, 1), (596, 0)], [35, 0x20, 36, 37]),
  ([(175, 0), (520, 0), (561, 0), (571, 1), (595, 1), (598, 1), (861, 0), (875, 2), (351, 0), (392, 1), (393, 1), (395, 1), (396, 1), (398, 0)], [436]),
  ([(156, 1), (389, 1), (409, 1), (460, 0), (462, 0), (552, 0), (704, 1), (751, 1)], [19, 0x555400000, 38, 39]),
  ([(94, 1), (181, 1), (441, 1), (443, 1), (446, 1), (467, 1), (468, 1), (631, 1), (654, 0), (675, 1), (677, 1), (679, 1), (681, 1), (683, 1), (685, 1), (686, 1), (687, 1), (688, 1), (782, 0), (79, 1), (199, 1), (471, 0), (472, 1), (489, 2), (597, 0), (619, 1), (629, 0), (660, 1), (674, 1), (678, 1), (680, 1), (684, 1), (689, 0), (905, 2), (114, 1), (270, 1), (682, 1), (690, 0), (773, 1), (110, 1), (120, 1), (124, 1), (137, 1), (141, 1)], [11, 0x8002a0000, 33, 40]),
  ([(691, 1)], [12, 0x20, 32, 41]),
  ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (124, 0), (223, 0), (260, 0), (262, 0), (269, 0), (390, 0), (437, 0), (460, 0), (462, 0), (545, 0), (567, 0), (568, 0), (590, 1), (632, 0), (640, 0), (643, 0), (657, 1), (772, 1), (875, 1), (876, 1), (878, 1), (905, 2), (906, 0), (907, 2), (39, 0), (79, 1), (121, 0), (141, 0), (168, 0), (171, 0), (199, 1), (201, 1), (268, 0), (351, 0), (393, 0), (394, 1), (398, 0), (409, 1), (457, 0), (536, 1), (550, 0), (551, 1), (557, 0), (566, 0), (573, 0), (574, 1), (599, 1), (610, 1), (619, 1), (636, 0), (656, 2)], [658]),
  ([(435, 1), (440, 1), (454, 1), (455, 1), (461, 1), (463, 0), (465, 1), (474, 1), (480, 2), (497, 2), (604, 1), (653, 0), (700, 1), (725, 2), (815, 1), (833, 1), (835, 1), (870, 1), (873, 1), (957, 1), (958, 1), (960, 1), (969, 1), (970, 1), (43, 1), (310, 2), (411, 2), (669, 1), (40, 1), (247, 1), (263, 1), (294, 2), (335, 1), (345, 1), (347, 1), (348, 1), (387, 1), (667, 1), (165, 1), (227, 1), (228, 1), (258, 1), (259, 1), (622, 1), (90, 1), (118, 1), (225, 1), (388, 1)], [35, 0x554, 42, 43]),
  ([], [12, 0xa0, 19, 44]),
  ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (20, 0), (21, 0), (22, 0), (23, 0), (25, 0), (28, 0), (29, 0), (31, 0), (34, 0), (38, 0), (90, 0), (96, 0), (120, 0), (137, 0), (143, 0), (155, 0), (160, 0), (162, 0), (165, 0), (168, 0), (171, 0), (222, 0), (223, 0), (224, 0), (239, 0), (240, 0), (241, 0), (242, 0), (243, 0), (244, 0), (245, 0), (246, 0), (247, 0), (248, 0), (249, 0), (250, 0), (251, 0), (252, 0), (253, 0), (254, 0), (337, 0), (338, 0), (341, 0), (343, 0), (346, 0), (390, 1)], [391]),
  ([(102, 1), (189, 1)], [35, 0x1000, 45, 46]),
  ([(392, 0), (555, 0), (655, 0), (667, 0), (668, 0), (669, 0), (859, 1), (866, 0), (870, 0), (873, 1), (874, 0), (920, 1), (934, 0), (938, 1), (951, 0), (156, 0), (158, 0), (159, 0), (185, 0), (252, 1), (254, 1), (459, 2), (461, 0), (470, 2), (500, 2), (501, 2), (502, 2), (503, 2), (698, 0), (737, 0), (755, 0), (823, 2)], [835]),
  ([(185, 0), (186, 0), (459, 2), (461, 0)], [470]),
  ([(158, 1), (391, 1), (395, 1), (396, 1), (691, 1), (390, 0), (444, 1), (445, 2), (462, 0), (469, 0), (470, 0), (531, 0), (556, 0), (600, 1)], [751]),
  ([], [11, 0xa8000, 49, 50]),
  ([(156, 0), (177, 0), (563, 0), (669, 0), (691, 0), (831, 0), (833, 0), (835, 0), (841, 1), (847, 2), (866, 0), (874, 0), (916, 1), (920, 0), (929, 1), (930, 1), (951, 0), (967, 1), (969, 0), (161, 1)], [185]),
  ([(7, 1), (35, 1), (36, 1), (222, 1), (224, 1), (242, 1), (243, 1), (262, 1), (333, 1), (334, 1), (335, 1), (342, 1), (347, 1), (348, 1), (387, 1), (620, 1), (621, 1), (622, 1), (941, 2), (38, 1), (39, 1), (227, 1), (258, 1), (267, 1), (270, 1)], [15, 0x1550, 51, 52]),
  ([], [17, 0x2, 48, 53]),
  ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (12, 0), (13, 0), (14, 0), (15, 0), (17, 0), (20, 0), (22, 0), (25, 0), (28, 0), (29, 0), (31, 0), (40, 0), (43, 0), (96, 0), (120, 0), (156, 0), (158, 0), (159, 0), (160, 0), (162, 0), (168, 0), (171, 0), (175, 0), (177, 0), (184, 0), (185, 0), (222, 0), (248, 0)], [252]),
  ([], [35, 0x1000, 54, 55]),
  ([(155, 1), (156, 1), (158, 1), (228, 1), (244, 1), (247, 1), (249, 1), (250, 1), (259, 1), (263, 1), (334, 1), (335, 1), (344, 1), (345, 1), (347, 1), (348, 1), (387, 1), (391, 1), (394, 1), (398, 0), (436, 2), (470, 0), (509, 2), (511, 1), (521, 1), (525, 1), (536, 1), (556, 0), (773, 1), (779, 2), (780, 0), (835, 0), (841, 1), (847, 2), (906, 1), (916, 1), (918, 1), (920, 0), (929, 1), (930, 1), (964, 1), (967, 1), (969, 0), (0, 0)], [1]),
  ([], [11, 0x800000000, 56, 57]),
  ([(159, 1), (182, 1), (186, 1), (254, 1), (264, 1), (265, 1), (266, 1), (271, 1), (334, 1), (335, 1), (438, 1), (442, 1), (544, 1), (559, 1), (561, 1), (564, 1), (669, 1), (707, 2), (713, 2), (773, 1), (929, 1), (0, 0), (1, 0)], [2]),
  ([(103, 1), (218, 1), (236, 1), (237, 1), (238, 1), (255, 1), (515, 0), (586, 1), (662, 1), (663, 1), (665, 1), (666, 1), (738, 1), (740, 1), (741, 1), (742, 1), (744, 1), (745, 1), (747, 1), (748, 1), (750, 1), (79, 1), (199, 1), (497, 2), (578, 0), (664, 1), (746, 1), (201, 1), (510, 0), (512, 0), (743, 1), (513, 0), (580, 0), (739, 1), (749, 1), (191, 1), (409, 1), (583, 0)], [9, 0xa80000000, 58, 59]),
  ([(276, 0)], [1, 0x1550, 47, 60]),
  ([(11, 0), (276, 0), (691, 1), (782, 0), (783, 0), (103, 1), (218, 1), (236, 1), (237, 1), (238, 1), (255, 1), (509, 0), (515, 0), (585, 0), (586, 1), (662, 1), (663, 1), (665, 1), (666, 1), (738, 1), (740, 1), (741, 1), (742, 1), (744, 1), (745, 1), (747, 1), (748, 1), (750, 1), (905, 2), (114, 1), (199, 1), (201, 1), (390, 0), (460, 0), (462, 0), (552, 0), (578, 0), (619, 1), (664, 1), (709, 0), (736, 0), (746, 1), (751, 1), (866, 1), (883, 1), (110, 1), (120, 1), (124, 1), (229, 1), (267, 1), (270, 1), (409, 1), (510, 0), (512, 0), (531, 0), (563, 1), (645, 1), (704, 1), (743, 1), (395, 1), (444, 1), (456, 1), (513, 0), (540, 1), (580, 0), (713, 0), (739, 1)], [749]),
  ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (124, 0), (223, 0), (260, 0), (262, 0), (269, 0), (390, 0), (437, 0), (460, 0), (462, 0), (545, 0), (552, 0), (567, 0), (568, 0), (632, 0), (640, 0), (643, 0), (646, 0), (772, 1), (866, 1), (883, 1), (905, 2), (906, 0), (907, 2), (39, 0), (105, 0), (121, 0), (141, 0), (168, 0), (171, 0), (268, 0), (351, 0), (394, 1), (398, 0), (409, 1), (457, 0), (550, 0), (551, 1), (557, 0), (561, 1), (566, 0), (573, 0), (610, 1), (619, 1), (628, 0), (636, 0), (897, 0), (913, 2), (918, 0), (922, 0), (108, 0), (114, 1), (137, 0), (155, 0), (166, 2), (199, 1), (201, 1), (270, 1), (272, 0)], [386]),
]

def programData2 : Array Block := #[
  ([], [35, 0x554, 62, 63]),
  ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (20, 0), (21, 0), (22, 0), (23, 0), (25, 0), (28, 0), (29, 0)], [34]),
  ([(94, 1), (179, 1), (180, 1), (181, 1), (183, 1), (190, 1), (275, 1), (435, 1), (440, 1), (441, 1), (443, 1), (446, 1), (461, 1), (463, 0), (465, 1), (468, 1), (477, 2), (577, 1), (581, 1), (631, 1), (659, 1), (661, 1), (700, 1), (815, 1), (833, 1), (835, 1), (870, 1), (957, 1), (958, 1), (960, 1), (43, 1), (214, 2), (471, 0), (472, 0), (629, 0), (669, 1), (786, 1), (40, 1), (247, 1), (263, 1), (335, 1), (345, 1), (347, 1), (348, 1), (387, 1), (667, 1), (165, 1), (227, 1), (228, 1), (258, 1), (259, 1), (622, 1), (90, 1), (118, 1), (225, 1), (388, 1)], [35, 0x1000, 64, 65]),
  ([(104, 1), (153, 1), (154, 1), (164, 1), (309, 2), (349, 1), (382, 2), (385, 2), (399, 0), (464, 1), (518, 1), (519, 1), (603, 1), (693, 1), (943, 2), (479, 2)], [12, 0xa, 61, 66]),
  ([(45, 1), (84, 1), (95, 1), (152, 1), (157, 0), (231, 1), (404, 1), (488, 1), (727, 1), (830, 1), (848, 1), (46, 0), (151, 1), (219, 0)], [12, 0x2aa, 12, 67]),
  ([(209, 0), (291, 1), (306, 1), (391, 0), (761, 1), (934, 0), (951, 0), (960, 0), (972, 0), (182, 0), (252, 1), (285, 1), (312, 1), (459, 1), (762, 1), (763, 1), (62, 1), (100, 0), (103, 0), (353, 1), (364, 1), (365, 1), (971, 2), (88, 1), (96, 0), (194, 2), (214, 1), (292, 1), (293, 1), (297, 1), (307, 1), (363, 1), (484, 1), (623, 2), (628, 0), (676, 0), (677, 0), (718, 1), (764, 1), (765, 1), (873, 1), (886, 1), (895, 1), (920, 1), (938, 1), (950, 2), (969, 1), (970, 1), (60, 1), (74, 1), (129, 2), (133, 1), (135, 2), (422, 1), (719, 1), (722, 1), (835, 1), (872, 1), (926, 1), (946, 1), (947, 1), (949, 1), (68, 1), (79, 1), (191, 1), (210, 1), (211, 1), (324, 2), (375, 1), (434, 1), (633, 0), (831, 1), (906, 1), (908, 2), (933, 2), (964, 1), (436, 1), (445, 1), (509, 1), (701, 1), (703, 1), (705, 1), (753, 1), (481, 1), (608, 0), (650, 2), (651, 2), (959, 2), (961, 1), (962, 1), (963, 0), (309, 1), (310, 1), (478, 1), (485, 1), (548, 1), (570, 2)], [613]),
  ([(52, 0), (86, 0), (208, 0), (286, 2), (320, 0), (329, 0), (333, 1), (342, 1), (378, 0), (394, 0), (544, 0), (655, 0), (681, 0), (699, 0), (719, 2), (725, 2), (738, 0), (755, 0), (765, 2), (779, 1), (846, 0), (847, 2), (852, 2), (853, 0), (855, 2), (876, 2), (96, 0), (198, 1), (206, 1), (233, 0), (296, 1), (323, 0), (357, 1), (485, 2), (623, 2), (656, 2), (658, 2), (764, 2), (767, 0), (832, 0), (916, 0), (921, 0), (356, 1), (363, 2), (365, 2), (492, 1), (618, 2), (721, 2), (835, 1), (294, 2), (352, 2), (353, 2), (489, 2), (763, 2), (257, 2), (477, 2), (722, 2), (41, 0), (160, 0), (182, 0), (184, 1), (282, 1)], [291]),
  ([(366, 0)], [34, 0x80000, 69, 70]),
  ([(52, 0), (59, 0), (66, 0), (86, 0), (146, 2), (208, 0), (286, 2), (320, 0), (321, 0), (377, 0), (427, 0), (485, 2), (522, 0), (529, 0), (541, 1), (675, 0), (734, 0), (745, 0), (764, 2), (784, 0), (889, 0), (890, 0), (891, 2), (944, 2), (945, 2), (363, 2), (365, 2), (618, 2), (721, 2), (779, 1), (294, 2), (352, 2), (353, 2), (489, 2), (763, 2), (257, 2), (477, 2), (722, 2), (220, 2), (290, 0), (291, 0), (322, 1), (379, 1), (41, 2), (96, 0), (160, 0), (287, 0), (288, 0)], [289]),
  ([(98, 0), (170, 0), (820, 0), (924, 0)], [34, 0x800000, 71, 72]),
  ([(131, 1), (133, 1), (144, 1), (299, 1), (402, 0), (407, 0), (429, 2), (885, 0), (288, 0), (422, 1), (748, 0), (749, 0), (800, 0), (191, 1), (198, 1)], [206]),
  ([(223, 1), (288, 0), (432, 1), (522, 0), (529, 0), (675, 0), (734, 0), (745, 0), (748, 0), (749, 0), (784, 0), (800, 0), (889, 0), (890, 0), (191, 1), (198, 1), (206, 1)], [210]),
  ([(88, 1), (205, 1), (230, 0), (400, 0), (507, 2), (895, 1), (287, 0), (828, 1)], [21, 0x555000000, 74, 75]),
  ([(131, 1), (133, 1), (144, 1), (299, 1), (402, 0), (429, 2), (885, 0), (288, 0), (422, 1), (748, 0), (749, 0), (800, 0), (191, 1), (198, 1), (206, 1)], [210]),
  ([(223, 1), (288, 0), (432, 1), (522, 0), (529, 0), (675, 0), (734, 0), (745, 0), (748, 0), (749, 0), (784, 0), (800, 0), (890, 0), (191, 1), (198, 1), (206, 1)], [210]),
  ([(174, 0), (506, 1), (559, 0), (628, 0), (897, 0), (918, 0), (919, 0), (922, 0), (287, 0), (914, 0), (917, 0)], [21, 0x555000000, 77, 78]),
  ([(55, 0), (56, 0), (61, 0), (69, 0), (70, 0), (78, 0), (87, 0), (216, 0), (217, 0), (218, 0), (317, 0), (356, 1), (373, 2), (492, 1), (605, 0), (632, 0), (635, 0), (646, 0), (660, 0), (672, 0), (873, 1), (906, 0), (907, 2), (910, 0)], [27, 0x540000000, 76, 79]),
  ([(86, 0), (170, 0), (195, 0), (196, 0), (332, 0), (505, 0), (506, 1), (559, 0), (628, 0), (873, 1), (897, 0), (900, 0), (901, 0), (902, 0), (918, 0), (919, 0), (922, 0), (114, 1), (174, 0), (287, 0), (288, 2), (328, 0), (429, 0), (522, 0), (529, 0), (675, 0), (734, 0), (745, 0), (784, 0), (889, 0), (890, 0)], [891]),
  ([(62, 1), (331, 1)], [34, 0x20000000, 80, 81]),
  ([(131, 1), (133, 1), (144, 1), (299, 1), (429, 2), (288, 0), (432, 1), (748, 0), (749, 0), (800, 0), (902, 1), (55, 0), (61, 0), (70, 0), (78, 0), (87, 0), (191, 1), (198, 1), (206, 1), (210, 1)], [211]),
  ([(223, 1), (288, 0), (432, 1), (522, 0), (529, 0), (675, 0), (734, 0), (745, 0), (748, 0), (749, 0), (784, 0), (800, 0), (890, 0), (902, 1), (55, 0), (61, 0), (70, 0), (78, 0), (87, 0), (191, 1), (198, 1), (206, 1), (210, 1)], [211]),
  ([(88, 1), (195, 1), (205, 1), (507, 2), (56, 0), (287, 0)], [21, 0x555000000, 83, 84]),
  ([(288, 2), (328, 0), (429, 0), (522, 0), (529, 0), (675, 0), (734, 0), (745, 0), (784, 0), (890, 0)], [891]),
  ([(191, 1), (198, 1), (206, 1), (210, 1)], [211]),
  ([(114, 1), (174, 0), (506, 1), (559, 0), (628, 0), (897, 0), (918, 0), (919, 0), (922, 0), (287, 0)], [17, 0x800000000, 86, 87]),
  ([(23, 1), (105, 0), (168, 0), (564, 0), (636, 0), (637, 0), (638, 0), (648, 0), (873, 1), (964, 0), (834, 0), (836, 0), (837, 0)], [27, 0x540000000, 85, 88]),
  ([(51, 0), (52, 0), (57, 0), (59, 0), (66, 0), (146, 2), (193, 0), (286, 2), (309, 2), (352, 2), (353, 2), (369, 2), (489, 2), (760, 2), (763, 2), (926, 2), (477, 2), (722, 2), (762, 2), (214, 2), (285, 2), (290, 0), (291, 0), (322, 1), (379, 1), (41, 2), (96, 0), (160, 0), (289, 0), (375, 1), (434, 1), (835, 1), (872, 1), (68, 1), (79, 1), (186, 1), (199, 1), (278, 1), (281, 1), (831, 1)], [29, 0x50aaa8001, 82, 89]),
  ([(355, 1), (359, 1), (361, 1), (487, 1), (491, 1), (716, 1), (720, 1), (724, 1), (766, 1), (956, 1), (72, 1), (77, 1), (82, 1), (89, 1), (92, 1), (107, 1), (137, 1), (141, 1), (145, 1), (147, 1), (192, 1), (201, 1), (207, 1), (226, 1), (279, 1), (283, 1), (284, 1), (314, 1), (318, 1), (326, 1), (409, 1), (610, 1), (39, 1)], [34, 0x2a0000000, 73, 90]),
  ([(41, 2), (214, 1), (292, 1), (293, 1), (297, 1), (307, 1), (311, 1), (322, 1), (379, 1), (477, 1), (484, 1), (496, 2), (623, 2), (646, 0), (676, 0), (677, 0), (763, 1), (869, 2), (873, 1), (877, 1), (62, 1), (296, 1), (353, 1), (357, 1), (360, 1), (362, 1), (363, 1), (384, 1), (414, 2), (493, 1), (494, 1), (633, 0), (642, 1), (764, 1), (857, 1), (858, 1), (860, 2), (893, 2), (895, 1), (60, 1), (63, 1), (203, 1), (356, 1), (383, 1), (405, 1), (408, 1), (489, 1), (490, 1), (492, 1), (495, 1), (931, 0), (939, 1), (135, 1), (148, 1), (352, 1), (481, 1), (485, 1), (841, 0), (862, 0), (889, 1), (906, 1), (908, 2)], [449]),
  ([(182, 0), (291, 1), (292, 1), (293, 1), (306, 1), (307, 1), (391, 0)], [449]),
  ([], [13, 0x555550000, 92, 93]),
  ([(277, 1), (280, 1), (392, 0), (432, 1), (539, 0), (542, 1), (543, 0), (551, 0), (673, 0), (777, 0), (822, 2), (836, 2), (889, 2), (914, 2), (952, 2), (62, 1), (88, 1), (205, 1), (309, 2), (385, 2), (391, 1), (408, 0), (414, 2), (419, 1), (723, 2), (785, 0), (844, 2), (857, 2), (858, 2), (939, 2), (41, 2), (201, 1), (204, 2), (214, 1), (292, 1), (293, 1), (296, 2), (297, 1), (307, 1), (311, 1), (322, 1), (379, 1), (381, 2), (477, 1), (480, 2), (484, 1), (492, 2), (623, 2), (646, 0), (676, 0), (677, 0), (763, 1), (849, 2), (869, 2), (873, 1)], [877]),
]

def programData3 : Array Block := #[
  ([(863, 2)], [17, 0xa800000, 94, 95]),
  ([(545, 1), (556, 1), (570, 1), (608, 1), (670, 1), (694, 1), (696, 1), (697, 1), (768, 1), (770, 2), (781, 1), (864, 1), (914, 2), (62, 1), (88, 1), (158, 1), (203, 1), (205, 1), (296, 1), (310, 2), (357, 1), (381, 2), (382, 2), (383, 2), (391, 1), (408, 1), (414, 2), (416, 2), (432, 0), (449, 1), (485, 2), (531, 1), (532, 1), (599, 1), (605, 1), (606, 1), (607, 1), (761, 1), (763, 1), (769, 2), (921, 0), (967, 0), (135, 1), (214, 1), (292, 1), (293, 1), (297, 1), (307, 1), (356, 1), (360, 1), (362, 1), (363, 1), (379, 1), (484, 1), (490, 2), (492, 1), (493, 1), (494, 1), (495, 1)], [623]),
  ([(835, 1), (872, 1), (831, 1)], [7, 0x1400, 96, 97]),
  ([(160, 1), (171, 1), (214, 1), (292, 1), (293, 1), (297, 1), (307, 1), (309, 2), (311, 1), (337, 1), (385, 2), (411, 2), (414, 2), (416, 2), (466, 1), (477, 1), (484, 1), (531, 1), (534, 1), (545, 1), (623, 2), (646, 0), (673, 1), (676, 0), (677, 0), (763, 1), (867, 0), (869, 2), (873, 1), (892, 1), (896, 1), (898, 1), (920, 1), (934, 1)], [938]),
  ([(68, 1), (79, 1), (199, 1), (278, 1), (281, 1), (288, 2), (329, 1), (375, 1), (427, 0), (434, 1), (318, 0), (339, 1), (370, 1), (561, 0), (611, 0), (712, 0), (716, 0), (742, 0), (848, 1), (861, 0), (865, 0), (868, 0), (875, 2), (940, 2), (941, 2), (942, 2), (96, 0), (175, 0), (410, 1), (779, 1)], [7, 0x555400000, 98, 99]),
  ([(289, 1), (333, 1), (342, 1), (394, 0), (544, 0), (655, 0), (681, 0), (699, 0), (738, 0), (755, 0), (779, 1), (846, 0), (847, 2), (850, 2), (852, 2), (853, 0), (855, 2), (876, 2), (96, 0), (384, 1), (477, 1), (484, 1), (623, 2), (633, 0), (642, 1), (646, 0), (656, 2), (658, 2), (763, 1), (845, 2), (851, 2), (854, 2), (920, 1), (938, 1), (946, 1), (957, 1), (958, 1), (960, 1), (41, 2), (62, 1), (293, 1), (297, 1), (307, 1), (322, 1), (353, 1), (360, 1), (362, 1), (363, 1), (379, 1), (382, 1), (489, 1), (490, 1), (493, 1), (494, 1), (548, 0), (764, 1), (831, 1), (862, 2), (871, 1), (877, 1), (895, 1), (912, 1), (913, 1), (923, 1), (944, 2)], [945]),
  ([(77, 1), (107, 1), (207, 1), (208, 0), (279, 1), (283, 1), (286, 2), (409, 1)], [17, 0x555500000, 100, 101]),
  ([(159, 1), (182, 1), (322, 1), (379, 1), (831, 1), (845, 2), (877, 1), (41, 2), (285, 1), (296, 1), (306, 1), (312, 1), (357, 1), (498, 1), (761, 1), (762, 1), (763, 1), (62, 1), (100, 0), (103, 0), (302, 1), (324, 1), (353, 1), (356, 1), (364, 1), (365, 1), (492, 1), (878, 2), (916, 0), (921, 0), (88, 1), (96, 0), (194, 2), (213, 1), (214, 1), (292, 1), (293, 1), (297, 1), (307, 1), (363, 1), (484, 1), (493, 1), (494, 1), (623, 2), (628, 0), (676, 0), (677, 0), (764, 1), (873, 1), (881, 2), (895, 1), (920, 1), (938, 1), (965, 0), (969, 1), (384, 1), (633, 0), (642, 1), (871, 1), (909, 2), (946, 1), (947, 1), (953, 1), (383, 1), (417, 1), (480, 1), (489, 1), (851, 1), (913, 1), (923, 1), (68, 1), (79, 1), (166, 1), (199, 1), (278, 1), (281, 1), (329, 1), (375, 1), (434, 1), (449, 1), (599, 1), (850, 2), (862, 2), (863, 1), (865, 0), (901, 1), (944, 2), (961, 2), (130, 1), (135, 2), (163, 1), (192, 1), (201, 1), (366, 0), (412, 2), (416, 2), (419, 1), (422, 1), (443, 0), (478, 2), (717, 0)], [719]),
  ([(254, 1), (548, 1), (640, 1), (794, 1), (948, 0), (381, 2), (382, 2), (576, 1), (579, 1), (709, 1), (713, 1), (761, 1), (762, 1), (763, 1), (62, 1), (100, 0), (103, 0), (309, 2), (353, 1), (364, 1), (365, 1), (416, 2), (479, 2), (878, 2), (88, 1), (96, 0), (194, 2), (214, 1), (292, 1), (293, 1), (297, 1), (307, 1), (363, 1), (484, 1), (493, 1), (494, 1), (623, 2), (628, 0), (676, 0), (677, 0), (764, 1), (873, 1), (881, 2), (895, 1), (920, 1), (938, 1), (969, 1), (184, 1), (384, 1), (633, 0), (642, 1), (706, 1), (707, 1), (833, 1), (835, 1), (870, 1), (871, 1), (872, 1), (909, 2), (937, 1), (946, 1), (947, 1), (953, 1), (957, 1), (958, 1), (960, 1), (163, 1), (294, 1), (322, 1), (379, 1), (383, 1), (415, 1), (417, 1), (561, 1), (562, 1), (563, 1), (582, 1), (708, 1), (710, 1), (720, 1), (721, 1), (780, 2), (781, 2), (796, 0), (840, 0), (842, 1)], [847]),
  ([(125, 1), (177, 0), (246, 1), (344, 1), (389, 0), (500, 2), (501, 2), (502, 2), (503, 2), (504, 2), (779, 1), (856, 0), (879, 0), (880, 0), (882, 0), (883, 0), (308, 2), (450, 2)], [9, 0x555540000, 103, 104]),
  ([(86, 0), (98, 0), (170, 0), (320, 0), (367, 0), (378, 0), (380, 0), (418, 0), (491, 1), (724, 1), (355, 1), (359, 1), (361, 1), (413, 1), (72, 1), (82, 1), (89, 1), (92, 1), (131, 1), (133, 1), (137, 1), (141, 1), (144, 1), (145, 1), (299, 1), (326, 1)], [15, 0x555540000, 102, 105]),
  ([(56, 0), (78, 0), (294, 2), (331, 0), (385, 2), (489, 2), (564, 0), (636, 0), (637, 0), (638, 0), (648, 0), (670, 0), (671, 0), (763, 2), (838, 2), (964, 0), (105, 0), (168, 0), (237, 0), (257, 2), (477, 2), (590, 2), (678, 0), (722, 2), (834, 0), (836, 0), (837, 0), (96, 0), (97, 2), (125, 0), (160, 0), (279, 1), (283, 1), (286, 2), (325, 0), (409, 1), (726, 0), (759, 0), (760, 2), (833, 1), (835, 1), (873, 1), (16, 0), (77, 1), (82, 1), (89, 1), (92, 1), (107, 1), (230, 1), (425, 0)], [506]),
  ([(82, 1), (89, 1), (92, 1), (425, 0), (760, 2), (761, 1), (285, 1), (312, 1), (385, 2), (762, 1), (763, 1), (905, 2), (62, 1), (100, 0), (103, 0), (353, 0), (488, 1), (588, 0), (618, 2), (648, 0), (649, 0), (815, 1), (848, 1), (873, 1), (904, 1), (911, 2), (203, 0), (590, 2), (214, 1), (292, 1), (676, 0), (677, 0), (627, 2), (642, 1), (650, 2), (722, 1), (896, 0), (632, 0)], [633]),
  ([(155, 0), (325, 1), (361, 0), (488, 1), (665, 0), (683, 0), (761, 1), (848, 1), (899, 0), (904, 1), (952, 0), (954, 2), (955, 0), (285, 1), (312, 1), (385, 2), (618, 2), (627, 2), (650, 2), (657, 2), (722, 1), (762, 1), (763, 1), (844, 2), (896, 0), (911, 2), (62, 1), (96, 0), (292, 1), (352, 0), (473, 2), (588, 0), (632, 0)], [633]),
  ([(77, 1), (107, 1), (279, 1), (283, 1), (286, 2), (409, 1), (726, 0)], [25, 0x550000000, 108, 109]),
  ([(125, 1), (177, 0), (246, 1), (285, 1), (312, 1), (385, 2), (389, 0), (540, 1), (599, 1), (761, 1), (762, 1), (763, 1), (781, 1), (856, 0), (879, 0), (882, 0), (883, 0), (905, 2), (62, 1), (100, 0), (103, 0), (353, 0), (488, 1), (588, 0), (618, 2), (648, 0), (649, 0), (693, 1), (815, 1), (848, 1), (873, 1), (878, 2), (904, 1), (911, 2), (203, 0), (214, 1), (292, 1), (425, 0), (676, 0), (677, 0), (881, 2), (896, 0), (384, 1)], [633]),
  ([(833, 1), (835, 1), (871, 1), (872, 1)], [15, 0x555540000, 110, 111]),
  ([(160, 1), (169, 1), (203, 0), (285, 1), (312, 1), (336, 1), (385, 2), (425, 0), (531, 1), (545, 1), (761, 1), (762, 1), (763, 1), (826, 1), (884, 0), (920, 0), (930, 1), (935, 0), (969, 0), (62, 1), (96, 1), (100, 0), (103, 0), (220, 1), (221, 1), (353, 0), (488, 1), (588, 0), (590, 1)], [618]),
  ([(86, 0), (170, 0), (195, 0), (196, 0), (505, 0), (506, 1), (559, 0), (628, 0), (897, 0), (918, 0), (919, 0), (922, 0), (174, 0), (914, 0), (915, 2), (917, 0), (913, 2)], [7, 0x540000000, 112, 113]),
  ([(57, 0), (87, 0), (317, 0), (402, 0)], [34, 0x20000000, 107, 114]),
  ([(107, 1), (279, 1), (286, 2), (292, 1), (293, 1), (306, 1), (384, 1), (385, 2), (477, 1), (633, 0), (642, 1), (763, 1), (843, 2), (844, 2), (898, 2), (907, 2), (911, 2), (953, 0), (62, 1), (297, 1), (353, 1), (383, 1), (489, 1), (556, 1), (570, 1), (608, 0), (781, 1), (837, 2), (917, 2), (88, 1), (163, 1), (194, 2)], [294]),
  ([(125, 1), (177, 0), (214, 1), (246, 1), (292, 1), (293, 1), (297, 1), (302, 1), (311, 1), (324, 1), (384, 1), (385, 2), (389, 0), (477, 1), (633, 0), (642, 1), (763, 1), (781, 1), (843, 2), (844, 2), (856, 0), (879, 0), (880, 0), (882, 0), (883, 0), (898, 2), (907, 2), (911, 2), (913, 1), (923, 1)], [953]),
  ([(86, 0), (170, 0), (196, 0), (208, 0), (284, 0), (325, 1), (361, 0), (427, 0), (430, 0), (431, 0), (488, 1), (498, 1), (665, 0), (683, 0), (693, 1), (820, 0), (848, 1), (899, 0), (904, 1), (955, 0), (155, 0), (357, 1), (402, 0), (652, 2), (657, 2), (658, 2), (779, 1), (952, 0), (954, 2), (96, 0), (317, 0), (618, 2), (873, 1), (920, 1), (938, 1), (835, 1), (872, 1), (831, 1)], [15, 0x15540000, 116, 117]),
  ([(41, 2), (322, 1), (379, 1), (877, 1), (296, 1)], [34, 0x8000000, 115, 118]),
  ([(182, 0), (291, 1), (391, 0), (761, 1), (934, 0), (951, 0), (960, 0), (972, 0), (285, 1), (312, 1), (762, 1), (763, 1), (56, 1), (62, 1), (86, 0), (100, 0), (103, 0), (196, 0), (505, 0), (569, 1), (658, 2), (971, 2), (96, 0), (214, 1), (292, 1), (293, 1), (646, 0), (676, 0), (677, 0), (873, 1), (920, 1), (938, 1), (950, 2), (969, 1), (970, 1), (384, 1), (633, 0), (642, 1), (835, 1), (872, 1), (933, 2), (946, 1), (947, 1), (949, 1), (383, 1), (489, 1), (608, 0), (781, 1), (831, 1), (906, 1), (908, 2), (959, 2), (961, 1), (963, 0), (964, 1), (382, 1), (449, 1), (509, 1), (520, 1), (523, 1), (524, 1), (525, 1)], [548]),
  ([], [13, 0x555550000, 119, 120]),
  ([(3, 1), (27, 0), (57, 1), (86, 0), (88, 1), (108, 0), (154, 0), (170, 0), (171, 0), (194, 2), (196, 0), (208, 0), (245, 0), (265, 0), (284, 0), (297, 2), (306, 2), (309, 2), (325, 1), (344, 0), (346, 0), (352, 2), (353, 2), (361, 0), (381, 2), (409, 1), (411, 2), (430, 0), (488, 1), (489, 2), (532, 0), (559, 0), (628, 0), (665, 0), (683, 0), (685, 0), (693, 1), (763, 2), (779, 1), (787, 0), (820, 0), (831, 1), (848, 1), (899, 0), (904, 1), (918, 0), (919, 0), (955, 0), (96, 0), (107, 1), (155, 0), (257, 2), (279, 1)], [286]),
  ([(72, 1), (145, 1), (314, 1), (326, 1), (332, 0), (369, 2)], [27, 0xa00000, 121, 122]),
  ([(286, 2), (306, 1), (761, 1), (285, 1), (312, 1), (762, 1), (763, 1), (56, 1), (62, 1), (100, 0), (103, 0), (353, 1), (364, 1), (365, 1), (505, 1), (593, 2), (656, 2), (658, 2), (683, 0), (873, 1), (887, 2), (88, 1), (194, 2), (208, 0), (214, 1), (292, 1), (293, 1), (304, 0), (384, 1), (633, 0), (642, 1)], [827]),
  ([(125, 1), (156, 0), (177, 0), (246, 1), (285, 1), (306, 1), (312, 1), (500, 2), (501, 2), (540, 1), (599, 1), (761, 1), (762, 1), (763, 1), (781, 1), (856, 0), (866, 0), (874, 0), (879, 0), (56, 1), (62, 1), (100, 0), (103, 0), (308, 2), (353, 1), (364, 1), (365, 1), (505, 1), (593, 2), (656, 2), (658, 2), (683, 0), (873, 1), (881, 2), (909, 0), (88, 1), (194, 2), (208, 0), (214, 1), (292, 1), (293, 1), (384, 1)], [633]),
  ([(355, 1), (357, 1), (361, 1), (498, 1), (726, 1), (858, 1), (884, 1), (82, 1), (89, 1), (92, 1), (284, 1), (301, 1), (327, 1), (356, 1), (406, 0), (885, 0), (921, 0), (75, 0), (122, 1), (150, 0), (211, 0), (234, 0), (235, 0), (303, 0), (967, 0), (116, 1), (475, 0), (647, 0)], [15, 0x14000000, 124, 125]),
  ([(107, 1), (279, 1), (286, 2), (306, 1), (761, 1), (857, 1), (285, 1), (312, 1), (762, 1), (763, 1), (56, 1), (62, 1), (100, 0), (103, 0), (353, 1), (505, 0), (593, 2), (658, 2), (57, 1), (88, 1), (96, 0), (194, 2), (208, 0), (214, 1), (284, 0), (292, 1), (293, 1), (676, 0), (677, 0), (820, 0), (873, 1), (887, 2), (898, 0), (954, 2), (384, 1), (385, 2)], [633]),
]

def programData4 : Array Block := #[
  ([(125, 1), (177, 0), (246, 1), (285, 1), (302, 1), (306, 1), (312, 1), (324, 1), (389, 0), (500, 2), (540, 1), (599, 1), (761, 1), (762, 1), (763, 1), (781, 1), (856, 0), (879, 0), (882, 0), (883, 0), (921, 0), (56, 1), (62, 1), (100, 0), (103, 0), (213, 1), (234, 0), (235, 0), (305, 0), (353, 1), (505, 0), (593, 2), (658, 2), (967, 0), (57, 1), (88, 1), (96, 0), (106, 0), (194, 2), (208, 0), (214, 1), (284, 0), (292, 1), (293, 1), (427, 0), (676, 0), (677, 0), (873, 1), (881, 2), (898, 0), (954, 2), (384, 1), (385, 2)], [633]),
  ([(357, 1), (498, 1), (968, 0), (317, 0)], [15, 0x15540000, 127, 128]),
  ([(279, 1), (286, 2), (761, 1), (285, 1), (312, 1), (385, 2), (762, 1), (763, 1), (844, 2), (911, 2), (56, 1), (62, 1), (86, 0), (100, 0), (103, 0), (195, 0), (203, 0), (505, 0), (588, 0), (593, 2), (618, 2), (648, 0), (649, 0), (873, 1), (919, 0), (214, 1), (292, 1), (676, 0), (677, 0), (887, 2), (896, 0), (384, 1)], [633]),
  ([(125, 1), (177, 0), (246, 1), (285, 1), (312, 1), (385, 2), (389, 0), (540, 1), (599, 1), (761, 1), (762, 1), (763, 1), (781, 1), (844, 2), (856, 0), (879, 0), (882, 0), (883, 0), (911, 2), (56, 1), (62, 1), (100, 0), (103, 0), (195, 0), (203, 0), (505, 0), (588, 0), (593, 2), (618, 2), (648, 0), (649, 0), (873, 1), (919, 0), (214, 1), (292, 1), (676, 0), (677, 0), (881, 2), (896, 0), (384, 1)], [633]),
  ([(153, 1), (154, 1), (180, 1), (365, 2), (425, 0), (431, 1), (915, 2), (936, 0), (57, 0), (87, 0), (317, 0), (968, 0)], [15, 0x555540000, 130, 131]),
  ([(363, 2), (367, 1), (468, 1), (693, 1), (193, 0), (332, 0)], [12, 0x20000000, 129, 132]),
  ([(184, 1), (833, 1), (835, 1), (870, 1), (871, 1), (872, 1), (957, 1), (958, 1), (960, 1), (41, 2), (322, 1), (877, 1), (296, 1)], [12, 0x28000000, 126, 133]),
  ([(160, 1), (171, 1), (285, 1), (312, 1), (531, 1), (533, 1), (545, 1), (761, 1), (762, 1), (763, 1), (938, 0), (969, 0), (56, 1), (62, 1), (86, 0), (96, 1), (100, 0), (103, 0), (220, 1), (221, 1), (590, 1), (592, 1)], [593]),
  ([(142, 1), (274, 0), (359, 0), (368, 1), (439, 0), (488, 1), (517, 0), (554, 0), (602, 0), (727, 1), (822, 0), (823, 0), (848, 1), (904, 1), (912, 2)], [7, 0x554000000, 134, 135]),
  ([], [23, 0x554000000, 123, 136]),
  ([(3, 1), (24, 0), (27, 0), (57, 1), (86, 0), (88, 1), (108, 0), (140, 0), (145, 1), (154, 0), (170, 0), (171, 0), (194, 2), (208, 0), (222, 0), (245, 0), (265, 0), (297, 2), (306, 2), (309, 2), (314, 1), (326, 1), (332, 0), (344, 0), (346, 0), (352, 2), (353, 2), (369, 2), (381, 2), (409, 1), (489, 2), (496, 2), (505, 0), (532, 0), (559, 0), (628, 0), (685, 0), (763, 2), (779, 1), (787, 0), (820, 0), (831, 1), (918, 0), (919, 0), (72, 1), (77, 1), (96, 0), (107, 1), (279, 1), (283, 1), (284, 0), (286, 2), (290, 0), (291, 0), (322, 1)], [325]),
  ([(131, 1), (133, 1), (144, 1), (299, 1), (429, 2)], [27, 0x2000000, 137, 138]),
  ([(107, 1), (279, 1), (286, 2), (409, 1), (590, 1), (593, 1), (657, 1), (761, 1), (763, 2), (844, 2), (62, 1), (72, 1), (82, 1), (89, 1), (92, 1), (145, 1), (166, 2), (220, 1), (256, 0)], [257]),
  ([(125, 1), (177, 0), (220, 1), (221, 1), (246, 1), (257, 1), (312, 1), (344, 1), (389, 0), (501, 2), (540, 1), (590, 1), (593, 1), (599, 1), (657, 1), (678, 0), (758, 0)], [763]),
  ([], [15, 0x555540000, 140, 141]),
  ([(96, 0), (214, 1), (292, 1), (293, 1), (311, 1), (384, 1), (385, 2), (477, 1), (633, 0), (642, 1), (646, 0), (763, 1), (827, 1), (838, 1), (844, 2), (892, 0)], [893]),
  ([(184, 1), (833, 1), (835, 1), (870, 1), (871, 1), (872, 1), (957, 1), (958, 1), (960, 1), (41, 2), (322, 1), (877, 1), (296, 1)], [35, 0x80, 142, 143]),
  ([(160, 1), (171, 1), (285, 1), (312, 1), (385, 2), (531, 1), (533, 1), (545, 1), (761, 1), (762, 1), (763, 1), (938, 0), (969, 0), (56, 1), (62, 1), (86, 0), (196, 0), (590, 2), (633, 1), (642, 1), (646, 0), (647, 1), (649, 1), (676, 1)], [722]),
  ([(223, 1), (413, 0), (488, 1), (522, 0), (675, 0), (727, 1), (734, 0), (745, 0), (784, 0), (848, 1), (889, 0), (890, 0), (891, 2), (944, 2), (945, 2), (656, 2), (658, 2), (618, 2)], [7, 0x555000000, 144, 145]),
  ([(51, 0)], [21, 0x555000000, 139, 146]),
  ([(286, 2), (306, 1), (409, 1), (761, 1), (285, 1), (312, 1), (385, 2), (762, 1), (763, 1), (844, 2), (62, 1), (353, 1), (360, 1), (362, 1), (363, 1), (553, 0), (590, 2), (642, 1), (722, 1), (873, 1), (892, 0), (893, 0), (895, 1), (63, 1), (88, 1), (489, 1), (490, 1)], [633]),
  ([(125, 1), (177, 0), (246, 1), (285, 1), (306, 1), (312, 1), (385, 2), (389, 0), (501, 2), (502, 2), (540, 1), (599, 1), (761, 1), (762, 1), (763, 1), (781, 1), (844, 2), (856, 0), (866, 0), (874, 0), (879, 0), (62, 1), (308, 2), (353, 1), (360, 1), (362, 1), (363, 1), (553, 0), (590, 2), (642, 1), (722, 1), (873, 1), (892, 0), (893, 0), (895, 1), (63, 1), (88, 1), (489, 1), (490, 1)], [633]),
  ([(184, 1), (833, 1), (835, 1), (870, 1), (871, 1), (872, 1), (957, 1), (958, 1), (960, 1), (41, 2), (322, 1), (877, 1), (296, 1), (357, 1), (498, 1), (726, 1), (858, 1), (888, 1), (967, 0), (197, 1), (234, 0), (330, 1), (356, 1), (419, 0), (492, 1), (499, 0), (647, 0), (849, 1), (129, 1)], [15, 0x15000000, 148, 149]),
  ([(160, 1), (171, 1), (285, 1), (306, 1), (312, 1), (385, 2), (411, 2), (531, 1), (533, 1), (534, 1), (545, 1), (761, 1), (762, 1), (763, 1), (938, 0), (969, 0), (62, 1), (353, 1), (360, 1), (362, 1), (363, 1)], [553]),
  ([(86, 0), (98, 0), (170, 0), (208, 0), (320, 0), (321, 0), (367, 0), (377, 0), (413, 0), (427, 0), (433, 0), (488, 1), (491, 1), (522, 0), (541, 1), (675, 0), (727, 1), (734, 0), (745, 0), (784, 0), (848, 1), (889, 0), (890, 0), (891, 2), (944, 2), (945, 2), (355, 1), (359, 1), (361, 1), (623, 2), (656, 2), (658, 2), (779, 1), (72, 1), (82, 1), (89, 1), (92, 1), (145, 1), (326, 1), (618, 2)], [7, 0x555000000, 150, 151]),
  ([(68, 1), (79, 1), (199, 1), (278, 1), (281, 1), (288, 2), (375, 1), (434, 1)], [34, 0x800000, 147, 152]),
  ([(77, 1), (107, 1), (279, 1), (283, 1), (286, 2), (292, 1), (293, 1), (306, 1), (384, 1), (409, 1), (477, 1), (633, 0), (642, 1), (646, 0), (763, 1), (854, 2), (912, 1), (913, 1), (923, 1), (945, 1), (953, 1), (961, 1), (56, 1), (62, 1), (72, 1), (82, 1), (88, 1), (89, 1), (92, 1), (131, 1), (133, 1), (144, 1), (145, 1), (195, 1), (205, 1), (284, 1), (297, 1), (299, 1), (309, 1), (314, 1), (320, 0), (321, 0), (326, 1), (367, 0)], [377]),
  ([(125, 1), (177, 0), (214, 1), (246, 1), (292, 1), (293, 1), (297, 1), (302, 1), (311, 1), (324, 1), (384, 1), (389, 0), (477, 1), (500, 2), (501, 2), (502, 2), (633, 0), (642, 1), (646, 0), (763, 1), (854, 2), (856, 0), (879, 0), (882, 0), (883, 0), (912, 1), (913, 1), (923, 1), (945, 1), (953, 1), (961, 1), (56, 1), (62, 1), (72, 1), (82, 1), (88, 1), (89, 1), (92, 1), (131, 1), (133, 1), (144, 1), (145, 1), (195, 1), (205, 1), (213, 1), (284, 1), (299, 1), (309, 1), (314, 1), (321, 0), (323, 0), (326, 1), (367, 0)], [377]),
  ([(357, 1), (498, 1)], [15, 0x15540000, 154, 155]),
  ([(125, 0), (279, 1)], [286]),
  ([(214, 1), (292, 1), (293, 1), (311, 1), (385, 2), (477, 1), (489, 1), (588, 0), (632, 0), (633, 0), (649, 0), (843, 2), (844, 2), (854, 2)], [907]),
  ([(650, 2), (873, 1), (969, 1), (473, 2), (572, 2)], [35, 0x2880, 157, 158]),
]

def programData5 : Array Block := #[
  ([(554, 1), (628, 1), (646, 1), (648, 1), (676, 1), (678, 1), (679, 1)], [680]),
  ([(153, 1), (154, 1), (180, 1), (275, 1), (367, 1), (414, 2), (416, 2), (425, 0), (431, 1), (440, 1), (441, 1), (468, 1), (488, 1), (603, 1), (693, 1), (764, 2), (888, 0), (904, 1), (915, 2), (51, 0), (57, 0), (87, 0), (193, 0), (317, 0), (332, 0), (968, 0)], [3, 0x1500000, 159, 160]),
  ([(540, 1)], [12, 0x20000000, 156, 161]),
  ([(155, 1), (156, 1), (284, 1), (511, 1), (517, 1), (521, 1), (522, 1), (537, 2), (690, 1), (702, 2), (906, 1), (918, 1), (964, 1), (62, 1), (72, 1), (82, 1), (88, 1), (89, 1), (92, 1), (131, 1), (133, 1), (144, 1), (145, 1), (195, 1), (205, 1), (299, 1), (314, 1), (326, 1)], [331]),
  ([], [11, 0x100000, 162, 163]),
  ([(438, 1), (439, 1), (442, 1), (529, 1), (548, 1), (549, 2), (558, 1), (559, 1), (564, 1), (565, 1), (582, 1), (640, 1), (671, 1), (728, 1), (732, 1), (735, 2), (792, 2), (937, 1), (948, 0), (56, 1), (62, 1), (72, 1), (74, 1), (86, 0), (88, 1), (131, 1), (133, 1), (144, 1), (145, 1), (193, 0), (195, 1), (196, 0), (198, 1), (205, 1), (206, 1), (212, 0), (284, 0), (317, 0), (323, 0), (326, 1), (361, 0), (381, 2), (382, 2), (401, 1), (427, 0), (431, 0), (488, 1), (498, 1), (603, 1), (612, 2), (639, 1)], [641]),
  ([(184, 1), (833, 1), (835, 1), (870, 1), (871, 1), (872, 1), (957, 1), (958, 1), (960, 1), (41, 2), (322, 1), (379, 1), (877, 1), (296, 1)], [9, 0x100000, 164, 165]),
  ([(160, 1), (171, 1), (214, 1), (292, 1), (293, 1), (311, 1), (384, 1), (466, 1), (477, 1), (531, 1), (534, 1), (545, 1), (633, 0), (642, 1), (646, 0), (763, 1), (827, 1), (838, 1)], [854]),
  ([(289, 1), (333, 1), (342, 1), (394, 0), (544, 0), (601, 0), (655, 0), (681, 0), (699, 0), (738, 0), (755, 0), (846, 0), (847, 2), (853, 0), (855, 2), (876, 2), (96, 0), (623, 2), (656, 2), (658, 2), (618, 2)], [7, 0x555500000, 166, 167]),
  ([(146, 2), (147, 1), (192, 1), (201, 1), (720, 1)], [17, 0x555500000, 153, 168]),
  ([(153, 1), (154, 1), (180, 1), (203, 0), (340, 1), (367, 1), (414, 2), (416, 2), (419, 1), (425, 0), (431, 1), (440, 1), (441, 1), (468, 1), (505, 0), (603, 1), (693, 1), (718, 2), (888, 0), (904, 1), (51, 0), (57, 0), (87, 0), (195, 0), (196, 0), (317, 0), (896, 2), (913, 0), (914, 0), (915, 2)], [917]),
  ([(367, 1), (414, 2), (416, 2), (430, 0), (468, 1), (505, 0), (603, 1), (693, 1), (904, 1), (284, 0), (317, 0), (405, 0), (898, 2), (952, 0), (953, 0), (954, 2), (961, 2), (383, 1), (385, 2), (556, 1), (570, 1), (608, 0), (781, 1), (823, 2), (837, 2), (844, 2)], [864]),
  ([(414, 2), (416, 2), (433, 1), (440, 1), (441, 1), (603, 1), (727, 1), (764, 2), (904, 1), (51, 0), (74, 0), (75, 0), (123, 0), (148, 0), (196, 0), (314, 0), (406, 0), (822, 0), (823, 0), (827, 2), (867, 0), (892, 1)], [912]),
  ([(359, 1), (363, 1), (410, 1), (430, 1), (490, 1), (492, 1), (541, 1), (764, 0), (895, 1), (63, 1), (72, 1), (116, 2), (320, 0), (377, 0), (603, 1), (727, 1), (889, 0), (890, 0), (892, 0), (893, 2), (912, 1), (913, 1), (923, 1), (944, 2)], [945]),
  ([(307, 1), (355, 1), (356, 1), (360, 1), (361, 1), (362, 1), (481, 1), (505, 1), (616, 1), (858, 1), (82, 1), (89, 1), (92, 1), (321, 0), (403, 0), (405, 1)], [12, 0xa00000, 172, 173]),
  ([(297, 1), (352, 1), (357, 1), (496, 2), (498, 1), (857, 1), (57, 1), (88, 1), (194, 2), (203, 1), (208, 0), (408, 1), (820, 0), (135, 1)], [12, 0x2a00000, 171, 174]),
  ([(107, 1), (279, 1), (283, 1), (286, 2), (292, 1), (293, 1), (409, 1), (214, 1), (311, 1), (477, 1), (646, 0), (676, 0), (677, 0), (763, 1), (869, 2), (873, 1), (920, 1), (938, 1), (56, 1), (62, 1), (86, 0), (384, 1), (633, 0), (642, 1), (489, 1)], [12, 0xaa00000, 170, 175]),
  ([(125, 1), (177, 0), (214, 1), (246, 1), (292, 1), (293, 1), (311, 1), (344, 1), (389, 0), (477, 1), (500, 2), (501, 2), (502, 2), (599, 1), (646, 0), (676, 0), (677, 0), (763, 1), (856, 0), (864, 0), (867, 0), (869, 2), (873, 1), (879, 0), (882, 0), (883, 0), (892, 1), (909, 2), (920, 1), (938, 1), (953, 1), (56, 1), (62, 1), (82, 1), (89, 1), (92, 1), (131, 1), (133, 1), (144, 1), (284, 1), (299, 1), (377, 1), (383, 1), (642, 1), (912, 1), (913, 1), (923, 1), (51, 0), (72, 1), (88, 1), (145, 1), (166, 1), (195, 1), (196, 0), (205, 1), (208, 0)], [314]),
  ([(68, 1), (199, 1), (278, 1), (281, 1), (288, 2), (375, 1), (434, 1)], [15, 0x555540000, 176, 177]),
  ([(125, 0), (279, 1), (283, 1)], [286]),
  ([(214, 1), (292, 1), (293, 1), (311, 1), (382, 1), (477, 1), (633, 0), (642, 1), (646, 0), (763, 1), (892, 1), (912, 1), (913, 1), (923, 1), (953, 1), (961, 1), (56, 1), (62, 1), (72, 1), (82, 1), (86, 0), (88, 1), (89, 1), (92, 1), (131, 1), (133, 1), (144, 1), (145, 1), (166, 1), (195, 1), (205, 1), (284, 1), (299, 1), (314, 1), (320, 0), (321, 0), (326, 1), (367, 0)], [377]),
  ([(289, 1), (333, 1), (342, 1), (394, 0), (544, 0), (655, 0), (681, 0), (699, 0), (738, 0), (755, 0), (846, 0), (847, 2), (853, 0), (855, 2), (867, 0), (854, 2), (160, 0)], [35, 0x2800, 179, 180]),
  ([], [17, 0x555500000, 178, 181]),
  ([(232, 1), (779, 2), (824, 1), (825, 1), (832, 1), (835, 0), (849, 1), (867, 0), (888, 0), (916, 1), (920, 0), (928, 0), (929, 1), (930, 1), (932, 1)], [935]),
  ([], [9, 0x155, 182, 183]),
  ([(548, 1), (640, 1), (864, 0), (867, 0), (872, 0), (938, 0), (969, 0), (160, 1), (171, 1), (214, 1), (292, 1), (293, 1), (311, 1), (466, 1), (477, 1), (531, 1), (534, 1), (545, 1), (554, 1), (576, 1), (628, 1), (633, 1)], [646]),
  ([(158, 1), (391, 1), (41, 2), (322, 1), (379, 1), (877, 1), (296, 1)], [9, 0x555400000, 184, 185]),
  ([(864, 1), (447, 2), (449, 2), (570, 2), (655, 0), (681, 0), (699, 0), (738, 0), (755, 0)], [846]),
  ([(160, 1), (171, 1), (214, 1), (292, 1), (293, 1), (311, 1), (466, 1), (477, 1), (531, 1), (545, 1), (646, 0), (676, 0), (677, 0), (763, 1), (867, 0), (869, 2), (873, 1), (892, 1), (896, 1), (898, 1), (920, 1), (934, 1)], [938]),
  ([(831, 1), (906, 1), (964, 1), (62, 1), (331, 1), (350, 1), (569, 1), (844, 2), (196, 0), (381, 2)], [7, 0x555400000, 187, 188]),
  ([(232, 1), (779, 2), (824, 1), (825, 1), (832, 1), (835, 0), (849, 1), (867, 0), (916, 1), (920, 0), (927, 0), (928, 0), (929, 1), (930, 1), (932, 1), (935, 1), (937, 1), (966, 1), (969, 0), (57, 0), (67, 0), (70, 2), (73, 0), (76, 0), (86, 0), (149, 0), (160, 1), (193, 0), (195, 0), (196, 0), (197, 0), (198, 0), (200, 0), (214, 1), (292, 1), (293, 1)], [296]),
  ([], [9, 0x155, 189, 190]),
]

def programData6 : Array Block := #[
  ([(548, 1), (640, 1), (864, 0), (867, 0), (938, 0), (969, 0), (160, 1), (171, 1), (214, 1), (292, 1), (293, 1), (311, 1), (466, 1), (477, 1), (531, 1), (545, 1), (554, 1), (568, 2), (576, 1), (628, 1), (633, 1)], [646]),
  ([(51, 0)], [9, 0x555400000, 191, 192]),
  ([(86, 0), (208, 0), (320, 0), (321, 0), (367, 0), (377, 0), (413, 0), (433, 0), (491, 1), (522, 0), (541, 1), (603, 1), (644, 1), (675, 0), (727, 1), (734, 0), (779, 1), (784, 0), (869, 2), (889, 0), (890, 0), (938, 0), (944, 2), (945, 2), (969, 0), (160, 1), (171, 1), (214, 1), (249, 1), (292, 1), (293, 1), (297, 1), (307, 1), (311, 1), (355, 1), (359, 1), (361, 1), (384, 1), (385, 2), (411, 2), (466, 1), (477, 1), (509, 1), (531, 1), (534, 1), (545, 1), (553, 1), (628, 1)], [633]),
  ([(871, 0)], [34, 0x800000, 193, 194]),
  ([(175, 0), (339, 1), (370, 1), (561, 0), (611, 0), (712, 0), (716, 0), (742, 0), (848, 1), (861, 0), (865, 0), (868, 0), (875, 2), (940, 2), (941, 2), (96, 0), (275, 1), (488, 1), (623, 2), (656, 2), (658, 2), (618, 2)], [11, 0x555400000, 186, 195]),
  ([(59, 0), (66, 0), (619, 1), (900, 0), (901, 0), (902, 0), (270, 1), (386, 1), (137, 1), (141, 1)], [19, 0x555400000, 169, 196]),
  ([(46, 1), (52, 0), (81, 1), (313, 1), (404, 1), (55, 1), (924, 0)], [34, 0xaa800000, 106, 197]),
  ([(925, 1)], [12, 0x2aaa0000, 91, 198]),
  ([(286, 2), (214, 1), (256, 0), (676, 0), (677, 0), (572, 2), (608, 0), (97, 2)], [163]),
  ([(125, 1), (156, 0), (177, 0), (214, 1), (256, 0), (540, 1), (563, 0), (599, 1), (676, 0), (677, 0), (856, 0), (866, 0), (874, 0), (880, 0), (881, 2)], [163]),
  ([(328, 2)], [15, 0x400000000, 200, 201]),
  ([(223, 1), (442, 0), (521, 0), (675, 0), (744, 0), (784, 0), (889, 0), (890, 0), (891, 2), (945, 2), (125, 0), (166, 2)], [286]),
  ([(369, 2)], [21, 0x400000000, 202, 203]),
  ([(328, 2), (887, 0), (214, 1), (256, 0), (676, 0)], [677]),
  ([(223, 1), (285, 1), (442, 0), (521, 0), (572, 0)], [675]),
  ([(286, 2)], [21, 0x400000000, 205, 206]),
  ([(125, 1), (156, 0), (177, 0), (214, 1), (256, 0), (540, 1), (563, 0), (572, 0), (599, 1), (675, 1), (676, 0)], [677]),
  ([(22, 1), (274, 0), (438, 0), (511, 0), (554, 0), (602, 0), (822, 0), (823, 0), (912, 2), (166, 2)], [15, 0x400000000, 207, 208]),
  ([(759, 2)], [23, 0x400000000, 204, 209]),
  ([(286, 2), (383, 1), (608, 0), (630, 0), (953, 0)], [163]),
  ([(125, 1), (156, 0), (163, 0), (214, 1), (256, 0), (540, 1), (599, 1)], [608]),
  ([(328, 2)], [15, 0x400000000, 211, 212]),
  ([(223, 1), (442, 0), (521, 0), (675, 0), (744, 0), (784, 0), (890, 0), (945, 2), (125, 0), (166, 2)], [286]),
  ([(369, 2)], [21, 0x400000000, 213, 214]),
  ([(22, 1), (274, 0), (438, 0), (511, 0), (554, 0), (602, 0), (823, 0), (912, 2), (125, 0), (166, 2), (286, 2), (287, 0), (328, 0), (442, 0), (521, 0), (523, 0), (599, 1), (675, 0), (744, 0), (784, 0), (828, 1), (890, 0)], [891]),
  ([(21, 1), (155, 0), (272, 0), (683, 0), (899, 0), (952, 0), (955, 0), (572, 2), (652, 2)], [23, 0x400000000, 215, 216]),
  ([(331, 1), (373, 2), (55, 0), (61, 0), (70, 0), (78, 0), (81, 0), (87, 0), (216, 0), (217, 0), (218, 0), (230, 0), (257, 2), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (632, 0), (635, 0), (646, 0), (672, 0), (885, 0), (906, 0), (907, 2), (910, 0), (927, 0), (932, 0), (220, 2), (406, 0), (615, 2), (905, 2), (96, 0), (381, 2), (873, 1), (920, 1), (614, 2), (835, 1), (831, 1)], [25, 0x400000000, 210, 217]),
  ([(429, 2), (285, 1), (100, 0), (103, 0), (590, 2), (96, 0), (214, 1), (676, 0), (677, 0), (873, 1), (920, 1), (97, 1), (473, 2)], [572]),
  ([(223, 1), (285, 1), (442, 0), (521, 0), (675, 0), (744, 0), (784, 0), (890, 0), (891, 2), (220, 1), (221, 1), (257, 1), (589, 0)], [590]),
  ([(286, 2)], [21, 0x400000000, 219, 220]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (285, 1), (856, 0), (866, 0), (874, 0), (879, 0), (100, 0), (103, 0), (590, 2), (881, 0), (969, 1), (214, 1), (675, 1), (676, 0)], [677]),
  ([(369, 2)], [15, 0x400000000, 221, 222]),
]

def programData7 : Array Block := #[
  ([(429, 2), (285, 1), (100, 0), (103, 0), (590, 2), (887, 0), (969, 1), (214, 1), (676, 0)], [677]),
  ([(223, 1), (285, 1), (442, 0), (521, 0), (675, 0), (744, 0), (784, 0), (887, 2), (890, 0), (220, 1), (221, 1), (257, 1), (589, 0)], [590]),
  ([(286, 2)], [21, 0x400000000, 224, 225]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (285, 1), (856, 0), (866, 0), (874, 0), (879, 0), (100, 0), (103, 0), (590, 2), (881, 0), (969, 1), (214, 1), (675, 1), (676, 0)], [677]),
  ([(22, 1), (120, 1), (274, 0), (438, 0), (511, 0), (554, 0), (602, 0), (823, 0)], [15, 0x400000000, 226, 227]),
  ([(760, 2)], [23, 0x400000000, 223, 228]),
  ([(21, 1), (155, 0), (272, 0), (665, 0), (683, 0), (821, 0), (899, 0), (903, 1), (952, 0), (955, 0), (55, 0), (61, 0), (70, 0), (78, 0), (87, 0), (257, 2), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (590, 2), (632, 0), (646, 0), (652, 2), (672, 0), (885, 0), (906, 0), (910, 0), (932, 0), (96, 0), (125, 0), (160, 0), (166, 2), (286, 2), (328, 0), (406, 0), (442, 0), (521, 0), (572, 2), (615, 2), (675, 0), (744, 0), (784, 0), (833, 1), (835, 1), (873, 1), (890, 0)], [891]),
  ([(23, 1), (105, 0), (168, 0), (564, 0), (636, 0), (637, 0), (638, 0), (648, 0), (838, 2), (964, 0), (834, 0), (836, 0), (837, 0), (923, 2), (185, 1)], [25, 0x400000000, 229, 230]),
  ([(288, 2)], [29, 0x400000000, 218, 231]),
  ([(286, 2), (384, 1), (633, 0), (676, 0), (854, 2), (920, 1), (938, 1), (945, 1), (953, 1), (382, 1), (473, 2), (548, 0), (833, 1), (835, 1), (871, 1), (912, 1), (923, 1), (166, 1), (190, 0), (313, 1), (331, 1), (372, 0), (821, 1), (849, 1), (911, 1)], [55]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (214, 1), (384, 1), (633, 0), (676, 0), (854, 2), (856, 0), (866, 0), (874, 0), (879, 0), (920, 1), (938, 1), (945, 1), (953, 1), (382, 1), (473, 2), (548, 0), (833, 1), (835, 1), (871, 1), (912, 1), (923, 1), (166, 1), (190, 0), (313, 1), (331, 1), (372, 0), (540, 1), (821, 1), (849, 1), (911, 1)], [55]),
  ([(28, 1), (394, 0), (544, 0), (601, 0), (655, 0), (681, 0), (698, 0), (738, 0), (755, 0), (846, 0), (847, 2), (853, 0), (855, 2), (876, 2), (96, 0), (185, 1)], [15, 0x400000000, 233, 234]),
  ([(146, 2)], [17, 0x400000000, 232, 235]),
  ([(84, 1), (190, 1), (615, 2), (763, 2), (903, 1), (55, 0), (61, 0), (70, 0), (78, 0), (87, 0), (166, 0), (230, 0), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (556, 1), (570, 1), (608, 0), (614, 2), (781, 1), (828, 0), (864, 1), (889, 2), (905, 2), (907, 2), (952, 2), (163, 2), (167, 2), (256, 0)], [381]),
  ([(81, 1), (292, 1), (313, 1), (477, 1), (821, 1), (849, 1), (927, 0), (55, 1), (70, 0), (78, 0), (87, 0), (230, 0), (317, 0), (331, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (828, 0), (834, 0), (836, 0), (837, 0), (838, 2), (867, 0), (892, 1), (900, 0), (902, 0), (912, 1)], [923]),
  ([(286, 2), (214, 1), (676, 0), (677, 0), (869, 2), (873, 1), (920, 1), (938, 1), (384, 1), (473, 2), (633, 0), (835, 1), (872, 1), (186, 1), (831, 1)], [12, 0x80000000, 237, 238]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (214, 1), (676, 0), (677, 0), (856, 0), (864, 0), (866, 0), (867, 0), (869, 2), (873, 1), (874, 0), (879, 0), (892, 1), (909, 2), (920, 1), (938, 1), (948, 1), (953, 1), (185, 1), (383, 1), (449, 1), (473, 2), (599, 1), (912, 1), (923, 1), (166, 1), (190, 0), (313, 1), (331, 1), (372, 0), (821, 1), (849, 1)], [55]),
  ([(288, 2)], [15, 0x400000000, 239, 240]),
  ([(125, 0)], [286]),
  ([(214, 1), (382, 1), (633, 0), (676, 0), (892, 1), (912, 1), (923, 1), (953, 1), (166, 1), (190, 0), (313, 1), (331, 1), (372, 0), (821, 1), (849, 1), (911, 1)], [55]),
  ([(28, 1), (394, 0), (544, 0), (655, 0), (681, 0), (698, 0), (738, 0), (755, 0), (846, 0), (847, 2), (853, 0), (855, 2), (867, 0), (185, 1), (854, 2), (160, 0), (833, 1), (835, 1), (871, 1), (872, 1)], [35, 0x2800, 242, 243]),
  ([(25, 1), (26, 1), (175, 0), (536, 0), (561, 0), (712, 0), (740, 0), (785, 0), (865, 0), (868, 0), (875, 2), (96, 0)], [17, 0x400000000, 241, 244]),
  ([(41, 2)], [19, 0x400000000, 236, 245]),
  ([(158, 0), (159, 0), (184, 0), (290, 1), (871, 0), (934, 0), (951, 0), (972, 0), (285, 1), (100, 0), (103, 0), (971, 2), (96, 0), (214, 1), (676, 0), (677, 0), (873, 1), (920, 1), (938, 1), (950, 2), (969, 1), (970, 1), (384, 1), (473, 2), (633, 0), (835, 1), (872, 1), (889, 2), (933, 2), (186, 1), (383, 1), (447, 2), (449, 2), (570, 2), (608, 0), (831, 1)], [846]),
  ([(507, 2)], [13, 0x400000000, 246, 247]),
  ([(84, 1), (190, 1), (763, 2), (903, 1), (905, 2), (55, 0), (61, 0), (70, 0), (78, 0), (87, 0), (166, 2), (230, 0), (257, 2), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (632, 0), (635, 0), (646, 0), (676, 0), (677, 0), (873, 1), (885, 0), (896, 2), (220, 2), (406, 0), (572, 2)], [615]),
  ([(81, 1), (313, 1), (761, 1), (762, 1), (821, 1), (849, 1), (928, 0), (55, 1), (70, 0), (78, 0), (87, 0), (230, 0), (317, 0), (331, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (590, 2), (637, 0), (638, 0), (648, 0), (838, 2), (885, 0), (900, 0), (901, 0), (902, 0), (96, 0), (214, 1), (292, 1), (406, 0), (627, 0), (676, 0)], [677]),
  ([(833, 1), (835, 1), (871, 1), (872, 1)], [12, 0x80000000, 249, 250]),
  ([(162, 1), (545, 1), (696, 1), (920, 0), (927, 0), (928, 0), (969, 0), (70, 0), (78, 0), (87, 0), (96, 1), (220, 1), (221, 1), (230, 0), (257, 1), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (590, 1), (639, 0), (678, 0), (685, 0), (763, 0), (787, 0), (821, 1), (885, 0), (932, 0), (55, 1), (176, 1)], [331]),
  ([(429, 2), (591, 0), (285, 1), (100, 0), (103, 0)], [7, 0x400000000, 251, 252]),
  ([(84, 1), (190, 1), (763, 2), (903, 1), (905, 2), (55, 0), (61, 0), (70, 0), (78, 0), (87, 0), (166, 2), (230, 0), (257, 2), (317, 0), (407, 0), (423, 0), (424, 0), (425, 0), (632, 0), (635, 0), (646, 0), (676, 0), (873, 1), (885, 0), (893, 2)], [220]),
  ([(81, 1), (313, 1), (761, 1), (762, 1), (821, 1), (849, 1), (928, 0), (55, 1), (70, 0), (78, 0), (87, 0), (230, 0), (317, 0), (331, 0), (407, 0), (423, 0), (424, 0), (425, 0), (590, 2), (638, 0), (642, 1), (646, 0), (722, 1)], [838]),
]

def programData8 : Array Block := #[
  ([(833, 1), (835, 1), (871, 1), (872, 1)], [12, 0x80000000, 254, 255]),
  ([(162, 1), (545, 1), (696, 1), (920, 0), (927, 0), (928, 0), (969, 0), (70, 0), (78, 0), (87, 0), (96, 1), (220, 1), (221, 1), (230, 0), (257, 1), (317, 0), (407, 0), (423, 0), (424, 0), (425, 0), (590, 1), (639, 0), (678, 0), (685, 0), (763, 0), (787, 0), (821, 1), (885, 0), (932, 0), (55, 1), (176, 1)], [331]),
  ([(223, 1), (285, 1), (442, 0), (521, 0), (591, 0), (675, 0), (744, 0), (784, 0), (890, 0), (891, 2)], [7, 0x400000000, 256, 257]),
  ([(286, 2)], [21, 0x400000000, 253, 258]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (285, 1), (591, 0), (856, 0), (866, 0), (874, 0), (100, 0), (103, 0), (878, 2), (96, 0), (214, 1), (676, 0), (677, 0), (873, 1), (881, 2), (896, 0), (920, 1), (384, 1), (473, 2)], [633]),
  ([(369, 2)], [15, 0x400000000, 259, 260]),
  ([(429, 2), (591, 0), (285, 1), (100, 0), (103, 0), (593, 2), (96, 0), (214, 1), (676, 0), (677, 0), (873, 1), (887, 2), (896, 0), (920, 1), (384, 1), (473, 2)], [633]),
  ([(223, 1), (285, 1), (442, 0), (521, 0), (591, 0), (675, 0), (744, 0), (784, 0), (887, 2), (890, 0), (593, 2), (722, 1), (827, 0), (920, 1), (96, 0), (473, 2)], [633]),
  ([(286, 2)], [21, 0x400000000, 262, 263]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (285, 1), (591, 0), (856, 0), (866, 0), (874, 0), (100, 0), (103, 0), (593, 2), (96, 0), (214, 1), (676, 0), (677, 0), (873, 1), (881, 2), (896, 0), (920, 1), (384, 1), (473, 2)], [633]),
  ([(22, 1), (120, 1), (274, 0), (438, 0), (511, 0), (554, 0), (602, 0), (823, 0)], [15, 0x400000000, 264, 265]),
  ([(760, 2)], [23, 0x400000000, 261, 266]),
  ([(21, 1), (155, 0), (272, 0), (665, 0), (683, 0), (821, 0), (899, 0), (903, 1), (952, 0), (955, 0), (55, 0), (61, 0), (70, 0), (78, 0), (87, 0), (166, 2), (257, 2), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (627, 2), (632, 0), (635, 0), (646, 0), (657, 2), (672, 0), (885, 0), (896, 2), (906, 0), (932, 0), (96, 0), (125, 0), (160, 0), (286, 2), (328, 0), (406, 0), (442, 0), (521, 0), (572, 2), (615, 2), (675, 0), (744, 0), (784, 0), (833, 1), (835, 1), (873, 1), (890, 0)], [891]),
  ([(288, 2)], [25, 0x400000000, 267, 268]),
  ([(286, 2), (384, 1), (591, 0), (633, 0), (827, 1), (838, 1)], [854]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (214, 1), (591, 0), (633, 0), (827, 1), (838, 1)], [854]),
  ([(28, 1), (394, 0), (544, 0), (601, 0), (655, 0), (681, 0), (698, 0), (738, 0), (755, 0), (855, 2), (876, 2), (96, 0), (473, 2), (572, 2), (873, 1), (920, 1), (833, 1), (835, 1), (871, 1), (872, 1), (540, 1)], [15, 0x400000000, 270, 271]),
  ([(146, 2)], [17, 0x400000000, 269, 272]),
  ([(286, 2), (591, 0), (627, 0), (675, 1), (677, 1), (678, 2), (679, 1), (683, 1)], [685]),
  ([(37, 1), (125, 1), (156, 0), (177, 0), (214, 1), (591, 0), (599, 1), (627, 0), (675, 1), (676, 0)], [677]),
  ([(288, 2)], [15, 0x400000000, 274, 275]),
  ([(28, 1), (394, 0), (544, 0), (655, 0), (681, 0), (698, 0), (738, 0), (755, 0), (855, 2), (125, 0)], [286]),
  ([(25, 1), (26, 1), (175, 0), (536, 0), (561, 0), (740, 0), (785, 0), (867, 0), (868, 0), (875, 2), (896, 2), (96, 0), (873, 1), (920, 1), (948, 1), (831, 1), (871, 1)], [17, 0x400000000, 276, 277]),
  ([(41, 2)], [19, 0x400000000, 273, 278]),
  ([(158, 0), (159, 0), (184, 0), (290, 1), (509, 1), (531, 1), (545, 1), (591, 0), (696, 1), (798, 0), (920, 0), (927, 0), (928, 0), (933, 2), (951, 0), (969, 0), (70, 0), (78, 0), (87, 0), (96, 1), (100, 0), (103, 0), (220, 1), (221, 1), (230, 0), (257, 1), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (590, 1), (593, 1), (657, 1), (678, 0), (685, 0), (763, 0), (787, 0), (821, 1), (875, 1), (876, 1), (878, 1), (885, 0), (932, 0)], [971]),
  ([(16, 1), (19, 1), (108, 0), (172, 0), (559, 0), (628, 0), (897, 0), (918, 0), (919, 0), (914, 0), (917, 0), (185, 1), (913, 2)], [13, 0x400000000, 279, 280]),
  ([(65, 0), (69, 0), (73, 0), (76, 0), (149, 0), (197, 0), (198, 0), (200, 0), (215, 0), (301, 0), (302, 0), (315, 0), (316, 0), (319, 0), (401, 0), (408, 0), (426, 0), (428, 0), (400, 0)], [27, 0x400000000, 248, 281]),
  ([(759, 2), (761, 1), (285, 1), (762, 1), (100, 0), (103, 0), (590, 2), (96, 0), (214, 1), (292, 1), (676, 0), (677, 0), (873, 1), (97, 1), (473, 2)], [572]),
  ([(42, 1), (155, 0), (285, 1), (665, 0), (683, 0), (761, 1), (762, 1), (899, 0), (952, 0), (955, 0), (473, 2), (590, 2)], [652]),
  ([], [25, 0x100000000, 283, 284]),
  ([(274, 0), (368, 1), (438, 0), (511, 0), (554, 0), (602, 0), (761, 1), (823, 0), (285, 1), (762, 1), (100, 0), (103, 0), (590, 2), (887, 0), (969, 1), (214, 1), (292, 1), (676, 0)], [677]),
  ([(286, 2)], [23, 0x100000000, 285, 286]),
]

def programData9 : Array Block := #[
  ([(125, 1), (156, 0), (177, 0), (285, 1), (540, 1), (599, 1), (761, 1), (762, 1), (781, 1), (856, 0), (866, 0), (874, 0), (879, 0), (100, 0), (103, 0), (590, 2), (881, 0), (969, 1), (214, 1), (292, 1), (676, 0)], [677]),
  ([(833, 1), (835, 1)], [15, 0x100000000, 287, 288]),
  ([(160, 1), (285, 1), (531, 1), (545, 1), (605, 1), (761, 1), (776, 1), (920, 0), (969, 0), (96, 1), (100, 0), (103, 0), (220, 1), (221, 1), (589, 0)], [590]),
  ([(328, 2)], [7, 0x100000000, 289, 290]),
  ([(223, 1), (442, 0), (521, 0), (675, 0), (744, 0), (784, 0), (890, 0), (891, 2), (473, 2), (590, 2), (96, 0), (125, 0), (160, 0)], [286]),
  ([(507, 2)], [21, 0x100000000, 291, 292]),
  ([(759, 2), (761, 1), (285, 1), (591, 0), (762, 1), (100, 0), (103, 0), (590, 2), (627, 0), (677, 1), (678, 2), (873, 1)], [214]),
  ([(42, 1), (155, 0), (285, 1), (591, 0), (665, 0), (683, 0), (761, 1), (762, 1), (899, 0), (952, 0), (955, 0), (473, 2), (590, 2)], [627]),
  ([], [25, 0x100000000, 294, 295]),
  ([(274, 0), (368, 1), (438, 0), (511, 0), (554, 0), (591, 0), (602, 0), (761, 1), (823, 0), (285, 1), (762, 1), (100, 0), (103, 0), (590, 2), (627, 0), (677, 1), (678, 2), (683, 1), (873, 1)], [214]),
  ([(286, 2)], [23, 0x100000000, 296, 297]),
  ([(125, 1), (156, 0), (177, 0), (285, 1), (540, 1), (591, 0), (599, 1), (761, 1), (762, 1), (781, 1), (856, 0), (866, 0), (874, 0), (100, 0), (103, 0), (590, 2), (627, 0), (677, 1), (678, 2), (683, 1), (873, 1)], [214]),
  ([(833, 1), (835, 1)], [15, 0x100000000, 298, 299]),
  ([(160, 1), (285, 1), (531, 1), (545, 1), (591, 0), (605, 1), (761, 1), (776, 1), (920, 0), (969, 0), (96, 1), (100, 0), (103, 0), (220, 1), (221, 1)], [590]),
  ([(328, 2)], [7, 0x100000000, 300, 301]),
  ([(223, 1), (442, 0), (521, 0), (675, 0), (744, 0), (784, 0), (890, 0), (891, 2), (473, 2), (590, 2), (96, 0), (125, 0), (160, 0)], [286]),
  ([(108, 0), (173, 0), (374, 1), (559, 0), (628, 0), (897, 0), (918, 0), (919, 0)], [21, 0x100000000, 302, 303]),
  ([(288, 2)], [27, 0x100000000, 293, 304]),
  ([(28, 1), (394, 0), (544, 0), (601, 0), (655, 0), (681, 0), (698, 0), (738, 0), (755, 0), (855, 2), (876, 2), (96, 0), (125, 0), (160, 0)], [286]),
  ([(146, 2)], [17, 0x100000000, 305, 306]),
  ([(286, 2), (292, 1), (869, 0), (214, 1), (477, 1), (675, 1), (676, 0)], [677]),
  ([(125, 1), (156, 0), (177, 0), (214, 1), (292, 1), (477, 1), (525, 1), (676, 0), (677, 0), (777, 0), (780, 1), (866, 0)], [869]),
  ([(287, 2)], [15, 0x100000000, 308, 309]),
  ([(28, 1), (394, 0), (544, 0), (655, 0), (681, 0), (698, 0), (738, 0), (755, 0), (855, 2), (125, 0)], [286]),
  ([(175, 0), (370, 1), (536, 0), (561, 0), (740, 0), (785, 0), (828, 0), (865, 0), (867, 0), (868, 0), (875, 2), (96, 0), (873, 1), (920, 1), (948, 1), (831, 1)], [17, 0x100000000, 310, 311]),
  ([(41, 2)], [19, 0x100000000, 307, 312]),
  ([(158, 0), (159, 0), (184, 0), (290, 1), (509, 1), (531, 1), (545, 1), (605, 1), (761, 1), (776, 1), (920, 0), (951, 0), (969, 0), (972, 0), (96, 1), (100, 0), (103, 0), (220, 1), (221, 1), (589, 0)], [590]),
  ([(62, 0), (63, 0), (104, 0), (105, 0), (129, 0), (135, 0), (168, 0), (194, 0), (206, 0), (233, 0), (234, 0), (298, 0), (300, 0), (313, 1), (324, 0), (327, 0), (564, 0), (636, 0), (637, 0), (638, 0), (648, 0), (832, 0), (838, 2), (849, 1), (921, 0), (927, 0), (964, 0), (70, 0), (78, 0), (81, 1), (87, 0), (230, 0), (317, 0), (402, 0), (407, 0), (423, 0), (424, 0), (425, 0), (834, 0), (836, 0), (837, 0), (885, 0), (923, 2), (55, 1), (75, 0), (406, 0)], [13, 0x100000000, 313, 314]),
  ([(46, 1), (52, 0), (95, 1), (153, 1), (154, 1), (179, 1), (180, 1), (181, 1), (183, 1), (275, 1), (367, 1), (431, 1), (440, 1), (441, 1), (443, 1), (468, 1), (488, 1), (519, 1), (577, 1), (581, 1), (603, 1), (693, 1), (829, 1), (830, 1), (904, 1), (926, 2), (51, 0), (56, 0), (57, 0), (59, 0), (66, 0), (193, 0), (226, 1), (39, 1)], [32, 0x80000000, 282, 315]),
  ([(85, 1), (91, 1), (295, 1), (354, 1), (371, 1), (482, 1), (486, 1), (839, 1), (894, 1), (80, 0), (669, 1), (40, 1), (247, 1), (263, 1), (335, 1), (345, 1), (347, 1), (348, 1), (387, 1), (667, 1), (32, 1), (165, 1), (227, 1), (228, 1), (258, 1), (259, 1), (622, 1), (90, 1), (118, 1), (225, 1), (388, 1), (18, 1), (0, 1), (219, 0)], [12, 0x280000000, 199, 316]),
  ([(10, 0), (33, 1), (44, 0), (47, 0), (48, 0), (49, 0), (50, 0), (53, 0), (54, 0), (58, 0), (64, 0), (71, 0), (83, 0), (93, 0), (99, 0), (109, 0), (111, 0), (112, 0), (113, 0), (115, 0), (117, 0), (119, 0), (126, 0), (127, 0), (128, 0), (132, 0), (136, 0), (138, 0), (202, 0), (273, 0), (358, 0), (376, 0), (476, 0), (483, 0), (752, 1), (30, 1), (188, 1), (187, 1)], [12, 0x2aaaa8000, 68, 317]),
]

def program (i : ℕ) : Option Block :=
  if i < 319 then
    if i < 160 then
      if i < 64 then
        if i < 32 then
          programData0[i - 0]?
        else
          programData1[i - 32]?
      else
        if i < 96 then
          programData2[i - 64]?
        else
          if i < 128 then
            programData3[i - 96]?
          else
            programData4[i - 128]?
    else
      if i < 224 then
        if i < 192 then
          programData5[i - 160]?
        else
          programData6[i - 192]?
      else
        if i < 256 then
          programData7[i - 224]?
        else
          if i < 288 then
            programData8[i - 256]?
          else
            programData9[i - 288]?
  else none


def validAt (i : ℕ) : Bool :=
  match pattern i with
  | none => false
  | some p => validPattern 36 0 14 baseGraph p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem allPatterns : (List.range 973).all validAt = true := by decide +kernel

theorem loaded_valid {i : ℕ} {p : Pattern} (found : pattern i = some p) :
    validPattern 36 0 14 baseGraph p = true := by
  have bounded : i < 973 := by
    by_contra! high
    simp [pattern, Nat.not_lt.mpr high] at found
  have accepted := List.all_eq_true.mp allPatterns i (List.mem_range.mpr bounded)
  simpa [validAt, found] using accepted

theorem baseSmall : ∀ v < 36, (baseGraph.getD v []).toFinset.card < 3 := by
  intro v bounded
  have all : (List.range 36).all (fun r => decide ((baseGraph.getD r []).toFinset.card < 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all v (List.mem_range.mpr bounded))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem certificate :
    checkBoxes 36 pattern program 18 (choices 36 baseGraph) 318 = true := by decide +kernel

end PEqualNP.Outside.L_lib_31082

theorem PEqualNP.Outside.L_lib_31082 :
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]
  ∀ M : List (List ℕ), M.length = 36 →
    (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hypotheses
  have incl : L_lib_31082.Included 36 L_lib_31082.baseGraph M := fun v hv => (hypotheses v hv).1
  have enough : L_lib_31082.OutDegree 36 M := fun v hv => (hypotheses v hv).2
  change L_lib_31082.PairExists 0 14 M
  obtain ⟨f, extra, fits⟩ := L_lib_31082.chooseExtras enough L_lib_31082.baseSmall
  by_contra noPair
  have noMatch : ∀ i p, L_lib_31082.pattern i = some p → ¬ L_lib_31082.Matches p.2 f := by
    intro i p found matched
    exact noPair (L_lib_31082.patternSeparates incl enough (by decide) (by decide) extra
      (L_lib_31082.loaded_valid found) matched)
  exact L_lib_31082.checkedBoxes_contradiction noMatch (L_lib_31082.choices_length _ _)
    fits L_lib_31082.certificate
