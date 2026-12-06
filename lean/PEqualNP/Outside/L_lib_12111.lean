import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_12111
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def Ordered (left right : List Bool) : Prop :=
  left.length = right.length ∧ ∀ i, left.getD i false = true → right.getD i false = true

private def step (wires : List Bool) (gate : Gate) : List Bool :=
  wires ++ [gate.op.eval (gate.inputs.map fun i => wires.getD i false)]

private def isNot (gate : Gate) : Bool :=
  match gate.op with
  | .not => true
  | _ => false

private theorem is_not_true (gate : Gate) : isNot gate = true ↔ gate.op = .not := by
  cases eq : gate.op <;> simp [isNot,eq]

private theorem is_not_false (gate : Gate) (h : gate.op ≠ .not) : isNot gate = false := by
  apply Bool.eq_false_of_not_eq_true
  exact fun hit => h ((is_not_true gate).mp hit)

private def Allowed (gate : Gate) : Prop :=
  gate.op = .and ∨ gate.op = .or ∨ gate.op = .not

private theorem append_singleton_at (xs : List Bool) (b : Bool) (i : Nat) :
    (xs ++ [b]).getD i false = if i = xs.length then b else xs.getD i false := by
  by_cases h : i < xs.length
  · rw [List.getD_append _ _ _ _ h, ite_eq_right (Nat.ne_of_lt h)]
  · have ge : xs.length ≤ i := Nat.le_of_not_gt h
    by_cases eq : i = xs.length
    · subst i
      simp [List.getD_eq_getElem?_getD]
    · have old : xs[i]? = none := List.getElem?_eq_none ge
      have new : ([b] : List Bool)[i - xs.length]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp only [ite_eq_right eq,List.getD_eq_getElem?_getD,List.getElem?_append_right ge,old,new]

private theorem append_order {a b : List Bool} (ordered : Ordered a b) {u v : Bool}
    (last : u = true → v = true) : Ordered (a ++ [u]) (b ++ [v]) := by
  refine ⟨by simp [ordered.1],?_⟩
  intro i
  rw [append_singleton_at,append_singleton_at,← ordered.1]
  by_cases same : i = a.length
  · simpa [same] using last
  · simpa [same] using ordered.2 i

private theorem ordered_step {a b : List Bool} (ordered : Ordered a b) (gate : Gate)
    (legal : Allowed gate) (nonneg : gate.op ≠ .not) :
    Ordered (step a gate) (step b gate) := by
  apply append_order ordered
  rcases legal with op | op | op
  · simp only [op,GateOp.eval,List.all_map,Function.comp_def,id_eq]
    intro all
    exact List.all_eq_true.mpr fun i hi => ordered.2 i (List.all_eq_true.mp all i hi)
  · simp only [op,GateOp.eval,List.any_map,Function.comp_def,id_eq]
    intro someTrue
    obtain ⟨i,hi,value⟩ := List.any_eq_true.mp someTrue
    exact List.any_eq_true.mpr ⟨i,hi,ordered.2 i value⟩
  · exact (nonneg op).elim

private theorem ordered_fold (gates : List Gate) {a b : List Bool} (ordered : Ordered a b)
    (allowed : ∀ gate ∈ gates, Allowed gate)
    (zero : gates.countP isNot = 0) :
    Ordered (gates.foldl step a) (gates.foldl step b) := by
  induction gates generalizing a b with
  | nil => exact ordered
  | cons gate rest ih =>
    have notInv : gate.op ≠ .not := by
      intro inv
      have hit := (is_not_true gate).mpr inv
      simp [hit] at zero
    have tailZero : rest.countP isNot = 0 := by
      simpa only [List.countP_cons,is_not_false gate notInv,Bool.false_eq_true,ite_false,Nat.add_zero] using zero
    exact ih (ordered_step ordered gate (allowed gate List.mem_cons_self) notInv)
      (fun g hg => allowed g (List.mem_cons_of_mem _ hg)) tailZero

private def firstBit (gate : Gate) (wires : List Bool) : Bool :=
  (gate.inputs.map fun i => wires.getD i false).headD false

private theorem first_order (gate : Gate) {a b : List Bool} (ordered : Ordered a b) :
    firstBit gate a = true → firstBit gate b = true := by
  unfold firstBit
  cases gate.inputs with
  | nil => simp
  | cons i rest => simpa using ordered.2 i

private theorem inverter_pair (gate : Gate) (inv : gate.op = .not)
    {a b c d : List Bool} (ab : Ordered a b) (bc : Ordered b c) (cd : Ordered c d) :
    Ordered (step a gate) (step b gate) ∨ Ordered (step c gate) (step d gate) := by
  cases middle : firstBit gate b
  · have left : firstBit gate a = false := by
      cases x : firstBit gate a
      · rfl
      · exact Bool.noConfusion (middle.symm.trans (first_order gate ab x))
    left
    apply append_order ab
    rw [inv]
    change (!(firstBit gate a)) = true → (!(firstBit gate b)) = true
    simp [left,middle]
  · have right := first_order gate bc middle
    have last := first_order gate cd right
    right
    apply append_order cd
    rw [inv]
    change (!(firstBit gate c)) = true → (!(firstBit gate d)) = true
    simp [right,last]

private theorem survives_one_not (gates : List Gate) {a b c d : List Bool}
    (ab : Ordered a b) (bc : Ordered b c) (cd : Ordered c d)
    (allowed : ∀ gate ∈ gates, Allowed gate)
    (budget : gates.countP isNot ≤ 1) :
    Ordered (gates.foldl step a) (gates.foldl step b) ∨
      Ordered (gates.foldl step c) (gates.foldl step d) := by
  induction gates generalizing a b c d with
  | nil => exact Or.inl ab
  | cons gate rest ih =>
    have tailAllowed (g : Gate) (hg : g ∈ rest) := allowed g (List.mem_cons_of_mem _ hg)
    by_cases inv : gate.op = .not
    · have tailZero : rest.countP isNot = 0 := by
        have hit := (is_not_true gate).mpr inv
        simp only [List.countP_cons,hit,ite_true] at budget
        omega
      rcases inverter_pair gate inv ab bc cd with keepsLeft | keepsRight
      · exact Or.inl (ordered_fold rest keepsLeft tailAllowed tailZero)
      · exact Or.inr (ordered_fold rest keepsRight tailAllowed tailZero)
    · have tailBudget : rest.countP isNot ≤ 1 := by
        simpa only [List.countP_cons,is_not_false gate inv,Bool.false_eq_true,ite_false,Nat.add_zero] using budget
      have legal := allowed gate List.mem_cons_self
      exact ih (ordered_step ab gate legal inv) (ordered_step bc gate legal inv)
        (ordered_step cd gate legal inv) tailAllowed tailBudget

private def input (value : Nat) : Fin 6 → Bool := fun i => value.testBit i.val

private theorem lift_order {x y : Fin 6 → Bool} (h : ∀ i, x i = true → y i = true) :
    Ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases inside : i < 6
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left inside,Option.getD_some] using
      h ⟨i,inside⟩
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_right inside,Option.getD_none,
      Bool.false_eq_true,imp_self]

theorem lower (C : Circuit) (fanin : FanInTwo C)
    (spec : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (1292552815846157960 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  by_contra! tooFew
  have cost : C.gates.countP isNot = PEqualNP.NotBracket.notCount C := by
    rw [List.countP_eq_length_filter]
    unfold PEqualNP.NotBracket.notCount
    apply congrArg List.length
    apply congrArg (fun p => C.gates.filter p)
    funext g
    apply Bool.eq_iff_iff.mpr
    simp only [is_not_true,decide_eq_true_eq]
  have allowed (g : Gate) (hg : g ∈ C.gates) : Allowed g := by
    simpa only [Allowed,Set.mem_insert_iff,Set.mem_singleton_iff] using (fanin g hg).1
  have ab : Ordered (List.ofFn (input 3)) (List.ofFn (input 19)) :=
    lift_order (by decide +kernel)
  have bc : Ordered (List.ofFn (input 19)) (List.ofFn (input 23)) :=
    lift_order (by decide +kernel)
  have cd : Ordered (List.ofFn (input 23)) (List.ofFn (input 31)) :=
    lift_order (by decide +kernel)
  have yesFirst : C.eval (List.ofFn (input 3)) = true := (spec _).trans (by decide +kernel)
  have noSecond : C.eval (List.ofFn (input 19)) = false := (spec _).trans (by decide +kernel)
  have yesThird : C.eval (List.ofFn (input 23)) = true := (spec _).trans (by decide +kernel)
  have noFourth : C.eval (List.ofFn (input 31)) = false := (spec _).trans (by decide +kernel)
  rcases survives_one_not C.gates ab bc cd allowed (by omega) with keepsLeft | keepsRight
  · exact Bool.noConfusion (noSecond.symm.trans (keepsLeft.2 C.output yesFirst))
  · exact Bool.noConfusion (noFourth.symm.trans (keepsRight.2 C.output yesThird))

end PEqualNP.Outside.L_lib_12111

theorem PEqualNP.Outside.L_lib_12111 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (1292552815846157960 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C :=
  PEqualNP.Outside.L_lib_12111.lower
