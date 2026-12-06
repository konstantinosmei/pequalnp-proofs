import PEqualNP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Outside.L_meta_171499
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private abbrev Signal (n : Nat) := Fin n → Fin n → Bool

private def advance (wires : List Bool) (gate : Gate) : List Bool :=
  wires ++ [gate.op.eval (gate.inputs.map fun i => wires.getD i false)]

private def Legal (gates : List Gate) : Prop := Monotone2 ⟨gates,0⟩

private def Extension (base next : List Gate) (cost : Nat) : Prop :=
  base <+: next ∧ next.length ≤ base.length + cost ∧ Legal next

private def Carries (n : Nat) (gates : List Gate) (f : Signal n) : Prop :=
  ∃ w < n+n+gates.length, ∀ u v, (⟨gates,w⟩ : Circuit).eval (oneEach u v) = f u v

private def Listed (n : Nat) (gates : List Gate) (fs : List (Signal n)) : Prop :=
  ∀ f ∈ fs, Carries n gates f

private theorem extension_refl (gates : List Gate) (legal : Legal gates) : Extension gates gates 0 :=
  ⟨List.prefix_refl _, by omega, legal⟩

private theorem extension_trans {base mid next : List Gate} {i j : Nat}
    (first : Extension base mid i) (last : Extension mid next j) : Extension base next (i+j) :=
  ⟨first.1.trans last.1, by have := first.2.1; have := last.2.1; omega, last.2.2⟩

private theorem extension_le {base next : List Gate} {i j : Nat}
    (ext : Extension base next i) (le : i ≤ j) : Extension base next j :=
  ⟨ext.1, by have := ext.2.1; omega, ext.2.2⟩

private theorem bank_length (gates : List Gate) (wires : List Bool) :
    (gates.foldl advance wires).length = wires.length + gates.length := by
  induction gates generalizing wires with
  | nil => simp
  | cons gate rest ih => simp [advance,ih,Nat.add_comm,Nat.add_left_comm]

private theorem bank_preserves (gates : List Gate) (wires : List Bool) (i : Nat)
    (live : i < wires.length) : (gates.foldl advance wires).getD i false = wires.getD i false := by
  induction gates generalizing wires with
  | nil => rfl
  | cons gate rest ih =>
    change (rest.foldl advance (advance wires gate)).getD i false = _
    rw [ih (advance wires gate) (by simp [advance]; omega)]
    exact List.getD_append _ _ _ _ live

private theorem keeps {n : Nat} {base next : List Gate} {f : Signal n}
    (extension : base <+: next) (has : Carries n base f) : Carries n next f := by
  obtain ⟨w,live,value⟩ := has
  obtain ⟨rest,rfl⟩ := extension
  refine ⟨w,by simp; omega,?_⟩
  intro u v
  change (((base ++ rest).foldl advance (oneEach u v)).getD w false) = f u v
  rw [List.foldl_append,bank_preserves _ _ _ (by rw [bank_length]; simpa [oneEach] using live)]
  exact value u v

private theorem keeps_list {n : Nat} {base next : List Gate} {fs : List (Signal n)}
    (extension : base <+: next) (has : Listed n base fs) : Listed n next fs :=
  fun f hf => keeps extension (has f hf)

private def logic (both a b : Bool) : Bool := if both then a && b else a || b

private theorem put {n : Nat} {base : List Gate} (legal : Legal base) (both : Bool)
    {f g : Signal n} (left : Carries n base f) (right : Carries n base g) :
    ∃ next, Extension base next 1 ∧ Carries n next (fun u v => logic both (f u v) (g u v)) := by
  obtain ⟨a,_,leftValue⟩ := left
  obtain ⟨b,_,rightValue⟩ := right
  let gate : Gate := ⟨if both then .and else .or,[a,b]⟩
  refine ⟨base ++ [gate],⟨List.prefix_append _ _,by simp,?_⟩,n+n+base.length,by simp,?_⟩
  · intro g' listed
    change g' ∈ base ++ [gate] at listed
    rcases List.mem_append.mp listed with old | new
    · exact legal g' old
    · have same : g' = gate := List.mem_singleton.mp new
      subst g'
      cases both <;> simp [gate]
  · intro u v
    change (((base ++ [gate]).foldl advance (oneEach u v)).getD (n+n+base.length) false) = _
    rw [List.foldl_append]
    let bank := base.foldl advance (oneEach u v)
    have count : bank.length = n+n+base.length := by simp [bank,bank_length,oneEach]
    change (advance bank gate).getD (n+n+base.length) false = _
    rw [← count]
    have readLast : ∀ t : Bool, (bank ++ [t]).getD bank.length false = t := by
      intro t
      simp [List.getD_eq_getElem?_getD]
    change (bank ++ [gate.op.eval (gate.inputs.map fun i => bank.getD i false)]).getD bank.length false = _
    rw [readLast]
    have left := leftValue u v
    have right := rightValue u v
    change bank.getD a false = f u v at left
    change bank.getD b false = g u v at right
    simp only [List.getD_eq_getElem?_getD] at left right
    cases both <;> simp [gate,GateOp.eval,logic,left,right]

private theorem many {α : Type} (indices : List α) (cost n : Nat) (base : List Gate)
    (legal : Legal base) (signals : α → Signal n)
    (make : ∀ i ∈ indices, ∀ stage : List Gate, base <+: stage → Legal stage →
      ∃ next, Extension stage next cost ∧ Carries n next (signals i)) :
    ∃ next, Extension base next (cost * indices.length) ∧
      ∀ i ∈ indices, Carries n next (signals i) := by
  induction indices with
  | nil => exact ⟨base,by simpa using extension_refl base legal,by simp⟩
  | cons i rest ih =>
    obtain ⟨mid,earlier,known⟩ := ih (fun j hj => make j (List.mem_cons_of_mem _ hj))
    obtain ⟨next,later,here⟩ := make i List.mem_cons_self mid earlier.1 earlier.2.2
    refine ⟨next,by simpa [Nat.mul_succ] using extension_trans earlier later,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with same | old
    · exact same ▸ here
    · exact keeps later.1 (known j old)

private def anyOn {n : Nat} (fs : List (Signal n)) : Signal n :=
  fun u v => fs.any fun f => f u v

private def twoOn {n : Nat} : List (Signal n) → Signal n
  | [] => fun _ _ => false
  | f :: fs => fun u v => (f u v && anyOn fs u v) || twoOn fs u v

private theorem anyOn_cons {n : Nat} (f : Signal n) (fs : List (Signal n)) :
    anyOn (f :: fs) = fun u v => f u v || anyOn fs u v := by
  funext u v
  simp only [anyOn,List.any_cons]

private theorem anyOn_single {n : Nat} (f : Signal n) : anyOn [f] = f := by
  funext u v
  rw [anyOn_cons]
  change (f u v || false) = _
  exact Bool.or_false _

private theorem orOfNonempty {n : Nat} (fs : List (Signal n)) (f : Signal n) {base : List Gate}
    (legal : Legal base) (listed : Listed n base (f :: fs)) :
    ∃ next, Extension base next fs.length ∧ Carries n next (anyOn (f :: fs)) := by
  induction fs generalizing f with
  | nil =>
    exact ⟨base,extension_refl _ legal,by rw [anyOn_single]; exact listed f List.mem_cons_self⟩
  | cons g rest ih =>
    obtain ⟨mid,first,readRest⟩ := ih g (fun h hh => listed h (List.mem_cons_of_mem _ hh))
    obtain ⟨next,last,readAll⟩ := put first.2.2 false (keeps first.1 (listed f List.mem_cons_self)) readRest
    exact ⟨next,by simpa using extension_trans first last,by simpa [logic,anyOn_cons] using readAll⟩

private theorem orOf {n : Nat} (fs : List (Signal n)) {base : List Gate} (nonempty : 0 < fs.length)
    (legal : Legal base) (listed : Listed n base fs) :
    ∃ next, Extension base next (fs.length-1) ∧ Carries n next (anyOn fs) := by
  cases fs with
  | nil => simp at nonempty
  | cons f rest => simpa using orOfNonempty rest f legal listed

private theorem combineTwo {n : Nat} {base : List Gate} {f yes any : Signal n}
    (legal : Legal base) (first : Carries n base f) (tailAny : Carries n base any)
    (tailTwo : Carries n base yes) :
    ∃ next, Extension base next 2 ∧ Carries n next (fun u v => (f u v && any u v) || yes u v) := by
  obtain ⟨mid,both,pair⟩ := put legal true first tailAny
  obtain ⟨next,last,answer⟩ := put both.2.2 false pair (keeps both.1 tailTwo)
  exact ⟨next,extension_trans both last,by simpa [logic] using answer⟩

private theorem scanTwo {n : Nat} (fs : List (Signal n)) (a b : Signal n) {base : List Gate}
    (legal : Legal base) (listed : Listed n base (a :: b :: fs)) :
    ∃ next, Extension base next (2+3*fs.length) ∧
      Carries n next (anyOn (a :: b :: fs)) ∧ Carries n next (twoOn (a :: b :: fs)) := by
  induction fs generalizing a b with
  | nil =>
    have left := listed a List.mem_cons_self
    have right := listed b (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨mid,first,orPair⟩ := put legal false left right
    obtain ⟨next,last,andPair⟩ := put first.2.2 true (keeps first.1 left) (keeps first.1 right)
    refine ⟨next,by simpa using extension_trans first last,?_,?_⟩
    · rw [anyOn_cons,anyOn_single]
      exact keeps last.1 orPair
    · simpa [logic,twoOn,anyOn] using andPair
  | cons c tail ih =>
    obtain ⟨mid,first,tailAny,tailTwo⟩ :=
      ih b c (fun f hf => listed f (List.mem_cons_of_mem _ hf))
    have head := keeps first.1 (listed a List.mem_cons_self)
    obtain ⟨after,middle,two⟩ := combineTwo first.2.2 head tailAny tailTwo
    obtain ⟨next,last,any⟩ := put middle.2.2 false (keeps middle.1 head) (keeps middle.1 tailAny)
    refine ⟨next,extension_le (extension_trans (extension_trans first middle) last) (by simp; omega),?_,?_⟩
    · simpa [logic,anyOn_cons] using any
    · simpa only [twoOn] using keeps last.1 two

private theorem threshold {n : Nat} (fs : List (Signal n)) {base : List Gate}
    (nontrivial : 2 ≤ fs.length) (legal : Legal base) (listed : Listed n base fs) :
    ∃ next, Extension base next (3*fs.length-5) ∧ Carries n next (twoOn fs) := by
  cases fs with
  | nil => simp at nontrivial
  | cons a rest =>
    cases rest with
    | nil => simp at nontrivial
    | cons b rest =>
      have head := listed a List.mem_cons_self
      cases rest with
      | nil =>
        obtain ⟨next,ext,hit⟩ := put legal true head (listed b (List.mem_cons_of_mem _ List.mem_cons_self))
        exact ⟨next,by simpa using ext,by simpa [logic,twoOn,anyOn] using hit⟩
      | cons c tail =>
        obtain ⟨mid,first,tailAny,tailTwo⟩ :=
          scanTwo tail b c legal (fun f hf => listed f (List.mem_cons_of_mem _ hf))
        obtain ⟨next,last,hit⟩ := combineTwo first.2.2 (keeps first.1 head) tailAny tailTwo
        refine ⟨next,extension_le (extension_trans first last) (by simp; omega),?_⟩
        simpa only [twoOn] using hit

private theorem twoOn_iff {n : Nat} (fs : List (Signal n)) (u v : Fin n) :
    twoOn fs u v = true ↔ 2 ≤ fs.countP (fun f => f u v) := by
  induction fs with
  | nil => simp [twoOn]
  | cons f rest ih =>
    have any : anyOn rest u v = true ↔ 0 < rest.countP (fun g => g u v) := by
      rw [anyOn,List.any_eq_true,List.countP_pos_iff]
    simp only [twoOn,Bool.or_eq_true,Bool.and_eq_true,any,ih,List.countP_cons]
    cases f u v <;> simp only [Bool.false_eq_true,false_and,false_or,
      true_and,ite_true,ite_false,Nat.add_zero]; omega

private theorem rawLeft {n : Nat} (gates : List Gate) (i : Fin n) :
    Carries n gates (fun u _ => decide (i = u)) := by
  refine ⟨i.val,by have := i.isLt; omega,?_⟩
  intro u v
  change ((gates.foldl advance (oneEach u v)).getD i.val false) = _
  rw [bank_preserves _ _ _ (by simp [oneEach]; have := i.isLt; omega)]
  unfold oneEach
  rw [List.getD_append _ _ _ _ (by simp)]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

private theorem rawRight {n : Nat} (gates : List Gate) (i : Fin n) :
    Carries n gates (fun _ v => decide (i = v)) := by
  refine ⟨n+i.val,by have := i.isLt; omega,?_⟩
  intro u v
  change ((gates.foldl advance (oneEach u v)).getD (n+i.val) false) = _
  rw [bank_preserves _ _ _ (by simp [oneEach])]
  unfold oneEach
  have after : (List.ofFn (fun j : Fin n => decide (j = u))).length ≤ n+i.val := by simp
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right after,
    List.length_ofFn,Nat.add_sub_cancel_left,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

private def unionSignal {n : Nat} (i : Fin n) : Signal n :=
  fun u v => decide (i = u) || decide (i = v)

private theorem unionLayer (n : Nat) :
    ∃ gates, Extension [] gates n ∧ ∀ i : Fin n, Carries n gates (unionSignal i) := by
  have empty : Legal [] := by intro g hg; simp at hg
  obtain ⟨gates,ext,read⟩ := many (List.finRange n) 1 n [] empty unionSignal
    (fun i _ stage _ legal => put legal false (rawLeft stage i) (rawRight stage i))
  exact ⟨gates,by simpa using ext,fun i => read i (List.mem_finRange i)⟩

private def gridBlock {q n : Nat} (grid : Fin q × Fin q ≃ Fin n) (a : Fin q) : List (Signal n) :=
  List.ofFn fun b : Fin q => unionSignal (grid (a,b))

private def groupSignal {q n : Nat} (grid : Fin q × Fin q ≃ Fin n) (a : Fin q) : Signal n :=
  anyOn (gridBlock grid a)

private theorem group_value {q n : Nat} (grid : Fin q × Fin q ≃ Fin n) (a : Fin q) (u v : Fin n) :
    groupSignal grid a u v = true ↔ (grid.symm u).1 = a ∨ (grid.symm v).1 = a := by
  have inBlock (w : Fin n) : (∃ b : Fin q, grid (a,b) = w) ↔ (grid.symm w).1 = a := by
    constructor
    · rintro ⟨b,rfl⟩
      simp
    · intro same
      refine ⟨(grid.symm w).2,grid.symm.injective ?_⟩
      rw [Equiv.symm_apply_apply]
      exact Prod.ext same.symm rfl
  rw [groupSignal,anyOn,List.any_eq_true]
  constructor
  · rintro ⟨f,hf,value⟩
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hf
    have equal : grid (a,b) = u ∨ grid (a,b) = v := by simpa [unionSignal] using value
    rcases equal with eq | eq
    · exact Or.inl ((inBlock u).mp ⟨b,eq⟩)
    · exact Or.inr ((inBlock v).mp ⟨b,eq⟩)
  · intro same
    rcases same with h | h
    · obtain ⟨b,eq⟩ := (inBlock u).mpr h
      exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,by simp [unionSignal,eq]⟩
    · obtain ⟨b,eq⟩ := (inBlock v).mpr h
      exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,by simp [unionSignal,eq]⟩

private theorem groupsTwo {q n : Nat} (grid : Fin q × Fin q ≃ Fin n) (u v : Fin n) :
    twoOn (List.ofFn (groupSignal grid)) u v =
      decide ((grid.symm u).1 ≠ (grid.symm v).1) := by
  apply Bool.eq_iff_iff.mpr
  rw [twoOn_iff,List.countP_ofFn]
  have filtered : Finset.univ.filter (fun i => groupSignal grid i u v = true) =
      {(grid.symm u).1,(grid.symm v).1} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,group_value,Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm (a := i),eq_comm (a := i)]
  rw [filtered,decide_eq_true_eq]
  by_cases same : (grid.symm u).1 = (grid.symm v).1
  · simp [same]
  · have missing : (grid.symm u).1 ∉ ({(grid.symm v).1} : Finset (Fin q)) := by simpa using same
    simp [Finset.card_insert_of_notMem missing,same]

private theorem gridLayer {q n : Nat} (grid : Fin q × Fin q ≃ Fin n) (large : 2 ≤ q)
    {base : List Gate} (legal : Legal base) (inputs : ∀ i : Fin n, Carries n base (unionSignal i)) :
    ∃ next, Extension base next (q*(q-1)+(3*q-5)) ∧
      Carries n next (fun u v => decide ((grid.symm u).1 ≠ (grid.symm v).1)) := by
  obtain ⟨mid,groups,known⟩ := many (List.finRange q) (q-1) n base legal (groupSignal grid)
    (fun a _ stage prior stageLegal => by
      have members : Listed n stage (gridBlock grid a) := by
        intro f hf
        obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hf
        exact keeps prior (inputs (grid (a,b)))
      have nonempty : 0 < (gridBlock grid a).length := by simp [gridBlock]; omega
      simpa [gridBlock,groupSignal] using orOf (gridBlock grid a) nonempty stageLegal members)
  have listed : Listed n mid (List.ofFn (groupSignal grid)) := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact known i (List.mem_finRange i)
  obtain ⟨next,last,output⟩ :=
    threshold (List.ofFn (groupSignal grid)) (by simpa using large) groups.2.2 listed
  have shape : twoOn (List.ofFn (groupSignal grid)) =
      (fun u v => decide ((grid.symm u).1 ≠ (grid.symm v).1)) := by
    funext u v
    exact groupsTwo grid u v
  refine ⟨next,?_,shape ▸ output⟩
  simpa only [List.length_finRange,List.length_ofFn,Nat.mul_comm (q-1) q] using extension_trans groups last

private theorem exactCost (q : Nat) (large : 2 ≤ q) :
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (q * q) => decide (u ≠ v)) (3*q*q+4*q-9) := by
  let rowGrid : Fin q × Fin q ≃ Fin (q*q) := finProdFinEquiv
  let colGrid : Fin q × Fin q ≃ Fin (q*q) := (Equiv.prodComm _ _).trans rowGrid
  obtain ⟨union,initial,stock⟩ := unionLayer (q*q)
  obtain ⟨rows,rowCost,rowDiff⟩ := gridLayer rowGrid large initial.2.2 stock
  obtain ⟨cols,colCost,colDiff⟩ := gridLayer colGrid large rowCost.2.2 (fun i => keeps rowCost.1 (stock i))
  obtain ⟨gates,last,output⟩ := put colCost.2.2 false (keeps colCost.1 rowDiff) colDiff
  obtain ⟨out,_,read⟩ := output
  refine ⟨⟨gates,out⟩,last.2.2,?_,?_⟩
  · have cost := (extension_trans (extension_trans (extension_trans initial rowCost) colCost) last).2.1
    simp only [List.length_nil,Nat.zero_add] at cost
    have groupCost : q*(q-1)+q = q*q := by
      calc
        _ = q*((q-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ = q*q := by rw [Nat.sub_add_cancel (by omega)]
    change gates.length ≤ 3*q*q+4*q-9
    rw [Nat.mul_assoc 3 q q]
    omega
  · intro u v
    rw [read u v]
    change (decide ((rowGrid.symm u).1 ≠ (rowGrid.symm v).1) ||
      decide ((rowGrid.symm u).2 ≠ (rowGrid.symm v).2)) = decide (u ≠ v)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro (h | h) same <;> exact h (by rw [same])
    · intro apart
      by_contra! coordinate
      exact apart (rowGrid.symm.injective (Prod.ext coordinate.1 coordinate.2))

end PEqualNP.Outside.L_meta_171499

theorem PEqualNP.Outside.L_meta_171499 :
    ∀ (q : ℕ), 2 ≤ q →
      PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (q * q) => decide (u ≠ v)) (3 * q * q + 4 * q - 9) :=
  PEqualNP.Outside.L_meta_171499.exactCost
