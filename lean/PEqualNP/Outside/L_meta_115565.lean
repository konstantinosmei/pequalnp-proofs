import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115565

namespace Geometry.RawEight

abbrev Word := BitVec 64
abbrev Address := BitVec 4

structure Slot where
  op : BitVec 2
  left : Address
  right : Address

def select {α : Type} (fallback : α) (address : Address) (offset : ℕ) : List α → α
  | [] => fallback
  | head :: tail =>
      bif address == BitVec.ofNat 4 offset then head else select fallback address (offset + 1) tail

def value (wires : List Word) (gate : Slot) : Word :=
  let a := select 0 gate.left 0 wires
  let b := select 0 gate.right 0 wires
  if gate.op = 0 then a &&& b else if gate.op = 1 then a ||| b else ~~~a

def initial : List Word :=
  [0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc,
    0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def hamilton : Word := 0xe888a000c0000000
def triangle : Word := 0x8800880088008800

def run (slots : List Slot) : List Word :=
  slots.foldl (fun wires slot => wires ++ [value wires slot]) initial

end Geometry.RawEight

namespace Geometry.Frontier

open Geometry.RawEight

inductive Op where
  | inv (source : Word)
  | meet (left right : Word)
  | join (left right : Word)

def Op.parents : Op → Finset Word
  | .inv source => {source}
  | .meet left right | .join left right => {left, right}

def Op.result : Op → Word
  | .inv source => ~~~source
  | .meet left right => left &&& right
  | .join left right => left ||| right

def allOnes : Word := 0xffffffffffffffff

def goals : Finset Word := {hamilton, triangle}

def initialValues : Finset Word := (RawEight.initial.drop 2).toFinset

inductive Trace : ℕ → Finset Word → Prop where
  | done : Trace 0 goals
  | step {remaining : ℕ} {before : Finset Word} (op : Op)
      (available : op.parents ⊆ before) (fresh : op.result ∉ before)
      (notZero : op.result ≠ 0) (notOnes : op.result ≠ allOnes)
      (removed : Finset Word) (removes : removed ⊆ op.parents)
      (keepsGoals : Disjoint removed goals)
      (tail : Trace remaining (insert op.result (before \ removed))) :
      Trace (remaining + 1) before

end Geometry.Frontier

namespace Geometry.RawEight

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def address (wire : ℕ) : Address := BitVec.ofNat 4 (wire + 2)

def encode : Gate → Slot
  | ⟨.and, a :: b :: _⟩ => ⟨0, address a, address b⟩
  | ⟨.and, [a]⟩ => ⟨0, address a, address a⟩
  | ⟨.and, []⟩ => ⟨0, 1, 1⟩
  | ⟨.or, a :: b :: _⟩ => ⟨1, address a, address b⟩
  | ⟨.or, [a]⟩ => ⟨1, address a, address a⟩
  | ⟨.or, []⟩ => ⟨1, 0, 0⟩
  | ⟨.not, a :: _⟩ => ⟨2, address a, 0⟩
  | ⟨.not, []⟩ => ⟨2, 0, 0⟩
  | _ => ⟨1, 0, 0⟩

def appendSlot (w : List Word) (s : Slot) : List Word := w ++ [value w s]

def inputRow (row : Fin 64) (wire : Fin 6) : Bool := row.val.testBit wire.val

def bits (row : Fin 64) (words : List Word) : List Bool :=
  words.map fun w => w.getLsbD row.val

theorem select_eq_getD {α : Type} (xs : List α) (fallback : α) (a : Address) (offset : ℕ)
    (offset_le : offset ≤ a.toNat) (fits : offset + xs.length ≤ 16) :
    select fallback a offset xs = xs.getD (a.toNat - offset) fallback := by
  induction xs generalizing offset with
  | nil => simp [select]
  | cons w xs ih =>
    have hoff : offset < 16 := by simp at fits; omega
    have tnat : (BitVec.ofNat 4 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact hoff)]
    by_cases eq : a.toNat = offset
    · have same : a = BitVec.ofNat 4 offset := BitVec.eq_of_toNat_eq (eq.trans tnat.symm)
      have chosen : (a == BitVec.ofNat 4 offset) = true := by simp [same]
      simp [select, chosen, eq]
    · have different : a ≠ BitVec.ofNat 4 offset := fun h => eq ((congrArg BitVec.toNat h).trans tnat)
      have diff : a.toNat - offset = (a.toNat - (offset + 1)) + 1 := by omega
      have chosen : (a == BitVec.ofNat 4 offset) = false := by simpa using different
      simp [select, chosen, diff, ih (offset+1) (by omega) (by simp at fits; omega)]

private theorem bit_select (r : Fin 64) (w : List Word) (a : Address) (offset : ℕ) :
    (select 0 a offset w).getLsbD r.val = select false a offset (bits r w) := by
  induction w generalizing offset with
  | nil => simp [select, bits]
  | cons head tail ih =>
    simp only [bits, List.map_cons, select]
    cases (a == BitVec.ofNat 4 offset)
    · exact ih (offset+1)
    · rfl

private theorem read_input_bit (r : Fin 64) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length ≤ 16)
    (a : ℕ) (ha : a < 14) :
    (select 0 (address a) 0 w).getLsbD r.val = x.getD a false := by
  have hlen : (false :: true :: x).length ≤ 16 := by
    rw [← repr]
    simpa [bits] using fits
  have atNat : (address a).toNat = a + 2 := by
    rw [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact show a + 2 < 16 by omega
  rw [bit_select, repr, select_eq_getD _ _ _ _ (Nat.zero_le _) (by simpa using hlen), atNat]
  simp

private theorem read_constant (r : Fin 64) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length ≤ 16) :
    (select 0 0 0 w).getLsbD r.val = false ∧ (select 0 1 0 w).getLsbD r.val = true := by
  have hlen : (false :: true :: x).length ≤ 16 := by
    rw [← repr]
    simpa [bits] using fits
  constructor <;> rw [bit_select, repr,
    select_eq_getD _ _ _ _ (Nat.zero_le _) (by simpa using hlen)] <;> rfl

private theorem gate_value (r : Fin 64) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length ≤ 16)
    (g : Gate) (ops : g.op = .and ∨ g.op = .or ∨ g.op = .not) (arity : g.inputs.length ≤ 2)
    (reads : ∀ i ∈ g.inputs, i < 14) :
    (value w (encode g)).getLsbD r.val = g.op.eval (g.inputs.map fun i => x.getD i false) := by
  obtain ⟨op, input⟩ := g
  change op = .and ∨ op = .or ∨ op = .not at ops
  have row_bound : r.val < 64 := r.isLt
  have constants := read_constant r w x repr fits
  have read (a : ℕ) (ha : a ∈ input) := read_input_bit r w x repr fits a (reads a ha)
  rcases ops with rfl | rfl | rfl <;>
    rcases input with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    simp_all [encode, value, GateOp.eval]

private theorem initial_bits :
    ∀ r : Fin 64, bits r initial = false :: true :: List.ofFn (inputRow r) := by
  decide +kernel

private theorem targets_bits :
    ∀ r : Fin 64,
      hamilton.getLsbD r.val =
        ((inputRow r 0 && inputRow r 3 && inputRow r 5 && inputRow r 2) ||
          (inputRow r 0 && inputRow r 4 && inputRow r 5 && inputRow r 1) ||
          (inputRow r 1 && inputRow r 3 && inputRow r 4 && inputRow r 2)) ∧
      triangle.getLsbD r.val = (inputRow r 0 && inputRow r 3 && inputRow r 1) := by
  decide +kernel

def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_correct (r : Fin 64) (gs : List Gate) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length + gs.length ≤ 16)
    (valid : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i < 14) :
    bits r ((gs.map encode).foldl appendSlot w) = false :: true :: gs.foldl appendGate x := by
  induction gs generalizing w x with
  | nil => exact repr
  | cons g gs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hg := valid g (by simp)
    apply ih
    · simp only [appendSlot, appendGate, bits, List.map_append, List.map_cons, List.map_nil]
      change bits r w ++ _ = _
      rw [repr, gate_value r w x repr (by simp at fits; omega) g hg.1 hg.2.1 hg.2.2]
      rfl
    · simp [appendSlot] at fits ⊢
      omega
    · intro h hh
      exact valid h (by simp [hh])

private theorem append_slots_extends (slots : List Slot) (w : List Word) :
    ∃ tail : List Word, slots.foldl appendSlot w = w ++ tail ∧ tail.length = slots.length := by
  induction slots generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons s ss ih =>
    obtain ⟨tail, hh, length⟩ := ih (appendSlot w s)
    refine ⟨value w s :: tail, ?_, by simp [length]⟩
    rw [List.foldl_cons, hh]
    simp [appendSlot]

private theorem append_gates_length (gs : List Gate) (w : List Bool) :
    (gs.foldl appendGate w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendGate, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem output_in_range (C : Circuit) (p : ℕ)
    (on : (C.wires (List.ofFn fun _ : Fin 6 => true)).getD p false = true) :
    p < 6 + C.gates.length := by
  have length : (C.wires (List.ofFn fun _ : Fin 6 => true)).length = 6 + C.gates.length := by
    change (C.gates.foldl appendGate _).length = _
    simp [append_gates_length]
  by_contra! bad
  rw [List.getD_eq_default _ _ (by omega)] at on
  contradiction

private theorem valid_gates (C : Circuit) (fanin : FanInTwo C) (size : C.size ≤ 8)
    (backwards : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) :
    ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i < 14 := by
  have bound : C.gates.length ≤ 8 := size
  intro g member
  have allowed := fanin g member
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp member
  refine ⟨by simpa using allowed.1, allowed.2, ?_⟩
  intro a am
  have hg : C.gates[k]? = some g := List.getElem?_eq_some_iff.mpr ⟨hk, e⟩
  have reader := backwards k g hg a am
  omega

theorem circuit_code (C : Circuit) (fanin : FanInTwo C) (size : C.size ≤ 8)
    (backwards : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k)
    (i j : ℕ)
    (computesH : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false =
      ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) ||
        (x 1 && x 3 && x 4 && x 2)))
    (computesT : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (x 0 && x 3 && x 1)) :
    ∃ code : List Slot, code.length = 8 ∧ ∃ hi ti : Address,
      select 0 hi 0 (run code) = hamilton ∧ select 0 ti 0 (run code) = triangle := by
  have bound : C.gates.length ≤ 8 := size
  have i_ok := output_in_range C i (computesH fun _ => true)
  have j_ok := output_in_range C j (computesT fun _ => true)
  let padding := List.replicate (8 - C.gates.length) (⟨1, 0, 0⟩ : Slot)
  let code := C.gates.map encode ++ padding
  have eight : code.length = 8 := by simp [code, padding]; omega
  let words := (C.gates.map encode).foldl appendSlot initial
  obtain ⟨tail, pad_eq, pad_length⟩ := append_slots_extends padding words
  obtain ⟨old, old_eq, old_length⟩ := append_slots_extends (C.gates.map encode) initial
  have word_len : words.length = 8 + C.gates.length := by
    change ((C.gates.map encode).foldl appendSlot initial).length = _
    rw [old_eq, List.length_append, old_length]
    simp [initial]
  have code_eq : run code = words ++ tail := by
    change code.foldl appendSlot initial = _
    simp only [code, List.foldl_append]
    exact pad_eq
  have total : (run code).length = 16 := by
    rw [code_eq]
    simp [word_len, pad_length, padding]
    omega
  have preserves (r : Fin 64) (p : ℕ) (hp : p < 6 + C.gates.length) :
      (select 0 (address p) 0 (run code)).getLsbD r.val =
        (C.wires (List.ofFn (inputRow r))).getD p false := by
    have q : (address p).toNat = p + 2 := by
      rw [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      exact show p + 2 < 16 by omega
    rw [select_eq_getD _ _ _ _ (Nat.zero_le _) (by simp [total]), Nat.sub_zero, q,
      code_eq, List.getD_append _ _ _ _ (by omega)]
    have same := read_input_bit r words _ (fold_correct r C.gates initial _ (initial_bits r)
      (by simp [initial]; omega) (valid_gates C fanin size backwards)) (by omega) p (by omega)
    rw [select_eq_getD _ _ _ _ (Nat.zero_le _) (by simp [word_len]; omega), Nat.sub_zero, q] at same
    exact same
  refine ⟨code, eight, address i, address j, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact (preserves ⟨k, hk⟩ i i_ok).trans ((computesH _).trans (targets_bits ⟨k,hk⟩).1.symm)
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact (preserves ⟨k, hk⟩ j j_ok).trans ((computesT _).trans (targets_bits ⟨k,hk⟩).2.symm)

end Geometry.RawEight

namespace Geometry.Frontier

open Geometry.RawEight

private def withConstants (w : Finset Word) : Finset Word := insert (0#64) (insert allOnes w)

private theorem allOnes_eq : allOnes = BitVec.allOnes 64 := rfl

private theorem select_covered (a : Address) (offset : ℕ) (w : List Word)
    (s : Finset Word) (covers : w.toFinset ⊆ withConstants s) :
    select 0 a offset w ∈ withConstants s := by
  induction w generalizing offset with
  | nil => simp [select, withConstants]
  | cons x xs ih =>
    rw [select]
    cases (a == BitVec.ofNat 4 offset)
    · exact ih (offset + 1) (fun _ h => covers (by simpa using Or.inr h))
    · exact covers (by simp)

private theorem raw_operation (w : List Word) (slot : Slot) (s : Finset Word)
    (covers : w.toFinset ⊆ withConstants s) :
    ∃ op : Op, op.parents ⊆ withConstants s ∧ op.result = value w slot := by
  have hleft := select_covered slot.left 0 w s covers
  have hright := select_covered slot.right 0 w s covers
  by_cases andOp : slot.op = 0
  · exact ⟨.meet (select 0 slot.left 0 w) (select 0 slot.right 0 w),
      by simpa only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hleft hright,
      by simp only [Op.result, value, ite_eq_left andOp]⟩
  by_cases orOp : slot.op = 1
  · exact ⟨.join (select 0 slot.left 0 w) (select 0 slot.right 0 w),
      by simpa only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hleft hright,
      by simp only [Op.result, value, ite_eq_right andOp, ite_eq_left orOp]⟩
  · exact ⟨.inv (select 0 slot.left 0 w), by simpa only [Op.parents, Finset.singleton_subset_iff] using hleft,
      by simp only [Op.result, value, ite_eq_right andOp, ite_eq_right orOp]⟩

private theorem normalized_parents (s : Finset Word) (op : Op)
    (available : op.parents ⊆ withConstants s) (newValue : op.result ∉ withConstants s) : op.parents ⊆ s := by
  cases op with
  | inv a =>
    simp only [Op.parents, Finset.singleton_subset_iff, withConstants, Finset.mem_insert] at available ⊢
    rcases available with rfl | rfl | ha
    · exact False.elim (newValue (by simp only [Op.result, BitVec.not_zero, withConstants,
        allOnes_eq, Finset.mem_insert, true_or, or_true]))
    · exact False.elim (newValue (by simp only [Op.result, allOnes_eq, BitVec.not_allOnes,
        withConstants, Finset.mem_insert, true_or]))
    · exact ha
  | meet a b =>
    simp only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      withConstants, Finset.mem_insert] at available ⊢
    rcases available with ⟨rfl | rfl | ha, rfl | rfl | hb⟩ <;>
      simp only [Op.result, withConstants, allOnes_eq, Finset.mem_insert, BitVec.zero_and,
        BitVec.and_zero, BitVec.allOnes_and, BitVec.and_allOnes] at newValue <;> tauto
  | join a b =>
    simp only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      withConstants, Finset.mem_insert] at available ⊢
    rcases available with ⟨rfl | rfl | ha, rfl | rfl | hb⟩ <;>
      simp only [Op.result, withConstants, allOnes_eq, Finset.mem_insert, BitVec.zero_or,
        BitVec.or_zero, BitVec.allOnes_or, BitVec.or_allOnes] at newValue <;> tauto

private inductive Build : ℕ → Finset Word → Finset Word → Prop where
  | done (s : Finset Word) : Build 0 s s
  | step {n : ℕ} {s final : Finset Word} (op : Op)
      (available : op.parents ⊆ s) (fresh : op.result ∉ s)
      (notZero : op.result ≠ 0) (notOnes : op.result ≠ allOnes)
      (tail : Build n (insert op.result s) final) : Build (n + 1) s final

private theorem normalized_build (slots : List Slot) (w : List Word) (s : Finset Word)
    (covers : w.toFinset ⊆ withConstants s) :
    ∃ n final, n ≤ slots.length ∧ Build n s final ∧
      (slots.foldl appendSlot w).toFinset ⊆ withConstants final := by
  induction slots generalizing w s with
  | nil => exact ⟨0, s, by simp, .done s, covers⟩
  | cons slot tail ih =>
    let v := value w slot
    by_cases found : v ∈ withConstants s
    · have next : (appendSlot w slot).toFinset ⊆ withConstants s := by
        intro a h
        simp only [appendSlot, List.mem_toFinset, List.mem_append, List.mem_singleton] at h
        rcases h with old | rfl
        · exact covers (List.mem_toFinset.mpr old)
        · exact found
      obtain ⟨n, f, small, build, covered⟩ := ih _ _ next
      exact ⟨n, f, by simp; omega, build, covered⟩
    · obtain ⟨op, available, eval⟩ := raw_operation w slot s covers
      have novel : op.result ∉ withConstants s := by rwa [eval]
      have parents := normalized_parents s op available novel
      have next : (appendSlot w slot).toFinset ⊆ withConstants (insert op.result s) := by
        intro a h
        simp only [appendSlot, List.mem_toFinset, List.mem_append, List.mem_singleton] at h
        rcases h with old | rfl
        · have old' := covers (List.mem_toFinset.mpr old)
          simp only [withConstants, Finset.mem_insert] at old' ⊢
          tauto
        · rw [← eval]
          simp only [withConstants, Finset.mem_insert, true_or, or_true]
      obtain ⟨n, f, small, build, covered⟩ := ih _ _ next
      simp only [withConstants, Finset.mem_insert, not_or] at novel
      exact ⟨n + 1, f, by simp; omega, .step op parents novel.2.2 novel.1 novel.2.1 build, covered⟩

private theorem live_trace {n : ℕ} {s final : Finset Word} (build : Build n s final)
    (want : goals ⊆ final) :
    ∃ k before, k ≤ n ∧ before ⊆ s ∧ goals ∩ s ⊆ before ∧ Trace k before := by
  induction build with
  | done s =>
    exact ⟨0, goals, le_rfl, want, Finset.inter_subset_left, .done⟩
  | @step n s final op available fresh notZero notOnes tail ih =>
    obtain ⟨k, after, hk, restricted, preserves, rest⟩ := ih want
    by_cases used : op.result ∈ after
    · let before := after.erase op.result ∪ op.parents
      let removed := op.parents \ after
      have beforeSub : before ⊆ s := by
        intro x h
        simp only [before, Finset.mem_union, Finset.mem_erase] at h
        rcases h with ⟨ne, live⟩ | parent
        · have q := restricted live
          simpa [ne] using q
        · exact available parent
      have preserveBefore : goals ∩ s ⊆ before := by
        intro x h
        obtain ⟨goal, availableNow⟩ := Finset.mem_inter.mp h
        have ne : x ≠ op.result := fun e => fresh (e ▸ availableNow)
        have later := preserves (Finset.mem_inter.mpr ⟨goal, Finset.mem_insert_of_mem availableNow⟩)
        simp [before, ne, later]
      have kept : Disjoint removed goals := by
        apply Finset.disjoint_left.mpr
        intro x hr hgoal
        obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hr
        exact hn (preserves (Finset.mem_inter.mpr ⟨hgoal, Finset.mem_insert_of_mem (available hp)⟩))
      have stepState : insert op.result (before \ removed) = after := by
        ext x
        simp only [before, removed, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
        by_cases hit : x = op.result
        · subst x; simp [used]
        · simp only [hit, false_or]; tauto
      refine ⟨k + 1, before, by omega, beforeSub, preserveBefore, ?_⟩
      refine .step op Finset.subset_union_right (fun hit => fresh (beforeSub hit)) notZero notOnes
        removed Finset.sdiff_subset kept ?_
      rwa [stepState]
    · refine ⟨k, after, by omega, ?_, ?_, rest⟩
      · intro x live
        have ne : x ≠ op.result := fun e => used (e ▸ live)
        simpa [ne] using restricted live
      · intro x h
        obtain ⟨goal, old⟩ := Finset.mem_inter.mp h
        exact preserves (Finset.mem_inter.mpr ⟨goal, Finset.mem_insert_of_mem old⟩)

private theorem initial_covered : RawEight.initial.toFinset ⊆ withConstants initialValues := by
  decide +kernel

private theorem goals_nonconstant (g : Word) (hg : g ∈ goals) : g ≠ 0 ∧ g ≠ allOnes := by
  simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> decide +kernel

theorem trace_of_raw (code : List Slot) (a b : Address)
    (h : select 0 a 0 (run code) = hamilton) (t : select 0 b 0 (run code) = triangle) :
    ∃ k before, k ≤ code.length ∧ before ⊆ initialValues ∧ Trace k before := by
  obtain ⟨n, final, hn, build, cover⟩ := normalized_build code RawEight.initial initialValues initial_covered
  change (run code).toFinset ⊆ withConstants final at cover
  have ham := select_covered a 0 (run code) final cover
  have tri := select_covered b 0 (run code) final cover
  rw [h] at ham
  rw [t] at tri
  have all : goals ⊆ final := by
    intro g hg
    have no := goals_nonconstant g hg
    have avail : g ∈ withConstants final := by
      simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> assumption
    simp only [withConstants, Finset.mem_insert] at avail
    exact (avail.resolve_left no.1).resolve_left no.2
  obtain ⟨k, before, hk, sub, _, trace⟩ := live_trace build all
  exact ⟨k, before, hk.trans hn, sub, trace⟩

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

theorem parents_card (op : Op) : op.parents.card ≤ 2 := by
  cases op
  · simp [Op.parents]
  · exact Finset.card_le_two
  · exact Finset.card_le_two

theorem trace_capacity {k : ℕ} {before : Finset Word} (h : Trace k before) :
    before.card ≤ k + 2 := by
  induction h with
  | done => exact Finset.card_le_two
  | @step n s op available fresh _ _ removed removes _ _ ih =>
    have within := removes.trans available
    have maxRemoved := (Finset.card_le_card removes).trans (parents_card op)
    have balance := Finset.card_sdiff_add_card_eq_card within
    have freshAfterRemoval : op.result ∉ s \ removed :=
      fun p => fresh (Finset.mem_sdiff.mp p).1
    rw [Finset.card_insert_of_notMem freshAfterRemoval] at ih
    omega

theorem missing_after_step (before removed : Finset Word) (result : Word)
    (keepsGoals : Disjoint removed goals) :
    goals \ insert result (before \ removed) = (goals \ before).erase result := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  by_cases isGoal : x ∈ goals
  · have notRemoved : x ∉ removed := fun hx => Finset.disjoint_left.mp keepsGoals hx isGoal
    simp only [isGoal, notRemoved, true_and, not_false_eq_true,
      not_or, and_comm]
  · simp [isGoal]

theorem trace_missing_targets {k : ℕ} {before : Finset Word} (h : Trace k before) :
    (goals \ before).card ≤ k := by
  induction h with
  | done => simp
  | @step n s op _ _ _ _ removed _ keep _ ih =>
    rw [missing_after_step s removed op.result keep] at ih
    by_cases made : op.result ∈ goals \ s
    · have step := Finset.card_erase_add_one made
      omega
    · have eq := Finset.erase_eq_of_notMem made
      rw [eq] at ih
      omega

theorem first_is_target_if_saturated {k : ℕ} {before : Finset Word}
    (h : Trace (k + 1) before) (sat : (goals \ before).card = k + 1) :
    ∃ op : Op, op.parents ⊆ before ∧ op.result ∈ goals \ before := by
  cases h with
  | step op available _ _ _ removed _ keep tail =>
    refine ⟨op,available,?_⟩
    have bound := trace_missing_targets tail
    rw [missing_after_step before removed op.result keep] at bound
    by_contra missing
    rw [Finset.erase_eq_of_notMem missing] at bound
    omega

theorem trace_zero {before : Finset Word} (h : Trace 0 before) : before = goals := by
  cases h
  rfl

theorem one_step_is_target {before : Finset Word} (h : Trace 1 before) :
    ∃ op : Op, op.parents ⊆ before ∧ op.result ∈ goals \ before := by
  cases h with
  | step op available fresh _ _ removed _ _ tail =>
    have result : op.result ∈ insert op.result (before \ removed) := Finset.mem_insert_self _ _
    rw [trace_zero tail] at result
    exact ⟨op,available,Finset.mem_sdiff.mpr ⟨result,fresh⟩⟩

theorem saturated_step {n : ℕ} {before removed : Finset Word} {op : Op}
    (available : op.parents ⊆ before) (fresh : op.result ∉ before)
    (removes : removed ⊆ op.parents)
    (tail : Trace n (insert op.result (before \ removed)))
    (capacity : before.card = n + 3) :
    removed = op.parents ∧ (insert op.result (before \ removed)).card = n + 2 := by
  have bound := trace_capacity tail
  have balance := Finset.card_sdiff_add_card_eq_card (removes.trans available)
  have new : op.result ∉ before \ removed := fun h => fresh (Finset.mem_sdiff.mp h).1
  rw [Finset.card_insert_of_notMem new] at bound ⊢
  have fewer := Finset.card_le_card removes
  have maxParents := parents_card op
  refine ⟨Finset.eq_of_subset_of_card_le removes (by omega), by omega⟩

theorem result_agrees (op : Op) {a b : ℕ} (aLt : a < 64) (bLt : b < 64)
    (agrees : ∀ z ∈ op.parents, z.getLsbD a = z.getLsbD b) :
    op.result.getLsbD a = op.result.getLsbD b := by
  cases op with
  | inv src =>
    have eq := agrees src (by simp [Op.parents])
    simp only [Op.result, BitVec.getLsbD_not, aLt, bLt, decide_true, Bool.true_and, eq]
  | meet l r =>
    have le := agrees l (by simp [Op.parents])
    have re := agrees r (by simp [Op.parents])
    simp [Op.result, le, re]
  | join l r =>
    have le := agrees l (by simp [Op.parents])
    have re := agrees r (by simp [Op.parents])
    simp [Op.result, le, re]

theorem saturated_no_shared_separator {k : ℕ} {before : Finset Word} {w : Word}
    {a b c d : ℕ} (trace : Trace k before)
    (capacity : before.card = k + 2)
    (aLt : a < 64) (bLt : b < 64) (cLt : c < 64) (dLt : d < 64)
    (ham : hamilton.getLsbD a ≠ hamilton.getLsbD b)
    (tri : triangle.getLsbD c ≠ triangle.getLsbD d)
    (first : ∀ z ∈ before, z ≠ w → z.getLsbD a = z.getLsbD b)
    (second : ∀ z ∈ before, z ≠ w → z.getLsbD c = z.getLsbD d) :
    False := by
  induction trace generalizing w with
  | done =>
    have eqHam : hamilton = w := by
      by_contra no
      exact ham (first _ (by simp [goals]) no)
    have eqTri : triangle = w := by
      by_contra no
      exact tri (second _ (by simp [goals]) no)
    have different : hamilton ≠ triangle := by decide +kernel
    exact different (eqHam.trans eqTri.symm)
  | @step n s op available fresh _ _ removed removes _ tail ih =>
    have ⟨same, nextCap⟩ := saturated_step available fresh removes tail (by rw [capacity])
    by_cases consumed : w ∈ removed
    · apply ih (w := op.result) nextCap
      · intro z hz diff
        have old := (Finset.mem_insert.mp hz).resolve_left diff
        exact first z (Finset.mem_sdiff.mp old).1 (fun eq => (Finset.mem_sdiff.mp old).2 (eq ▸ consumed))
      · intro z hz diff
        have old := (Finset.mem_insert.mp hz).resolve_left diff
        exact second z (Finset.mem_sdiff.mp old).1 (fun eq => (Finset.mem_sdiff.mp old).2 (eq ▸ consumed))
    · have notParent : w ∉ op.parents := by rwa [← same]
      have outFirst := result_agrees op aLt bLt fun z hz =>
        first z (available hz) (fun eq => notParent (eq ▸ hz))
      have outSecond := result_agrees op cLt dLt fun z hz =>
        second z (available hz) (fun eq => notParent (eq ▸ hz))
      apply ih (w := w) nextCap
      · intro z hz diff
        rcases Finset.mem_insert.mp hz with rfl | old
        · exact outFirst
        · exact first z (Finset.mem_sdiff.mp old).1 diff
      · intro z hz diff
        rcases Finset.mem_insert.mp hz with rfl | old
        · exact outSecond
        · exact second z (Finset.mem_sdiff.mp old).1 diff

theorem targets_agree_of_initial_agree {k : ℕ} {before : Finset Word} (trace : Trace k before)
    {a b : ℕ} (aLt : a < 64) (bLt : b < 64)
    (agrees : ∀ z ∈ before, z.getLsbD a = z.getLsbD b) :
    ∀ t ∈ goals, t.getLsbD a = t.getLsbD b := by
  induction trace with
  | done => exact agrees
  | step op available _ _ _ _ _ _ _ ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | previous
    · exact result_agrees op aLt bLt (fun p hp => agrees p (available hp))
    · exact agrees z (Finset.mem_sdiff.mp previous).1

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

private def inputWitnesses : List (Word × ℕ × ℕ) :=
  [(0xaaaaaaaaaaaaaaaa,44,45), (0xcccccccccccccccc,28,30),
    (0xf0f0f0f0f0f0f0f0,26,30), (0xff00ff00ff00ff00,22,30),
    (0xffff0000ffff0000,14,30), (0xffffffff00000000,13,45)]

private theorem covers_check :
    (RawEight.initial.drop 2).all (fun w => inputWitnesses.any (fun v => decide (v.1 = w))) = true := by
  decide +kernel

private theorem sound_check :
    inputWitnesses.all (fun v =>
      decide (v.2.1 < 64 ∧ v.2.2 < 64 ∧
        hamilton.getLsbD v.2.1 ≠ hamilton.getLsbD v.2.2) &&
      (RawEight.initial.drop 2).all (fun w => decide
        (w ≠ v.1 → w.getLsbD v.2.1 = w.getLsbD v.2.2))) = true := by
  decide +kernel

private theorem inputWitnesses_cover (w : Word) (hw : w ∈ initialValues) :
    ∃ witness ∈ inputWitnesses, witness.1 = w := by
  have test := List.all_eq_true.mp covers_check w (List.mem_toFinset.mp hw)
  obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp test
  exact ⟨v,hv,of_decide_eq_true eq⟩

private theorem inputWitnesses_sound (witness : Word × ℕ × ℕ)
    (present : witness ∈ inputWitnesses) :
    witness.2.1 < 64 ∧ witness.2.2 < 64 ∧
      hamilton.getLsbD witness.2.1 ≠ hamilton.getLsbD witness.2.2 ∧
      ∀ w ∈ initialValues, w ≠ witness.1 →
        w.getLsbD witness.2.1 = w.getLsbD witness.2.2 := by
  obtain ⟨bounds,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sound_check witness present)
  obtain ⟨first,second,diff⟩ := of_decide_eq_true bounds
  refine ⟨first,second,diff,?_⟩
  intro other ho
  exact of_decide_eq_true (List.all_eq_true.mp test other (List.mem_toFinset.mp ho))

theorem trace_requires_all_inputs {k : ℕ} {live : Finset Word}
    (subset : live ⊆ initialValues) (trace : Trace k live) :
    live = initialValues := by
  apply Finset.Subset.antisymm subset
  intro w hw
  by_contra omitted
  obtain ⟨witness,listed,pointsTo⟩ := inputWitnesses_cover w hw
  obtain ⟨firstLt,secondLt,different,agrees⟩ := inputWitnesses_sound witness listed
  apply different
  apply targets_agree_of_initial_agree trace firstLt secondLt _ hamilton (by simp [goals])
  intro v hv
  exact agrees v (subset hv) (fun eq => omitted (eq.trans pointsTo ▸ hv))

end Geometry.Frontier

namespace Geometry.Frontier

inductive CatalogueTree where
  | empty
  | node (key : Nat) (left right : CatalogueTree)
  | branch (pivot : Nat) (left right : CatalogueTree)

namespace CatalogueTree

def entries : CatalogueTree → List Nat
  | .empty => []
  | .node key left right => key :: (left.entries ++ right.entries)
  | .branch _ left right => left.entries ++ right.entries

def contains (tree : CatalogueTree) (wanted : Nat) : Bool :=
  match tree with
  | .empty => false
  | .node key left right =>
    if wanted < key then left.contains wanted
    else if key < wanted then right.contains wanted
    else true
  | .branch pivot left right =>
    if wanted < pivot then left.contains wanted else right.contains wanted

theorem contains_sound {tree : CatalogueTree} {key : Nat} (h : tree.contains key = true) :
    key ∈ tree.entries := by
  induction tree with
  | empty => simp [contains] at h
  | node entry left right leftSound rightSound =>
    unfold contains at h
    split at h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (leftSound h))
    · rename_i notLess
      split at h
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (rightSound h))
      · rename_i notGreater
        have same : key = entry := Nat.le_antisymm
          (Nat.le_of_not_gt notGreater) (Nat.le_of_not_gt notLess)
        subst key
        exact List.mem_cons_self
  | branch pivot left right leftSound rightSound =>
    unfold contains at h
    split at h
    · exact List.mem_append_left _ (leftSound h)
    · exact List.mem_append_right _ (rightSound h)

def all (tree : CatalogueTree) (p : Nat → Bool) : Bool :=
  match tree with
  | .empty => true
  | .node key left right => p key && left.all p && right.all p
  | .branch _ left right => left.all p && right.all p

theorem all_entries (tree : CatalogueTree) (p : Nat → Bool) : tree.all p = tree.entries.all p := by
  induction tree with
  | empty => rfl
  | node key left right leftAll rightAll =>
    simp [all, entries, leftAll, rightAll, List.all_append, Bool.and_assoc]
  | branch pivot left right leftAll rightAll =>
    simp [all, entries, leftAll, rightAll, List.all_append]

theorem all_eq_true {tree : CatalogueTree} {p : Nat → Bool} :
    tree.all p = true ↔ ∀ key ∈ tree.entries, p key = true := by
  rw [all_entries, List.all_eq_true]

end CatalogueTree

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

def directions : List (ℕ × Word) :=
  [(1, 0xaaaaaaaaaaaaaaaa), (2, 0xcccccccccccccccc), (4, 0xf0f0f0f0f0f0f0f0),
    (8, 0xff00ff00ff00ff00), (16, 0xffff0000ffff0000), (32, 0xffffffff00000000)]

def difference (stride : ℕ) (w : Word) : Word := w ^^^ (w >>> stride)

def combinedDifference (stride : ℕ) : List Word → Word
  | [] => 0
  | w :: ws => difference stride w ||| combinedDifference stride ws

def need (target : Word) (direction : ℕ × Word) : Word :=
  difference direction.1 target &&& ~~~direction.2

def hasCoverage (ws : List Word) : Bool :=
  directions.all fun direction =>
    let required := need hamilton direction ||| need triangle direction
    combinedDifference direction.1 ws &&& required == required

def aloneFor (ws : List Word) (w target : Word) : Bool :=
  directions.any fun direction =>
    (need target direction &&& ~~~combinedDifference direction.1 (ws.filter (· != w))) != 0

def prune (remaining : ℕ) (ws : List Word) : Bool :=
  (decide (remaining + 2 < ws.length)) ||
  (decide (remaining < (goals \ ws.toFinset).card)) || !hasCoverage ws ||
  (ws.length == remaining + 2 && ws.any fun w => aloneFor ws w hamilton && aloneFor ws w triangle)

private theorem get_difference (stride : ℕ) (w : Word) (i : ℕ) :
    (difference stride w).getLsbD i = true ↔ w.getLsbD i ≠ w.getLsbD (stride + i) := by
  rw [difference, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  cases w.getLsbD i <;> cases w.getLsbD (stride + i) <;> decide

private theorem get_combined (stride : ℕ) (ws : List Word) (i : ℕ) :
    (combinedDifference stride ws).getLsbD i = true ↔
      ∃ w ∈ ws, w.getLsbD i ≠ w.getLsbD (stride + i) := by
  induction ws with
  | nil => simp [combinedDifference]
  | cons w ws ih =>
    rw [combinedDifference, BitVec.getLsbD_or, Bool.or_eq_true, get_difference, ih]
    simp [List.mem_cons, or_and_right, exists_or]

private theorem directions_check :
    directions.all (fun d => (List.finRange 64).all fun i =>
      d.2.getLsbD i.val || decide (d.1 + i.val < 64)) = true := by decide +kernel

private theorem valid_delta {d : ℕ × Word} (hd : d ∈ directions) {i : ℕ} (hi : i < 64)
    (low : d.2.getLsbD i = false) : d.1 + i < 64 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp directions_check d hd)
    ⟨i, hi⟩ (by simp)
  simpa [low] using h

private theorem need_bits {target : Word} {d : ℕ × Word} (hd : d ∈ directions)
    {i : ℕ} (hi : i < 64) (needed : (need target d).getLsbD i = true) :
    d.1 + i < 64 ∧ target.getLsbD i ≠ target.getLsbD (d.1 + i) := by
  rw [need, BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true] at needed
  have low : d.2.getLsbD i = false := by simpa [hi] using needed.2
  exact ⟨valid_delta hd hi low, (get_difference d.1 target i).mp needed.1⟩

theorem coverage_of_trace {remaining : ℕ} {ws : List Word}
    (trace : Trace remaining ws.toFinset) : hasCoverage ws = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases req : (need hamilton d ||| need triangle d).getLsbD i
  · simp
  · simp only [Bool.and_true]
    by_contra impossible
    have agrees z (hz : z ∈ ws.toFinset) : z.getLsbD i = z.getLsbD (d.1 + i) := by
      by_contra separated
      exact impossible ((get_combined d.1 ws i).mpr ⟨z, by simpa using hz, separated⟩)
    rw [BitVec.getLsbD_or, Bool.or_eq_true] at req
    rcases req with h | t
    · have ⟨hj, differs⟩ := need_bits hd hi h
      exact differs (targets_agree_of_initial_agree trace hi hj agrees hamilton (by simp [goals]))
    · have ⟨hj, differs⟩ := need_bits hd hi t
      exact differs (targets_agree_of_initial_agree trace hi hj agrees triangle (by simp [goals]))

private theorem bit_of_nonzero (x : Word) (nz : x ≠ 0) : ∃ i < 64, x.getLsbD i = true := by
  by_contra noBit
  apply nz
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases eq : x.getLsbD i
  · simp
  · exact (noBit ⟨i, hi, eq⟩).elim

theorem aloneFor_sound {ws : List Word} {w target : Word} (alone : aloneFor ws w target = true) :
    ∃ a b : ℕ, a < 64 ∧ b < 64 ∧ target.getLsbD a ≠ target.getLsbD b ∧
      ∀ z ∈ ws.toFinset, z ≠ w → z.getLsbD a = z.getLsbD b := by
  obtain ⟨d, hd, used⟩ := List.any_eq_true.mp alone
  have nz : need target d &&& ~~~combinedDifference d.1 (ws.filter (· != w)) ≠ 0 := by
    simpa using used
  obtain ⟨i, hi, bit⟩ := bit_of_nonzero _ nz
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true] at bit
  have ⟨hj, differs⟩ := need_bits hd hi bit.1
  have zero : (combinedDifference d.1 (ws.filter (· != w))).getLsbD i = false := by
    simpa [hi] using bit.2
  refine ⟨i, d.1 + i, hi, hj, differs, ?_⟩
  intro z hz distinct
  by_contra separates
  have mem : z ∈ ws.filter (· != w) := by simp [distinct, show z ∈ ws by simpa using hz]
  have one := (get_combined d.1 (ws.filter (· != w)) i).mpr ⟨z, mem, separates⟩
  simp [zero] at one

theorem prune_sound {remaining : ℕ} {ws : List Word} (nodup : ws.Nodup)
    (trace : Trace remaining ws.toFinset) : prune remaining ws = false := by
  have size : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nodup
  have cap := trace_capacity trace
  have missing := trace_missing_targets trace
  suffices noShare : ws.length = remaining + 2 →
      (ws.any fun w => aloneFor ws w hamilton && aloneFor ws w triangle) = false by
    unfold prune
    rw [show decide (remaining + 2 < ws.length) = false by simp; omega,
      show decide (remaining < (goals \ ws.toFinset).card) = false by simp; omega,
      coverage_of_trace trace]
    simp only [Bool.false_or, Bool.not_true]
    by_cases filled : ws.length = remaining + 2
    · rw [beq_iff_eq.mpr filled, noShare filled, Bool.true_and]
    · have eq : (ws.length == remaining + 2) = false := by simpa using filled
      rw [eq, Bool.false_and]
  intro filled
  apply List.any_eq_false.mpr
  intro w _ both
  rw [Bool.and_eq_true] at both
  obtain ⟨a, b, ha, hb, ham, onlyFirst⟩ := aloneFor_sound both.1
  obtain ⟨c, d, hc, hd, tri, onlySecond⟩ := aloneFor_sound both.2
  exact saturated_no_shared_separator (w := w) trace (size.trans filled) ha hb hc hd ham tri
    onlyFirst onlySecond

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

private def remainingNeed (stride : ℕ) : Word → List Word → Word
  | mask, [] => mask
  | mask, w :: ws =>
    if mask = 0#64 then 0#64 else remainingNeed stride (mask &&& ~~~difference stride w) ws

private theorem remainingNeed_eq (stride : ℕ) (ws : List Word) (mask : Word) :
    remainingNeed stride mask ws = mask &&& ~~~combinedDifference stride ws := by
  induction ws generalizing mask with
  | nil =>
    change mask = mask &&& ~~~(0#64)
    simp only [BitVec.not_zero, BitVec.and_allOnes]
  | cons w ws ih =>
    by_cases zero : mask = 0#64
    · rw [zero]
      simp only [remainingNeed, ite_true, BitVec.zero_and]
    · rw [remainingNeed, ite_eq_right zero, ih, combinedDifference, BitVec.not_or, BitVec.and_assoc]

private theorem boolean_mask (a b : Bool) : (a && !b) = false ↔ (b && a) = a := by
  cases a <;> cases b <;> decide

private theorem word_mask (a b : Word) : a &&& ~~~b = 0#64 ↔ b &&& a = a := by
  constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have bit := congrArg (fun w : Word => w.getLsbD i) h
    rw [BitVec.getLsbD_and]
    apply (boolean_mask (a.getLsbD i) (b.getLsbD i)).mp
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and] using bit
  · have bit := congrArg (fun w : Word => w.getLsbD i) h
    have hz := (boolean_mask (a.getLsbD i) (b.getLsbD i)).mpr (by simpa only [BitVec.getLsbD_and] using bit)
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and] using hz

def fastCoverage (ws : List Word) : Bool :=
  directions.all fun direction =>
    let required := need hamilton direction ||| need triangle direction
    remainingNeed direction.1 required ws == 0#64

theorem fastCoverage_eq (ws : List Word) : fastCoverage ws = hasCoverage ws := by
  unfold fastCoverage hasCoverage
  congr 1
  funext direction
  dsimp only
  rw [remainingNeed_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, word_mask]

private def missingCount (ws : List Word) : ℕ :=
  (if ws.contains hamilton then 0 else 1) + (if ws.contains triangle then 0 else 1)

private theorem missingCount_eq (ws : List Word) : missingCount ws = (goals \ ws.toFinset).card := by
  have distinct : hamilton ≠ triangle := by decide +kernel
  by_cases hh : hamilton ∈ ws <;> by_cases ht : triangle ∈ ws <;>
    simp [missingCount, goals, hh, ht, distinct, Finset.sdiff_eq_filter,
      Finset.filter_insert, Finset.filter_singleton]

def fastPrune (remaining : ℕ) (ws : List Word) : Bool :=
  (decide (remaining + 2 < ws.length)) ||
  (decide (remaining < missingCount ws)) || !fastCoverage ws ||
  (ws.length == remaining + 2 && ws.any fun w => aloneFor ws w hamilton && aloneFor ws w triangle)

theorem fastPrune_eq (remaining : ℕ) (ws : List Word) : fastPrune remaining ws = prune remaining ws := by
  rw [fastPrune, prune, missingCount_eq, fastCoverage_eq]

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

private def anyGate (hit : Word → Bool) : List Word → Bool
  | [] => false
  | x :: xs => hit (~~~x) ||
      xs.any (fun y => hit (x &&& y) || hit (x ||| y)) ||
      anyGate hit xs

private theorem anyGate_inv (ws : List Word) {hit : Word → Bool}
    {a : Word} (mem : a ∈ ws) (yes : hit (~~~a) = true) :
    anyGate hit ws = true := by
  induction ws with
  | nil => simp at mem
  | cons w ws ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · simp [anyGate, yes]
    · simp [anyGate, ih old]

private theorem anyGate_binary (ws : List Word) {hit : Word → Bool}
    {a b : Word} (ma : a ∈ ws) (mb : b ∈ ws) (ne : a ≠ b)
    (yes : (hit (a &&& b) || hit (a ||| b)) = true) : anyGate hit ws = true := by
  induction ws with
  | nil => simp at ma
  | cons w tail ih =>
    rcases List.mem_cons.mp ma with rfl | am
    · have old := (List.mem_cons.mp mb).resolve_left (Ne.symm ne)
      have found : tail.any (fun y => hit (a &&& y) || hit (a ||| y)) = true :=
        List.any_eq_true.mpr ⟨b,old,yes⟩
      simp [anyGate, found]
    · rcases List.mem_cons.mp mb with rfl | bm
      · have reversed : (hit (b &&& a) || hit (b ||| a)) = true := by
          rwa [BitVec.and_comm, BitVec.or_comm]
        have found : tail.any (fun y => hit (b &&& y) || hit (b ||| y)) = true :=
          List.any_eq_true.mpr ⟨a,am,reversed⟩
        simp [anyGate, found]
      · simp [anyGate, ih am bm]

private theorem anyGate_complete (ws : List Word) (hit : Word → Bool) (op : Op)
    (parents : op.parents ⊆ ws.toFinset) (fresh : op.result ∉ ws.toFinset)
    (yes : hit op.result = true) : anyGate hit ws = true := by
  cases op with
  | inv a =>
    exact anyGate_inv ws (List.mem_toFinset.mp (parents (by simp [Op.parents]))) yes
  | meet a b =>
    have am := parents (by simp [Op.parents] : a ∈ (Op.meet a b).parents)
    have bm := parents (by simp [Op.parents] : b ∈ (Op.meet a b).parents)
    have ne : a ≠ b := by
      intro same
      subst b
      exact fresh (by simpa [Op.result] using am)
    exact anyGate_binary ws (List.mem_toFinset.mp am) (List.mem_toFinset.mp bm) ne
      (by simp [show hit (a &&& b) = true from yes])
  | join a b =>
    have am := parents (by simp [Op.parents] : a ∈ (Op.join a b).parents)
    have bm := parents (by simp [Op.parents] : b ∈ (Op.join a b).parents)
    have ne : a ≠ b := by
      intro same
      subst b
      exact fresh (by simpa [Op.result] using am)
    exact anyGate_binary ws (List.mem_toFinset.mp am) (List.mem_toFinset.mp bm) ne
      (by simp [show hit (a ||| b) = true from yes])

private def finishOne (ws : List Word) (target : Word) : Bool :=
  ws.contains target || anyGate (· == target) ws

private def finishUsing (ws : List Word) (target mid : Word) : Bool :=
  (~~~mid == target) || ws.any (fun a => ((mid &&& a) == target) || ((mid ||| a) == target))

private def finishTwo (ws : List Word) (target : Word) : Bool :=
  finishOne ws target || anyGate (finishUsing ws target) ws

def fastTerminal (k : ℕ) (ws : List Word) : Bool :=
  let h := ws.contains hamilton
  let t := ws.contains triangle
  if h && t then true else
    match k with
    | 0 => false
    | 1 => if h then finishOne ws triangle else if t then finishOne ws hamilton else false
    | 2 =>
      if h then finishTwo ws triangle else if t then finishTwo ws hamilton else
      anyGate (fun mid => ((mid == hamilton) && finishOne (mid :: ws) triangle) ||
        ((mid == triangle) && finishOne (mid :: ws) hamilton)) ws
    | _ => true

private theorem finishOne_complete (ws : List Word) (target : Word) (op : Op)
    (parents : op.parents ⊆ ws.toFinset) (out : op.result = target) :
    finishOne ws target = true := by
  by_cases mem : target ∈ ws.toFinset
  · simp [finishOne, List.mem_toFinset.mp mem]
  · have found := anyGate_complete ws (· == target) op parents (by rwa [out]) (by simp [out])
    simp [finishOne, found]

private theorem finishUsing_complete (ws : List Word) (mid target : Word) (op : Op)
    (parents : op.parents ⊆ (mid :: ws).toFinset)
    (newUsed : mid ∈ op.parents) (out : op.result = target) (notAlready : mid ≠ target) :
    finishUsing ws target mid = true := by
  cases op with
  | inv a =>
    have eq : a = mid := (Finset.mem_singleton.mp newUsed).symm
    subst a
    simp [finishUsing, show ~~~mid = target from out]
  | meet a b =>
    have full : mid = a ∨ mid = b := by simpa [Op.parents] using newUsed
    have ab : a ≠ b := by
      intro eq
      subst b
      have same := full.elim id id
      subst a
      exact notAlready (by simpa [Op.result] using out)
    rcases full with eq | eq
    · subst mid
      have mb := parents (by simp [Op.parents] : b ∈ (Op.meet a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp mb)).resolve_left (Ne.symm ab)
      have found : ws.any (fun w => ((a &&& w) == target) || ((a ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨b,old,by simp [show a &&& b = target from out]⟩
      simp [finishUsing, found]
    · subst mid
      have ma := parents (by simp [Op.parents] : a ∈ (Op.meet a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp ma)).resolve_left ab
      have eq : b &&& a = target := by rw [BitVec.and_comm]; exact out
      have found : ws.any (fun w => ((b &&& w) == target) || ((b ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨a,old,by simp [eq]⟩
      simp [finishUsing, found]
  | join a b =>
    have full : mid = a ∨ mid = b := by simpa [Op.parents] using newUsed
    have ab : a ≠ b := by
      intro eq
      subst b
      have same := full.elim id id
      subst a
      exact notAlready (by simpa [Op.result] using out)
    rcases full with eq | eq
    · subst mid
      have mb := parents (by simp [Op.parents] : b ∈ (Op.join a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp mb)).resolve_left (Ne.symm ab)
      have found : ws.any (fun w => ((a &&& w) == target) || ((a ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨b,old,by simp [show a ||| b = target from out]⟩
      simp [finishUsing, found]
    · subst mid
      have ma := parents (by simp [Op.parents] : a ∈ (Op.join a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp ma)).resolve_left ab
      have eq : b ||| a = target := by rw [BitVec.or_comm]; exact out
      have found : ws.any (fun w => ((b &&& w) == target) || ((b ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨a,old,by simp [eq]⟩
      simp [finishUsing, found]

private theorem step_info {k : ℕ} {s : Finset Word} (trace : Trace (k+1) s) :
    ∃ (op : Op) (removed : Finset Word), op.parents ⊆ s ∧ op.result ∉ s ∧ Disjoint removed goals ∧
      Trace k (insert op.result (s \ removed)) := by
  cases trace with
  | step op available fresh _ _ removed _ keeps tail =>
    exact ⟨op,removed,available,fresh,keeps,tail⟩

private theorem keeps_target {s removed : Finset Word} {out target : Word}
    (keeps : Disjoint removed goals) (alive : target ∈ s) (goal : target ∈ goals) :
    target ∈ insert out (s \ removed) :=
  Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨alive,
    fun bad => Finset.disjoint_left.mp keeps bad goal⟩)

private theorem relax_parents {s removed : Finset Word} {op : Op} {mid : Word}
    (parents : op.parents ⊆ insert mid (s \ removed)) :
    op.parents ⊆ insert mid s := by
  intro a ha
  rcases Finset.mem_insert.mp (parents ha) with rfl | live
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp live).1

private theorem one_with_other {s : Finset Word} {target other : Word}
    (trace : Trace 1 s) (pair : goals = {target,other}) (known : other ∈ s) :
    ∃ op : Op, op.parents ⊆ s ∧ op.result = target := by
  obtain ⟨op,parents,missing⟩ := one_step_is_target trace
  have ne : op.result ≠ other := fun e => (Finset.mem_sdiff.mp missing).2 (e ▸ known)
  have g := (Finset.mem_sdiff.mp missing).1
  rw [pair] at g
  exact ⟨op,parents,(Finset.mem_insert.mp g).resolve_right
    (fun info => ne (Finset.mem_singleton.mp info))⟩

private theorem finishTwo_complete (ws : List Word) {target other : Word}
    (trace : Trace 2 ws.toFinset) (pair : goals = {target,other})
    (known : other ∈ ws.toFinset) : finishTwo ws target = true := by
  obtain ⟨first,removed,args,fresh,keeps,tail⟩ := step_info trace
  by_cases done : first.result = target
  · simp [finishTwo,finishOne_complete ws target first args done]
  have alive := keeps_target (out := first.result) keeps known (by simp [pair])
  obtain ⟨second,parents,out⟩ := one_with_other tail pair alive
  have args2 := relax_parents parents
  by_cases introduced : first.result ∈ second.parents
  · have valid : finishUsing ws target first.result = true :=
      finishUsing_complete ws first.result target second (by simpa using args2)
        introduced out done
    have has := anyGate_complete ws (finishUsing ws target) first args fresh valid
    simp [finishTwo,has]
  · have old : second.parents ⊆ ws.toFinset :=
      fun v hv => (Finset.mem_insert.mp (args2 hv)).resolve_left (fun eq => introduced (eq ▸ hv))
    simp [finishTwo,finishOne_complete ws target second old out]

private theorem goal_pair_card : goals.card = 2 := by decide +kernel

private theorem both_missing (ws : List Word)
    (trace : Trace 2 ws.toFinset) (hamMissing : hamilton ∉ ws.toFinset)
    (triMissing : triangle ∉ ws.toFinset) :
    anyGate (fun mid => ((mid == hamilton) && finishOne (mid :: ws) triangle) ||
      ((mid == triangle) && finishOne (mid :: ws) hamilton)) ws = true := by
  obtain ⟨first,removed,args,fresh,keeps,tail⟩ := step_info trace
  have absent : goals \ ws.toFinset = goals := by
    apply Finset.Subset.antisymm Finset.sdiff_subset
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨hg, ?_⟩
    simp only [goals,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hamMissing
    · exact triMissing
  have next := trace_missing_targets tail
  rw [missing_after_step _ _ _ keeps,absent] at next
  have made : first.result ∈ goals := by
    by_contra away
    rw [Finset.erase_eq_of_notMem away,goal_pair_card] at next
    omega
  apply anyGate_complete ws _ first args fresh
  simp only [goals,Finset.mem_insert,Finset.mem_singleton] at made
  have after : first.result ∈ insert first.result (ws.toFinset \ removed) :=
    Finset.mem_insert_self _ _
  have pairSwap : goals = {triangle,hamilton} := Finset.pair_comm _ _
  rcases made with ham | tri
  · have alive : hamilton ∈ insert first.result (ws.toFinset \ removed) := ham ▸ after
    obtain ⟨second,parents,out⟩ := one_with_other tail pairSwap alive
    have final := finishOne_complete (first.result :: ws) triangle second
      (by simpa using relax_parents parents) out
    have check : finishOne (hamilton :: ws) triangle = true := by simpa only [ham] using final
    simp [ham, check]
  · have alive : triangle ∈ insert first.result (ws.toFinset \ removed) := tri ▸ after
    obtain ⟨second,parents,out⟩ := one_with_other tail rfl alive
    have final := finishOne_complete (first.result :: ws) hamilton second
      (by simpa using relax_parents parents) out
    have check : finishOne (triangle :: ws) hamilton = true := by simpa only [tri] using final
    simp [tri, check]

theorem fastTerminal_complete (k : ℕ) (ws : List Word) (trace : Trace k ws.toFinset) :
    fastTerminal k ws = true := by
  by_cases h : hamilton ∈ ws <;> by_cases t : triangle ∈ ws
  · simp [fastTerminal,h,t]
  · have hmem := List.mem_toFinset.mpr h
    have pair : goals = {triangle,hamilton} := Finset.pair_comm _ _
    rcases k with _ | _ | _ | k
    · have g := trace_zero trace
      have yes : triangle ∈ goals := by simp [goals]
      exact False.elim (t (List.mem_toFinset.mp (g.symm ▸ yes)))
    · obtain ⟨op,args,out⟩ := one_with_other trace pair hmem
      simp [fastTerminal,h,t,finishOne_complete ws _ op args out]
    · simp [fastTerminal,h,t,finishTwo_complete ws trace pair hmem]
    · simp [fastTerminal,h,t]
  · have tmem := List.mem_toFinset.mpr t
    rcases k with _ | _ | _ | k
    · have g := trace_zero trace
      have yes : hamilton ∈ goals := by simp [goals]
      exact False.elim (h (List.mem_toFinset.mp (g.symm ▸ yes)))
    · obtain ⟨op,args,out⟩ := one_with_other trace rfl tmem
      simp [fastTerminal,h,t,finishOne_complete ws _ op args out]
    · simp [fastTerminal,h,t,finishTwo_complete ws trace rfl tmem]
    · simp [fastTerminal,h,t]
  · have hm : hamilton ∉ ws.toFinset := fun a => h (List.mem_toFinset.mp a)
    have tm : triangle ∉ ws.toFinset := fun a => t (List.mem_toFinset.mp a)
    rcases k with _ | _ | _ | k
    · have g := trace_zero trace
      have yes : hamilton ∈ goals := by simp [goals]
      exact False.elim (hm (g.symm ▸ yes))
    · have subset : goals \ ws.toFinset = goals := by
        apply Finset.Subset.antisymm Finset.sdiff_subset
        intro goal mem
        refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
        simp only [goals,Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl | rfl <;> assumption
      have bound := trace_missing_targets trace
      rw [subset,goal_pair_card] at bound
      omega
    · simp [fastTerminal,h,t,both_missing ws trace hm tm]
    · simp [fastTerminal,h,t]

end Geometry.Frontier

namespace Geometry.Frontier

private def packDead : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + 2^64 * (packDead ws + 1)

private def inputWord0 : ℕ := 0xaaaaaaaaaaaaaaaa
private def inputWord1 : ℕ := 0xcccccccccccccccc
private def inputWord2 : ℕ := 0xf0f0f0f0f0f0f0f0
private def inputWord3 : ℕ := 0xff00ff00ff00ff00
private def inputWord4 : ℕ := 0xffff0000ffff0000
private def inputWord5 : ℕ := 0xffffffff00000000
private def w0 : ℕ := 0x000000000000ffff
private def w1 : ℕ := 0x0000000000ff00ff
private def w2 : ℕ := 0x000000000f0f0f0f
private def w3 : ℕ := 0x0000000033333333
private def w4 : ℕ := 0x0000000055555555
private def w5 : ℕ := 0x00000000aaaaaaaa
private def w6 : ℕ := 0x00000000cccccccc
private def w7 : ℕ := 0x00000000eeeeeeee
private def w8 : ℕ := 0x00000000f0f0f0f0
private def w9 : ℕ := 0x00000000fafafafa
private def w10 : ℕ := 0x00000000fcfcfcfc
private def w11 : ℕ := 0x00000000ff00ff00
private def w12 : ℕ := 0x00000000ffaaffaa
private def w13 : ℕ := 0x00000000ffccffcc
private def w14 : ℕ := 0x00000000ffff0000
private def w15 : ℕ := 0x00000000ffffaaaa
private def w16 : ℕ := 0x00000000fffff0f0
private def w17 : ℕ := 0x00000000ffffff00
private def w18 : ℕ := 0x00000000ffffffff
private def w19 : ℕ := 0x000000ff000000ff
private def w20 : ℕ := 0x000000ffffffffff
private def w21 : ℕ := 0x00000f0f00000f0f
private def w22 : ℕ := 0x00000f0fffffffff
private def w23 : ℕ := 0x0000333300003333
private def w24 : ℕ := 0x0000555500005555
private def w25 : ℕ := 0x00005555ffffffff
private def w26 : ℕ := 0x0000aaaa0000aaaa
private def w27 : ℕ := 0x0000cccc0000cccc
private def w28 : ℕ := 0x0000eeee0000eeee
private def w29 : ℕ := 0x0000f0f00000f0f0
private def w30 : ℕ := 0x0000fafa0000fafa
private def w31 : ℕ := 0x0000fcfc0000fcfc
private def w32 : ℕ := 0x0000ff000000ff00
private def w33 : ℕ := 0x0000ffaa0000ffaa
private def w34 : ℕ := 0x0000ffcc0000ffcc
private def w35 : ℕ := 0x0000ffff00000000
private def w36 : ℕ := 0x0000ffff0000cccc
private def w37 : ℕ := 0x0000ffff0000f0f0
private def w38 : ℕ := 0x0000ffff0000ff00
private def w39 : ℕ := 0x0000ffff0000ffff
private def w40 : ℕ := 0x0000ffff00ffffff
private def w41 : ℕ := 0x0000ffff0f0fffff
private def w42 : ℕ := 0x0000ffff3333ffff
private def w43 : ℕ := 0x0000ffffffff0000
private def w44 : ℕ := 0x0000ffffffffffff
private def w45 : ℕ := 0x000f000f000f000f
private def w46 : ℕ := 0x0033003300330033
private def w47 : ℕ := 0x00330033ffffffff
private def w48 : ℕ := 0x0033ffff0033ffff
private def w49 : ℕ := 0x0055005500550055
private def w50 : ℕ := 0x00550055ffffffff
private def w51 : ℕ := 0x0055ffff0055ffff
private def w52 : ℕ := 0x00aa00aa00aa00aa
private def w53 : ℕ := 0x00cc00cc00cc00cc
private def w54 : ℕ := 0x00ee00ee00ee00ee
private def w55 : ℕ := 0x00f000f000f000f0
private def w56 : ℕ := 0x00fa00fa00fa00fa
private def w57 : ℕ := 0x00fc00fc00fc00fc
private def w58 : ℕ := 0x00ff000000ff0000
private def w59 : ℕ := 0x00ff00aa00ff00aa
private def w60 : ℕ := 0x00ff00ff00000000
private def w61 : ℕ := 0x00ff00ff00cc00cc
private def w62 : ℕ := 0x00ff00ff00ff00ff
private def w63 : ℕ := 0x00ff00ff33ff33ff
private def w64 : ℕ := 0x00ff00ffff00ff00
private def w65 : ℕ := 0x00ff00ffffffffff
private def w66 : ℕ := 0x00ff55ff00ff55ff
private def w67 : ℕ := 0x00ffff0000ffff00
private def w68 : ℕ := 0x00ffffff00ffffff
private def w69 : ℕ := 0x0303030303030303
private def w70 : ℕ := 0x03030303ffffffff
private def w71 : ℕ := 0x0303ffff0303ffff
private def w72 : ℕ := 0x03ff03ff03ff03ff
private def w73 : ℕ := 0x0505050505050505
private def w74 : ℕ := 0x05050505ffffffff
private def w75 : ℕ := 0x0505ffff0505ffff
private def w76 : ℕ := 0x05ff05ff05ff05ff
private def w77 : ℕ := 0x0a0a0a0a0a0a0a0a
private def w78 : ℕ := 0x0c0c0c0c0c0c0c0c
private def w79 : ℕ := 0x0e0e0e0e0e0e0e0e
private def w80 : ℕ := 0x0f000f000f000f00
private def w81 : ℕ := 0x0f0a0f0a0f0a0f0a
private def w82 : ℕ := 0x0f0c0f0c0f0c0f0c
private def w83 : ℕ := 0x0f0f00000f0f0000
private def w84 : ℕ := 0x0f0f0a0a0f0f0a0a
private def w85 : ℕ := 0x0f0f0f000f0f0f00
private def w86 : ℕ := 0x0f0f0f0f00000000
private def w87 : ℕ := 0x0f0f0f0f0c0c0c0c
private def w88 : ℕ := 0x0f0f0f0f0f000f00
private def w89 : ℕ := 0x0f0f0f0f0f0f0000
private def w90 : ℕ := 0x0f0f0f0f0f0f0f0f
private def w91 : ℕ := 0x0f0f0f0f0f0fffff
private def w92 : ℕ := 0x0f0f0f0f0fff0fff
private def w93 : ℕ := 0x0f0f0f0f3f3f3f3f
private def w94 : ℕ := 0x0f0f0f0ff0f0f0f0
private def w95 : ℕ := 0x0f0f0f0fffffffff
private def w96 : ℕ := 0x0f0f0fff0f0f0fff
private def w97 : ℕ := 0x0f0f5f5f0f0f5f5f
private def w98 : ℕ := 0x0f0ff0f00f0ff0f0
private def w99 : ℕ := 0x0f0fffff0f0fffff
private def w100 : ℕ := 0x0f3f0f3f0f3f0f3f
private def w101 : ℕ := 0x0f5f0f5f0f5f0f5f
private def w102 : ℕ := 0x0ff00ff00ff00ff0
private def w103 : ℕ := 0x0fff0fff0fff0fff
private def w104 : ℕ := 0x1111111111111111
private def w105 : ℕ := 0x11111111ffffffff
private def w106 : ℕ := 0x1111ffff1111ffff
private def w107 : ℕ := 0x11ff11ff11ff11ff
private def w108 : ℕ := 0x1f1f1f1f1f1f1f1f
private def w109 : ℕ := 0x2222222222222222
private def w110 : ℕ := 0x3030303030303030
private def w111 : ℕ := 0x3232323232323232
private def w112 : ℕ := 0x3300330033003300
private def w113 : ℕ := 0x3322332233223322
private def w114 : ℕ := 0x3333000033330000
private def w115 : ℕ := 0x3333222233332222
private def w116 : ℕ := 0x3333330033333300
private def w117 : ℕ := 0x3333333300000000
private def w118 : ℕ := 0x3333333333003300
private def w119 : ℕ := 0x3333333333333333
private def w120 : ℕ := 0x3333333333ff33ff
private def w121 : ℕ := 0x33333333cccccccc
private def w122 : ℕ := 0x33333333ffffffff
private def w123 : ℕ := 0x333333ff333333ff
private def w124 : ℕ := 0x3333777733337777
private def w125 : ℕ := 0x3333cccc3333cccc
private def w126 : ℕ := 0x3333ffff3333ffff
private def w127 : ℕ := 0x3377337733773377
private def w128 : ℕ := 0x33cc33cc33cc33cc
private def w129 : ℕ := 0x33ff33ff33ff33ff
private def w130 : ℕ := 0x3737373737373737
private def w131 : ℕ := 0x3c3c3c3c3c3c3c3c
private def w132 : ℕ := 0x3f3f3f3f3f3f3f3f
private def w133 : ℕ := 0x4444444444444444
private def w134 : ℕ := 0x5050505050505050
private def w135 : ℕ := 0x5454545454545454
private def w136 : ℕ := 0x5500550055005500
private def w137 : ℕ := 0x5544554455445544
private def w138 : ℕ := 0x5555000055550000
private def w139 : ℕ := 0x5555550055555500
private def w140 : ℕ := 0x5555555500000000
private def w141 : ℕ := 0x5555555544444444
private def w142 : ℕ := 0x5555555555005500
private def w143 : ℕ := 0x5555555555555555
private def w144 : ℕ := 0x5555555555ff55ff
private def w145 : ℕ := 0x5555555577777777
private def w146 : ℕ := 0x55555555aaaaaaaa
private def w147 : ℕ := 0x55555555ffffffff
private def w148 : ℕ := 0x555555ff555555ff
private def w149 : ℕ := 0x5555aaaa5555aaaa
private def w150 : ℕ := 0x5555ffff5555ffff
private def w151 : ℕ := 0x5577557755775577
private def w152 : ℕ := 0x55aa55aa55aa55aa
private def w153 : ℕ := 0x55ff55ff55ff55ff
private def w154 : ℕ := 0x5757575757575757
private def w155 : ℕ := 0x5a5a5a5a5a5a5a5a
private def w156 : ℕ := 0x5f5f5f5f5f5f5f5f
private def w157 : ℕ := 0x6666666666666666
private def w158 : ℕ := 0x7777777777777777
private def w159 : ℕ := 0x8080808080808080
private def w160 : ℕ := 0x8800880088008800
private def w161 : ℕ := 0x8888000088880000
private def w162 : ℕ := 0x8888888800000000
private def w163 : ℕ := 0x8888888888888888
private def w164 : ℕ := 0x9999999999999999
private def w165 : ℕ := 0xa000a000a000a000
private def w166 : ℕ := 0xa0a00000a0a00000
private def w167 : ℕ := 0xa0a0a0a000000000
private def w168 : ℕ := 0xa0a0a0a0a0a0a0a0
private def w169 : ℕ := 0xa5a5a5a5a5a5a5a5
private def w170 : ℕ := 0xa888a888a888a888
private def w171 : ℕ := 0xa8a8a8a800000000
private def w172 : ℕ := 0xa8a8a8a888888888
private def w173 : ℕ := 0xa8a8a8a8a8a8a8a8
private def w174 : ℕ := 0xaa000000aa000000
private def w175 : ℕ := 0xaa00aa0000000000
private def w176 : ℕ := 0xaa00aa00aa00aa00
private def w177 : ℕ := 0xaa55aa55aa55aa55
private def w178 : ℕ := 0xaa88aa00aa88aa00
private def w179 : ℕ := 0xaa88aa8800000000
private def w180 : ℕ := 0xaa88aa8888888888
private def w181 : ℕ := 0xaa88aa88aa00aa00
private def w182 : ℕ := 0xaa88aa88aa88aa88
private def w183 : ℕ := 0xaaa0aaa0aaa0aaa0
private def w184 : ℕ := 0xaaa8aaa8aaa8aaa8
private def w185 : ℕ := 0xaaaa000000000000
private def w186 : ℕ := 0xaaaa0000aaaa0000
private def w187 : ℕ := 0xaaaa5555aaaa5555
private def w188 : ℕ := 0xaaaa8888aaaa8888
private def w189 : ℕ := 0xaaaaa0a000000000
private def w190 : ℕ := 0xaaaaa0a0aaaaa0a0
private def w191 : ℕ := 0xaaaaa8a8aaaaa8a8
private def w192 : ℕ := 0xaaaaaa0000000000
private def w193 : ℕ := 0xaaaaaa00aa00aa00
private def w194 : ℕ := 0xaaaaaa00aaaaaa00
private def w195 : ℕ := 0xaaaaaa88aaaaaa88
private def w196 : ℕ := 0xaaaaaaa0aaaaaaa0
private def w197 : ℕ := 0xaaaaaaaa00000000
private def w198 : ℕ := 0xaaaaaaaa55555555
private def w199 : ℕ := 0xaaaaaaaa88008800
private def w200 : ℕ := 0xaaaaaaaa88888888
private def w201 : ℕ := 0xaaaaaaaaa0a0a0a0
private def w202 : ℕ := 0xaaaaaaaaa8a8a8a8
private def w203 : ℕ := 0xaaaaaaaaaa00aa00
private def w204 : ℕ := 0xaaaaaaaaaa88aa88
private def w205 : ℕ := 0xaaaaaaaaaaa0aaa0
private def w206 : ℕ := 0xaaaaaaaaaaaa0000
private def w207 : ℕ := 0xaaaaaaaaaaaa8888
private def w208 : ℕ := 0xaaaaaaaaaaaaaa00
private def w209 : ℕ := 0xaaaaaaaaaaffaaff
private def w210 : ℕ := 0xaaaaaaaabbbbbbbb
private def w211 : ℕ := 0xaaaaaaaaffffffff
private def w212 : ℕ := 0xaaaaaaffaaaaaaff
private def w213 : ℕ := 0xaaaaffff00000000
private def w214 : ℕ := 0xaaaaffffaaaaffff
private def w215 : ℕ := 0xaabbaabbaabbaabb
private def w216 : ℕ := 0xaaffaaff00000000
private def w217 : ℕ := 0xaaffaaffaaffaaff
private def w218 : ℕ := 0xabababababababab
private def w219 : ℕ := 0xafafafaf00000000
private def w220 : ℕ := 0xafafafafafafafaf
private def w221 : ℕ := 0xbbbbbbbb00000000
private def w222 : ℕ := 0xbbbbbbbbbbbbbbbb
private def w223 : ℕ := 0xc000c000c000c000
private def w224 : ℕ := 0xc0c00000c0c00000
private def w225 : ℕ := 0xc0c0c0c000000000
private def w226 : ℕ := 0xc0c0c0c0c0c0c0c0
private def w227 : ℕ := 0xc3c3c3c3c3c3c3c3
private def w228 : ℕ := 0xc888c888c888c888
private def w229 : ℕ := 0xc8c80000c8c80000
private def w230 : ℕ := 0xc8c88888c8c88888
private def w231 : ℕ := 0xc8c8c8c8c8c8c8c8
private def w232 : ℕ := 0xcc000000cc000000
private def w233 : ℕ := 0xcc00cc0000000000
private def w234 : ℕ := 0xcc00cc00cc00cc00
private def w235 : ℕ := 0xcc33cc33cc33cc33
private def w236 : ℕ := 0xcc880000cc880000
private def w237 : ℕ := 0xcc888888cc888888
private def w238 : ℕ := 0xcc88cc00cc88cc00
private def w239 : ℕ := 0xcc88cc88cc00cc00
private def w240 : ℕ := 0xcc88cc88cc88cc88
private def w241 : ℕ := 0xccc0ccc0ccc0ccc0
private def w242 : ℕ := 0xccc8ccc8ccc8ccc8
private def w243 : ℕ := 0xcccc000000000000
private def w244 : ℕ := 0xcccc0000c0c00000
private def w245 : ℕ := 0xcccc0000cc000000
private def w246 : ℕ := 0xcccc0000cccc0000
private def w247 : ℕ := 0xcccc0000ffff0000
private def w248 : ℕ := 0xcccc3333cccc3333
private def w249 : ℕ := 0xcccc8800cccc8800
private def w250 : ℕ := 0xcccc8888cccc8888
private def w251 : ℕ := 0xccccc0c0ccccc0c0
private def w252 : ℕ := 0xccccc8c8ccccc8c8
private def w253 : ℕ := 0xcccccc00cc00cc00
private def w254 : ℕ := 0xcccccc00cccccc00
private def w255 : ℕ := 0xcccccc88cccccc88
private def w256 : ℕ := 0xccccccc0ccccccc0
private def w257 : ℕ := 0xcccccccc00000000
private def w258 : ℕ := 0xcccccccc33333333
private def w259 : ℕ := 0xcccccccc88888888
private def w260 : ℕ := 0xccccccccc0c0c0c0
private def w261 : ℕ := 0xccccccccc8c8c8c8
private def w262 : ℕ := 0xcccccccccc00cc00
private def w263 : ℕ := 0xcccccccccc88cc88
private def w264 : ℕ := 0xccccccccccc0ccc0
private def w265 : ℕ := 0xcccccccccccc0000
private def w266 : ℕ := 0xcccccccccccc8888
private def w267 : ℕ := 0xcccccccccccccc00
private def w268 : ℕ := 0xccccccccccffccff
private def w269 : ℕ := 0xccccccccffffffff
private def w270 : ℕ := 0xccccccffccccccff
private def w271 : ℕ := 0xccccddddccccdddd
private def w272 : ℕ := 0xccccffffccccffff
private def w273 : ℕ := 0xccddccddccddccdd
private def w274 : ℕ := 0xccff0000ccff0000
private def w275 : ℕ := 0xccffccffccffccff
private def w276 : ℕ := 0xcdcdcdcdcdcdcdcd
private def w277 : ℕ := 0xcfcf0000cfcf0000
private def w278 : ℕ := 0xcfcfcfcfcfcfcfcf
private def w279 : ℕ := 0xdddd0000dddd0000
private def w280 : ℕ := 0xdddddddddddddddd
private def w281 : ℕ := 0xe000e000e000e000
private def w282 : ℕ := 0xe0a0e0a0e0a0e0a0
private def w283 : ℕ := 0xe0c0e0c0e0c0e0c0
private def w284 : ℕ := 0xe0e0a0a0e0e0a0a0
private def w285 : ℕ := 0xe0e0e0e0c0c0c0c0
private def w286 : ℕ := 0xe0e0e0e0e0e0e0e0
private def w287 : ℕ := 0xea00ea00ea00ea00
private def w288 : ℕ := 0xeaea0000eaea0000
private def w289 : ℕ := 0xeaeaeaea00000000
private def w290 : ℕ := 0xeaeaeaeaeaeaeaea
private def w291 : ℕ := 0xec00ec00ec00ec00
private def w292 : ℕ := 0xecec0000ecec0000
private def w293 : ℕ := 0xecececec00000000
private def w294 : ℕ := 0xecececececececec
private def w295 : ℕ := 0xee00aa00ee00aa00
private def w296 : ℕ := 0xee00ee00cc00cc00
private def w297 : ℕ := 0xee00ee00ee00ee00
private def w298 : ℕ := 0xeeaa0000eeaa0000
private def w299 : ℕ := 0xeeaaeeaa00000000
private def w300 : ℕ := 0xeeaaeeaaeeaaeeaa
private def w301 : ℕ := 0xeecc0000eecc0000
private def w302 : ℕ := 0xeecceecc00000000
private def w303 : ℕ := 0xeecceecceecceecc
private def w304 : ℕ := 0xeeee0000cccc0000
private def w305 : ℕ := 0xeeee0000eeee0000
private def w306 : ℕ := 0xeeeeaaaa00000000
private def w307 : ℕ := 0xeeeeaaaaeeeeaaaa
private def w308 : ℕ := 0xeeeecccceeeecccc
private def w309 : ℕ := 0xeeeeeeee00000000
private def w310 : ℕ := 0xeeeeeeeeaaaaaaaa
private def w311 : ℕ := 0xeeeeeeeecccccccc
private def w312 : ℕ := 0xeeeeeeeeeeeeeeee
private def w313 : ℕ := 0xf0000000f0000000
private def w314 : ℕ := 0xf000a000f000a000
private def w315 : ℕ := 0xf000f00000000000
private def w316 : ℕ := 0xf000f000c000c000
private def w317 : ℕ := 0xf000f000f0000000
private def w318 : ℕ := 0xf000f000f000f000
private def w319 : ℕ := 0xf000f000f0f0f0f0
private def w320 : ℕ := 0xf000f0f0f000f0f0
private def w321 : ℕ := 0xf00ff00ff00ff00f
private def w322 : ℕ := 0xf030f030f030f030
private def w323 : ℕ := 0xf050f050f050f050
private def w324 : ℕ := 0xf080f080f080f080
private def w325 : ℕ := 0xf0a0a0a0f0a0a0a0
private def w326 : ℕ := 0xf0a0f000f0a0f000
private def w327 : ℕ := 0xf0a0f0a0f000f000
private def w328 : ℕ := 0xf0a0f0a0f0a0f0a0
private def w329 : ℕ := 0xf0c0f000f0c0f000
private def w330 : ℕ := 0xf0c0f0c0c0c0c0c0
private def w331 : ℕ := 0xf0c0f0c0f000f000
private def w332 : ℕ := 0xf0c0f0c0f0c0f0c0
private def w333 : ℕ := 0xf0e0f0e0f0e0f0e0
private def w334 : ℕ := 0xf0f0000000000000
private def w335 : ℕ := 0xf0f00000f0f00000
private def w336 : ℕ := 0xf0f00f0ff0f00f0f
private def w337 : ℕ := 0xf0f0a000f0f0a000
private def w338 : ℕ := 0xf0f0a0a0f0f00000
private def w339 : ℕ := 0xf0f0a0a0f0f0a0a0
private def w340 : ℕ := 0xf0f0c0c0f0f0c0c0
private def w341 : ℕ := 0xf0f0e0e0f0f0e0e0
private def w342 : ℕ := 0xf0f0f000f000f000
private def w343 : ℕ := 0xf0f0f000f0f00000
private def w344 : ℕ := 0xf0f0f000f0f0f000
private def w345 : ℕ := 0xf0f0f0a0f0f0f0a0
private def w346 : ℕ := 0xf0f0f0c0f0f0f0c0
private def w347 : ℕ := 0xf0f0f0f000000000
private def w348 : ℕ := 0xf0f0f0f00f0f0f0f
private def w349 : ℕ := 0xf0f0f0f0a0a0a0a0
private def w350 : ℕ := 0xf0f0f0f0c000c000
private def w351 : ℕ := 0xf0f0f0f0c0c00000
private def w352 : ℕ := 0xf0f0f0f0c0c0c0c0
private def w353 : ℕ := 0xf0f0f0f0e0e0e0e0
private def w354 : ℕ := 0xf0f0f0f0f0000000
private def w355 : ℕ := 0xf0f0f0f0f000f000
private def w356 : ℕ := 0xf0f0f0f0f0a0f0a0
private def w357 : ℕ := 0xf0f0f0f0f0c0f0c0
private def w358 : ℕ := 0xf0f0f0f0f0f00000
private def w359 : ℕ := 0xf0f0f0f0f0f0a0a0
private def w360 : ℕ := 0xf0f0f0f0f0f0c0c0
private def w361 : ℕ := 0xf0f0f0f0f0f0f000
private def w362 : ℕ := 0xf0f0f0f0f0f0ffff
private def w363 : ℕ := 0xf0f0f0f0f0fff0ff
private def w364 : ℕ := 0xf0f0f0f0f3f3f3f3
private def w365 : ℕ := 0xf0f0f0f0ffffffff
private def w366 : ℕ := 0xf0f0f0fff0f0f0ff
private def w367 : ℕ := 0xf0f0f5f5f0f0f5f5
private def w368 : ℕ := 0xf0f0fffff0f0ffff
private def w369 : ℕ := 0xf0f3f0f3f0f3f0f3
private def w370 : ℕ := 0xf0f5f0f5f0f5f0f5
private def w371 : ℕ := 0xf0faf0faf0faf0fa
private def w372 : ℕ := 0xf0fcf0fcf0fcf0fc
private def w373 : ℕ := 0xf0fff0f0f0fff0f0
private def w374 : ℕ := 0xf0fff0fff0f0f0f0
private def w375 : ℕ := 0xf0fff0fff0fff0ff
private def w376 : ℕ := 0xf1f1f1f1f1f1f1f1
private def w377 : ℕ := 0xf3f3f3f3f3f3f3f3
private def w378 : ℕ := 0xf5f5f5f5f5f5f5f5
private def w379 : ℕ := 0xf800f800f800f800
private def w380 : ℕ := 0xf8f80000f8f80000
private def w381 : ℕ := 0xf8f8f8f800000000
private def w382 : ℕ := 0xf8f8f8f8f8f8f8f8
private def w383 : ℕ := 0xfa00aa00fa00aa00
private def w384 : ℕ := 0xfa00fa00fa00fa00
private def w385 : ℕ := 0xfaaa0000faaa0000
private def w386 : ℕ := 0xfaaafaaa00000000
private def w387 : ℕ := 0xfaaafaaafaaafaaa
private def w388 : ℕ := 0xfaf0faf0faf0faf0
private def w389 : ℕ := 0xfafa0000f0f00000
private def w390 : ℕ := 0xfafa0000fafa0000
private def w391 : ℕ := 0xfafaaaaa00000000
private def w392 : ℕ := 0xfafaaaaafafaaaaa
private def w393 : ℕ := 0xfafaf0f000000000
private def w394 : ℕ := 0xfafaf0f0fafaf0f0
private def w395 : ℕ := 0xfafafafa00000000
private def w396 : ℕ := 0xfafafafaaaaaaaaa
private def w397 : ℕ := 0xfafafafaf0f0f0f0
private def w398 : ℕ := 0xfafafafafafafafa
private def w399 : ℕ := 0xfc00fc00cc00cc00
private def w400 : ℕ := 0xfc00fc00fc00fc00
private def w401 : ℕ := 0xfccc0000fccc0000
private def w402 : ℕ := 0xfcccfccc00000000
private def w403 : ℕ := 0xfcccfcccfcccfccc
private def w404 : ℕ := 0xfcf0fcf0fcf0fcf0
private def w405 : ℕ := 0xfcfc0000cccc0000
private def w406 : ℕ := 0xfcfc0000f0f00000
private def w407 : ℕ := 0xfcfc0000fcfc0000
private def w408 : ℕ := 0xfcfcccccfcfccccc
private def w409 : ℕ := 0xfcfcf0f000000000
private def w410 : ℕ := 0xfcfcf0f0fcfcf0f0
private def w411 : ℕ := 0xfcfcfcfc00000000
private def w412 : ℕ := 0xfcfcfcfccccccccc
private def w413 : ℕ := 0xfcfcfcfcf0f0f0f0
private def w414 : ℕ := 0xfcfcfcfcfcfcfcfc
private def w415 : ℕ := 0xfe00fe00fe00fe00
private def w416 : ℕ := 0xfefe0000fefe0000
private def w417 : ℕ := 0xfefefefe00000000
private def w418 : ℕ := 0xfefefefefefefefe
private def w419 : ℕ := 0xff00000000000000
private def w420 : ℕ := 0xff000000ff000000
private def w421 : ℕ := 0xff0000ffff0000ff
private def w422 : ℕ := 0xff00aa00ff00aa00
private def w423 : ℕ := 0xff00cc00ff00cc00
private def w424 : ℕ := 0xff00ee00ff00ee00
private def w425 : ℕ := 0xff00f000ff00f000
private def w426 : ℕ := 0xff00fa00ff00fa00
private def w427 : ℕ := 0xff00fc00ff00fc00
private def w428 : ℕ := 0xff00ff0000000000
private def w429 : ℕ := 0xff00ff0000ff00ff
private def w430 : ℕ := 0xff00ff00aa00aa00
private def w431 : ℕ := 0xff00ff00cc00cc00
private def w432 : ℕ := 0xff00ff00ee00ee00
private def w433 : ℕ := 0xff00ff00f000f000
private def w434 : ℕ := 0xff00ff00fa00fa00
private def w435 : ℕ := 0xff00ff00fc00fc00
private def w436 : ℕ := 0xff00ff00ff000000
private def w437 : ℕ := 0xff00ff00ff00aa00
private def w438 : ℕ := 0xff00ff00ff00cc00
private def w439 : ℕ := 0xff00ff00ff33ff33
private def w440 : ℕ := 0xff00ff00ffffffff
private def w441 : ℕ := 0xff00ff55ff00ff55
private def w442 : ℕ := 0xff00ffffff00ffff
private def w443 : ℕ := 0xff03ff03ff03ff03
private def w444 : ℕ := 0xff05ff05ff05ff05
private def w445 : ℕ := 0xff0fff0fff0fff0f
private def w446 : ℕ := 0xff11ff11ff11ff11
private def w447 : ℕ := 0xff33ff33ff33ff33
private def w448 : ℕ := 0xff55ff55ff55ff55
private def w449 : ℕ := 0xff880000ff880000
private def w450 : ℕ := 0xff88ff8800000000
private def w451 : ℕ := 0xff88ff88ff88ff88
private def w452 : ℕ := 0xffa0ffa0ffa0ffa0
private def w453 : ℕ := 0xffaa0000ff000000
private def w454 : ℕ := 0xffaa0000ffaa0000
private def w455 : ℕ := 0xffaaaaaa00000000
private def w456 : ℕ := 0xffaaaaaaffaaaaaa
private def w457 : ℕ := 0xffaaff0000000000
private def w458 : ℕ := 0xffaaff00ffaaff00
private def w459 : ℕ := 0xffaaffaa00000000
private def w460 : ℕ := 0xffaaffaaaaaaaaaa
private def w461 : ℕ := 0xffaaffaaff00ff00
private def w462 : ℕ := 0xffaaffaaffaaffaa
private def w463 : ℕ := 0xffc0ffc0ffc0ffc0
private def w464 : ℕ := 0xffcc0000cccc0000
private def w465 : ℕ := 0xffcc0000ff000000
private def w466 : ℕ := 0xffcc0000ffcc0000
private def w467 : ℕ := 0xffccccccffcccccc
private def w468 : ℕ := 0xffccff0000000000
private def w469 : ℕ := 0xffccff00ffccff00
private def w470 : ℕ := 0xffccffcc00000000
private def w471 : ℕ := 0xffccffcccccccccc
private def w472 : ℕ := 0xffccffccff00ff00
private def w473 : ℕ := 0xffccffccffccffcc
private def w474 : ℕ := 0xffee0000ffee0000
private def w475 : ℕ := 0xffeeffee00000000
private def w476 : ℕ := 0xffeeffeeffeeffee
private def w477 : ℕ := 0xfff00000fff00000
private def w478 : ℕ := 0xfff0f0f0fff0f0f0
private def w479 : ℕ := 0xfff0ff00fff0ff00
private def w480 : ℕ := 0xfff0fff000000000
private def w481 : ℕ := 0xfff0fff0f0f0f0f0
private def w482 : ℕ := 0xfff0fff0ff00ff00
private def w483 : ℕ := 0xfff0fff0fff0fff0
private def w484 : ℕ := 0xfffa0000fffa0000
private def w485 : ℕ := 0xfffafffa00000000
private def w486 : ℕ := 0xfffafffafffafffa
private def w487 : ℕ := 0xfffc0000fffc0000
private def w488 : ℕ := 0xfffcfffc00000000
private def w489 : ℕ := 0xfffcfffcfffcfffc
private def w490 : ℕ := 0xffff000000000000
private def w491 : ℕ := 0xffff00000000ffff
private def w492 : ℕ := 0xffff0000aaaa0000
private def w493 : ℕ := 0xffff0000c0c00000
private def w494 : ℕ := 0xffff0000cc000000
private def w495 : ℕ := 0xffff0000cccc0000
private def w496 : ℕ := 0xffff0000eeee0000
private def w497 : ℕ := 0xffff0000f0000000
private def w498 : ℕ := 0xffff0000f0f00000
private def w499 : ℕ := 0xffff0000fafa0000
private def w500 : ℕ := 0xffff0000fcfc0000
private def w501 : ℕ := 0xffff0000ff000000
private def w502 : ℕ := 0xffff0000ffaa0000
private def w503 : ℕ := 0xffff0000ffcc0000
private def w504 : ℕ := 0xffff0000fff00000
private def w505 : ℕ := 0xffff0000ffff00ff
private def w506 : ℕ := 0xffff0000ffff0f0f
private def w507 : ℕ := 0xffff0000ffff3333
private def w508 : ℕ := 0xffff0000ffffffff
private def w509 : ℕ := 0xffff0033ffff0033
private def w510 : ℕ := 0xffff0055ffff0055
private def w511 : ℕ := 0xffff00ffffff00ff
private def w512 : ℕ := 0xffff0303ffff0303
private def w513 : ℕ := 0xffff0505ffff0505
private def w514 : ℕ := 0xffff0f0fffff0f0f
private def w515 : ℕ := 0xffff1111ffff1111
private def w516 : ℕ := 0xffff2222ffff2222
private def w517 : ℕ := 0xffff3030ffff3030
private def w518 : ℕ := 0xffff3300ffff3300
private def w519 : ℕ := 0xffff3333ffff0000
private def w520 : ℕ := 0xffff3333ffff3333
private def w521 : ℕ := 0xffff5555ffff5555
private def w522 : ℕ := 0xffff8888ffff8888
private def w523 : ℕ := 0xffffa0a000000000
private def w524 : ℕ := 0xffffa0a0ffffa0a0
private def w525 : ℕ := 0xffffaa0000000000
private def w526 : ℕ := 0xffffaa00ffffaa00
private def w527 : ℕ := 0xffffaaaa00000000
private def w528 : ℕ := 0xffffaaaaaaaaaaaa
private def w529 : ℕ := 0xffffaaaaffff0000
private def w530 : ℕ := 0xffffaaaaffffaaaa
private def w531 : ℕ := 0xffffc0c0ffffc0c0
private def w532 : ℕ := 0xffffcc00ffffcc00
private def w533 : ℕ := 0xffffcccc00000000
private def w534 : ℕ := 0xffffcccccccccccc
private def w535 : ℕ := 0xffffccccffff0000
private def w536 : ℕ := 0xffffccccffffcccc
private def w537 : ℕ := 0xffffeeee00000000
private def w538 : ℕ := 0xffffeeeeffffeeee
private def w539 : ℕ := 0xfffff00000000000
private def w540 : ℕ := 0xfffff000fffff000
private def w541 : ℕ := 0xfffff0f000000000
private def w542 : ℕ := 0xfffff0f0f0f0f0f0
private def w543 : ℕ := 0xfffff0f0ffff0000
private def w544 : ℕ := 0xfffff0f0fffff0f0
private def w545 : ℕ := 0xfffffafa00000000
private def w546 : ℕ := 0xfffffafafffffafa
private def w547 : ℕ := 0xfffffcfc00000000
private def w548 : ℕ := 0xfffffcfcfffffcfc
private def w549 : ℕ := 0xffffff0000000000
private def w550 : ℕ := 0xffffff00ff00ff00
private def w551 : ℕ := 0xffffff00ffff0000
private def w552 : ℕ := 0xffffff00ffffff00
private def w553 : ℕ := 0xffffffaa00000000
private def w554 : ℕ := 0xffffffaaffffffaa
private def w555 : ℕ := 0xffffffcc00000000
private def w556 : ℕ := 0xffffffccffffffcc
private def w557 : ℕ := 0xfffffff000000000
private def w558 : ℕ := 0xfffffff0fffffff0
private def w559 : ℕ := 0xffffffff000000ff
private def w560 : ℕ := 0xffffffff00000f0f
private def w561 : ℕ := 0xffffffff00005555
private def w562 : ℕ := 0xffffffff0000ffff
private def w563 : ℕ := 0xffffffff00330033
private def w564 : ℕ := 0xffffffff00550055
private def w565 : ℕ := 0xffffffff00ff00ff
private def w566 : ℕ := 0xffffffff03030303
private def w567 : ℕ := 0xffffffff05050505
private def w568 : ℕ := 0xffffffff0f0f0f0f
private def w569 : ℕ := 0xffffffff11111111
private def w570 : ℕ := 0xffffffff33333333
private def w571 : ℕ := 0xffffffff44444444
private def w572 : ℕ := 0xffffffff50505050
private def w573 : ℕ := 0xffffffff55005500
private def w574 : ℕ := 0xffffffff55550000
private def w575 : ℕ := 0xffffffff55555555
private def w576 : ℕ := 0xffffffff88888888
private def w577 : ℕ := 0xffffffffa0a0a0a0
private def w578 : ℕ := 0xffffffffaa00aa00
private def w579 : ℕ := 0xffffffffaaaa0000
private def w580 : ℕ := 0xffffffffaaaaaaaa
private def w581 : ℕ := 0xffffffffc0c0c0c0
private def w582 : ℕ := 0xffffffffcc00cc00
private def w583 : ℕ := 0xffffffffcccc0000
private def w584 : ℕ := 0xffffffffcccccccc
private def w585 : ℕ := 0xffffffffeeeeeeee
private def w586 : ℕ := 0xfffffffff000f000
private def w587 : ℕ := 0xfffffffff0f00000
private def w588 : ℕ := 0xfffffffff0f0f0f0
private def w589 : ℕ := 0xfffffffffafafafa
private def w590 : ℕ := 0xfffffffffcfcfcfc
private def w591 : ℕ := 0xffffffffff000000
private def w592 : ℕ := 0xffffffffff00ff00
private def w593 : ℕ := 0xffffffffffaaffaa
private def w594 : ℕ := 0xffffffffffccffcc
private def w595 : ℕ := 0xfffffffffff0fff0
private def w596 : ℕ := 0xffffffffffff0000
private def w597 : ℕ := 0xffffffffffffaaaa
private def w598 : ℕ := 0xffffffffffffcccc
private def w599 : ℕ := 0xfffffffffffff0f0
private def w600 : ℕ := 0xffffffffffffff00

def deadLayer3Part0 : CatalogueTree :=
  (.node (packDead [w62,w163,w197,w246,w318])
    (.node (packDead [w103,w176,w197,w246,inputWord1])
    (.node (packDead [w103,w197,inputWord0,w234,w246])
    (.node (packDead [w160,w197,w246,w318]) .empty .empty) .empty)
    (.node (packDead [w126,w197,inputWord0,w234,w318]) .empty .empty))
    (.node (packDead [w119,w176,w197,w246,w318])
    (.node (packDead [w160,w163,w197,w246,w318]) .empty .empty)
    (.node (packDead [w160,w176,w197,w246,w318]) .empty .empty)))

def deadLayer3Part1 : CatalogueTree :=
  (.node (packDead [w143,w197,w234,w246,w318])
    (.node (packDead [w129,w197,inputWord0,w246,w318])
    (.node (packDead [w18,w160,inputWord0,w246,w318])
    (.node (packDead [w163,w176,w197,w246,w318]) .empty .empty) .empty)
    (.node (packDead [w160,w197,inputWord0,w246,w318]) .empty .empty))
    (.node (packDead [w163,w197,w234,w246,w318])
    (.node (packDead [w160,w197,w234,w246,w318]) .empty .empty)
    (.node (packDead [w176,w197,w234,w246,w318]) .empty .empty)))

def deadLayer3Part2 : CatalogueTree :=
  (.node (packDead [w147,w176,w246,inputWord1,w318])
    (.node (packDead [w39,w160,w197,inputWord1,w318])
    (.node (packDead [w197,inputWord0,w234,w246,w318])
    (.node (packDead [w147,inputWord0,w234,w246,w318]) .empty .empty) .empty)
    (.node (packDead [w126,w176,w197,inputWord1,w318]) .empty .empty))
    (.node (packDead [w160,w197,w246,inputWord1,w318])
    (.node (packDead [w153,w197,w246,inputWord1,w318]) .empty .empty)
    (.node (packDead [w176,w197,w246,inputWord1,w318]) .empty .empty)))

def deadLayer3Part3 : CatalogueTree :=
  (.node (packDead [w126,w163,w197,w318,inputWord3])
    (.node (packDead [w90,w160,w197,w246,inputWord3])
    (.node (packDead [w160,w197,w246,w318,inputWord2])
    (.node (packDead [w62,w160,w197,w246,inputWord2]) .empty .empty) .empty)
    (.node (packDead [w103,w163,w197,w246,inputWord3]) .empty .empty))
    (.node (packDead [w158,w197,w246,w318,inputWord3])
    (.node (packDead [w147,w163,w246,w318,inputWord3]) .empty .empty)
    (.node (packDead [w160,w197,w246,w318,inputWord3]) .empty .empty)))

def deadLayer3Part4 : CatalogueTree :=
  (.node (packDead [w103,w160,w197,inputWord1,inputWord4])
    (.node (packDead [w147,w160,w246,inputWord2,inputWord3])
    (.node (packDead [w126,w160,w197,inputWord2,inputWord3])
    (.node (packDead [w163,w197,w246,w318,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w160,w197,w246,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w160,w197,w246,w318,inputWord4])
    (.node (packDead [w119,w160,w197,w318,inputWord4]) .empty .empty)
    (.node (packDead [w147,w160,inputWord1,w318,inputWord4]) .empty .empty)))

def deadLayer3Part5 : CatalogueTree :=
  (.node (packDead [w143,w160,w246,w318,inputWord5])
    (.node (packDead [w103,w160,inputWord0,w246,inputWord5])
    (.node (packDead [w160,w179,w234,inputWord2,inputWord4])
    (.node (packDead [w160,w197,inputWord1,w318,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w126,w160,inputWord0,w318,inputWord5]) .empty .empty))
    (.node (packDead [w160,inputWord0,w246,w318,inputWord5])
    (.node (packDead [w160,w197,w246,w318,inputWord5]) .empty .empty)
    (.node (packDead [w160,w176,w236,inputWord2,inputWord5]) .empty .empty)))

def deadLayer3Part6 : CatalogueTree :=
  (.node (packDead [w160,w163,w281,inputWord4,inputWord5]) .empty .empty)

def deadLayer4Part0 : CatalogueTree :=
  (.node (packDead [w62,w163,w197,w246,inputWord2])
    (.node (packDead [w39,w176,w197,inputWord1,w318])
    (.node (packDead [w197,inputWord0,w234,w246,w318])
    (.node (packDead [w18,inputWord0,w234,w246,w318]) .empty .empty) .empty)
    (.node (packDead [w176,w197,w246,inputWord1,w318]) .empty .empty))
    (.node (packDead [w18,w194,inputWord1,inputWord2,w420])
    (.node (packDead [w176,w197,w234,w246,inputWord2]) .empty .empty)
    (.node (packDead [w192,w194,inputWord1,inputWord2,w420]) .empty .empty)))

def deadLayer4Part1 : CatalogueTree :=
  (.node (packDead [inputWord0,w245,w262,inputWord2,w428])
    (.node (packDead [w186,w197,inputWord1,inputWord2,w422])
    (.node (packDead [w18,w186,inputWord1,inputWord2,w422])
    (.node (packDead [w194,w197,inputWord1,inputWord2,w420]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,w262,inputWord2,w428]) .empty .empty))
    (.node (packDead [w39,inputWord0,w257,inputWord2,w431])
    (.node (packDead [inputWord0,w246,w262,inputWord2,w428]) .empty .empty)
    (.node (packDead [inputWord0,w246,w257,inputWord2,w431]) .empty .empty)))

def deadLayer4Part2 : CatalogueTree :=
  (.node (packDead [w185,inputWord0,inputWord1,w338,inputWord3])
    (.node (packDead [w22,inputWord0,inputWord1,w335,inputWord3])
    (.node (packDead [w163,w197,w246,w318,inputWord3])
    (.node (packDead [w90,w163,w197,w246,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w189,inputWord0,inputWord1,w335,inputWord3]) .empty .empty))
    (.node (packDead [inputWord0,w244,inputWord1,w347,inputWord3])
    (.node (packDead [w41,inputWord0,inputWord1,w347,inputWord3]) .empty .empty)
    (.node (packDead [inputWord0,w243,inputWord1,w351,inputWord3]) .empty .empty)))

def deadLayer4Part3 : CatalogueTree :=
  (.node (packDead [w160,w197,w246,inputWord2,inputWord3])
    (.node (packDead [w147,w163,w246,inputWord2,inputWord3])
    (.node (packDead [w126,w163,w197,inputWord2,inputWord3])
    (.node (packDead [w44,inputWord0,inputWord1,w358,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w158,w197,w246,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w188,w197,w246,inputWord2,inputWord3])
    (.node (packDead [w163,w197,w246,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w186,w197,w250,inputWord2,inputWord3]) .empty .empty)))

def deadLayer4Part4 : CatalogueTree :=
  (.node (packDead [w163,w197,w305,inputWord2,inputWord3])
    (.node (packDead [w43,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w197,w246,w259,inputWord2,inputWord3])
    (.node (packDead [w200,w246,w257,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w163,w197,w304,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w163,w246,w309,inputWord2,inputWord3])
    (.node (packDead [w163,w246,w306,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w163,w305,w309,inputWord2,inputWord3]) .empty .empty)))

def deadLayer4Part5 : CatalogueTree :=
  (.node (packDead [inputWord0,w224,inputWord1,w409,inputWord3])
    (.node (packDead [inputWord0,inputWord1,w335,w393,inputWord3])
    (.node (packDead [inputWord0,inputWord1,w347,w389,inputWord3])
    (.node (packDead [w167,inputWord0,inputWord1,w389,inputWord3]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w347,w406,inputWord3]) .empty .empty))
    (.node (packDead [w176,w197,inputWord1,inputWord2,w453])
    (.node (packDead [inputWord0,inputWord1,w335,w409,inputWord3]) .empty .empty)
    (.node (packDead [w18,w176,inputWord1,inputWord2,w454]) .empty .empty)))

def deadLayer4Part6 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,w246,inputWord2,w470])
    (.node (packDead [inputWord0,w234,w246,inputWord2,w468])
    (.node (packDead [w176,inputWord1,inputWord2,w454,w459])
    (.node (packDead [w176,w197,inputWord1,inputWord2,w454]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,w234,inputWord2,w470]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,w358,w490])
    (.node (packDead [inputWord0,w234,inputWord2,w466,w470]) .empty .empty)
    (.node (packDead [w91,inputWord0,inputWord1,inputWord3,w490]) .empty .empty)))

def deadLayer4Part7 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w354,inputWord3,w490])
    (.node (packDead [inputWord0,inputWord1,w343,inputWord3,w490])
    (.node (packDead [inputWord0,inputWord1,w338,inputWord3,w490])
    (.node (packDead [inputWord0,inputWord1,w317,inputWord3,w490]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w351,inputWord3,w490]) .empty .empty))
    (.node (packDead [w143,inputWord1,w358,inputWord3,w490])
    (.node (packDead [w119,inputWord0,w358,inputWord3,w490]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w358,inputWord3,w490]) .empty .empty)))

def deadLayer4Part8 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w315,inputWord3,w497])
    (.node (packDead [inputWord0,w257,inputWord2,w431,w495])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,w493])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w491]) .empty .empty) .empty)
    (.node (packDead [w200,w257,inputWord2,inputWord3,w495]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,w347,w498])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,w497]) .empty .empty)
    (.node (packDead [w95,inputWord0,inputWord1,inputWord3,w498]) .empty .empty)))

def deadLayer4Part9 : CatalogueTree :=
  (.node (packDead [w203,inputWord1,inputWord2,w428,w501])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,w498])
    (.node (packDead [w143,inputWord1,w347,inputWord3,w498])
    (.node (packDead [w119,inputWord0,w347,inputWord3,w498]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w262,inputWord2,w428,w501]) .empty .empty))
    (.node (packDead [w119,w176,w197,w318,inputWord4])
    (.node (packDead [w103,w176,w197,inputWord1,inputWord4]) .empty .empty)
    (.node (packDead [w163,w197,w234,w318,inputWord4]) .empty .empty)))

def deadLayer4Part10 : CatalogueTree :=
  (.node (packDead [w183,w197,inputWord1,w318,inputWord4])
    (.node (packDead [w160,w197,inputWord1,w318,inputWord4])
    (.node (packDead [w153,w197,inputWord1,w318,inputWord4])
    (.node (packDead [w147,w176,inputWord1,w318,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w176,w197,inputWord1,w318,inputWord4]) .empty .empty))
    (.node (packDead [w176,w197,inputWord1,w328,inputWord4])
    (.node (packDead [w176,w197,inputWord1,w327,inputWord4]) .empty .empty)
    (.node (packDead [w18,w182,w234,inputWord2,inputWord4]) .empty .empty)))

def deadLayer4Part11 : CatalogueTree :=
  (.node (packDead [w176,w197,w239,inputWord2,inputWord4])
    (.node (packDead [w47,inputWord0,w234,inputWord2,inputWord4])
    (.node (packDead [w182,w197,w234,inputWord2,inputWord4])
    (.node (packDead [w179,w182,w234,inputWord2,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w179,inputWord0,w234,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w18,w176,w240,inputWord2,inputWord4])
    (.node (packDead [w175,inputWord0,w239,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w176,w197,w240,inputWord2,inputWord4]) .empty .empty)))

def deadLayer4Part12 : CatalogueTree :=
  (.node (packDead [w162,inputWord0,w296,inputWord2,inputWord4])
    (.node (packDead [w64,inputWord0,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w65,inputWord0,w262,inputWord2,inputWord4])
    (.node (packDead [w63,inputWord0,w257,inputWord2,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w163,w197,w296,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w18,w163,w297,inputWord2,inputWord4])
    (.node (packDead [inputWord0,w257,w296,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w163,w197,w297,inputWord2,inputWord4]) .empty .empty)))

def deadLayer4Part13 : CatalogueTree :=
  (.node (packDead [w168,inputWord1,w384,w395,inputWord4])
    (.node (packDead [w168,w197,inputWord1,w384,inputWord4])
    (.node (packDead [w163,w297,w309,inputWord2,inputWord4])
    (.node (packDead [inputWord0,w234,w302,inputWord2,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,w318,w386,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,w234,w318,w402,inputWord4])
    (.node (packDead [inputWord0,w257,inputWord2,w399,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord2,w402,inputWord4]) .empty .empty)))

def deadLayer4Part14 : CatalogueTree :=
  (.node (packDead [inputWord0,w262,w355,w428,inputWord4])
    (.node (packDead [inputWord0,w262,w318,w428,inputWord4])
    (.node (packDead [w90,inputWord0,w262,w428,inputWord4])
    (.node (packDead [inputWord0,w226,w400,w411,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w203,inputWord1,w318,w428,inputWord4]) .empty .empty))
    (.node (packDead [w120,inputWord0,inputWord2,w428,inputWord4])
    (.node (packDead [w203,inputWord1,w355,w428,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w239,inputWord2,w428,inputWord4]) .empty .empty)))

def deadLayer4Part15 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w429,inputWord4])
    (.node (packDead [w203,w262,inputWord2,w428,inputWord4])
    (.node (packDead [w143,w262,inputWord2,w428,inputWord4])
    (.node (packDead [inputWord0,w253,inputWord2,w428,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w262,inputWord2,w428,inputWord4]) .empty .empty))
    (.node (packDead [w90,inputWord0,w257,w431,inputWord4])
    (.node (packDead [w197,inputWord1,w318,w430,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w257,w316,w431,inputWord4]) .empty .empty)))

def deadLayer4Part16 : CatalogueTree :=
  (.node (packDead [w200,w257,inputWord2,w431,inputWord4])
    (.node (packDead [w122,inputWord0,inputWord2,w431,inputWord4])
    (.node (packDead [inputWord0,w257,w352,w431,inputWord4])
    (.node (packDead [inputWord0,w257,w318,w431,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w143,w257,inputWord2,w431,inputWord4]) .empty .empty))
    (.node (packDead [w18,w173,w226,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w257,inputWord2,w431,inputWord4]) .empty .empty)
    (.node (packDead [w171,w173,w226,inputWord3,inputWord4]) .empty .empty)))

def deadLayer4Part17 : CatalogueTree :=
  (.node (packDead [w163,w197,w285,inputWord3,inputWord4])
    (.node (packDead [w168,w197,w231,inputWord3,inputWord4])
    (.node (packDead [w18,w168,w231,inputWord3,inputWord4])
    (.node (packDead [w173,w197,w226,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w94,inputWord0,inputWord1,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w163,w197,w286,inputWord3,inputWord4])
    (.node (packDead [w18,w163,w286,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w163,w286,w309,inputWord3,inputWord4]) .empty .empty)))

def deadLayer4Part18 : CatalogueTree :=
  (.node (packDead [w146,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w121,inputWord0,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w200,w257,w352,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w348,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w258,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w168,w231,w395,inputWord3,inputWord4])
    (.node (packDead [w198,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w173,w226,w411,inputWord3,inputWord4]) .empty .empty)))

def deadLayer4Part19 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,inputWord2,w468,inputWord4])
    (.node (packDead [w176,inputWord1,w328,w459,inputWord4])
    (.node (packDead [w176,inputWord1,w318,w459,inputWord4])
    (.node (packDead [inputWord0,w234,inputWord2,w450,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w176,w240,inputWord2,w459,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,w234,w318,w470,inputWord4])
    (.node (packDead [w90,inputWord0,w234,w470,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w234,w332,w470,inputWord4]) .empty .empty)))

def deadLayer4Part20 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w523])
    (.node (packDead [w182,w234,inputWord2,w470,inputWord4])
    (.node (packDead [w143,w234,inputWord2,w470,inputWord4])
    (.node (packDead [w129,inputWord0,inputWord2,w470,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w234,inputWord2,w470,inputWord4]) .empty .empty))
    (.node (packDead [w186,w250,inputWord2,inputWord3,w527])
    (.node (packDead [w186,inputWord1,inputWord2,w422,w527]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w313,inputWord3,w539]) .empty .empty)))

def deadLayer4Part21 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,w335,inputWord3,w541])
    (.node (packDead [w99,inputWord0,inputWord1,inputWord3,w541])
    (.node (packDead [w62,inputWord0,inputWord1,w335,w541])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w539]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w335,inputWord3,w541]) .empty .empty))
    (.node (packDead [inputWord0,w254,inputWord2,w420,w549])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w541]) .empty .empty)
    (.node (packDead [w194,inputWord1,inputWord2,w420,w549]) .empty .empty)))

def deadLayer4Part22 : CatalogueTree :=
  (.node (packDead [w160,inputWord0,w246,w318,inputWord5])
    (.node (packDead [w163,w176,w246,w318,inputWord5])
    (.node (packDead [w126,inputWord0,w234,w318,inputWord5])
    (.node (packDead [w103,inputWord0,w234,w246,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w129,inputWord0,w246,w318,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w234,w246,w318,inputWord5])
    (.node (packDead [w143,w234,w246,w318,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w241,w246,w318,inputWord5]) .empty .empty)))

def deadLayer4Part23 : CatalogueTree :=
  (.node (packDead [w176,w236,w240,inputWord2,inputWord5])
    (.node (packDead [w39,w182,w234,inputWord2,inputWord5])
    (.node (packDead [inputWord0,w234,w246,w332,inputWord5])
    (.node (packDead [inputWord0,w234,w246,w329,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,w176,w240,inputWord2,inputWord5]) .empty .empty))
    (.node (packDead [w182,w234,w246,inputWord2,inputWord5])
    (.node (packDead [w178,w234,w246,inputWord2,inputWord5]) .empty .empty)
    (.node (packDead [w176,w240,w246,inputWord2,inputWord5]) .empty .empty)))

def deadLayer4Part24 : CatalogueTree :=
  (.node (packDead [w178,w232,inputWord1,inputWord2,inputWord5])
    (.node (packDead [w68,w194,inputWord1,inputWord2,inputWord5])
    (.node (packDead [w66,w186,inputWord1,inputWord2,inputWord5])
    (.node (packDead [w51,w176,inputWord1,inputWord2,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w67,inputWord0,inputWord1,inputWord2,inputWord5]) .empty .empty))
    (.node (packDead [w163,w246,w295,inputWord2,inputWord5])
    (.node (packDead [w176,w236,inputWord1,inputWord2,inputWord5]) .empty .empty)
    (.node (packDead [w161,inputWord1,w295,inputWord2,inputWord5]) .empty .empty)))

def deadLayer4Part25 : CatalogueTree :=
  (.node (packDead [w163,w297,w305,inputWord2,inputWord5])
    (.node (packDead [w163,w246,w297,inputWord2,inputWord5])
    (.node (packDead [w39,w163,w297,inputWord2,inputWord5])
    (.node (packDead [w186,inputWord1,w295,inputWord2,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,w298,inputWord2,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord1,w318,w385,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,w383,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w385,inputWord5]) .empty .empty)))

def deadLayer4Part26 : CatalogueTree :=
  (.node (packDead [w90,w194,inputWord1,w420,inputWord5])
    (.node (packDead [inputWord0,w234,w318,w401,inputWord5])
    (.node (packDead [inputWord0,w226,w246,w400,inputWord5])
    (.node (packDead [w168,inputWord1,w384,w390,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w226,w400,w407,inputWord5]) .empty .empty))
    (.node (packDead [w194,inputWord1,w318,w420,inputWord5])
    (.node (packDead [inputWord0,w254,w318,w420,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w254,w344,w420,inputWord5]) .empty .empty)))

def deadLayer4Part27 : CatalogueTree :=
  (.node (packDead [w178,inputWord1,inputWord2,w420,inputWord5])
    (.node (packDead [w194,w254,inputWord2,w420,inputWord5])
    (.node (packDead [w119,w194,inputWord2,w420,inputWord5])
    (.node (packDead [w194,inputWord1,w344,w420,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w148,inputWord1,inputWord2,w420,inputWord5]) .empty .empty))
    (.node (packDead [w194,inputWord1,inputWord2,w420,inputWord5])
    (.node (packDead [w193,inputWord1,inputWord2,w420,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w421,inputWord5]) .empty .empty)))

def deadLayer4Part28 : CatalogueTree :=
  (.node (packDead [w119,w186,inputWord2,w422,inputWord5])
    (.node (packDead [w186,inputWord1,w318,w422,inputWord5])
    (.node (packDead [w186,inputWord1,w314,w422,inputWord5])
    (.node (packDead [w90,w186,inputWord1,w422,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w186,inputWord1,w339,w422,inputWord5]) .empty .empty))
    (.node (packDead [w150,inputWord1,inputWord2,w422,inputWord5])
    (.node (packDead [w186,w250,inputWord2,w422,inputWord5]) .empty .empty)
    (.node (packDead [w186,inputWord1,inputWord2,w422,inputWord5]) .empty .empty)))

def deadLayer4Part29 : CatalogueTree :=
  (.node (packDead [w173,w226,w246,inputWord3,inputWord5])
    (.node (packDead [w39,w168,w231,inputWord3,inputWord5])
    (.node (packDead [w39,w173,w226,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,w318,w423,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w168,w229,w231,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w98,inputWord0,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w168,w231,w246,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w163,w246,w284,inputWord3,inputWord5]) .empty .empty)))

def deadLayer4Part30 : CatalogueTree :=
  (.node (packDead [w186,w250,w339,inputWord3,inputWord5])
    (.node (packDead [w163,w286,w305,inputWord3,inputWord5])
    (.node (packDead [w163,w246,w286,inputWord3,inputWord5])
    (.node (packDead [w39,w163,w286,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w336,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w248,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w125,inputWord0,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w149,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer4Part31 : CatalogueTree :=
  (.node (packDead [w176,inputWord1,inputWord2,w453,inputWord5])
    (.node (packDead [w173,w226,w407,inputWord3,inputWord5])
    (.node (packDead [w168,w231,w390,inputWord3,inputWord5])
    (.node (packDead [w187,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w449,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord1,w318,w454,inputWord5])
    (.node (packDead [w90,w176,inputWord1,w454,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord1,w328,w454,inputWord5]) .empty .empty)))

def deadLayer4Part32 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,w318,w466,inputWord5])
    (.node (packDead [w153,inputWord1,inputWord2,w454,inputWord5])
    (.node (packDead [w176,w240,inputWord2,w454,inputWord5])
    (.node (packDead [w119,w176,inputWord2,w454,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w454,inputWord5]) .empty .empty))
    (.node (packDead [w182,w234,inputWord2,w466,inputWord5])
    (.node (packDead [inputWord0,w234,w332,w466,inputWord5]) .empty .empty)
    (.node (packDead [w62,w173,w226,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part33 : CatalogueTree :=
  (.node (packDead [w62,w163,w286,inputWord4,inputWord5])
    (.node (packDead [w90,w176,w240,inputWord4,inputWord5])
    (.node (packDead [w90,w182,w234,inputWord4,inputWord5])
    (.node (packDead [w62,w168,w231,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w102,inputWord0,inputWord1,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,w281,w297,inputWord4,inputWord5])
    (.node (packDead [w90,w163,w297,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,w286,w297,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part34 : CatalogueTree :=
  (.node (packDead [w163,w297,w318,inputWord4,inputWord5])
    (.node (packDead [w182,w234,w318,inputWord4,inputWord5])
    (.node (packDead [w170,w234,w318,inputWord4,inputWord5])
    (.node (packDead [w176,w228,w318,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,w240,w318,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w176,w240,w328,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w321,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w182,w234,w332,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part35 : CatalogueTree :=
  (.node (packDead [w176,w228,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w129,w182,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w127,w176,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w107,w163,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w128,inputWord0,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w170,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w151,w234,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w178,w234,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part36 : CatalogueTree :=
  (.node (packDead [w176,w237,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w182,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w181,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w180,w234,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w235,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w176,w239,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w176,w238,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w153,w240,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part37 : CatalogueTree :=
  (.node (packDead [w163,w291,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w177,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w152,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w176,w240,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,w287,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,w296,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w163,w295,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w158,w297,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part38 : CatalogueTree :=
  (.node (packDead [w130,w168,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w173,w226,w400,inputWord4,inputWord5])
    (.node (packDead [w168,w231,w384,inputWord4,inputWord5])
    (.node (packDead [w163,w297,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w108,w163,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w131,inputWord0,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w132,w173,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w170,w223,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part39 : CatalogueTree :=
  (.node (packDead [inputWord0,w227,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w172,w226,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w170,w226,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w154,w226,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w173,w226,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w168,w228,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w165,w228,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w168,w230,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part40 : CatalogueTree :=
  (.node (packDead [w163,w281,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w155,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,w231,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w156,w231,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w169,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,w283,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w282,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,w284,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part41 : CatalogueTree :=
  (.node (packDead [w164,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w286,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w158,w286,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w285,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w157,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w18,w176,inputWord0,w246,inputWord1,w318])
    (.node (packDead [w39,w197,inputWord0,w234,inputWord1,w318]) .empty .empty)
    (.node (packDead [w62,w197,inputWord0,w246,inputWord1,w318]) .empty .empty)))

def deadLayer4Part42 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w234,w246,w318,inputWord2])
    (.node (packDead [w62,w197,inputWord0,w234,w246,inputWord2])
    (.node (packDead [w197,inputWord0,w234,w246,inputWord1,w318])
    (.node (packDead [w176,w197,inputWord0,w246,inputWord1,w318]) .empty .empty) .empty)
    (.node (packDead [w62,w176,w197,w246,inputWord1,inputWord2]) .empty .empty))
    (.node (packDead [w90,w197,inputWord0,w234,w246,inputWord3])
    (.node (packDead [w176,w197,w246,inputWord1,w318,inputWord2]) .empty .empty)
    (.node (packDead [w90,w176,w197,w246,inputWord1,inputWord3]) .empty .empty)))

def deadLayer4Part43 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w234,w246,w318,inputWord3])
    (.node (packDead [w119,w197,inputWord0,w246,w318,inputWord3])
    (.node (packDead [w18,w163,inputWord0,w246,w318,inputWord3])
    (.node (packDead [w103,w197,inputWord0,w246,inputWord1,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w163,w197,inputWord0,w246,w318,inputWord3]) .empty .empty))
    (.node (packDead [w126,w197,inputWord0,inputWord1,w318,inputWord3])
    (.node (packDead [w39,w163,w197,inputWord1,w318,inputWord3]) .empty .empty)
    (.node (packDead [w143,w197,w246,inputWord1,w318,inputWord3]) .empty .empty)))

def deadLayer4Part44 : CatalogueTree :=
  (.node (packDead [w126,w197,inputWord0,w234,inputWord2,inputWord3])
    (.node (packDead [w147,inputWord0,w246,inputWord1,w318,inputWord3])
    (.node (packDead [w176,w197,w246,inputWord1,w318,inputWord3])
    (.node (packDead [w163,w197,w246,inputWord1,w318,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,w246,inputWord1,w318,inputWord3]) .empty .empty))
    (.node (packDead [w160,w163,w197,w246,inputWord2,inputWord3])
    (.node (packDead [w62,w163,w197,w246,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w119,w176,w197,w246,inputWord2,inputWord3]) .empty .empty)))

def deadLayer4Part45 : CatalogueTree :=
  (.node (packDead [w160,w197,inputWord0,w246,inputWord2,inputWord3])
    (.node (packDead [w18,w160,inputWord0,w246,inputWord2,inputWord3])
    (.node (packDead [w163,w176,w197,w246,inputWord2,inputWord3])
    (.node (packDead [w160,w176,w197,w246,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w129,w197,inputWord0,w246,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w160,w197,w234,w246,inputWord2,inputWord3])
    (.node (packDead [w143,w197,w234,w246,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w163,w197,w234,w246,inputWord2,inputWord3]) .empty .empty)))

def deadLayer4Part46 : CatalogueTree :=
  (.node (packDead [w126,w176,w197,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w197,inputWord0,w234,w246,inputWord2,inputWord3])
    (.node (packDead [w147,inputWord0,w234,w246,inputWord2,inputWord3])
    (.node (packDead [w176,w197,w234,w246,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w39,w160,w197,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w153,w197,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w147,w176,w246,inputWord1,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w160,w197,w246,inputWord1,inputWord2,inputWord3]) .empty .empty)))

def deadLayer4Part47 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w234,w246,w318,inputWord4])
    (.node (packDead [w103,w197,inputWord0,w234,inputWord1,inputWord4])
    (.node (packDead [w163,w197,w246,w318,inputWord2,inputWord3])
    (.node (packDead [w176,w197,w246,inputWord1,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w119,w197,inputWord0,w234,w318,inputWord4]) .empty .empty))
    (.node (packDead [w160,w163,w197,inputWord1,w318,inputWord4])
    (.node (packDead [w62,w163,w197,inputWord1,w318,inputWord4]) .empty .empty)
    (.node (packDead [w119,w176,w197,inputWord1,w318,inputWord4]) .empty .empty)))

def deadLayer4Part48 : CatalogueTree :=
  (.node (packDead [w160,w197,inputWord0,inputWord1,w318,inputWord4])
    (.node (packDead [w18,w160,inputWord0,inputWord1,w318,inputWord4])
    (.node (packDead [w163,w176,w197,inputWord1,w318,inputWord4])
    (.node (packDead [w160,w176,w197,inputWord1,w318,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w129,w197,inputWord0,inputWord1,w318,inputWord4]) .empty .empty))
    (.node (packDead [w160,w197,w234,inputWord1,w318,inputWord4])
    (.node (packDead [w143,w197,w234,inputWord1,w318,inputWord4]) .empty .empty)
    (.node (packDead [w163,w197,w234,inputWord1,w318,inputWord4]) .empty .empty)))

def deadLayer4Part49 : CatalogueTree :=
  (.node (packDead [w18,w163,w176,w234,inputWord2,inputWord4])
    (.node (packDead [w197,inputWord0,w234,inputWord1,w318,inputWord4])
    (.node (packDead [w147,inputWord0,w234,inputWord1,w318,inputWord4])
    (.node (packDead [w176,w197,w234,inputWord1,w318,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w176,w197,w246,inputWord1,w318,inputWord4]) .empty .empty))
    (.node (packDead [w62,w160,w197,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w163,w176,w197,w234,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w160,w197,inputWord1,w318,inputWord2,inputWord4]) .empty .empty)))

def deadLayer4Part50 : CatalogueTree :=
  (.node (packDead [w147,w163,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w119,w163,w197,w318,inputWord3,inputWord4])
    (.node (packDead [w103,w163,w197,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w90,w160,w197,inputWord1,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w163,w197,w246,w318,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w160,w197,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w158,w197,inputWord1,w318,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w163,w197,inputWord1,w318,inputWord3,inputWord4]) .empty .empty)))

def deadLayer4Part51 : CatalogueTree :=
  (.node (packDead [w160,inputWord0,w234,inputWord2,w470,inputWord4])
    (.node (packDead [w147,w160,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w160,w197,w246,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w119,w160,w197,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w160,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w103,w176,inputWord0,w246,inputWord1,inputWord5])
    (.node (packDead [w160,w197,w234,inputWord2,w473,inputWord4]) .empty .empty)
    (.node (packDead [w62,w163,inputWord0,w246,w318,inputWord5]) .empty .empty)))

def deadLayer4Part52 : CatalogueTree :=
  (.node (packDead [w143,inputWord0,w234,w246,w318,inputWord5])
    (.node (packDead [w160,w176,inputWord0,w246,w318,inputWord5])
    (.node (packDead [w119,w176,inputWord0,w246,w318,inputWord5])
    (.node (packDead [w160,w163,inputWord0,w246,w318,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,w176,inputWord0,w246,w318,inputWord5]) .empty .empty))
    (.node (packDead [w163,inputWord0,w234,w246,w318,inputWord5])
    (.node (packDead [w160,inputWord0,w234,w246,w318,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord0,w234,w246,w318,inputWord5]) .empty .empty)))

def deadLayer4Part53 : CatalogueTree :=
  (.node (packDead [w176,w197,w246,inputWord1,w318,inputWord5])
    (.node (packDead [w126,w176,inputWord0,inputWord1,w318,inputWord5])
    (.node (packDead [w39,w160,inputWord0,inputWord1,w318,inputWord5])
    (.node (packDead [w197,inputWord0,w234,w246,w318,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,w176,w246,inputWord1,w318,inputWord5]) .empty .empty))
    (.node (packDead [w160,inputWord0,w246,inputWord1,w318,inputWord5])
    (.node (packDead [w153,inputWord0,w246,inputWord1,w318,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord0,w246,inputWord1,w318,inputWord5]) .empty .empty)))

def deadLayer4Part54 : CatalogueTree :=
  (.node (packDead [w90,w160,inputWord0,w246,inputWord3,inputWord5])
    (.node (packDead [w163,w176,w234,w246,inputWord2,inputWord5])
    (.node (packDead [w62,w160,inputWord0,w246,inputWord2,inputWord5])
    (.node (packDead [w39,w163,w176,w234,inputWord2,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w160,inputWord0,w246,w318,inputWord2,inputWord5]) .empty .empty))
    (.node (packDead [w126,w163,inputWord0,w318,inputWord3,inputWord5])
    (.node (packDead [w103,w163,inputWord0,w246,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w143,w163,w246,w318,inputWord3,inputWord5]) .empty .empty)))

def deadLayer4Part55 : CatalogueTree :=
  (.node (packDead [w126,w160,inputWord0,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w160,inputWord0,w246,w318,inputWord3,inputWord5])
    (.node (packDead [w158,inputWord0,w246,w318,inputWord3,inputWord5])
    (.node (packDead [w163,w197,w246,w318,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,inputWord0,w246,w318,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w160,w197,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w143,w160,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w160,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer4Part56 : CatalogueTree :=
  (.node (packDead [w119,w160,inputWord0,w318,inputWord4,inputWord5])
    (.node (packDead [w90,w163,w176,w234,inputWord4,inputWord5])
    (.node (packDead [w160,w176,w246,inputWord2,w462,inputWord5])
    (.node (packDead [w160,w176,inputWord1,inputWord2,w454,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w103,w160,inputWord0,inputWord1,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w160,inputWord0,w246,w318,inputWord4,inputWord5])
    (.node (packDead [w163,w176,w234,w318,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,w160,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part57 : CatalogueTree :=
  (.node (packDead [w153,w163,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w160,w163,w312,w318,inputWord4,inputWord5])
    (.node (packDead [w160,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w160,w197,inputWord1,w318,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w129,w163,w176,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,w176,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w158,w176,w234,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w160,w182,w234,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer4Part58 : CatalogueTree :=
  (.node (packDead [w160,w163,w297,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w160,w176,w240,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w160,w163,w286,inputWord3,inputWord4,inputWord5]) .empty .empty))

def deadLayer5Part0 : CatalogueTree :=
  (.node (packDead [inputWord0,w262,inputWord2,w428,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,w498])
    (.node (packDead [inputWord0,inputWord1,w358,inputWord3,w490])
    (.node (packDead [w163,w197,w246,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w176,w197,inputWord1,w318,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,w234,inputWord2,w470,inputWord4])
    (.node (packDead [inputWord0,w257,inputWord2,w431,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w541]) .empty .empty)))

def deadLayer5Part1 : CatalogueTree :=
  (.node (packDead [w182,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,w422,inputWord5])
    (.node (packDead [w194,inputWord1,inputWord2,w420,inputWord5])
    (.node (packDead [inputWord0,w234,w246,w318,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w454,inputWord5]) .empty .empty))
    (.node (packDead [w163,w297,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w176,w240,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w173,w226,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part2 : CatalogueTree :=
  (.node (packDead [w18,w62,inputWord0,w246,inputWord1,inputWord2])
    (.node (packDead [w18,w39,w62,inputWord0,inputWord1,inputWord2])
    (.node (packDead [w163,w286,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,w231,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,w62,w197,inputWord0,inputWord1,inputWord2]) .empty .empty))
    (.node (packDead [w18,w39,w90,inputWord0,inputWord1,inputWord3])
    (.node (packDead [w62,w197,inputWord0,w246,inputWord1,inputWord2]) .empty .empty)
    (.node (packDead [w39,w90,w197,inputWord0,inputWord1,inputWord3]) .empty .empty)))

def deadLayer5Part3 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,w246,inputWord1,w318,inputWord3])
    (.node (packDead [w18,w39,inputWord0,inputWord1,w318,inputWord3])
    (.node (packDead [w90,w197,inputWord0,w246,inputWord1,inputWord3])
    (.node (packDead [w18,w90,inputWord0,w246,inputWord1,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w39,w197,inputWord0,inputWord1,w318,inputWord3]) .empty .empty))
    (.node (packDead [w18,w39,w119,inputWord0,inputWord2,inputWord3])
    (.node (packDead [w197,inputWord0,w246,inputWord1,w318,inputWord3]) .empty .empty)
    (.node (packDead [w39,w119,w197,inputWord0,inputWord2,inputWord3]) .empty .empty)))

def deadLayer5Part4 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,w234,w246,inputWord2,inputWord3])
    (.node (packDead [w119,w197,inputWord0,w246,inputWord2,inputWord3])
    (.node (packDead [w18,w163,inputWord0,w246,inputWord2,inputWord3])
    (.node (packDead [w18,w119,inputWord0,w246,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w163,w197,inputWord0,w246,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w18,w39,w143,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w197,inputWord0,w234,w246,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w39,w143,w197,inputWord1,inputWord2,inputWord3]) .empty .empty)))

def deadLayer5Part5 : CatalogueTree :=
  (.node (packDead [w18,w39,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w18,w27,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w39,w176,w197,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w39,w163,w197,inputWord1,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w5,w39,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w39,w147,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w18,w126,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w27,w197,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty)))

def deadLayer5Part6 : CatalogueTree :=
  (.node (packDead [w143,w197,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w39,inputWord0,w213,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w126,w197,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w39,w197,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w18,w143,w246,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w176,w197,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w163,w197,w246,inputWord1,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w5,inputWord0,w246,inputWord1,inputWord2,inputWord3]) .empty .empty)))

def deadLayer5Part7 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,w304,inputWord2,inputWord3])
    (.node (packDead [w197,inputWord0,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w147,inputWord0,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w18,inputWord0,w246,inputWord1,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,w247,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,w305,inputWord2,inputWord3])
    (.node (packDead [w18,inputWord0,inputWord1,w305,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,w306,inputWord2,inputWord3]) .empty .empty)))

def deadLayer5Part8 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w390,inputWord3])
    (.node (packDead [inputWord0,inputWord1,w305,w309,inputWord2,inputWord3])
    (.node (packDead [inputWord0,w246,inputWord1,w309,inputWord2,inputWord3])
    (.node (packDead [w39,inputWord0,inputWord1,w309,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w389,inputWord3]) .empty .empty))
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w395,inputWord3])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w390,inputWord3]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w395,inputWord3]) .empty .empty)))

def deadLayer5Part9 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w411,inputWord3])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w407,inputWord3])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w407,inputWord3])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w390,w395,inputWord3]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w409,inputWord3]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w407,w411,inputWord3])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w411,inputWord3]) .empty .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w453]) .empty .empty)))

def deadLayer5Part10 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w454,w459])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w459])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w454])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w454]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w459]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w466])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w466]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w468]) .empty .empty)))

def deadLayer5Part11 : CatalogueTree :=
  (.node (packDead [w0,inputWord0,inputWord1,inputWord2,inputWord3,w490])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w466,w470])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w470])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w470]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w335,w347,inputWord3,w490]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w436,inputWord3,w490])
    (.node (packDead [inputWord0,inputWord1,w358,inputWord2,inputWord3,w490]) .empty .empty)
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w495]) .empty .empty)))

def deadLayer5Part12 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w501])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w498])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w498])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w495]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w347,inputWord2,inputWord3,w498]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord3,w501])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w501]) .empty .empty)
    (.node (packDead [w18,w62,w90,inputWord0,inputWord1,inputWord4]) .empty .empty)))

def deadLayer5Part13 : CatalogueTree :=
  (.node (packDead [w176,w197,inputWord0,inputWord1,w318,inputWord4])
    (.node (packDead [w18,w176,inputWord0,inputWord1,w318,inputWord4])
    (.node (packDead [w18,w62,inputWord0,inputWord1,w318,inputWord4])
    (.node (packDead [w62,w90,w197,inputWord0,inputWord1,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w62,w197,inputWord0,inputWord1,w318,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,w234,inputWord1,w318,inputWord4])
    (.node (packDead [w18,inputWord0,w234,inputWord1,w318,inputWord4]) .empty .empty)
    (.node (packDead [w18,w62,w119,inputWord0,inputWord2,inputWord4]) .empty .empty)))

def deadLayer5Part14 : CatalogueTree :=
  (.node (packDead [w62,w176,w197,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w62,w143,w197,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w18,w62,w143,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w62,w119,w197,inputWord0,inputWord2,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w62,w163,w197,inputWord1,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w18,w62,inputWord0,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w5,w62,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w62,w147,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty)))

def deadLayer5Part15 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,w296,inputWord2,inputWord4])
    (.node (packDead [w62,w197,w217,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w62,inputWord0,w216,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w62,w197,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w176,w197,w234,inputWord1,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,w297,inputWord2,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w297,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w309,inputWord2,inputWord4]) .empty .empty)))

def deadLayer5Part16 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w384,inputWord4])
    (.node (packDead [w18,w62,inputWord0,inputWord1,w375,inputWord4])
    (.node (packDead [w176,w197,inputWord1,w318,inputWord2,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w297,w309,inputWord2,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w62,w197,inputWord0,inputWord1,w375,inputWord4]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w395,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w384,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w384,w395,inputWord4]) .empty .empty)))

def deadLayer5Part17 : CatalogueTree :=
  (.node (packDead [w176,w197,inputWord1,inputWord2,w420,inputWord4])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w411,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w400,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w400,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w400,w411,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w422,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w422,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w234,w257,inputWord2,w428,inputWord4]) .empty .empty)))

def deadLayer5Part18 : CatalogueTree :=
  (.node (packDead [inputWord0,w257,inputWord1,inputWord2,w431,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w431,inputWord4])
    (.node (packDead [inputWord0,w262,inputWord1,inputWord2,w428,inputWord4])
    (.node (packDead [w1,inputWord0,inputWord1,inputWord2,w428,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w431,inputWord4]) .empty .empty))
    (.node (packDead [w90,w119,w197,inputWord0,inputWord3,inputWord4])
    (.node (packDead [w18,w90,w119,inputWord0,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,w90,w143,inputWord1,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part19 : CatalogueTree :=
  (.node (packDead [w5,w90,inputWord0,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w90,w176,w197,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w90,w163,w197,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w90,w143,w197,inputWord1,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,w80,inputWord0,inputWord1,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,w103,inputWord0,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w18,w90,inputWord0,inputWord1,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w90,w147,inputWord0,inputWord1,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part20 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,w285,inputWord3,inputWord4])
    (.node (packDead [w103,w197,inputWord0,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w90,w197,inputWord0,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w80,w197,inputWord0,inputWord1,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,w219,inputWord1,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,w286,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w286,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,w309,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part21 : CatalogueTree :=
  (.node (packDead [w143,w197,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w119,w197,inputWord0,w318,inputWord3,inputWord4])
    (.node (packDead [w18,w119,inputWord0,w318,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w286,w309,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,w143,inputWord1,w318,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w176,w197,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w163,w197,inputWord1,w318,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w5,inputWord0,inputWord1,w318,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part22 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,w319,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w147,inputWord0,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w318,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w309,w318,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,inputWord0,inputWord1,w328,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w327,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w197,inputWord0,inputWord1,w328,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part23 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,w339,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w338,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w332,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w332,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,inputWord1,w339,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,w344,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w344,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w2,inputWord0,inputWord1,w347,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part24 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,w355,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w352,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w352,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w260,inputWord1,w347,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w257,inputWord1,w352,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,inputWord0,inputWord1,w358,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w355,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w197,inputWord0,inputWord1,w358,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part25 : CatalogueTree :=
  (.node (packDead [w5,w119,inputWord0,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w119,w163,w197,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w119,w143,w197,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w119,w143,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w119,w176,w197,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w119,w147,inputWord0,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w119,inputWord0,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w119,w197,inputWord0,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part26 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w231,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,w226,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w119,w197,w222,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w119,inputWord0,w221,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,w231,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,w239,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,w234,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,inputWord0,w240,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part27 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,w254,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,w250,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,w246,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w240,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,w250,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w3,inputWord0,w257,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w254,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,inputWord0,w262,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part28 : CatalogueTree :=
  (.node (packDead [w143,w147,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w143,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w5,w143,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w262,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w5,w147,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,w173,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w147,w163,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w171,w173,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part29 : CatalogueTree :=
  (.node (packDead [w192,w194,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w179,w182,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w182,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w147,w176,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,w194,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w5,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w4,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w133,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part30 : CatalogueTree :=
  (.node (packDead [w160,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w153,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w143,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w136,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w158,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w173,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w176,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part31 : CatalogueTree :=
  (.node (packDead [w18,w200,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w188,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w183,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w182,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w194,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,w203,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,w200,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w197,w203,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part32 : CatalogueTree :=
  (.node (packDead [w12,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w9,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w7,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w5,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w10,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w15,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w13,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w16,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part33 : CatalogueTree :=
  (.node (packDead [w25,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w20,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w17,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w22,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w50,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w47,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w70,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part34 : CatalogueTree :=
  (.node (packDead [w179,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w147,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w105,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w74,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w171,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w192,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w189,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part35 : CatalogueTree :=
  (.node (packDead [inputWord0,w219,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w216,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w213,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w5,w211,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,w217,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w197,w222,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w221,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w200,w257,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part36 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w299,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w289,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w6,inputWord0,w269,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,w259,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w293,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w306,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w302,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w119,inputWord0,w309,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part37 : CatalogueTree :=
  (.node (packDead [w163,w197,w311,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w309,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,inputWord1,w309,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w143,inputWord1,w309,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord1,w310,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,w257,w311,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w162,inputWord0,w311,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,w163,w312,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part38 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,w375,inputWord3,inputWord4])
    (.node (packDead [w8,inputWord0,inputWord1,w365,inputWord3,inputWord4])
    (.node (packDead [w163,w309,w312,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,w312,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,inputWord1,w375,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w318,w386,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w381,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w386,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part39 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,inputWord2,w395,inputWord3,inputWord4])
    (.node (packDead [w90,inputWord0,inputWord1,w395,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w393,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w391,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w395,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w143,inputWord1,inputWord2,w395,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w231,inputWord2,w395,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w395,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part40 : CatalogueTree :=
  (.node (packDead [w168,w197,inputWord1,w398,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w347,w397,inputWord3,inputWord4])
    (.node (packDead [w167,inputWord0,inputWord1,w397,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord1,inputWord2,w396,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,w168,inputWord1,w398,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w318,w402,inputWord3,inputWord4])
    (.node (packDead [w168,inputWord1,w395,w398,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w402,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part41 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,inputWord2,w411,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w226,inputWord1,w411,inputWord3,inputWord4])
    (.node (packDead [w90,inputWord0,inputWord1,w411,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w409,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w411,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w173,inputWord1,inputWord2,w411,inputWord3,inputWord4])
    (.node (packDead [w143,inputWord1,inputWord2,w411,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w411,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part42 : CatalogueTree :=
  (.node (packDead [inputWord0,w226,w411,w414,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,w226,w414,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w347,w413,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w257,inputWord2,w412,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,w226,w414,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,w262,inputWord2,w428,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w417,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w203,inputWord1,inputWord2,w428,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part43 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w455,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w440,inputWord4])
    (.node (packDead [inputWord0,w257,inputWord2,w431,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord1,inputWord2,w430,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w450,inputWord4]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w459,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w457,inputWord4]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w459,inputWord4]) .empty .empty)))

def deadLayer5Part44 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w459,inputWord4])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w459,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w328,inputWord3,w459,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w459,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w240,inputWord2,inputWord3,w459,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w459,inputWord4])
    (.node (packDead [w176,inputWord1,inputWord2,inputWord3,w459,inputWord4]) .empty .empty)
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,w460,inputWord4]) .empty .empty)))

def deadLayer5Part45 : CatalogueTree :=
  (.node (packDead [w176,w197,inputWord1,inputWord2,w462,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,w461,inputWord4])
    (.node (packDead [w175,inputWord0,inputWord1,inputWord2,w461,inputWord4])
    (.node (packDead [w176,w197,inputWord1,inputWord2,w461,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,w176,inputWord1,inputWord2,w462,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w468,inputWord4])
    (.node (packDead [w176,inputWord1,inputWord2,w459,w462,inputWord4]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w470,inputWord4]) .empty .empty)))

def deadLayer5Part46 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w470,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w470,inputWord4])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w470,inputWord4])
    (.node (packDead [inputWord0,w234,inputWord1,inputWord2,w470,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w332,inputWord3,w470,inputWord4]) .empty .empty))
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w470,inputWord4])
    (.node (packDead [inputWord0,w234,inputWord2,inputWord3,w470,inputWord4]) .empty .empty)
    (.node (packDead [w182,inputWord1,inputWord2,inputWord3,w470,inputWord4]) .empty .empty)))

def deadLayer5Part47 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w234,inputWord2,w473,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,w472,inputWord4])
    (.node (packDead [inputWord0,w257,inputWord2,inputWord3,w471,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w470,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,w234,inputWord2,w473,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w475,inputWord4])
    (.node (packDead [inputWord0,w234,inputWord2,w470,w473,inputWord4]) .empty .empty)
    (.node (packDead [w18,inputWord0,inputWord1,w318,w483,inputWord4]) .empty .empty)))

def deadLayer5Part48 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w347,inputWord3,w498,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w488,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w485,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w318,w483,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w358,inputWord3,w490,inputWord4]) .empty .empty))
    (.node (packDead [w18,w119,inputWord0,inputWord2,inputWord3,w520])
    (.node (packDead [w14,inputWord0,inputWord1,inputWord2,inputWord3,w508]) .empty .empty)
    (.node (packDead [w119,w197,inputWord0,inputWord2,inputWord3,w520]) .empty .empty)))

def deadLayer5Part49 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w527])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w523])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w520])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w520]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w525]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w527])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w527]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w422,inputWord4,w527]) .empty .empty)))

def deadLayer5Part50 : CatalogueTree :=
  (.node (packDead [inputWord0,w250,inputWord2,inputWord3,inputWord4,w527])
    (.node (packDead [inputWord0,inputWord1,w339,inputWord3,inputWord4,w527])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w527])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w527]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w527]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w527])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w527]) .empty .empty)
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,w528]) .empty .empty)))

def deadLayer5Part51 : CatalogueTree :=
  (.node (packDead [w186,inputWord1,inputWord2,inputWord3,w527,w530])
    (.node (packDead [w18,w186,inputWord1,inputWord2,inputWord3,w530])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w529])
    (.node (packDead [w185,inputWord0,inputWord1,inputWord2,inputWord3,w529]) .empty .empty) .empty)
    (.node (packDead [w186,w197,inputWord1,inputWord2,inputWord3,w530]) .empty .empty))
    (.node (packDead [w197,inputWord0,w246,inputWord2,inputWord3,w536])
    (.node (packDead [w18,inputWord0,w246,inputWord2,inputWord3,w536]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w537]) .empty .empty)))

def deadLayer5Part52 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w335,inputWord2,inputWord3,w541])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w541])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w539])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w539]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w541]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w541])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w541]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w541]) .empty .empty)))

def deadLayer5Part53 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w542])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w541])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w541])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,inputWord4,w541]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w541]) .empty .empty))
    (.node (packDead [w18,inputWord0,inputWord1,w335,inputWord3,w544])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w543]) .empty .empty)
    (.node (packDead [w197,inputWord0,inputWord1,w335,inputWord3,w544]) .empty .empty)))

def deadLayer5Part54 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w549])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w547])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w545])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w541,w544]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w549]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w549])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,inputWord3,w549]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w549]) .empty .empty)))

def deadLayer5Part55 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w549])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w549])
    (.node (packDead [inputWord0,inputWord1,w344,inputWord3,inputWord4,w549])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w549]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w254,inputWord2,inputWord3,inputWord4,w549]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w549])
    (.node (packDead [w194,inputWord1,inputWord2,inputWord3,inputWord4,w549]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord4,w550]) .empty .empty)))

def deadLayer5Part56 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w553])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w420,w552])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w420,w552])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w551]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,w549,w552]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w557])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w555]) .empty .empty)
    (.node (packDead [w39,w62,w90,inputWord0,inputWord1,inputWord5]) .empty .empty)))

def deadLayer5Part57 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,w246,inputWord1,w318,inputWord5])
    (.node (packDead [w39,w176,inputWord0,inputWord1,w318,inputWord5])
    (.node (packDead [w39,w62,inputWord0,inputWord1,w318,inputWord5])
    (.node (packDead [w62,w90,inputWord0,w246,inputWord1,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,w234,inputWord1,w318,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w234,w246,inputWord1,w318,inputWord5])
    (.node (packDead [w176,inputWord0,w246,inputWord1,w318,inputWord5]) .empty .empty)
    (.node (packDead [w39,w62,w119,inputWord0,inputWord2,inputWord5]) .empty .empty)))

def deadLayer5Part58 : CatalogueTree :=
  (.node (packDead [w39,w62,w143,inputWord1,inputWord2,inputWord5])
    (.node (packDead [w62,inputWord0,w234,w246,inputWord2,inputWord5])
    (.node (packDead [w62,w163,inputWord0,w246,inputWord2,inputWord5])
    (.node (packDead [w62,w119,inputWord0,w246,inputWord2,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord0,w234,w246,inputWord2,inputWord5]) .empty .empty))
    (.node (packDead [w39,w62,inputWord0,inputWord1,inputWord2,inputWord5])
    (.node (packDead [w27,w62,inputWord0,inputWord1,inputWord2,inputWord5]) .empty .empty)
    (.node (packDead [w62,w126,inputWord0,inputWord1,inputWord2,inputWord5]) .empty .empty)))

def deadLayer5Part59 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,w295,inputWord2,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w274,inputWord2,inputWord5])
    (.node (packDead [w62,inputWord0,w246,inputWord1,inputWord2,inputWord5])
    (.node (packDead [w62,w143,w246,inputWord1,inputWord2,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,w246,w275,inputWord2,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,w297,inputWord2,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w297,inputWord2,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w305,inputWord2,inputWord5]) .empty .empty)))

def deadLayer5Part60 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w384,inputWord5])
    (.node (packDead [w39,w62,inputWord0,inputWord1,w375,inputWord5])
    (.node (packDead [inputWord0,w234,w246,w318,inputWord2,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w297,w305,inputWord2,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,w246,inputWord1,w375,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w390,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w384,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w384,w390,inputWord5]) .empty .empty)))

def deadLayer5Part61 : CatalogueTree :=
  (.node (packDead [w176,w186,inputWord1,inputWord2,w420,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w407,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w400,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w400,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w400,w407,inputWord5]) .empty .empty))
    (.node (packDead [w194,inputWord0,inputWord1,inputWord2,w420,inputWord5])
    (.node (packDead [w19,inputWord0,inputWord1,inputWord2,w420,inputWord5]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w422,inputWord5]) .empty .empty)))

def deadLayer5Part62 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w431,inputWord5])
    (.node (packDead [inputWord0,w234,w246,inputWord2,w428,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w422,inputWord5])
    (.node (packDead [w186,inputWord0,inputWord1,inputWord2,w422,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w431,inputWord5]) .empty .empty))
    (.node (packDead [w90,w119,inputWord0,w246,inputWord3,inputWord5])
    (.node (packDead [w39,w90,w119,inputWord0,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w90,w163,inputWord0,w246,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part63 : CatalogueTree :=
  (.node (packDead [w39,w90,inputWord0,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w39,w80,inputWord0,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w39,w90,w143,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w90,inputWord0,w234,w246,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w27,w90,inputWord0,inputWord1,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w90,w126,inputWord0,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w39,w103,inputWord0,inputWord1,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w90,w143,w246,inputWord1,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part64 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,w284,inputWord3,inputWord5])
    (.node (packDead [w103,inputWord0,w246,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w90,inputWord0,w246,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w80,inputWord0,w246,inputWord1,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,inputWord1,w277,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,w286,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w286,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,w305,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part65 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,w246,w318,inputWord3,inputWord5])
    (.node (packDead [w119,inputWord0,w246,w318,inputWord3,inputWord5])
    (.node (packDead [w39,w119,inputWord0,w318,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w286,w305,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,inputWord0,w246,w318,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w27,inputWord0,inputWord1,w318,inputWord3,inputWord5])
    (.node (packDead [w39,w143,inputWord1,w318,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,w318,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part66 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,w320,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w318,inputWord3,inputWord5])
    (.node (packDead [w143,w246,inputWord1,w318,inputWord3,inputWord5])
    (.node (packDead [w126,inputWord0,inputWord1,w318,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w305,w318,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,w328,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w328,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,w329,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part67 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,w339,inputWord3,inputWord5])
    (.node (packDead [w21,inputWord0,inputWord1,w335,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w332,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w332,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w190,inputWord0,inputWord1,w335,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,w339,inputWord3,inputWord5])
    (.node (packDead [w186,inputWord0,inputWord1,w339,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,w344,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part68 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,w355,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w352,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w351,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w344,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,w352,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w39,inputWord0,inputWord1,w358,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w355,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,w358,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part69 : CatalogueTree :=
  (.node (packDead [w119,w126,inputWord0,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w119,inputWord0,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w27,w119,inputWord0,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w119,w143,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w27,w126,inputWord0,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w39,inputWord0,w231,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w126,w163,inputWord0,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w229,w231,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part70 : CatalogueTree :=
  (.node (packDead [w143,w163,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w236,w240,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,w240,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w126,inputWord0,w234,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,w143,w246,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w163,w176,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w163,w168,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w163,w197,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part71 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w109,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w27,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w23,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w112,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w158,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w129,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w160,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part72 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w231,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w188,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w163,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,w234,w246,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w241,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w240,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,inputWord0,w250,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part73 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,w259,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,w254,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,w250,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w186,inputWord0,w250,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,w254,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w245,w262,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,w262,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,w262,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part74 : CatalogueTree :=
  (.node (packDead [w39,w182,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w126,w143,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w143,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w27,w143,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,w173,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w39,w194,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w24,w186,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,w200,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part75 : CatalogueTree :=
  (.node (packDead [w31,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w27,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w203,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w30,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w34,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w33,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w36,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part76 : CatalogueTree :=
  (.node (packDead [w41,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w38,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w37,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w40,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w48,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w42,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w51,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part77 : CatalogueTree :=
  (.node (packDead [w26,w214,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w106,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w75,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w71,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w126,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w236,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w229,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w244,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part78 : CatalogueTree :=
  (.node (packDead [w182,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w173,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w143,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w245,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w178,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w200,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w194,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w203,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part79 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,w275,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w27,inputWord0,w272,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w247,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w274,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w143,inputWord1,w279,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w277,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w279,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part80 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w298,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w288,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,w280,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w143,w246,w280,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w292,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w304,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w301,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w119,inputWord0,w305,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part81 : CatalogueTree :=
  (.node (packDead [w161,inputWord1,w307,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w305,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w143,inputWord1,w305,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w163,inputWord0,w305,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,w246,w307,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,w308,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w186,inputWord1,w307,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,w163,w312,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part82 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,w375,inputWord3,inputWord5])
    (.node (packDead [w29,inputWord0,inputWord1,w368,inputWord3,inputWord5])
    (.node (packDead [w163,w305,w312,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w163,w246,w312,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,w375,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w318,w385,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w380,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w385,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part83 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,inputWord2,w390,inputWord3,inputWord5])
    (.node (packDead [w168,inputWord0,inputWord1,w390,inputWord3,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w390,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w389,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w390,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w143,inputWord1,inputWord2,w390,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w231,inputWord2,w390,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w390,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part84 : CatalogueTree :=
  (.node (packDead [w168,inputWord1,w390,w398,inputWord3,inputWord5])
    (.node (packDead [w39,w168,inputWord1,w398,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w335,w394,inputWord3,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,w392,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w168,w246,inputWord1,w398,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w401,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w401,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w405,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part85 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,w407,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w407,inputWord3,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w407,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w406,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,w407,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w407,inputWord3,inputWord5])
    (.node (packDead [w173,inputWord1,inputWord2,w407,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord2,w408,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part86 : CatalogueTree :=
  (.node (packDead [inputWord0,w226,w407,w414,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,w226,w414,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w335,w410,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w224,inputWord1,w410,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w226,w246,w414,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w254,inputWord2,w420,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w416,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w194,inputWord1,inputWord2,w420,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part87 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w453,inputWord5])
    (.node (packDead [w32,inputWord0,inputWord1,inputWord2,w442,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord2,w423,inputWord3,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,w422,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w449,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord0,inputWord1,inputWord2,w454,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w454,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w454,inputWord5]) .empty .empty)))

def deadLayer5Part88 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w454,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w454,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w328,inputWord3,w454,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w454,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w240,inputWord2,inputWord3,w454,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w454,inputWord5])
    (.node (packDead [w176,inputWord1,inputWord2,inputWord3,w454,inputWord5]) .empty .empty)
    (.node (packDead [w186,inputWord1,inputWord2,inputWord3,w456,inputWord5]) .empty .empty)))

def deadLayer5Part89 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w464,inputWord5])
    (.node (packDead [w176,w246,inputWord1,inputWord2,w462,inputWord5])
    (.node (packDead [w39,w176,inputWord1,inputWord2,w462,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,w458,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w454,w462,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w466,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w465,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w466,inputWord5]) .empty .empty)))

def deadLayer5Part90 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w466,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w466,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w332,inputWord3,w466,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w466,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w234,inputWord2,inputWord3,w466,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w466,inputWord5])
    (.node (packDead [w182,inputWord1,inputWord2,inputWord3,w466,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,w467,inputWord5]) .empty .empty)))

def deadLayer5Part91 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,w246,inputWord2,w473,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,w469,inputWord5])
    (.node (packDead [inputWord0,w232,inputWord1,inputWord2,w469,inputWord5])
    (.node (packDead [inputWord0,w234,w246,inputWord2,w469,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,w234,inputWord2,w473,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w474,inputWord5])
    (.node (packDead [inputWord0,w234,inputWord2,w466,w473,inputWord5]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,w318,w483,inputWord5]) .empty .empty)))

def deadLayer5Part92 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w493,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w487,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w484,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w318,w483,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w358,inputWord3,w490,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w495,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w494,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w431,w495,inputWord5]) .empty .empty)))

def deadLayer5Part93 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w495,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w352,inputWord3,w495,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w495,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w495,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w495,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w495,inputWord5])
    (.node (packDead [w200,inputWord1,inputWord2,inputWord3,w495,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w496,inputWord5]) .empty .empty)))

def deadLayer5Part94 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w498,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w498,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w497,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w497,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w498,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w498,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,w498,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w498,inputWord5]) .empty .empty)))

def deadLayer5Part95 : CatalogueTree :=
  (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w501,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w500,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w499,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w498,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w501,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w355,inputWord3,w501,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w501,inputWord5]) .empty .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w501,inputWord5]) .empty .empty)))

def deadLayer5Part96 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w502,inputWord5])
    (.node (packDead [w203,inputWord1,inputWord2,inputWord3,w501,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w501,inputWord5])
    (.node (packDead [inputWord0,w262,inputWord2,inputWord3,w501,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w501,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w504,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w503,inputWord5]) .empty .empty)
    (.node (packDead [w62,w90,w119,inputWord0,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part97 : CatalogueTree :=
  (.node (packDead [w80,w103,inputWord0,inputWord1,inputWord4,inputWord5])
    (.node (packDead [w62,w90,inputWord0,inputWord1,inputWord4,inputWord5])
    (.node (packDead [w62,w80,inputWord0,inputWord1,inputWord4,inputWord5])
    (.node (packDead [w62,w90,w143,inputWord1,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,w103,inputWord0,inputWord1,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w103,inputWord0,w234,inputWord1,inputWord4,inputWord5])
    (.node (packDead [w103,w176,inputWord0,inputWord1,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w286,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part98 : CatalogueTree :=
  (.node (packDead [w119,w176,inputWord0,w318,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w286,w297,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w281,w297,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w297,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,w119,inputWord0,w318,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,inputWord0,w234,w318,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w234,w318,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,w246,w318,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part99 : CatalogueTree :=
  (.node (packDead [w176,w186,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w143,w176,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w62,w143,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,w257,w318,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,w176,inputWord1,w318,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w45,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w176,w197,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w52,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part100 : CatalogueTree :=
  (.node (packDead [w153,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w80,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w53,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w129,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w160,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w183,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part101 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,w328,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w241,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w143,w234,inputWord1,w318,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w297,w318,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,w332,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord0,inputWord1,w328,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord1,w332,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part102 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,w358,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w352,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w344,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w339,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w355,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,w119,inputWord0,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w119,w143,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,w231,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part103 : CatalogueTree :=
  (.node (packDead [w176,inputWord0,w240,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w182,inputWord0,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w46,inputWord0,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w163,w176,w234,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,w240,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,w254,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,w250,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,w262,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part104 : CatalogueTree :=
  (.node (packDead [w62,w194,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w49,w176,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w173,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w143,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,w182,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,w203,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w200,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w54,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part105 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w59,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w57,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w56,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w61,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w66,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w63,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part106 : CatalogueTree :=
  (.node (packDead [w176,w240,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w52,w217,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w107,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w76,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w182,w234,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w287,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w53,inputWord0,w275,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w291,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part107 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,w297,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w297,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w296,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w295,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,inputWord0,w297,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w297,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord1,w297,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord1,w300,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part108 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,w372,inputWord4,inputWord5])
    (.node (packDead [w163,w297,w312,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w163,w312,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,w303,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w371,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,w374,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w373,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,w119,inputWord0,w375,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part109 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w379,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w375,inputWord4,inputWord5])
    (.node (packDead [w55,inputWord0,inputWord1,w375,inputWord4,inputWord5])
    (.node (packDead [w62,w143,inputWord1,w375,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w375,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,w384,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w383,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w168,inputWord0,inputWord1,w384,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part110 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w384,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w231,inputWord2,w384,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,w384,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w384,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w384,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord1,inputWord2,w387,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord1,w318,w387,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w388,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part111 : CatalogueTree :=
  (.node (packDead [inputWord0,w226,inputWord1,w400,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w399,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord1,w384,w398,inputWord4,inputWord5])
    (.node (packDead [w62,w168,inputWord1,w398,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,inputWord1,w400,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord2,w400,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w400,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w400,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part112 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w318,w404,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,w318,w403,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w400,inputWord4,inputWord5])
    (.node (packDead [w173,inputWord1,inputWord2,w400,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w234,inputWord2,w403,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w226,w400,w414,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,w226,w414,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w415,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part113 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w339,w422,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w314,w422,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w422,inputWord4,inputWord5])
    (.node (packDead [w194,inputWord1,inputWord2,w420,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w422,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w250,inputWord2,w422,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,w422,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w422,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part114 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w426,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w423,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w422,inputWord4,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,w422,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w424,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w262,inputWord2,w428,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w427,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w430,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part115 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,inputWord2,w431,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w431,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w316,w431,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w431,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w352,w431,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,inputWord1,inputWord2,w431,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w257,inputWord2,w431,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w200,inputWord1,inputWord2,w431,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part116 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w437,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w434,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w432,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w431,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w435,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w90,w119,w143,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w438,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w80,w119,inputWord0,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part117 : CatalogueTree :=
  (.node (packDead [w173,inputWord0,w226,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w168,w226,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w103,w119,inputWord0,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w119,inputWord0,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w69,inputWord0,w226,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w168,inputWord0,w231,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,w231,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,w240,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part118 : CatalogueTree :=
  (.node (packDead [w90,w143,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,w262,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,w254,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,w250,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w80,w143,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w73,w168,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w103,w143,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w90,w173,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part119 : CatalogueTree :=
  (.node (packDead [w79,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w200,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w194,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w182,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,w203,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w81,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w80,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w82,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part120 : CatalogueTree :=
  (.node (packDead [w89,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w87,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w85,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w84,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w88,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w91,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w92,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part121 : CatalogueTree :=
  (.node (packDead [w101,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w97,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w96,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w93,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w100,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w108,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w103,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w77,w220,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part122 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w282,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w78,inputWord0,w278,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,w231,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w173,w226,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w281,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w284,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w283,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w285,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part123 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w286,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w286,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord0,w286,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w286,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,inputWord1,w286,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w226,w294,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord1,w290,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w90,w163,w312,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part124 : CatalogueTree :=
  (.node (packDead [w119,w143,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w316,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w314,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w286,w312,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w317,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w228,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w231,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part125 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w254,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w250,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w240,w318,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w262,w318,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w173,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w170,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w182,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part126 : CatalogueTree :=
  (.node (packDead [w163,w312,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w203,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w200,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w194,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w320,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w319,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,inputWord0,w322,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part127 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w325,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w323,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w323,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w322,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w324,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w327,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w326,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,inputWord0,w328,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part128 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w330,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w328,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w328,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w240,w328,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w329,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,w332,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w331,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,w332,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part129 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w338,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w333,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w332,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w182,inputWord1,w332,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w337,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w250,w339,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w339,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,w339,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part130 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,w344,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w342,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w341,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w339,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w343,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,inputWord1,w344,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w254,w344,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w194,inputWord1,w344,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part131 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w351,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w346,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w345,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w344,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w350,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,inputWord1,w352,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w352,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w200,inputWord1,w352,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part132 : CatalogueTree :=
  (.node (packDead [inputWord0,w262,w355,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w354,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w353,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w352,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w355,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w203,inputWord1,w355,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w355,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w355,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part133 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w358,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w358,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w357,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w356,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,w358,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w360,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w359,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w361,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part134 : CatalogueTree :=
  (.node (packDead [w119,w194,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w173,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w104,w163,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w143,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,w182,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,w203,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w200,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w111,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part135 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w116,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w115,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w113,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w118,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w123,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w120,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w124,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part136 : CatalogueTree :=
  (.node (packDead [inputWord0,w228,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w109,w222,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w130,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w127,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w173,w226,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,w231,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w230,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w168,w231,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part137 : CatalogueTree :=
  (.node (packDead [inputWord0,w239,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w237,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w182,w234,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w231,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w238,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w176,w240,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,w240,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w240,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part138 : CatalogueTree :=
  (.node (packDead [inputWord0,w252,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,w250,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w249,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w242,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w250,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,w254,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w253,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w194,w254,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part139 : CatalogueTree :=
  (.node (packDead [w143,w262,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w256,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w255,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w254,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w261,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w262,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w203,w262,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w263,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part140 : CatalogueTree :=
  (.node (packDead [w137,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w267,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w266,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w264,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w135,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w141,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w139,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w142,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part141 : CatalogueTree :=
  (.node (packDead [w151,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w145,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w144,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w148,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w170,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w154,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w172,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part142 : CatalogueTree :=
  (.node (packDead [w182,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w180,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w178,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w173,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w181,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w191,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w184,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w193,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part143 : CatalogueTree :=
  (.node (packDead [w200,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w196,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w195,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w194,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w199,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w203,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w202,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w204,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part144 : CatalogueTree :=
  (.node (packDead [w209,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w208,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w207,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w205,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w212,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w210,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w215,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part145 : CatalogueTree :=
  (.node (packDead [inputWord0,w273,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w270,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w268,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w218,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w271,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w133,w280,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w276,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,w286,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part146 : CatalogueTree :=
  (.node (packDead [w163,w303,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w297,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w294,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w290,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,w300,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,w311,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w307,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w158,w312,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part147 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w366,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w363,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w362,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w312,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w364,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w369,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w367,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w370,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part148 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,w375,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w373,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w372,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w371,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w374,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w375,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w375,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w376,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part149 : CatalogueTree :=
  (.node (packDead [w165,inputWord1,w387,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w226,w382,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w134,inputWord1,w378,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w110,inputWord0,w377,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w168,inputWord1,w382,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w168,inputWord1,w392,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord1,w387,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,w168,w398,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part150 : CatalogueTree :=
  (.node (packDead [inputWord0,w226,w403,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord1,w398,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w156,inputWord1,w398,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,w231,w398,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w223,w403,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w132,inputWord0,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w226,w412,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,w226,w414,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part151 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w443,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w439,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w226,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w173,w226,w414,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w441,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w80,inputWord0,inputWord1,w445,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w444,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w446,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part152 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w318,w448,inputWord4,inputWord5])
    (.node (packDead [w112,inputWord0,inputWord2,w447,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w447,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w318,w447,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,w318,w448,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w234,inputWord2,w451,inputWord4,inputWord5])
    (.node (packDead [w136,inputWord1,inputWord2,w448,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w451,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part153 : CatalogueTree :=
  (.node (packDead [w176,inputWord1,inputWord2,w461,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord1,inputWord2,w456,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord1,inputWord2,w454,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w452,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w458,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord1,w318,w462,inputWord4,inputWord5])
    (.node (packDead [w90,w176,inputWord1,w462,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord1,w328,w462,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part154 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w318,w463,inputWord4,inputWord5])
    (.node (packDead [w153,inputWord1,inputWord2,w462,inputWord4,inputWord5])
    (.node (packDead [w176,w240,inputWord2,w462,inputWord4,inputWord5])
    (.node (packDead [w119,w176,inputWord2,w462,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w462,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w234,inputWord2,w470,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,inputWord2,w469,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord2,w471,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part155 : CatalogueTree :=
  (.node (packDead [w129,inputWord0,inputWord2,w473,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,w318,w473,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,w234,w473,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,inputWord2,w472,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w234,w332,w473,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w182,w234,inputWord2,w473,inputWord4,inputWord5])
    (.node (packDead [w143,w234,inputWord2,w473,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord2,w473,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part156 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,w318,w483,inputWord4,inputWord5])
    (.node (packDead [w103,inputWord0,inputWord1,w483,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w482,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w479,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w318,w483,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w505,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w483,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w506,inputWord5]) .empty .empty)))

def deadLayer5Part157 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w512,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w510,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w509,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w507,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w58,inputWord0,inputWord1,inputWord2,w511,inputWord5]) .empty .empty))
    (.node (packDead [w83,inputWord0,inputWord1,inputWord3,w514,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w513,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w515,inputWord5]) .empty .empty)))

def deadLayer5Part158 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w518,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w517,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w516,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w516,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w517,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w519,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w518,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w519,inputWord5]) .empty .empty)))

def deadLayer5Part159 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,w318,inputWord3,w520,inputWord5])
    (.node (packDead [w90,w119,inputWord0,inputWord3,w520,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w520,inputWord5])
    (.node (packDead [w62,w119,inputWord0,inputWord2,w520,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w520,inputWord5]) .empty .empty))
    (.node (packDead [w119,w143,inputWord2,inputWord3,w520,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w520,inputWord5]) .empty .empty)
    (.node (packDead [w114,inputWord0,inputWord2,inputWord3,w520,inputWord5]) .empty .empty)))

def deadLayer5Part160 : CatalogueTree :=
  (.node (packDead [w138,inputWord1,inputWord2,inputWord3,w521,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w520,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,w520,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w520,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w520,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w524,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,w522,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,w526,inputWord5]) .empty .empty)))

def deadLayer5Part161 : CatalogueTree :=
  (.node (packDead [w186,inputWord1,w318,inputWord3,w530,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,w422,w530,inputWord5])
    (.node (packDead [w62,w186,inputWord1,inputWord2,w530,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,inputWord3,w526,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,w186,inputWord1,inputWord3,w530,inputWord5]) .empty .empty))
    (.node (packDead [w119,w186,inputWord2,inputWord3,w530,inputWord5])
    (.node (packDead [w186,inputWord1,w339,inputWord3,w530,inputWord5]) .empty .empty)
    (.node (packDead [w186,w250,inputWord2,inputWord3,w530,inputWord5]) .empty .empty)))

def deadLayer5Part162 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,w246,inputWord2,w536,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,w532,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,inputWord3,w530,inputWord5])
    (.node (packDead [w150,inputWord1,inputWord2,inputWord3,w530,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,w534,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,w318,inputWord3,w536,inputWord5])
    (.node (packDead [w90,inputWord0,w246,inputWord3,w536,inputWord5]) .empty .empty)
    (.node (packDead [w126,inputWord0,inputWord2,inputWord3,w536,inputWord5]) .empty .empty)))

def deadLayer5Part163 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w541,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w313,inputWord3,w540,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,w536,inputWord5])
    (.node (packDead [w143,w246,inputWord2,inputWord3,w536,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w540,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w543,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w542,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w335,w544,inputWord5]) .empty .empty)))

def deadLayer5Part164 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w420,w550,inputWord5])
    (.node (packDead [w143,inputWord1,w335,inputWord3,w544,inputWord5])
    (.node (packDead [w119,inputWord0,w335,inputWord3,w544,inputWord5])
    (.node (packDead [w99,inputWord0,inputWord1,inputWord3,w544,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w544,inputWord5]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,w420,w552,inputWord5])
    (.node (packDead [w68,inputWord0,inputWord1,inputWord2,w552,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w420,w552,inputWord5]) .empty .empty)))

def deadLayer5Part165 : CatalogueTree :=
  (.node (packDead [w194,inputWord1,inputWord2,w420,w552,inputWord5])
    (.node (packDead [inputWord0,w254,inputWord2,w420,w552,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,w420,w552,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w344,w420,w552,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w420,w552,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w559])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,w552,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w560]) .empty .empty)))

def deadLayer5Part166 : CatalogueTree :=
  (.node (packDead [w60,inputWord0,inputWord1,inputWord2,inputWord4,w565])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w563])
    (.node (packDead [w35,inputWord0,inputWord1,inputWord2,inputWord3,w562])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w561]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w564]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w567])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w566]) .empty .empty)
    (.node (packDead [w86,inputWord0,inputWord1,inputWord3,inputWord4,w568]) .empty .empty)))

def deadLayer5Part167 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w572])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w571])
    (.node (packDead [w117,inputWord0,inputWord2,inputWord3,inputWord4,w570])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w569]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w571]) .empty .empty))
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w573])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w572]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w573]) .empty .empty)))

def deadLayer5Part168 : CatalogueTree :=
  (.node (packDead [w143,w246,inputWord1,inputWord2,inputWord3,w575])
    (.node (packDead [w39,w143,inputWord1,inputWord2,inputWord3,w575])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w574])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w574]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w575]) .empty .empty))
    (.node (packDead [w62,w143,inputWord1,inputWord2,inputWord4,w575])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w575]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w575]) .empty .empty)))

def deadLayer5Part169 : CatalogueTree :=
  (.node (packDead [w119,w143,inputWord2,inputWord3,inputWord4,w575])
    (.node (packDead [w143,inputWord1,w318,inputWord3,inputWord4,w575])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w575])
    (.node (packDead [w90,w143,inputWord1,inputWord3,inputWord4,w575]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w575]) .empty .empty))
    (.node (packDead [w140,inputWord1,inputWord2,inputWord3,inputWord4,w575])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w575]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w575]) .empty .empty)))

def deadLayer5Part170 : CatalogueTree :=
  (.node (packDead [w39,w197,inputWord1,inputWord2,inputWord3,w580])
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,w576])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w575])
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,w575]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,w578]) .empty .empty))
    (.node (packDead [w62,w197,inputWord1,inputWord2,inputWord4,w580])
    (.node (packDead [w197,w246,inputWord1,inputWord2,inputWord3,w580]) .empty .empty)
    (.node (packDead [w90,w197,inputWord1,inputWord3,inputWord4,w580]) .empty .empty)))

def deadLayer5Part171 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w581])
    (.node (packDead [w147,inputWord1,inputWord2,inputWord3,inputWord4,w580])
    (.node (packDead [w119,w197,inputWord2,inputWord3,inputWord4,w580])
    (.node (packDead [w197,inputWord1,w318,inputWord3,inputWord4,w580]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,w580]) .empty .empty))
    (.node (packDead [inputWord0,w257,inputWord2,inputWord3,inputWord4,w582])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord4,w582]) .empty .empty)
    (.node (packDead [inputWord0,w243,inputWord1,inputWord2,inputWord3,w583]) .empty .empty)))

def deadLayer5Part172 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,w257,inputWord2,inputWord4,w584])
    (.node (packDead [inputWord0,w246,w257,inputWord2,inputWord3,w584])
    (.node (packDead [w39,inputWord0,w257,inputWord2,inputWord3,w584])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w583]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w257,inputWord2,inputWord3,w495,w584]) .empty .empty))
    (.node (packDead [w90,inputWord0,w257,inputWord3,inputWord4,w584])
    (.node (packDead [inputWord0,w257,inputWord2,w431,inputWord4,w584]) .empty .empty)
    (.node (packDead [inputWord0,w257,w318,inputWord3,inputWord4,w584]) .empty .empty)))

def deadLayer5Part173 : CatalogueTree :=
  (.node (packDead [inputWord0,w257,inputWord2,inputWord3,inputWord4,w584])
    (.node (packDead [w143,w257,inputWord2,inputWord3,inputWord4,w584])
    (.node (packDead [w122,inputWord0,inputWord2,inputWord3,inputWord4,w584])
    (.node (packDead [inputWord0,w257,w352,inputWord3,inputWord4,w584]) .empty .empty) .empty)
    (.node (packDead [w200,w257,inputWord2,inputWord3,inputWord4,w584]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w586])
    (.node (packDead [inputWord0,inputWord1,w315,inputWord3,inputWord4,w586]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w587]) .empty .empty)))

def deadLayer5Part174 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,w347,inputWord4,w588])
    (.node (packDead [inputWord0,w246,inputWord1,w347,inputWord3,w588])
    (.node (packDead [w39,inputWord0,inputWord1,w347,inputWord3,w588])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w587]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,w498,w588]) .empty .empty))
    (.node (packDead [w119,inputWord0,w347,inputWord3,inputWord4,w588])
    (.node (packDead [w95,inputWord0,inputWord1,inputWord3,inputWord4,w588]) .empty .empty)
    (.node (packDead [w143,inputWord1,w347,inputWord3,inputWord4,w588]) .empty .empty)))

def deadLayer5Part175 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w428,w501,w592])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w428,w592])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w591])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w588]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w428,w592]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,w428,inputWord4,w592])
    (.node (packDead [w65,inputWord0,inputWord1,inputWord2,inputWord4,w592]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w428,inputWord4,w592]) .empty .empty)))

def deadLayer5Part176 : CatalogueTree :=
  (.node (packDead [w203,inputWord1,inputWord2,w428,inputWord4,w592])
    (.node (packDead [inputWord0,w262,inputWord2,w428,inputWord4,w592])
    (.node (packDead [w119,inputWord0,inputWord2,w428,inputWord4,w592])
    (.node (packDead [inputWord0,inputWord1,w355,w428,inputWord4,w592]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w428,inputWord4,w592]) .empty .empty))
    (.node (packDead [w44,inputWord0,inputWord1,inputWord2,inputWord3,w596])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord4,w592]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w490,w596]) .empty .empty)))

def deadLayer5Part177 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w490,w596])
    (.node (packDead [inputWord0,inputWord1,w358,inputWord3,w490,w596])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w490,w596])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w490,w596]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w490,w596]) .empty .empty))
    (.node (packDead [w39,w197,inputWord0,w234,inputWord1,inputWord2,inputWord3])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w596]) .empty .empty)
    (.node (packDead [w18,w176,inputWord0,w246,inputWord1,inputWord2,inputWord3]) .empty .empty)))

def deadLayer5Part178 : CatalogueTree :=
  (.node (packDead [w18,w176,inputWord0,w234,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w197,inputWord0,w234,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w176,w197,inputWord0,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w62,w197,inputWord0,w246,inputWord1,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,w246,inputWord1,w318,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w176,w197,inputWord0,w234,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w62,w197,inputWord0,w234,inputWord1,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w197,inputWord0,w234,inputWord1,w318,inputWord2,inputWord4]) .empty .empty)))

def deadLayer5Part179 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w234,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w119,w197,inputWord0,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w18,w163,inputWord0,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w90,w197,inputWord0,w234,inputWord1,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w163,w197,inputWord0,inputWord1,w318,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,w163,inputWord0,w234,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w246,inputWord1,w318,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w119,w197,inputWord0,w234,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part180 : CatalogueTree :=
  (.node (packDead [w160,w163,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w163,w176,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w234,w246,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,inputWord0,w234,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w62,w163,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w160,w176,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w119,w176,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w163,w176,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part181 : CatalogueTree :=
  (.node (packDead [w160,w197,w234,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w160,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w129,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w160,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w143,w197,w234,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w176,w197,w234,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,w234,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w147,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer5Part182 : CatalogueTree :=
  (.node (packDead [w62,w176,inputWord0,w246,inputWord1,inputWord2,inputWord5])
    (.node (packDead [w163,w197,inputWord1,w318,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w176,w197,w246,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w39,w176,inputWord0,w234,inputWord1,inputWord2,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord0,w246,inputWord1,w318,inputWord2,inputWord5])
    (.node (packDead [w176,inputWord0,w234,w246,inputWord1,inputWord2,inputWord5]) .empty .empty)
    (.node (packDead [w90,w176,inputWord0,w246,inputWord1,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part183 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w246,inputWord1,w318,inputWord3,inputWord5])
    (.node (packDead [w163,inputWord0,w246,inputWord1,w318,inputWord3,inputWord5])
    (.node (packDead [w143,inputWord0,w246,inputWord1,w318,inputWord3,inputWord5])
    (.node (packDead [w39,w163,inputWord0,inputWord1,w318,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord0,w246,inputWord1,w318,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w62,w163,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w163,inputWord0,w234,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w160,w163,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part184 : CatalogueTree :=
  (.node (packDead [w160,inputWord0,w234,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w163,w176,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w160,w176,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w119,w176,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord0,w234,w246,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord0,w234,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w163,inputWord0,w234,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w197,inputWord0,w234,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part185 : CatalogueTree :=
  (.node (packDead [w163,w176,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w126,w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w160,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w163,w176,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,w176,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w153,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w176,w197,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w160,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer5Part186 : CatalogueTree :=
  (.node (packDead [w160,w163,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w90,w176,inputWord0,w234,inputWord1,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord0,w246,w318,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w176,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,w163,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w160,w176,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w119,w176,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,w176,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part187 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w234,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord0,w234,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w160,inputWord0,w234,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord0,w234,inputWord1,w318,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord0,w234,inputWord1,w318,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,w163,inputWord0,w234,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord0,w246,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,w176,inputWord0,w234,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part188 : CatalogueTree :=
  (.node (packDead [w143,w176,w234,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w160,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w163,w176,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w163,w176,inputWord0,w234,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w129,w176,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w153,inputWord0,w234,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w163,w176,w234,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord0,w234,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part189 : CatalogueTree :=
  (.node (packDead [w103,w163,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w163,w176,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w163,inputWord0,w234,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w160,inputWord0,inputWord1,w318,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,w160,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,inputWord0,w234,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w163,inputWord0,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,inputWord0,w246,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part190 : CatalogueTree :=
  (.node (packDead [w160,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w197,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w176,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,w163,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w158,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,w163,w176,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,w160,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part191 : CatalogueTree :=
  (.node (packDead [w163,inputWord0,w234,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w176,w234,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,w163,w234,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w129,w163,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w158,inputWord0,w234,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,w160,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w160,inputWord0,w246,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w153,w163,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer5Part192 : CatalogueTree :=
  (.node (packDead [w160,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w176,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w158,w176,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w160,w197,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w160,w176,inputWord1,inputWord2,w462,inputWord4,inputWord5])
    (.node (packDead [w160,w163,w312,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w160,inputWord0,w234,inputWord2,w473,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part0 : CatalogueTree :=
  (.node (packDead [w18,w62,inputWord0,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w18,inputWord0,w246,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w39,w197,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w18,w39,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,w246,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w18,w90,inputWord0,inputWord1,inputWord3,inputWord4])
    (.node (packDead [w62,w197,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w90,w197,inputWord0,inputWord1,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part1 : CatalogueTree :=
  (.node (packDead [w18,w143,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w119,inputWord0,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w318,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w318,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w119,w197,inputWord0,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w163,w197,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w143,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w176,w197,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part2 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w309,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w147,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w5,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w411,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w395,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w459,inputWord4]) .empty .empty)))

def deadLayer6Part3 : CatalogueTree :=
  (.node (packDead [w39,w62,inputWord0,inputWord1,inputWord2,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w541])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w527])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w470,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w549]) .empty .empty))
    (.node (packDead [w39,w90,inputWord0,inputWord1,inputWord3,inputWord5])
    (.node (packDead [w62,inputWord0,w246,inputWord1,inputWord2,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,w246,inputWord1,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part4 : CatalogueTree :=
  (.node (packDead [w163,inputWord0,w246,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w119,inputWord0,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w318,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w318,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w246,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w39,w143,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w234,w246,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w27,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part5 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w305,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w143,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w126,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w407,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w390,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w454,inputWord5]) .empty .empty)))

def deadLayer6Part6 : CatalogueTree :=
  (.node (packDead [w62,w90,inputWord0,inputWord1,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w498,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w495,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w466,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w501,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord0,inputWord1,w318,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord1,w318,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part7 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,w375,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w143,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w119,inputWord0,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w297,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w400,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w384,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w422,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part8 : CatalogueTree :=
  (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w143,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w119,inputWord0,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w431,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w80,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w286,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w103,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,inputWord0,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part9 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w339,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w328,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w332,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w352,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w344,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w355,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part10 : CatalogueTree :=
  (.node (packDead [inputWord0,w240,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w143,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w358,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w231,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w254,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w250,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w262,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part11 : CatalogueTree :=
  (.node (packDead [w200,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w182,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w173,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w194,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w203,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,w312,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part12 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,inputWord2,w473,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w226,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord1,w398,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w375,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord1,inputWord2,w462,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w520,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w483,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w520,inputWord5]) .empty .empty)))

def deadLayer6Part13 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w575])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,w544,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,w536,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,inputWord3,w530,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,w552,inputWord5]) .empty .empty))
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,w580])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w575]) .empty .empty)
    (.node (packDead [inputWord0,w257,inputWord2,inputWord3,inputWord4,w584]) .empty .empty)))

def deadLayer6Part14 : CatalogueTree :=
  (.node (packDead [w6,w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w596])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord4,w592])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w588]) .empty .empty) .empty)
    (.node (packDead [w5,w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w8,w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w14,w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part15 : CatalogueTree :=
  (.node (packDead [w18,w143,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w90,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w62,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,w119,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,w168,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part16 : CatalogueTree :=
  (.node (packDead [w90,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w39,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,w186,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w62,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w143,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w119,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w147,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part17 : CatalogueTree :=
  (.node (packDead [w175,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w167,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w163,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w162,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w168,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w185,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w176,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w186,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part18 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w226,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,w226,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,w211,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part19 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,w312,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w311,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w269,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,inputWord1,w312,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w18,inputWord0,inputWord1,w318,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w309,w312,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w197,inputWord0,inputWord1,w318,inputWord2,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part20 : CatalogueTree :=
  (.node (packDead [inputWord0,w257,inputWord1,w347,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w347,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,w335,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,w335,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,w347,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w397,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w365,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w398,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part21 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w411,w414,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w414,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w395,w398,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w398,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w414,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4]) .empty .empty)))

def deadLayer6Part22 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w462,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w440,inputWord4])
    (.node (packDead [inputWord0,w257,inputWord1,inputWord2,w428,inputWord3,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w461,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w459,w462,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w462,inputWord4]) .empty .empty)
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w473,inputWord4]) .empty .empty)))

def deadLayer6Part23 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w490,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w483,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w470,w473,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w473,inputWord4]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w483,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w347,inputWord2,inputWord3,w490,inputWord4])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w490,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord3,w490,inputWord4]) .empty .empty)))

def deadLayer6Part24 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w527,w530])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w530])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w529])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w508]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w530]) .empty .empty))
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w536])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w536]) .empty .empty)
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w544]) .empty .empty)))

def deadLayer6Part25 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w549,w552])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w552])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w541,w544])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w544]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w552]) .empty .empty))
    (.node (packDead [w26,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w18,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w27,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part26 : CatalogueTree :=
  (.node (packDead [w39,w90,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w35,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w32,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w29,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,w62,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w39,w143,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w119,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part27 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,w214,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w186,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,w168,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w39,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,w226,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w18,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part28 : CatalogueTree :=
  (.node (packDead [w126,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w90,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w62,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [w161,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w143,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w163,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part29 : CatalogueTree :=
  (.node (packDead [inputWord0,w224,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w186,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w176,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w168,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w197,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w232,w246,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w226,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part30 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,w307,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,w257,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w243,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,w272,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,w312,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w312,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w305,w312,inputWord2,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part31 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,w335,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w335,inputWord2,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w318,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w318,inputWord2,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w186,inputWord0,inputWord1,w335,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,w347,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w347,inputWord2,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w368,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part32 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w414,inputWord3,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w390,w398,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w398,inputWord3,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w398,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w410,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w407,w414,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w414,inputWord3,inputWord5]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord5]) .empty .empty)))

def deadLayer6Part33 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w442,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w420,inputWord3,inputWord5])
    (.node (packDead [w186,inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,w428,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w462,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w462,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w454,w462,inputWord5]) .empty .empty)))

def deadLayer6Part34 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w483,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w473,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w473,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w469,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w466,w473,inputWord5]) .empty .empty))
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w490,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w483,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w490,inputWord5]) .empty .empty)))

def deadLayer6Part35 : CatalogueTree :=
  (.node (packDead [w52,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w18,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,inputWord3,w490,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord2,inputWord3,w490,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w55,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w53,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w58,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part36 : CatalogueTree :=
  (.node (packDead [w62,w163,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w119,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w90,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w60,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,w143,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,w176,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w168,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,w186,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part37 : CatalogueTree :=
  (.node (packDead [w176,inputWord0,w234,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,w226,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,w217,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,w197,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,w234,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,w257,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,w246,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w275,inputWord2,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part38 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,inputWord1,w318,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w318,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w297,w312,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w312,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w176,inputWord0,inputWord1,w318,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,w347,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w335,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w375,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part39 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w420,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w414,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w384,w398,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w398,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w400,w414,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w428,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord0,inputWord1,inputWord2,w420,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord1,inputWord2,w428,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part40 : CatalogueTree :=
  (.node (packDead [w78,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w62,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w39,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w18,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w77,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w83,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w80,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w86,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part41 : CatalogueTree :=
  (.node (packDead [w90,w176,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w163,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w143,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w119,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,w168,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w90,w197,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w186,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,w220,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part42 : CatalogueTree :=
  (.node (packDead [w90,inputWord0,w257,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,w234,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord0,w226,inputWord1,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,w226,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,w246,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,w312,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w278,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w286,w312,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part43 : CatalogueTree :=
  (.node (packDead [w103,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w18,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part44 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w165,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w186,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w226,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w223,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part45 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w315,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w312,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w257,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,w318,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w313,w318,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w168,inputWord0,inputWord1,w335,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w335,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w335,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part46 : CatalogueTree :=
  (.node (packDead [w18,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w347,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w226,inputWord1,w347,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w347,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w335,w347,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w39,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w90,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part47 : CatalogueTree :=
  (.node (packDead [w117,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w112,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w110,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w109,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w114,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,w163,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w143,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,w168,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part48 : CatalogueTree :=
  (.node (packDead [w119,inputWord0,w226,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w197,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w186,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w176,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w222,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,w234,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord0,w226,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,inputWord0,w234,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part49 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,w257,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,w246,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord0,w246,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w246,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w257,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w39,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w18,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part50 : CatalogueTree :=
  (.node (packDead [w136,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w133,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w134,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w140,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w138,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,w163,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part51 : CatalogueTree :=
  (.node (packDead [w143,w186,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,w176,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,w168,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,w168,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,w176,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,w197,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w176,w186,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,w197,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part52 : CatalogueTree :=
  (.node (packDead [w3,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w1,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w0,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w176,w197,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w2,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w5,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w4,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w6,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part53 : CatalogueTree :=
  (.node (packDead [w19,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w14,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w8,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w23,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w21,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w24,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part54 : CatalogueTree :=
  (.node (packDead [w35,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w29,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w27,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w26,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w32,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w44,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w45,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part55 : CatalogueTree :=
  (.node (packDead [w55,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w52,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w49,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w46,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w53,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w60,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w58,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part56 : CatalogueTree :=
  (.node (packDead [w77,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w69,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w68,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w65,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w73,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w80,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w78,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w83,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part57 : CatalogueTree :=
  (.node (packDead [w103,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w95,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w86,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w99,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w109,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w104,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w110,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part58 : CatalogueTree :=
  (.node (packDead [w122,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w117,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w114,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w112,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w129,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w126,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w132,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part59 : CatalogueTree :=
  (.node (packDead [w140,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w136,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w134,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w133,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w138,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w147,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w150,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part60 : CatalogueTree :=
  (.node (packDead [w160,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w158,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w156,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w153,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w159,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w162,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w161,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part61 : CatalogueTree :=
  (.node (packDead [w173,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w167,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w166,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w165,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w168,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w175,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w174,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part62 : CatalogueTree :=
  (.node (packDead [w188,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w185,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w183,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w182,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w186,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w194,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w190,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part63 : CatalogueTree :=
  (.node (packDead [inputWord0,w211,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w203,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w201,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w200,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w206,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w217,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w214,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w220,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part64 : CatalogueTree :=
  (.node (packDead [w143,w226,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w224,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w223,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w222,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w225,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w231,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w226,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w232,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part65 : CatalogueTree :=
  (.node (packDead [inputWord0,w241,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w233,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w240,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w143,w246,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w243,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part66 : CatalogueTree :=
  (.node (packDead [inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w254,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w251,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w250,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,w257,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w260,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w259,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w262,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part67 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w278,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w272,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w269,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w265,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w275,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w280,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w280,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w286,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part68 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w303,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w297,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w294,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w290,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w300,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w307,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w305,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w308,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part69 : CatalogueTree :=
  (.node (packDead [w163,inputWord0,w312,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w311,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w310,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w309,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,w312,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w163,inputWord1,w312,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w312,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w312,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part70 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w318,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w318,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w315,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w313,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,w318,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w332,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w328,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w334,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part71 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w340,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,w335,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,w335,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w339,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,w347,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w344,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,w347,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part72 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w358,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w352,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w349,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w355,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w368,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w365,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,w375,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part73 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w378,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w377,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,w377,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w375,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w378,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w384,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w382,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,w387,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part74 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w394,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w390,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w388,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w387,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w392,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w396,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w395,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w397,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part75 : CatalogueTree :=
  (.node (packDead [inputWord0,w231,inputWord2,w398,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w398,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord0,inputWord1,w398,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w398,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,w398,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w168,inputWord1,inputWord2,w398,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,w398,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w398,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part76 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w407,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w403,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w403,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w400,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w404,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w410,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w408,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w411,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part77 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w318,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w413,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w412,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w226,inputWord1,w414,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w226,inputWord2,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,w414,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w414,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part78 : CatalogueTree :=
  (.node (packDead [w90,inputWord0,inputWord1,w420,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w418,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w173,inputWord1,inputWord2,w414,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w419,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord2,w420,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w420,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w420,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part79 : CatalogueTree :=
  (.node (packDead [w90,inputWord0,inputWord1,w428,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w423,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w422,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w425,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord2,w428,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,w428,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,w428,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part80 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w436,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w431,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w430,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w433,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w442,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w440,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w445,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part81 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w448,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w447,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w447,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w445,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w448,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w452,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w451,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w454,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part82 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w461,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w459,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w458,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w456,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w460,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w176,inputWord0,inputWord1,inputWord2,w462,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w462,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w462,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part83 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w462,inputWord4,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w462,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w328,inputWord3,w462,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w462,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w240,inputWord2,inputWord3,w462,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w462,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord1,inputWord2,inputWord3,w462,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w463,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part84 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w471,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w469,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w467,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w466,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w470,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w473,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w472,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w234,inputWord1,inputWord2,w473,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part85 : CatalogueTree :=
  (.node (packDead [inputWord0,w234,inputWord2,inputWord3,w473,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w332,inputWord3,w473,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w473,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w473,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w473,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w182,inputWord1,inputWord2,inputWord3,w473,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w473,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w473,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part86 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w480,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w478,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w477,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w476,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w479,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w482,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w481,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w483,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part87 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w483,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w483,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w483,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord2,w483,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w483,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w486,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w483,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w489,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part88 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,w490,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,w490,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,w490,inputWord4,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,w490,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,w490,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w492,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w495,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part89 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w511,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w508,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w501,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w498,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w511,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w514,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w514,inputWord5]) .empty .empty)
    (.node (packDead [w119,inputWord0,inputWord1,inputWord2,inputWord3,w520,inputWord5]) .empty .empty)))

def deadLayer6Part90 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w522,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w521,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w520,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w520,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w521,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w526,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w524,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w527,inputWord5]) .empty .empty)))

def deadLayer6Part91 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w530,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w530,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w529,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w528,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w186,inputWord0,inputWord1,inputWord2,inputWord3,w530,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w422,inputWord4,w530,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w530,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w530,inputWord5]) .empty .empty)))

def deadLayer6Part92 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w530,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w530,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w339,inputWord3,inputWord4,w530,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w530,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w250,inputWord2,inputWord3,inputWord4,w530,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w530,inputWord5])
    (.node (packDead [w186,inputWord1,inputWord2,inputWord3,inputWord4,w530,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w531,inputWord5]) .empty .empty)))

def deadLayer6Part93 : CatalogueTree :=
  (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w536,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w534,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w533,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w532,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w535,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w536,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w536,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w536,inputWord5]) .empty .empty)))

def deadLayer6Part94 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w536,inputWord5])
    (.node (packDead [inputWord0,w246,inputWord2,inputWord3,inputWord4,w536,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w536,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w536,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w536,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w540,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w538,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w540,inputWord5]) .empty .empty)))

def deadLayer6Part95 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w544,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w543,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w542,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w541,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w544,inputWord5]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w544,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord2,inputWord3,w544,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w544,inputWord5]) .empty .empty)))

def deadLayer6Part96 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w544,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w544,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w335,inputWord3,inputWord4,w544,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w544,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w544,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w548,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w546,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w549,inputWord5]) .empty .empty)))

def deadLayer6Part97 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w420,inputWord3,w552,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w552,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w551,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w550,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w552,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,inputWord4,w552,inputWord5])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,w552,inputWord5]) .empty .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w552,inputWord5]) .empty .empty)))

def deadLayer6Part98 : CatalogueTree :=
  (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w552,inputWord5])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w552,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w344,inputWord3,inputWord4,w552,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w552,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w254,inputWord2,inputWord3,inputWord4,w552,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w552,inputWord5])
    (.node (packDead [w194,inputWord1,inputWord2,inputWord3,inputWord4,w552,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w554,inputWord5]) .empty .empty)))

def deadLayer6Part99 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5,w565])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5,w562])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w558,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w556,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w562]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5,w568])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w565]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w568]) .empty .empty)))

def deadLayer6Part100 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w575])
    (.node (packDead [w143,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w575])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w570])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w570]) .empty .empty) .empty)
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w575]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w577])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w576]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w578]) .empty .empty)))

def deadLayer6Part101 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w580])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w580])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w580])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w579]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5,w580]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5,w580])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5,w580]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5,w580]) .empty .empty)))

def deadLayer6Part102 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w581])
    (.node (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w580])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w580])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w580]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w580]) .empty .empty))
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w583])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w582]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w583]) .empty .empty)))

def deadLayer6Part103 : CatalogueTree :=
  (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w584])
    (.node (packDead [inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord4,w584])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w584])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w584]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5,w584]) .empty .empty))
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5,w584])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w495,inputWord5,w584]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w431,inputWord4,inputWord5,w584]) .empty .empty)))

def deadLayer6Part104 : CatalogueTree :=
  (.node (packDead [inputWord0,w257,inputWord2,inputWord3,inputWord4,inputWord5,w584])
    (.node (packDead [inputWord0,inputWord1,w352,inputWord3,inputWord4,inputWord5,w584])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5,w584])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5,w584]) .empty .empty) .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w584]) .empty .empty))
    (.node (packDead [w200,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w584])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w584]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w584]) .empty .empty)))

def deadLayer6Part105 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w588])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w586])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5,w586])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w585]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w587]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w347,inputWord2,inputWord3,inputWord4,w588])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w588]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5,w588]) .empty .empty)))

def deadLayer6Part106 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5,w588])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5,w588])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w498,inputWord5,w588])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w588]) .empty .empty) .empty)
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5,w588]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w588])
    (.node (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,inputWord5,w588]) .empty .empty)
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w588]) .empty .empty)))

def deadLayer6Part107 : CatalogueTree :=
  (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w592])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w590])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w589])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w588]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w591]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4,w592])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w592]) .empty .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5,w592]) .empty .empty)))

def deadLayer6Part108 : CatalogueTree :=
  (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5,w592])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5,w592])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w501,inputWord5,w592])
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w592]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord4,inputWord5,w592]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w355,inputWord3,inputWord4,inputWord5,w592])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5,w592]) .empty .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w592]) .empty .empty)))

def deadLayer6Part109 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w593])
    (.node (packDead [w203,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w592])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w592])
    (.node (packDead [inputWord0,w262,inputWord2,inputWord3,inputWord4,inputWord5,w592]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w592]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w595])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w594]) .empty .empty)
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w596]) .empty .empty)))

def deadLayer6Part110 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,inputWord5,w596])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5,w596])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,inputWord4,w596])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w596]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w596]) .empty .empty))
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5,w596])
    (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5,w596]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5,w596]) .empty .empty)))

def deadLayer6Part111 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w597])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w596])
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w596])
    (.node (packDead [inputWord0,inputWord1,w358,inputWord3,inputWord4,inputWord5,w596]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w596]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w599])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w598]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w600]) .empty .empty)))

def deadLayer6Part112 : CatalogueTree :=
  (.node (packDead [w163,w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w119,w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w160,w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w62,w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w160,w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w160,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w163,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer6Part113 : CatalogueTree :=
  (.node (packDead [w176,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w197,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w163,inputWord0,inputWord1,w318,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))

def deadLayer7Part0 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5])
    (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer7Part1 : CatalogueTree :=
  (.node (packDead [w62,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w119,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w90,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w143,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer7Part2 : CatalogueTree :=
  (.node (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w176,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w168,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w186,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w226,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer7Part3 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w347,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w318,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w312,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,w335,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w414,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w398,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord4,inputWord5]) .empty .empty)))

def deadLayer7Part4 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w473,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w462,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w483,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w536,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w530,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w544,inputWord5]) .empty .empty)))

def deadLayer7Part5 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w588])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w580])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w552,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w584]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w596])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w592]) .empty .empty) .empty))

def deadLayer8Part0 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)

def deadTree : ℕ → CatalogueTree
  | 3 => (.branch (packDead [w62,w160,w197,w246,inputWord2]) (.branch (packDead [w163,w176,w197,w246,w318]) deadLayer3Part0 (.branch (packDead [w147,inputWord0,w234,w246,w318]) deadLayer3Part1 deadLayer3Part2)) (.branch (packDead [w160,w197,inputWord1,w318,inputWord4]) (.branch (packDead [w163,w197,w246,w318,inputWord3]) deadLayer3Part3 deadLayer3Part4) (.branch (packDead [w160,w163,w281,inputWord4,inputWord5]) deadLayer3Part5 deadLayer3Part6)))
  | 4 => (.branch (packDead [inputWord0,w246,w318,w423,inputWord5]) (.branch (packDead [inputWord0,w226,w400,w411,inputWord4]) (.branch (packDead [inputWord0,inputWord1,w317,inputWord3,w490]) (.branch (packDead [w44,inputWord0,inputWord1,w358,inputWord3]) (.branch (packDead [w194,w197,inputWord1,inputWord2,w420]) deadLayer4Part0 (.branch (packDead [w90,w163,w197,w246,inputWord3]) deadLayer4Part1 deadLayer4Part2)) (.branch (packDead [w167,inputWord0,inputWord1,w389,inputWord3]) (.branch (packDead [w200,w246,w257,inputWord2,inputWord3]) deadLayer4Part3 deadLayer4Part4) (.branch (packDead [w176,w197,inputWord1,inputWord2,w454]) deadLayer4Part5 deadLayer4Part6))) (.branch (packDead [w147,w176,inputWord1,w318,inputWord4]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w491]) deadLayer4Part7 (.branch (packDead [w119,inputWord0,w347,inputWord3,w498]) deadLayer4Part8 deadLayer4Part9)) (.branch (packDead [w63,inputWord0,w257,inputWord2,inputWord4]) (.branch (packDead [w179,w182,w234,inputWord2,inputWord4]) deadLayer4Part10 deadLayer4Part11) (.branch (packDead [inputWord0,w234,w302,inputWord2,inputWord4]) deadLayer4Part12 deadLayer4Part13)))) (.branch (packDead [inputWord0,inputWord1,w335,inputWord3,w539]) (.branch (packDead [w173,w197,w226,inputWord3,inputWord4]) (.branch (packDead [inputWord0,w253,inputWord2,w428,inputWord4]) deadLayer4Part14 (.branch (packDead [inputWord0,w257,w318,w431,inputWord4]) deadLayer4Part15 deadLayer4Part16)) (.branch (packDead [inputWord0,w234,inputWord2,w450,inputWord4]) (.branch (packDead [inputWord0,inputWord1,w348,inputWord3,inputWord4]) deadLayer4Part17 deadLayer4Part18) (.branch (packDead [w129,inputWord0,inputWord2,w470,inputWord4]) deadLayer4Part19 deadLayer4Part20))) (.branch (packDead [w186,inputWord1,w295,inputWord2,inputWord5]) (.branch (packDead [inputWord0,w234,w246,w329,inputWord5]) (.branch (packDead [w103,inputWord0,w234,w246,inputWord5]) deadLayer4Part21 deadLayer4Part22) (.branch (packDead [w51,w176,inputWord1,inputWord2,inputWord5]) deadLayer4Part23 deadLayer4Part24)) (.branch (packDead [w194,inputWord1,w344,w420,inputWord5]) (.branch (packDead [w168,inputWord1,w384,w390,inputWord5]) deadLayer4Part25 deadLayer4Part26) (.branch (packDead [w90,w186,inputWord1,w422,inputWord5]) deadLayer4Part27 deadLayer4Part28))))) (.branch (packDead [w163,w197,w246,inputWord1,w318,inputWord3]) (.branch (packDead [w180,w234,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w119,w176,inputWord2,w454,inputWord5]) (.branch (packDead [w39,w163,w286,inputWord3,inputWord5]) deadLayer4Part29 (.branch (packDead [w187,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer4Part30 deadLayer4Part31)) (.branch (packDead [w176,w228,w318,inputWord4,inputWord5]) (.branch (packDead [w62,w168,w231,inputWord4,inputWord5]) deadLayer4Part32 deadLayer4Part33) (.branch (packDead [w107,w163,inputWord2,inputWord4,inputWord5]) deadLayer4Part34 deadLayer4Part35))) (.branch (packDead [w156,w231,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w163,w297,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w176,w240,inputWord2,inputWord4,inputWord5]) deadLayer4Part36 deadLayer4Part37) (.branch (packDead [w154,w226,inputWord3,inputWord4,inputWord5]) deadLayer4Part38 deadLayer4Part39)) (.branch (packDead [w176,w197,inputWord0,w246,inputWord1,w318]) (.branch (packDead [w163,w285,inputWord3,inputWord4,inputWord5]) deadLayer4Part40 deadLayer4Part41) (.branch (packDead [w103,w197,inputWord0,w246,inputWord1,inputWord3]) deadLayer4Part42 deadLayer4Part43)))) (.branch (packDead [w119,w160,w197,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w176,w197,w246,inputWord1,inputWord2,inputWord3]) (.branch (packDead [w160,w176,w197,w246,inputWord2,inputWord3]) deadLayer4Part44 (.branch (packDead [w176,w197,w234,w246,inputWord2,inputWord3]) deadLayer4Part45 deadLayer4Part46)) (.branch (packDead [w176,w197,w234,inputWord1,w318,inputWord4]) (.branch (packDead [w160,w176,w197,inputWord1,w318,inputWord4]) deadLayer4Part47 deadLayer4Part48) (.branch (packDead [w90,w160,w197,inputWord1,inputWord3,inputWord4]) deadLayer4Part49 deadLayer4Part50))) (.branch (packDead [w163,w197,w246,w318,inputWord3,inputWord5]) (.branch (packDead [w197,inputWord0,w234,w246,w318,inputWord5]) (.branch (packDead [w160,w163,inputWord0,w246,w318,inputWord5]) deadLayer4Part51 deadLayer4Part52) (.branch (packDead [w39,w163,w176,w234,inputWord2,inputWord5]) deadLayer4Part53 deadLayer4Part54)) (.branch (packDead [w160,w197,inputWord1,w318,inputWord4,inputWord5]) (.branch (packDead [w160,w176,inputWord1,inputWord2,w454,inputWord5]) deadLayer4Part55 deadLayer4Part56) (.branch (packDead [w160,w176,w240,inputWord2,inputWord4,inputWord5]) deadLayer4Part57 deadLayer4Part58))))))
  | 5 => (.branch (packDead [inputWord0,w262,inputWord2,inputWord3,w501,inputWord5]) (.branch (packDead [w197,inputWord0,inputWord1,w318,w483,inputWord4]) (.branch (packDead [inputWord0,w260,inputWord1,w347,inputWord3,inputWord4]) (.branch (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w495]) (.branch (packDead [w39,w197,inputWord0,inputWord1,inputWord2,inputWord3]) (.branch (packDead [w18,w90,inputWord0,w246,inputWord1,inputWord3]) (.branch (packDead [inputWord0,w234,w246,w318,inputWord5]) deadLayer5Part0 (.branch (packDead [w168,w231,inputWord3,inputWord4,inputWord5]) deadLayer5Part1 deadLayer5Part2)) (.branch (packDead [w18,w119,inputWord0,w246,inputWord2,inputWord3]) deadLayer5Part3 (.branch (packDead [w39,w163,w197,inputWord1,inputWord2,inputWord3]) deadLayer5Part4 deadLayer5Part5))) (.branch (packDead [inputWord0,inputWord1,inputWord2,w390,w395,inputWord3]) (.branch (packDead [w18,inputWord0,w246,inputWord1,inputWord2,inputWord3]) deadLayer5Part6 (.branch (packDead [w39,inputWord0,inputWord1,w309,inputWord2,inputWord3]) deadLayer5Part7 deadLayer5Part8)) (.branch (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w454]) deadLayer5Part9 (.branch (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,w470]) deadLayer5Part10 deadLayer5Part11)))) (.branch (packDead [w1,inputWord0,inputWord1,inputWord2,w428,inputWord4]) (.branch (packDead [w62,w197,inputWord0,inputWord1,inputWord2,inputWord4]) (.branch (packDead [w62,w90,w197,inputWord0,inputWord1,inputWord4]) deadLayer5Part12 (.branch (packDead [w62,w119,w197,inputWord0,inputWord2,inputWord4]) deadLayer5Part13 deadLayer5Part14)) (.branch (packDead [inputWord0,inputWord1,w297,w309,inputWord2,inputWord4]) deadLayer5Part15 (.branch (packDead [w18,inputWord0,inputWord1,inputWord2,w400,inputWord4]) deadLayer5Part16 deadLayer5Part17))) (.branch (packDead [inputWord0,inputWord1,w286,w309,inputWord3,inputWord4]) (.branch (packDead [w90,w143,w197,inputWord1,inputWord3,inputWord4]) deadLayer5Part18 (.branch (packDead [w80,w197,inputWord0,inputWord1,inputWord3,inputWord4]) deadLayer5Part19 deadLayer5Part20)) (.branch (packDead [w18,inputWord0,inputWord1,w318,inputWord3,inputWord4]) deadLayer5Part21 (.branch (packDead [w18,inputWord0,inputWord1,w332,inputWord3,inputWord4]) deadLayer5Part22 deadLayer5Part23))))) (.branch (packDead [w197,w259,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w136,w197,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w197,inputWord0,w240,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w18,w119,w143,inputWord2,inputWord3,inputWord4]) deadLayer5Part24 (.branch (packDead [w119,inputWord0,w221,inputWord2,inputWord3,inputWord4]) deadLayer5Part25 deadLayer5Part26)) (.branch (packDead [w197,inputWord0,w262,inputWord2,inputWord3,inputWord4]) deadLayer5Part27 (.branch (packDead [w147,w176,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part28 deadLayer5Part29))) (.branch (packDead [w17,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w182,w197,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part30 (.branch (packDead [w5,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part31 deadLayer5Part32)) (.branch (packDead [w74,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part33 (.branch (packDead [w5,w211,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part34 deadLayer5Part35)))) (.branch (packDead [inputWord0,w257,inputWord2,w412,inputWord3,inputWord4]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w391,inputWord3,inputWord4]) (.branch (packDead [w143,inputWord1,w309,inputWord2,inputWord3,inputWord4]) deadLayer5Part36 (.branch (packDead [w163,w197,w312,inputWord2,inputWord3,inputWord4]) deadLayer5Part37 deadLayer5Part38)) (.branch (packDead [w197,inputWord1,inputWord2,w396,inputWord3,inputWord4]) deadLayer5Part39 (.branch (packDead [inputWord0,inputWord1,inputWord2,w409,inputWord3,inputWord4]) deadLayer5Part40 deadLayer5Part41))) (.branch (packDead [w176,w197,inputWord1,inputWord2,w461,inputWord4]) (.branch (packDead [w197,inputWord1,inputWord2,w430,inputWord3,inputWord4]) deadLayer5Part42 (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,w459,inputWord4]) deadLayer5Part43 deadLayer5Part44)) (.branch (packDead [inputWord0,w234,inputWord1,inputWord2,w470,inputWord4]) deadLayer5Part45 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w470,inputWord4]) deadLayer5Part46 deadLayer5Part47)))))) (.branch (packDead [w163,inputWord0,w246,inputWord2,inputWord3,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w297,w305,inputWord2,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w335,inputWord3,w541,w544]) (.branch (packDead [w185,inputWord0,inputWord1,inputWord2,inputWord3,w529]) (.branch (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,w520]) deadLayer5Part48 (.branch (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,w527]) deadLayer5Part49 deadLayer5Part50)) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w539]) deadLayer5Part51 (.branch (packDead [inputWord0,inputWord1,w335,inputWord3,inputWord4,w541]) deadLayer5Part52 deadLayer5Part53))) (.branch (packDead [w62,w90,inputWord0,w246,inputWord1,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w549]) deadLayer5Part54 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w551]) deadLayer5Part55 deadLayer5Part56)) (.branch (packDead [w62,w119,inputWord0,w246,inputWord2,inputWord5]) deadLayer5Part57 (.branch (packDead [w62,w143,w246,inputWord1,inputWord2,inputWord5]) deadLayer5Part58 deadLayer5Part59)))) (.branch (packDead [w126,inputWord0,inputWord1,w318,inputWord3,inputWord5]) (.branch (packDead [w90,inputWord0,w234,w246,inputWord3,inputWord5]) (.branch (packDead [w39,inputWord0,inputWord1,inputWord2,w400,inputWord5]) deadLayer5Part60 (.branch (packDead [w186,inputWord0,inputWord1,inputWord2,w422,inputWord5]) deadLayer5Part61 deadLayer5Part62)) (.branch (packDead [w80,inputWord0,w246,inputWord1,inputWord3,inputWord5]) deadLayer5Part63 (.branch (packDead [inputWord0,inputWord1,w286,w305,inputWord3,inputWord5]) deadLayer5Part64 deadLayer5Part65))) (.branch (packDead [w39,w119,w143,inputWord2,inputWord3,inputWord5]) (.branch (packDead [w39,inputWord0,inputWord1,w332,inputWord3,inputWord5]) deadLayer5Part66 (.branch (packDead [inputWord0,w246,inputWord1,w344,inputWord3,inputWord5]) deadLayer5Part67 deadLayer5Part68)) (.branch (packDead [w126,inputWord0,w234,inputWord2,inputWord3,inputWord5]) deadLayer5Part69 (.branch (packDead [w23,inputWord0,w246,inputWord2,inputWord3,inputWord5]) deadLayer5Part70 deadLayer5Part71))))) (.branch (packDead [w186,inputWord1,inputWord2,w392,inputWord3,inputWord5]) (.branch (packDead [inputWord0,w245,inputWord1,inputWord2,inputWord3,inputWord5]) (.branch (packDead [w39,w203,inputWord1,inputWord2,inputWord3,inputWord5]) (.branch (packDead [w186,inputWord0,w250,inputWord2,inputWord3,inputWord5]) deadLayer5Part72 (.branch (packDead [w27,w143,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer5Part73 deadLayer5Part74)) (.branch (packDead [w37,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer5Part75 (.branch (packDead [w71,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer5Part76 deadLayer5Part77))) (.branch (packDead [w163,inputWord0,w305,inputWord2,inputWord3,inputWord5]) (.branch (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer5Part78 (.branch (packDead [w143,w246,w280,inputWord2,inputWord3,inputWord5]) deadLayer5Part79 deadLayer5Part80)) (.branch (packDead [w163,w246,w312,inputWord2,inputWord3,inputWord5]) deadLayer5Part81 (.branch (packDead [inputWord0,inputWord1,inputWord2,w389,inputWord3,inputWord5]) deadLayer5Part82 deadLayer5Part83)))) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,w466,inputWord5]) (.branch (packDead [w186,inputWord1,inputWord2,w422,inputWord3,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w406,inputWord3,inputWord5]) deadLayer5Part84 (.branch (packDead [inputWord0,w224,inputWord1,w410,inputWord3,inputWord5]) deadLayer5Part85 deadLayer5Part86)) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,w454,inputWord5]) deadLayer5Part87 (.branch (packDead [inputWord0,inputWord1,inputWord2,w420,w458,inputWord5]) deadLayer5Part88 deadLayer5Part89))) (.branch (packDead [w90,inputWord0,inputWord1,inputWord3,w495,inputWord5]) (.branch (packDead [inputWord0,w234,w246,inputWord2,w469,inputWord5]) deadLayer5Part90 (.branch (packDead [inputWord0,w246,inputWord1,w318,w483,inputWord5]) deadLayer5Part91 deadLayer5Part92)) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,w497,inputWord5]) deadLayer5Part93 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w498,inputWord5]) deadLayer5Part94 deadLayer5Part95))))))) (.branch (packDead [w205,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w84,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,w234,w303,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w62,inputWord0,inputWord1,w339,inputWord4,inputWord5]) (.branch (packDead [inputWord0,w234,w257,w318,inputWord4,inputWord5]) (.branch (packDead [w62,w90,w143,inputWord1,inputWord4,inputWord5]) deadLayer5Part96 (.branch (packDead [w90,inputWord0,inputWord1,w297,inputWord4,inputWord5]) deadLayer5Part97 deadLayer5Part98)) (.branch (packDead [w53,inputWord0,inputWord1,w318,inputWord4,inputWord5]) deadLayer5Part99 (.branch (packDead [w143,w234,inputWord1,w318,inputWord4,inputWord5]) deadLayer5Part100 deadLayer5Part101))) (.branch (packDead [w56,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w163,w176,w234,inputWord2,inputWord4,inputWord5]) deadLayer5Part102 (.branch (packDead [w62,w143,inputWord1,inputWord2,inputWord4,inputWord5]) deadLayer5Part103 deadLayer5Part104)) (.branch (packDead [w76,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) deadLayer5Part105 (.branch (packDead [inputWord0,inputWord1,w295,inputWord2,inputWord4,inputWord5]) deadLayer5Part106 deadLayer5Part107)))) (.branch (packDead [w186,inputWord1,inputWord2,w422,inputWord4,inputWord5]) (.branch (packDead [w62,w168,inputWord1,w398,inputWord4,inputWord5]) (.branch (packDead [w62,w143,inputWord1,w375,inputWord4,inputWord5]) deadLayer5Part108 (.branch (packDead [inputWord0,inputWord1,w318,w384,inputWord4,inputWord5]) deadLayer5Part109 deadLayer5Part110)) (.branch (packDead [w173,inputWord1,inputWord2,w400,inputWord4,inputWord5]) deadLayer5Part111 (.branch (packDead [w194,inputWord1,inputWord2,w420,inputWord4,inputWord5]) deadLayer5Part112 deadLayer5Part113))) (.branch (packDead [w90,w119,inputWord0,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w90,inputWord0,inputWord1,w431,inputWord4,inputWord5]) deadLayer5Part114 (.branch (packDead [inputWord0,inputWord1,inputWord2,w431,inputWord4,inputWord5]) deadLayer5Part115 deadLayer5Part116)) (.branch (packDead [w90,inputWord0,w250,inputWord3,inputWord4,inputWord5]) deadLayer5Part117 (.branch (packDead [w90,w182,inputWord1,inputWord3,inputWord4,inputWord5]) deadLayer5Part118 deadLayer5Part119))))) (.branch (packDead [inputWord0,inputWord1,w352,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w194,inputWord1,w318,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w119,inputWord0,w286,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w93,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) deadLayer5Part120 (.branch (packDead [w173,w226,inputWord1,inputWord3,inputWord4,inputWord5]) deadLayer5Part121 deadLayer5Part122)) (.branch (packDead [w163,w286,w312,inputWord3,inputWord4,inputWord5]) deadLayer5Part123 (.branch (packDead [inputWord0,w240,w318,inputWord3,inputWord4,inputWord5]) deadLayer5Part124 deadLayer5Part125))) (.branch (packDead [w182,inputWord1,w332,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w322,inputWord3,inputWord4,inputWord5]) deadLayer5Part126 (.branch (packDead [inputWord0,w240,w328,inputWord3,inputWord4,inputWord5]) deadLayer5Part127 deadLayer5Part128)) (.branch (packDead [inputWord0,inputWord1,w339,inputWord3,inputWord4,inputWord5]) deadLayer5Part129 (.branch (packDead [inputWord0,inputWord1,w344,inputWord3,inputWord4,inputWord5]) deadLayer5Part130 deadLayer5Part131)))) (.branch (packDead [inputWord0,w242,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w113,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w356,inputWord3,inputWord4,inputWord5]) deadLayer5Part132 (.branch (packDead [w119,w143,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part133 deadLayer5Part134)) (.branch (packDead [w127,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part135 (.branch (packDead [inputWord0,w231,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part136 deadLayer5Part137))) (.branch (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,w254,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part138 (.branch (packDead [inputWord0,w264,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part139 deadLayer5Part140)) (.branch (packDead [w173,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part141 (.branch (packDead [w194,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part142 deadLayer5Part143)))))) (.branch (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,w574]) (.branch (packDead [inputWord0,inputWord1,w318,w479,inputWord4,inputWord5]) (.branch (packDead [w168,w231,w398,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w163,w312,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w218,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part144 (.branch (packDead [w163,w290,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part145 deadLayer5Part146)) (.branch (packDead [inputWord0,inputWord1,w371,inputWord3,inputWord4,inputWord5]) deadLayer5Part147 (.branch (packDead [w110,inputWord0,w377,inputWord3,inputWord4,inputWord5]) deadLayer5Part148 deadLayer5Part149))) (.branch (packDead [inputWord0,inputWord1,w318,w452,inputWord4,inputWord5]) (.branch (packDead [w173,w226,w414,inputWord3,inputWord4,inputWord5]) deadLayer5Part150 (.branch (packDead [w119,inputWord0,w318,w447,inputWord4,inputWord5]) deadLayer5Part151 deadLayer5Part152)) (.branch (packDead [w119,w176,inputWord2,w462,inputWord4,inputWord5]) deadLayer5Part153 (.branch (packDead [inputWord0,w234,inputWord2,w472,inputWord4,inputWord5]) deadLayer5Part154 deadLayer5Part155)))) (.branch (packDead [w150,inputWord1,inputWord2,inputWord3,w530,inputWord5]) (.branch (packDead [w62,w119,inputWord0,inputWord2,w520,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w507,inputWord5]) deadLayer5Part156 (.branch (packDead [w119,inputWord0,inputWord2,inputWord3,w516,inputWord5]) deadLayer5Part157 deadLayer5Part158)) (.branch (packDead [w119,inputWord0,inputWord2,inputWord3,w520,inputWord5]) deadLayer5Part159 (.branch (packDead [w186,inputWord1,inputWord2,inputWord3,w526,inputWord5]) deadLayer5Part160 deadLayer5Part161))) (.branch (packDead [inputWord0,inputWord1,w344,w420,w552,inputWord5]) (.branch (packDead [w143,w246,inputWord2,inputWord3,w536,inputWord5]) deadLayer5Part162 (.branch (packDead [w99,inputWord0,inputWord1,inputWord3,w544,inputWord5]) deadLayer5Part163 deadLayer5Part164)) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w561]) deadLayer5Part165 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w569]) deadLayer5Part166 deadLayer5Part167))))) (.branch (packDead [w163,w197,inputWord0,w234,inputWord2,inputWord3,inputWord4]) (.branch (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w587]) (.branch (packDead [w197,inputWord1,w318,inputWord3,inputWord4,w580]) (.branch (packDead [w90,w143,inputWord1,inputWord3,inputWord4,w575]) deadLayer5Part168 (.branch (packDead [w197,inputWord1,inputWord2,inputWord3,inputWord4,w575]) deadLayer5Part169 deadLayer5Part170)) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w490,w583]) deadLayer5Part171 (.branch (packDead [inputWord0,w257,w352,inputWord3,inputWord4,w584]) deadLayer5Part172 deadLayer5Part173))) (.branch (packDead [w90,inputWord0,inputWord1,inputWord3,w490,w596]) (.branch (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w588]) deadLayer5Part174 (.branch (packDead [inputWord0,inputWord1,w355,w428,inputWord4,w592]) deadLayer5Part175 deadLayer5Part176)) (.branch (packDead [w62,w197,inputWord0,w246,inputWord1,inputWord2,inputWord3]) deadLayer5Part177 (.branch (packDead [w90,w197,inputWord0,w234,inputWord1,inputWord3,inputWord4]) deadLayer5Part178 deadLayer5Part179)))) (.branch (packDead [w176,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) (.branch (packDead [w39,w163,inputWord0,inputWord1,w318,inputWord3,inputWord5]) (.branch (packDead [w18,w160,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part180 (.branch (packDead [w197,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part181 deadLayer5Part182)) (.branch (packDead [w119,w176,inputWord0,w246,inputWord2,inputWord3,inputWord5]) deadLayer5Part183 (.branch (packDead [w39,w163,w176,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer5Part184 deadLayer5Part185))) (.branch (packDead [w160,inputWord0,inputWord1,w318,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w143,inputWord0,w234,inputWord1,w318,inputWord4,inputWord5]) deadLayer5Part186 (.branch (packDead [w163,w176,inputWord0,w234,inputWord2,inputWord4,inputWord5]) deadLayer5Part187 deadLayer5Part188)) (.branch (packDead [w129,w163,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w143,w163,inputWord1,w318,inputWord3,inputWord4,inputWord5]) deadLayer5Part189 deadLayer5Part190) (.branch (packDead [w158,w176,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part191 deadLayer5Part192))))))))
  | 6 => (.branch (packDead [w86,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w39,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w347,inputWord3,inputWord4,w588]) (.branch (packDead [w62,w119,inputWord0,inputWord2,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w470,inputWord4]) (.branch (packDead [w18,inputWord0,inputWord1,w318,inputWord3,inputWord4]) deadLayer6Part0 (.branch (packDead [w5,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part1 deadLayer6Part2)) (.branch (packDead [w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) (.branch (packDead [w39,inputWord0,inputWord1,w318,inputWord3,inputWord5]) deadLayer6Part3 deadLayer6Part4) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w466,inputWord5]) deadLayer6Part5 deadLayer6Part6))) (.branch (packDead [inputWord0,inputWord1,w358,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w431,inputWord4,inputWord5]) deadLayer6Part7 (.branch (packDead [w143,inputWord1,w318,inputWord3,inputWord4,inputWord5]) deadLayer6Part8 deadLayer6Part9)) (.branch (packDead [inputWord0,inputWord1,w375,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part10 deadLayer6Part11) (.branch (packDead [w186,inputWord1,inputWord2,inputWord3,w530,inputWord5]) deadLayer6Part12 deadLayer6Part13)))) (.branch (packDead [w197,inputWord0,inputWord1,inputWord2,w398,inputWord3,inputWord4]) (.branch (packDead [w162,w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w18,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part14 (.branch (packDead [w18,w186,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part15 deadLayer6Part16)) (.branch (packDead [w197,inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w18,inputWord0,w211,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part17 deadLayer6Part18) (.branch (packDead [w18,inputWord0,inputWord1,w335,inputWord2,inputWord3,inputWord4]) deadLayer6Part19 deadLayer6Part20))) (.branch (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w508]) (.branch (packDead [w197,inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4]) deadLayer6Part21 (.branch (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,w473,inputWord4]) deadLayer6Part22 deadLayer6Part23)) (.branch (packDead [w29,w39,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) (.branch (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w544]) deadLayer6Part24 deadLayer6Part25) (.branch (packDead [w39,w168,inputWord0,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer6Part26 deadLayer6Part27))))) (.branch (packDead [w90,inputWord0,w226,inputWord1,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w335,inputWord2,inputWord3,w490,inputWord5]) (.branch (packDead [w39,inputWord0,inputWord1,w318,inputWord2,inputWord3,inputWord5]) (.branch (packDead [w168,inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer6Part28 (.branch (packDead [inputWord0,w243,w246,inputWord1,inputWord2,inputWord3,inputWord5]) deadLayer6Part29 deadLayer6Part30)) (.branch (packDead [w186,inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord5]) (.branch (packDead [w39,inputWord0,inputWord1,inputWord2,w398,inputWord3,inputWord5]) deadLayer6Part31 deadLayer6Part32) (.branch (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,w469,inputWord5]) deadLayer6Part33 deadLayer6Part34))) (.branch (packDead [w62,inputWord0,inputWord1,w312,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w60,w62,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) deadLayer6Part35 (.branch (packDead [w62,w197,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) deadLayer6Part36 deadLayer6Part37)) (.branch (packDead [w18,w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w62,inputWord0,inputWord1,inputWord2,w398,inputWord4,inputWord5]) deadLayer6Part38 deadLayer6Part39) (.branch (packDead [w90,w119,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5]) deadLayer6Part40 deadLayer6Part41)))) (.branch (packDead [w119,inputWord0,w246,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,w246,inputWord1,w318,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w18,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) deadLayer6Part42 (.branch (packDead [w165,inputWord0,inputWord1,w318,inputWord3,inputWord4,inputWord5]) deadLayer6Part43 deadLayer6Part44)) (.branch (packDead [w109,w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w90,inputWord0,inputWord1,w347,inputWord3,inputWord4,inputWord5]) deadLayer6Part45 deadLayer6Part46) (.branch (packDead [w119,w176,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part47 deadLayer6Part48))) (.branch (packDead [w8,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w143,w168,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w90,w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part49 deadLayer6Part50) (.branch (packDead [w176,w197,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part51 deadLayer6Part52)) (.branch (packDead [w46,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w26,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part53 deadLayer6Part54) (.branch (packDead [w65,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part55 deadLayer6Part56)))))) (.branch (packDead [w90,inputWord0,inputWord1,inputWord3,w473,inputWord4,inputWord5]) (.branch (packDead [w119,inputWord0,w335,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,w222,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w153,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w112,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part57 (.branch (packDead [w133,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part58 deadLayer6Part59)) (.branch (packDead [w182,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w165,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part60 deadLayer6Part61) (.branch (packDead [w200,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part62 deadLayer6Part63))) (.branch (packDead [inputWord0,w265,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,w233,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part64 (.branch (packDead [inputWord0,w250,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part65 deadLayer6Part66)) (.branch (packDead [inputWord0,inputWord1,w309,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w290,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part67 deadLayer6Part68) (.branch (packDead [inputWord0,inputWord1,w313,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part69 deadLayer6Part70)))) (.branch (packDead [w173,inputWord1,inputWord2,w414,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w387,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w347,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part71 (.branch (packDead [inputWord0,inputWord1,inputWord2,w375,inputWord3,inputWord4,inputWord5]) deadLayer6Part72 deadLayer6Part73)) (.branch (packDead [inputWord0,inputWord1,inputWord2,w400,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w90,inputWord0,inputWord1,w398,inputWord3,inputWord4,inputWord5]) deadLayer6Part74 deadLayer6Part75) (.branch (packDead [inputWord0,inputWord1,inputWord2,w412,inputWord3,inputWord4,inputWord5]) deadLayer6Part76 deadLayer6Part77))) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w445,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w420,inputWord3,inputWord4,inputWord5]) deadLayer6Part78 (.branch (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4,inputWord5]) deadLayer6Part79 deadLayer6Part80)) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,w462,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w456,inputWord4,inputWord5]) deadLayer6Part81 deadLayer6Part82) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w466,inputWord4,inputWord5]) deadLayer6Part83 deadLayer6Part84))))) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w556,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w530,inputWord5]) (.branch (packDead [w62,inputWord0,inputWord1,inputWord2,w490,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w476,inputWord4,inputWord5]) deadLayer6Part85 (.branch (packDead [inputWord0,inputWord1,w318,inputWord2,w483,inputWord4,inputWord5]) deadLayer6Part86 deadLayer6Part87)) (.branch (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,w520,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w498,inputWord4,inputWord5]) deadLayer6Part88 deadLayer6Part89) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w528,inputWord5]) deadLayer6Part90 deadLayer6Part91))) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w541,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w532,inputWord5]) deadLayer6Part92 (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w536,inputWord5]) deadLayer6Part93 deadLayer6Part94)) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w550,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w544,inputWord5]) deadLayer6Part95 deadLayer6Part96) (.branch (packDead [inputWord0,inputWord1,w318,inputWord3,inputWord4,w552,inputWord5]) deadLayer6Part97 deadLayer6Part98)))) (.branch (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w588]) (.branch (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w580]) (.branch (packDead [w119,inputWord0,inputWord2,inputWord3,inputWord4,inputWord5,w570]) deadLayer6Part99 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w579]) deadLayer6Part100 deadLayer6Part101)) (.branch (packDead [w90,inputWord0,inputWord1,inputWord3,inputWord4,inputWord5,w584]) (.branch (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w584]) deadLayer6Part102 deadLayer6Part103) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w585]) deadLayer6Part104 deadLayer6Part105))) (.branch (packDead [w197,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w596]) (.branch (packDead [inputWord0,w246,inputWord1,inputWord2,inputWord3,inputWord5,w592]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w588]) deadLayer6Part106 deadLayer6Part107) (.branch (packDead [inputWord0,w262,inputWord2,inputWord3,inputWord4,inputWord5,w592]) deadLayer6Part108 deadLayer6Part109)) (.branch (packDead [w62,w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w358,inputWord3,inputWord4,inputWord5,w596]) deadLayer6Part110 deadLayer6Part111) (.branch (packDead [w176,inputWord0,w234,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part112 deadLayer6Part113)))))))
  | 7 => (.branch (packDead [inputWord0,w257,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w143,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer7Part0 (.branch (packDead [w163,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer7Part1 deadLayer7Part2)) (.branch (packDead [inputWord0,inputWord1,inputWord2,w428,inputWord3,inputWord4,inputWord5]) deadLayer7Part3 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w552,inputWord5]) deadLayer7Part4 deadLayer7Part5)))
  | 8 => deadLayer8Part0
  | _ => .empty

def dead (remaining : ℕ) : Array ℕ :=
  (deadTree remaining).entries.toArray

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

def operations (ws : List Word) : List Op :=
  ws.flatMap fun a => .inv a :: ws.flatMap fun b =>
    if a.toNat ≤ b.toNat then [.meet a b, .join a b] else []

private def dropSets : Op → List (Finset Word)
  | .inv w => [∅, {w}]
  | .meet a b | .join a b => [∅, {a}, {b}, {a, b}]

def dropOptions : Op → List (List Word)
  | .inv w => [[], [w]]
  | .meet a b | .join a b => [[], [a], [b], [a, b]]

def insertSorted (w : Word) : List Word → List Word
  | [] => [w]
  | a :: r => if w.toNat ≤ a.toNat then w :: a :: r else a :: insertSorted w r

def keeps (removed : List Word) : Bool :=
  removed.all fun w => decide (w ≠ hamilton ∧ w ≠ triangle)

def children (remainingChild : ℕ) (ws : List Word) : List (List Word) :=
  (operations ws).flatMap fun op =>
    if op.result ∈ ws ∨ op.result = 0 ∨ op.result = allOnes then []
    else (dropOptions op).filterMap fun removed =>
      if keeps removed && decide (ws.length ≤ remainingChild + 1 + removed.length) then
        some (insertSorted op.result (ws.filter fun w => !removed.contains w))
      else none

private theorem mem_insertSorted (x w : Word) (ws : List Word) :
    x ∈ insertSorted w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    by_cases le : w.toNat ≤ a.toNat
    · simp [insertSorted, le]
    · simp [insertSorted, le, ih, or_left_comm]

private theorem insertSorted_nodup (w : Word) (ws : List Word)
    (nodup : ws.Nodup) (fresh : w ∉ ws) : (insertSorted w ws).Nodup := by
  induction ws with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    rcases List.nodup_cons.mp nodup with ⟨notA, tail⟩
    have h : w ≠ a ∧ w ∉ rest := by simpa using fresh
    by_cases le : w.toNat ≤ a.toNat
    · simpa [insertSorted, le, fresh] using nodup
    · have newNotA : a ∉ insertSorted w rest := by
        rw [mem_insertSorted]
        simp [Ne.symm h.1, notA]
      simpa [insertSorted, le, newNotA] using ih tail h.2

private theorem op_mem {ws : List Word} {op : Op} (available : op.parents ⊆ ws.toFinset) :
    ∃ chosen ∈ operations ws, chosen.parents = op.parents ∧ chosen.result = op.result := by
  cases op with
  | inv a =>
    exact ⟨.inv a, List.mem_flatMap.mpr
      ⟨a, by simpa using available (by simp [Op.parents]), by simp⟩, rfl, rfl⟩
  | meet a b =>
    have ha : a ∈ ws := by simpa using available (by simp [Op.parents])
    have hb : b ∈ ws := by simpa using available (by simp [Op.parents])
    by_cases le : a.toNat ≤ b.toNat
    · exact ⟨.meet a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨b, hb, by simp [le]⟩)⟩, rfl, rfl⟩
    · have reverse : b.toNat ≤ a.toNat := by omega
      exact ⟨.meet b a, List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨a, ha, by simp [reverse]⟩)⟩,
        Finset.pair_comm _ _, BitVec.and_comm _ _⟩
  | join a b =>
    have ha : a ∈ ws := by simpa using available (by simp [Op.parents])
    have hb : b ∈ ws := by simpa using available (by simp [Op.parents])
    by_cases le : a.toNat ≤ b.toNat
    · exact ⟨.join a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨b, hb, by simp [le]⟩)⟩, rfl, rfl⟩
    · have reverse : b.toNat ≤ a.toNat := by omega
      exact ⟨.join b a, List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨a, ha, by simp [reverse]⟩)⟩,
        Finset.pair_comm _ _, BitVec.or_comm _ _⟩

private theorem empty_or_single {removed : Finset Word} {a : Word}
    (h : removed ⊆ {a}) : removed = ∅ ∨ removed = {a} := by
  by_cases ha : a ∈ removed
  · exact Or.inr (Finset.Subset.antisymm h (by simpa using ha))
  · apply Or.inl
    ext x
    constructor
    · intro hx
      have eq : x = a := by simpa using h hx
      exact (ha (eq ▸ hx)).elim
    · simp

private theorem pair_options {removed : Finset Word} {a b : Word}
    (h : removed ⊆ {a, b}) : removed ∈ ([∅, {a}, {b}, {a, b}] : List (Finset Word)) := by
  by_cases ha : a ∈ removed
  · by_cases hb : b ∈ removed
    · have eq : removed = {a, b} := by
        apply Finset.Subset.antisymm h
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · have eq : x = b := by simpa using hx
          simpa [eq] using hb
      simp [eq]
    · have eq : removed = {a} := by
        apply Finset.Subset.antisymm ?_ (by simpa using ha)
        intro x hx
        have e : x = a ∨ x = b := by simpa using h hx
        exact Finset.mem_singleton.mpr (e.resolve_right (fun eq => hb (eq ▸ hx)))
      simp [eq]
  · have single : removed ⊆ {b} := by
      intro x hx
      have e : x = a ∨ x = b := by simpa using h hx
      exact Finset.mem_singleton.mpr (e.resolve_left (fun eq => ha (eq ▸ hx)))
    rcases empty_or_single single with eq | eq <;> simp [eq]

private theorem drop_mem {op : Op} {removed : Finset Word} (removes : removed ⊆ op.parents) :
    removed ∈ dropSets op := by
  cases op with
  | inv a =>
    rcases empty_or_single (a := a) removes with eq | eq <;> simp [dropSets, eq]
  | meet a b => exact pair_options removes
  | join a b => exact pair_options removes

private theorem raw_drops (op : Op) : (dropOptions op).map List.toFinset = dropSets op := by
  cases op <;> simp [dropOptions, dropSets]

private theorem child_mem {remainingChild : ℕ} {ws : List Word} {op : Op} (wsNodup : ws.Nodup)
    (available : op.parents ⊆ ws.toFinset)
    (fresh : op.result ∉ ws.toFinset) (notZero : op.result ≠ 0) (notOnes : op.result ≠ allOnes)
    {removed : Finset Word} (removes : removed ⊆ op.parents) (goalGuard : Disjoint removed goals)
    (capacity : (insert op.result (ws.toFinset \ removed)).card ≤ remainingChild + 2) :
    ∃ next ∈ children remainingChild ws, next.toFinset = insert op.result (ws.toFinset \ removed) := by
  obtain ⟨chosen, inOps, sameParents, sameResult⟩ := op_mem available
  have covered : removed ⊆ chosen.parents := by rwa [sameParents]
  have listed := drop_mem covered
  rw [← raw_drops] at listed
  obtain ⟨discard, listMem, removedEq⟩ := List.mem_map.mp listed
  have guard : keeps discard = true := by
    apply List.all_eq_true.mpr
    intro w hw
    have discardMem : w ∈ removed := removedEq ▸ List.mem_toFinset.mpr hw
    have disj := Finset.disjoint_left.mp goalGuard discardMem
    simpa [goals, not_or] using disj
  have validDrop : ws.length ≤ remainingChild + 1 + discard.length := by
    rw [Finset.card_insert_of_notMem (fun h => fresh (Finset.mem_sdiff.mp h).1)] at capacity
    have balance := Finset.card_sdiff_add_card_eq_card (removes.trans available)
    rw [List.toFinset_card_of_nodup wsNodup] at balance
    have discardCapacity := List.toFinset_card_le discard
    rw [removedEq] at discardCapacity
    omega
  let next := insertSorted op.result (ws.filter fun w => !discard.contains w)
  refine ⟨next, ?_, ?_⟩
  · unfold children
    apply List.mem_flatMap.mpr
    refine ⟨chosen, inOps, ?_⟩
    rw [sameResult]
    have notListed : op.result ∉ ws := by simpa using fresh
    simp only [notListed, notZero, notOnes, or_self, ite_false]
    apply List.mem_filterMap.mpr
    exact ⟨discard, listMem, by simp [guard, validDrop, next]⟩
  · ext w
    simp [next, mem_insertSorted, ← removedEq]

private theorem child_nodup {remainingChild : ℕ} {ws child : List Word} (oldNodup : ws.Nodup)
    (h : child ∈ children remainingChild ws) : child.Nodup := by
  unfold children at h
  obtain ⟨op, _, hn⟩ := List.mem_flatMap.mp h
  split at hn
  · simp at hn
  · rename_i guard
    obtain ⟨removed, _, someEq⟩ := List.mem_filterMap.mp hn
    by_cases permit : (keeps removed && decide (ws.length ≤ remainingChild + 1 + removed.length)) = true
    · simp only [permit, ite_true, Option.some.injEq] at someEq
      subst child
      apply insertSorted_nodup _ _ (oldNodup.filter _)
      intro h
      exact guard (Or.inl (List.mem_filter.mp h).1)
    · simp [permit] at someEq

def packed : List Word → ℕ
  | [] => 0
  | w :: ws => w.toNat + 2^64 * (packed ws + 1)

def unpack : ℕ → ℕ → List Word
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then [] else
      BitVec.ofNat 64 (n % 2^64) :: unpack fuel (n / 2^64 - 1)

theorem unpack_packed (ws : List Word) (fuel : ℕ) (enough : ws.length ≤ fuel) :
    unpack fuel (packed ws) = ws := by
  induction ws generalizing fuel with
  | nil => cases fuel <;> simp [unpack, packed]
  | cons w ws ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have bitSmall : w.toNat < 2^64 := w.isLt
      have nz : w.toNat + 2^64 * (packed ws + 1) ≠ 0 := by omega
      have quotient : (w.toNat + 2^64 * (packed ws + 1)) / 2^64 = packed ws + 1 := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt bitSmall, zero_add]
      have residue : (w.toNat + 2^64 * (packed ws + 1)) % 2^64 = w.toNat := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bitSmall]
      have word : BitVec.ofNat 64 w.toNat = w := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bitSmall]
      simp only [packed, unpack, ite_eq_right nz, quotient, residue, Nat.add_sub_cancel, word]
      rw [ih fuel (by simpa using enough)]

def blocked (remaining : ℕ) (ws : List Word) : Bool :=
  if remaining ≤ 2 then fastPrune remaining ws || !fastTerminal remaining ws
  else fastPrune remaining ws || (deadTree remaining).contains (packed ws)

def validates (remaining key : ℕ) : Bool :=
  let ws := unpack 12 key
  (children (remaining - 1) ws).all (blocked (remaining - 1))

theorem blocked_sound (checked : ∀ r ≤ 8, ∀ key ∈ dead r, validates r key = true)
    {remaining : ℕ} (bound : remaining ≤ 8) {ws : List Word} (nodup : ws.Nodup)
    (trace : Trace remaining ws.toFinset) : blocked remaining ws = false := by
  induction remaining using Nat.strong_induction_on generalizing ws with
  | ind remaining ih =>
    by_cases small : remaining ≤ 2
    · simp [blocked, small, fastPrune_eq, prune_sound nodup trace, fastTerminal_complete remaining ws trace]
    · have notPruned : fastPrune remaining ws = false := by
        rw [fastPrune_eq]
        exact prune_sound nodup trace
      have enough : ws.length ≤ 12 := by
        have cap := trace_capacity trace
        rw [List.toFinset_card_of_nodup nodup] at cap
        omega
      simp only [blocked, small, ite_false, notPruned, Bool.false_or]
      cases result : (deadTree remaining).contains (packed ws)
      · rfl
      · have found : packed ws ∈ dead remaining := by
          simpa [dead] using CatalogueTree.contains_sound result
        have check := checked remaining bound (packed ws) found
        simp only [validates, unpack_packed ws 12 enough] at check
        cases remaining with
        | zero => omega
        | succ r =>
          cases trace with
          | step op available fresh notZero notOnes removed removes keeps tail =>
            obtain ⟨next, member, eq⟩ := child_mem nodup available fresh notZero notOnes
              removes keeps (trace_capacity tail)
            have nextTrace : Trace r next.toFinset := eq.symm ▸ tail
            simp only [Nat.add_sub_cancel] at check
            have good := List.all_eq_true.mp check next member
            have bad := ih r (by omega) (by omega) (child_nodup nodup member) nextTrace
            rw [bad] at good
            exact (Bool.false_ne_true good).elim

def orderedInputs : List Word := RawEight.initial.drop 2

def initialBlocked (remaining : ℕ) : Bool :=
  blocked remaining orderedInputs

theorem no_trace_of_checks (checked : ∀ r ≤ 8, ∀ key ∈ dead r, validates r key = true)
    (initialChecked : ∀ r ≤ 8, initialBlocked r = true)
    (remaining : ℕ) (bound : remaining ≤ 8) (live : Finset Word)
    (subset : live ⊆ initialValues) (trace : Trace remaining live) : False := by
  have liveEq := trace_requires_all_inputs subset trace
  have start : Trace remaining orderedInputs.toFinset := by
    change Trace remaining initialValues
    rw [← liveEq]
    exact trace
  have orderedDistinct : orderedInputs.Nodup := by decide +kernel
  have reject := blocked_sound checked bound orderedDistinct start
  have initial := initialChecked remaining bound
  unfold initialBlocked at initial
  rw [reject] at initial
  exact Bool.false_ne_true initial

end Geometry.Frontier

namespace Geometry.Frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part0 : deadLayer3Part0.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part1 : deadLayer3Part1.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part2 : deadLayer3Part2.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part3 : deadLayer3Part3.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part4 : deadLayer3Part4.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part5 : deadLayer3Part5.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part6 : deadLayer3Part6.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part0 : deadLayer4Part0.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part1 : deadLayer4Part1.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part2 : deadLayer4Part2.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part3 : deadLayer4Part3.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part4 : deadLayer4Part4.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part5 : deadLayer4Part5.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part6 : deadLayer4Part6.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part7 : deadLayer4Part7.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part8 : deadLayer4Part8.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part9 : deadLayer4Part9.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part10 : deadLayer4Part10.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part11 : deadLayer4Part11.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part12 : deadLayer4Part12.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part13 : deadLayer4Part13.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part14 : deadLayer4Part14.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part15 : deadLayer4Part15.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part16 : deadLayer4Part16.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part17 : deadLayer4Part17.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part18 : deadLayer4Part18.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part19 : deadLayer4Part19.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part20 : deadLayer4Part20.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part21 : deadLayer4Part21.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part22 : deadLayer4Part22.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part23 : deadLayer4Part23.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part24 : deadLayer4Part24.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part25 : deadLayer4Part25.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part26 : deadLayer4Part26.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part27 : deadLayer4Part27.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part28 : deadLayer4Part28.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part29 : deadLayer4Part29.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part30 : deadLayer4Part30.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part31 : deadLayer4Part31.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part32 : deadLayer4Part32.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part33 : deadLayer4Part33.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part34 : deadLayer4Part34.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part35 : deadLayer4Part35.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part36 : deadLayer4Part36.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part37 : deadLayer4Part37.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part38 : deadLayer4Part38.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part39 : deadLayer4Part39.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part40 : deadLayer4Part40.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part41 : deadLayer4Part41.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part42 : deadLayer4Part42.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part43 : deadLayer4Part43.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part44 : deadLayer4Part44.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part45 : deadLayer4Part45.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part46 : deadLayer4Part46.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part47 : deadLayer4Part47.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part48 : deadLayer4Part48.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part49 : deadLayer4Part49.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part50 : deadLayer4Part50.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part51 : deadLayer4Part51.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part52 : deadLayer4Part52.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part53 : deadLayer4Part53.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part54 : deadLayer4Part54.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part55 : deadLayer4Part55.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part56 : deadLayer4Part56.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part57 : deadLayer4Part57.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part58 : deadLayer4Part58.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part0 : deadLayer5Part0.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part1 : deadLayer5Part1.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part2 : deadLayer5Part2.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part3 : deadLayer5Part3.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part4 : deadLayer5Part4.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part5 : deadLayer5Part5.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part6 : deadLayer5Part6.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part7 : deadLayer5Part7.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part8 : deadLayer5Part8.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part9 : deadLayer5Part9.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part10 : deadLayer5Part10.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part11 : deadLayer5Part11.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part12 : deadLayer5Part12.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part13 : deadLayer5Part13.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part14 : deadLayer5Part14.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part15 : deadLayer5Part15.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part16 : deadLayer5Part16.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part17 : deadLayer5Part17.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part18 : deadLayer5Part18.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part19 : deadLayer5Part19.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part20 : deadLayer5Part20.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part21 : deadLayer5Part21.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part22 : deadLayer5Part22.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part23 : deadLayer5Part23.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part24 : deadLayer5Part24.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part25 : deadLayer5Part25.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part26 : deadLayer5Part26.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part27 : deadLayer5Part27.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part28 : deadLayer5Part28.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part29 : deadLayer5Part29.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part30 : deadLayer5Part30.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part31 : deadLayer5Part31.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part32 : deadLayer5Part32.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part33 : deadLayer5Part33.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part34 : deadLayer5Part34.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part35 : deadLayer5Part35.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part36 : deadLayer5Part36.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part37 : deadLayer5Part37.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part38 : deadLayer5Part38.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part39 : deadLayer5Part39.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part40 : deadLayer5Part40.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part41 : deadLayer5Part41.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part42 : deadLayer5Part42.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part43 : deadLayer5Part43.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part44 : deadLayer5Part44.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part45 : deadLayer5Part45.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part46 : deadLayer5Part46.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part47 : deadLayer5Part47.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part48 : deadLayer5Part48.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part49 : deadLayer5Part49.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part50 : deadLayer5Part50.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part51 : deadLayer5Part51.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part52 : deadLayer5Part52.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part53 : deadLayer5Part53.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part54 : deadLayer5Part54.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part55 : deadLayer5Part55.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part56 : deadLayer5Part56.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part57 : deadLayer5Part57.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part58 : deadLayer5Part58.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part59 : deadLayer5Part59.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part60 : deadLayer5Part60.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part61 : deadLayer5Part61.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part62 : deadLayer5Part62.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part63 : deadLayer5Part63.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part64 : deadLayer5Part64.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part65 : deadLayer5Part65.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part66 : deadLayer5Part66.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part67 : deadLayer5Part67.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part68 : deadLayer5Part68.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part69 : deadLayer5Part69.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part70 : deadLayer5Part70.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part71 : deadLayer5Part71.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part72 : deadLayer5Part72.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part73 : deadLayer5Part73.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part74 : deadLayer5Part74.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part75 : deadLayer5Part75.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part76 : deadLayer5Part76.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part77 : deadLayer5Part77.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part78 : deadLayer5Part78.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part79 : deadLayer5Part79.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part80 : deadLayer5Part80.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part81 : deadLayer5Part81.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part82 : deadLayer5Part82.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part83 : deadLayer5Part83.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part84 : deadLayer5Part84.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part85 : deadLayer5Part85.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part86 : deadLayer5Part86.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part87 : deadLayer5Part87.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part88 : deadLayer5Part88.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part89 : deadLayer5Part89.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part90 : deadLayer5Part90.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part91 : deadLayer5Part91.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part92 : deadLayer5Part92.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part93 : deadLayer5Part93.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part94 : deadLayer5Part94.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part95 : deadLayer5Part95.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part96 : deadLayer5Part96.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part97 : deadLayer5Part97.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part98 : deadLayer5Part98.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part99 : deadLayer5Part99.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part100 : deadLayer5Part100.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part101 : deadLayer5Part101.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part102 : deadLayer5Part102.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part103 : deadLayer5Part103.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part104 : deadLayer5Part104.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part105 : deadLayer5Part105.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part106 : deadLayer5Part106.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part107 : deadLayer5Part107.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part108 : deadLayer5Part108.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part109 : deadLayer5Part109.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part110 : deadLayer5Part110.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part111 : deadLayer5Part111.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part112 : deadLayer5Part112.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part113 : deadLayer5Part113.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part114 : deadLayer5Part114.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part115 : deadLayer5Part115.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part116 : deadLayer5Part116.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part117 : deadLayer5Part117.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part118 : deadLayer5Part118.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part119 : deadLayer5Part119.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part120 : deadLayer5Part120.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part121 : deadLayer5Part121.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part122 : deadLayer5Part122.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part123 : deadLayer5Part123.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part124 : deadLayer5Part124.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part125 : deadLayer5Part125.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part126 : deadLayer5Part126.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part127 : deadLayer5Part127.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part128 : deadLayer5Part128.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part129 : deadLayer5Part129.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part130 : deadLayer5Part130.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part131 : deadLayer5Part131.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part132 : deadLayer5Part132.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part133 : deadLayer5Part133.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part134 : deadLayer5Part134.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part135 : deadLayer5Part135.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part136 : deadLayer5Part136.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part137 : deadLayer5Part137.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part138 : deadLayer5Part138.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part139 : deadLayer5Part139.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part140 : deadLayer5Part140.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part141 : deadLayer5Part141.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part142 : deadLayer5Part142.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part143 : deadLayer5Part143.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part144 : deadLayer5Part144.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part145 : deadLayer5Part145.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part146 : deadLayer5Part146.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part147 : deadLayer5Part147.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part148 : deadLayer5Part148.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part149 : deadLayer5Part149.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part150 : deadLayer5Part150.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part151 : deadLayer5Part151.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part152 : deadLayer5Part152.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part153 : deadLayer5Part153.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part154 : deadLayer5Part154.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part155 : deadLayer5Part155.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part156 : deadLayer5Part156.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part157 : deadLayer5Part157.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part158 : deadLayer5Part158.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part159 : deadLayer5Part159.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part160 : deadLayer5Part160.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part161 : deadLayer5Part161.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part162 : deadLayer5Part162.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part163 : deadLayer5Part163.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part164 : deadLayer5Part164.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part165 : deadLayer5Part165.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part166 : deadLayer5Part166.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part167 : deadLayer5Part167.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part168 : deadLayer5Part168.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part169 : deadLayer5Part169.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part170 : deadLayer5Part170.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part171 : deadLayer5Part171.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part172 : deadLayer5Part172.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part173 : deadLayer5Part173.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part174 : deadLayer5Part174.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part175 : deadLayer5Part175.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part176 : deadLayer5Part176.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part177 : deadLayer5Part177.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part178 : deadLayer5Part178.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part179 : deadLayer5Part179.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part180 : deadLayer5Part180.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part181 : deadLayer5Part181.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part182 : deadLayer5Part182.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part183 : deadLayer5Part183.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part184 : deadLayer5Part184.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part185 : deadLayer5Part185.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part186 : deadLayer5Part186.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part187 : deadLayer5Part187.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part188 : deadLayer5Part188.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part189 : deadLayer5Part189.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part190 : deadLayer5Part190.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part191 : deadLayer5Part191.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part192 : deadLayer5Part192.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part0 : deadLayer6Part0.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part1 : deadLayer6Part1.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part2 : deadLayer6Part2.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part3 : deadLayer6Part3.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part4 : deadLayer6Part4.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part5 : deadLayer6Part5.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part6 : deadLayer6Part6.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part7 : deadLayer6Part7.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part8 : deadLayer6Part8.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part9 : deadLayer6Part9.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part10 : deadLayer6Part10.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part11 : deadLayer6Part11.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part12 : deadLayer6Part12.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part13 : deadLayer6Part13.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part14 : deadLayer6Part14.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part15 : deadLayer6Part15.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part16 : deadLayer6Part16.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part17 : deadLayer6Part17.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part18 : deadLayer6Part18.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part19 : deadLayer6Part19.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part20 : deadLayer6Part20.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part21 : deadLayer6Part21.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part22 : deadLayer6Part22.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part23 : deadLayer6Part23.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part24 : deadLayer6Part24.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part25 : deadLayer6Part25.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part26 : deadLayer6Part26.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part27 : deadLayer6Part27.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part28 : deadLayer6Part28.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part29 : deadLayer6Part29.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part30 : deadLayer6Part30.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part31 : deadLayer6Part31.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part32 : deadLayer6Part32.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part33 : deadLayer6Part33.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part34 : deadLayer6Part34.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part35 : deadLayer6Part35.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part36 : deadLayer6Part36.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part37 : deadLayer6Part37.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part38 : deadLayer6Part38.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part39 : deadLayer6Part39.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part40 : deadLayer6Part40.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part41 : deadLayer6Part41.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part42 : deadLayer6Part42.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part43 : deadLayer6Part43.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part44 : deadLayer6Part44.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part45 : deadLayer6Part45.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part46 : deadLayer6Part46.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part47 : deadLayer6Part47.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part48 : deadLayer6Part48.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part49 : deadLayer6Part49.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part50 : deadLayer6Part50.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part51 : deadLayer6Part51.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part52 : deadLayer6Part52.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part53 : deadLayer6Part53.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part54 : deadLayer6Part54.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part55 : deadLayer6Part55.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part56 : deadLayer6Part56.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part57 : deadLayer6Part57.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part58 : deadLayer6Part58.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part59 : deadLayer6Part59.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part60 : deadLayer6Part60.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part61 : deadLayer6Part61.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part62 : deadLayer6Part62.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part63 : deadLayer6Part63.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part64 : deadLayer6Part64.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part65 : deadLayer6Part65.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part66 : deadLayer6Part66.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part67 : deadLayer6Part67.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part68 : deadLayer6Part68.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part69 : deadLayer6Part69.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part70 : deadLayer6Part70.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part71 : deadLayer6Part71.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part72 : deadLayer6Part72.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part73 : deadLayer6Part73.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part74 : deadLayer6Part74.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part75 : deadLayer6Part75.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part76 : deadLayer6Part76.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part77 : deadLayer6Part77.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part78 : deadLayer6Part78.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part79 : deadLayer6Part79.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part80 : deadLayer6Part80.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part81 : deadLayer6Part81.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part82 : deadLayer6Part82.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part83 : deadLayer6Part83.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part84 : deadLayer6Part84.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part85 : deadLayer6Part85.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part86 : deadLayer6Part86.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part87 : deadLayer6Part87.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part88 : deadLayer6Part88.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part89 : deadLayer6Part89.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part90 : deadLayer6Part90.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part91 : deadLayer6Part91.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part92 : deadLayer6Part92.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part93 : deadLayer6Part93.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part94 : deadLayer6Part94.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part95 : deadLayer6Part95.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part96 : deadLayer6Part96.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part97 : deadLayer6Part97.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part98 : deadLayer6Part98.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part99 : deadLayer6Part99.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part100 : deadLayer6Part100.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part101 : deadLayer6Part101.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part102 : deadLayer6Part102.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part103 : deadLayer6Part103.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part104 : deadLayer6Part104.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part105 : deadLayer6Part105.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part106 : deadLayer6Part106.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part107 : deadLayer6Part107.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part108 : deadLayer6Part108.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part109 : deadLayer6Part109.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part110 : deadLayer6Part110.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part111 : deadLayer6Part111.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part112 : deadLayer6Part112.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part113 : deadLayer6Part113.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part0 : deadLayer7Part0.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part1 : deadLayer7Part1.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part2 : deadLayer7Part2.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part3 : deadLayer7Part3.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part4 : deadLayer7Part4.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part5 : deadLayer7Part5.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer8Part0 : deadLayer8Part0.all (validates 8) = true := by decide +kernel

theorem checked_layers : ∀ r ≤ 8, (deadTree r).all (validates r) = true := by
  intro r bound
  interval_cases r
  · simp only [deadTree, CatalogueTree.all, Bool.and_true]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer3Part0, checked_deadLayer3Part1, checked_deadLayer3Part2, checked_deadLayer3Part3, checked_deadLayer3Part4, checked_deadLayer3Part5, checked_deadLayer3Part6]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer4Part0, checked_deadLayer4Part1, checked_deadLayer4Part2, checked_deadLayer4Part3, checked_deadLayer4Part4, checked_deadLayer4Part5, checked_deadLayer4Part6, checked_deadLayer4Part7, checked_deadLayer4Part8, checked_deadLayer4Part9, checked_deadLayer4Part10, checked_deadLayer4Part11, checked_deadLayer4Part12, checked_deadLayer4Part13, checked_deadLayer4Part14, checked_deadLayer4Part15, checked_deadLayer4Part16, checked_deadLayer4Part17, checked_deadLayer4Part18, checked_deadLayer4Part19, checked_deadLayer4Part20, checked_deadLayer4Part21, checked_deadLayer4Part22, checked_deadLayer4Part23, checked_deadLayer4Part24, checked_deadLayer4Part25, checked_deadLayer4Part26, checked_deadLayer4Part27, checked_deadLayer4Part28, checked_deadLayer4Part29, checked_deadLayer4Part30, checked_deadLayer4Part31, checked_deadLayer4Part32, checked_deadLayer4Part33, checked_deadLayer4Part34, checked_deadLayer4Part35, checked_deadLayer4Part36, checked_deadLayer4Part37, checked_deadLayer4Part38, checked_deadLayer4Part39, checked_deadLayer4Part40, checked_deadLayer4Part41, checked_deadLayer4Part42, checked_deadLayer4Part43, checked_deadLayer4Part44, checked_deadLayer4Part45, checked_deadLayer4Part46, checked_deadLayer4Part47, checked_deadLayer4Part48, checked_deadLayer4Part49, checked_deadLayer4Part50, checked_deadLayer4Part51, checked_deadLayer4Part52, checked_deadLayer4Part53, checked_deadLayer4Part54, checked_deadLayer4Part55, checked_deadLayer4Part56, checked_deadLayer4Part57, checked_deadLayer4Part58]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer5Part0, checked_deadLayer5Part1, checked_deadLayer5Part2, checked_deadLayer5Part3, checked_deadLayer5Part4, checked_deadLayer5Part5, checked_deadLayer5Part6, checked_deadLayer5Part7, checked_deadLayer5Part8, checked_deadLayer5Part9, checked_deadLayer5Part10, checked_deadLayer5Part11, checked_deadLayer5Part12, checked_deadLayer5Part13, checked_deadLayer5Part14, checked_deadLayer5Part15, checked_deadLayer5Part16, checked_deadLayer5Part17, checked_deadLayer5Part18, checked_deadLayer5Part19, checked_deadLayer5Part20, checked_deadLayer5Part21, checked_deadLayer5Part22, checked_deadLayer5Part23, checked_deadLayer5Part24, checked_deadLayer5Part25, checked_deadLayer5Part26, checked_deadLayer5Part27, checked_deadLayer5Part28, checked_deadLayer5Part29, checked_deadLayer5Part30, checked_deadLayer5Part31, checked_deadLayer5Part32, checked_deadLayer5Part33, checked_deadLayer5Part34, checked_deadLayer5Part35, checked_deadLayer5Part36, checked_deadLayer5Part37, checked_deadLayer5Part38, checked_deadLayer5Part39, checked_deadLayer5Part40, checked_deadLayer5Part41, checked_deadLayer5Part42, checked_deadLayer5Part43, checked_deadLayer5Part44, checked_deadLayer5Part45, checked_deadLayer5Part46, checked_deadLayer5Part47, checked_deadLayer5Part48, checked_deadLayer5Part49, checked_deadLayer5Part50, checked_deadLayer5Part51, checked_deadLayer5Part52, checked_deadLayer5Part53, checked_deadLayer5Part54, checked_deadLayer5Part55, checked_deadLayer5Part56, checked_deadLayer5Part57, checked_deadLayer5Part58, checked_deadLayer5Part59, checked_deadLayer5Part60, checked_deadLayer5Part61, checked_deadLayer5Part62, checked_deadLayer5Part63, checked_deadLayer5Part64, checked_deadLayer5Part65, checked_deadLayer5Part66, checked_deadLayer5Part67, checked_deadLayer5Part68, checked_deadLayer5Part69, checked_deadLayer5Part70, checked_deadLayer5Part71, checked_deadLayer5Part72, checked_deadLayer5Part73, checked_deadLayer5Part74, checked_deadLayer5Part75, checked_deadLayer5Part76, checked_deadLayer5Part77, checked_deadLayer5Part78, checked_deadLayer5Part79, checked_deadLayer5Part80, checked_deadLayer5Part81, checked_deadLayer5Part82, checked_deadLayer5Part83, checked_deadLayer5Part84, checked_deadLayer5Part85, checked_deadLayer5Part86, checked_deadLayer5Part87, checked_deadLayer5Part88, checked_deadLayer5Part89, checked_deadLayer5Part90, checked_deadLayer5Part91, checked_deadLayer5Part92, checked_deadLayer5Part93, checked_deadLayer5Part94, checked_deadLayer5Part95, checked_deadLayer5Part96, checked_deadLayer5Part97, checked_deadLayer5Part98, checked_deadLayer5Part99, checked_deadLayer5Part100, checked_deadLayer5Part101, checked_deadLayer5Part102, checked_deadLayer5Part103, checked_deadLayer5Part104, checked_deadLayer5Part105, checked_deadLayer5Part106, checked_deadLayer5Part107, checked_deadLayer5Part108, checked_deadLayer5Part109, checked_deadLayer5Part110, checked_deadLayer5Part111, checked_deadLayer5Part112, checked_deadLayer5Part113, checked_deadLayer5Part114, checked_deadLayer5Part115, checked_deadLayer5Part116, checked_deadLayer5Part117, checked_deadLayer5Part118, checked_deadLayer5Part119, checked_deadLayer5Part120, checked_deadLayer5Part121, checked_deadLayer5Part122, checked_deadLayer5Part123, checked_deadLayer5Part124, checked_deadLayer5Part125, checked_deadLayer5Part126, checked_deadLayer5Part127, checked_deadLayer5Part128, checked_deadLayer5Part129, checked_deadLayer5Part130, checked_deadLayer5Part131, checked_deadLayer5Part132, checked_deadLayer5Part133, checked_deadLayer5Part134, checked_deadLayer5Part135, checked_deadLayer5Part136, checked_deadLayer5Part137, checked_deadLayer5Part138, checked_deadLayer5Part139, checked_deadLayer5Part140, checked_deadLayer5Part141, checked_deadLayer5Part142, checked_deadLayer5Part143, checked_deadLayer5Part144, checked_deadLayer5Part145, checked_deadLayer5Part146, checked_deadLayer5Part147, checked_deadLayer5Part148, checked_deadLayer5Part149, checked_deadLayer5Part150, checked_deadLayer5Part151, checked_deadLayer5Part152, checked_deadLayer5Part153, checked_deadLayer5Part154, checked_deadLayer5Part155, checked_deadLayer5Part156, checked_deadLayer5Part157, checked_deadLayer5Part158, checked_deadLayer5Part159, checked_deadLayer5Part160, checked_deadLayer5Part161, checked_deadLayer5Part162, checked_deadLayer5Part163, checked_deadLayer5Part164, checked_deadLayer5Part165, checked_deadLayer5Part166, checked_deadLayer5Part167, checked_deadLayer5Part168, checked_deadLayer5Part169, checked_deadLayer5Part170, checked_deadLayer5Part171, checked_deadLayer5Part172, checked_deadLayer5Part173, checked_deadLayer5Part174, checked_deadLayer5Part175, checked_deadLayer5Part176, checked_deadLayer5Part177, checked_deadLayer5Part178, checked_deadLayer5Part179, checked_deadLayer5Part180, checked_deadLayer5Part181, checked_deadLayer5Part182, checked_deadLayer5Part183, checked_deadLayer5Part184, checked_deadLayer5Part185, checked_deadLayer5Part186, checked_deadLayer5Part187, checked_deadLayer5Part188, checked_deadLayer5Part189, checked_deadLayer5Part190, checked_deadLayer5Part191, checked_deadLayer5Part192]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer6Part0, checked_deadLayer6Part1, checked_deadLayer6Part2, checked_deadLayer6Part3, checked_deadLayer6Part4, checked_deadLayer6Part5, checked_deadLayer6Part6, checked_deadLayer6Part7, checked_deadLayer6Part8, checked_deadLayer6Part9, checked_deadLayer6Part10, checked_deadLayer6Part11, checked_deadLayer6Part12, checked_deadLayer6Part13, checked_deadLayer6Part14, checked_deadLayer6Part15, checked_deadLayer6Part16, checked_deadLayer6Part17, checked_deadLayer6Part18, checked_deadLayer6Part19, checked_deadLayer6Part20, checked_deadLayer6Part21, checked_deadLayer6Part22, checked_deadLayer6Part23, checked_deadLayer6Part24, checked_deadLayer6Part25, checked_deadLayer6Part26, checked_deadLayer6Part27, checked_deadLayer6Part28, checked_deadLayer6Part29, checked_deadLayer6Part30, checked_deadLayer6Part31, checked_deadLayer6Part32, checked_deadLayer6Part33, checked_deadLayer6Part34, checked_deadLayer6Part35, checked_deadLayer6Part36, checked_deadLayer6Part37, checked_deadLayer6Part38, checked_deadLayer6Part39, checked_deadLayer6Part40, checked_deadLayer6Part41, checked_deadLayer6Part42, checked_deadLayer6Part43, checked_deadLayer6Part44, checked_deadLayer6Part45, checked_deadLayer6Part46, checked_deadLayer6Part47, checked_deadLayer6Part48, checked_deadLayer6Part49, checked_deadLayer6Part50, checked_deadLayer6Part51, checked_deadLayer6Part52, checked_deadLayer6Part53, checked_deadLayer6Part54, checked_deadLayer6Part55, checked_deadLayer6Part56, checked_deadLayer6Part57, checked_deadLayer6Part58, checked_deadLayer6Part59, checked_deadLayer6Part60, checked_deadLayer6Part61, checked_deadLayer6Part62, checked_deadLayer6Part63, checked_deadLayer6Part64, checked_deadLayer6Part65, checked_deadLayer6Part66, checked_deadLayer6Part67, checked_deadLayer6Part68, checked_deadLayer6Part69, checked_deadLayer6Part70, checked_deadLayer6Part71, checked_deadLayer6Part72, checked_deadLayer6Part73, checked_deadLayer6Part74, checked_deadLayer6Part75, checked_deadLayer6Part76, checked_deadLayer6Part77, checked_deadLayer6Part78, checked_deadLayer6Part79, checked_deadLayer6Part80, checked_deadLayer6Part81, checked_deadLayer6Part82, checked_deadLayer6Part83, checked_deadLayer6Part84, checked_deadLayer6Part85, checked_deadLayer6Part86, checked_deadLayer6Part87, checked_deadLayer6Part88, checked_deadLayer6Part89, checked_deadLayer6Part90, checked_deadLayer6Part91, checked_deadLayer6Part92, checked_deadLayer6Part93, checked_deadLayer6Part94, checked_deadLayer6Part95, checked_deadLayer6Part96, checked_deadLayer6Part97, checked_deadLayer6Part98, checked_deadLayer6Part99, checked_deadLayer6Part100, checked_deadLayer6Part101, checked_deadLayer6Part102, checked_deadLayer6Part103, checked_deadLayer6Part104, checked_deadLayer6Part105, checked_deadLayer6Part106, checked_deadLayer6Part107, checked_deadLayer6Part108, checked_deadLayer6Part109, checked_deadLayer6Part110, checked_deadLayer6Part111, checked_deadLayer6Part112, checked_deadLayer6Part113]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer7Part0, checked_deadLayer7Part1, checked_deadLayer7Part2, checked_deadLayer7Part3, checked_deadLayer7Part4, checked_deadLayer7Part5]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer8Part0]

theorem checked_entries (r : ℕ) (budget : r ≤ 8) (key : ℕ) (found : key ∈ dead r) :
    validates r key = true := by
  exact CatalogueTree.all_eq_true.mp (checked_layers r budget) key (by simpa [dead] using found)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked_initial : ∀ r ≤ 8, initialBlocked r = true := by
  intro r budget
  interval_cases r <;> decide +kernel

theorem no_trace (r : ℕ) (budget : r ≤ 8) (live : Finset Geometry.RawEight.Word)
    (initial : live ⊆ initialValues) (trace : Trace r live) : False :=
  no_trace_of_checks checked_entries checked_initial r budget live initial trace

end Geometry.Frontier

namespace Geometry.Frontier

theorem posted_refutation_if_no_trace
    (no_trace : ∀ k ≤ 8, ∀ live ⊆ initialValues, Trace k live → False) :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1)))) := by
  rintro ⟨C, fanin, size, backwards, i, j, outH, outT⟩
  obtain ⟨code, length, a, b, h, t⟩ := RawEight.circuit_code C fanin size backwards i j outH outT
  obtain ⟨k, live, budget, subset, trace⟩ := trace_of_raw code a b h t
  rw [length] at budget
  exact no_trace k budget live subset trace

end Geometry.Frontier

end PEqualNP.Outside.L_meta_115565

theorem PEqualNP.Outside.L_meta_115565 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1)))) := by
  exact PEqualNP.Outside.L_meta_115565.Geometry.Frontier.posted_refutation_if_no_trace PEqualNP.Outside.L_meta_115565.Geometry.Frontier.no_trace
