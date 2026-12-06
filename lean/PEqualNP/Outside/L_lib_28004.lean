import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28004_aux

namespace LayerColouring

abbrev Layer := Fin 13 → Fin 3

def delta (a b : Fin 3) : Int :=
  if b = a + 1 then 1 else if a = b + 1 then -1 else 0

theorem square : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    delta a b + delta d a = delta c b + delta d c := by decide +kernel

private theorem opposite : ∀ a b : Fin 3, delta a b = -delta b a := by decide +kernel

private theorem unit : ∀ a b : Fin 3, a ≠ b → delta a b = 1 ∨ delta a b = -1 := by
  decide +kernel

def linked (a b : Layer) : Prop :=
  ∀ i : Fin 13, a i ≠ b (i + 1) ∧ b i ≠ a (i + 1)

def winding (a b : Layer) : Int :=
  ∑ i : Fin 13, (delta (a i) (b (i + 1)) + delta (b i) (a (i + 1)))

private theorem sum_shift (f : Fin 13 → Int) : (∑ i : Fin 13, f (i + 1)) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight (1 : Fin 13)) _ _ (fun _ => rfl)

theorem across (a b c : Layer) (ab : linked a b) (bc : linked b c) :
    winding a b = winding b c := by
  have point (i : Fin 13) :=
    square (a (i + 1)) (b ((i + 1) + 1)) (c (i + 1)) (b i)
      (ab (i + 1)).1 ((bc (i + 1)).2.symm) ((bc i).1.symm) ((ab i).2)
  have total := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl (fun i _ => point i)
  simp only [Finset.sum_add_distrib] at total
  rw [sum_shift (fun i => delta (a i) (b (i + 1))),
    sum_shift (fun i => delta (c i) (b (i + 1)))] at total
  change (∑ i : Fin 13, (delta (a i) (b (i + 1)) + delta (b i) (a (i + 1)))) =
    ∑ i : Fin 13, (delta (b i) (c (i + 1)) + delta (c i) (b (i + 1)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, total, add_comm]

private theorem bottom_nonzero (a : Layer) (h : linked a a) : winding a a ≠ 0 := by
  let indicator (i : Fin 13) : Int := if delta (a i) (a (i + 1)) = 1 then 1 else 0
  have formula (i : Fin 13) : delta (a i) (a (i + 1)) = 2 * indicator i - 1 := by
    rcases unit _ _ (h i).1 with yes | no
    · simp [indicator, yes]
    · simp [indicator, no]
  have total : (∑ i : Fin 13, delta (a i) (a (i + 1))) = 2 * (∑ i, indicator i) - 13 := by
    calc
      _ = ∑ i : Fin 13, (2 * indicator i - 1) := Finset.sum_congr rfl (fun i _ => formula i)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp
  intro zero
  unfold winding at zero
  rw [Finset.sum_add_distrib] at zero
  omega

private theorem cap_zero (a : Layer) (color : Fin 3) : winding a (fun _ => color) = 0 := by
  unfold winding
  rw [Finset.sum_add_distrib, sum_shift (fun i => delta color (a i))]
  have flip : (∑ i : Fin 13, delta (a i) color) = -(∑ i : Fin 13, delta color (a i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => opposite (a i) color)
  rw [flip, neg_add_cancel]

theorem no_colouring (a : Fin 6 → Layer) (cap : Fin 3)
    (base : linked (a 0) (a 0))
    (steps : ∀ i : Fin 5, linked (a i.castSucc) (a i.succ))
    (top : ∀ i : Fin 13, a 5 i ≠ cap) : False := by
  have capLink : linked (a 5) (fun _ => cap) :=
    fun i => ⟨top i, (top (i + 1)).symm⟩
  have h0 := across (a 0) (a 0) (a 1) base (steps 0)
  have h1 := across (a 0) (a 1) (a 2) (steps 0) (steps 1)
  have h2 := across (a 1) (a 2) (a 3) (steps 1) (steps 2)
  have h3 := across (a 2) (a 3) (a 4) (steps 2) (steps 3)
  have h4 := across (a 3) (a 4) (a 5) (steps 3) (steps 4)
  have h5 := across (a 4) (a 5) (fun _ => cap) (steps 4) capLink
  exact bottom_nonzero (a 0) base
    (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (cap_zero _ _)))))))

end LayerColouring

namespace SmallColour

abbrev Edges := List (Nat × Nat)
abbrev Colour := Fin 3

def compatible (edges : Edges) (xs : List Colour) : Bool :=
  edges.all fun e =>
    match xs[e.1]?, xs[e.2]? with
    | some a, some b => a != b
    | _, _ => true

def search (edges : Edges) : Nat → List Colour → Bool
  | 0, xs => compatible edges xs
  | k + 1, xs => compatible edges xs &&
      (List.finRange 3).any (fun c => search edges k (xs ++ [c]))

private theorem read_prefix (f : Nat → Colour) (k n : Nat) (a : Colour)
    (h : ((List.range k).map f)[n]? = some a) : f n = a := by
  by_cases inside : n < k
  · simpa [List.getElem?_map, List.getElem?_range, inside] using h
  · simp [inside] at h

private theorem prefix_compatible (edges : Edges) (f : Nat → Colour)
    (proper : ∀ e ∈ edges, f e.1 ≠ f e.2) (k : Nat) :
    compatible edges ((List.range k).map f) = true := by
  apply List.all_eq_true.mpr
  intro e member
  cases h₁ : ((List.range k).map f)[e.1]? with
  | none => simp
  | some a =>
    cases h₂ : ((List.range k).map f)[e.2]? with
    | none => simp
    | some b =>
      have left := read_prefix f k e.1 a h₁
      have right := read_prefix f k e.2 b h₂
      have different := proper e member
      simpa [left, right] using different

theorem search_complete (edges : Edges) (f : Nat → Colour)
    (proper : ∀ e ∈ edges, f e.1 ≠ f e.2) (remaining k : Nat) :
    search edges remaining ((List.range k).map f) = true := by
  induction remaining generalizing k with
  | zero => exact prefix_compatible edges f proper k
  | succ rem ih =>
    simp only [search, prefix_compatible edges f proper k, Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨f k, List.mem_finRange _, ?_⟩
    simpa [List.range_succ] using ih (k + 1)

theorem not_colouring (edges : Edges) (budget : Nat)
    (checked : search edges budget [] = false) :
    ¬ ∃ f : Nat → Colour, ∀ e ∈ edges, f e.1 ≠ f e.2 := by
  rintro ⟨f, proper⟩
  have accepted := search_complete edges f proper budget 0
  rw [show (List.range 0).map f = [] from rfl, checked] at accepted
  contradiction

end SmallColour

namespace JoinColouring

def graph : List (Nat × Nat) := [(0, 23), (0, 35), (0, 50), (0, 55), (1, 2), (1, 9), (1, 69), (1, 90), (2, 15), (2, 66), (2, 83), (3, 31), (3, 33), (3, 52), (3, 80), (4, 10), (4, 25), (4, 53), (4, 68), (5, 8), (5, 38), (5, 67), (5, 85), (6, 24), (6, 27), (6, 28), (6, 67), (7, 28), (7, 58), (7, 69), (7, 90), (8, 19), (8, 59), (8, 60), (8, 71), (8, 77), (9, 26), (9, 72), (9, 83), (10, 20), (10, 35), (10, 50), (11, 14), (11, 36), (11, 37), (11, 75), (12, 27), (12, 32), (12, 62), (12, 89), (13, 16), (13, 23), (13, 35), (13, 79), (14, 47), (14, 48), (14, 62), (15, 29), (15, 86), (15, 90), (16, 22), (16, 58), (16, 85), (17, 24), (17, 47), (17, 84), (17, 87), (18, 25), (18, 26), (18, 45), (18, 46), (18, 49), (18, 53), (18, 56), (18, 57), (18, 64), (18, 66), (18, 70), (18, 74), (18, 83), (19, 33), (19, 52), (19, 78), (20, 34), (20, 51), (20, 68), (21, 28), (21, 58), (21, 67), (21, 85), (22, 30), (22, 43), (22, 79), (23, 38), (23, 85), (24, 76), (24, 77), (25, 42), (26, 73), (27, 76), (27, 88), (28, 88), (29, 40), (29, 66), (29, 70), (30, 58), (30, 86), (30, 90), (31, 54), (31, 78), (31, 82), (32, 39), (32, 72), (32, 88), (33, 63), (33, 81), (34, 48), (34, 62), (34, 89), (35, 51), (36, 43), (36, 48), (36, 79), (37, 40), (37, 41), (37, 43), (38, 55), (38, 59), (39, 42), (39, 73), (39, 89), (40, 44), (40, 86), (41, 44), (41, 61), (41, 75), (42, 45), (42, 68), (43, 86), (44, 56), (44, 70), (45, 73), (46, 61), (46, 65), (47, 75), (47, 76), (48, 51), (49, 54), (49, 65), (50, 53), (50, 64), (51, 79), (52, 60), (52, 82), (54, 57), (54, 84), (55, 64), (55, 74), (56, 61), (57, 59), (59, 74), (60, 63), (60, 81), (61, 87), (62, 76), (63, 71), (63, 78), (65, 84), (65, 87), (67, 77), (68, 89), (69, 72), (69, 88), (71, 80), (71, 82), (72, 73), (75, 87), (77, 84), (78, 80), (80, 81), (81, 82)]

private def smallEdges : List (Nat × Nat) := [(0, 1), (0, 4), (0, 5), (0, 10), (1, 2), (1, 8), (1, 12), (2, 3), (2, 6), (2, 9), (3, 4), (3, 5), (3, 8), (4, 7), (4, 11), (5, 6), (5, 12), (6, 7), (6, 11), (7, 8), (7, 9), (8, 10), (9, 10), (9, 12), (10, 11), (11, 12)]
private def smallVertex (i : Nat) : Nat := ([3, 31, 8, 19, 33, 52, 60, 63, 78, 71, 80, 81, 82] : List Nat).getD i 0

private def layerVertex : Fin 6 → Fin 13 → Nat :=
  ![![6, 27, 76, 62, 14, 48, 36, 79, 22, 16, 58, 21, 28], ![88, 24, 12, 47, 34, 11, 51, 43, 13, 30, 85, 7, 67], ![77, 32, 17, 89, 75, 20, 37, 35, 86, 23, 90, 5, 69], ![72, 84, 39, 87, 68, 41, 10, 40, 0, 15, 38, 1, 8], ![54, 73, 65, 42, 61, 4, 44, 50, 29, 55, 2, 59, 9], ![26, 49, 45, 46, 25, 56, 53, 70, 64, 66, 74, 83, 57]]

private abbrev edgeIn (edges : List (Nat × Nat)) (a b : Nat) : Prop :=
  (a, b) ∈ edges ∨ (b, a) ∈ edges

private def leftRestored := (8, 31) :: graph
private def rightRestored := (8, 54) :: graph

private theorem smallIncidence :
    smallEdges.all (fun e => decide (edgeIn leftRestored (smallVertex e.1) (smallVertex e.2))) =
      true := by decide +kernel

private theorem bottomIncidence : ∀ i : Fin 13,
    edgeIn rightRestored (layerVertex 0 i) (layerVertex 0 (i + 1)) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem layerIncidence : ∀ (r : Fin 5) (i : Fin 13),
    edgeIn rightRestored (layerVertex r.castSucc i) (layerVertex r.succ (i + 1)) ∧
      edgeIn rightRestored (layerVertex r.succ i) (layerVertex r.castSucc (i + 1)) := by
  decide +kernel

private theorem capIncidence : ∀ i : Fin 13,
    edgeIn rightRestored (layerVertex 5 i) 18 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallImpossible : SmallColour.search smallEdges 13 [] = false := by
  decide +kernel

private theorem edge_colors (colour : Nat → Fin 3) (edges : List (Nat × Nat))
    (proper : ∀ e ∈ edges, colour e.1 ≠ colour e.2) {u v : Nat} (has : edgeIn edges u v) :
    colour u ≠ colour v := by
  rcases has with uv | vu
  · exact proper _ uv
  · exact (proper _ vu).symm

theorem no_colouring : ¬ ∃ colour : Nat → Fin 3, ∀ e ∈ graph, colour e.1 ≠ colour e.2 := by
  rintro ⟨colour, proper⟩
  have leftEq : colour 8 = colour 31 := by
    by_contra different
    have leftProper : ∀ e ∈ leftRestored, colour e.1 ≠ colour e.2 := by
      intro e member
      rcases List.mem_cons.mp member with rfl | member
      · exact different
      · exact proper e member
    apply SmallColour.not_colouring smallEdges 13 smallImpossible
    refine ⟨fun i => colour (smallVertex i), ?_⟩
    intro e member
    exact edge_colors colour leftRestored leftProper
      (of_decide_eq_true (List.all_eq_true.mp smallIncidence e member))
  have rightEq : colour 8 = colour 54 := by
    by_contra different
    have rightProper : ∀ e ∈ rightRestored, colour e.1 ≠ colour e.2 := by
      intro e member
      rcases List.mem_cons.mp member with rfl | member
      · exact different
      · exact proper e member
    let a (r : Fin 6) (i : Fin 13) := colour (layerVertex r i)
    have separated {u v} := edge_colors colour rightRestored rightProper (u := u) (v := v)
    exact LayerColouring.no_colouring a (colour 18)
      (fun i => ⟨separated (bottomIncidence i), separated (bottomIncidence i)⟩)
      (fun r i => ⟨separated (layerIncidence r i).1, separated (layerIncidence r i).2⟩)
      (fun i => separated (capIncidence i))
  exact proper (31, 54) (by decide +kernel) (leftEq.symm.trans rightEq)

end JoinColouring

end PEqualNP.Outside.L_lib_28004_aux

theorem PEqualNP.Outside.L_lib_28004 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 23), (0, 35), (0, 50), (0, 55), (1, 2), (1, 9), (1, 69), (1, 90), (2, 15), (2, 66), (2, 83), (3, 31), (3, 33), (3, 52), (3, 80), (4, 10), (4, 25), (4, 53), (4, 68), (5, 8), (5, 38), (5, 67), (5, 85), (6, 24), (6, 27), (6, 28), (6, 67), (7, 28), (7, 58), (7, 69), (7, 90), (8, 19), (8, 59), (8, 60), (8, 71), (8, 77), (9, 26), (9, 72), (9, 83), (10, 20), (10, 35), (10, 50), (11, 14), (11, 36), (11, 37), (11, 75), (12, 27), (12, 32), (12, 62), (12, 89), (13, 16), (13, 23), (13, 35), (13, 79), (14, 47), (14, 48), (14, 62), (15, 29), (15, 86), (15, 90), (16, 22), (16, 58), (16, 85), (17, 24), (17, 47), (17, 84), (17, 87), (18, 25), (18, 26), (18, 45), (18, 46), (18, 49), (18, 53), (18, 56), (18, 57), (18, 64), (18, 66), (18, 70), (18, 74), (18, 83), (19, 33), (19, 52), (19, 78), (20, 34), (20, 51), (20, 68), (21, 28), (21, 58), (21, 67), (21, 85), (22, 30), (22, 43), (22, 79), (23, 38), (23, 85), (24, 76), (24, 77), (25, 42), (26, 73), (27, 76), (27, 88), (28, 88), (29, 40), (29, 66), (29, 70), (30, 58), (30, 86), (30, 90), (31, 54), (31, 78), (31, 82), (32, 39), (32, 72), (32, 88), (33, 63), (33, 81), (34, 48), (34, 62), (34, 89), (35, 51), (36, 43), (36, 48), (36, 79), (37, 40), (37, 41), (37, 43), (38, 55), (38, 59), (39, 42), (39, 73), (39, 89), (40, 44), (40, 86), (41, 44), (41, 61), (41, 75), (42, 45), (42, 68), (43, 86), (44, 56), (44, 70), (45, 73), (46, 61), (46, 65), (47, 75), (47, 76), (48, 51), (49, 54), (49, 65), (50, 53), (50, 64), (51, 79), (52, 60), (52, 82), (54, 57), (54, 84), (55, 64), (55, 74), (56, 61), (57, 59), (59, 74), (60, 63), (60, 81), (61, 87), (62, 76), (63, 71), (63, 78), (65, 84), (65, 87), (67, 77), (68, 89), (69, 72), (69, 88), (71, 80), (71, 82), (72, 73), (75, 87), (77, 84), (78, 80), (80, 81), (81, 82)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E equal
  subst E
  exact PEqualNP.Outside.L_lib_28004_aux.JoinColouring.no_colouring
