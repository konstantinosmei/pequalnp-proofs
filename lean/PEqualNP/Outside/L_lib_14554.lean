import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14554 :
    let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
    let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
    ∀ c : Fin 4 → ZMod 3, c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 3 →
      let s0 : ℤ := eSign (c 0) (c 1);
      let s1 : ℤ := eSign (c 1) (c 2);
      let s2 : ℤ := eSign (c 2) (c 3);
      3 * (s0 * s1) + 2 * pDot (c 0) (c 2) = 1 ∧
      3 * (s1 * s2) + 2 * pDot (c 1) (c 3) = 1 ∧
      4 * pDot (c 0) (c 3) = 3 * (s0 * s1 + s1 * s2 + s0 * s2) - 1 ∧
      3 * (s0 * s2) = 4 * pDot (c 0) (c 3) + 2 * pDot (c 0) (c 2) + 2 * pDot (c 1) (c 3) - 1 ∧
      (pDot (c 0) (c 3) = 2 ↔ (s0 = s1 ∧ s1 = s2)) := by
  -- Check the 81 color tuples, including those excluded by adjacent equality.
  have checked :
      let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1
      let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then 1 else -1
      ∀ a b d e : ZMod 3, a ≠ b → b ≠ d → d ≠ e →
        let s0 := eSign a b
        let s1 := eSign b d
        let s2 := eSign d e
        3 * (s0 * s1) + 2 * pDot a d = 1 ∧
        3 * (s1 * s2) + 2 * pDot b e = 1 ∧
        4 * pDot a e = 3 * (s0 * s1 + s1 * s2 + s0 * s2) - 1 ∧
        3 * (s0 * s2) = 4 * pDot a e + 2 * pDot a d + 2 * pDot b e - 1 ∧
        (pDot a e = 2 ↔ (s0 = s1 ∧ s1 = s2)) := by
    decide +kernel
  exact fun c => checked (c 0) (c 1) (c 2) (c 3)
