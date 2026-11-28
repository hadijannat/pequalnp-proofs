import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57751 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (281235389 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩,
      ⟨.and, [3, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 1]⟩,
      ⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 12]⟩,
      ⟨.or, [14, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 16]⟩], 17⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
