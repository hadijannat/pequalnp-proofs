import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69448 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21060709169 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 10]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.or, [11, 12]⟩,
      ⟨.or, [11, 13]⟩,
      ⟨.or, [7, 13]⟩,
      ⟨.or, [8, 10]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [8, 11]⟩,
      ⟨.or, [18, 19]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.and, [0, 14]⟩,
      ⟨.and, [1, 15]⟩,
      ⟨.and, [2, 16]⟩,
      ⟨.and, [3, 17]⟩,
      ⟨.and, [4, 20]⟩,
      ⟨.and, [5, 21]⟩,
      ⟨.or, [22, 23]⟩,
      ⟨.or, [24, 25]⟩,
      ⟨.or, [26, 27]⟩,
      ⟨.or, [28, 29]⟩,
      ⟨.or, [30, 31]⟩], 32⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 21 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 21060709169 (6 * i.val + j.val)
    decide +kernel
