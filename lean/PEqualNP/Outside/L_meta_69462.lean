import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69462 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26961757345 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [9, 10]⟩,
      ⟨.or, [6, 11]⟩,
      ⟨.or, [7, 10]⟩,
      ⟨.or, [8, 11]⟩,
      ⟨.or, [12, 15]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [8, 17]⟩,
      ⟨.or, [6, 12]⟩,
      ⟨.and, [0, 13]⟩,
      ⟨.and, [1, 14]⟩,
      ⟨.and, [2, 16]⟩,
      ⟨.and, [3, 7]⟩,
      ⟨.and, [4, 18]⟩,
      ⟨.and, [5, 19]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.or, [22, 23]⟩,
      ⟨.or, [24, 25]⟩,
      ⟨.or, [26, 27]⟩,
      ⟨.or, [28, 29]⟩], 30⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 19 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 26961757345 (6 * i.val + j.val)
    decide +kernel
