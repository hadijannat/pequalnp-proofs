import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68548 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30538994197 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [8, 10]⟩,
      ⟨.or, [9, 12]⟩,
      ⟨.or, [6, 12]⟩,
      ⟨.or, [6, 10]⟩,
      ⟨.and, [0, 14]⟩,
      ⟨.and, [1, 9]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.and, [3, 15]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.and, [20, 13]⟩,
      ⟨.or, [16, 17]⟩,
      ⟨.or, [18, 19]⟩,
      ⟨.or, [21, 22]⟩,
      ⟨.or, [23, 24]⟩], 25⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 14 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 30538994197 (6 * i.val + j.val)
    decide +kernel
