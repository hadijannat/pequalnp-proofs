import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69184 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23691664572 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [8, 10]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [7, 10]⟩,
      ⟨.or, [11, 15]⟩,
      ⟨.or, [6, 11]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.and, [0, 14]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.and, [2, 17]⟩,
      ⟨.and, [3, 9]⟩,
      ⟨.and, [4, 8]⟩,
      ⟨.and, [5, 18]⟩,
      ⟨.or, [19, 20]⟩,
      ⟨.or, [21, 22]⟩,
      ⟨.or, [23, 24]⟩,
      ⟨.or, [25, 26]⟩,
      ⟨.or, [27, 28]⟩], 29⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 18 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 23691664572 (6 * i.val + j.val)
    decide +kernel
