import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69014 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62215166410 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 11]⟩,
      ⟨.or, [8, 10]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.or, [12, 15]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [13, 17]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.or, [12, 19]⟩,
      ⟨.and, [0, 14]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.and, [3, 13]⟩,
      ⟨.and, [4, 18]⟩,
      ⟨.and, [5, 20]⟩,
      ⟨.or, [21, 22]⟩,
      ⟨.or, [23, 24]⟩,
      ⟨.or, [25, 26]⟩,
      ⟨.or, [27, 28]⟩,
      ⟨.or, [29, 30]⟩], 31⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 20 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 62215166410 (6 * i.val + j.val)
    decide +kernel
