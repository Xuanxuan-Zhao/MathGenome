import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Geometry

noncomputable section

open Set

namespace YeChenExp

abbrev PuzzleBoundary : Specs.YeChenExp.CPuzzleDef.PuzzleBoundary_type :=
  Specs.YeChenExp.CPuzzleDef.PuzzleBoundary

abbrev puzzleBoundaryAt : Specs.YeChenExp.CPuzzleDef.puzzleBoundaryAt_type :=
  Specs.YeChenExp.CPuzzleDef.puzzleBoundaryAt

abbrev PuzzlePieceDefined : Specs.YeChenExp.CPuzzleDef.PuzzlePieceDefined_type :=
  Specs.YeChenExp.CPuzzleDef.PuzzlePieceDefined

abbrev puzzlePiece : Specs.YeChenExp.CPuzzleDef.puzzlePiece_type :=
  Specs.YeChenExp.CPuzzleDef.puzzlePiece

abbrev centralPiece : Specs.YeChenExp.CPuzzleDef.centralPiece_type :=
  Specs.YeChenExp.CPuzzleDef.centralPiece

abbrev centralRadius : Specs.YeChenExp.CPuzzleDef.centralRadius_type :=
  Specs.YeChenExp.CPuzzleDef.centralRadius

abbrev CentralPrefix : Specs.YeChenExp.CPuzzleDef.CentralPrefix_type :=
  Specs.YeChenExp.CPuzzleDef.CentralPrefix

abbrev CentralOrbitAvoids : Specs.YeChenExp.CPuzzleDef.CentralOrbitAvoids_type :=
  Specs.YeChenExp.CPuzzleDef.CentralOrbitAvoids

abbrev lagPoint : Specs.YeChenExp.CPuzzleDef.lagPoint_type :=
  Specs.YeChenExp.CPuzzleDef.lagPoint

abbrev lagPiece : Specs.YeChenExp.CPuzzleDef.lagPiece_type :=
  Specs.YeChenExp.CPuzzleDef.lagPiece

abbrev PuzzleAdmissible : Specs.YeChenExp.CPuzzleDef.PuzzleAdmissible_type :=
  Specs.YeChenExp.CPuzzleDef.PuzzleAdmissible

abbrev PuzzleActive : Specs.YeChenExp.CPuzzleDef.PuzzleActive_type :=
  Specs.YeChenExp.CPuzzleDef.PuzzleActive

abbrev PuzzlePeriod : Specs.YeChenExp.CPuzzleDef.PuzzlePeriod_type :=
  Specs.YeChenExp.CPuzzleDef.PuzzlePeriod

abbrev leastPeriod : Specs.YeChenExp.CPuzzleDef.leastPeriod_type :=
  Specs.YeChenExp.CPuzzleDef.leastPeriod

abbrev firstReturnTime : Specs.YeChenExp.CPuzzleDef.firstReturnTime_type :=
  Specs.YeChenExp.CPuzzleDef.firstReturnTime

private theorem leastPeriod_mem (c : ℂ) (Γ : Set ℂ) (n : ℕ) :
    leastPeriod c Γ n = n ∨ PuzzlePeriod c Γ n (leastPeriod c Γ n) := by
  classical
  have h : leastPeriod c Γ n ∈ insert n ((Finset.range n).filter (PuzzlePeriod c Γ n)) :=
    Finset.min'_mem _ _
  rcases Finset.mem_insert.mp h with heq | hperiod
  · exact Or.inl heq
  · exact Or.inr (Finset.mem_filter.mp hperiod).2

theorem leastPeriod_spec (c : ℂ) (Γ : Set ℂ) (n : ℕ)
    (_hn : 1 ≤ n) (_hprefix : CentralPrefix c Γ (n - 1)) :
    (leastPeriod c Γ n = n ∨ PuzzlePeriod c Γ n (leastPeriod c Γ n)) ∧
      leastPeriod c Γ n ≤ n ∧
      ∀ s, PuzzlePeriod c Γ n s → leastPeriod c Γ n ≤ s := by
  classical
  let S := insert n ((Finset.range n).filter (PuzzlePeriod c Γ n))
  have hnS : n ∈ S := Finset.mem_insert_self _ _
  refine ⟨leastPeriod_mem c Γ n, Finset.min'_le S n hnS, ?_⟩
  intro s hs
  exact Finset.min'_le S s (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs.2.1, hs⟩))

theorem leastPeriod_one (c : ℂ) (Γ : Set ℂ) : leastPeriod c Γ 1 = 1 := by
  rcases leastPeriod_mem c Γ 1 with h | h
  · exact h
  · exact (Nat.not_lt_of_ge h.1 h.2.1).elim

theorem firstReturnTime_eq_nat (c : ℂ) (Γ : Set ℂ) (m s : ℕ)
    (_hm : PuzzlePieceDefined c Γ m 0) :
    firstReturnTime c Γ m = (s : ℕ∞) ↔
      (1 ≤ s ∧ a c s ∈ centralPiece c Γ m) ∧
      ∀ t, 1 ≤ t → a c t ∈ centralPiece c Γ m → s ≤ t := by
  change (⨅ t : {t : ℕ // 1 ≤ t ∧ a c t ∈ centralPiece c Γ m}, (t.val : ℕ∞)) =
    (s : ℕ∞) ↔ _
  rw [ENat.iInf_eq_natCast_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, hmin⟩
    have hts : t.val = s := by exact_mod_cast ht
    refine ⟨hts ▸ t.property, ?_⟩
    intro u hu hmem
    exact_mod_cast hmin ⟨u, hu, hmem⟩
  · rintro ⟨hs, hmin⟩
    refine ⟨⟨⟨s, hs⟩, rfl⟩, ?_⟩
    intro t
    exact_mod_cast hmin t.val t.property.1 t.property.2

theorem firstReturnTime_eq_top (c : ℂ) (Γ : Set ℂ) (m : ℕ)
    (_hm : PuzzlePieceDefined c Γ m 0) :
    firstReturnTime c Γ m = ⊤ ↔
      ∀ t, 1 ≤ t → a c t ∉ centralPiece c Γ m := by
  change (⨅ t : {t : ℕ // 1 ≤ t ∧ a c t ∈ centralPiece c Γ m}, (t.val : ℕ∞)) = ⊤ ↔ _
  rw [ENat.iInf_natCast_eq_top]
  exact ⟨fun h t ht hmem => h.false ⟨t, ht, hmem⟩, fun h =>
    ⟨fun t => h t.val t.property.1 t.property.2⟩⟩

end YeChenExp
