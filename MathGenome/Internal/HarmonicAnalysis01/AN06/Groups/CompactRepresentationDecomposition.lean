import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactRepresentationDecomposition
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactRepresentationAveraging
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Order.Zorn

namespace AN06.Groups.CompactRepresentationDecomposition

open scoped InnerProductSpace

universe u v

variable {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem action_one (ρ : UnitaryRepresentation G V) (v : V) : ρ 1 v = v := by
  simp

private theorem action_mul (ρ : UnitaryRepresentation G V) (g h : G) (v : V) :
    ρ (g * h) v = ρ g (ρ h v) := by
  rw [map_mul]
  rfl

/-- Restriction to an invariant subspace, with inverse given by the inverse group element. -/
private def restrictRepresentation (ρ : UnitaryRepresentation G V) (W : Submodule ℂ V)
    (hW : ρ.IsInvariant W) : UnitaryRepresentation G W := by
  let f (g : G) : W →ₗᵢ[ℂ] W :=
    { toLinearMap := (ρ g).toLinearEquiv.toLinearMap.restrict (hW g)
      norm_map' := fun w => (ρ g).norm_map (w : V) }
  let e (g : G) : W ≃ₗᵢ[ℂ] W :=
    LinearIsometryEquiv.ofLinearIsometry (f g) (f g⁻¹).toLinearMap
      (by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        change ρ g (ρ g⁻¹ (w : V)) = w
        rw [← action_mul, mul_inv_cancel, action_one])
      (by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        change ρ g⁻¹ (ρ g (w : V)) = w
        rw [← action_mul, inv_mul_cancel, action_one])
  refine { toMonoidHom := { toFun := e, map_one' := ?_, map_mul' := ?_ }
           continuous_orbit := ?_ }
  · apply LinearIsometryEquiv.ext
    intro w
    exact Subtype.ext (action_one ρ w)
  · intro g h
    apply LinearIsometryEquiv.ext
    intro w
    exact Subtype.ext (action_mul ρ g h w)
  · intro w
    exact (ρ.continuous_orbit (w : V)).subtype_mk (fun g => hW g w w.property)

private theorem restrictRepresentation_apply (ρ : UnitaryRepresentation G V)
    {W : Submodule ℂ V} (hW : ρ.IsInvariant W) (g : G) (w : W) :
    (restrictRepresentation ρ W hW g w : V) = ρ g w := rfl

private theorem invariant_map_subtype (ρ : UnitaryRepresentation G V)
    {W : Submodule ℂ V} (hW : ρ.IsInvariant W) {U : Submodule ℂ W}
    (hU : (restrictRepresentation ρ W hW).IsInvariant U) :
    ρ.IsInvariant (U.map W.subtype) := by
  intro g v hv
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
  exact ⟨restrictRepresentation ρ W hW g w, hU g w hw, rfl⟩

private theorem invariant_orthogonal (ρ : UnitaryRepresentation G V)
    {W : Submodule ℂ V} (hW : ρ.IsInvariant W) : ρ.IsInvariant Wᗮ := by
  intro g v hv
  apply (W.mem_orthogonal _).mpr
  intro w hw
  have h := (W.mem_orthogonal v).mp hv (ρ g⁻¹ w) (hW _ _ hw)
  calc
    ⟪w, ρ g v⟫_ℂ = ⟪ρ g (ρ g⁻¹ w), ρ g v⟫_ℂ := by
      rw [← action_mul, mul_inv_cancel, action_one]
    _ = ⟪ρ g⁻¹ w, v⟫_ℂ := (ρ g).inner_map_map _ _
    _ = 0 := h

section Compact

open CompactRepresentationAveraging

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [CompleteSpace V]

private theorem exists_finiteDimensional_invariant (ρ : UnitaryRepresentation G V)
    (v : V) (hv : v ≠ 0) :
    ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ ρ.IsInvariant W ∧ FiniteDimensional ℂ W := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let A := haarAverage ρ v
  have hA : A ≠ 0 := haarAverage_ne_zero ρ v hv
  have hAc : IsCompactOperator (A : V → V) := haarAverage_isCompactOperator ρ v
  have hAs : A.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (haarAverage_isSelfAdjoint ρ v)
  have hex : ∃ μ : ℂ, Module.End.HasEigenvalue A.toLinearMap μ ∧ μ ≠ 0 := by
    by_contra! h
    exact hA ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hAc hAs).mp h)
  obtain ⟨μ, hμ, hμ0⟩ := hex
  refine ⟨Module.End.eigenspace A.toLinearMap μ, hμ, ?_,
    ContinuousLinearMap.finite_dimensional_eigenspace hAc μ hμ0⟩
  intro g w hw
  have hAw : A w = μ • w := Module.End.mem_eigenspace_iff.mp hw
  apply Module.End.mem_eigenspace_iff.mpr
  change A (ρ g w) = μ • ρ g w
  rw [show A (ρ g w) = ρ g (A w) from haarAverage_commutes ρ v g w, hAw, map_smul]

/-- Within a nonzero closed invariant subspace, choose a finite-dimensional invariant
subspace of least positive dimension. -/
private theorem exists_irreducible_le (ρ : UnitaryRepresentation G V)
    {K : Submodule ℂ V} (hK : ρ.IsInvariant K) (hcK : IsClosed (K : Set V)) (hnK : K ≠ ⊥) :
    ∃ (W : Submodule ℂ V) (hWi : ρ.IsInvariant W),
      W ≤ K ∧ W ≠ ⊥ ∧ FiniteDimensional ℂ W ∧
        (restrictRepresentation ρ W hWi).IsIrreducible := by
  classical
  let : CompleteSpace K := hcK.completeSpace_coe
  let : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hnK
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  obtain ⟨U, hU0, hUi, hUf⟩ :=
    exists_finiteDimensional_invariant (restrictRepresentation ρ K hK) v hv
  let p (n : ℕ) := ∃ W : Submodule ℂ V, W ≤ K ∧ W ≠ ⊥ ∧ ρ.IsInvariant W ∧
    FiniteDimensional ℂ W ∧ Module.finrank ℂ W = n
  have hex : ∃ n, p n := by
    let W := U.map K.subtype
    refine ⟨Module.finrank ℂ W, W, ?_, ?_, invariant_map_subtype ρ hK hUi, inferInstance, rfl⟩
    · exact K.map_subtype_le U
    · intro h
      apply hU0
      apply Submodule.map_injective_of_injective K.subtype_injective
      simpa [W] using h
  obtain ⟨W, hWK, hW0, hWi, hWf, hdim⟩ := Nat.find_spec hex
  refine ⟨W, hWi, hWK, hW0, hWf, W.nontrivial_iff_ne_bot.mpr hW0, ?_⟩
  intro T _ hTi
  by_cases hT0 : T = ⊥
  · exact Or.inl hT0
  right
  let B := T.map W.subtype
  have hBW : B ≤ W := W.map_subtype_le T
  have hB0 : B ≠ ⊥ := by
    intro h
    apply hT0
    apply Submodule.map_injective_of_injective W.subtype_injective
    simpa [B] using h
  have hBf : FiniteDimensional ℂ B := inferInstance
  have hmin : Nat.find hex ≤ Module.finrank ℂ B :=
    Nat.find_min' hex ⟨B, hBW.trans hWK, hB0, invariant_map_subtype ρ hWi hTi, hBf, rfl⟩
  have hBW' : B = W := Submodule.eq_of_le_of_finrank_le hBW (hdim.trans_le hmin)
  apply Submodule.map_injective_of_injective W.subtype_injective
  exact hBW'.trans W.map_subtype_top.symm

/-- The orthogonal irreducible summands of a strongly continuous compact-group action
have dense algebraic sum. -/
theorem decomposition :
    Specs.AN06.Groups.CompactRepresentationDecomposition.decomposition.{u, v} := by
  intro G V _ _ _ _ _ _ _ _ ρ
  classical
  let good (W : Submodule ℂ V) : Prop :=
    ∃ hW : ρ.IsInvariant W, FiniteDimensional ℂ W ∧
      (restrictRepresentation ρ W hW).IsIrreducible
  let families : Set (Set (Submodule ℂ V)) :=
    {S | (∀ W ∈ S, good W) ∧ S.Pairwise Submodule.IsOrtho}
  obtain ⟨S, hS⟩ := zorn_subset families (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun t ht => Set.subset_sUnion_of_mem ht⟩
    · intro W hW
      obtain ⟨t, ht, hWt⟩ := Set.mem_sUnion.mp hW
      exact (hc ht).1 W hWt
    · intro W hW U hU hne
      obtain ⟨t, ht, hWt⟩ := Set.mem_sUnion.mp hW
      obtain ⟨s, hs, hUs⟩ := Set.mem_sUnion.mp hU
      rcases hchain.total ht hs with hts | hst
      · exact (hc hs).2 (hts hWt) hUs hne
      · exact (hc ht).2 hWt (hst hUs) hne)
  have hSgood : ∀ W ∈ S, good W := hS.prop.1
  have hSortho : S.Pairwise Submodule.IsOrtho := hS.prop.2
  refine ⟨S, ?_, OrthogonalFamily.of_pairwise ?_, ?_⟩
  · intro W
    obtain ⟨hWi, hWf, hWir⟩ := hSgood W.val W.property
    exact ⟨hWf, restrictRepresentation ρ W.val hWi, hWir, restrictRepresentation_apply ρ hWi⟩
  · intro W U hne
    exact hSortho W.property U.property (fun h => hne (Subtype.ext h))
  let M : Submodule ℂ V := ⨆ W : S, W.val
  have hM : ρ.IsInvariant Mᗮ := by
    dsimp only [M]
    rw [← Submodule.iInf_orthogonal]
    intro g v hv
    simp only [Submodule.mem_iInf] at hv ⊢
    intro W
    obtain ⟨hWi, _, _⟩ := hSgood W.val W.property
    exact invariant_orthogonal ρ hWi g v (hv W)
  have hzero : Mᗮ = ⊥ := by
    by_contra hnonzero
    obtain ⟨W, hWi, hWM, hW0, hWf, hWir⟩ :=
      exists_irreducible_le ρ hM M.isClosed_orthogonal hnonzero
    have hOW (U : Submodule ℂ V) (hU : U ∈ S) : W ⟂ U :=
      hWM.trans (Submodule.orthogonal_le (le_iSup (fun U : S => U.val) ⟨U, hU⟩))
    have hins : insert W S ∈ families := by
      refine ⟨?_, hSortho.insert_of_symm fun U hU _ => hOW U hU⟩
      intro U hU
      rcases Set.mem_insert_iff.mp hU with rfl | hU
      · exact ⟨hWi, hWf, hWir⟩
      · exact hSgood U hU
    have hWS : W ∈ S := hS.2 hins (Set.subset_insert W S) (Set.mem_insert W S)
    apply hW0
    have hWortho : W ≤ Wᗮ := hOW W hWS
    exact le_bot_iff.mp (by simpa only [W.inf_orthogonal_eq_bot] using le_inf le_rfl hWortho)
  change M.topologicalClosure = ⊤
  rw [← M.orthogonal_orthogonal_eq_closure, hzero, Submodule.bot_orthogonal_eq_top]

end Compact
end AN06.Groups.CompactRepresentationDecomposition
