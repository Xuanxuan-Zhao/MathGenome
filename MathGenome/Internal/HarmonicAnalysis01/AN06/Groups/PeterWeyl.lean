import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.PeterWeyl
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactContinuousSmoothing
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactRepresentationDecomposition
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.SchurOrthogonality

open MeasureTheory
open scoped ENNReal

namespace AN06.Groups.PeterWeyl

universe u v

open PeterWeylSpecs (Exhaustive RepresentativeCoefficientIndex)
open SchurOrthogonalitySpecs (modelCoefficient)

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private noncomputable abbrev coefficientSpan (G : Type u)
    [TopologicalSpace G] [Group G] : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ (Set.range (compactMatrixCoefficient (G := G)))

private theorem dense_toLp_span {ι : Type v} (f : ι → C(G, ℂ))
    (hf : Dense (Submodule.span ℂ (Set.range f) : Set C(G, ℂ))) :
    Dense (Submodule.span ℂ (Set.range fun i => compactContinuousToLp G 2 (f i)) :
      Set (CompactL2 G)) := by
  let J := compactContinuousToLp G 2
  have hJ : DenseRange J := compactContinuousToLp_denseRange G 2 (by simp)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have h := hJ.topologicalClosure_map_submodule
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hf)
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

/-- Smoothing the dense algebraic sum of right regular summands lands in the
coefficient span. Continuity extends this to its closure. -/
private theorem smoothing_mem_closure (k : C(G, ℂ)) (T : CompactL2 G →L[ℂ] C(G, ℂ))
    (hT : IsCompactSmoothing k T) (f : CompactL2 G) :
    T f ∈ (coefficientSpan G).topologicalClosure := by
  obtain ⟨S, hsummand, _, hdense⟩ :=
    CompactRepresentationDecomposition.decomposition (rightRegular G)
  have hmap : (⨆ W : S, W.val).map T.toLinearMap ≤ coefficientSpan G := by
    rw [Submodule.map_iSup]
    refine iSup_le fun W => ?_
    obtain ⟨hfinite, σ, hirred, hσ⟩ := hsummand W
    let : FiniteDimensional ℂ W.val := hfinite
    have hW : (rightRegular G).IsInvariant W.val := by
      intro a v hv
      change rightRegular G a v ∈ W.val
      rw [← show (σ a ⟨v, hv⟩ : CompactL2 G) = rightRegular G a v from hσ a ⟨v, hv⟩]
      exact (σ a ⟨v, hv⟩).property
    have hrestrict (a : G) (v : W.val) :
        compactRightActionOn (rightRegular G) W.val hW a v = σ a v :=
      Subtype.ext (hσ a v).symm
    have hirred' : IsIrreducible (compactRightActionOn (rightRegular G) W.val hW) := by
      rw [show compactRightActionOn (rightRegular G) W.val hW = fun a v => σ a v
        from funext fun a => funext (hrestrict a)]
      exact hirred
    exact (smoothingIrreducibleImage G k T hT (rightRegular G) (rightRegular_apply_ae G)
      W.val hW hirred').2.2
  have hf : f ∈ (⨆ W : S, W.val).topologicalClosure :=
    hdense.symm ▸ Submodule.mem_top
  exact (Submodule.topologicalClosure_mono hmap)
    (Submodule.topologicalClosure_map T _ (Submodule.mem_map.mpr ⟨f, hf, rfl⟩))

/-- The chosen matrix coefficients have uniformly dense complex span. -/
theorem uniformDensity : PeterWeylSpecs.uniformDensity.{u} := by
  intro G _ _ _ _ _ _ _ f
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨k, _, _, _, _, T, hT, happ⟩ :=
    smoothingApproximation G f (ε / 2) (half_pos hε) Set.univ isOpen_univ (Set.mem_univ 1)
  have hTf : T (compactContinuousToLp G 2 f) ∈ closure (coefficientSpan G : Set C(G, ℂ)) :=
    smoothing_mem_closure _ T hT _
  obtain ⟨q, hq, hqdist⟩ := Metric.mem_closure_iff.mp hTf (ε / 2) (half_pos hε)
  refine ⟨q, hq, ?_⟩
  have hfdist : dist f (T (compactContinuousToLp G 2 f)) ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact happ
  calc
    dist f q ≤ dist f (T (compactContinuousToLp G 2 f)) +
        dist (T (compactContinuousToLp G 2 f)) q := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hfdist hqdist
    _ = ε := add_halves ε

/-- The chosen matrix coefficients have dense complex span in Haar L². -/
theorem l2Density : PeterWeylSpecs.l2Density.{u} := by
  intro G _ _ _ _ _ _ _
  exact dense_toLp_span compactMatrixCoefficient (uniformDensity G)

private theorem hilbertBasis_of_dense_span {ι : Type v} (f : ι → CompactL2 G) (c : ι → ℂ)
    (hf : Dense (Submodule.span ℂ (Set.range f) : Set (CompactL2 G)))
    (hc : ∀ i, c i ≠ 0) (hv : Orthonormal ℂ (fun i => c i • f i)) :
    ∃ b : HilbertBasis ι ℂ (CompactL2 G), ∀ i, b i = c i • f i := by
  let w (i : ι) := c i • f i
  have hle : Submodule.span ℂ (Set.range f) ≤ Submodule.span ℂ (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f i ∈ Submodule.span ℂ (Set.range w)
    have hmem := (Submodule.span ℂ (Set.range w)).smul_mem (c i)⁻¹
      (Submodule.subset_span (Set.mem_range_self i))
    simpa only [w, smul_smul, inv_mul_cancel₀ (hc i), one_smul] using hmem
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range w)).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hf) ▸
      Submodule.topologicalClosure_mono hle
  exact ⟨HilbertBasis.mk hv hsp, congrFun (HilbertBasis.coe_mk hv hsp)⟩

/-- The normalized coefficients are an orthonormal basis of Haar L². -/
theorem hilbertBasis : PeterWeylSpecs.hilbertBasis.{u} := by
  intro G _ _ _ _ _ _ _
  let c (i : CoefficientIndex G) : ℂ := (Real.sqrt (i.1.dim : ℝ) : ℂ)
  let : IsProbabilityMeasure (compactHaarMeasure G) := Haar.compactHaar_probability G
  let : (compactHaarMeasure G).IsHaarMeasure := Haar.compactHaar_isHaarMeasure G
  have hv : Orthonormal ℂ (fun i => compactContinuousToLp G 2 (c i • compactMatrixCoefficient i)) :=
    SchurOrthogonality.orthonormalCoefficients G (compactHaarMeasure G)
  have hc (i : CoefficientIndex G) : c i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr i.1.representative.2.2.1)).ne'
  obtain ⟨b, hb⟩ := hilbertBasis_of_dense_span (fun i =>
    compactContinuousToLp G 2 (compactMatrixCoefficient i)) c (l2Density G) hc
    (by simpa only [map_smul] using hv)
  exact ⟨b, fun i => by simpa only [map_smul] using hb i⟩

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A coefficient of one model is a finite linear combination of the coefficients
of every unitarily equivalent model. -/
private theorem modelCoefficient_mem_of_equivalent {π σ : IrreducibleMatrixModel G}
    (heq : UnitarilyEquivalent π.representation.act σ.representation.act)
    (i j : Fin π.dim) (S : Submodule ℂ C(G, ℂ))
    (hS : ∀ k l, modelCoefficient σ k l ∈ S) : modelCoefficient π i j ∈ S := by
  obtain ⟨U, hU⟩ := heq
  let e := EuclideanSpace.basisFun (Fin π.dim) ℂ
  let b := EuclideanSpace.basisFun (Fin σ.dim) ℂ
  let v := U (e j)
  let ℓ : RepresentationSpace σ.dim →ₗ[ℂ] ℂ :=
    (EuclideanSpace.projₗ i).comp U.symm.toLinearMap
  have hentry (x : G) : modelCoefficient π i j x = ℓ (σ.representation.act x v) := by
    change (π.representation x).val i j = (U.symm (σ.representation.act x (U (e j)))) i
    rw [← hU, U.symm_apply_apply]
    simp [e, MatrixRepresentation.act, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply,
      Matrix.col_apply]
  have hexp : modelCoefficient π i j = ∑ k : Fin σ.dim, ∑ l : Fin σ.dim,
      (v l * ℓ (b k)) • modelCoefficient σ k l := by
    ext x
    rw [hentry]
    let w := σ.representation.act x v
    change ℓ w = _
    have hw : ℓ w = ∑ k : Fin σ.dim, w k * ℓ (b k) := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, smul_eq_mul, b, EuclideanSpace.basisFun_repr]
    rw [hw]
    change _ = (ContinuousMap.evalCLM ℂ x) _
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousMap.evalCLM_apply]
    apply Finset.sum_congr rfl
    intro k _
    change (∑ l : Fin σ.dim, (σ.representation x).val k l * v l) * ℓ (b k) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    change (σ.representation x).val k l * v l * ℓ (b k) =
      (v l * ℓ (b k)) * (σ.representation x).val k l
    ac_rfl
  rw [hexp]
  exact S.sum_mem fun k _ => S.sum_mem fun l _ => S.smul_mem _ (hS k l)

/-- The matrix coefficients of every exhaustive family have uniformly dense span. -/
theorem uniformDensityRepresentatives : PeterWeylSpecs.uniformDensityRepresentatives.{u, v} := by
  intro G _ _ _ _ _ _ _ I rep hrep
  refine (uniformDensity G).mono ?_
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨π, i, j⟩, rfl⟩
  obtain ⟨p, hp⟩ := hrep π.representative
  change modelCoefficient π.representative i j ∈ _
  exact modelCoefficient_mem_of_equivalent hp i j _ fun k l =>
    Submodule.subset_span (Set.mem_range_self (⟨p, k, l⟩ : RepresentativeCoefficientIndex rep))

/-- The matrix coefficients of every exhaustive family have dense span in Haar L². -/
theorem l2DensityRepresentatives : PeterWeylSpecs.l2DensityRepresentatives.{u, v} := by
  intro G _ _ _ _ _ _ _ I rep hrep
  exact dense_toLp_span _ (uniformDensityRepresentatives G I rep hrep)

/-- An exhaustive, pairwise inequivalent family gives the normalized Hilbert basis. -/
theorem hilbertBasisRepresentatives : PeterWeylSpecs.hilbertBasisRepresentatives.{u, v} := by
  intro G _ _ _ _ _ _ _ I rep hrep hinequiv
  let f (i : RepresentativeCoefficientIndex rep) := modelCoefficient (rep i.1) i.2.1 i.2.2
  let c (i : RepresentativeCoefficientIndex rep) : ℂ := (Real.sqrt ((rep i.1).dim : ℝ) : ℂ)
  let : IsProbabilityMeasure (compactHaarMeasure G) := Haar.compactHaar_probability G
  let : (compactHaarMeasure G).IsHaarMeasure := Haar.compactHaar_isHaarMeasure G
  have hv : Orthonormal ℂ (fun i => compactContinuousToLp G 2 (c i • f i)) :=
    SchurOrthogonality.orthonormalRepresentatives G (compactHaarMeasure G) I rep hinequiv
  have hc (i : RepresentativeCoefficientIndex rep) : c i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (rep i.1).2.2.1)).ne'
  obtain ⟨b, hb⟩ := hilbertBasis_of_dense_span (fun i => compactContinuousToLp G 2 (f i)) c
    (l2DensityRepresentatives G I rep hrep) hc (by simpa only [map_smul] using hv)
  exact ⟨b, fun i => by simpa only [map_smul] using hb i⟩

end AN06.Groups.PeterWeyl
