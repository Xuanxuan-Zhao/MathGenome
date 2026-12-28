import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ProductPrefixes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.WeylProducts

namespace FourVolumeAnalysis.AN09
open FourVolumeAnalysis.AN09.Specs (singularSeqValue)
open ContinuousLinearMap Module
open ExpandedFA.TraceIdeals.WeylProducts

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : ℕ}

private abbrev Coord (k : ℕ) := EuclideanSpace ℂ (Fin k)

private theorem frame {u : Fin k → H} (hu : Orthonormal ℂ u)
    (b : OrthonormalBasis (Fin k) ℂ (Coord k)) :
    ∃ U : Coord k →ₗᵢ[ℂ] H, ∀ i, U (b i) = u i := by
  let f := b.toBasis.constr ℂ u
  have he : f ∘ b.toBasis = u := funext (b.toBasis.constr_basis ℂ u)
  have hb : Orthonormal ℂ b.toBasis := by rw [b.coe_toBasis]; exact b.orthonormal
  refine ⟨f.isometryOfOrthonormal hb (he.symm ▸ hu : Orthonormal ℂ (f ∘ b.toBasis)), ?_⟩
  intro i
  exact congrFun he i

private theorem coveringFrame {w : Fin k → H} (hw : LinearIndependent ℂ w) :
    ∃ W : Coord k →ₗᵢ[ℂ] H, ∀ i, ∃ x, W x = w i := by
  let M := Submodule.span ℂ (Set.range w)
  have hd : finrank ℂ M = k := (finrank_span_eq_card hw).trans (Fintype.card_fin k)
  let : FiniteDimensional ℂ M := Module.Finite.span_of_finite ℂ (Set.finite_range w)
  let e := ((stdOrthonormalBasis ℂ M).reindex (finCongr hd)).repr.symm
  refine ⟨M.subtypeₗᵢ.comp e.toLinearIsometry, fun i => ?_⟩
  let y : M := ⟨w i, Submodule.subset_span (Set.mem_range_self i)⟩
  obtain ⟨x, hx⟩ := e.surjective y
  exact ⟨x, congrArg Subtype.val hx⟩

private theorem diagonalNorm (b : Basis (Fin k) ℂ (Coord k))
    (F : Coord k →ₗ[ℂ] Coord k) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)
    (h : ∀ i, F (b i) = (s i : ℂ) • b i) :
    ‖F.det‖ = ∏ i ∈ Finset.range k, s i := by
  have he : LinearMap.toMatrix b b F = Matrix.diagonal (fun i : Fin k => (s i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, Basis.repr_self]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  rw [← LinearMap.det_toMatrix b, he, Matrix.det_diagonal, norm_prod,
    ← Fin.prod_univ_eq_prod_range]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs _)]

variable [CompleteSpace H] [CompleteSpace K]

private theorem cancelFrame (U : Coord k →ₗᵢ[ℂ] H) (x : Coord k) :
    adjoint U.toContinuousLinearMap (U x) = x :=
  DFunLike.congr_fun U.adjoint_comp_self x

private theorem compression (T : H →L[ℂ] K) (ht : IsCompactOperator T)
    (U : Coord k →ₗᵢ[ℂ] H) (V : Coord k →ₗᵢ[ℂ] K) :
    ‖((adjoint V.toContinuousLinearMap).comp (T.comp U.toContinuousLinearMap)).toLinearMap.det‖ ≤
      ∏ i ∈ Finset.range k, singularSeqValue T i := by
  let F := (adjoint V.toContinuousLinearMap).comp (T.comp U.toContinuousLinearMap)
  have hf : IsCompactOperator F := isCompactOperator_of_locallyCompactSpace_rng F
  have hd : ‖F.toLinearMap.det‖ ≤ ∏ i ∈ Finset.range k, singularSeqValue F i := by
    have h := finiteDet_le_singularProduct F
    change ‖F.toLinearMap.det‖ ≤ ∏ i : Fin (finrank ℂ (Coord k)), singularSeqValue F i at h
    rw [Fin.prod_univ_eq_prod_range, show finrank ℂ (Coord k) = k from finrank_euclideanSpace_fin] at h
    exact h
  refine hd.trans (Finset.prod_le_prod₀ (fun i _ => (singularSeq_properties F hf).1 i) ?_)
  intro i _
  apply (singularSeq_ideal T (adjoint V.toContinuousLinearMap) U.toContinuousLinearMap ht i).trans
  rw [adjoint.norm_map]
  exact mul_le_of_le_one_left (singularSeq_properties T ht |>.1 i)
    ((mul_le_of_le_one_left (norm_nonneg _) V.norm_toContinuousLinearMap_le).trans U.norm_toContinuousLinearMap_le)

theorem productPrefixes : Specs.productPrefixes := by
  intro H K L _ _ _ _ _ _ _ _ _ A B ha hb k _
  have hc : IsCompactOperator (A.comp B) := ha.comp_clm B
  let s := singularSeqValue (A.comp B)
  have hs : ∀ n, 0 ≤ s n := (singularSeq_properties _ hc).1
  by_cases hp : ∀ i : Fin k, 0 < s i
  · obtain ⟨u, v, hu, hv, he, _⟩ := singularPairs _ hc
    let j : Fin k → {n // 0 < s n} := fun i => ⟨i, hp i⟩
    have hj : Function.Injective j := fun _ _ h => Fin.ext (congrArg Subtype.val h)
    let b := EuclideanSpace.basisFun (Fin k) ℂ
    obtain ⟨U, hU⟩ := frame (hu.comp j hj) b
    obtain ⟨V, hV⟩ := frame (hv.comp j hj) b
    let w : Fin k → K := fun i => B (u (j i))
    -- Applying A to the middle family gives nonzero multiples of orthonormal vectors.
    have hw : LinearIndependent ℂ w := by
      apply LinearIndependent.of_comp A.toLinearMap
      let a : Fin k → ℂˣ := fun i => Units.mk0 (s i : ℂ)
        (Complex.ofReal_ne_zero.mpr (hp i).ne')
      have eq : A.toLinearMap ∘ w = a • (v ∘ j) := funext fun i => he (j i)
      rw [eq]
      exact (hv.comp j hj).linearIndependent.units_smul a
    obtain ⟨W, hW⟩ := coveringFrame hw
    let F := (adjoint V.toContinuousLinearMap).comp (A.comp W.toContinuousLinearMap)
    let G := (adjoint W.toContinuousLinearMap).comp (B.comp U.toContinuousLinearMap)
    have diag (i : Fin k) :
        (F.toLinearMap.comp G.toLinearMap) (b.toBasis i) = (s i : ℂ) • b.toBasis i := by
      have mid : W (adjoint W.toContinuousLinearMap (w i)) = w i := by
        obtain ⟨x, hx⟩ := hW i
        rw [← hx, cancelFrame]
      change adjoint V.toContinuousLinearMap
        (A (W (adjoint W.toContinuousLinearMap (B (U (b i)))))) = (s i : ℂ) • b i
      rw [hU]
      change adjoint V.toContinuousLinearMap
        (A (W (adjoint W.toContinuousLinearMap (w i)))) = _
      rw [mid]
      have hi : A (w i) = (s i : ℂ) • V (b i) := by rw [hV]; exact he (j i)
      rw [hi, map_smul, cancelFrame]
    change (∏ i ∈ Finset.range k, s i) ≤ _
    rw [← diagonalNorm b.toBasis _ s hs diag, LinearMap.det_comp, norm_mul,
      Finset.prod_mul_distrib]
    exact mul_le_mul (compression A ha W V) (compression B hb U W) (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => (singularSeq_properties A ha).1 i)
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt) (le_antisymm hi (hs i))]
    exact Finset.prod_nonneg fun n _ =>
      mul_nonneg ((singularSeq_properties A ha).1 n) ((singularSeq_properties B hb).1 n)

end FourVolumeAnalysis.AN09
