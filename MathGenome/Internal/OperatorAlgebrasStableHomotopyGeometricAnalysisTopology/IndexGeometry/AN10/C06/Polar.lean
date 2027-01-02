import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.Polar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.StarOrder

namespace IndexGeometry.AN10.C06
open IndexGeometry.AN10.Star.Spec ExpandedFA.SpectralMeasure
open PolarDecomposition PolarDecomposition.Spec
open scoped ComplexOrder InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
set_option backward.isDefEq.respectTransparency false

private lemma initial (x : Operator H) :
    star (polarFactor x) * polarFactor x =
      (modulusValue x).range.topologicalClosure.starProjection := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def, polarFactor,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc _
      (rangeIsometry x).toContinuousLinearMap, LinearIsometry.adjoint_comp_self]
  rfl

private lemma support (x p : Operator H) (hp : IsStarProjection p)
    (hr : p.range = (modulusValue x).range.topologicalClosure) :
    Spec.IsSupport (modulusValue x) p := by
  refine ⟨hp, hr, ?_⟩
  let a := modulusValue x
  have ha : a.IsPositive := (modulus_properties ℂ H H x).1
  have hn := ha.isSelfAdjoint.isStarNormal
  obtain ⟨E,hE,_⟩ := NormalPVM.normal_spectral_theorem H a hn
  refine ⟨E,hE,?_⟩
  let B := {z : spectrum ℂ a | (z : ℂ) = 0}
  have hB : MeasurableSet B := measurable_subtype_coe (measurableSet_singleton 0)
  have hb : IsStarProjection (E B) :=
    ⟨by change E B * E B = E B; rw [E.inter B B hB hB, Set.inter_self], E.selfAdjoint B hB⟩
  have he : (E B).range = x.ker := by
    have h := NormalSpectralTests.eigenprojection H a hn E hE 0
    rw [zero_smul, sub_zero] at h
    exact h.trans (modulus_ker x)
  let : CompleteSpace x.ker := x.isClosed_ker.completeSpace_coe
  have hzero : E B = x.ker.starProjection :=
    ContinuousLinearMap.IsStarProjection.ext hb isStarProjection_starProjection
      (he.trans (Submodule.range_starProjection _).symm)
  have hpos : p = x.ker.orthogonal.starProjection :=
    ContinuousLinearMap.IsStarProjection.ext hp isStarProjection_starProjection
      ((hr.trans (modulus_range_closure x)).trans (Submodule.range_starProjection _).symm)
  have hcut : {z : spectrum ℂ a | 0 < (z : ℂ)} = Bᶜ := by
    ext z
    have hz : 0 ≤ (z : ℂ) := spectrum_nonneg_of_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ha) z.property
    exact ⟨fun h => ne_of_gt h, fun h => lt_of_le_of_ne hz (Ne.symm h)⟩
  have hsum : E B + E Bᶜ = 1 := by
    rw [← BorelNormSpectrum.integral_indicator_one E B hB,
      ← BorelNormSpectrum.integral_indicator_one E Bᶜ hB.compl,
      ← E.spectralIntegral_add _ _
        (BorelNormSpectrum.bounded_indicator B hB (BorelNormSpectrum.bounded_const 1))
        (BorelNormSpectrum.bounded_indicator Bᶜ hB.compl (BorelNormSpectrum.bounded_const 1))]
    have hi : B.indicator (fun _ => (1 : ℂ)) + Bᶜ.indicator (fun _ => (1 : ℂ)) =
        (fun _ => 1) := by
      ext z
      by_cases hz : z ∈ B <;> simp [hz]
    rw [hi]
    exact E.spectralIntegral_one
  change p = E {z : spectrum ℂ a | 0 < (z : ℂ)}
  rw [hcut, hpos, Submodule.starProjection_orthogonal', ← hzero, ← hsum, add_sub_cancel_left]

private lemma membership (M : StarSubalgebra ℂ (Operator H)) (hM : C05.Spec.isVonNeumann H M)
    (x : Operator H) (hx : x ∈ M) : modulusValue x ∈ M ∧ polarFactor x ∈ M := by
  have hc (T : Operator H) (hT : T ∈ Set.centralizer (M : Set (Operator H))) :
      Commute T x ∧ Commute T (modulusValue x) := by
    have h : Commute T x := (Set.mem_centralizer_iff.mp hT x hx).symm
    have hs : Commute T (star x) := (Set.mem_centralizer_iff.mp hT _ (star_mem hx)).symm
    exact ⟨h, positiveSqrt_commutes (star x * x) T (hs.mul_right h)⟩
  change modulusValue x ∈ (M : Set (Operator H)) ∧ polarFactor x ∈ (M : Set (Operator H))
  rw [(C05.isVonNeumann_iff_bicommutant H M).mp hM, Set.mem_centralizer_iff,
    Set.mem_centralizer_iff]
  refine ⟨fun T hT => (hc T hT).2.eq, ?_⟩
  intro T hT
  obtain ⟨ht, ha⟩ := hc T hT
  have hv : polarFactor x * modulusValue x = x := polarFactor_comp_modulus x
  apply ext_of_comp_modulus_eq x
  · change T * polarFactor x * modulusValue x = polarFactor x * T * modulusValue x
    rw [mul_assoc, hv, mul_assoc, ha.eq, ← mul_assoc, hv, ht.eq]
  · intro y hy
    have hz : ∀ z, x z = 0 → polarFactor x z = 0 := by
      intro z hz
      change z ∈ (polarFactor x).ker
      rw [polarFactor_ker]
      exact hz
    change T (polarFactor x y) = polarFactor x (T y)
    rw [hz y hy, map_zero]
    apply (hz _ _).symm
    change (x * T) y = 0
    rw [← ht.eq, mul_apply_eq_comp, show x y = 0 from hy, map_zero]

private lemma bound (x p q : Operator H) (hp : IsStarProjection p)
    (hr : p.range = x.range.topologicalClosure) (hq : IsStarProjection q)
    (hx : q * x = x) : p ≤ q := by
  have h : x.range ≤ (q - 1).ker := by
    rintro _ ⟨y,rfl⟩
    change q (x y) - x y = 0
    exact sub_eq_zero.mpr (congrArg (fun T : Operator H => T y) hx)
  have h' : p.range ≤ (q - 1).ker := by
    rw [hr]
    exact x.range.topologicalClosure_minimal h (q - 1).isClosed_ker
  apply (hp.le_iff_mul_eq_right hq).mpr
  ext y
  exact sub_eq_zero.mp (show q (p y) - p y = 0 from h' ⟨y,rfl⟩)

private lemma ker_product (v : Operator H) : (star v * v).ker = v.ker :=
  v.ker_adjoint_comp_self

theorem polarDecomposition : Spec.polarDecomposition.{u} := by
  intro H _ _ _ M hM x hx
  obtain ⟨ha, hv⟩ := membership M hM x hx
  obtain ⟨hpos, hsq, _⟩ := modulus_properties ℂ H H x
  let v := polarFactor x
  have hi : IsStarProjection (star v * v) := by
    unfold v
    rw [initial]
    exact isStarProjection_starProjection
  have hir : (star v * v).range = (modulusValue x).range.topologicalClosure := by
    unfold v
    rw [initial, Submodule.range_starProjection]
  have hreg : v * (star v * v) = v := by
    ext y
    have h : (star v * v) y - y ∈ (star v * v).ker := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (congrArg (fun T : Operator H => T y) hi.isIdempotentElem.eq)
    rw [ker_product, LinearMap.mem_ker, map_sub] at h
    exact sub_eq_zero.mp h
  have hf : IsStarProjection (v * star v) := by
    constructor
    · change v * star v * (v * star v) = v * star v
      rw [← mul_assoc, mul_assoc v (star v) v, hreg]
    · show star (v * star v) = _
      rw [star_mul, star_star]
  have hfr : (v * star v).range = x.range.topologicalClosure := by
    rw [← polarFactor_range]
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      exact ⟨star v y,rfl⟩
    · rintro _ ⟨y,rfl⟩
      refine ⟨v y, ?_⟩
      exact congrArg (fun T : Operator H => T y) hreg
  have hr (y : Operator H) : (modulusValue y).range.topologicalClosure =
      (star y).range.topologicalClosure := by
    rw [modulus_range_closure, ContinuousLinearMap.orthogonal_ker,
      ContinuousLinearMap.star_eq_adjoint]
  have hfs : (v * star v).range = (modulusValue (star x)).range.topologicalClosure := by
    rw [hfr, hr, star_star]
  refine ⟨ha, hpos, hsq, v, hv, (polarFactor_comp_modulus x).symm,
    polarFactor_isPartialIsometry x, support x _ hi hir, ?_, support _ _ hf hfs, hfr, ?_⟩
  · intro w _ hw _ hs
    have he := ContinuousLinearMap.IsStarProjection.ext hs.1 hi (hs.2.1.trans hir.symm)
    have hk : w.ker = v.ker := by rw [← ker_product w, he, ker_product]
    apply ext_of_comp_modulus_eq x
    · exact hw.symm.trans (polarFactor_comp_modulus x).symm
    · intro y hy
      have hy' : y ∈ v.ker := by unfold v; rw [polarFactor_ker]; exact hy
      have hw' : y ∈ w.ker := hk.symm ▸ hy'
      exact (show w y = 0 from hw').trans (show v y = 0 from hy').symm
  · intro p q hp hq he
    have hxp : x * p = x := by
      calc
        _ = q * x * p * p := congrArg (· * p) he
        _ = x := by rw [mul_assoc, hp.isIdempotentElem.eq, ← he]
    have hqx : q * x = x := by
      calc
        _ = q * (q * x * p) := congrArg (q * ·) he
        _ = x := by rw [← mul_assoc, ← mul_assoc, hq.isIdempotentElem.eq, ← he]
    have hpx := congrArg star hxp
    rw [star_mul, hp.isSelfAdjoint.star_eq] at hpx
    exact ⟨bound (star x) _ _ hi (hir.trans (hr x)) hp hpx, bound x _ _ hf hfr hq hqx⟩

end IndexGeometry.AN10.C06
