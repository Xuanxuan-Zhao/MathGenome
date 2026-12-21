import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRankOneLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.Sl2Model

open scoped Matrix TensorProduct

namespace GeoEleven.C05.CompactRankOneLie

open Specs.GeoEleven.C05.CompactRankOneLie (SU2Lie SL2Lie compactMatrixFormType compactRankOneLieType)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (imaginaryCartan cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace (realCartan)
open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.RealForms (Conjugation one_tmul_injective)
open GeoEleven.Complexification (ofReal conjugation)

noncomputable section

/-- The tangent vector of the diagonal circle in the compact matrix algebra. -/
def diagonal : SU2Lie := Specs.GeoEleven.C05.CompactRankOneLie.diagonal

private def matrixConjugation : Conjugation SL2Lie where
  map :=
    { toFun := fun x => ⟨-star x.val, by
        change Matrix.trace (-star x.val) = 0
        have hx : Matrix.trace x.val = 0 := x.property
        rw [Matrix.trace_neg, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
          hx, star_zero, neg_zero]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change -star (x.val + y.val) = -star x.val + -star y.val
        rw [star_add, neg_add]
      map_smul' := by
        intro r x
        apply Subtype.ext
        change -star (r • x.val) = r • (-star x.val)
        let : StarModule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
          Specs.GeoEleven.IsometryMatrices.realStarModule ℂ _
        rw [star_smul, show star r = r from rfl, smul_neg]
      map_lie' := by
        intro x y
        apply Subtype.ext
        change -star (x.val * y.val - y.val * x.val) =
          (-star x.val) * (-star y.val) - (-star y.val) * (-star x.val)
        simp [sub_eq_add_neg] }
  antilinear := by
    intro z x
    apply Subtype.ext
    change -star (z • x.val) = star z • (-star x.val)
    rw [star_smul, smul_neg]
  involutive := by
    intro x
    apply Subtype.ext
    change -star (-star x.val) = x.val
    simp

private theorem matrixConjugation_E : matrixConjugation.map (sl2_e ℂ) = -sl2_f ℂ := by
  apply Subtype.ext
  change -star (sl2_e ℂ).val = -(sl2_f ℂ).val
  rw [sl2_e_val, sl2_f_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem matrixConjugation_F : matrixConjugation.map (sl2_f ℂ) = -sl2_e ℂ := by
  apply Subtype.ext
  change -star (sl2_f ℂ).val = -(sl2_e ℂ).val
  rw [sl2_f_val, sl2_e_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem matrixConjugation_H : matrixConjugation.map (sl2_h ℂ) = -sl2_h ℂ := by
  apply Subtype.ext
  change -star (sl2_h ℂ).val = -(sl2_h ℂ).val
  rw [sl2_h_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private def fixedMatrixEquiv : SU2Lie ≃ₗ⁅ℝ⁆ matrixConjugation.fixed where
  toFun x := ⟨⟨x.val, x.property.2⟩, Subtype.ext (neg_eq_iff_eq_neg.mpr x.property.1)⟩
  invFun x := ⟨x.val.val, neg_eq_iff_eq_neg.mp (congrArg Subtype.val x.property), x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by intros; rfl

theorem compactMatrixForm : compactMatrixFormType := by
  obtain ⟨b, hb⟩ := GeoEleven.Complexification.fixedComplexification matrixConjugation
  let c := (GeoEleven.Complexification.mapEquiv fixedMatrixEquiv).trans b
  have hc (z : ℂ) (x : SU2Lie) : (c (z ⊗ₜ[ℝ] x)).val = z • x.val := by
    change (b (GeoEleven.Complexification.mapEquiv fixedMatrixEquiv (z ⊗ₜ[ℝ] x))).val = _
    rw [GeoEleven.Complexification.mapEquiv_tmul, hb]
    rfl
  refine ⟨matrixConjugation, c, fun _ => rfl, matrixConjugation_E, matrixConjugation_F,
    matrixConjugation_H, hc, ?_, ?_⟩
  · intro w
    induction w using TensorProduct.inductionOn with
    | tmul z x =>
      apply Subtype.ext
      change -star (c (z ⊗ₜ[ℝ] x)).val = (c (conjugation SU2Lie (z ⊗ₜ[ℝ] x))).val
      rw [GeoEleven.Complexification.conjugation_tmul, hc, hc,
        star_smul, x.property.1, smul_neg, neg_neg]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · apply Subtype.ext
    change (c ((1 : ℂ) ⊗ₜ[ℝ] diagonal)).val = Complex.I • (sl2_h ℂ).val
    rw [hc, one_smul, sl2_h_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal, Specs.GeoEleven.C05.CompactRankOneLie.diagonal]

section Triple

variable {K : Type*} [LieRing K] [LieAlgebra ℂ K]

private def tripleLinear (h e f : K) : SL2Lie →ₗ[ℂ] K where
  toFun x := x.val 0 1 • e + x.val 1 0 • f + x.val 0 0 • h
  map_add' x y := by
    change (x.val 0 1 + y.val 0 1) • e + (x.val 1 0 + y.val 1 0) • f +
      (x.val 0 0 + y.val 0 0) • h = _
    simp only [add_smul]
    abel
  map_smul' z x := by
    change (z * x.val 0 1) • e + (z * x.val 1 0) • f + (z * x.val 0 0) • h =
      z • (x.val 0 1 • e + x.val 1 0 • f + x.val 0 0 • h)
    simp only [smul_smul, smul_add]

@[simp] private theorem tripleLinear_E (h e f : K) : tripleLinear h e f (sl2_e ℂ) = e := by
  change (sl2_e ℂ).val 0 1 • e + (sl2_e ℂ).val 1 0 • f + (sl2_e ℂ).val 0 0 • h = e
  rw [sl2_e_val]
  simp
@[simp] private theorem tripleLinear_F (h e f : K) : tripleLinear h e f (sl2_f ℂ) = f := by
  change (sl2_f ℂ).val 0 1 • e + (sl2_f ℂ).val 1 0 • f + (sl2_f ℂ).val 0 0 • h = f
  rw [sl2_f_val]
  simp
@[simp] private theorem tripleLinear_H (h e f : K) : tripleLinear h e f (sl2_h ℂ) = h := by
  change (sl2_h ℂ).val 0 1 • e + (sl2_h ℂ).val 1 0 • f + (sl2_h ℂ).val 0 0 • h = h
  rw [sl2_h_val]
  simp

private def tripleHom (h e f : K)
    (he : ⁅h, e⁆ = (2 : ℂ) • e) (hf : ⁅h, f⁆ = (-2 : ℂ) • f)
    (hef : ⁅e, f⁆ = h) : SL2Lie →ₗ⁅ℂ⁆ K where
  __ := tripleLinear h e f
  map_lie' := by
    intro x y
    obtain ⟨hem, hfm, hefm⟩ := sl2_relations ℂ
    have ehm : ⁅sl2_e ℂ, sl2_h ℂ⁆ = -((2 : ℂ) • sl2_e ℂ) := by rw [← lie_skew, hem]
    have fhm : ⁅sl2_f ℂ, sl2_h ℂ⁆ = -((-2 : ℂ) • sl2_f ℂ) := by rw [← lie_skew, hfm]
    have fem : ⁅sl2_f ℂ, sl2_e ℂ⁆ = -sl2_h ℂ := by rw [← lie_skew, hefm]
    have eh : ⁅e, h⁆ = -((2 : ℂ) • e) := by rw [← lie_skew, he]
    have fh : ⁅f, h⁆ = -((-2 : ℂ) • f) := by rw [← lie_skew, hf]
    have fe : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
    change tripleLinear h e f ⁅x, y⁆ = ⁅tripleLinear h e f x, tripleLinear h e f y⁆
    conv_lhs => rw [sl2_expansion ℂ x, sl2_expansion ℂ y]
    conv_rhs => rw [sl2_expansion ℂ x, sl2_expansion ℂ y]
    simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul, lie_self,
      hem, hfm, hefm, ehm, fhm, fem, map_zero, map_neg, tripleLinear_E, tripleLinear_F,
      tripleLinear_H, he, hf, hef, eh, fh, fe]

private theorem tripleHom_E (h e f : K) (he hf hef) :
    tripleHom h e f he hf hef (sl2_e ℂ) = e := tripleLinear_E h e f

private theorem tripleHom_F (h e f : K) (he hf hef) :
    tripleHom h e f he hf hef (sl2_f ℂ) = f := tripleLinear_F h e f

private theorem tripleHom_H (h e f : K) (he hf hef) :
    tripleHom h e f he hf hef (sl2_h ℂ) = h := tripleLinear_H h e f

end Triple

set_option backward.isDefEq.respectTransparency false in
theorem compactRankOneLie : compactRankOneLieType := by
  intro L _ _ D _ A C B α e f h hCartan he hf hef hτe hτf hτh
  let p := tripleHom h e f he hf hef
  have pE : p (sl2_e ℂ) = e := tripleHom_E _ _ _ _ _ _
  have pF : p (sl2_f ℂ) = f := tripleHom_F _ _ _ _ _ _
  have pH : p (sl2_h ℂ) = h := tripleHom_H _ _ _ _ _ _
  obtain ⟨σ, b, _, σE, σF, σH, hb, hbσ, hbdiag⟩ := compactMatrixForm
  change conjugation D e = -f at hτe
  change conjugation D f = -e at hτf
  change conjugation D h = -h at hτh
  have hpσ (x : SL2Lie) : conjugation D (p x) = p (σ.map x) := by
    conv_lhs => rw [sl2_expansion ℂ x]
    conv_rhs => rw [sl2_expansion ℂ x]
    simp only [map_add, map_smul, σ.antilinear, GeoEleven.Complexification.conjugation_smul,
      σE, σF, σH, map_neg, pE, pF, pH, hτe, hτf, hτh]
    rfl
  obtain ⟨fixed, hfixed⟩ := GeoEleven.Complexification.fixedEquiv (L := D)
  let m : SU2Lie →ₗ[ℝ] Complexification D :=
    ((p.toLinearMap.comp b.toLinearEquiv.toLinearMap).restrictScalars ℝ).comp
      (ofReal SU2Lie).toLinearMap
  have hm (x : SU2Lie) : m x = p (b (ofReal SU2Lie x)) := rfl
  have m_fixed (x : SU2Lie) : conjugation D (m x) = m x := by
    rw [hm, hpσ, hbσ]
    change p (b (conjugation SU2Lie ((1 : ℂ) ⊗ₜ[ℝ] x))) = _
    rw [GeoEleven.Complexification.conjugation_tmul, map_one]
    rfl
  let k : SU2Lie →ₗ⁅ℝ⁆ (GeoEleven.Complexification.realStructure D).fixed :=
    { toLinearMap := m.codRestrict _ m_fixed
      map_lie' := by
        intro x y
        apply Subtype.ext
        change m ⁅x, y⁆ = ⁅m x, m y⁆
        simp only [hm, LieHom.map_lie, LieEquiv.map_lie] }
  let qD : SU2Lie →ₗ⁅ℝ⁆ D := fixed.symm.toLieHom.comp k
  let q := D.incl.comp qD
  have hqD (x : SU2Lie) : ofReal D (qD x) = m x := by
    rw [← hfixed]
    exact congrArg Subtype.val (fixed.apply_symm_apply (k x))
  have hq (x : SU2Lie) : ofReal L (q x) =
      GeoEleven.Complexification.map D.incl (m x) := by
    rw [← hqD, GeoEleven.Complexification.map_ofReal]
    rfl
  change b (ofReal SU2Lie diagonal) = Complex.I • sl2_h ℂ at hbdiag
  have hdiag : m diagonal = Complex.I • h := by
    rw [hm, hbdiag, map_smul, pH]
  have hc : coroot_value B α.val ∈ imaginaryCartan C := by
    rw [← hCartan]
    exact Submodule.subset_span ⟨α.val, α.property, rfl⟩
  obtain ⟨a, ha⟩ := hc
  have hcoe : h = Complex.I ⊗ₜ[ℝ] (a : D) :=
    (congrArg Subtype.val ha).symm
  have hqDa : qD diagonal = -(a : D) := by
    apply one_tmul_injective
    change ofReal D (qD diagonal) = (1 : ℂ) ⊗ₜ[ℝ] (-(a : D))
    rw [hqD, hdiag, hcoe, TensorProduct.smul_tmul', smul_eq_mul, Complex.I_mul_I,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  refine ⟨p, q, pE, pF, pH, ?_, ?_, ?_⟩
  · intro x y hy
    change ofReal L (q x) = GeoEleven.Complexification.map D.incl (p y)
    rw [hq, hm]
    congr 2
    apply Subtype.ext
    change (b ((1 : ℂ) ⊗ₜ[ℝ] x)).val = y.val
    rw [hb, one_smul, hy]
  · change D.incl (qD diagonal) ∈ A
    rw [hqDa, map_neg]
    exact A.neg_mem a.property
  · change ofReal L (q diagonal) = Complex.I • GeoEleven.Complexification.map D.incl h
    rw [hq, hdiag, map_smul]

end
end GeoEleven.C05.CompactRankOneLie
