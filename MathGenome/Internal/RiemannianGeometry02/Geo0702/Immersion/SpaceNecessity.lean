import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.SpaceNecessity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FundamentalData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ModelGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Immersion.SpaceNecessity

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
  P202.GaussWeingartenData
open P202.Geometry
open P202.Geometry.ConnectionForms (section_ext section_add_apply section_neg_apply)
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.SpaceNecessity
open Specs.Geo0702.Immersion.FundamentalData
  (equationsValue shapeValue covariantBValue secondSection)

universe u v w

theorem induced_equations : InducedEquations.{u} := by
  intro n k M _ S g C hC c Q _ F i G
  letI := Q.topology
  letI := (ambientBundle i).space.topology
  letI := G.splitting.orthogonal.right.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  letI := G.splitting.sum.space.topology
  let N := inducedNormalData G
  change equationsValue g C hC N c
  obtain ⟨R₀, hR₀, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  have hConn : Q.connection = G.ambientLeviCivita :=
    LeviCivita.uniqueness Q.metric Q.connection G.ambientLeviCivita Q.leviCivita
      G.isAmbientLeviCivita
  have hR : RepresentsCurvature G.ambientLeviCivita Q.curvature := hConn ▸ Q.represents
  obtain ⟨K, hCN, hB, hA, hGauss, hCodazzi, hRicci⟩ :=
    ImmersionGeometry.ambientEquations G C hC R₀ Q.curvature hR₀ hR
  have hShape (p : M) (ξ : NormalFiber i G.ambientMetric p) (x : TangentSpace S p) :
      shapeValue g N p ξ x = G.shape p ξ x := by
    apply LeviCivita.pairing_ext g p
    intro Y
    exact (FundamentalData.shape_pairing g N p ξ x (Y.val p)).trans
      (G.shape_pairing p ξ x (Y.val p)).symm
  have hTangent (p : M) (x y z : TangentSpace S p) :
      Q.curvature.val (F p) (i.differential p x) (i.differential p y) (i.differential p z) =
        i.differential p (c • (pairing g p y z • x - pairing g p x z • y)) := by
    rw [Geo0702.ModelGeometry.curvature_formula Q.curvature c Q.leviCivita
      Q.represents Q.constant_sectional, G.isometric, G.isometric]
    rw [LeviCivita.tangent_sub_as_add p (pairing g p y z • x) (pairing g p x z • y)]
    simp only [map_smul, map_add]
    exact congrArg (c • ·) (LeviCivita.tangent_sub_as_add (F p) _ _)
  have hNormal (p : M) (x y : TangentSpace S p) (ξ : NormalFiber i G.ambientMetric p) :
      Q.curvature.val (F p) (i.differential p x) (i.differential p y) ξ.val = 0 := by
    have hOrth (v : TangentSpace S p) : pairing Q.metric (F p) (i.differential p v) ξ.val = 0 := by
      change Q.metric.form (F p) (i.differential p v) ξ.val = 0
      rw [← G.ambientForm p]
      exact GaussWeingarten.tangent_normal_orthogonal i (ambientBundle i) G.ambientMetric p v ξ
    rw [Geo0702.ModelGeometry.curvature_formula Q.curvature c Q.leviCivita
      Q.represents Q.constant_sectional, hOrth y, hOrth x]
    simp only [zero_smul, LeviCivita.tangent_sub_as_add (F p), smul_zero, add_zero]
  have hSecond (Y Z : Field S) : K.second Y Z = secondSection N Y Z := by
    apply section_ext
    intro p
    rw [K.second_val, hB]
    rfl
  have hCov (X Y Z : Field S) :
      P202.CurvatureEquationsData.covariantB K X Y Z = covariantBValue C N X Y Z := by
    simp only [P202.CurvatureEquationsData.covariantB, covariantBValue, hCN, hSecond]
    rfl
  have hNormalPair (p : M) (v w : NormalFiber i G.ambientMetric p) :
      G.ambientMetric.form p v.val w.val = G.normalMetric.form p v w :=
    (congrArg (fun a : LinearMap.BilinForm ℝ (TangentSpace Q.manifold (F p)) =>
      a v.val w.val) (G.ambientForm p)).trans (G.normalForm p v w).symm
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z p
    simp only [hShape]
    apply LeviCivita.pairing_ext g p
    intro V
    have he := hGauss X Y Z V p
    simp only [curvatureForm, hR₀ X Y Z p, hTangent, hB] at he
    have ht (x y : TangentSpace S p) :
        G.ambientMetric.form p (i.differential p x) (i.differential p y) = pairing g p x y := by
      rw [G.ambientForm]
      exact G.isometric p x y
    rw [ht] at he
    simp only [hNormalPair] at he
    have hPairSub (a b d : TangentSpace S p) :
        pairing g p (a + b - d) (V.val p) =
          pairing g p a (V.val p) + pairing g p b (V.val p) - pairing g p d (V.val p) := by
      rw [LeviCivita.tangent_sub_as_add p (a + b) d,
        LinearMap.BilinForm.add_left (B := pairing g p) (a + b) ((-1 : ℝ) • d),
        LinearMap.BilinForm.add_left (B := pairing g p) a b,
        LinearMap.BilinForm.smul_left (B := pairing g p) (-1) d, neg_one_mul, sub_eq_add_neg]
    change _ = pairing g p
      (c • (pairing g p (Y.val p) (Z.val p) • X.val p -
        pairing g p (X.val p) (Z.val p) • Y.val p) +
        G.shape p (G.secondFundamental p (Y.val p) (Z.val p)) (X.val p) -
        G.shape p (G.secondFundamental p (X.val p) (Z.val p)) (Y.val p)) (V.val p)
    rw [hPairSub, G.shape_pairing, G.shape_pairing]
    exact he
  · intro X Y Z p
    have he := hCodazzi X Y Z p
    rw [hTangent, hCov, hCov] at he
    have hz : ((G.splitting.iso.equiv p).symm
        (i.differential p (c • (pairing g p (Y.val p) (Z.val p) • X.val p -
          pairing g p (X.val p) (Z.val p) • Y.val p)))).2 = 0 :=
      GaussWeingarten.normalProjection_image i (ambientBundle i) G.ambientMetric G.splitting p _
    rw [hz] at he
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, section_add_apply, section_neg_apply] using he.symm
  · intro X Y ξ η p
    have he := hRicci X Y ξ η p
    have hz := hNormal p (X.val p) (Y.val p) (ξ.val p)
    simp only [hz, LinearMap.BilinForm.zero_left, zero_add, hA,
      P202.CurvatureEquationsData.normalCurvature, hCN, hNormalPair] at he
    simp only [hShape]
    exact he

theorem realized_equations : RealizedEquations.{u,v,w} := by
  intro n k M _ S g C hC c Q hd ι E _ _ _ B D R
  letI := Q.topology
  let G := R.geometry
  letI := (normalSpace R.immersion G.ambientMetric G.splitting).topology
  let N := inducedNormalData G
  let L := isoMorphism (G := G) R.normalIso
  let push := Geo0702.BundleData.mapBundleSection L
  have hPush (s : Section B) (p : M) :
      (push s).val p = R.normalIso.equiv p (s.val p) := rfl
  have hDeriv (X : Field S) (s : Section B) :
      N.connection.cov X (push s) = push (D.connection.cov X s) :=
    R.intertwines X s
  have hSecond (Y Z : Field S) : push (secondSection D Y Z) = secondSection N Y Z := by
    apply section_ext
    intro p
    exact R.preservesForm p (Y.val p) (Z.val p)
  have hSub (s t : Section B) : push (s - t) = push s - push t := by
    apply section_ext
    intro p
    simp only [hPush, sub_eq_add_neg, section_add_apply, section_neg_apply, map_add, map_neg]
  have hCov (X Y Z : Field S) :
      push (covariantBValue C D X Y Z) = covariantBValue C N X Y Z := by
    simp only [covariantBValue, hSub, ← hDeriv, hSecond]
  have hCurv (X Y : Field S) (ξ : Section B) :
      push (P202.CurvatureEquationsData.bundleCurvature D.connection X Y ξ) =
        P202.CurvatureEquationsData.bundleCurvature N.connection X Y (push ξ) := by
    simp only [P202.CurvatureEquationsData.bundleCurvature, hSub, ← hDeriv]
  have hShape (p : M) (ξ : E p) (x : TangentSpace S p) :
      shapeValue g N p (R.normalIso.equiv p ξ) x = shapeValue g D p ξ x := by
    apply LeviCivita.pairing_ext g p
    intro Y
    rw [FundamentalData.shape_pairing, FundamentalData.shape_pairing]
    change G.normalMetric.form p (G.secondFundamental p x (Y.val p))
      (R.normalIso.equiv p ξ) = _
    rw [← R.preservesForm, R.isometricNormal]
  have hForm (p : M) (x y : TangentSpace S p) :
      R.normalIso.equiv p (D.form p x y) = G.secondFundamental p x y :=
    R.preservesForm p x y
  obtain ⟨hGauss, hCodazzi, hRicci⟩ := induced_equations hC Q hd G
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z p
    have he := hGauss X Y Z p
    change _ = _ + shapeValue g N p (G.secondFundamental p (Y.val p) (Z.val p))
      (X.val p) - shapeValue g N p (G.secondFundamental p (X.val p) (Z.val p)) (Y.val p) at he
    rw [← hForm p (Y.val p) (Z.val p), ← hForm p (X.val p) (Z.val p), hShape, hShape] at he
    exact he
  · intro X Y Z p
    apply (R.normalIso.equiv p).injective
    rw [← hPush, ← hPush, hCov, hCov]
    exact hCodazzi X Y Z p
  · intro X Y ξ η p
    have he := hRicci X Y (push ξ) (push η) p
    change G.normalMetric.form p
      ((P202.CurvatureEquationsData.bundleCurvature N.connection X Y (push ξ)).val p)
      ((push η).val p) =
        pairing g p
          (shapeValue g N p ((push ξ).val p)
              (shapeValue g N p ((push η).val p) (X.val p)) -
            shapeValue g N p ((push η).val p)
              (shapeValue g N p ((push ξ).val p) (X.val p))) (Y.val p) at he
    rw [← hCurv X Y ξ, hPush, hPush, hPush] at he
    have hPair : G.normalMetric.form p
        (R.normalIso.equiv p ((P202.CurvatureEquationsData.bundleCurvature D.connection X Y ξ).val p))
        (R.normalIso.equiv p (η.val p)) = D.metric.form p
          ((P202.CurvatureEquationsData.bundleCurvature D.connection X Y ξ).val p) (η.val p) :=
      R.isometricNormal p _ _
    rw [hPair] at he
    simpa only [hShape] using he

end Geo0702.Immersion.SpaceNecessity
