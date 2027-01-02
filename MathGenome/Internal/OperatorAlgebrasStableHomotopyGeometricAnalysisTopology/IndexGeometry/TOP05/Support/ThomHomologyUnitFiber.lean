import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomologyUnitFiber
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RankOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointTopology.Bundles LineSpaces
open P202Specs.CupProduct P202Specs.SingularChains
open scoped OnePoint DirectSum
namespace IndexGeometry.TOP05.ThomHomologyUnitFiber
open ThomHomologySpec ComplexProjectiveSpec RankOneSpec
open private homStable from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

private lemma affine_ne_inf (z : ℂ) : RankOneSpec.affine z ≠ infinity := by
  unfold RankOneSpec.affine infinity
  intro h
  obtain ⟨a,ha⟩ := (Projective.pad_span_eq _ _).mp h
  change a.val • ![(1 : ℂ),0] = ![z,1] at ha
  simpa using congrFun ha 1

private lemma affine_inj : Function.Injective RankOneSpec.affine := by
  intro z w h
  unfold RankOneSpec.affine at h
  obtain ⟨a,ha⟩ := (Projective.pad_span_eq _ _).mp h
  change a.val • ![w,(1 : ℂ)] = ![z,1] at ha
  have h1 : a.val = 1 := by simpa using congrFun ha 1
  simpa [h1] using (congrFun ha 0).symm

private lemma unitChart (A : ThomLevels.Utower) (R : ThomRingSpec.Ring A)
    (c : Coordinate A R) :
    ∃ e : CP ≃ₜ Sphere,
      (∀ v : Frames.Std ℂ 1, (incl ℂ (e.symm (OnePoint.some v))).space =
        RankOneSpec.affine (v 0)) ∧
      ∀ p, c.h (incl ℂ p) = R.η 1 (e p) := by
  obtain ⟨p,hp⟩ := RankOne.exists_infinity
  choose q hq using RankOne.exists_affine
  let j : OnePoint (Frames.Std ℂ 1) → CP :=
    fun u => OnePoint.elim u p (fun v => q (v 0))
  have bij : Function.Bijective j := by
    constructor
    · intro u v h
      have hs := congrArg (fun r : CP => r.space) h
      induction u using OnePoint.rec <;> induction v using OnePoint.rec
      · rfl
      · rename_i v
        exact (affine_ne_inf (v 0) ((hq _).symm.trans (hs.symm.trans hp))).elim
      · rename_i u
        exact (affine_ne_inf (u 0) ((hq _).symm.trans (hs.trans hp))).elim
      · rename_i u v
        have e := affine_inj ((hq (u 0)).symm.trans (hs.trans (hq (v 0))))
        exact congrArg OnePoint.some (show u = v by funext i; fin_cases i; exact e)
    · intro r
      rcases RankOne.cp_cases r with h|⟨z,h⟩
      · exact ⟨∞,RankOne.plane_ext (hp.trans h.symm)⟩
      · exact ⟨OnePoint.some (fun _ => z),RankOne.plane_ext ((hq z).trans h.symm)⟩
  have eq (u : OnePoint (Frames.Std ℂ 1)) : c.h (incl ℂ (j u)) = R.η 1 u := by
    induction u using OnePoint.rec with
    | infty =>
      have he : incl ℂ (j ∞) = c.p := RankOne.plane_ext (hp.trans c.base.symm)
      rw [he,c.point]
      exact (R.η 1).point_eq.symm
    | coe v =>
      have hv : (fun _ : Fin 1 => v 0) = v := by funext i; fin_cases i; rfl
      exact (c.fiber _ (v 0) (hq (v 0))).trans (by rw [hv])
  let : CompactSpace CP := Grass.Schubert.compact_planes ℂ 1 2
  let : T2Space P := (Grass.Charts.planesT2 ℂ 1 le_rfl).2
  let : T2Space CP := (Grass.Charts.planesT2 ℂ 1 le_rfl).1 2
  have inj : Function.Injective (incl ℂ) := fun _ _ h =>
    RankOne.plane_ext (congrArg (fun r : P => r.space) h)
  have cont : Continuous j := by
    apply ((incl ℂ).continuous.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    rw [show (incl ℂ) ∘ j = c.h.symm ∘ (R.η 1).hom by
      funext u
      exact c.h.symm_apply_eq.mpr (eq u).symm |>.symm]
    exact c.h.symm.continuous.comp (R.η 1).hom.continuous
  let d : OnePoint (Frames.Std ℂ 1) ≃ₜ CP :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j bij) cont
  refine ⟨d.symm,fun v => hq (v 0),?_⟩
  intro r
  have h : c.h (incl ℂ (d (d.symm r))) = R.η 1 (d.symm r) := eq _
  rwa [d.apply_symm_apply] at h

private lemma equal_of_eval_one {M : Type} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) (f : M →ₗ[ℤ] ℤ) (a b : M) (ha : f a = 1) (hb : f b = 1) :
    a = b := by
  have h : e a • b = e b • a := by
    apply e.injective
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h' := congrArg f h
  rw [map_zsmul, map_zsmul, ha, hb, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
  exact e.injective h'

private lemma degreeTwo (S : Grass.Schubert.Model ℂ 1) :
    Nonempty (HZ limitSpace 2 ≃ₗ[ℤ] ℤ) := by
  let F := homologyFunctor ℤ ℤ (2 : ℤ)
  have := homStable S 1 2 le_rfl
  let e := (F.mapIso (JointTopology.ProjectiveRing.quotientIso 1)).toLinearEquiv.trans
    (asIso (F.map (TopCat.ofHom (stage 1)))).toLinearEquiv
  obtain ⟨a⟩ := (P202.ComplexProjective.homology 1 2).1 ⟨1,le_rfl,rfl⟩
  exact ⟨e.symm.trans a⟩

theorem normalization : ThomHomologyUnitFiberSpec.normalization := by
  intro A R c x b pos gen
  obtain ⟨e,chart,eq⟩ := unitChart A R c
  obtain ⟨g,hg,hx⟩ := pos
  refine ⟨e,g,hg,chart,eq,?_⟩
  obtain ⟨⟨μ⟩,⟨S⟩,_⟩ := ComplexProjective.calculation
  letI := (μ.ring limitSpace).gradedRing
  obtain ⟨y,⟨a,pa,ha⟩,t,ht,hy⟩ := gen μ 0
  refine ⟨t,ht,?_⟩
  change (DirectSum.of _ 2 x)^1 = DirectSum.of _ 2 a at pa
  rw [pow_one] at pa
  have xa : x = a := DirectSum.of_injective _ pa
  subst a
  let F := homologyFunctor ℤ ℤ (2 : ℤ)
  let i := TopCat.ofHom (stage 1)
  let h := TopCat.ofHom (⟨c.h,c.h.continuous⟩ : C(P,A.level 1))
  obtain ⟨l⟩ := degreeTwo S
  have ey : F.map i g = y := by
    apply equal_of_eval_one l (P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
      (ordinaryComplex ℤ ℤ limitSpace) 2 x) _ _ _ ha
    exact (JointTopology.ProjectiveRing.DualLine.nat_eval i 2 x g).symm.trans hx
  have comm : TopCat.ofHom ((R.η 1).hom.comp (⟨e,e.continuous⟩ : C(CP,Sphere))) =
      i ≫ h := by
    ext p
    exact (eq p).symm
  change F.map _ g = _
  rw [comm,F.map_comp,ModuleCat.comp_apply,ey]
  exact eq_of_heq hy

end IndexGeometry.TOP05.ThomHomologyUnitFiber
