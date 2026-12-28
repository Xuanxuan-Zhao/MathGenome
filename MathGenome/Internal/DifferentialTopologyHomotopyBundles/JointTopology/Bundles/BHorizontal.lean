import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHorizontal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureDistribution
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.GlobalLeaves
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.Frobenius
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Horizontal
open SmoothManifolds DistributionData FormData Specs.Geo0702.Core.Principal
open Specs.Geo0702.Euler.ExteriorCalculus
open P202.ConnectionData
open private involutive_of_spanning_fields from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureDistribution
open private curvature_horizontal_bracket from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u
local notation "TS" => TangentData.TangentSpace
variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P) (ω : Connection B)

/-- Convert the distribution extension to the field model used by the curvature identity. -/
private theorem horizontalExtension {m k : ℕ} {T : Manifold m .euclidean P}
    (D : DistributionData.SmoothDistribution (cotangentValue T) k) (p : P) (v : TS T p) (hv : v ∈ D.fiber p) :
    ∃ Y : Field T, (∀ q, Y.val q ∈ D.fiber q) ∧ Y.val p = v := by
  obtain ⟨X,hp,hX⟩ := DistributionTests.distribution_vector_extension D p v hv
  let V := P202.MetricData.tangentStructure T
  let R := P202.MetricData.tangentRealization T
  let := V.topology
  let := R.space.topology
  let U := (cotangentValue T).tangent
  let Y := VectorFields.fieldOfDerivation T V (VectorFields.derivationOfField T U X)
  have he : Y.val = X.val :=
    congrArg (fun Z : VectorFieldData.SmoothField U => Z.val)
      ((VectorFields.fieldDerivationEquiv T U).symm_apply_apply X)
  refine ⟨⟨Y.val, fun q => manifoldContDiffAt_comp V.manifold.smoothStructure.property.1.1
    (Y.smooth q) (R.smooth_from_original _)⟩, ?_, ?_⟩
  · intro q
    change Y.val q ∈ _
    rw [he]
    exact hX q (Set.mem_univ q)
  · exact (congrFun he p).trans hp

private theorem closed (hf : GaugeData.IsFlat B ω)
    (D : DistributionData.SmoothDistribution (cotangentValue B.totalManifold) n)
    (hD : D.fiber = horizontal B ω) : DistributionData.IsInvolutive D := by
  apply involutive_of_spanning_fields D (fun X => ∀ q, X.val q ∈ D.fiber q)
    (horizontalExtension D) (fun _ h => h)
  intro X Y hX hY p
  rw [hD] at hX hY ⊢
  have h := curvature_horizontal_bracket B ω X Y hX hY p
  change Geo0702.principalCurvature B ω = 0 at hf
  rw [hf] at h
  have hz : principalFormEval B (0 : PrincipalForm B 2) p ![X.val p, Y.val p] = 0 := by
    unfold principalFormEval
    exact (congrArg (principalLieCoordinates L).symm (show
      (fun i : Fin d => ExteriorData.evaluate (TS B.totalManifold p) 2 0
        ![X.val p, Y.val p]) = 0 by funext i; rw [map_zero]; rfl)).trans
      (map_zero _)
  have cancel {V : Type u} [AddCommGroup V] {a : V} (ha : -a = 0) : a = 0 := neg_eq_zero.mp ha
  exact cancel (V := PrincipalLieAlgebra L) (h.symm.trans hz)

/-- A local right inverse on an open subtype, with its value fixed at the center. -/
private theorem inverseSection {N : Type u} [TopologicalSpace N]
    (T : Manifold n .euclidean N) (f : N → M) (hf : IsSmooth T S f)
    (x : N) (hinj : Function.Injective (differential T S f hf x)) :
    ∃ (U : Set M) (hU : IsOpen U) (hx : f x ∈ U) (g : U → N),
      IsSmooth (openManifold S U hU) T g ∧ (∀ y, f (g y) = y.val) ∧ g ⟨f x,hx⟩ = x := by
  have hdim : Module.finrank ℝ (TS T x) = Module.finrank ℝ (TS S (f x)) :=
    (tangent_dimension T x).2.trans (tangent_dimension S (f x)).2.symm
  have : FiniteDimensional ℝ (TS T x) := (tangent_dimension T x).1
  have : FiniteDimensional ℝ (TS S (f x)) := (tangent_dimension S (f x)).1
  have hb : Function.Bijective (differential T S f hf x) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := TS T x) (V₂ := TS S (f x)) (f := differential T S f hf x) hdim).mp hinj⟩
  have hi : x ∈ BoundaryData.manifoldInterior T := by
    obtain ⟨e,he,hx⟩ := T.smoothStructure.property.1.1 x
    exact ⟨e, he, hx, by simp [ModelData.modelSet]⟩
  obtain ⟨h,hx,_,he,_,hs⟩ := GlobalLeaves.local_inverse_of_differential_equiv T S f hf x hi
    (LinearEquiv.ofBijective _ hb) (differential_spec T S f hf x)
  have hm := h.map_source hx
  rw [he hx] at hm
  refine ⟨h.target,h.open_target,hm,fun y => h.symm y.val,?_,?_,?_⟩
  · intro y
    exact manifoldContDiffAt_comp S.smoothStructure.property.1.1
      ((exists_openSubset_smoothManifold S h.target h.open_target).choose_spec.2.2 y)
      (hs y.val y.property)
  · intro y
    exact (he (h.map_target y.property)).symm.trans (h.right_inv y.property)
  · change h.symm (f x) = x
    rw [← he hx, h.left_inv hx]

private theorem injectiveComposite {V W Z : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (j : V →ₗ[ℝ] W) (l : W →ₗ[ℝ] Z) (hj : Function.Injective j)
    (hc : IsCompl (LinearMap.ker l) (LinearMap.range j)) :
    Function.Injective (l.comp j) := by
  intro v w h
  apply hj
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hc.disjoint
  · rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr h
  · exact (LinearMap.range j).sub_mem (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

private theorem projectionInjective {N : Type u} [TopologicalSpace N]
    (T : Manifold n .euclidean N) (i : N → P) (hi : IsSmooth T B.totalManifold i)
    (him : MapClassData.IsImmersion T B.totalManifold i) (x : N)
    (J : TS T x →ₗ[ℝ] TS B.totalManifold (i x))
    (hJ : DifferentialData.IsDifferential T B.totalManifold i x J)
    (hr : LinearMap.range J = horizontal B ω (i x))
    (hc : IsCompl (BMaurer.vertical B (i x)) (horizontal B ω (i x))) :
    Function.Injective (differential T S (fun y => B.proj (i y)) (smooth_comp hi B.smooth_proj) x) := by
  have hj := GlobalLeaves.differential_injective T B.totalManifold i hi him x J hJ
  have eq := (differential_exists T S _ (smooth_comp hi B.smooth_proj) x).unique
    (differential_spec _ _ _ (smooth_comp hi B.smooth_proj) x)
    (differential_comp T B.totalManifold S i B.proj hi B.smooth_proj x J _
      hJ (differential_spec _ _ _ B.smooth_proj _))
  rw [eq]
  rw [← hr] at hc
  unfold BMaurer.vertical at hc
  refine injectiveComposite (V := TS T x) (W := TS B.totalManifold (i x))
    (Z := TS S (B.proj (i x))) J (differential B.totalManifold S B.proj B.smooth_proj (i x)) hj ?_
  exact hc

open ConnectionCharts

private theorem zeroLocal {U : Set M} {hU : IsOpen U} (s : LocalSection B U hU)
    (hs : ∀ y v, differential (openManifold S U hU) B.totalManifold s.toFun s.smooth y v ∈
      horizontal B ω (s.toFun y)) : localForm B ω s = 0 := by
  apply ev_ext (L := L) (S := openManifold S U hU)
  intro y v
  unfold localForm
  rw [ev_pull]
  refine (show ev (L := L) ω.form (s.toFun y) _ = 0 from hs y v).trans ?_
  symm
  change (principalLieCoordinates L).symm (fun _ : Fin d =>
    ExteriorData.evaluate (TS (openManifold S U hU) y) 1 0 (fun _ => v)) = 0
  simp
  rfl

/-- Flatness implies closure under brackets of arbitrary local horizontal fields. -/
theorem involutive : involutiveType.{u} := by
  intro n d M G P _ _ _ _ S L H B ω hf
  obtain ⟨D,hD⟩ := (BMaurer.distributionTheorem B).1 ω
  exact ⟨D,hD,closed B ω hf D hD⟩

/-- The inverse of projection on a Frobenius slice pulls the connection form back to zero. -/
theorem horizontalSection : sectionType.{u} := by
  intro n d M G P _ _ _ _ S L H B ω hf p
  obtain ⟨D,hD,hinv⟩ := involutive B ω hf
  have hadapt := Frobenius.adapted_coordinates_of_involutive D hinv
  obtain ⟨A,hp,t,T,hi,him,J,hJ,hr⟩ := Frobenius.integrable_of_adapted_coordinates D hadapt p
  let : TopologicalSpace A := t
  let x : A := ⟨p,hp⟩
  rw [hD] at hr
  have inj := projectionInjective B ω T Subtype.val hi him x (J x) (hJ x) (hr x)
    (((BMaurer.horizontalTheorem B).1 ω).1.1 p)
  obtain ⟨U,hU,hx,g,hg,hproj,hxg⟩ :=
    inverseSection T (fun y : A => B.proj y.val) (smooth_comp hi B.smooth_proj) x inj
  let s : LocalSection B U hU := ⟨fun y => (g y).val,hproj,smooth_comp hg hi⟩
  refine ⟨U,hU,hx,s,congrArg Subtype.val hxg,zeroLocal B ω s ?_⟩
  intro y v
  have he := (differential_exists _ _ _ s.smooth y).unique
    (differential_spec _ _ _ s.smooth y)
    (differential_comp _ T B.totalManifold g Subtype.val hg hi y _ (J (g y))
      (differential_spec _ _ _ hg y) (hJ (g y)))
  rw [he]
  change J (g y) _ ∈ horizontal B ω (g y).val
  rw [← hr]
  exact LinearMap.mem_range_self _ _

end JointTopology.Bundles.Horizontal
