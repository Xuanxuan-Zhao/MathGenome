import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeTransverseParameter
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseGeometry
import Batteries.Tactic.OpenPrivate

open Set Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Matrix

set_option linter.style.haveILetI false
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.FrameData SmoothManifolds.MapClassData
open SmoothManifolds.TransversePreimageData
open Specs.Geo06.ParametricTransversality
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.TransverseInverseImage (TransverseAt)

namespace JointGeometry.RelativeTransverse

open UniversalBundle RelativeSmoothing
open ParameterSpecs hiding scaledVector

open private continuousSquaredLength from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
open private atlas_one from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank
open private map_range_of_intertwining smooth_transverseAt_subatlas_iff smoothFromAtlas
  smoothFromAtlas_map from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage
open private family_faces from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ParametricTransversality
open private boundary_lift_regular from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds

theorem exists_parameterChart : exists_parameterChartType := by
  intro N
  obtain ⟨E, hE⟩ := JointGeometry.Smooth.euclideanAtlasExists N
  let D : Set (Euclidean N) := {v | squaredLength v < 1}
  have ho : IsOpen D := isOpen_lt continuousSquaredLength continuous_const
  obtain ⟨A, _, hA, hi⟩ := SmoothManifolds.exists_openSubset_smoothManifold E D ho
  let c := SmoothManifolds.EmbeddedData.euclideanChart N
  let hne : Nonempty D := ⟨zeroParameter N⟩
  let e := c.subtypeRestr (s := ⟨D, ho⟩) hne
  have he : e ∈ openSubsetAtlas E.smoothStructure.val D ho := ⟨hne, c, hE, rfl⟩
  refine ⟨E, A, e, hE, hi, ?_, fun p => ⟨?_, rfl⟩⟩
  · rw [hA]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ E.smoothStructure.property.1 D ho) he
  · change p ∈ (c.subtypeRestr (s := ⟨D, ho⟩) hne).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _

def scaledVector : scaledVectorType := @ParameterSpecs.scaledVector

theorem smooth_scaledVector : smooth_scaledVectorType := by
  intro n N B E hE
  apply SmoothManifolds.RelativeManifoldApproximation.smoothEuclidean_isSmoothMap
    B.total E hE
  intro x
  have h := B.coordinates_embedding.1 x
  have h₀ : VectorSmoothAt B.total.smoothStructure.val flatCoordinates x :=
    ⟨h.1, fun c hc hx => h.2 c hc _ B.ambient_chart hx (mem_univ _)⟩
  have hproj : ContDiff ℝ ∞ (fun z : ThomCoordinates N => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  change VectorSmoothAt B.total.smoothStructure.val (fun y => (coordinates y.val).2.2) x
  simpa only [Function.comp_def, unflatten_flatCoordinates] using (h₀.postcomp contDiff_unflatten).postcomp hproj

theorem scaledVector_zero : scaledVector_zeroType := by
  intro n N z
  obtain ⟨d, hd, he⟩ := z.property
  change (coordinates z.val.val).2.2 = 0
  rw [← he]
  change (1 - squaredLength d.val.val.2) • d.val.val.2 = 0
  change d.val.val.2 = 0 at hd
  simp [hd]

private theorem differential_range_eq_fderiv_range
    {m n : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    (S : SmoothManifold m a X) (E : SmoothManifold n .euclidean (Euclidean n))
    (f : X → Euclidean n) (hf : IsSmoothMap S E f) (x : X)
    (c : ModelChart m a X) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (hE : SmoothManifolds.EmbeddedData.euclideanChart n ∈ E.smoothStructure.val)
    (V : Set (Euclidean m)) (H : Euclidean m → Euclidean n)
    (hV : IsOpen V) (hxV : (c x).val ∈ V) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H V)
    (heq : (fun y => H (c y).val) =ᶠ[𝓝 x] f) :
    Module.finrank ℝ (differentialValue S E f hf x).range =
      Module.finrank ℝ (fderiv ℝ H (c x).val).toLinearMap.range := by
  let d := SmoothManifolds.EmbeddedData.euclideanChart n
  obtain ⟨_, _, _, I, J, _, _, _, _, hj⟩ :=
    Geo06.TangentDifferential.differential_jacobian_of_compatible_charts
      S E f hf x c d (atlasChart_compatible S x c hc hx)
      (atlasChart_compatible E (f x) d hE (mem_univ _))
  have eq := map_range_of_intertwining I J (differentialValue S E f hf x)
    (fderiv ℝ H (c x).val).toLinearMap (hj V H hV hxV hH heq)
  rw [← eq]
  exact ((differentialValue S E f hf x).range.equivMapOfInjective J.toLinearMap
    J.injective).finrank_eq

theorem differential_scaledVector_annihilates : differential_scaledVector_annihilatesType := by
  intro n N B E h z
  let g : openZero n N → Euclidean N := ParameterSpecs.scaledVector ∘ Subtype.val
  obtain ⟨hg, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq
    B.zero B.total E Subtype.val ParameterSpecs.scaledVector B.zero_embedding.1 h z
  have hzero : g = fun _ => 0 := funext fun w => scaledVector_zero w
  have hd : differentialValue B.zero E g hg z = 0 := by
    have hspec := Geo06.TangentDifferential.differential_spec B.zero E g hg z
    obtain ⟨_, _, hu⟩ := Geo06.TangentDifferential.differential_exists B.zero E g hg z
    apply (hu _ hspec).trans (hu 0 ?_).symm
    intro v k l r _ hl
    have hconst : l = algebraMap ℝ (SmoothGerm B.zero z) (r 0) := by
      apply Subtype.ext
      rw [← hl, hzero]
      rfl
    rw [hconst]
    simpa using (Geo06.TangentDerivations.derivation_kills_constants (germEvaluation B.zero z) v (r 0)).symm
  rw [hcomp] at hd
  rintro _ ⟨v, rfl⟩
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hd v)

private theorem finrank_comp_le {U V W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (D : V →ₗ[ℝ] W) (L : U →ₗ[ℝ] V) :
    Module.finrank ℝ (D.comp L).range ≤ Module.finrank ℝ D.range :=
  Submodule.finrank_mono (fun _ ⟨p, hp⟩ => ⟨L p, hp⟩)

private theorem finrank_le_of_le_ker {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (D : V →ₗ[ℝ] W) (J : Submodule ℝ V) (hJ : J ≤ D.ker) :
    Module.finrank ℝ D.range ≤ Module.finrank ℝ V - Module.finrank ℝ J := by
  have hker := Submodule.finrank_mono hJ
  have hdim := D.finrank_range_add_finrank_ker
  omega

theorem differential_rank_of_parameter : differential_rank_of_parameterType := by
  intro n N m a X _ B E A c hE hc hcoord S f hf s hs y t ht v heq hz h
  let F : ParameterDisk N → Euclidean N := fun p => ParameterSpecs.scaledVector (f (s p))
  obtain ⟨hfs, hfscomp⟩ :=
    Geo06.TangentDifferential.differential_comp_eq A S B.total s f hs hf v
  obtain ⟨hF, hFcomp⟩ := Geo06.TangentDifferential.differential_comp_eq A B.total E
    (f ∘ s) ParameterSpecs.scaledVector hfs h v
  let d := diskRepresentative y
  let w := fun p : Euclidean N =>
    fiberDisplacement d.val.val.2 (d.val.val.1.val *ᵥ p) t
  let H := fun p => (1 - squaredLength (w p)) • w p
  have hHw : ContDiff ℝ ∞ w := by
    have hp : ContDiff ℝ ∞ (fun p : Euclidean N => d.val.val.1.val *ᵥ p) := by
      apply contDiff_pi.mpr
      intro i
      simp only [mulVec, dotProduct]
      apply ContDiff.sum
      intro j _
      exact contDiff_const.mul (contDiff_apply ℝ _ j)
    unfold w fiberDisplacement GeometrySpecs.fiberDisplacement
    exact contDiff_const.add (ContDiff.smul (contDiff_const (c := (t : ℝ) *
      (1 - squaredLength d.val.val.2) / 2)) hp)
  have hsq : ContDiff ℝ ∞ (fun p => squaredLength (w p)) := by
    unfold squaredLength
    apply ContDiff.sum
    intro i _
    exact ((contDiff_apply ℝ _ i).comp hHw).pow 2
  have hH : ContDiff ℝ ∞ H := (contDiff_const.sub hsq).smul hHw
  have hEq : (fun p => H (c p).val) =ᶠ[𝓝 v] F := Eventually.of_forall fun p => by
    change H (c p).val = ParameterSpecs.scaledVector (f (s p))
    rw [(hcoord p).2, heq]
    rfl
  have hz' : perturbOpenDisk y t v ∈ openZero n N := (congrArg (· ∈ openZero n N) (heq v)).mp hz
  obtain ⟨L, hL, hR⟩ := scaledVector_parameter_derivative y t ht v hz'
  have hrank := differential_range_eq_fderiv_range A E F hF v c hc (hcoord v).1
    hE univ H isOpen_univ (mem_univ _) hH.contDiffOn hEq
  rw [(hcoord v).2, (show fderiv ℝ H v.val = L from hL.fderiv), hR, planeRank] at hrank
  change Module.finrank ℝ
    (differentialValue A E (ParameterSpecs.scaledVector ∘ (f ∘ s)) hF v).range = n at hrank
  rw [hFcomp, hfscomp, ← LinearMap.comp_assoc] at hrank
  let D := (differentialValue B.total E ParameterSpecs.scaledVector h (f (s v))).comp
    (differentialValue S B.total f hf (s v))
  have hle : Module.finrank ℝ (D.comp (differentialValue A S s hs v)).range ≤
      Module.finrank ℝ D.range := by
    let U := pointDerivations (germEvaluation A v)
    let V := pointDerivations (germEvaluation S (s v))
    let W := pointDerivations (germEvaluation E (F v))
    exact @finrank_comp_le U V W U.addCommGroup U.module V.addCommGroup V.module
      W.addCommGroup W.module (Geo06.TangentDerivations.tangent_dimension E (F v)).1
      D (differentialValue A S s hs v)
  change n ≤ Module.finrank ℝ D.range
  exact hrank.symm.le.trans hle

private theorem zero_inclusion_rank {n N : ℕ} (B : BundleModels n N) (z : openZero n N) :
    Module.finrank ℝ
      (differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z).range =
        n * (N - n) := by
  let J := differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z
  have hj : Function.Injective J :=
    (Geo06.ManifoldMapClasses.smooth_tangent_invariants B.zero B.total Subtype.val
      B.zero_embedding.1 z).2.1.mp (B.zero_embedding.2.2.1 z)
  exact (LinearEquiv.ofInjective J hj).finrank_eq.symm.trans
    (Geo06.TangentDerivations.tangent_dimension B.zero z).2

private theorem transverseAt_of_range_sup {m k l : ℕ} {a b c : ModelKind}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f)
    (hi : IsSmoothMap R T Subtype.val) (x : X) (hx : f x ∈ Z)
    (hsup : (differentialValue S T f hf x).range ⊔
        (differentialValue R T Subtype.val hi ⟨f x, hx⟩).range = ⊤) :
    TransverseAt S.smoothStructure.property.1.1 T.smoothStructure.property.1.1
      R.smoothStructure.property.1.1 f x hx := by
  apply (Geo06.TransverseInverseImage.smooth_transverseAt_iff S T Z R f hf hi x hx).mpr
  intro L J hL hJ
  obtain ⟨_, _, uL⟩ := Geo06.TangentDifferential.differential_exists S T f hf x
  obtain ⟨_, _, uJ⟩ := Geo06.TangentDifferential.differential_exists R T Subtype.val hi ⟨f x, hx⟩
  have eL := (uL L hL).trans
    (uL _ (Geo06.TangentDifferential.differential_spec S T f hf x)).symm
  have eJ := (uJ J hJ).trans
    (uJ _ (Geo06.TangentDifferential.differential_spec R T Subtype.val hi ⟨f x, hx⟩)).symm
  rw [eL, eJ]
  exact hsup

theorem transverse_of_scaledVector_rank : transverse_of_scaledVector_rankType := by
  intro n N m a X _ B E S f hf x hx h hr
  let z : openZero n N := ⟨f x, hx⟩
  let L : TangentSpace S x →ₗ[ℝ] TangentSpace B.total z.val := differentialValue S B.total f hf x
  let J := differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z
  let D := differentialValue B.total E ParameterSpecs.scaledVector h z.val
  letI : FiniteDimensional ℝ (TangentSpace B.total z.val) :=
    (Geo06.TangentDerivations.tangent_dimension B.total z.val).1
  have hdim := (Geo06.TangentDerivations.tangent_dimension B.total z.val).2
  have hj := zero_inclusion_rank B z
  have hbound : Module.finrank ℝ (TangentSpace B.total z.val) - Module.finrank ℝ J.range ≤
      Module.finrank ℝ (D.comp L).range := by
    change Module.finrank ℝ (PointDerivation B.total z.val) -
      Module.finrank ℝ (differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z).range ≤ _
    rw [hdim, hj, Nat.add_sub_cancel_left]
    exact hr
  have hJ : J.range ≤ D.ker := differential_scaledVector_annihilates B E h z
  have hsup : L.range ⊔ J.range = ⊤ := by
    let U := pointDerivations (germEvaluation S x)
    let V := pointDerivations (germEvaluation B.total z.val)
    let W := pointDerivations (germEvaluation E (ParameterSpecs.scaledVector z.val))
    exact @range_sup_eq_top_of_vertical_rank U V W U.addCommGroup U.module V.addCommGroup
      V.module W.addCommGroup W.module (Geo06.TangentDerivations.tangent_dimension B.total z.val).1
      L D J.range hJ hbound
  exact transverseAt_of_range_sup S B.total B.zero f hf B.zero_embedding.1 x hx hsup

theorem positive_product_family_transverse : positive_product_family_transverseType := by
  intro n N m a q X _ B E A c hE hc hcoord S Q hQ hQb f χ
  dsimp only
  intro hF
  let F : X × ParameterDisk N → OpenDisk n N := fun z =>
    perturbOpenDisk (f z.1) (intervalProduct 1 (χ z.1)) z.2
  change IsSmoothMap Q B.total F at hF
  have h := smooth_scaledVector B E hE
  have hs (x : X) : IsSmoothMap A Q (fun v => (x,v)) :=
    (hQ.1.1.2.2 A _).mpr ⟨smoothConstant A S x,
      SmoothManifolds.manifoldContDiff_id ⊤ _ A.smoothStructure.property.1⟩
  constructor
  · rintro ⟨x, v⟩ hz ht
    exact transverse_of_scaledVector_rank B E Q F hF (x,v) hz h
      (differential_rank_of_parameter B E A c hE hc hcoord Q F hF
        (fun p => (x,p)) (hs x) (f x) (intervalProduct 1 (χ x))
        (by simpa [GeometrySpecs.intervalProduct] using ht) v (fun _ => rfl) hz h)
  · intro z hz ht
    letI := Q.topologicalManifold.hausdorff
    letI := Q.topologicalManifold.secondCountable
    let U := smoothFromAtlas hQb
    have hQbi := (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ (by simp)
      _ Q.smoothStructure.property.1).2
    have hUQ : IsSmoothMap U Q Subtype.val := smoothFromAtlas_map hQb Q _ hQbi
    let Fb : atlasBoundary Q.smoothStructure.val → OpenDisk n N := F ∘ Subtype.val
    have hFb : IsSmoothMap U B.total Fb :=
      SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ Q.smoothStructure.property.1.1
        Subtype.val F hUQ hF
    have hface (p : ParameterDisk N) : (z.val.1, p) ∈ atlasBoundary Q.smoothStructure.val := by
      have hz' := (Set.ext_iff.mp (family_faces hQ) z.val).mp z.property
      exact (Set.ext_iff.mp (family_faces hQ) _).mpr ⟨hz'.1, mem_univ _⟩
    let s : ParameterDisk N → atlasBoundary Q.smoothStructure.val :=
      fun p => ⟨(z.val.1, p), hface p⟩
    have hsb : ManifoldContDiff ⊤ A.smoothStructure.val
        (boundaryAtlas Q.smoothStructure.val) s :=
      boundary_lift_regular (by simp) Q.smoothStructure.property.1 (hs z.val.1) hface
    have hAU : SmoothManifolds.maximalExtension ⊤ A.smoothStructure.val = A.smoothStructure.val :=
      A.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas
        A.smoothStructure.property.1)
        (SmoothManifolds.subset_maximalExtension A.smoothStructure.property.1)
    have hs' : IsSmoothMap A U s := by
      have hmax := (SmoothManifolds.manifoldContDiff_maximalExtension_iff ⊤ _ _
        A.smoothStructure.property.1 hQb s).mpr hsb
      rw [hAU] at hmax
      exact hmax
    have hp : s z.val.2 = z := Subtype.ext (Prod.eta _)
    have hrank := differential_rank_of_parameter B E A c hE hc hcoord U Fb hFb s hs'
      (f z.val.1) (intervalProduct 1 (χ z.val.1))
      (by simpa [GeometrySpecs.intervalProduct] using ht) z.val.2 (fun _ => rfl)
      (show Fb (s z.val.2) ∈ openZero n N from hp.symm ▸ hz) h
    have hrank' : n ≤ Module.finrank ℝ ((differentialValue B.total E
        ParameterSpecs.scaledVector h (Fb z)).comp (differentialValue U B.total Fb hFb z)).range :=
      hp ▸ hrank
    have htrans := transverse_of_scaledVector_rank B E U Fb hFb z hz h hrank'
    have hr : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    exact (smooth_transverseAt_subatlas_iff U B.total B.zero (atlas_one hr hQb)
      (atlas_one hr B.total.smoothStructure.property.1) (atlas_one hr B.zero.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension hQb) subset_rfl subset_rfl hFb B.zero_embedding.1
      z hz).mpr ((Geo06.TransverseInverseImage.smooth_transverseAt_iff U B.total (openZero n N) B.zero
        Fb hFb B.zero_embedding.1 z hz).mp htrans)

theorem scaledVector_rank_at_zero : scaledVector_rank_at_zeroType := by
  intro n N B E hE h z
  obtain ⟨E', A, c, hE', ha, hc, hcoord⟩ := exists_parameterChart N
  let f := fun p : ParameterDisk N => perturbOpenDisk z.val 1 p
  have hf : IsSmoothMap A B.total f := by
    apply smooth_perturbOpenDisk A B
    · exact smoothConstant A B.total z.val
    · intro p
      exact ⟨continuousAt_const, fun _ _ _ =>
        ⟨univ, isOpen_univ, mem_univ _, fun _ => 1, contDiff_const.contDiffOn, Eventually.of_forall (fun _ => rfl)⟩⟩
    · intro p
      exact ⟨(ha p).1, fun e he hp => (ha p).2 e he _ hE' hp (mem_univ _)⟩
  let p := zeroParameter N
  have hp : f p = z.val := perturbOpenDisk_zero_parameter z.val 1
  have hr := differential_rank_of_parameter B E A c hE hc hcoord A f hf id
    (SmoothManifolds.manifoldContDiff_id ⊤ _ A.smoothStructure.property.1)
    z.val 1 (by norm_num) p (fun _ => rfl) (hp.symm ▸ z.property) h
  let D (y : OpenDisk n N) := differentialValue B.total E ParameterSpecs.scaledVector h y
  have low : n ≤ Module.finrank ℝ (D (f p)).range := by
    let U := pointDerivations (germEvaluation A p)
    let V := pointDerivations (germEvaluation B.total (f p))
    let W := pointDerivations (germEvaluation E (ParameterSpecs.scaledVector (f p)))
    exact hr.trans (@finrank_comp_le U V W U.addCommGroup U.module V.addCommGroup V.module
      W.addCommGroup W.module
      (Geo06.TangentDerivations.tangent_dimension E (ParameterSpecs.scaledVector (f p))).1
      (D (f p)) (differentialValue A B.total f hf p))
  let J := (differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z).range
  let V := pointDerivations (germEvaluation B.total z.val)
  let W := pointDerivations (germEvaluation E (ParameterSpecs.scaledVector z.val))
  have high := @finrank_le_of_le_ker V W V.addCommGroup V.module W.addCommGroup W.module
    (Geo06.TangentDerivations.tangent_dimension B.total z.val).1
    (D z.val) J (differential_scaledVector_annihilates B E h z)
  have hdim : Module.finrank ℝ (TangentSpace B.total z.val) = n * (N - n) + n :=
    (Geo06.TangentDerivations.tangent_dimension B.total z.val).2
  have hJ : Module.finrank ℝ J = n * (N - n) := zero_inclusion_rank B z
  rw [hdim, hJ, Nat.add_sub_cancel_left] at high
  have low' : n ≤ Module.finrank ℝ (D z.val).range :=
    (congrArg (fun y => n ≤ Module.finrank ℝ (D y).range) hp).mp low
  change Module.finrank ℝ (D z.val).range = n
  exact le_antisymm high low'

end JointGeometry.RelativeTransverse
