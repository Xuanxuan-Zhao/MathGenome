import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeAffine
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AffineDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeFields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeSections

open Set Filter
open scoped Topology ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.PartitionData SmoothManifolds.TangentBundleData
open P202.ConnectionData P202.TorsionMetricData

namespace GeoEleven.GenomeAffine

open GenomeAtlas GenomeTangent Specs.GeoEleven.GenomeAffine Specs.GeoEleven.AffineDefs

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "Vector" => SmoothVectorField (M := M) IE
local notation "Scalar" => C^∞⟮IE, M; ℝ⟯
local notation "Global" => SmoothManifolds.TangentData.GlobalSmooth
local notation "Original" => SmoothManifolds.VectorFieldData.SmoothField

private theorem scalarSmooth_iff {a : E ≃L[ℝ] Euclidean n} (hS : Matches a S) (f : M → ℝ) :
    ContMDiff IE IR ∞ f ↔ ScalarSmooth S.smoothStructure.val f := by
  constructor
  · intro hf x
    apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
    refine ⟨hf.continuous.continuousAt, ?_⟩
    intro e he hx
    rw [hS] at he
    obtain ⟨c, hc, rfl⟩ := he
    let U := a.symm ⁻¹' c.target
    have hU : IsOpen U := c.open_target.preimage a.symm.continuous
    have hxc : x ∈ c.source := hx
    refine ⟨U, hU, ?_, f ∘ c.symm ∘ a.symm, hU.contDiffOn_iff.mpr ?_, ?_⟩
    · change a.symm (a (c x)) ∈ c.target
      rw [a.symm_apply_apply]
      exact c.map_source hxc
    · intro z hz
      have hzt : a.symm z ∈ c.target := hz
      let y := c.symm (a.symm z)
      have hy : y ∈ c.source := c.map_target hzt
      have hcy : c y = a.symm z := c.right_inv hzt
      have h := ((contMDiffAt_iff_of_mem_maximalAtlas hc
        (IsManifold.chart_mem_maximalAtlas (I := IR) (n := ∞) (f y)) hy
        (mem_chart_source ℝ (f y))).mp (hf y)).2
      have hg : ContDiffAt ℝ ∞ (f ∘ c.symm) (c y) := by
        simpa [mfld_simps, Function.comp_def] using h.contDiffAt (by simp [mfld_simps])
      rw [hcy] at hg
      exact hg.comp z a.symm.toContinuousLinearMap.contDiff.contDiffAt
    · filter_upwards [c.open_source.mem_nhds hxc] with y hy
      change f (c.symm (a.symm (a (c y)))) = f y
      rw [a.symm_apply_apply, c.left_inv hy]
  · intro hf x
    let c := chartAt E x
    have hc : c ∈ IsManifold.maximalAtlas IE ∞ M := IsManifold.chart_mem_maximalAtlas x
    have hxc : x ∈ c.source := mem_chart_source E x
    have he : chart a c ∈ S.smoothStructure.val := by
      rw [hS]
      exact mem_image_of_mem _ hc
    obtain ⟨U, hU, hxU, G, hG, hg⟩ :=
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hf x)).2 _ he hxc
    change a (c x) ∈ U at hxU
    change (fun y => G (a (c y))) =ᶠ[𝓝 x] f at hg
    have hGa : ContDiffAt ℝ ∞ (G ∘ a) (c x) :=
      (hG.contDiffAt (hU.mem_nhds hxU)).comp (c x) a.toContinuousLinearMap.contDiff.contDiffAt
    exact (((contMDiffAt_iff_contDiffAt).mpr hGa).comp x
      (contMDiffAt_of_mem_maximalAtlas hc hxc)).congr_of_eventuallyEq hg.symm

private def scalarEquiv {a : E ≃L[ℝ] Euclidean n} (hS : Matches a S) : Scalar ≃ Global S where
  toFun f := ⟨f, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
    ((scalarSmooth_iff hS f).mp f.contMDiff)⟩
  invFun f := ⟨f.val, (scalarSmooth_iff hS f.val).mpr
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property)⟩
  left_inv _ := DFunLike.ext _ _ fun _ => rfl
  right_inv _ := Subtype.ext rfl

private def changeTangentStructure (B D : TangentBundleStructure S)
    (X : Original B) : Original D where
  val := X.val
  smooth := by
    let := B.topology
    have h := SmoothManifolds.TangentBundle.identity_smooth S B D
    exact fun p => @SmoothManifolds.manifoldContDiffAt_comp _ _ _ _ _ _ _ _ _
      _ B.topology D.topology _ _ _ _ B.manifold.smoothStructure.property.1.1
      _ _ _ (X.smooth p) (h ⟨p, X.val p⟩)

private def realizeFields (B : TangentBundleStructure S) : Original B ≃ Field S where
  toFun X := realizedField (changeTangentStructure B _ X)
  invFun X := changeTangentStructure _ B (originalField S X)
  left_inv X := by cases X; rfl
  right_inv X := Subtype.ext rfl

private def vectorEquiv (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] TS S x)
    (e : {X : ∀ x : M, TangentSpace IE x //
      Specs.GeoEleven.Fields.SmoothFieldValue IE X} ≃ Original B)
    (he : ∀ X x, (e X).val x = L x (X.val x)) : Vector ≃ₗ[ℝ] Field S := by
  let b : Vector ≃ {X : ∀ x : M, TangentSpace IE x //
      Specs.GeoEleven.Fields.SmoothFieldValue IE X} :=
    { toFun := fun X => ⟨X, X.contMDiff⟩
      invFun := fun X => ⟨X.val, X.property⟩
      left_inv := fun X => DFunLike.ext _ _ (fun _ => rfl)
      right_inv := fun X => Subtype.ext rfl }
  let T := (b.trans e).trans (realizeFields B)
  have hT (X : Vector) (x : M) : (T X).val x = L x (X x) := he (b X) x
  exact
    { toEquiv := T
      map_add' := fun X Y => Subtype.ext (funext fun x => by
        change (T (X + Y)).val x = (T X).val x + (T Y).val x
        rw [hT, hT, hT]
        exact map_add (L x) _ _)
      map_smul' := fun r X => Subtype.ext (funext fun x => by
        change (T (r • X)).val x = r • (T X).val x
        rw [hT, hT]
        exact map_smul (L x) _ _) }

private def connectionEquiv (F : Vector ≃ₗ[ℝ] Field S) (A : Scalar ≃ Global S)
    (hmul : ∀ f X, F (scaleFieldValue f X) = mulSection (A f) (F X))
    (hact : ∀ X f, A (fieldDerivativeValue X f) = act S (F X) (A f)) :
    AffineConnection (M := M) IE ≃ Connection (tangentBundle S) := by
  let K : (Vector →ₗ[ℝ] Vector →ₗ[ℝ] Vector) ≃ₗ[ℝ]
      (Field S →ₗ[ℝ] Field S →ₗ[ℝ] Field S) := F.arrowCongr (F.arrowCongr F)
  have hforward (d : Vector →ₗ[ℝ] Vector →ₗ[ℝ] Vector) (X Y : Field S) :
      K d X Y = F (d (F.symm X) (F.symm Y)) := by
    simp only [K, LinearEquiv.arrowCongr_apply]
  have hbackward (d : Field S →ₗ[ℝ] Field S →ₗ[ℝ] Field S) (X Y : Vector) :
      F (K.symm d X Y) = d (F X) (F Y) := by
    simp only [K, LinearEquiv.arrowCongr_symm_apply, LinearEquiv.apply_symm_apply]
  refine
    { toFun := fun C =>
        { cov := K C.cov
          linear_field := ?_
          leibniz := ?_ }
      invFun := fun C =>
        { cov := K.symm C.cov
          scale_left := ?_
          leibniz := ?_ }
      left_inv := ?_
      right_inv := ?_ }
  · intro f X Y
    obtain ⟨f, rfl⟩ := A.surjective f
    obtain ⟨X, rfl⟩ := F.surjective X
    simp only [hforward, ← hmul, F.symm_apply_apply, C.scale_left]
  · intro X f Y
    obtain ⟨f, rfl⟩ := A.surjective f
    obtain ⟨Y, rfl⟩ := F.surjective Y
    obtain ⟨X, rfl⟩ := F.surjective X
    simp only [hforward, ← hact, ← hmul, F.symm_apply_apply]
    exact (congrArg F (C.leibniz f X Y)).trans (map_add F _ _)
  · intro f X Y
    apply F.injective
    simp only [hbackward, hmul, C.linear_field]
  · intro f X Y
    apply F.injective
    simp only [map_add, hbackward, hmul, hact, C.leibniz]
  · rintro ⟨cov, _, _⟩
    exact (AffineConnectionData.mk.injEq ..).mpr (K.symm_apply_apply cov)
  · rintro ⟨cov, _, _⟩
    exact (Connection.mk.injEq ..).mpr (K.apply_symm_apply cov)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The connection on the fixed P202 tangent realization corresponds to
covariant differentiation on the Mathlib tangent bundle. -/
theorem connectionComparison : connectionComparisonType := by
  intro E M _ _ _ _ _ _ _ _ n a S hS
  obtain ⟨B, L, hL, ⟨⟨e, he⟩, _⟩, _⟩ := GenomeSections.sectionComparison.{_, _, 0, 0} a S hS
  let F := vectorEquiv B L e he
  let A := scalarEquiv hS
  have hF (X : SmoothVectorField (M := M) 𝓘(ℝ, E)) (x : M) : (F X).val x = L x (X x) :=
    he ⟨X, X.contMDiff⟩ x
  have hA (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : (A f).val x = f x := rfl
  have hmul (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
      (X : SmoothVectorField (M := M) 𝓘(ℝ, E)) :
      F (scaleFieldValue f X) = mulSection (A f) (F X) := by
    apply Subtype.ext
    funext x
    change (F (scaleFieldValue f X)).val x = (A f).val x • (F X).val x
    rw [hF, hF, hA]
    exact map_smul (L x) _ _
  have hact (X : SmoothVectorField (M := M) 𝓘(ℝ, E))
      (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
      A (fieldDerivativeValue X f) = act S (F X) (A f) := by
    apply Subtype.ext
    funext x
    let g := SmoothManifolds.globalToGerm S x (A f)
    change mfderiv 𝓘(ℝ, E) IR f x (X x) = ((F X).val x).val g
    rw [hF]
    exact (hL x (X x) g f rfl).symm
  have hb (X Y : SmoothVectorField (M := M) 𝓘(ℝ, E)) :
      F (smoothFieldBracket X Y) = bracket (F X) (F Y) := by
    let D := P202.MetricData.tangentStructure S
    have hBracket := (Classical.choose_spec (SmoothManifolds.LieBrackets.bracket_exists S D)).1
    apply Subtype.ext
    funext x
    change (F (smoothFieldBracket X Y)).val x =
      (originalBracket (originalField S (F X)) (originalField S (F Y))).val x
    rw [hF]
    exact (GenomeFields.globalBracketComparison a hS D L hL
      originalBracket hBracket X Y X.contMDiff Y.contMDiff
      (originalField S (F X)) (originalField S (F Y)) (hF X) (hF Y) x).symm
  let D := connectionEquiv F A hmul hact
  have hcov (C : AffineConnection (M := M) 𝓘(ℝ, E)) (X Y : SmoothVectorField (M := M) 𝓘(ℝ, E)) :
      F (C.cov X Y) = (D C).cov (F X) (F Y) := by
    change F (C.cov X Y) = (F.arrowCongr (F.arrowCongr F) C.cov) (F X) (F Y)
    simp only [LinearEquiv.arrowCongr_apply, F.symm_apply_apply]
  have hneg (X : SmoothVectorField (M := M) 𝓘(ℝ, E)) :
      F (-X) = (-1 : ℝ) • F X := by
    rw [← map_smul, neg_one_smul]
  refine ⟨L, F, A, D, hL, hF, hA, hmul, hact, hb, hcov, ?_, ?_⟩
  · intro C X Y
    change F (C.cov X Y - C.cov Y X - smoothFieldBracket X Y) =
      torsion (D C) (F X) (F Y)
    simp only [sub_eq_add_neg, map_add, hneg, hcov, hb, torsion]
  · intro C X Y Z
    change F (C.cov X (C.cov Y Z) - C.cov Y (C.cov X Z) -
      C.cov (smoothFieldBracket X Y) Z) =
      P202.CurvatureData.curvature (D C) (F X) (F Y) (F Z)
    simp only [sub_eq_add_neg, map_add, hneg, hcov, hb,
      P202.CurvatureData.curvature]

end
end GeoEleven.GenomeAffine
