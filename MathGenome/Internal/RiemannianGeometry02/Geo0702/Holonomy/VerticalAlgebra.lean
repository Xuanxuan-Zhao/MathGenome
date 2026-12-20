import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.VerticalAlgebra
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureSpan
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafBundle
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

namespace Geo0702.Holonomy.VerticalAlgebra

open Bundle Set
open SmoothManifolds (differential differential_comp differential_exists differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.TangentData
  SmoothManifolds.LieBracketData SmoothManifolds.DifferentialData
open P202.ConnectionData P202.TorsionMetricData
open Geo0702.FrameData Geo0702.Holonomy.PrincipalHorizontalLift
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim Skew)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.Accessible
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
  Specs.Geo0702.Holonomy.VerticalAlgebra
open scoped Matrix Topology
set_option allowUnsafeReducibility true in
attribute [local reducible] SmoothManifolds.ProductData.productKind

open private smooth_orbit castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

universe u v

private theorem differential_cast {n m : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f g : M → N} (hf : IsSmoothMap S T f) (hg : IsSmoothMap S T g)
    (h : f = g) (p : M) (v : TangentSpace S p) :
    castTangent (T := T) (congrFun h p) (differential S T f hf p v) =
      differential S T g hg p v := by
  subst g
  rfl

private theorem differential_comp_apply {n m k : ℕ} {M N P : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {U : SmoothManifold k .euclidean P} {f : M → N} {g : N → P}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g) (p : M)
    (v : TangentSpace S p) :
    differential S U (g ∘ f) (smooth_comp (f := f) (g := g) hf hg) p v =
      differential T U g hg (f p) (differential S T f hf p v) := by
  exact LinearMap.congr_fun ((differential_exists S U (g ∘ f) (smooth_comp (f := f) (g := g) hf hg) p).unique
    (differential_spec S U (g ∘ f) (smooth_comp (f := f) (g := g) hf hg) p)
    (differential_comp S T U f g hf hg p _ _
      (differential_spec S T f hf p) (differential_spec T U g hg (f p)))) v

private theorem differential_respects_cast {n m : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} (hf : IsSmoothMap S T f) {p q : M} (h : p = q)
    (v : TangentSpace S p) :
    differential S T f hf q (castTangent (T := S) h v) =
      castTangent (T := T) (congrArg f h) (differential S T f hf p v) := by
  subst q
  rfl

private theorem castTangent_trans {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {p q r : M} (h : p = q) (k : q = r)
    (v : TangentSpace S p) :
    castTangent (T := S) k (castTangent (T := S) h v) =
      castTangent (T := S) (h.trans k) v := by
  subst q
  subst r
  rfl

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {G P : Type u}
  [Group G] [TopologicalSpace G] [TopologicalSpace P]
  {L : SmoothManifold r .euclidean G} {H : LieGroupStructure L}

private theorem range_eq_ker_of_dimensions {V W U : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (p : V →ₗ[ℝ] W) (f : U →ₗ[ℝ] V) (hp : Function.Surjective p)
    (hf : Function.Injective f) (hle : LinearMap.range f ≤ LinearMap.ker p)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ U) :
    LinearMap.range f = LinearMap.ker p := by
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj hf]
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top] at h
  omega

/-- In a smooth principal bundle the vertical tangent is the range of the
differential of the orbit map. -/
private theorem principalVertical_eq (B : SmoothPrincipalBundle S L H P)
    (conn : PrincipalConnection B) (q : P) :
    LinearMap.ker (differential B.totalManifold S B.proj B.smooth_proj q) =
      LinearMap.range (principalFundamental B q) := by
  let proj := differential B.totalManifold S B.proj B.smooth_proj q
  let fund := principalFundamental B q
  have hV := SmoothManifolds.tangent_dimension B.totalManifold q
  have hM := SmoothManifolds.tangent_dimension S (B.proj q)
  have hG := SmoothManifolds.tangent_dimension L (1 : G)
  letI : FiniteDimensional ℝ (TangentSpace B.totalManifold q) := hV.1
  letI : FiniteDimensional ℝ (TangentSpace S (B.proj q)) := hM.1
  letI : FiniteDimensional ℝ (PrincipalLieAlgebra L) := hG.1
  have hsur : Function.Surjective proj := principalProjection_differential_surjective B q
  have hinj : Function.Injective fund := fun x y h =>
    (conn.reproduces q x).symm.trans
      ((congrArg (principalOneForm B conn.form q) h).trans (conn.reproduces q y))
  have hle : LinearMap.range fund ≤ LinearMap.ker proj := by
    rintro _ ⟨v, rfl⟩
    exact principalFundamental_differential_zero B q v
  exact (range_eq_ker_of_dimensions (V := TangentSpace B.totalManifold q)
    (W := TangentSpace S (B.proj q)) (U := PrincipalLieAlgebra L) proj fund hsur hinj hle
    (hV.2.trans (congrArg₂ Nat.add hM.2 hG.2).symm)).symm

section Leaf

variable {d : ℕ} {A : Type u} [Group A] [TopologicalSpace A]
  {L₀ : SmoothManifold d .euclidean A} {H₀ : LieGroupStructure L₀}
  {P₀ : Type u} [TopologicalSpace P₀]
  (B₀ : SmoothPrincipalBundle S L₀ H₀ P₀) (B₁ : SmoothPrincipalBundle S L H P)

private theorem fundamental_related (i : P₀ → P) (hi : IsSmoothMap B₀.totalManifold B₁.totalManifold i)
    (j : A → G) (hj : IsSmoothMap L₀ L j) (h1 : j 1 = 1)
    (hact : ∀ q a, i (B₀.action.act q a) = B₁.action.act (i q) (j a))
    (q : P₀) (v : PrincipalLieAlgebra L₀) :
    differential B₀.totalManifold B₁.totalManifold i hi q (principalFundamental B₀ q v) =
      principalFundamental B₁ (i q)
        (castTangent (T := L) h1 (differential L₀ L j hj 1 v)) := by
  let f := B₀.action.act q
  let g := B₁.action.act (i q)
  have hf := smooth_orbit B₀ q
  have hg := smooth_orbit B₁ (i q)
  have he : i ∘ f = g ∘ j := funext (hact q)
  have hleft := differential_comp_apply hf hi 1 v
  have hright := differential_comp_apply hj hg 1 v
  have hchain := differential_cast (smooth_comp (f := f) (g := i) hf hi) (smooth_comp (f := j) (g := g) hj hg) he 1 v
  simp only [Specs.Geo0702.Core.Principal.principalFundamental, LinearMap.comp_apply]
  rw [differential_respects_cast hi (B₀.action.act_one q),
    differential_respects_cast hg h1, castTangent_trans]
  change castTangent (T := B₁.totalManifold) (congrArg i (B₀.action.act_one q))
      (differential B₀.totalManifold B₁.totalManifold i hi (f 1)
        (differential L₀ B₀.totalManifold f hf 1 v)) =
    castTangent (T := B₁.totalManifold) ((congrArg g h1).trans (B₁.action.act_one (i q)))
      (differential L B₁.totalManifold g hg (j 1) (differential L₀ L j hj 1 v))
  rw [← hleft, ← hright]
  exact (castTangent_trans (congrFun he 1)
    ((congrArg g h1).trans (B₁.action.act_one (i q))) _).symm.trans
      (congrArg (castTangent (T := B₁.totalManifold)
        ((congrArg g h1).trans (B₁.action.act_one (i q)))) hchain)

end Leaf

section FrameLeaf

variable [ConnectedSpace M] {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}
  {L' : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H' : LieGroupStructure L'}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L' H'}
  {connF : FrameConnection F C}
  {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
  {X : CoordinateLiftFamily F connF} {u₀ : {_p : FrameTotal g // True}}
  {D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ {_p : FrameTotal g // True}
    F.topology _ _ X.field u₀}
  {K : FiberGroup hC X u₀ D}

theorem verticalTangent_of_connection (Q : LeafPrincipal hC X u₀ D K) :
    VerticalTangent Q := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  obtain ⟨hj, conn, _⟩ := Q.horizontal
  refine ⟨hj, fun q => ?_⟩
  rw [principalVertical_eq Q.bundle conn q, ← LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro v
  exact fundamental_related Q.bundle F.bundle Subtype.val hj Subtype.val K.immersion.1
    rfl Q.action q v

open Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds.FrameData (VectorSmoothAt)
open private formField liftField curvature_horizontal_bracket from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature

omit [ConnectedSpace M] in
private theorem principalOneForm_smoothEval (B₁ : SmoothPrincipalBundle S L H P)
    (conn : PrincipalConnection B₁) (Y : Field B₁.totalManifold) (p : P) :
    VectorSmoothAt B₁.totalManifold.smoothStructure.val
      (fun q => principalLieCoordinates L (principalOneForm B₁ conn.form q (Y.val q))) p := by
  apply VectorSmoothAt.pi
  intro i
  let T := B₁.totalManifold
  let K₁ := cotangentValue T
  let α := conn.form i
  have hα := ((canonicalCalculusValue T).val.mem_forms 1 α.val).mp α.property
  have hs := SmoothManifolds.InvariantExteriorFormulaResults.evaluation_smooth K₁
    (formBundleValue T 1) α.val hα (fun _ : Fin 1 => formField K₁ Y) p
  have hv : VectorSmoothAt T.smoothStructure.val (fun p =>
      SmoothManifolds.ExteriorData.evaluate (TangentSpace T p) 1 (α.val p)
        (fun _ => (formField K₁ Y).val p)) p :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs
  apply hv.congr
  apply Filter.Eventually.of_forall
  intro p
  let f : Euclidean r := fun i =>
    SmoothManifolds.ExteriorData.evaluate (TangentSpace T p) 1 ((conn.form i).val p)
      (fun _ => Y.val p)
  change f i = principalLieCoordinates L (principalOneForm B₁ conn.form p (Y.val p)) i
  exact (congrFun ((principalLieCoordinates L).apply_symm_apply f) i).symm

private def principalLiftField (B₁ : SmoothPrincipalBundle S L H P)
    (conn : PrincipalConnection B₁) (Y : Field S) : Field B₁.totalManifold := by
  let V : Set M := univ
  let hV : IsOpen V := isOpen_univ
  let Y' := restrictGlobalSection Y V hV
  refine ⟨fun p => ((principalHorizontalEquiv B₁ conn p).symm (Y.val (B₁.proj p))).val, ?_⟩
  have hs := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
    B₁.totalManifold.smoothStructure.val
    (tangentBundle B₁.totalManifold).totalManifold.smoothStructure.val
    (fun p => (⟨p, ((principalHorizontalEquiv B₁ conn p).symm (Y.val (B₁.proj p))).val⟩ :
      TotalSpace (Euclidean (n + r)) (TangentSpace B₁.totalManifold)))
    (B₁.proj ⁻¹' V) (hV.preimage B₁.continuous_proj)).mpr
    (principalHorizontalLift_smooth B₁ conn (principalOneForm_smoothEval B₁ conn) Y')
  exact fun p => hs p (mem_univ _)

open Specs.Geo0702.Holonomy.FrameCurvature
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)
open P202.Geometry.LeviCivita (bracket_related_at)

private theorem projected_differential (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (q : OrbitPoints X u₀) (v : TangentSpace Q.bundle.totalManifold q),
    castTangent (T := S) (Q.projection q)
      (differential Q.bundle.totalManifold S Q.bundle.proj Q.bundle.smooth_proj q v) =
    projectionDifferential F q.val
      (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q v) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro hj q v
  have he : Q.bundle.proj = F.bundle.proj ∘ Subtype.val := funext Q.projection
  exact (differential_cast Q.bundle.smooth_proj (smooth_comp (f := Subtype.val) (g := F.bundle.proj) hj F.bundle.smooth_proj) he q v).trans
    (differential_comp_apply hj F.bundle.smooth_proj q v)

private theorem liftField_related (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection Q.bundle),
    (∀ q, (horizontalSpace Q.bundle conn q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
      horizontalSpace F.bundle connF.connection q.val) →
    ∀ (Y : Field S) (q : OrbitPoints X u₀),
      differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q
        ((principalLiftField Q.bundle conn Y).val q) = (liftField connF Y).val q.val := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro hj conn hhor Y q
  let w := (principalHorizontalEquiv Q.bundle conn q).symm (Y.val (Q.bundle.proj q))
  let J := differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q
  have hmem : J w.val ∈ horizontalSpace F.bundle connF.connection q.val := by
    rw [← hhor q]
    exact ⟨w.val, w.property, rfl⟩
  have hp := (principalHorizontalEquiv Q.bundle conn q).apply_symm_apply
    (Y.val (Q.bundle.proj q))
  change differential Q.bundle.totalManifold S Q.bundle.proj Q.bundle.smooth_proj q w.val =
    Y.val (Q.bundle.proj q) at hp
  have hbase := (projected_differential Q hj q w.val).symm
  rw [hp] at hbase
  have hcast {p t : M} (h : p = t) :
      castTangent (T := S) h (Y.val p) = Y.val t := by subst t; rfl
  rw [hcast] at hbase
  change J w.val = (connF.horizontalLift q.val (Y.val (F.bundle.proj q.val))).val
  have he : connF.horizontalLift q.val (projectionDifferential F q.val (J w.val)) =
      ⟨J w.val, hmem⟩ := by
    have ht := connF.horizontalLift_projects q.val
      ((connF.horizontalLift q.val).symm ⟨J w.val, hmem⟩)
    rw [LinearEquiv.apply_symm_apply] at ht
    rw [ht, LinearEquiv.apply_symm_apply]
  rw [hbase] at he
  exact congrArg Subtype.val he.symm

/-- At each accessible frame the coefficient of the curvature of the ambient
connection is in the identity tangent image of the immersed subgroup. -/
private theorem curvatureCoefficient_mem (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    ∀ (q : OrbitPoints X u₀) (x y : TangentSpace S (F.bundle.proj q.val)),
      principalFormEval F.bundle (principalCurvature F.bundle connF.connection) q.val
        ![(connF.horizontalLift q.val x).val, (connF.horizontalLift q.val y).val] ∈
        LinearMap.range (groupInclusionDifferential K) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro q x y
  obtain ⟨hj, conn, hhor⟩ := Q.horizontal
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) (F.bundle.proj q.val) x
  obtain ⟨Z, hZ⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) (F.bundle.proj q.val) y
  let Yh := liftField connF Y
  let Zh := liftField connF Z
  let Yq := principalLiftField Q.bundle conn Y
  let Zq := principalLiftField Q.bundle conn Z
  let J := differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj
  let a := (bracket Yq Zq).val q
  have hab : J q a = (bracket Yh Zh).val q.val :=
    bracket_related_at Subtype.val hj J
      (fun t => differential_spec Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj t)
      Yq Zq Yh Zh q
      (Filter.Eventually.of_forall (liftField_related Q hj conn hhor Y))
      (Filter.Eventually.of_forall (liftField_related Q hj conn hhor Z))
  let ξ := principalOneForm Q.bundle conn.form q a
  have hv : a - principalFundamental Q.bundle q ξ ∈ horizontalSpace Q.bundle conn q := by
    let A₀ := principalOneForm Q.bundle conn.form q
    have hf : A₀ (principalFundamental Q.bundle q ξ) = ξ := conn.reproduces q ξ
    change A₀ (a - principalFundamental Q.bundle q ξ) = 0
    calc
      A₀ (a - principalFundamental Q.bundle q ξ) = ξ - A₀ (principalFundamental Q.bundle q ξ) :=
        LinearMap.map_sub (R := ℝ) (S := ℝ) (M := TangentSpace Q.bundle.totalManifold q)
          (M₂ := PrincipalLieAlgebra K.manifold) A₀ a (principalFundamental Q.bundle q ξ)
      _ = 0 := by rw [hf]; exact @sub_self (PrincipalLieAlgebra K.manifold) _ ξ
  have ha : J q (a - principalFundamental Q.bundle q ξ) ∈ horizontalSpace F.bundle connF.connection q.val := by
    exact (hhor q).le ⟨_, hv, rfl⟩
  have hfund : J q (principalFundamental Q.bundle q ξ) =
      principalFundamental F.bundle q.val (groupInclusionDifferential K ξ) :=
    fundamental_related Q.bundle F.bundle Subtype.val hj Subtype.val K.immersion.1 rfl Q.action q ξ
  change principalOneForm F.bundle connF.connection.form q.val
    (J q (a - principalFundamental Q.bundle q ξ)) = 0 at ha
  let A := principalOneForm F.bundle connF.connection.form q.val
  have hz : A ((bracket Yh Zh).val q.val) = groupInclusionDifferential K ξ := by
    have he : A (J q (a - principalFundamental Q.bundle q ξ)) =
        A ((bracket Yh Zh).val q.val) - groupInclusionDifferential K ξ :=
      calc
        A (J q (a - principalFundamental Q.bundle q ξ)) =
            A (J q a) - A (J q (principalFundamental Q.bundle q ξ)) :=
          LinearMap.map_sub (R := ℝ) (S := ℝ) (M := TangentSpace Q.bundle.totalManifold q)
            (M₂ := PrincipalLieAlgebra L') (A.comp (J q)) a (principalFundamental Q.bundle q ξ)
        _ = _ := by
          have hr : A (principalFundamental F.bundle q.val (groupInclusionDifferential K ξ)) =
              groupInclusionDifferential K ξ := connF.connection.reproduces q.val _
          rw [hab, hfund, hr]
    exact sub_eq_zero.mp (he.symm.trans ha)
  have hcurv := curvature_horizontal_bracket F.bundle connF.connection Yh Zh
    (fun p => (connF.horizontalLift p _).property) (fun p => (connF.horizontalLift p _).property) q.val
  have hvals : Yh.val q.val = (connF.horizontalLift q.val x).val ∧
      Zh.val q.val = (connF.horizontalLift q.val y).val := by
    change (connF.horizontalLift q.val (Y.val (F.bundle.proj q.val))).val = _ ∧
      (connF.horizontalLift q.val (Z.val (F.bundle.proj q.val))).val = _
    rw [hY, hZ]
    exact ⟨rfl, rfl⟩
  rw [hvals.1, hvals.2, hz] at hcurv
  refine ⟨-ξ, ?_⟩
  exact (LinearMap.map_neg (R := ℝ) (S := ℝ) (M := PrincipalLieAlgebra K.manifold)
    (M₂ := PrincipalLieAlgebra L') (groupInclusionDifferential K) ξ).trans hcurv.symm

open P202.Geometry.ScalarCalculus (scalarDerivative_congr vectorSmooth_mul)
open scoped ContDiff
open private smooth_rightTranslation from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem eventually_vectorSmoothAt {d : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold d .euclidean N} {f : N → ℝ} {p : N}
    (hf : VectorSmoothAt T.smoothStructure.val f p) :
    ∀ᶠ q in 𝓝 p, VectorSmoothAt T.smoothStructure.val f q := by
  obtain ⟨c, hc, hp⟩ := T.smoothStructure.property.1.1 p
  obtain ⟨U, hU, hpU, J, hJ, he⟩ := hf.2 c hc hp
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp he
  have hsource := c.open_source.mem_nhds hp
  have hcoord := ((continuous_subtype_val.continuousAt.comp (c.continuousAt hp)).preimage_mem_nhds
    (hU.mem_nhds hpU))
  filter_upwards [hsource, hcoord, hVo.mem_nhds hpV] with q hq hqU hqV
  exact SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart T f q c hc hq U hU hqU J hJ
    (Filter.eventually_of_mem (hVo.mem_nhds hqV) hV)

private theorem entry_smooth_of_derivative {h : ULift.{u} (O r) → ℝ}
    (ξ : PrincipalLieAlgebra L') (hne : scalarDerivative L' h 1 ξ ≠ 0) :
    VectorSmoothAt L'.smoothStructure.val h 1 := by
  by_contra hn
  have hn' : ¬ SmoothManifolds.PartitionData.ScalarContDiffAt (⊤ : ℕ∞)
      L'.smoothStructure.val h 1 :=
    fun hs => hn ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs)
  apply hne
  change ξ.val (scalarGerm L' h 1) = 0
  simp [scalarGerm, hn']

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

omit [ConnectedSpace M] in
private theorem offDiagonal_entry_data (connF : FrameConnection F C) {i j : Fin r} (hij : i ≠ j) :
    ∃ ξ : PrincipalLieAlgebra L',
      scalarDerivative L' (fun k : ULift.{u} (O r) => (k.down : Mat r) i j) 1 ξ = 1 := by
  let A : Mat r := Matrix.single i j 1 - Matrix.single j i 1
  have hA : A ∈ LieAlgebra.Orthogonal.so (Fin r) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]
    simp [A, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  let ξ := connF.lieMatrix.symm ⟨A, hA⟩
  refine ⟨ξ, ?_⟩
  rw [← connF.lieMatrix_apply ξ i j, LinearEquiv.apply_symm_apply]
  change A i j = 1
  simp [A, Matrix.single, hij, Ne.symm hij]

omit [ConnectedSpace M] in
/-- Smoothness of the ambient group representation follows from the entry
derivatives in the orthonormal-frame connection and the group law. -/
private theorem frameMatrix_smooth (connF : FrameConnection F C) :
    ∀ k i j, VectorSmoothAt L'.smoothStructure.val
      (fun k' : ULift.{u} (O r) => (k'.down : Mat r) i j) k := by
  classical
  let m (k : ULift.{u} (O r)) : Mat r := k.down
  have hmul (x y : ULift.{u} (O r)) : m (x * y) = m x * m y := rfl
  have hoff {i j : Fin r} (hij : i ≠ j) :
      VectorSmoothAt L'.smoothStructure.val (fun k => m k i j) 1 := by
    obtain ⟨ξ, hξ⟩ := offDiagonal_entry_data connF hij
    exact entry_smooth_of_derivative ξ (by rw [hξ]; norm_num)
  have hone (i j : Fin r) :
      VectorSmoothAt L'.smoothStructure.val (fun k => m k i j) 1 := by
    by_cases hij : i = j
    · subst j
      by_cases hex : ∃ j : Fin r, i ≠ j
      · obtain ⟨j, hij⟩ := hex
        obtain ⟨ξ, hξ⟩ := offDiagonal_entry_data connF hij
        have hs := hoff hij
        have hnonzero : ¬ ∀ᶠ k in 𝓝 (1 : ULift.{u} (O r)), m k i j = 0 := by
          intro he
          have hz := scalarDerivative_congr hs he ξ
          change scalarDerivative L' (fun k => m k i j) 1 ξ =
            ξ.val (scalarGerm L' (fun _ => 0) 1) at hz
          have hzero : scalarGerm L' (fun _ => 0) 1 = 0 := by
            apply Subtype.ext
            exact P202.Geometry.ScalarCalculus.scalarGerm_val (VectorSmoothAt.const _ 0 _)
          rw [hzero, map_zero, hξ] at hz
          norm_num at hz
        obtain ⟨a, ha, haz⟩ : ∃ a, VectorSmoothAt L'.smoothStructure.val (fun k => m k i j) a ∧
            m a i j ≠ 0 := by
          by_contra! hn
          exact hnonzero ((eventually_vectorSmoothAt hs).mono hn)
        have hcomp : VectorSmoothAt L'.smoothStructure.val (fun k => m (k * a) i j) 1 :=
          VectorSmoothAt.comp (g := fun k : ULift.{u} (O r) => k * a)
            L'.smoothStructure.property.1.1 (by simpa only [one_mul] using ha) (smooth_rightTranslation H' a 1)
        have hsum : VectorSmoothAt L'.smoothStructure.val
            (fun k => ∑ h : Fin r, if h = i then 0 else m k i h * m a h j) 1 := by
          apply VectorSmoothAt.sum
          intro h
          by_cases hhi : h = i
          · simpa only [hhi, ite_true] using VectorSmoothAt.const L'.smoothStructure.val (0 : ℝ) 1
          · simpa only [hhi, ite_false] using vectorSmooth_mul (hoff (Ne.symm hhi))
              (VectorSmoothAt.const L'.smoothStructure.val (m a h j) 1)
        apply VectorSmoothAt.congr ((hcomp.prod hsum).postcomp
          (show ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (z.1 - z.2) / m a i j) by fun_prop))
        apply Filter.Eventually.of_forall
        intro k
        change (m (k * a) i j - _) / m a i j = m k i i
        have hmulApply : m (k * a) i j = ∑ h : Fin r, m k i h * m a h j :=
          (congrArg (fun M : Mat r => M i j) (hmul k a)).trans Matrix.mul_apply
        erw [hmulApply, ← Finset.sum_sub_distrib]
        have hsumEq : (∑ h : Fin r, (m k i h * m a h j -
            if h = i then 0 else m k i h * m a h j)) = m k i i * m a i j := by
          rw [Finset.sum_eq_single i] <;> simp_all
        rw [hsumEq, mul_div_cancel_right₀ _ haz]
      · have hd : dim r = 0 := by
          haveI : IsEmpty (Specs.Geo0702.Core.OrthogonalGroup.Plane r) :=
            ⟨fun p => hex ⟨p.val.1, fun h => hex ⟨p.val.2,
              fun h' => p.property.ne (h.symm.trans h')⟩⟩⟩
          exact Fintype.card_of_isEmpty
        obtain ⟨c, hc, hp⟩ := L'.smoothStructure.property.1.1 (1 : ULift.{u} (O r))
        haveI : Subsingleton (ModelSpace (dim r) .euclidean) := hd ▸
          (inferInstance : Subsingleton (ModelSpace 0 .euclidean))
        apply (VectorSmoothAt.const _ (m 1 i i) 1).congr
        filter_upwards [c.open_source.mem_nhds hp] with a ha
        have : a = 1 := c.injOn ha hp (Subsingleton.elim _ _)
        rw [this]
    · exact hoff hij
  intro k i j
  have hterm (h : Fin r) :
      VectorSmoothAt L'.smoothStructure.val (fun q => m (q * k⁻¹) i h) k :=
    VectorSmoothAt.comp (g := fun q : ULift.{u} (O r) => q * k⁻¹)
      L'.smoothStructure.property.1.1 (by simpa only [mul_inv_cancel] using hone i h) (smooth_rightTranslation H' k⁻¹ k)
  apply (VectorSmoothAt.sum fun h => vectorSmooth_mul (hterm h)
    (VectorSmoothAt.const L'.smoothStructure.val (m k h j) k)).congr
  apply Filter.Eventually.of_forall
  intro q
  change (∑ h : Fin r, m (q * k⁻¹) i h * m k h j) = m q i j
  exact (Matrix.mul_apply (M := m (q * k⁻¹)) (N := m k) (i := i) (k := j)).symm.trans
    (congrArg (fun A : Mat r => A i j) ((hmul (q * k⁻¹) k).symm.trans
      (congrArg m (inv_mul_cancel_right q k))))

open Geo0702 (BasedPath)
open Specs.Geo0702.Core.TransportData (fiberCastValue basedTransportValue)
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)
open SmoothManifolds.PathIntegrationData
open Geo0702.Holonomy.HorizontalPaths (horizontalFrame_transport_on_own_subdivision)
open private projectionPath_smooth basedTransport_of_frameTrace frame_cast_congr
  act_frame_cast exists_act_eq_of_same_fiber from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
open private basedTransport_pairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureSpan

private theorem transported_frame_in_leaf (Q : LeafPrincipal hC X u₀ D K)
    (hsur : Projection X u₀ D) (hreach : HorizontalEndpoints X u₀)
    {a b : ℝ} {p : M} (γ : BasedPath S a b u₀.val.1 p)
    (T : E u₀.val.1 ≃ₗ[ℝ] E p) (hT : ∀ z, T z = basedTransportValue C γ z) :
    letI := F.topology
    ∃ (q : OrbitPoints X u₀) (hq : q.val.val.1 = p),
      ∀ z, fiberCastValue hq (q.val.val.2.val z) = T (u₀.val.2.val z) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  obtain ⟨q₀, hq₀⟩ := hsur.choose_spec.1 p
  have hbase : q₀.val.val.1 = p := (F.projection q₀.val).symm.trans hq₀
  obtain ⟨l, h, hlh, d, c, hc, hstart, hend⟩ := (hreach q₀.val).mp q₀.property
  let t₀ : Icc l h := ⟨l, left_mem_Icc.mpr hlh⟩
  let t₁ : Icc l h := ⟨h, right_mem_Icc.mpr hlh⟩
  let β₀ : PiecewiseSmoothPath S l h :=
    ⟨hlh, fun t => (c t).val.1, projectionPath_smooth (F := F) («ω» := connF) hlh d c hc⟩
  let β : BasedPath S l h u₀.val.1 p :=
    ⟨β₀, congrArg (fun w => w.val.1) hstart,
      (congrArg (fun w => w.val.1) hend).trans hbase⟩
  have hcurve (t : Icc l h) : (c t).val.1 = β₀ t := rfl
  have htval := basedTransport_of_frameTrace (C := C) β c hcurve
    (horizontalFrame_transport_on_own_subdivision F (frameMatrix_smooth connF) connF
      β₀ d c hcurve hc t₀ t₁)
  have hβ (z : Euclidean r) :
      basedTransportValue C β (u₀.val.2.val z) = fiberCastValue hbase (q₀.val.val.2.val z) :=
    (congrArg (basedTransportValue C β)
      (frame_cast_congr hstart ((hcurve t₀).trans β.property.1) rfl z)).symm.trans
      ((htval z).trans (frame_cast_congr hend ((hcurve t₁).trans β.property.2) hbase z))
  obtain ⟨U, hU⟩ := Geo0702.Holonomy.CurvatureSpan.basedTransportEquiv C β
  let loop := γ.concat β.reverse
  let L₀ := T.trans U.symm
  have hloop (z : E u₀.val.1) : L₀ z = basedTransportValue C loop z := by
    change U.symm (T z) = loop.parallelTransport C z
    have ht : T z = γ.parallelTransport C z := hT z
    have hu (w) : U w = β.parallelTransport C w := hU w
    rw [BasedPath.parallelTransport_concat, ← ht]
    calc
      U.symm (T z) = β.reverse.parallelTransport C (β.parallelTransport C (U.symm (T z))) :=
        ((β.parallelTransport_reverse C).1 _).symm
      _ = _ := by rw [← hu, U.apply_symm_apply]
  have horth : L₀ ∈ fiberOrthogonalGroupValue (g.form u₀.val.1) := by
    intro z w
    change g.form u₀.val.1 (L₀ z) (L₀ w) = _
    rw [hloop, hloop]
    exact basedTransport_pairing C g hC loop z w
  let A : fiberOrthogonalGroupValue (g.form u₀.val.1) := ⟨L₀, horth⟩
  have hA : A ∈ fullHolonomyValue C g hC u₀.val.1 := ⟨_, _, loop, hloop⟩
  let e : MetricFrame (r := r) (g.form u₀.val.1) :=
    ⟨u₀.val.2.val.trans L₀, fun z w => (horth _ _).trans (u₀.val.2.property z w)⟩
  let u' : {_p : FrameTotal g // True} := ⟨⟨u₀.val.1, e⟩, trivial⟩
  obtain ⟨k, hk'⟩ := exists_act_eq_of_same_fiber (F := F) u₀ u'
    ((F.projection u₀).trans (F.projection u').symm)
  obtain ⟨hkb, hkv⟩ := act_frame_cast (F := F) u₀ k
  have hk (z : Euclidean r) : L₀ (u₀.val.2.val z) =
      u₀.val.2.val ((k.down : Mat r) *ᵥ z) :=
    (frame_cast_congr hk' hkb rfl z).symm.trans (hkv z)
  have hkMem : k ∈ K.subgroup := by
    change k ∈ (K.subgroup : Set _)
    rw [K.carrier_eq]
    exact ⟨A, hA, hk⟩
  let q := Q.bundle.action.act q₀ ⟨k, hkMem⟩
  have haq : q.val = F.bundle.action.act q₀.val k := Q.action q₀ ⟨k, hkMem⟩
  obtain ⟨hb, hbval⟩ := act_frame_cast (F := F) q₀.val k
  have hq : q.val.val.1 = p := (congrArg (fun w => w.val.1) haq).trans (hb.trans hbase)
  refine ⟨q, hq, fun z => ?_⟩
  have htrans {x y z : M} (h : x = y) (h' : y = z) (v : E x) :
      fiberCastValue (h.trans h') v = fiberCastValue h' (fiberCastValue h v) := by
    cases h
    cases h'
    rfl
  rw [frame_cast_congr haq hq (hb.trans hbase), htrans hb hbase, hbval, ← hβ, ← hU, ← hk]
  change U (U.symm (T (u₀.val.2.val z))) = _
  exact U.apply_symm_apply _

/-- In an accessible orthonormal frame, curvature entries are the coordinates
of the corresponding transported endomorphism in the initial frame. -/
theorem curvatureSpan_le_holonomyLieAlgebra (Q : LeafPrincipal hC X u₀ D K)
    (hsur : Projection X u₀ D) (hreach : HorizontalEndpoints X u₀)
    (R : Tensor B) (hR : Represents C R) :
    curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  have hcurv := (Geo0702.Holonomy.FrameCurvature.comparison connF R (frameMatrix_smooth connF) hR).1
  have hspan := (Geo0702.Holonomy.CurvatureSpan.orthonormal_frame_span C R g u₀.val.1
    hR hC u₀.val.2.val u₀.val.2.property).1
  unfold curvatureSpanInFrame
  dsimp only
  erw [hspan, ← Submodule.span_image]
  apply Submodule.span_le.mpr
  rintro A ⟨_, ⟨p, a, b, γ, x, y, T, hT, rfl⟩, rfl⟩
  obtain ⟨q, hq, hqval⟩ := transported_frame_in_leaf Q hsur hreach γ T hT
  let e := u₀.val.2.val.trans T
  have he : ∀ z, fiberCastValue hq (q.val.val.2.val z) = e z := hqval
  have hproj : F.bundle.proj q.val = p := (F.projection q.val).trans hq
  let x' : TangentSpace S (F.bundle.proj q.val) := castTangent hproj.symm x
  let y' : TangentSpace S (F.bundle.proj q.val) := castTangent hproj.symm y
  let η := principalFormEval F.bundle (principalCurvature F.bundle connF.connection) q.val
        ![(connF.horizontalLift q.val x').val, (connF.horizontalLift q.val y').val]
  obtain ⟨ξ, hξ⟩ := curvatureCoefficient_mem Q q x' y'
  refine ⟨ξ, ?_⟩
  change (connF.lieMatrix (groupInclusionDifferential K ξ) : Mat r) = _
  rw [show groupInclusionDifferential K ξ = η from hξ]
  ext i j
  have hc := hcurv q.val x' y' i j
  change (connF.lieMatrix η : Mat r) i j = _ at hc
  rw [hc]
  simp only [LinearEquiv.coe_coe, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, LinearEquiv.arrowCongr_apply]
  change g.form (F.bundle.proj q.val) (R.val _ x' y' (frameColumn F q.val j))
      (frameColumn F q.val i) = (e.symm (R.val p x y (e (Pi.single j 1)))) i
  have hef (z w) : g.form p (e z) (e w) = dotProduct z w := by
    change g.form p (T (u₀.val.2.val z)) (T (u₀.val.2.val w)) = _
    rw [hT, hT]
    exact (basedTransport_pairing C g hC γ _ _).trans (u₀.val.2.property z w)
  have hcol (k : Fin r) : fiberCastValue hproj (frameColumn F q.val k) = e (Pi.single k 1) := by
    change fiberCastValue hproj (cast (congrArg E (F.projection q.val).symm) (q.val.val.2.val (Pi.single k 1))) = _
    rw [← he]
    have hcomp {a b c : M} (h : a = b) (k : b = c) (z : E a) :
        fiberCastValue k (cast (congrArg E h) z) = fiberCastValue (h.trans k) z := by
      cases h
      cases k
      rfl
    exact hcomp (F.projection q.val).symm hproj _
  have hpair {p p' : M} (h : p = p') (v w : TangentSpace S p') (s t : E p) :
      g.form p (R.val p (castTangent h.symm v) (castTangent h.symm w) s) t =
      g.form p' (R.val p' v w (fiberCastValue h s)) (fiberCastValue h t) := by
    cases h
    rfl
  rw [hpair hproj, hcol, hcol]
  let z := R.val p x y (e (Pi.single j 1))
  calc
    g.form p z (e (Pi.single i 1)) =
        g.form p (e (e.symm z)) (e (Pi.single i 1)) := by rw [e.apply_symm_apply]
    _ = e.symm z i := by rw [hef, dotProduct_single, mul_one]

end FrameLeaf

theorem verticalAlgebraExists_conditional
    (leafBundle : LeafBundleExists.{u, v}) : VerticalAlgebraExists.{u, v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC R hR
  obtain ⟨L, H, F, connF, X, hleaf⟩ := leafBundle g C hC
  letI := F.topology
  refine ⟨L, H, F, connF, X, fun u₀ => ?_⟩
  obtain ⟨D, _, hreach, hsur, _, K, ⟨Q⟩⟩ := hleaf u₀
  exact ⟨D, K, Q, verticalTangent_of_connection Q, curvatureSpan_le_holonomyLieAlgebra Q hsur hreach R hR⟩

end Geo0702.Holonomy.VerticalAlgebra

universe v8_closure_2bab715aeb15bbbd_u0 v8_closure_2bab715aeb15bbbd_u1
theorem _root_.«Geo0702».«Holonomy».«VerticalAlgebra».«verticalAlgebraExists» : _root_.«Specs».«Geo0702».«Holonomy».«VerticalAlgebra».«VerticalAlgebraExists».{v8_closure_2bab715aeb15bbbd_u0, v8_closure_2bab715aeb15bbbd_u1} :=
  @_root_.«Geo0702».«Holonomy».«VerticalAlgebra».«verticalAlgebraExists_conditional».{v8_closure_2bab715aeb15bbbd_u0, v8_closure_2bab715aeb15bbbd_u1} (@_root_.«Geo0702».«Holonomy».«LeafBundle».«leafBundleExists».{v8_closure_2bab715aeb15bbbd_u0, v8_closure_2bab715aeb15bbbd_u1})
