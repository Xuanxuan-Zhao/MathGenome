import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LiftConnection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
import Mathlib.Geometry.Manifold.BumpFunction
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Bundles.ConnectionCharts
open SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open Specs.Geo0702.Holonomy.PrincipalDifferential FormData
open private smooth_orbit smooth_rightAction smooth_conjugation castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private actionDifferential_split intrinsicId intrinsicConst from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private chain castChain changeField from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open LieBrackets
open scoped Topology
set_option maxHeartbeats 600000
noncomputable section
universe u v
local notation "TS" => TangentData.TangentSpace
variable {n m d : ℕ} {M N G P Q : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P] [TopologicalSpace Q]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {B : SmoothPrincipalBundle S L H P}

theorem ev_pull {f : N → M} (hf : IsSmooth T S f) (A : LieForm S L 1) (x : N) (v : TS T x) :
    ev (vectorPullback f hf A) x v = ev A (f x) (differential T S f hf x v) := by
  apply congrArg (principalLieCoordinates L).symm
  funext i
  exact FormPullbackResults.pullback_apply T S f (differential T S f hf) 1 (A i).val x (fun _ => v)

private theorem dEq {f g : N → M} (hf : IsSmooth T S f) (hg : IsSmooth T S g)
    (e : f = g) {x : N} {q : M} (a : f x = q) (b : g x = q) (v : TS T x) :
    castTangent (T := S) a (differential T S f hf x v) =
    castTangent (T := S) b (differential T S g hg x v) := by subst g; rfl

private theorem theta_cast (H : LieStructure L) (g : G) (v : TS L g) :
    theta H g v = castTangent (T := L) (inv_mul_cancel g)
      (differential L L _ (left_translation_smooth H g⁻¹) g v) := by
  have aux {x y : G} (h : x = y) :
      Eq.rec (motive := fun z _ => TS L x →ₗ[ℝ] TS L z) LinearMap.id h =
        castTangent (T := L) h := by cases h; rfl
  unfold theta
  rw [aux]; rfl

theorem orbit (B : SmoothPrincipalBundle S L H P) (p : P) (g : G) (v : TS L g) :
    differential L B.totalManifold _ (smooth_orbit B p) g v =
      principalFundamental B (B.action.act p g) (theta H g v) := by
  rw [theta_cast]
  refine Eq.trans ?_ (castChain (left_translation_smooth H g⁻¹)
    (smooth_orbit B (B.action.act p g)) (inv_mul_cancel g) (B.action.act_one _) v).symm
  refine dEq (smooth_orbit B p) (smooth_comp (left_translation_smooth H g⁻¹)
    (smooth_orbit B (B.action.act p g))) ?_ rfl _ v
  funext y
  simp [B.action.act_mul]

theorem chart : chartType := by
  intro n d M G P _ _ _ _ S L H B t ω h m N _ T σ hσ g hg x v
  rw [actionDifferential_split, orbit, map_add, h.1, h.2]

theorem pull : pullType := by
  intro n d M G P _ _ _ _ S L H B m N Q _ _ T D f hf he ω
  refine ⟨⟨vectorPullback f hf ω.form, ?_, ?_⟩, rfl⟩
  · intro q ξ
    change ev (vectorPullback f hf ω.form) q _ = _
    refine (ev_pull (L := L) hf ω.form q (principalFundamental D q ξ)).trans ?_
    have h : differential _ _ f hf q (principalFundamental D q ξ) =
        principalFundamental B (f q) ξ := by
      refine (castChain (smooth_orbit D q) hf (D.action.act_one q) rfl ξ).trans ?_
      exact dEq (smooth_comp (smooth_orbit D q) hf) (smooth_orbit B (f q))
        (funext (he q)) _ (B.action.act_one _) ξ
    refine (congrArg (ev (L := L) ω.form (f q)) h).trans ?_
    exact ω.reproduces _ _
  · intro q g v
    change ev (vectorPullback f hf ω.form) _ _ = principalAdjoint H _ (ev (vectorPullback f hf ω.form) _ _)
    refine (ev_pull (L := L) hf ω.form _ (principalRightDifferential D g q v)).trans ?_
    refine Eq.trans ?_ (congrArg (principalAdjoint H g⁻¹) (ev_pull (L := L) hf ω.form q v)).symm
    have h : castTangent (T := B.totalManifold) (he q g)
        (differential _ _ f hf _ (principalRightDifferential D g q v)) =
        principalRightDifferential B g (f q) (differential _ _ f hf q v) := by
      refine (castChain (smooth_rightAction D g) hf rfl (he q g) v).trans ?_
      refine Eq.trans ?_ (castChain hf (smooth_rightAction B g) rfl rfl v).symm
      exact dEq _ _ (funext fun y => he y g) _ _ v
    have aux {x y : P} (e : x = y) (w : TS B.totalManifold x) :
        ev (L := L) ω.form x w = ev (L := L) ω.form y (castTangent (T := B.totalManifold) e w) := by cases e; rfl
    refine (aux (he q g) _).trans ((congrArg (ev (L := L) ω.form _) h).trans ?_)
    exact ω.equivariant _ _ _

def test (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L) {f : N → M}
    (hf : IsSmooth T S f) (x : N) (v : TS T x) :=
  A (f x) (differential T S f hf x v)

private theorem test_eq (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L) {f g : N → M}
    (hf : IsSmooth T S f) (hg : IsSmooth T S g) (e : ∀ x, f x = g x)
    (x : N) (v : TS T x) : test A hf x v = test A hg x v := by
  cases funext e; rfl

variable {I : Type v} (C : Cover B I) {t : ℝ}

theorem compatible_of_laws {ω : PrincipalForm B 1} (h : Laws B t ω) :
    Compatible C t (restrict C ω) := by
  intro i j k X _ R a b g ha hb hg he x v
  unfold restrict
  have step (l : I) {z : X → C.U l} (hz : IsSmooth R (base C l) z) :
      ev (L := L) (vectorPullback _ (C.s l).smooth ω) (z x) (differential R _ z hz x v) =
      test (ev (L := L) ω) (smooth_comp hz (C.s l).smooth) x v :=
    (ev_pull (L := L) (C.s l).smooth ω _ _).trans (congrArg (ev (L := L) ω _) (chain hz (C.s l).smooth x v))
  refine (step j hb).trans ?_
  refine Eq.trans ?_ (congrArg (fun y => principalAdjoint H (g x)⁻¹ y + t • theta H (g x) (differential R L g hg x v)) (step i ha)).symm
  exact (test_eq (ev (L := L) ω) (smooth_comp hb (C.s j).smooth)
    (smoothChangeOfSection B _ (smooth_comp ha (C.s i).smooth) g hg) he x v).trans
      (chart B t ω h R _ (smooth_comp ha (C.s i).smooth) g hg x v)

theorem ev_ext {A A' : LieForm S L 1} (h : ∀ p v, ev A p v = ev A' p v) : A = A' := by
  funext i
  apply Subtype.ext
  funext p
  apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS S p))).injective
  apply LinearMap.ext
  intro v
  have eq := congrFun ((principalLieCoordinates L).symm.injective (h p v)) i
  change ExteriorData.evaluate (TS S p) 1 ((A i).val p) (fun _ => v) =
    ExteriorData.evaluate (TS S p) 1 ((A' i).val p) (fun _ => v) at eq
  rw [CartanResults.evaluate_degree_one, CartanResults.evaluate_degree_one] at eq
  exact eq

open GeoEleven GeoEleven.GenomeAtlas
open scoped Manifold
open scoped ContDiff
set_option linter.overlappingInstances false
private theorem compressAux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (x : M) (U : Set M) (hu : U ∈ 𝓝 x) :
    ∃ f : M → M, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f ∧ (∀ y, f y ∈ U) ∧ f =ᶠ[𝓝 x] id := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  have hy := c.map_source hx
  have hu' : c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    (c.continuousAt_symm hy).preimage_mem_nhds (by rw [c.left_inv hx]; exact hu)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (c.open_target.mem_nhds hy) hu')
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) x).mem_iff.mp
    ((c.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds (c x) hr))
  let g (z : M) := b z • (c z - c x) + c x
  have hg (z : M) : g z ∈ c.target ∩ c.symm ⁻¹' U := by
    apply hr'
    rw [Metric.mem_ball,dist_eq_norm]
    unfold g
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg b.nonneg]
    by_cases hz : b z = 0
    · simpa [hz] using hr
    have h : dist (c z) (c x) < r := hb (subset_tsupport b hz)
    rw [dist_eq_norm] at h
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) h
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g :=
    (b.contMDiff_smul ((contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := x)).sub
      contMDiffOn_const)).add contMDiff_const
  refine ⟨c.symm ∘ g, ?_, fun z => (hg z).2, ?_⟩
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := x)).comp_contMDiff hs
      (fun z => (hg z).1)
  · filter_upwards [b.eventuallyEq_one, c.open_source.mem_nhds hx] with z hz hz'
    change b z = 1 at hz
    simp [g,hz,c.left_inv hz']
open private differential_congr_germ transportTangent from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LiftConnection
open private scalarSmooth_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine

theorem compress (S : Manifold n .euclidean M) (x : M) (U : Set M) (hu : U ∈ 𝓝 x) :
    ∃ f : M → M, IsSmooth S S f ∧ (∀ y, f y ∈ U) ∧ f =ᶠ[𝓝 x] id := by
  let a := ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean n)
  obtain ⟨_,_,ha⟩ := GenomeAtlas.fromGenome a S
  have := S.topologicalManifold.hausdorff
  obtain ⟨f,hf,h,e⟩ := compressAux (E := ModelData.Euclidean n) x U hu
  exact ⟨f,(GenomeAtlas.smoothMaps ha ha f).1.mp hf,h,e⟩

theorem test_germ (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L) {f g : N → M}
    (hf : IsSmooth T S f) (hg : IsSmooth T S g) {x : N} (e : f =ᶠ[𝓝 x] g)
    (v : TS T x) : test A hf x v = test A hg x v := by
  have eq := (differential_exists T S g hg x).unique
    (differential_congr_germ e (differential_spec T S f hf x)) (differential_spec T S g hg x)
  have aux {y z : M} (h : y = z) (w : TS S y) :
      A y w = A z (transportTangent (T := S) h w) := by cases h; rfl
  exact (aux e.eq_of_nhds _).trans (congrArg (A (g x)) (LinearMap.congr_fun eq v))

private theorem mulSm (H : LieStructure L) {g h : N → G} (hg : IsSmooth T L g)
    (hh : IsSmooth T L h) : IsSmooth T L (fun x => g x * h x) :=
  smooth_comp (differential_pair L L T H.productCoordinates H.productManifold H.productAtlas
    g h hg hh).1 H.multiplication_smooth

private theorem adOne (H : LieStructure L) (v : PrincipalLieAlgebra L) :
    principalAdjoint H 1 v = v := by
  have hi : IsSmooth L L id := manifoldContDiff_id _ _ L.smoothStructure.property.1
  exact (dEq (smooth_conjugation H 1) hi (by funext; simp) (by simp : 1 * (1:G) * 1⁻¹ = 1)
    rfl v).trans (intrinsicId _ _ hi)

private theorem adMul (H : LieStructure L) (g h : G) (v : PrincipalLieAlgebra L) :
    principalAdjoint H (g*h) v = principalAdjoint H g (principalAdjoint H h v) := by
  refine Eq.trans ?_ (castChain (smooth_conjugation H h) (smooth_conjugation H g)
    (by simp : h * 1 * h⁻¹ = 1) (by simp : g * 1 * g⁻¹ = 1) v).symm
  exact dEq (smooth_conjugation H (g*h)) (smooth_comp (smooth_conjugation H h)
    (smooth_conjugation H g)) (by funext; simp [mul_assoc]) (by simp) _ v

private theorem thetaOne (H : LieStructure L) (v : PrincipalLieAlgebra L) :
    theta H 1 v = v := by
  have hi : IsSmooth L L id := manifoldContDiff_id _ _ L.smoothStructure.property.1
  rw [theta_cast]
  exact (dEq _ hi (by funext; simp) _ rfl v).trans (intrinsicId _ _ hi)

open Specs.GeoEleven.MaurerForm
local notation "Euc" => ModelData.Euclidean
private theorem thetaMul (H : LieStructure L) {g h : N → G} (hg : IsSmooth T L g)
    (hh : IsSmooth T L h) (x : N) (v : TS T x) :
    test (theta H) (mulSm H hg hh) x v =
    principalAdjoint H (h x)⁻¹ (test (theta H) hg x v) + test (theta H) hh x v := by
  let a := ContinuousLinearEquiv.refl ℝ (Euc d)
  let b := ContinuousLinearEquiv.refl ℝ (Euc m)
  obtain ⟨_,_,c,im,lg,ha,_⟩ := GenomeGroup.fromGenome a L H
  obtain ⟨c',im',hb⟩ := GenomeAtlas.fromGenome b T
  obtain ⟨K,hk,_⟩ := GenomeTangent.fiberComparison a L ha
  obtain ⟨D,hd,_⟩ := GenomeTangent.fiberComparison b T hb
  let J := 𝓘(ℝ,Euc d)
  let I' := 𝓘(ℝ,Euc m)
  obtain ⟨_,ht,_,hm,_⟩ := BMaurer.groupTheorem H a K ha hk
  obtain ⟨w,rfl⟩ := (D x).surjective v
  have aux {f : N → G} (hf : IsSmooth T L f) :
      test (theta H) hf x (D x w) =
        K 1 (maurerFormValue (E := Euc d) (f x) (fun _ => mfderiv I' J f x w)) := by
    unfold test
    rw [GenomeTangent.naturality b a T L hb ha D K hd hk f
      ((GenomeAtlas.smoothMaps hb ha f).1.mpr hf) x _ (differential_spec _ _ _ hf _) w]
    refine Eq.trans ?_ (ht (f x) (mfderiv I' J f x w)).symm
    rw [theta_cast]
    have eq {p q : G} (e : p = q) (u : TS L p) :
        castTangent (T := L) e u = (e ▸ u : TS L q) := by cases e; rfl
    exact eq _ _
  rw [aux,aux hg,aux hh]
  have dg := ((GenomeAtlas.smoothMaps hb ha g).1.mpr hg).mdifferentiableAt (x := x) (by simp)
  have dh := ((GenomeAtlas.smoothMaps hb ha h).1.mpr hh).mdifferentiableAt (x := x) (by simp)
  have dm := (contMDiff_mul J ∞ : ContMDiff (J.prod J) J ∞ (fun z : G × G => z.1*z.2)).mdifferentiableAt
    (x := (g x,h x)) (by simp)
  have eq := mfderiv_comp x dm (dg.prodMk dh)
  rw [mfderiv_prodMk dg dh] at eq
  exact (congrArg (fun A : TangentSpace I' x →L[ℝ] TangentSpace J (g x*h x) =>
    K 1 (maurerFormValue (E := Euc d) (g x*h x) (fun _ => A w))) eq).trans
    (hm (g x) (h x) (mfderiv I' J g x w) (mfderiv I' J h x w))

private theorem fiberSmooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ,E) ∞ G]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    (f : N → E) (h : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E).tangent ∞
      (fun x => (⟨(1:G),f x⟩ : TangentBundle 𝓘(ℝ,E) G))) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f := by
  let J := 𝓘(ℝ,E)
  let e := trivializationAt E (TangentSpace J : G → Type _) (1 : G)
  have hmem : (1 : G) ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace J) 1
  let A : E ≃L[ℝ] E := (tangentSpaceCastModel J (1 : G)).symm.trans
    (e.continuousLinearEquivAt ℝ 1 hmem)
  intro x
  have hx : ContMDiffAt 𝓘(ℝ,F) J ∞ (fun y => A (f y)) x :=
    (Bundle.contMDiffAt_totalSpace.mp (h x)).2
  simpa [Function.comp_def] using A.symm.contDiff.contMDiff.contMDiffAt.comp x hx

private theorem smoothMC {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space G] [SecondCountableTopology G] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    (g : N → G) (hg : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g)
    (X : ∀ x : N, TangentSpace 𝓘(ℝ,F) x)
    (hX : Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ,F) X) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞
      (fun x => maurerFormValue (E := E) (g x) (fun _ => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g x (X x))) := by
  let J := 𝓘(ℝ,E)
  have h := (GeoEleven.contMDiff_tangentMapFamily
    (contMDiff_mul J ∞ : ContMDiff (J.prod J) J ∞ (fun p : G × G => p.1*p.2))).comp
      (hg.inv.prodMk ((GeoEleven.contMDiff_tangentMap hg).comp hX))
  apply fiberSmooth (G := G)
  apply h.congr
  intro x
  exact Bundle.TotalSpace.ext (inv_mul_cancel (g x)).symm HEq.rfl

open Specs.Geo0702.Euler.ExteriorCalculus SmoothManifolds.VectorFieldData
open SmoothManifolds.TangentBundleData
set_option backward.isDefEq.respectTransparency false

def gauge (H : LieStructure L) (t : ℝ) (g : G) (a : PrincipalLieAlgebra L) (b : PrincipalLieAlgebra L) :=
  principalAdjoint H g⁻¹ a + t • b

private theorem evalSmooth (A : LieForm T L 1) (X : SmoothField (cotangentValue T).tangent)
    (i : Fin d) : PartitionData.ScalarSmooth T.smoothStructure.val
      (fun x => principalLieCoordinates L (ev A x (X.val x)) i) := by
  have e : (fun x => principalLieCoordinates L (ev A x (X.val x)) i) =
      fun x => ExteriorData.evaluate _ 1 ((A i).val x) (fun _ => X.val x) :=
    funext fun x => congrFun ((principalLieCoordinates L).apply_symm_apply _) i
  rw [e]
  exact InvariantExteriorFormulaResults.evaluation_smooth (cotangentValue T)
    (formBundleValue T 1) (A i).val (A i).property (fun _ => X)

private theorem gaugeSmooth (H : LieStructure L) (t : ℝ) (A : LieForm T L 1)
    {g : N → G} (hg : IsSmooth T L g)
    (Y : SmoothField (cotangentValue T).tangent) (i : Fin d) :
    PartitionData.ScalarSmooth T.smoothStructure.val (fun x => principalLieCoordinates L
      (gauge H t (g x) (ev A x (Y.val x)) (test (theta H) hg x (Y.val x))) i) := by
  let a := ContinuousLinearEquiv.refl ℝ (Euc d)
  let b := ContinuousLinearEquiv.refl ℝ (Euc m)
  obtain ⟨_,_,c,im,lg,ha,_⟩ := GenomeGroup.fromGenome a L H
  obtain ⟨c',im',hb⟩ := GenomeAtlas.fromGenome b T
  have := T.topologicalManifold.hausdorff
  have := T.topologicalManifold.secondCountable
  obtain ⟨K,hk,_⟩ := GenomeTangent.fiberComparison a L ha
  obtain ⟨U,D,hd,⟨⟨e,he⟩,_⟩,_⟩ := GenomeSections.sectionComparison.{0,u,0,u} b T hb
  obtain ⟨Z,hZ⟩ := changeField U Y
  obtain ⟨⟨X,hX⟩,rfl⟩ := e.surjective Z
  have hXY (x : N) : Y.val x = D x (X x) := (congrFun hZ x).symm.trans (he _ x)
  let J := 𝓘(ℝ,Euc d)
  let I' := 𝓘(ℝ,Euc m)
  have hs := (GenomeAtlas.smoothMaps hb ha g).1.mpr hg
  obtain ⟨_,ht,_,_,⟨R,hR,hr,_⟩⟩ := BMaurer.groupTheorem H a K ha hk
  let W : Euc d ≃L[ℝ] Euc d :=
    ((K 1).trans (principalLieCoordinates L)).toContinuousLinearEquiv
  let V (x : N) := principalLieCoordinates L (ev A x (Y.val x))
  have hv : ContMDiff I' J ∞ V := by
    apply contMDiff_pi_module_iff.mpr
    exact fun j => (scalarSmooth_iff hb _).mpr (evalSmooth A Y j)
  have hRi : ContMDiff I' 𝓘(ℝ,Euc d →L[ℝ] Euc d) ∞ (fun x => (R (g x)⁻¹ : Euc d →L[ℝ] Euc d)) := (Units.contMDiff_val (𝕜 := ℝ) (R := Euc d →L[ℝ] Euc d) (n := ∞)).comp (hR.comp hs.inv)
  have h1 := hRi.clm_apply (W.symm.contDiff.contMDiff.comp hv)
  have h2 := smoothMC g hs X hX
  have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.contMDiff.comp
    (W.contDiff.contMDiff.comp (h1.add ((t • ContinuousLinearMap.id ℝ (Euc d)).contDiff.contMDiff.comp h2)))
  apply (scalarSmooth_iff hb _).mp
  apply h3.congr
  intro x
  change principalLieCoordinates L _ i = principalLieCoordinates L (K 1
    ((R (g x)⁻¹ : Euc d →L[ℝ] Euc d) (W.symm (V x)) +
      t • maurerFormValue (E := Euc d) (g x) (fun _ => mfderiv I' J g x (X x)))) i
  have eq : K 1 (W.symm (V x)) = ev A x (Y.val x) :=
    (principalLieCoordinates L).injective (W.apply_symm_apply _)
  rw [map_add,map_smul,hr,eq]
  unfold gauge test
  rw [show differential T L g hg x (Y.val x) = K (g x) (mfderiv I' J g x (X x)) from
    (congrArg _ (hXY x)).trans (GenomeTangent.naturality b a T L hb ha D K hd hk g hs x _
      (differential_spec T L g hg x) (X x))]
  have hmc := ht (g x) (mfderiv I' J g x (X x))
  change K 1 (maurerFormValue (E := Euc d) (g x) (fun _ => mfderiv I' J g x (X x))) = _ at hmc
  rw [hmc,theta_cast]
  have aux {p q : G} (e : p = q) (u : TS L p) :
      castTangent (T := L) e u = (e ▸ u : TS L q) := by cases e; rfl
  rw [aux]

private theorem smId (T : Manifold m .euclidean N) : IsSmooth T T id :=
  manifoldContDiff_id _ _ T.smoothStructure.property.1

private theorem test_comp {k : ℕ} {X : Type u} [TopologicalSpace X] {R : Manifold k .euclidean X}
    (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L) {a : N → M} (ha : IsSmooth T S a)
    {f : X → N} (hf : IsSmooth R T f) (x : X) (v : TS R x) :
    test A (smooth_comp hf ha) x v = test A ha (f x) (differential R T f hf x v) :=
  congrArg (A _) (chain hf ha x v).symm

private theorem test_local {a : N → M} (ha : IsSmooth T S a)
    (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L)
    {f : N → N} (hf : IsSmooth T T f) {x : N} (e : f =ᶠ[𝓝 x] id) (v : TS T x) :
    test A (smooth_comp hf ha) x v = test A ha x v :=
  test_germ A _ _ (e.mono fun _ h => congrArg a h) v

structure Param (T : Manifold m .euclidean N) where
  i : I
  a : N → C.U i
  ha : IsSmooth T (base C i) a
  g : N → G
  hg : IsSmooth T L g

variable {C}
namespace Param
variable (z : Param C T)

def point (x : N) := B.action.act ((C.s z.i).toFun (z.a x)) (z.g x)
theorem smooth : IsSmooth T B.totalManifold z.point :=
  smoothChangeOfSection B _ (smooth_comp z.ha (C.s z.i).smooth) _ z.hg

def valAt (t : ℝ) (A : Family C) (x : N) (v : TS T x) :=
  gauge H t (z.g x) (test (ev (L := L) (A z.i)) z.ha x v) (test (theta H) z.hg x v)

def linear (t : ℝ) (A : Family C) (x : N) : TS T x →ₗ[ℝ] PrincipalLieAlgebra L where
  toFun := z.valAt t A x
  map_add' _ _ := by simp only [valAt,gauge,test,map_add,smul_add]; abel
  map_smul' r v := by simp only [valAt,gauge,test,map_smul,smul_add,RingHom.id_apply]; rw [smul_comm t r]

def pre {k : ℕ} {X : Type u} [TopologicalSpace X] {R : Manifold k .euclidean X}
    {f : X → N} (hf : IsSmooth R T f) : Param C R :=
  ⟨z.i,_,smooth_comp hf z.ha,_,smooth_comp hf z.hg⟩

theorem pre_val {k : ℕ} {X : Type u} [TopologicalSpace X] {R : Manifold k .euclidean X}
    {f : X → N} (hf : IsSmooth R T f) (t : ℝ) (A : Family C) (x : X) (v : TS R x) :
    (z.pre hf).valAt t A x v = z.valAt t A (f x) (differential R T f hf x v) := by
  unfold valAt pre
  dsimp only
  rw [test_comp _ z.ha hf, test_comp _ z.hg hf]

theorem pre_local {f : N → N} (hf : IsSmooth T T f) (t : ℝ) (A : Family C)
    {x : N} (e : f =ᶠ[𝓝 x] id) (v : TS T x) :
    (z.pre hf).valAt t A x v = z.valAt t A x v := by
  unfold valAt pre
  dsimp only
  rw [test_local z.ha _ hf e, test_local z.hg _ hf e, show f x = x from e.eq_of_nhds]

theorem same (w : Param C T) {A : Family C} (h : Compatible C t A)
    (he : ∀ x, z.point x = w.point x) (x : N) (v : TS T x) :
    z.valAt t A x v = w.valAt t A x v := by
  let k := fun y => z.g y * (w.g y)⁻¹
  have hk : IsSmooth T L k := mulSm H z.hg (smooth_comp w.hg H.inversion_smooth)
  have e (y : N) : (C.s w.i).toFun (w.a y) =
      B.action.act ((C.s z.i).toFun (z.a y)) (k y) := by
    change _ = B.action.act _ (z.g y * (w.g y)⁻¹)
    rw [← B.action.act_mul, show B.action.act _ (z.g y) = w.point y from he y]
    simp [point,B.action.act_mul,B.action.act_one]
  have hw := h z.i w.i T z.a w.a k z.ha w.ha hk e x v
  have eg (y : N) : z.g y = k y * w.g y := by simp [k]
  have hm := (test_eq (theta H) z.hg (mulSm H hk w.hg) eg x v).trans
    (thetaMul H hk w.hg x v)
  change test (ev (L := L) (A w.i)) w.ha x v = principalAdjoint H (k x)⁻¹
    (test (ev (L := L) (A z.i)) z.ha x v) + t • test (theta H) hk x v at hw
  unfold valAt gauge
  rw [hw,hm,eg x,mul_inv_rev,adMul,map_add,map_smul,smul_add,add_assoc]

theorem germ (w : Param C T) {A : Family C} (h : Compatible C t A)
    {x : N} (he : z.point =ᶠ[𝓝 x] w.point) (v : TS T x) :
    z.valAt t A x v = w.valAt t A x v := by
  obtain ⟨f,hf,hm,ef⟩ := compress T x {y | z.point y = w.point y} he
  exact (z.pre_local hf t A ef v).symm.trans
    (((z.pre hf).same (w.pre hf) h hm x v).trans (w.pre_local hf t A ef v))

end Param

variable (C)

theorem localParam (p : P) :
    ∃ z : Param C B.totalManifold, z.point =ᶠ[𝓝 p] id := by
  obtain ⟨i,hi⟩ := C.covers (B.proj p)
  obtain ⟨c,hc,hp⟩ := B.covers (B.proj p)
  obtain ⟨f,hf,hm,he⟩ := compress B.totalManifold p (B.proj ⁻¹' (C.U i ∩ c.baseSet))
    ((((C.op i).inter c.isOpen_baseSet).preimage B.continuous_proj).mem_nhds ⟨hi,hp⟩)
  let a (q : P) : C.U i := ⟨B.proj (f q),(hm q).1⟩
  have ha : IsSmooth B.totalManifold (base C i) a :=
    smooth_to_open (C.op i) _ (smooth_comp hf B.smooth_proj) (fun q => (hm q).1)
  let b := fun q => (C.s i).toFun (a q)
  have hb : IsSmooth B.totalManifold B.totalManifold b := smooth_comp ha (C.s i).smooth
  have hbf (q : P) : B.proj (b q) = B.proj (f q) := (C.s i).projects (a q)
  let V := B.proj ⁻¹' c.baseSet
  have hV := c.isOpen_baseSet.preimage B.continuous_proj
  let u (q : P) : V := ⟨b q,show B.proj (b q) ∈ c.baseSet by rw [hbf]; exact (hm q).2⟩
  let r (q : P) : V := ⟨f q,(hm q).2⟩
  obtain ⟨Z,hZ,_⟩ := B.smooth_charts c hc
  have hs := smooth_comp hZ (differential_product _ _ Z.coordinates Z.manifold Z.atlas_eq).2.1
  have hu := smooth_comp (smooth_to_open hV b hb (fun q => (u q).property)) hs
  have hr := smooth_comp (smooth_to_open hV f hf (fun q => (r q).property)) hs
  let g (q : P) := (c.trivialization (u q)).2⁻¹ * (c.trivialization (r q)).2
  have hg : IsSmooth B.totalManifold L g :=
    mulSm H (smooth_comp hu H.inversion_smooth) hr
  refine ⟨⟨i,a,ha,g,hg⟩,Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_) he⟩
  intro q
  have hq : B.proj (B.action.act (b q) (g q)) ∈ c.baseSet := by
    rw [B.proj_act,hbf]; exact (hm q).2
  let w : V := ⟨B.action.act (b q) (g q),hq⟩
  suffices w = r q from congrArg Subtype.val this
  apply c.trivialization.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [c.over_base,c.over_base]
    exact (B.proj_act _ _).trans (hbf q)
  · exact (c.equivariant (u q) (g q) hq).trans (mul_inv_cancel_left _ _)

def chosen (p : P) : Param C B.totalManifold := (localParam C p).choose

theorem chosen_eq (p : P) : (chosen C p).point =ᶠ[𝓝 p] id :=
  (localParam C p).choose_spec

def glued (t : ℝ) (A : Family C) (p : P) := (chosen C p).linear t A p

variable {C} {A : Family C}

theorem glued_test (h : Compatible C t A) (z : Param C T) (x : N) (v : TS T x) :
    test (glued C t A) z.smooth x v = z.valAt t A x v := by
  let w := chosen C (z.point x)
  have e : (w.pre z.smooth).point =ᶠ[𝓝 x] z.point :=
    (chosen_eq C (z.point x)).comp_tendsto (z.smooth x).1
  exact (w.pre_val z.smooth t A x v).symm.trans ((w.pre z.smooth).germ z h e v)

theorem glued_local (h : Compatible C t A) (p : P) :
    ∀ᶠ q in 𝓝 p, ∀ v, glued C t A q v = (chosen C p).valAt t A q v := by
  filter_upwards [(chosen_eq C p).eventuallyEq_nhds] with q hq
  intro v
  exact (chosen C q).germ (chosen C p) h ((chosen_eq C q).trans hq.symm) v

theorem glued_form (h : Compatible C t A) :
    ∃ α : PrincipalForm B 1, ∀ p v, principalOneForm B α p v = glued C t A p v := by
  let R := B.totalManifold
  let K := cotangentValue R
  let r := glued C t A
  let β (i : Fin d) (p : P) := (LinearMap.proj i).comp
    ((principalLieCoordinates L).toLinearMap.comp (r p))
  have sm (i : Fin d) : CovectorData.IsOneForm K (β i) := by
    apply Geo0702.Holonomy.FrameConnectionForm.oneForm_of_smoothEvaluations
    intro X p
    obtain ⟨Y,hY⟩ := changeField K.tangent (P202.ConnectionData.originalField R X)
    let z := chosen C p
    have hs := gaugeSmooth H t (vectorPullback _ z.ha (A z.i)) z.hg Y i
    apply FrameData.VectorSmoothAt.congr ((scalarContDiffAt_iff _ _ _ _).mp (hs p))
    filter_upwards [glued_local h p] with q hq
    rw [hY,ev_pull (L := L) z.ha]
    exact (congrArg (fun v => principalLieCoordinates L v i) (hq _)).symm
  let α : PrincipalForm B 1 := fun i =>
    ⟨fun p => (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS R p))).symm (β i p),
      ((canonicalCalculusValue R).val.mem_forms 1 _).mpr
        (ExteriorDerivativeResults.oneForm_isForm K (formBundleValue R 1) (β i) (sm i))⟩
  refine ⟨α,fun p v => ?_⟩
  apply (principalLieCoordinates L).symm_apply_eq.mpr
  funext i
  change ExteriorData.evaluate (TS R p) 1 ((α i).val p) (fun _ => v) = _
  rw [CartanResults.evaluate_degree_one]
  change exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS R p))
    ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS R p))).symm (β i p)) v = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem test_id (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L) (x : M) (v : TS S x) :
    test A (smId S) x v = A x v := congrArg (A x) (intrinsicId x v (smId S))

private theorem test_const (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L)
    (y : M) (x : N) (v : TS T x) :
    test A (constant_smooth T y) x v = 0 := by
  unfold test
  rw [intrinsicConst,map_zero]

private theorem test_cast (A : ∀ x, TS S x →ₗ[ℝ] PrincipalLieAlgebra L)
    {x y : M} (e : x = y) (v : TS S x) :
    A y (castTangent (T := S) e v) = A x v := by cases e; rfl

theorem glued_vertical (h : Compatible C t A) (p : P) (ξ : PrincipalLieAlgebra L) :
    glued C t A p (principalFundamental B p ξ) = t • ξ := by
  let z := chosen C p
  have ep : z.point p = p := (chosen_eq C p).eq_of_nhds
  let w : Param C L := ⟨z.i,fun _ => z.a p,constant_smooth L _,fun g => z.g p * g,
    mulSm H (constant_smooth L (z.g p)) (smId L)⟩
  have e (g : G) : B.action.act p g = w.point g :=
    (congrArg (fun q => B.action.act q g) ep.symm).trans (B.action.act_mul _ _ _)
  refine (test_cast (glued C t A) (B.action.act_one p) _).trans ?_
  refine (test_eq (glued C t A) (smooth_orbit B p) w.smooth e 1 ξ).trans ?_
  refine (glued_test h w 1 ξ).trans ?_
  unfold Param.valAt gauge w
  dsimp only
  rw [test_const, map_zero, zero_add, thetaMul H (constant_smooth L (z.g p)) (smId L),
    test_const, map_zero, zero_add, test_id, thetaOne]

theorem glued_equivariant (h : Compatible C t A) (p : P) (g : G) (v : TS B.totalManifold p) :
    glued C t A (B.action.act p g) (principalRightDifferential B g p v) =
      principalAdjoint H g⁻¹ (glued C t A p v) := by
  let z := chosen C p
  let w : Param C B.totalManifold := ⟨z.i,z.a,z.ha,fun q => z.g q * g,
    mulSm H z.hg (constant_smooth B.totalManifold g)⟩
  have e : (fun q => B.action.act q g) =ᶠ[𝓝 p] w.point := by
    filter_upwards [chosen_eq C p] with q eq
    exact (congrArg (fun y => B.action.act y g) eq.symm).trans (B.action.act_mul _ _ _)
  refine (test_germ (glued C t A) (smooth_rightAction B g) w.smooth e v).trans ?_
  refine (glued_test h w p v).trans ?_
  change w.valAt t A p v = principalAdjoint H g⁻¹ (z.valAt t A p v)
  unfold Param.valAt gauge w
  dsimp only
  rw [thetaMul H z.hg (constant_smooth B.totalManifold g), test_const, add_zero,
    mul_inv_rev, adMul,map_add,map_smul]

theorem glued_section (h : Compatible C t A) (i : I) (x : C.U i) (v : TS (base C i) x) :
    test (glued C t A) (C.s i).smooth x v = ev (A i) x v := by
  let z : Param C (base C i) := ⟨i,id,smId _,fun _ => 1,constant_smooth _ _⟩
  refine (test_eq (glued C t A) (C.s i).smooth z.smooth
    (fun y => (B.action.act_one _).symm) x v).trans ?_
  refine (glued_test h z x v).trans ?_
  unfold Param.valAt gauge z
  dsimp only
  rw [test_id,test_const,smul_zero,add_zero,inv_one,adOne]

theorem determined {α : PrincipalForm B 1} (ha : Laws B t α) (he : restrict C α = A)
    (p : P) (v : TS B.totalManifold p) :
    principalOneForm B α p v = glued C t A p v := by
  subst A
  let z := chosen C p
  refine (test_id (ev (L := L) α) p v).symm.trans ?_
  refine (test_germ (ev (L := L) α) (smId B.totalManifold) z.smooth (chosen_eq C p).symm v).trans ?_
  refine (chart B t α ha B.totalManifold _ (smooth_comp z.ha (C.s z.i).smooth)
    z.g z.hg p v).trans ?_
  refine congrArg (fun y => gauge H t (z.g p) y (test (theta H) z.hg p v)) ?_
  exact ((ev_pull (L := L) (C.s z.i).smooth α _ _).trans
    (congrArg (ev (L := L) α _) (chain z.ha (C.s z.i).smooth p v))).symm

theorem gluing : gluingType := by
  intro n d M G P _ _ _ _ S L H B I C t
  refine ⟨fun _ h => compatible_of_laws C h, ?_⟩
  intro A h
  obtain ⟨α,hα⟩ := glued_form h
  refine ⟨α,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro p ξ
    exact (hα _ _).trans (glued_vertical h p ξ)
  · intro p g v
    exact (hα _ _).trans ((glued_equivariant h p g v).trans
      (congrArg (principalAdjoint H g⁻¹) (hα p v).symm))
  · funext i
    apply ev_ext (L := L)
    intro x v
    exact (ev_pull (L := L) (C.s i).smooth α x v).trans
      ((hα _ _).trans (glued_section h i x v))
  · rintro β ⟨hb,he⟩
    apply ev_ext (L := L)
    intro p v
    exact (determined hb he p v).trans (hα p v).symm

theorem conn_laws (α : PrincipalConnection B) : Laws B 1 α.form := by
  refine ⟨fun p ξ => ?_, α.equivariant⟩
  rw [one_smul]
  exact α.reproduces p ξ

theorem connection : connectionType := by
  intro n d M G P _ _ _ _ S L H B I C
  obtain ⟨forward,back⟩ := gluing B C 1
  refine ⟨fun α => forward _ (conn_laws α), ?_⟩
  intro A h
  obtain ⟨α,⟨ha,he⟩,hu⟩ := back A h
  have hr (p : P) (ξ : PrincipalLieAlgebra L) :
      principalFormEval B α p (fun _ => principalFundamental B p ξ) = ξ :=
    (ha.1 p ξ).trans (one_smul ℝ ξ)
  refine ⟨⟨α,hr,ha.2⟩,fun i => congrFun he i,?_⟩
  intro β hb
  have eq := hu β.form ⟨conn_laws β, funext hb⟩
  cases β
  cases eq
  rfl


/-- Specialization to the canonical projection from the fibre product. -/
theorem pullback_connection {f : N → M} {hf : Continuous f}
    (D : SmoothPrincipalPullback B T f hf) (α : PrincipalConnection B) :
    ∃ β : PrincipalConnection D.bundle,
      β.form = vectorPullback (fun q => q.val.2) D.smooth_totalMap α.form := by
  refine pull B D.bundle _ D.smooth_totalMap ?_ α
  intro q g
  exact congrArg (fun E : PrincipalBundle G N (PullbackTotal B.toPrincipalBundle f) =>
    (E.action.act q g).val.2) D.underlying

theorem horizontal_iff (α : PrincipalForm B 1) :
    Laws B 0 α ↔
      (∀ p v, v ∈ BMaurer.vertical B p → principalOneForm B α p v = 0) ∧
      ∀ p g v, principalOneForm B α (B.action.act p g) (principalRightDifferential B g p v) =
        principalAdjoint H g⁻¹ (principalOneForm B α p v) := by
  apply and_congr_left'
  constructor
  · intro h p v hv
    rw [← (BMaurer.verticalTheorem B p).2] at hv
    obtain ⟨ξ,rfl⟩ := hv
    exact (h p ξ).trans (zero_smul ℝ ξ)
  · intro h p ξ
    rw [zero_smul]
    apply h
    rw [← (BMaurer.verticalTheorem B p).2]
    exact ⟨ξ,rfl⟩


/-- For a specified transition on the ordinary intersection, its one
pointwise identity implies the law for every smooth parametrization. -/
theorem compatible_of_intersections (C : Cover B I) (t : ℝ) (A : Family C)
    (h : ∀ i j,
      let U := C.U i ∩ C.U j
      let R := openManifold S U ((C.op i).inter (C.op j))
      let a : U → C.U i := fun x => ⟨x.val,x.property.1⟩
      let b : U → C.U j := fun x => ⟨x.val,x.property.2⟩
      ∃ (g : U → G) (hg : IsSmooth R L g) (ha : IsSmooth R (base C i) a)
        (hb : IsSmooth R (base C j) b),
        (∀ x, (C.s j).toFun (b x) = B.action.act ((C.s i).toFun (a x)) (g x)) ∧
        ∀ x v, test (ev (L := L) (A j)) hb x v =
          gauge H t (g x) (test (ev (L := L) (A i)) ha x v) (test (theta H) hg x v)) :
    Compatible C t A := by
  intro i j k X _ R a b g ha hb hg e x v
  have eq (y : X) : (b y).val = (a y).val := by
    rw [← (C.s j).projects,e,B.proj_act,(C.s i).projects]
  let U := C.U i ∩ C.U j
  let Z := openManifold S U ((C.op i).inter (C.op j))
  let f (y : X) : U := ⟨(a y).val,(a y).property,by rw [← eq]; exact (b y).property⟩
  have hf : IsSmooth R Z f :=
    smooth_to_open ((C.op i).inter (C.op j)) _ (smooth_comp ha
      (exists_openSubset_smoothManifold S _ (C.op i)).choose_spec.2.2) (fun y => (f y).property)
  obtain ⟨l,hl,h₁,h₂,el,law⟩ := h i j
  have eb (y : X) : b y = (⟨(f y).val,(f y).property.2⟩ : C.U j) := Subtype.ext (eq y)
  have eg (y : X) : g y = l (f y) := by
    let p := (C.s i).toFun (a y)
    obtain ⟨c,_,hc⟩ := B.covers (B.proj p)
    have E : B.action.act p (g y) = B.action.act p (l (f y)) :=
      (e y).symm.trans ((congrArg (C.s j).toFun (eb y)).trans (el (f y)))
    have mem (r : G) : B.proj (B.action.act p r) ∈ c.baseSet := by rw [B.proj_act]; exact hc
    apply mul_left_cancel (a := (c.trivialization ⟨p,hc⟩).2)
    rw [← c.equivariant ⟨p,hc⟩ _ (mem _),← c.equivariant ⟨p,hc⟩ _ (mem _)]
    exact congrArg (fun q => (c.trivialization q).2) (Subtype.ext E)
  have Hlaw := law (f x) (differential R Z f hf x v)
  rw [← test_comp _ h₂ hf, ← test_comp _ h₁ hf, ← test_comp _ hl hf,
    ← test_eq _ hb _ eb, ← test_eq _ hg _ eg, ← eg x] at Hlaw
  exact Hlaw
end
end JointTopology.Bundles.ConnectionCharts
