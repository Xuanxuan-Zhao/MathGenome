import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHorizontal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_3
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PeriodCriterion
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.FlatLocal
open SmoothManifolds FormData ConnectionCharts Curvature
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Holonomy.PrincipalDifferential
open private same_fiber from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private actionDifferential_split from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private splitInj chain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open private theta_cast mulSm test_const test_eq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private removeVertical evalComp from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_3
open scoped Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
universe u v
local notation "TS" => TangentData.TangentSpace
variable {n m d : ℕ} {M N G P : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {B : SmoothPrincipalBundle S L H P}

open GeoEleven GeoEleven.GenomeAtlas CovectorData LieBrackets
open private scalarSmooth_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
open private castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private representative coord_act from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_1

-- Global smooth representatives of chart coordinates agree near the chosen image point.
omit [Group G] in
private theorem lc_of_zero {g : N → G} (hg : IsSmooth T L g)
    (h : ∀ x v, differential T L g hg x v = 0) : IsLocallyConstant g := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨c,hc,hx⟩ := L.smoothStructure.property.1.1 (g x)
  have cont : ContinuousAt g x := (hg x).1
  have each (j : Fin d) : ∀ᶠ y in 𝓝 x, (c (g y)).val j = (c (g x)).val j := by
    obtain ⟨r,hr,he⟩ := ExteriorDerivativeResults.scalar_globalize_coordinate L c hc (g x) hx j
    have hs : PartitionData.ScalarSmooth T.smoothStructure.val (r ∘ g) := by
      obtain ⟨_,_,a⟩ := GenomeAtlas.fromGenome (ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean d)) L
      obtain ⟨_,_,b⟩ := GenomeAtlas.fromGenome (ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean m)) T
      exact (scalarSmooth_iff b _).mp (((scalarSmooth_iff a _).mpr hr).comp
        ((GenomeAtlas.smoothMaps b a g).1.mpr hg))
    have hz : dFunction T (r ∘ g) hs = 0 := by
      funext y
      apply LinearMap.ext
      intro v
      have e := differential_spec T L g hg y v (functionGerm L r hr (g y))
        (functionGerm T (r ∘ g) hs y) r rfl rfl
      rw [h] at e
      exact e.symm
    have lc := PeriodCriterion.locally_constant_of_dFunction_zero T (cotangentValue T) _ hs hz
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lc x, cont.eventually he] with y hy ey
    exact ey.symm.trans (hy.trans he.eq_of_nhds)
  filter_upwards [Filter.eventually_all.mpr each,cont.eventually (c.open_source.mem_nhds hx)] with y hy hcy
  exact c.injOn hcy hx (Subtype.ext (funext hy))

private theorem theta_inj (H : LieStructure L) (g : G) : Function.Injective (theta H g) := by
  have aux {p q : G} (e : p = q) : Function.Injective (castTangent (T := L) e) := by
    cases e
    exact Function.injective_id
  intro v w he
  rw [theta_cast,theta_cast] at he
  exact splitInj (left_translation_smooth H g⁻¹) (left_translation_smooth H g)
    (funext fun y => mul_inv_cancel_left g y) g (aux _ he)

-- In one principal chart the transition is the quotient of two smooth coordinates.
private theorem transitionSmooth {f k : N → P} (hf : IsSmooth T B.totalManifold f)
    (hk : IsSmooth T B.totalManifold k) {g : N → G}
    (e : ∀ x, k x = B.action.act (f x) (g x)) : IsSmooth T L g := by
  intro x
  obtain ⟨c,hc,hx⟩ := B.covers (B.proj (f x))
  let i : ↥B.charts := ⟨c,hc⟩
  obtain ⟨a,ha,ea⟩ := representative B i (f x)
  obtain ⟨b,hb,eb⟩ := representative B i (k x)
  have hy : B.proj (k x) ∈ c.baseSet := by rw [e,B.proj_act]; exact hx
  have cf : ContinuousAt f x := (hf x).1
  have ck : ContinuousAt k x := (hk x).1
  apply manifoldContDiffAt_congr (mulSm H (smooth_comp (smooth_comp hf ha) H.inversion_smooth)
    (smooth_comp hk hb) x)
  filter_upwards [cf.eventually (ea hx),ck.eventually (eb hy),
    cf.eventually ((c.isOpen_baseSet.preimage B.continuous_proj).mem_nhds hx)] with y h₁ h₂ hm
  rw [h₁,h₂,e,coord_act B i _ hm,inv_mul_cancel_left]

private theorem ev_zero (x : M) (v : TS S x) : ev (L := L) (0 : LieForm S L 1) x v = 0 := by
  change (principalLieCoordinates L).symm (fun _ : Fin d =>
    ExteriorData.evaluate (TS S x) 1 0 (fun _ => v)) = 0
  simp
  rfl

private theorem overlapSmooth {U V : Set M} (hu : IsOpen U) (hv : IsOpen V) :
    let R := openManifold S (U ∩ V) (hu.inter hv)
    IsSmooth R (openManifold S U hu) (fun x : ↥(U ∩ V) => (⟨x.val,x.property.1⟩ : U)) ∧
    IsSmooth R (openManifold S V hv) (fun x : ↥(U ∩ V) => (⟨x.val,x.property.2⟩ : V)) := by
  have hi := (exists_openSubset_smoothManifold S _ (hu.inter hv)).choose_spec.2.2
  exact ⟨smooth_to_open hu _ hi (fun x => x.property.1),
    smooth_to_open hv _ hi (fun x => x.property.2)⟩

private theorem horizontalTest (ω : Connection B) {U : Set M} {hu : IsOpen U}
    (s : LocalSection B U hu) (h : localForm B ω s = 0)
    {a : N → U} (ha : IsSmooth T (openManifold S U hu) a) (x : N) (v : TS T x) :
    test (ev (L := L) ω.form) (smooth_comp ha s.smooth) x v = 0 := by
  unfold test
  rw [← chain ha s.smooth, ← ev_pull (L := L) s.smooth ω.form]
  unfold localForm at h
  rw [h,ev_zero]

/-- The change-of-section formula forces the pulled-back Maurer form to vanish. -/
theorem transitions (ω : Connection B) {U V : Set M} {hu : IsOpen U} {hv : IsOpen V}
    (s : LocalSection B U hu) (t : LocalSection B V hv)
    (hs : localForm B ω s = 0) (ht : localForm B ω t = 0) : ConstantTransition s t := by
  let R := openManifold S (U ∩ V) (hu.inter hv)
  let a (x : ↥(U ∩ V)) : U := ⟨x.val,x.property.1⟩
  let b (x : ↥(U ∩ V)) : V := ⟨x.val,x.property.2⟩
  obtain ⟨ha,hb⟩ := overlapSmooth (S := S) hu hv
  have ex (x : ↥(U ∩ V)) := same_fiber B.toPrincipalBundle (s.toFun (a x)) (t.toFun (b x))
    ((s.projects (a x)).trans (t.projects (b x)).symm)
  let g := fun x => (ex x).choose
  have e (x) : t.toFun (b x) = B.action.act (s.toFun (a x)) (g x) := (ex x).choose_spec.1.symm
  have h₁ := smooth_comp ha s.smooth
  have h₂ := smooth_comp hb t.smooth
  have hg : IsSmooth R L g := transitionSmooth (B := B) h₁ h₂ e
  refine ⟨g,lc_of_zero hg ?_,e⟩
  intro x v
  have he := (test_eq (ev (L := L) ω.form) h₂
    (smoothChangeOfSection B _ h₁ g hg) e x v).trans
      (chart B 1 ω.form (conn_laws ω) R _ h₁ g hg x v)
  change test (ev (L := L) ω.form) h₂ x v =
    principalAdjoint H (g x)⁻¹ (test (ev (L := L) ω.form) h₁ x v) +
    (1 : ℝ) • theta H (g x) (differential R L g hg x v) at he
  rw [horizontalTest ω t ht hb,horizontalTest ω s hs ha,map_zero,zero_add,one_smul] at he
  apply theta_inj H (g x)
  rw [map_zero]
  exact he.symm

private theorem compatibleZero {I : Type v} (C : Cover B I)
    (h : ∀ i j, ConstantTransition (C.s i) (C.s j)) : Compatible C 1 0 := by
  apply compatible_of_intersections
  intro i j
  obtain ⟨g,hg,e⟩ := h i j
  obtain ⟨ha,hb⟩ := overlapSmooth (S := S) (C.op i) (C.op j)
  let R := openManifold S (C.U i ∩ C.U j) ((C.op i).inter (C.op j))
  have hsm : IsSmooth R L g := transitionSmooth (B := B)
    (smooth_comp ha (C.s i).smooth) (smooth_comp hb (C.s j).smooth) e
  refine ⟨g,hsm,ha,hb,e,?_⟩
  intro x v
  have hz := (test_germ (theta H) hsm (constant_smooth R (g x))
    ((IsLocallyConstant.iff_eventually_eq _).mp hg x) v).trans (test_const _ _ _ _)
  unfold ConnectionCharts.gauge
  rw [hz]
  simp only [Pi.zero_apply,test,ev_zero,map_zero,smul_zero,add_zero]

open private differential_congr_germ transportTangent from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LiftConnection
open private smId from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private W from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules

private theorem zeroCurvature (H : LieStructure L) :
    localCurvature H (0 : LieForm S L 1) = 0 := by
  have hz : wedgeValue (0 : smoothFormValue S 1) (0 : smoothFormValue S 1) = 0 :=
    map_zero (W S 1 1 0)
  funext i
  simp only [localCurvature,formBracket,Pi.zero_apply,hz,map_zero,smul_zero,
    Finset.sum_const_zero,add_zero]

private theorem evalZero (x : M) (v w : TS S x) :
    eval₂ (L := L) (0 : LieForm S L 2) x v w = 0 := by
  exact (congrArg (principalLieCoordinates L).symm (show
    (fun _ : Fin d => ExteriorData.evaluate (TS S x) 2 0 ![v,w]) = 0 by
      funext i; rw [map_zero]; rfl)).trans (map_zero _)

private theorem formZero (A : LieForm S L 2) (h : ∀ x v w, eval₂ (L := L) A x v w = 0) :
    A = 0 := by
  funext i
  apply Subtype.ext
  funext x
  have : FiniteDimensional ℝ (TS S x) := (tangent_dimension S x).1
  apply (ExteriorAlgebraResults.alternating_interpretation (TS S x) 2).1
  apply AlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  exact congrFun ((principalLieCoordinates L).symm.injective
    ((h x _ _).trans (evalZero (L := L) x _ _).symm)) i

private theorem evalGerm (A : LieForm S L 2) {f : M → M} (hf : IsSmooth S S f)
    {x : M} (he : f =ᶠ[𝓝 x] id) (v w : TS S x) :
    eval₂ (L := L) (vectorPullback f hf A) x v w = eval₂ (L := L) A x v w := by
  have eq := (differential_exists S S id (smId S) x).unique
    (differential_congr_germ he (differential_spec S S f hf x)) (differential_id S x)
  have aux {p q : M} (e : p = q) (a b : TS S p) :
      eval₂ (L := L) A p a b = eval₂ (L := L) A q
        (transportTangent (T := S) e a) (transportTangent (T := S) e b) := by cases e; rfl
  rw [evalPull,aux he.eq_of_nhds]
  exact congrArg₂ (eval₂ (L := L) A x) (LinearMap.congr_fun eq v) (LinearMap.congr_fun eq w)

/-- Factor the identity locally through the section and the action. Vertical terms
drop out of the curvature and the remaining term is the translated local curvature. -/
theorem flatOfAtlas (ω : Connection B) {I : Type v} (C : Cover B I) (hz : ZeroForms ω C) :
    GaugeData.IsFlat B ω := by
  apply formZero (L := L) (principalCurvature B ω)
  intro p v w
  obtain ⟨z,he⟩ := localParam C p
  have h := (localForms B ω (C.s z.i)).1
  rw [hz z.i,zeroCurvature] at h
  have es := evalComp B ω z.ha (C.s z.i).smooth p v w
  rw [← h, show vectorPullback z.a z.ha (0 : LieForm (base C z.i) L 2) = 0 from
    funext fun _ => map_zero (pullbackValue z.a z.ha 2),evalZero,evalPull] at es
  rw [← evalGerm (L := L) _ z.smooth he,evalPull]
  unfold Param.point
  rw [actionDifferential_split B _ (smooth_comp z.ha (C.s z.i).smooth) _ z.hg,
    actionDifferential_split B _ (smooth_comp z.ha (C.s z.i).smooth) _ z.hg,
    orbit,orbit,removeVertical,(tensorial B ω).2,← es,map_zero]

private theorem atlas (ω : Connection B) (h : Through ω) :
    ∃ (I : Type u) (C : Cover B I), ZeroForms ω C := by
  unfold Through at h
  choose U hu hp s hs using h
  have cover (x : M) : ∃ p, x ∈ U p := by
    obtain ⟨p,he⟩ := GaugeData.frame B x
    exact ⟨p,he ▸ hp p⟩
  exact ⟨P,⟨U,hu,cover,s⟩,fun p => (hs p).2⟩

/-- TOP06-5.9, including gluing for an arbitrary index universe. -/
theorem result : resultType.{u,v} := by
  intro n d M G P _ _ _ _ S L H B
  constructor
  · intro ω
    have forward : GaugeData.IsFlat B ω → Through ω := Horizontal.horizontalSection B ω
    refine ⟨⟨forward,fun h => ?_⟩,⟨atlas ω,?_⟩,fun C => flatOfAtlas ω C,transitions ω⟩
    · obtain ⟨I,C,hz⟩ := atlas ω h
      exact flatOfAtlas ω C hz
    · rintro ⟨I,C,hz⟩
      exact forward (flatOfAtlas ω C hz)
  · intro I C h
    obtain ⟨ω,hω,hu⟩ := (connection B C).2 0 (compatibleZero C h)
    exact ⟨ω,⟨flatOfAtlas ω C hω,hω⟩,fun η hη => hu η hη.2⟩

end JointTopology.Bundles.FlatLocal
