import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFibration
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCircle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineSpaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison

noncomputable section
namespace JointTopology.Bundles.LineSpaces
open Grass Projective Frames P202.Cellular P202Specs.CohomologyPairs P202Specs.SingularChains
open CategoryTheory Topology P202Specs.CellularComparison P202Specs.CellularChains
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

private def index (j : ℕ) : Charts.Index 1 :=
  OrderEmbedding.ofStrictMono (fun _ => j) (by intro a b h; omega)

variable {K : Type} [RCLike K]

private lemma dimOne (a : Charts.Index 1) :
    Schubert.dim K a = Module.finrank ℝ K * a 0 := by
  simp [Schubert.dim]

private lemma existsCell (S : Schubert.Model K 1) (j : ℕ) :
    letI := S.cw
    Nonempty (Cell (Infinite K) (Module.finrank ℝ K * j)) := by
  let _ := S.cw
  obtain ⟨⟨m,c⟩,h⟩ := S.label.surjective (index j)
  have d := S.dimension m c
  rw [h, dimOne] at d
  change Module.finrank ℝ K * j = m at d
  subst m
  exact ⟨c⟩

private lemma complexCellsOf (S : Schubert.Model ℂ 1) :
    letI := S.cw
    ∀ j : ℕ, Nonempty (Unique (Cell (Infinite ℂ) (2*j))) ∧ IsEmpty (Cell (Infinite ℂ) (2*j+1)) := by
  let _ := S.cw
  have d (n) (c : Cell (Infinite ℂ) n) : 2 * S.label ⟨n,c⟩ 0 = n := by
    simpa only [dimOne, Complex.finrank_real_complex] using S.dimension n c
  intro j
  have h := existsCell S j
  rw [Complex.finrank_real_complex] at h
  obtain ⟨c⟩ := h
  constructor
  · refine ⟨⟨⟨c⟩, fun b => ?_⟩⟩
    have eq : S.label ⟨_,b⟩ = S.label ⟨_,c⟩ := by
      ext i
      fin_cases i
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((d _ b).trans (d _ c).symm)
    exact eq_of_heq (Sigma.mk.inj (S.label.injective eq)).2
  · exact ⟨fun b => by have := d _ b; omega⟩

open P202Specs.RealProjectiveHomology P202Specs.RealProjectiveRing
  P202Specs.SpheresDisks in
/-- The actual boundary of each standard 2-cell is the double cover
of the projective line, followed by the coordinate inclusion. -/
theorem attachingDoubleCover (C : CWStructure (Space 2)) (hC : StandardCW 2 C) :
    letI := C
    IsCoveringMap (quotientMap 1) ∧
    (∀ y, Nat.card {x // quotientMap 1 x = y} = 2) ∧
    ∀ (c : Cell (Space 2) 2) (x : sphere 1), boundaryMap (Space 2) 2 c x =
      standardInclusion 1 2 (by decide) (quotientMap 1 x) := by
  let _ := C
  have hp : IsQuotientCoveringMap (quotientMap 1) (Multiplicative (ZMod 2)) := by
    apply Topology.IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul
      (G := Multiplicative (ZMod 2))
      (show Topology.IsQuotientMap (quotientMap 1) from isQuotientMap_quotient_mk')
    intro x y
    rw [P202.Topology.CoveringExamples.antipodal_orbit 1]
    change Quotient.mk (antipodalSetoid 1) x = Quotient.mk (antipodalSetoid 1) y ↔ _
    rw [Quotient.eq]
    exact or_congr Subtype.ext_iff.symm ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨hp.isCoveringMap,fun y => ?_,?_⟩
  · obtain ⟨x,hx⟩ := hp.surjective y
    exact (Nat.card_congr (hp.fiberEquivGroup ⟨x,hx⟩)).trans (Nat.card_zmod 2)
  · intro c x
    obtain ⟨_,hh⟩ := hC
    obtain ⟨y,hy,he⟩ := hh 2 c (boundaryInclusion 2 x)
    change characteristic (Space 2) 2 c (boundaryInclusion 2 x) = _
    rw [he, P202.Cohomology.RealProjectiveRing.standardInclusion_eq]
    apply congrArg (quotientMap 2)
    exact Subtype.ext (hy.trans
      (P202.Homology.RealProjectiveHomology.hemisphereVector_boundary_inclusion 1 2 (by decide) x))

open P202Specs.RealProjectiveHomology in
theorem realCells : realCellsType := by
  refine ⟨P202.Homology.RealProjectiveHomology.cellularModel 2,
    fun x y => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩, by decide, ?_⟩
  decide

private lemma halfTurnOf (P : Presentation ℝ 1) : halfTurnType := by
  let f (t : I) := WithLp.toLp 2 (![Real.cos (Real.pi * t), Real.sin (Real.pi * t)] : Fin 2 → ℝ)
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hs (t : I) : f t ∈ Projective.Sphere ℝ 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [f, Real.cos_sq_add_sin_sq]
  let v : C(I, Projective.Sphere ℝ 1) := ⟨fun t => ⟨f t, hs t⟩, hf.subtype_mk _⟩
  have en : (v 1).val = -(v 0).val := by
    change f 1 = - f 0
    ext i
    fin_cases i <;> simp [f]
  refine ⟨v, ⟨fun t => P.unitMap (v t), P.unit_quotient.continuous.comp v.continuous⟩,
    fun _ => ⟨rfl,rfl⟩, fun t => P.unit_span _, (P.unit_eq _ _).mpr ?_, en, ?_⟩
  · exact ⟨-1, by simp, by rw [en]; simp⟩
  · intro h
    have he : f 0 0 = f 1 0 := congrArg (fun x => x.val 0) h
    norm_num [f] at he

private def stage (K : Type) [RCLike K] (n : ℕ) : C(Lines K n, Infinite K) :=
  ⟨extendPlane le_top, continuous_iSup_rng (i := n+1) continuous_coinduced_rng⟩

private lemma stable (S : Schubert.Model K 1) (R : Type) [CommRing R] (n q : ℕ)
    (hq : q + 2 ≤ Module.finrank ℝ K * (n+1)) :
    IsIso ((homologyFunctor R R (q : ℤ)).map (TopCat.ofHom (stage K n))) := by
  let _ := S.cw
  let m := Module.finrank ℝ K * (n+1)
  obtain ⟨A,ha,hc,he,_⟩ := S.stages (n+1)
  have hh : Set.range (stage K n) = skeletonLT (Infinite K) m := by
    change Set.range (extendPlane (𝕜 := K) (r := 1) (s := ↑(n+1 : ℕ)) le_top) = _
    rw [← ha]
    ext x
    simp only [Subcomplex.carrier, skeletonLT, Set.mem_iUnion, Subtype.exists]
    have h (j) (c : Cell (Infinite K) j) : c ∈ A.cells j ↔ j < m := by
      rw [hc]
      have d := S.dimension j c
      rw [dimOne] at d
      have hp : 0 < Module.finrank ℝ K := Module.finrank_pos
      unfold m
      conv_rhs => lhs; rw [← d]
      simp [Schubert.bounded, Fin.forall_fin_one, Nat.mul_lt_mul_left hp]
    constructor
    · rintro ⟨j,c,hc',hx⟩
      exact ⟨j,(h j c).mp hc',c,hx⟩
    · rintro ⟨j,hj,c,hx⟩
      exact ⟨j,c,(h j c).mpr hj,hx⟩
  let e : TopCat.of (Lines K n) ≅ skeletalSpace (Infinite K) m :=
    TopCat.isoOfHomeo (he.toHomeomorph.trans (Homeomorph.setCongr hh))
  have := P202.Homology.CellularComparison.skeletalStabilization (Infinite K) R R q m hq
  change IsIso ((homologyFunctor R R (q : ℤ)).map (e.hom ≫ skeletonToSpace (Infinite K) m))
  rw [Functor.map_comp]
  infer_instance

open P202Specs.UniversalCoefficientsCohomology in
private lemma duality (R : Type) [CommRing R] (X Y : TopCat.{0}) (f : X ⟶ Y) (n : ℕ)
    (h : IsIso ((homologyFunctor R R (n : ℤ)).map f))
    (hx : Function.Bijective (evaluation R R (ordinaryComplex R R X) (n : ℤ)))
    (hy : Function.Bijective (evaluation R R (ordinaryComplex R R Y) (n : ℤ))) :
    Function.Bijective ((ordinaryCohomologyFunctor R R (n : ℤ)).map f.op) := by
  let eH := (asIso ((homologyFunctor R R (n : ℤ)).map f)).toLinearEquiv
  let ex := LinearEquiv.ofBijective _ hx
  let ey := LinearEquiv.ofBijective _ hy
  let e := ey.trans ((LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl R R)).trans ex.symm)
  have he : ⇑((ordinaryCohomologyFunctor R R (n : ℤ)).map f.op) = ⇑e := by
    funext a
    apply ex.injective
    ext z
    have hn := P202.UniversalCoefficientsCohomology.evaluation_natural R R R
      ((ordinaryFunctor R R).map f) (LinearMap.id : R →ₗ[R] R) (n : ℤ) a z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at hn
    refine hn.trans ?_
    change _ = ex (ex.symm _) z
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [he]
  exact e.bijective

private lemma intDual (X : TopCat.{0}) (h : Subsingleton (homology ℤ ℤ X 1)) :
    Function.Bijective (P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
      (ordinaryComplex ℤ ℤ X) 2) := by
  let C := ordinaryComplex ℤ ℤ X
  let k := P202Specs.UniversalCoefficientsCohomology.previousDegree 2
  have : Subsingleton (C.homology k) := h
  have : Module.Free ℤ (C.homology k) := Module.Free.of_subsingleton _ _
  have : Subsingleton
      (P202Specs.UniversalCoefficientsCohomology.actualExt ℤ ℤ C k) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology k) ℤ Module.Projective.of_free
      (P202Specs.UniversalCoefficientsCohomology.AlgebraicExt.resolutionFamily ℤ (C.homology k)).val
      (P202Specs.UniversalCoefficientsCohomology.AlgebraicExt.resolutionFamily ℤ (C.homology k)).property 0
  obtain ⟨α, _, _, hexact, hsurj, _⟩ :=
    (P202.UniversalCoefficientsCohomology.all_degrees ℤ ℤ).1 X 2
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, hsurj⟩
  intro x hx
  obtain ⟨z, rfl⟩ := (hexact x).mp hx
  rw [show z = 0 from Subsingleton.elim _ _]
  exact map_zero α

private lemma perfect {V : Type} [AddCommGroup V] [Module ℤ V] (g : V)
    (hg : P202Specs.LocalOrientation.IsGenerator ℤ g) :
    Function.Bijective (fun a : V →ₗ[ℤ] ℤ => a g) := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ V g) hg
  constructor
  · intro f k h
    ext x
    obtain ⟨r,rfl⟩ := hg.2 x
    exact (f.map_smul r g).trans ((congrArg (fun z : ℤ => r • z) h).trans (k.map_smul r g).symm)
  · intro r
    refine ⟨(LinearMap.toSpanSingleton ℤ ℤ r).comp e.symm.toLinearMap, ?_⟩
    have he : e.symm g = 1 := e.symm_apply_eq.mpr (by simp [e])
    simp [he]

theorem halfTurn : halfTurnType := halfTurnOf (presentation ℝ 1)

open P202Specs.RealProjectiveHomology P202Specs.RealProjectiveRing in
private lemma stageSquare :
    (TopCat.isoOfHomeo (X := projective 1) (Y := TopCat.of (Lines ℝ 1)) (realEquiv 1)).hom ≫
      TopCat.ofHom (incl ℝ) =
    standardInclusion 1 2 (by decide) ≫
      (TopCat.isoOfHomeo (X := projective 2) (Y := TopCat.of (Lines ℝ 2)) (realEquiv 2)).hom ≫
        TopCat.ofHom (stage ℝ 2) := by
  ext x
  obtain ⟨v,rfl⟩ := Quotient.exists_rep x
  let w := standardSphereInclusion 1 2 (by decide) v
  suffices h : inclusion (by decide : 1 ≤ 2) (unitLine (K := ℝ) (n := 1) v) =
      unitLine (K := ℝ) (n := 2) w from
    congrArg (stage ℝ 2) h
  apply line_ext
  change (unitLine (K := ℝ) (n := 1) v).space = _
  rw [unitLine_span, unitLine_span]
  congr 1
  suffices pad (n := 1) (fun i => v.val i) = pad (n := 2) (fun i => w.val i) by rw [this]
  funext j
  by_cases hj : j < 2
  · have hk : j < 3 := by omega
    simp only [pad, dite_eq_left hj, dite_eq_left hk]
    let e := Fin.castLEEmb (by decide : 2 ≤ 3)
    exact (e.injective.extend_apply (fun i => v.val i) (0 : Fin 3 → ℝ) ⟨j,hj⟩).symm
  · by_cases hk : j < 3
    · simp only [pad, dite_eq_right hj, dite_eq_left hk]
      apply Eq.symm
      apply LinearIsometry.piLpExtendByZero_apply_eq_zero
      rintro ⟨i,hi⟩
      have h : i.val = j := congrArg Fin.val hi
      exact hj (h ▸ i.isLt)
    · simp [pad,hj,hk]

private lemma realRestrictionOf (S : Schubert.Model ℝ 1) : realRestrictionType := by
  let F := ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) 1
  let e (n : ℕ) : P202Specs.RealProjectiveHomology.projective n ≅ TopCat.of (Lines ℝ n) :=
    TopCat.isoOfHomeo (realEquiv n)
  let u (n : ℕ) := (F.mapIso (e n).op).toLinearEquiv
  have h₂ := duality (ZMod 2) _ _ (TopCat.ofHom (stage ℝ 2)) 1
    (stable S _ 2 1 (by simp))
    ((P202.UniversalCoefficients.field_duality _).1 _ 1)
    ((P202.UniversalCoefficients.field_duality _).1 _ 1)
  have h₁ := P202.Cohomology.RealProjectiveRing.StandardRestriction.pullback_bijective
    1 2 1 (by decide) le_rfl
  have hs : Function.Bijective (res ℝ (ZMod 2) 1) := by
    apply (Function.Bijective.of_comp_iff' (u 1).bijective _).mp
    have eq := congrArg (fun f => F.map f.op) stageSquare
    simp only [op_comp, Functor.map_comp] at eq
    change Function.Bijective (F.map (TopCat.ofHom (incl ℝ)).op ≫ F.map (e 1).hom.op)
    rw [eq]
    exact h₁.comp ((u 2).bijective.comp h₂)
  obtain ⟨d⟩ := P202.Cohomology.RealProjectiveRing.cohomologyGroups 1 1 le_rfl
  let l := (u 1).trans d
  obtain ⟨w,hw⟩ := (l.bijective.comp hs).2 1
  change l (res ℝ (ZMod 2) 1 w) = 1 at hw
  refine ⟨hs,w,fun h => ?_,fun y hy => hs.1 (l.injective ?_)⟩
  · exact zero_ne_one ((l.map_zero.symm.trans (congrArg l h.symm)).trans hw)
  · rw [hw]
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ (by simpa using hy)

private def model (K : Type) [RCLike K] : Schubert.Model K 1 :=
  (Schubert.ordinary K).choose 1

theorem complexCells : complexCellsType := ⟨model ℂ,complexCellsOf _⟩

theorem realRestriction : realRestrictionType := realRestrictionOf (model ℝ)

private lemma complexDual :
    Function.Bijective (res ℂ ℤ 2) ∧ Function.Bijective eval := by
  let S := model ℂ
  let F := homologyFunctor ℤ ℤ 1
  let e : TopCat.of (P202.ComplexProjective.Space 1) ≅ TopCat.of CP :=
    TopCat.isoOfHomeo (complexEquiv 1)
  have : Subsingleton (F.obj (TopCat.of (P202.ComplexProjective.Space 1))) := ModuleCat.subsingleton_of_isZero ((P202.ComplexProjective.homology 1 1).2 (by omega))
  have hx : Subsingleton (homology ℤ ℤ (TopCat.of CP) 1) :=
    (F.mapIso e).toLinearEquiv.symm.injective.subsingleton
  have : Subsingleton (F.obj (TopCat.of CP)) := hx
  have hi : IsIso (F.map (TopCat.ofHom (incl ℂ))) :=
    stable S ℤ 1 1 (by simp [Complex.finrank_real_complex])
  have hy : Subsingleton (homology ℤ ℤ (TopCat.of (Infinite ℂ)) 1) :=
    (asIso (F.map (TopCat.ofHom (incl ℂ)))).toLinearEquiv.symm.injective.subsingleton
  exact ⟨duality ℤ _ _ (TopCat.ofHom (incl ℂ)) 2
    (stable S ℤ 1 2 (by simp [Complex.finrank_real_complex])) (intDual _ hx) (intDual _ hy),
    intDual _ hx⟩

open P202Specs.LocalOrientation P202Specs.CompactOrientation in
private lemma complexOf (signed : DetData.signed_orientationType.{0})
    (charts : DetData.signed_chartsType.{0}) (conv : OrientationSpec.conversionType.{0})
    (ord : OrientationSpec.ordinaryType.{0,0}) (top : OrientationSpec.topType.{0,0}) :
    complexRestrictionType := by
  obtain ⟨G,hG,s,hs⟩ := exists_complexGeometry 1
  obtain ⟨r,hr,_⟩ := signed G.model s
  obtain ⟨t,ht,o,ho⟩ := conv ℤ 2 CP G.model r
  have he : t = s := ((charts G.model r.val).mp r.property).unique ht hr
  subst t
  have : CompactSpace CP := G.closed.1
  have : PathConnectedSpace CP := (complexEquiv 1).pathConnectedSpace
  obtain ⟨g,hg,_⟩ := (ord ℤ 2 CP (forgetSmooth G.model) o isCompact_univ).2
  have hp := top ℤ 2 CP (forgetSmooth G.model) o g hg
  have h : Function.Bijective (fun a => eval a g) :=
    (perfect g hp).comp complexDual.2
  refine ⟨complexDual.1,g,⟨G,s,o,fun v => hG v 0,hs,ho,hg⟩,h,?_⟩
  exact (h.comp complexDual.1).existsUnique (-1)

open P202Specs.Topology
private abbrev G (K : Type) [RCLike K] := ↥(isometryGroup K 1)
private def scalar (g : G K) : K := g.val 1 0

private lemma scalar_inj : Function.Injective (scalar (K := K)) := by
  have eq (g : G K) (x : Std K 1) : g.val x 0 = x 0 * scalar g := by
    have he : x 0 • (1 : Std K 1) = x := by ext j; fin_cases j; simp
    exact (congrArg (fun v => v 0) ((congrArg g.val he.symm).trans (map_smul g.val _ _)))
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  ext i
  fin_cases i
  exact (eq g x).trans (by rw [e, ← eq]; rfl)

private lemma scalar_cont : Continuous (scalar (K := K)) :=
  (continuous_apply 0).comp (gl_eval continuous_id.subtype_val (continuous_const (y := 1)))

private lemma unitScalar (g : G K) : star (scalar g) * scalar g = 1 := by
  simpa [pairing,scalar] using g.property 1 1

private def byScalar (a : K) (ha : star a * a = 1) : G K := by
  let L : Std K 1 →ₗ[K] Std K 1 := a • LinearMap.id
  have hi : Function.Injective L := by
    intro x y h
    have e := congrArg (fun z : Std K 1 => star a • z) h
    simpa only [L, LinearMap.smul_apply, LinearMap.id_apply,smul_smul,ha,one_smul] using e
  refine ⟨LinearEquiv.ofInjectiveEndo L hi, ?_⟩
  intro x y
  change pairing (a • x) (a • y) = _
  simp only [pairing, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, star_mul]
  rw [← mul_assoc, mul_assoc (star (x 0)), ha, mul_one]

private lemma byScalar_eq (a : K) (h : star a * a = 1) : scalar (byScalar a h) = a :=
  mul_one a

private lemma two : Nat.card (G ℝ) = 2 := by
  let r : G ℝ := byScalar (-1 : ℝ) (by simp)
  have hr : scalar r = -1 := byScalar_eq _ _
  have ho : scalar (1 : G ℝ) = 1 := rfl
  refine (Nat.card_eq_two_iff' (1 : G ℝ)).mpr ⟨r,?_,?_⟩
  · intro h
    rw [h,ho] at hr
    norm_num at hr
  · intro g hg
    apply scalar_inj
    rw [hr]
    have h : scalar g * scalar g = 1 := unitScalar g
    have hn : scalar g ≠ 1 := fun e => hg (scalar_inj (e.trans ho.symm))
    exact (sq_eq_one_iff.mp (by rw [sq,h])).resolve_left hn

private lemma realDiscrete : DiscreteTopology (G ℝ) := by
  have : Finite (G ℝ) := Nat.finite_of_card_ne_zero (by rw [two]; decide)
  have : T2Space (G ℝ) := Charts.matrix_embedding.t2Space
  infer_instance

private lemma realPi (n : ℕ) : Subsingleton (HigherPi (n+1) (G ℝ) 1) := by
  have := realDiscrete
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective x
  obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective y
  apply congrArg cubeClass
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  have h (z : CubeMap (n+1) (1 : G ℝ)) : z.val t = 1 :=
    (PreconnectedSpace.constant inferInstance z.val.continuous (x := t) (y := 0)).trans
      (z.property _ ⟨0,Or.inl rfl⟩)
  exact (h a).trans (h b).symm

private lemma realComponents : Nat.card (PathComponents (G ℝ)) = 2 := by
  have := realDiscrete
  have hi : Function.Injective (ZerothHomotopy.mk (X := G ℝ)) := by
    intro g k h
    obtain ⟨p⟩ : Joined g k := Quotient.exact h
    exact p.source.symm.trans ((PreconnectedSpace.constant inferInstance p.continuous
      (x := 0) (y := 1)).trans p.target)
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hi,ZerothHomotopy.mk_surjective⟩)).symm.trans two

private def circleHomeo : G ℂ ≃ₜ Circle where
  toFun g := ⟨scalar g, mem_sphere_zero_iff_norm.mpr (by
    have h := congrArg norm (unitScalar g)
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (scalar g)])⟩
  invFun z := byScalar (z : ℂ) (by
    change (starRingEnd ℂ) (z : ℂ) * z = 1
    rw [RCLike.conj_mul, Circle.norm_coe]
    simp)
  left_inv g := scalar_inj (byScalar_eq _ _)
  right_inv z := Circle.ext (byScalar_eq _ _)
  continuous_toFun := scalar_cont.subtype_mk _
  continuous_invFun := by
    apply Charts.matrix_embedding.continuous_iff.mpr
    apply continuous_matrix
    intro i j
    fin_cases i
    fin_cases j
    exact continuous_subtype_val.congr (fun z => by
      simp [Charts.matrixOf, LinearMap.toMatrix'_apply, byScalar])

theorem realStructureGroup :
    ∃ e : isometryGroup ℝ 1 ≃* Multiplicative (ZMod 2), Continuous e ∧ Continuous e.symm := by
  have := realDiscrete
  exact ⟨mulEquivOfPrimeCardEq two (by simp [Nat.card_eq_fintype_card]),
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩

theorem complexStructureGroup :
    ∃ e : isometryGroup ℂ 1 ≃* Circle, Continuous e ∧ Continuous e.symm ∧
      ∀ g, (e g : ℂ) = g.val 1 0 := by
  have hm (g h : G ℂ) : circleHomeo (g*h) = circleHomeo g * circleHomeo h := by
    apply Circle.ext
    change g.val (h.val 1) 0 = scalar g * scalar h
    have he : scalar h • (1 : Std ℂ 1) = h.val 1 := by
      ext j
      fin_cases j
      simp [scalar]
    rw [← he, map_smul, mul_comm]
    rfl
  exact ⟨⟨circleHomeo.toEquiv,hm⟩,circleHomeo.continuous,circleHomeo.symm.continuous,fun _ => rfl⟩

private def circlePi (n : ℕ) : HigherPi (n+1) (G ℂ) 1 ≃* HigherPi (n+1) Circle 1 := by
  let e := circleHomeo
  let fwd : C(G ℂ,Circle) := ⟨e,e.continuous⟩
  let bwd : C(Circle,G ℂ) := ⟨e.symm,e.symm.continuous⟩
  have h : e 1 = 1 := Circle.ext rfl
  let H : PointedHomotopyEquivalence (G ℂ) Circle 1 1 := {
    forward := ⟨fwd,h⟩
    backward := ⟨bwd,e.symm_apply_eq.mpr h.symm⟩
    left := by
      change ContinuousMap.HomotopyRel (bwd.comp fwd)
        (ContinuousMap.id _) _
      rw [show bwd.comp fwd = ContinuousMap.id _ from
        ContinuousMap.ext e.symm_apply_apply]
      exact .refl _ _
    right := by
      change ContinuousMap.HomotopyRel (fwd.comp bwd)
        (ContinuousMap.id _) _
      rw [show fwd.comp bwd = ContinuousMap.id _ from
        ContinuousMap.ext e.apply_symm_apply]
      exact .refl _ _ }
  exact (P202.Topology.higherPointedEquivalence n _ _ _ _ H).choose

private lemma vertex (S : Schubert.Model K 1) :
    letI := S.cw
    ∃ a : Stiefel K 1 ⊤, spanMap a ∈ skeleton (Infinite K) 0 := by
  let _ := S.cw
  have c := existsCell S 0
  rw [mul_zero] at c
  obtain ⟨c⟩ := c
  let z : OpenDisk 0 := ⟨0, Metric.mem_ball_self one_pos⟩
  let w := interiorMap (Infinite K) 0 c z
  obtain ⟨a,ha⟩ := w.represented
  have eq : spanMap a = w := by
    suffices ∀ u : Infinite K, a.eval.range = u.space → spanMap a = u from this w ha
    rintro ⟨_,_⟩ h
    exact Plane.mk.injEq .. |>.mpr h
  refine ⟨a,?_⟩
  rw [eq]
  exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by simp, Set.mem_iUnion.mpr ⟨c,z,rfl⟩⟩⟩

attribute [local instance] Homotopy.HPi.Spec.componentGroup

theorem realEM : realEMType := by
  let S := model ℝ
  let _ := S.cw
  obtain ⟨a,ha⟩ := vertex S
  obtain ⟨P,hp,_,hn,_⟩ := (Charts.principal ℝ 1 le_rfl).2
  let _ := P.group_topology
  obtain ⟨D,h⟩ := BFibration.boundary P hn a
  obtain ⟨hc,hi,hl⟩ := h (weakStiefel ℝ 1)
  let E : PathComponents (G ℝ) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq realComponents (by simp [Nat.card_eq_fintype_card])
  refine ⟨S,⟨⟨P.proj a,by rw [hp]; exact ha,inferInstance,
    (MulEquiv.ofBijective D.low hl).trans E,?_⟩⟩⟩
  rintro (_|n) hn
  · exact (hn rfl).elim
  · have := realPi n
    exact (hi n).1.subsingleton

theorem complexEM : complexEMType := by
  let S := model ℂ
  let _ := S.cw
  obtain ⟨a,ha⟩ := vertex S
  obtain ⟨P,hp,_,hn,_⟩ := (Charts.principal ℂ 1 le_rfl).2
  let _ := P.group_topology
  obtain ⟨D,h⟩ := BFibration.boundary P hn a
  obtain ⟨hc,hi,hl⟩ := h (weakStiefel ℂ 1)
  obtain ⟨w,_⟩ := BCircle.winding.2
  refine ⟨S,⟨⟨P.proj a,by rw [hp]; exact ha,inferInstance,
    (((MulEquiv.ofBijective (D.high 0) (hi 0)).trans (circlePi 0)).trans
      (higherPiOneEquiv (1 : Circle))).trans w,?_⟩⟩⟩
  intro j hj
  match j with
  | 0 =>
    have : PathConnectedSpace (G ℂ) := circleHomeo.symm.pathConnectedSpace
    exact hl.1.subsingleton
  | 1 => exact (hj rfl).elim
  | n+2 =>
    have := BCircle.higher 1 n
    exact ((circlePi (n+1)).injective.comp (hi (n+1)).1).subsingleton

theorem complexRestriction : complexRestrictionType :=
  complexOf DetOrientation.signed_orientation DetOrientation.signed_charts
    Orientation.conversion Orientation.ordinary Orientation.top

end JointTopology.Bundles.LineSpaces
