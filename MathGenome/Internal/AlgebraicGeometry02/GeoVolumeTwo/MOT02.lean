import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOT01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiAction
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiTriangulation
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralCurves
import Mathlib.Analysis.Complex.AbsMax
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.MOT02
namespace CurveAnalysis
open scoped AlgebraicGeometry
open SchemeFoundations
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve)
open SchemeFoundations.DivisorSpecs
open Specs.SchemeFoundations.CurveRiemannRoch
open Specs.SchemeFoundations.TraceDualityForLineBundles (IsProjectiveOver)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open private asNormalProperCurve cartierPoint toWeil_cartierPoint cartierPoint_degree
  cartierDegree_sub coheight_of_closedPoint exists_fractional_section_not_in_of_h0_lt
  canonical_isLineBundle proper_of_projective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
open private fractional_away from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open private fractional_stalk_of_representative from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

def RegularAt (Y : Scheme.{0}) [IsIntegral Y] (a : Y.functionField) (x : Y) : Prop :=
  a ∈ (algebraMap (Y.presheaf.stalk x) Y.functionField).range

private lemma regular_iff {Y : Scheme.{0}} [IsIntegral Y] (a : Y.functionField) (x : Y) :
    RegularAt Y a x ↔ InFractionalStalk 0 x a := by
  have h : equationClass x 1 = (0 : CartierDiv Y).toMul.val ⟨x,trivial⟩ := map_one (equationClass x)
  constructor
  · rintro ⟨r,rfl⟩
    simpa using fractional_stalk_of_representative 0 x 1 h r
  · intro ha
    obtain ⟨r,hr⟩ := ha 1 h
    exact ⟨r, by simpa using hr.symm⟩

/-- For a sufficiently large multiple of a closed point, Riemann–Roch gives
more fractional sections than for the zero divisor. A section outside the
smaller space is regular away from the point and must have a pole there. -/
private theorem poleAux {k : Type} [Field k] [IsAlgClosed k] (X : NormalProperCurve k)
    [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (x : X.scheme) (hc : IsClosed ({x} : Set X.scheme)) :
    ∃ a : X.scheme.functionField, ¬ RegularAt X.scheme a x ∧
      ∀ y ≠ x, RegularAt X.scheme a y := by
  have hx := coheight_of_closedPoint X hc
  let P := cartierPoint X x hx
  have deg (n : ℕ) : cartierDegree X.structureMap (n • P) = n := by
    induction n with
    | zero =>
      rw [zero_smul, ← sub_self P, cartierDegree_sub X, sub_self, Nat.cast_zero]
    | succ n ih =>
      have eq := cartierDegree_sub X ((n+1) • P) P
      rw [succ_nsmul, add_sub_cancel_right, ih, cartierPoint_degree] at eq
      rw [succ_nsmul]
      omega
  have away (y : X.scheme) (hy : y ≠ x) (a : X.scheme.functionField) (n : ℕ) :
      InFractionalStalk (n • P) y a → InFractionalStalk 0 y a := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro ha
      apply ih
      refine (fractional_away X (C := n • P) (E := (n+1) • P) hx ?_ hy a).mpr ha
      rw [succ_nsmul,map_add,toWeil_cartierPoint]
  obtain ⟨K,hK⟩ := CartierPicard.representsLineBundles X.scheme
    ⟨Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms X.structureMap 1,
      canonical_isLineBundle X.structureMap hp X.isCurve.2.2.2⟩
  let n := genus X.structureMap + h0 X.structureMap 0
  have rr := ((CurveRiemannRoch.riemannRoch k X.scheme X.structureMap hp
    X.isCurve.2.2.2).2.2 K hK).2 (n • P)
  rw [deg n] at rr
  have lt : h0 X.structureMap 0 < h0 X.structureMap (n • P) := by unfold n at *; omega
  obtain ⟨s,z,hz⟩ := exists_fractional_section_not_in_of_h0_lt X 0 _ lt
  let a := fractionalValue s z
  have h (y : X.scheme) (hy : y ≠ x) : RegularAt X.scheme a y := by
    apply (regular_iff a y).mpr
    apply away y hy a n
    have loc : IsLocallyConstant (fun u => fractionalValue s u) := s.val.property
    have pre : PreirreducibleSpace (⊤ : X.scheme.Opens) :=
      (⊤ : X.scheme.Opens).isOpen.isOpenEmbedding_subtypeVal.preirreducibleSpace
    have eq : a = fractionalValue s ⟨y,trivial⟩ :=
      loc.apply_eq_of_isPreconnected pre.isPreirreducible_univ.isPreconnected
        (Set.mem_univ z) (Set.mem_univ _)
    rw [eq]
    exact s.property ⟨y,trivial⟩
  refine ⟨a,fun ha => hz ((regular_iff a z.val).mp ?_),h⟩
  by_cases e : z.val = x
  · exact e.symm ▸ ha
  · exact h _ e

theorem singlePole {k : Type} [Field k] [IsAlgClosed k] {Y : Scheme.{0}} [IsIntegral Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] (hp : IsProjectiveOver p)
    (hd : topologicalKrullDim Y = 1) (x : Y) (hc : IsClosed ({x} : Set Y)) :
    ∃ a : Y.functionField, ¬ RegularAt Y a x ∧ ∀ y ≠ x, RegularAt Y a y := by
  have := proper_of_projective p hp
  let X := asNormalProperCurve p hd
  have : Smooth X.structureMap := inferInstanceAs (Smooth p)
  exact poleAux X hp x hc

section AnalyticCurve
open Analytification Filter Topology
variable {X : Analytification.Variety}

lemma finiteAway {Y : Scheme.{0}} [IsIntegral Y] [IsNoetherian Y]
    (hd : topologicalKrullDim Y = 1) {Z : Set Y} (hz : IsClosed Z)
    (h : genericPoint Y ∉ Z) : Z.Finite := by
  obtain ⟨S,hS,hC,hI,hU⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hz
  rw [hU]
  refine hS.sUnion fun T ht => ?_
  let x := (hI T ht).genericPoint
  have hx : IsGenericPoint x T := (hI T ht).isGenericPoint_genericPoint (hC T ht)
  have ne : x ≠ genericPoint Y := by
    intro e
    apply h
    rw [hU,← e]
    exact Set.mem_sUnion_of_mem hx.mem ht
  rw [← hx.def,(IntegralCurves.isClosed_singleton_of_ne_genericPoint hd ne).closure_eq]
  exact Set.finite_singleton _

lemma pointClosed (hs : IsSeparated X.hom) (x : Points X) :
    IsClosedImmersion (x : origin ⟶ X).left := by
  let t : origin ⟶ X := x
  have : IsClosedImmersion (t.left ≫ X.hom) := by
    rw [Over.w t, show origin.hom = 𝟙 base from Spec.map_id _]
    change IsClosedImmersion (𝟙 base)
    infer_instance
  exact IsClosedImmersion.of_comp t.left X.hom

lemma closedUnderlying (hs : IsSeparated X.hom) (x : Points X) :
    IsClosed ({underlying x} : Set X.left) := by
  have := pointClosed hs x
  let t : origin ⟶ X := x
  have eq : Set.range t.left = {underlying x} := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact congrArg t.left (@Subsingleton.elim (PrimeSpectrum ℂ) _ y (IsLocalRing.closedPoint ℂ))
    · rintro rfl
      exact ⟨_,rfl⟩
  rw [← eq]
  exact t.left.isClosedEmbedding.isClosed_range

def evalAt (G : Germs X) [IsIntegral X.left] (a : X.left.functionField)
    (x : Points X) : ℂ := by
  classical
  exact if h : RegularAt X.left a (underlying x) then
    G.ev x (G.reg x (Classical.choose h)) else 0

lemma evalGerm (G : Germs X) [IsIntegral X.left] {a : X.left.functionField}
    (x : Points X) (r : AlgStalk x)
    (hr : algebraMap (AlgStalk x) X.left.functionField r = a) :
    evalAt G a x = G.ev x (G.reg x r) := by
  have h : RegularAt X.left a (underlying x) := ⟨r,hr⟩
  unfold evalAt
  rw [dite_eq_left h]
  have eq : Classical.choose h = r :=
    IsFractionRing.injective (AlgStalk x) X.left.functionField ((Classical.choose_spec h).trans hr.symm)
  rw [eq]

lemma evalRegular (G : Germs X) [IsIntegral X.left] {a : X.left.functionField}
    (x : Points X) (hx : RegularAt X.left a (underlying x)) :
    ∃ s ∈ G.sections x, ∀ᶠ y in 𝓝 x, G.ev y (s y) = evalAt G a y := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨U,hu,t,ht⟩ := X.left.presheaf.exists_germ_eq r
  obtain ⟨s,hs,he⟩ := G.regular x U hu t
  refine ⟨s,hs,?_⟩
  filter_upwards [he] with y hy
  obtain ⟨hv,e⟩ := hy
  rw [e]
  apply Eq.symm
  apply evalGerm
  exact (sectionInField_eq (X := X.left) (U := U) ⟨_,hv⟩ ⟨_,hu⟩ t).trans
    ((congrArg (algebraMap _ X.left.functionField) ht).trans hr)

lemma scalarSection (X : Analytification.Variety) (z : ℂ) :
    ∃ b : Γ(X.left,⊤), ∀ x : Points X, value (X := X) b x = z := by
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  refine ⟨X.hom.appTop (e.inv z), fun x => ?_⟩
  have h := congrArg (fun g : origin.left ⟶ base =>
    e.hom (g.appTop (e.inv z))) (Over.w (x : origin ⟶ X))
  refine h.trans ?_
  rw [show origin.hom = 𝟙 base from Spec.map_id _, Scheme.Hom.id_appTop]
  change e.hom (e.inv z) = z
  simp

/-- A nonzero rational function regular near a complex point cannot vanish
on an analytic neighbourhood. Its local representative would vanish on
infinitely many distinct closed points of an integral curve. -/
private lemma zeroNear (G : Germs X) [IsIntegral X.left] [IsNoetherian X.left]
    (hd : topologicalKrullDim X.left = 1)
    (inj : Function.Injective (underlying (X := X)))
    {x : Points X} (e : OpenPartialHomeomorph (Points X) (Fin 1 → ℂ)) (hx : x ∈ e.source)
    {a : X.left.functionField} (hr : RegularAt X.left a (underlying x))
    (hz : ∀ᶠ y in 𝓝 x, evalAt G a y = 0) : a = 0 := by
  by_contra hn
  obtain ⟨r,hr⟩ := hr
  obtain ⟨U,hu,t,ht⟩ := X.left.presheaf.exists_germ_eq r
  let η := genericPoint X.left
  have hη : η ∈ U := ((genericPoint_spec X.left).mem_open_set_iff U.isOpen).mpr
    ⟨_,Set.mem_univ _,hu⟩
  have heq (y : X.left) (hy : y ∈ U) :
      algebraMap (X.left.presheaf.stalk y) X.left.functionField
        (X.left.presheaf.germ U y hy t) = a :=
    (sectionInField_eq (X := X.left) (U := U) ⟨_,hy⟩ ⟨_,hu⟩ t).trans
      ((congrArg (algebraMap _ X.left.functionField) ht).trans hr)
  have mem : η ∈ X.left.basicOpen t := by
    rw [X.left.mem_basicOpen t η hη]
    have hne : X.left.presheaf.germ U η hη t ≠ 0 := by
      intro h
      apply hn
      rw [← heq η hη,h,map_zero]
    exact (isUnit_iff_ne_zero (G₀ := X.left.functionField)).mpr hne
  have fin := (finiteAway hd (X.left.basicOpen t).isOpen.isClosed_compl
    (fun h => h mem)).preimage inj.injOn
  have near : underlying (X := X) ⁻¹' (X.left.basicOpen t : Set X.left)ᶜ ∈ 𝓝 x := by
    filter_upwards [hz] with y hy
    intro h
    have hU := X.left.basicOpen_le t h
    have unit := (X.left.mem_basicOpen t _ hU).mp h
    apply (G.unit y _).mp (unit.map (G.reg y))
    exact (evalGerm G y _ (heq _ hU)).symm.trans hy
  apply infinite_of_mem_nhds (e x) _ (fin.image e)
  rw [← e.map_nhds_eq hx]
  exact Filter.image_mem_map near

lemma constantNear (G : Germs X) [IsIntegral X.left] [IsNoetherian X.left]
    (hd : topologicalKrullDim X.left = 1)
    (inj : Function.Injective (underlying (X := X)))
    {x : Points X} (e : OpenPartialHomeomorph (Points X) (Fin 1 → ℂ)) (hx : x ∈ e.source)
    {a : X.left.functionField} (hr : RegularAt X.left a (underlying x))
    (z : ℂ) (hz : ∀ᶠ y in 𝓝 x, evalAt G a y = z)
    (near : ∀ᶠ y in 𝓝 x, RegularAt X.left a (underlying y)) :
    ∀ p, RegularAt X.left a p := by
  obtain ⟨b,hb⟩ := scalarSection X z
  let c := sectionInField (X := X.left) (U := ⊤) ⟨underlying x,trivial⟩ b
  have hc (p : X.left) : RegularAt X.left c p :=
    ⟨_, sectionInField_eq (X := X.left) (U := ⊤) ⟨p,trivial⟩ ⟨underlying x,trivial⟩ b⟩
  have eq : a - c = 0 := by
    refine zeroNear G hd inj e hx (Subring.sub_mem _ hr (hc _)) ?_
    filter_upwards [hz,near] with y hy hry
    obtain ⟨r,hr'⟩ := hry
    let t := X.left.presheaf.germ ⊤ (underlying y) trivial b
    have ht : algebraMap (AlgStalk y) X.left.functionField t = c :=
      sectionInField_eq (X := X.left) (U := ⊤) ⟨_,trivial⟩ ⟨_,trivial⟩ b
    rw [evalGerm G y (r - t) (by rw [map_sub,hr',ht]),map_sub,map_sub,← evalGerm G y r hr',
      hy,sub_eq_zero]
    exact ((G.evaluates y b).trans (hb y)).symm
  rw [sub_eq_zero.mp eq]
  exact hc

lemma maximumOnChart {T : Type} [TopologicalSpace T] {x : T}
    (e : OpenPartialHomeomorph T (Fin 1 → ℂ)) (hx : x ∈ e.source)
    (f : T → ℂ) (ha : AnalyticAt ℂ (f ∘ e.symm) (e x))
    (hm : IsLocalMax (norm ∘ f) x) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have h : IsLocalMax (norm ∘ (f ∘ e.symm)) (e x) := by
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
    filter_upwards [ht.eventually hm] with y hy
    simpa only [Function.comp_apply,e.left_inv hx] using hy
  have near := Complex.eventually_eq_of_isLocalMax_norm
    (ha.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) h
  filter_upwards [(e.continuousAt hx).eventually near, e.eventually_left_inverse hx] with y h1 h2
  simpa only [Function.comp_apply,e.left_inv hx,h2] using h1

/-- Put the only pole outside a putative proper nonempty clopen subset.
The maximum principle on the compact subset forces local constancy,
and hence regularity even at the pole. -/
theorem preconnectedOfAtlas [IsIntegral X.left] [IsNoetherian X.left]
    [CompactSpace (Points X)] [Fact (good X)]
    (hp : IsProjectiveOver X.hom) (hd : topologicalKrullDim X.left = 1)
    (hs : SmoothOfRelativeDimension 1 X.hom)
    (inj : Function.Injective (underlying (X := X)))
    (F : AnalyticFunctor) (atlas : holomorphicAtlas F) : PreconnectedSpace (Points X) := by
  apply preconnectedSpace_iff_clopen.mpr
  intro S hS
  by_cases h : S = ∅
  · exact .inl h
  right
  apply Set.eq_univ_of_forall
  intro p
  by_contra hpn
  have goodX := Fact.out (p := good X)
  have := hs
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨a,ha,reg⟩ := singlePole X.hom hp hd (underlying p) (closedUnderlying goodX.2.2 p)
  have hr (y : Points X) (hy : y ∈ S) : RegularAt X.left a (underlying y) :=
    reg _ (fun e => hpn (inj e ▸ hy))
  let f := evalAt (F.O X) a
  obtain ⟨A,cover,_,hol⟩ := atlas X 1 hs
  have cont : ContinuousOn f S := by
    intro x hx
    obtain ⟨e,he,he'⟩ := cover x
    have an := (hol e he x he' f).mpr (evalRegular _ x (hr x hx))
    have eq : (f ∘ e.symm) ∘ e =ᶠ[𝓝 x] f :=
      (e.eventually_left_inverse he').mono fun y hy => congrArg f hy
    exact ((an.continuousAt.comp (e.continuousAt he')).congr eq).continuousWithinAt
  obtain ⟨x,hx,hm⟩ := hS.1.isCompact.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr h) cont.norm
  obtain ⟨e,he,he'⟩ := cover x
  have an := (hol e he x he' f).mpr (evalRegular _ x (hr x hx))
  have near := maximumOnChart e he' f an (hm.isLocalMax (hS.2.mem_nhds hx))
  exact ha (constantNear (F.O X) hd inj e he' (hr x hx) (f x) near
    (Filter.eventually_of_mem (hS.2.mem_nhds hx) hr) _)

end AnalyticCurve

open Analytification in
lemma pointInjective {X : Analytification.Variety} (hs : IsSeparated X.hom) :
    Function.Injective (underlying (X := X)) := by
  intro x y h
  have := pointClosed hs y
  obtain ⟨z,hz⟩ := BettiTriangulation.closed_point_lift (y : origin ⟶ X) x
    ⟨IsLocalRing.closedPoint ℂ,h.symm⟩
  have eq : z = (𝟙 origin : origin ⟶ origin) := by
    apply Over.OverMorphism.ext
    have e := Over.w (z : origin ⟶ origin)
    rw [show origin.hom = 𝟙 base from Spec.map_id _] at e
    exact (Category.comp_id (z : origin ⟶ origin).left).symm.trans e

  rw [eq] at hz
  exact hz.symm.trans (Category.id_comp _)

open Betti.Action in
theorem curveAnalytic (X : Obj) (hd : X.dim = 1) (hc : GeometricallyConnected X.p)
    (hs : SmoothOfRelativeDimension X.dim X.p)
    (hg : Analytification.good (alg X)) : PreconnectedSpace (space X).space := by
  have : ConnectedSpace X.space := GeometricallyConnected.connectedSpace_of_subsingleton X.p
  have := MOT01.integralConnected X
  have hi : IsIntegral (alg X).left := ‹IsIntegral X.space›
  have : Fact (Analytification.good (alg X)) := ⟨hg⟩
  have := ComplexPoints.compactProjective (alg X) X.projective
  have hdim : topologicalKrullDim (alg X).left = 1 := by
    have h := MotProduct.pure_eq X.pure
    rw [hd] at h
    exact h
  obtain ⟨F,_,_,_,_,atlas⟩ := ComplexPoints.analyticStructure
  exact preconnectedOfAtlas (X := alg X) X.projective hdim (hd ▸ hs)
    (pointInjective hg.2.2) F atlas

end CurveAnalysis

open MotCorr MOT01 Betti.Action Betti.Comparison Betti.Dual Betti.Fundamental
variable {P : Products ℂ} {D : ∀ X, Data X} {F : Maps} {R : RingData}
variable {C : Operations ℂ}

/-- Restrict the correspondence action to the actual images. The target
support equation gives membership, and idempotence fixes each image. -/
theorem extend (L : Betti.Action.Laws P C D F R) : ExtensionToMotives P D F R C := by
  have fix (A : Motive C) j u :
      proj P D F R A j (proj P D F R A j u) = proj P D F R A j u := by
    unfold proj
    rw [← L.compose, A.idem]
  refine ⟨fix, ?_, ?_⟩
  · intro A j h
    have bij : Function.Bijective (image P D F R A j).subtype := by
      refine ⟨Subtype.val_injective, fun u => ⟨⟨u, u, ?_⟩, rfl⟩⟩
      unfold proj
      rw [h, L.diagonal]
    exact ⟨LinearEquiv.ofBijective _ bij, fun _ => rfl⟩
  let map (A B : Motive C) (j : ℤ) (f : Hom A B) :
      image P D F R A j →ₗ[ℚ] image P D F R B j :=
    ((act P D F R A.variety B.variety j A.twist B.twist f.val).comp
      (image P D F R A j).subtype).codRestrict _ fun u => by
        refine ⟨act P D F R A.variety B.variety j A.twist B.twist f.val u.val, ?_⟩
        unfold proj
        rw [← L.compose, f.property.2]
        rfl
  refine ⟨map, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro A j
    apply LinearMap.ext
    rintro ⟨u,v,rfl⟩
    exact Subtype.ext (fix A j v)
  · intro A B E j f g h he
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change act P D F R _ _ j _ _ h.val u.val = _
    rw [he, L.compose]
    rfl

lemma outside (D : ∀ X, Data X) (X : Obj) (i : ℤ)
    (hi : i < 0 ∨ 2*(X.dim : ℤ) < i) : Subsingleton (B X i) := by
  constructor
  intro x y
  rcases hi with h|h
  · exact (zeroCo h x).trans (zeroCo h y).symm
  · apply ((D X).pd.dual i).injective
    exact (zeroH (by omega) _).trans (zeroH (by omega) _).symm

/-- The orientation class generates the homology of the point. All
twists are treated together, including the unit and the Lefschetz motive. -/
theorem points (D : ∀ X, Data X) : PointGrades := by
  intro h d m j S
  constructor
  · intro hj
    change Nonempty (B S (j + 2*m) ≃ₗ[ℚ] ℚ)
    rw [show j + 2*m = 0 by omega]
    let T := D S
    let t : Analytification.Points (alg S) := Over.homMk Analytification.origin.hom
      (Category.comp_id _)
    have unique (x : Analytification.Points (alg S)) : x = t := by
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).symm.trans (Over.w x)
    have good := (modelsThm (alg S) S.projective).1
    have gen := positive_generator T.model 0 good (smoothDim S) T.pd.positive t
    let l : ℚ →ₗ[ℚ] Betti.H (space S) (2*0 : ℕ) := LinearMap.toSpanSingleton ℚ _ T.pd.top
    have bij : Function.Bijective l := by
      constructor
      · intro a b hab
        apply gen.1
        change a • T.pd.top = b • T.pd.top at hab
        unfold valueAt
        dsimp only
        rw [← map_smul, ← map_smul, hab]
      · intro w
        obtain ⟨a,ha⟩ := gen.2 (valueAt T.model 0 w t)
        refine ⟨a, smooth_detection T.model 0 good (smoothDim S) _ _ ?_⟩
        intro x
        rw [unique x]
        change valueAt T.model 0 (a • T.pd.top) t = _
        unfold valueAt
        rw [map_smul]
        exact ha
    exact ⟨(T.pd.dual 0).trans (LinearEquiv.ofBijective l bij).symm⟩
  · intro hn
    apply outside D S
    have : S.dim = 0 := rfl
    omega

private theorem splitLinear {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (r : U →ₗ[ℚ] V) (i : V →ₗ[ℚ] U) (s : U →ₗ[ℚ] W) (t : W →ₗ[ℚ] U)
    (E : U →ₗ[ℚ] U)
    (ri : ∀ a, r (i a) = a) (st : ∀ b, s (t b) = b)
    (si : ∀ a, s (i a) = 0) (rt : ∀ b, r (t b) = 0)
    (formula : ∀ u, E u = u - i (r u) - t (s u)) :
    ∃ L : U ≃ₗ[ℚ] V × LinearMap.range E × W,
      (∀ u, (L u).1 = r u ∧ (L u).2.1.val = E u ∧ (L u).2.2 = s u) ∧
      ∀ a b z, L.symm (a,b,z) = i a + b.val + t z := by
  let f := r.prod (E.rangeRestrict.prod s)
  let g : V × LinearMap.range E × W → U := fun x => i x.1 + x.2.1.val + t x.2.2
  have left : Function.LeftInverse g f := by
    intro u
    change i (r u) + E u + t (s u) = u
    rw [formula]
    abel
  have right : Function.RightInverse g f := by
    rintro ⟨a,⟨_,u,rfl⟩,z⟩
    have hr : r (i a + E u + t z) = a := by simp [formula,ri,rt]
    have hs : s (i a + E u + t z) = z := by simp [formula,st,si]
    refine Prod.ext hr (Prod.ext (Subtype.ext ?_) hs)
    change E (i a + E u + t z) = E u
    rw [formula (i a + E u + t z),hr,hs]
    abel
  exact ⟨{ f with invFun := g, left_inv := left, right_inv := right },
    fun u => ⟨rfl,rfl,rfl⟩, fun _ _ _ => rfl⟩

def EndRanks : Prop :=
  ∀ (X : Obj), X.dim = 1 → GeometricallyConnected X.p →
    Nonempty (space X).space → ∀ j : ℤ, j = 0 ∨ j = 2 → ∀ x : grade X j 0, x ≠ 0 →
      ∀ y : grade X j 0, ∃ a : ℚ, a • x = y

def CurveConnected : Prop :=
  ∀ X : Obj, X.dim = 1 → GeometricallyConnected X.p → PreconnectedSpace (space X).space

private lemma spanOfEquiv {U : Type*} [AddCommGroup U] [Module ℚ U]
    (l : U ≃ₗ[ℚ] ℚ) (x : U) (hx : x ≠ 0) (y : U) : ∃ a : ℚ, a • x = y := by
  have hn : l x ≠ 0 := by simpa using hx
  refine ⟨l y / l x,l.injective ?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]

/-- Local orientation values detect top homology, while augmentation
computes degree-zero homology. Duality transfers both results. -/
theorem ranksOfConnected (D : ∀ X, Data X) (conn : CurveConnected) : EndRanks := by
  intro X hd hc ne j hj
  have : ConnectedSpace (space X).space := { toPreconnectedSpace := conn X hd hc, toNonempty := ne }
  have := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace (D X).pd.manifold
  have : PathConnectedSpace (space X).space := PathConnectedSpace.of_locallyPathConnectedSpace
  let M := (D X).model
  have pd : Nonempty (PD M 1) := hd ▸ (show Nonempty (PD M X.dim) from ⟨(D X).pd⟩)
  obtain ⟨T⟩ := pd
  rcases hj with rfl|rfl
  · let t : Analytification.Points (alg X) :=
      Classical.choice (inferInstance : Nonempty (space X).space)
    have good := (modelsThm (alg X) X.projective).1
    have smooth : SmoothOfRelativeDimension 1 (alg X).hom := hd ▸ smoothDim X
    have gen := positive_generator M 1 good smooth T.positive t
    let l : ℚ →ₗ[ℚ] Betti.H (space X) (2*1 : ℕ) := LinearMap.toSpanSingleton ℚ _ T.top
    have bij : Function.Bijective l := by
      constructor
      · intro a b hab
        apply gen.1
        change a • T.top = b • T.top at hab
        unfold valueAt
        dsimp only
        rw [← map_smul, ← map_smul, hab]
      · intro w
        obtain ⟨a,ha⟩ := gen.2 (valueAt M 1 w t)
        refine ⟨a, sub_eq_zero.mp ?_⟩
        have hz : valueAt M 1 (l a - w) t = 0 := by
          change valueAt M 1 (a • T.top - w) t = 0
          unfold valueAt
          rw [map_sub,map_smul,sub_eq_zero]
          exact ha
        have he := (Betti.Rational.local_zero T.manifold T.empty (l a - w)).eq_univ
          ⟨M.incl t,hz⟩
        apply smooth_detection M 1 good smooth
        intro x
        unfold valueAt
        rw [map_zero]
        exact Set.eq_univ_iff_forall.mp he (M.incl x)
    exact spanOfEquiv ((T.dual 0).trans (LinearEquiv.ofBijective l bij).symm)
  · have := T.empty
    let e := (P202.LocalOrientation.emptySubspaceHomologyIso ℚ (space X) 0).toLinearEquiv
    exact spanOfEquiv ((T.dual 2).trans (e.symm.trans
      (P202.PoincareDuality.DegreeZero.augmentationH0Equiv ℚ (space X).space)))

private lemma kills {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (E : U →ₗ[ℚ] U) (i : V →ₗ[ℚ] U)
    (r : U →ₗ[ℚ] V) (hr : ∀ a, r (i a) = a)
    (he : ∀ a, E (i a) = 0) (hv : Nonempty (V ≃ₗ[ℚ] ℚ))
    (hu : ∀ x : U, x ≠ 0 → ∀ y : U, ∃ a : ℚ, a • x = y) : E = 0 := by
  obtain ⟨l⟩ := hv
  have hn : i (l.symm 1) ≠ 0 := by
    intro hh
    have h := hr (l.symm 1)
    rw [hh,map_zero] at h
    simpa using congrArg l h
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := hu _ hn y
  rw [map_smul,he,smul_zero,LinearMap.zero_apply]

/-- The two point retractions and the complement give the splitting.
The point grades force the complement to be the identity in grade one.
In grades zero and two the corresponding point section spans the target. -/
theorem curves (L : Betti.Action.Laws P C D F R) (rank : EndRanks) :
    CurveGrades P D F R C := by
  intro h d S X hd hc c p s t dec e j E
  let r := act P D F R X S j 0 0 (C.trans c 0)
  let i := act P D F R S X j 0 0 (C.trans p 0)
  let a := act P D F R X S j 0 (-1) s
  let b := act P D F R S X j (-1) 0 t
  obtain ⟨hri,hst,hsi,hrt,_⟩ := dec
  have ri (u) : r (i u) = u := by
    unfold r i
    rw [← L.compose,hri,L.diagonal]
  have ab (u) : a (b u) = u := by
    unfold a b
    rw [← L.compose,hst,L.diagonal]
  have ai (u) : a (i u) = 0 := by
    unfold a i
    rw [← L.compose,hsi,map_zero,LinearMap.zero_apply]
  have rb (u) : r (b u) = 0 := by
    unfold r b
    rw [← L.compose,hrt,map_zero,LinearMap.zero_apply]
  have form (u) : E u = u - i (r u) - b (a u) := by
    unfold E e
    rw [map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,L.diagonal,L.compose,L.compose]
  refine ⟨splitLinear r i a b E ri ab ai rb form, ?_, ?_⟩
  · intro hj
    have := (points D h d 0 j).2 (by omega)
    have := (points D h d (-1) j).2 (by omega)
    apply LinearMap.ext
    intro u
    rw [form,Subsingleton.elim (r u) 0,Subsingleton.elim (a u) 0,map_zero,map_zero,
      sub_zero,sub_zero,LinearMap.id_apply]
  · intro hj
    have ne : Nonempty (space X).space := by
      let o : Analytification.Points (alg S) := Over.homMk Analytification.origin.hom
        (Category.comp_id _)
      exact ⟨Analytification.push (overMap c) o⟩
    by_cases h0 : j = 0
    · exact kills E i r ri (fun u => by rw [form,ri,ai,map_zero,sub_self,sub_zero])
        ((points D h d 0 j).1 (by omega)) (rank X hd hc ne j (.inl h0))
    by_cases h2 : j = 2
    · exact kills E b a ab (fun u => by rw [form,rb,ab,map_zero,sub_zero,sub_self])
        ((points D h d (-1) j).1 (by omega)) (rank X hd hc ne j (.inr h2))
    have : Subsingleton (grade X j 0) := outside D X _ (by omega)
    exact LinearMap.ext fun _ => Subsingleton.elim _ _

theorem realization :
  ∃ (M : MotProduct.Family.{0}) (P : Products ℂ) (C : Operations ℂ)
    (D : ∀ X, Data X) (F : Maps) (R : RingData),
    Good M ∧ Formula C P M ∧ GraphFormula C ∧ MotCorr.Laws C ∧ Completion C ∧ Curves C ∧
    Betti.Action.Laws P C D F R ∧ ExtensionToMotives P D F R C ∧ PointGrades := by
  obtain ⟨M,hm,H⟩ := MOT01.correspondences.{0}
  obtain ⟨P,C,hf,hg,hl,ht,hc⟩ := H ℂ
  obtain ⟨D,F,R,L⟩ := Betti.Action.realizationThm
  have A := L M hm P C hf hg
  exact ⟨M,P,C,D,F,R,hm,hf,hg,hl,ht,hc,A,extend A,points D⟩

theorem ofConnected (conn : CurveConnected) : statement := by
  obtain ⟨M,P,C,D,F,R,hm,hf,hg,hl,ht,hc,A,ex,pts⟩ := realization
  exact ⟨M,P,C,D,F,R,hm,hf,hg,hl,ht,hc,A,ex,pts,curves A (ranksOfConnected D conn)⟩

theorem curveConnected : CurveConnected := by
  intro X hd hc
  exact CurveAnalysis.curveAnalytic X hd hc (smoothDim X) (modelsThm (alg X) X.projective).1

theorem bettiRealization : statement := ofConnected curveConnected

end GeoVolumeTwo.MOT02
