import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.OrientationClass
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace Geo0702.Spin.OrientationClass

open CategoryTheory HomologicalComplex Opposite
open P202Specs.SingularChains P202Specs.CohomologyPairs
open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lines
open Specs.Geo0702.Spin.OrientationClass
open scoped unitInterval Topology
open Filter

universe u v w
variable {X Y P Q : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q]

abbrev discrepancy : discrepancyType :=
  @Specs.Geo0702.Spin.OrientationClass.discrepancy

abbrev w1 : w1Type :=
  @Specs.Geo0702.Spin.OrientationClass.w1

open private act_transitive signBit_one from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private absolute_ext d_simplexValue pullback_simplexValue from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology

private theorem covering (B : SignBundle X P) : IsCoveringMap B.proj :=
  fun x => (Geo0702.Spin.Lines.signCovering B x).to_isEvenlyCovered_preimage

private theorem action_injective (B : SignBundle X P) (p : P) :
    Function.Injective (B.action.act p) := by
  intro a b hab
  obtain ⟨c, _, hp⟩ := B.covers (B.proj p)
  have ha : B.proj (B.action.act p a) ∈ c.baseSet := by rwa [B.proj_act]
  have hb : B.proj (B.action.act p b) ∈ c.baseSet := by rwa [B.proj_act]
  have he := congrArg (fun q => (c.trivialization q).2)
    (Subtype.ext hab : (⟨B.action.act p a, ha⟩ : B.proj ⁻¹' c.baseSet) =
      ⟨B.action.act p b, hb⟩)
  rw [c.equivariant ⟨p, hp⟩ a ha, c.equivariant ⟨p, hp⟩ b hb] at he
  exact mul_left_cancel he

private def fiberSign (B : SignBundle X P) (p q : P) (h : B.proj q = B.proj p) :
    ULift.{u} Sign := (act_transitive B p q h).choose

private theorem fiberSign_spec (B : SignBundle X P) (p q : P) (h : B.proj q = B.proj p) :
    q = B.action.act p (fiberSign B p q h) := (act_transitive B p q h).choose_spec

private theorem bit_mul (a b : ULift.{u} Sign) :
    signBit (a * b).down = signBit a.down + signBit b.down :=
  Geo0702.Spin.Lines.signBitEquiv.2 _ _

private theorem bit_inv (a : ULift.{u} Sign) :
    signBit a⁻¹.down = -signBit a.down := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bit_mul, inv_mul_cancel]
  exact signBit_one

private theorem discrepancy_eq_bit (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) (L : C(unitInterval, P))
    (hp : B.proj ∘ L = edgePath e) (h0 : L 0 = s.vector (edgePath e 0))
    (g : ULift.{u} Sign) (h1 : L 1 = B.action.act (s.vector (edgePath e 1)) g) :
    discrepancy B s e = signBit g.down := by
  classical
  unfold discrepancy Specs.Geo0702.Spin.OrientationClass.discrepancy
  split
  · rename_i hex
    obtain ⟨K, hK, hK0, hK1⟩ := hex
    have he := covering B |>.eq_of_comp_eq L.continuous K.continuous
      (hp.trans hK.symm) 0 (h0.trans hK0.symm)
    have hg : g = 1 := action_injective B _ (h1.symm.trans
      ((congrFun he 1).trans (hK1.trans (B.action.act_one _).symm)))
    rw [hg]
    exact signBit_one.symm
  · rename_i hn
    unfold signBit
    split
    · rename_i hg
      have hg' : g = 1 := ULift.ext (Subtype.ext hg)
      exact (hn ⟨L, hp, h0, h1.trans (hg' ▸ B.action.act_one _)⟩).elim
    · rfl

theorem discrepancyFormula : DiscrepancyFormula := by
  intro X P _ _ B s e L hp h0
  obtain ⟨g, hg, _⟩ := (Geo0702.Spin.Lines.edgeDiscrepancy B).property s e L hp h0
  exact ⟨g, hg, discrepancy_eq_bit B s e L hp h0 g hg⟩

-- Translating a lift to the specified starting vector subtracts its initial sign.
private theorem discrepancy_from_lift (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) (L : C(unitInterval, P))
    (hp : B.proj ∘ L = edgePath e) (a b : ULift.{u} Sign)
    (h0 : L 0 = B.action.act (s.vector (edgePath e 0)) a)
    (h1 : L 1 = B.action.act (s.vector (edgePath e 1)) b) :
    discrepancy B s e = signBit b.down - signBit a.down := by
  let K : C(unitInterval, P) := ⟨fun t => B.action.act (L t) a⁻¹,
    B.continuous_action.comp (L.continuous.prodMk continuous_const)⟩
  have hK : B.proj ∘ K = edgePath e := funext fun t =>
    (B.proj_act _ _).trans (congrFun hp t)
  have hK0 : K 0 = s.vector (edgePath e 0) := by
    change B.action.act (L 0) a⁻¹ = _
    rw [h0, B.action.act_mul, mul_inv_cancel, B.action.act_one]
  have hK1 : K 1 = B.action.act (s.vector (edgePath e 1)) (b * a⁻¹) := by
    change B.action.act (L 1) a⁻¹ = _
    rw [h1, B.action.act_mul]
  rw [discrepancy_eq_bit B s e K hK hK0 _ hK1, bit_mul, bit_inv, sub_eq_add_neg]

private def edgeLift (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) : C(unitInterval, P) :=
  (covering B).liftPath (edgePath e) (s.vector (edgePath e 0)) (s.over _).symm

private theorem edgeLift_over (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) : B.proj ∘ edgeLift B s e = edgePath e :=
  (covering B).liftPath_lifts _ _ _

private theorem edgeLift_zero (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) :
    edgeLift B s e 0 = s.vector (edgePath e 0) :=
  (covering B).liftPath_zero _ _ _

/-- The concrete cochain uses the same signed endpoint as the unit-cover lift. -/
theorem discrepancy_eq_edgeDiscrepancy (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) :
    discrepancy B s e = (Lines.edgeDiscrepancy B).val s e := by
  obtain ⟨g, hg, hd⟩ := (Lines.edgeDiscrepancy B).property s e (edgeLift B s e)
    (edgeLift_over B s e) (edgeLift_zero B s e)
  exact (discrepancy_eq_bit B s e _ (edgeLift_over B s e) (edgeLift_zero B s e) g hg).trans hd.symm

-- Lift the contraction of the simplex from one vertex and take its time-one slice.
private theorem exists_simplex_lift (B : SignBundle X P)
    (f : C(Convexity.StdSimplex ℝ (Fin 3), X)) :
    ∃ L : C(Convexity.StdSimplex ℝ (Fin 3), P), B.proj ∘ L = f := by
  classical
  let v : Convexity.StdSimplex ℝ (Fin 3) := .single 0
  let H (t : I × Convexity.StdSimplex ℝ (Fin 3)) :=
    Convexity.convexCombPair (R := ℝ) (unitInterval.symm t.1) t.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) v t.2
  have hH : Continuous H := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
    refine continuous_pi (fun i => ?_)
    simp only [Function.comp_apply, H, unitInterval.coe_symm_eq,
      Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hweight := continuous_apply i |>.comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
        (hweight.comp continuous_snd))
  let F : C(I × Convexity.StdSimplex ℝ (Fin 3), X) := f.comp ⟨H, hH⟩
  let s := chooseUnitVectors B
  let p : C(Convexity.StdSimplex ℝ (Fin 3), P) := .const _ (s.vector (f v))
  have hs (x : Convexity.StdSimplex ℝ (Fin 3)) : F (0, x) = B.proj (p x) := by
    simp [F, H, p, s.over]
  let G := (covering B).liftHomotopy F p hs
  refine ⟨G.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)), ?_⟩
  ext x
  change B.proj (G (1, x)) = f x
  exact (congrFun ((covering B).liftHomotopy_lifts F p hs) (1, x)).trans
    (by simp [F, H])

private theorem cochain_value (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) :
    Cohomology.Spec.simplexValue (TopCat.of X) 1 (cochain B s) e = discrepancy B s e := by
  simp [Cohomology.Spec.simplexValue, cochain]

private theorem edge_face_apply (t : Simplex (TopCat.of X) 2) (i : Fin 3) (r : I) :
    edgePath (face i t) r =
      simplexEquiv _ 2 t (faceInclusion i (Convexity.StdSimplex.homeomorphI.symm r)) := by
  exact congrArg (fun f : C(Convexity.StdSimplex ℝ (Fin 2), X) =>
    f (Convexity.StdSimplex.homeomorphI.symm r)) (P202.SingularChains.simplexEquiv_face i t)

private theorem triangle_sum (B : SignBundle X P) (s : UnitVectorChoice B)
    (t : Simplex (TopCat.of X) 2) :
    discrepancy B s (face 0 t) - discrepancy B s (face 1 t) +
      discrepancy B s (face 2 t) = 0 := by
  let f := simplexEquiv (TopCat.of X) 2 t
  obtain ⟨L, hL⟩ := exists_simplex_lift B f
  let vertex (j : Fin 3) : Convexity.StdSimplex ℝ (Fin 3) := .single j
  have hf (j : Fin 3) : B.proj (L (vertex j)) = B.proj (s.vector (f (vertex j))) :=
    (congrFun hL _).trans (s.over _).symm
  let a (j : Fin 3) := fiberSign B _ _ (hf j)
  have hd (i : Fin 3) : discrepancy B s (face i t) =
      signBit (a (i.succAbove 1)).down - signBit (a (i.succAbove 0)).down := by
    let inc := (faceInclusion i).comp
      ⟨Convexity.StdSimplex.homeomorphI.symm, Convexity.StdSimplex.homeomorphI.symm.continuous⟩
    apply discrepancy_from_lift B s (face i t) (L.comp inc)
    · funext r
      exact (congrFun hL _).trans (edge_face_apply t i r).symm
    · change L (faceInclusion i (Convexity.StdSimplex.homeomorphI.symm 0)) = _
      rw [edge_face_apply, Convexity.StdSimplex.homeomorphI_symm_zero,
        P202.SingularChains.faceInclusion_vertex]
      exact fiberSign_spec B _ _ (hf _)
    · change L (faceInclusion i (Convexity.StdSimplex.homeomorphI.symm 1)) = _
      rw [edge_face_apply, Convexity.StdSimplex.homeomorphI_symm_one,
        P202.SingularChains.faceInclusion_vertex]
      exact fiberSign_spec B _ _ (hf _)
  rw [hd 0, hd 1, hd 2]
  change (signBit (a 2).down - signBit (a 1).down) -
    (signBit (a 2).down - signBit (a 0).down) +
    (signBit (a 1).down - signBit (a 0).down) = 0
  abel

theorem cocycle : Cocycle := by
  intro X P _ _ B s
  unfold IsCocycle
  rw [ComplexShape.next_eq' _ (ComplexShape.up_mk (1 : ℤ) 2 rfl)]
  apply absolute_ext (n := 2)
  intro t
  erw [d_simplexValue (TopCat.of X) 1 (cochain B s) t]
  have hzero : Cohomology.Spec.simplexValue (TopCat.of X) 2 0 t = (0 : F₂) := by
    simp [Cohomology.Spec.simplexValue]
  simpa [Fin.sum_univ_three, cochain_value, sub_eq_add_neg, hzero] using triangle_sum B s t

open P202Specs.UniversalCoefficientsCohomology (quotientHomologyEquiv)

private abbrev SingularCochains (X : Type u) [TopologicalSpace X] :=
  ordinaryCochains F₂ F₂ (TopCat.of X)

private def cocycleOf (B : SignBundle X P) (s : UnitVectorChoice B) :
    P202Specs.UniversalCoefficientsCohomology.Algebraic.cycles (SingularCochains X) 1 := ⟨cochain B s, LinearMap.mem_ker.mpr (cocycle B s)⟩

private theorem class_eq (B : SignBundle X P) (s : UnitVectorChoice B) :
    classFromChoice B s = cycleClass F₂ (SingularCochains X) 1 (cocycleOf B s) := by
  simp only [classFromChoice, dite_eq_left (cocycle B s)]
  rfl

private theorem edge_face_vertex (e : Simplex (TopCat.of X) 1) (i : Fin 2) :
    simplexEquiv _ 0 (face i e) (Convexity.StdSimplex.single 0) =
      edgePath e (if i = 0 then 1 else 0) := by
  rw [P202.SingularChains.simplexEquiv_face]
  change simplexEquiv _ 1 e (faceInclusion i (Convexity.StdSimplex.single 0)) = _
  rw [P202.SingularChains.faceInclusion_vertex]
  fin_cases i <;> simp [edgePath]

private theorem discrepancy_change (B : SignBundle X P) (s t : UnitVectorChoice B)
    (a : X → ULift.{u} Sign) (ha : ∀ x, s.vector x = B.action.act (t.vector x) (a x))
    (e : Simplex (TopCat.of X) 1) :
    discrepancy B t e - discrepancy B s e =
      signBit (a (edgePath e 1)).down - signBit (a (edgePath e 0)).down := by
  obtain ⟨g, hg, hd⟩ := discrepancyFormula B s e (edgeLift B s e)
    (edgeLift_over B s e) (edgeLift_zero B s e)
  have he : edgeLift B s e 1 =
      B.action.act (t.vector (edgePath e 1)) (a (edgePath e 1) * g) := by
    rw [hg, ha, B.action.act_mul]
  change discrepancy B s e = signBit g.down at hd
  rw [discrepancy_from_lift B t e _ (edgeLift_over B s e) _ _
    ((edgeLift_zero B s e).trans (ha _)) he, hd, bit_mul]
  abel

theorem choiceIndependent : ChoiceIndependent := by
  intro X P _ _ B t
  let s := chooseUnitVectors B
  let a (x : X) := fiberSign B (t.vector x) (s.vector x) ((s.over x).trans (t.over x).symm)
  let b : (SingularCochains X).X 0 := (ordinaryCochainsEquiv F₂ F₂ (TopCat.of X) 0).symm
    (Finsupp.llift F₂ F₂ F₂ _ fun e =>
      signBit (a (simplexEquiv _ 0 e (Convexity.StdSimplex.single 0))).down)
  have hv (e : Simplex (TopCat.of X) 0) :
      Cohomology.Spec.simplexValue (TopCat.of X) 0 b e =
        signBit (a (simplexEquiv _ 0 e (Convexity.StdSimplex.single 0))).down := by
    simp [Cohomology.Spec.simplexValue, b]
  have hd : ((SingularCochains X).d 0 1).hom b = cochain B t - cochain B s := by
    apply absolute_ext (n := 1)
    intro e
    erw [d_simplexValue (TopCat.of X) 0 b e]
    have hsub : Cohomology.Spec.simplexValue (TopCat.of X) 1
        (cochain B t - cochain B s) e = discrepancy B t e - discrepancy B s e := by
      unfold Cohomology.Spec.simplexValue
      rw [map_sub, LinearMap.sub_apply]
      exact congrArg₂ Sub.sub (cochain_value B t e) (cochain_value B s e)
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      Cohomology.Spec.simplexValue (TopCat.of X) 0 b (face i e)) = _
    rw [Fin.sum_univ_two, hsub, discrepancy_change B s t a (fun x => fiberSign_spec B _ _ _) e]
    rw [hv, hv, edge_face_vertex e 0, edge_face_vertex e 1]
    simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  change classFromChoice B t = classFromChoice B s
  rw [class_eq, class_eq]
  apply (quotientHomologyEquiv F₂ (SingularCochains X) 1).injective
  simp only [cycleClass, LinearEquiv.apply_symm_apply]
  apply (Submodule.Quotient.eq _).mpr
  change ∃ b' : (SingularCochains X).X ((ComplexShape.up ℤ).prev 1),
    ((SingularCochains X).d ((ComplexShape.up ℤ).prev 1) 1).hom b' = cochain B t - cochain B s
  rw [ComplexShape.prev_eq' _ (ComplexShape.up_mk (0 : ℤ) 1 rfl)]
  exact ⟨b, hd⟩

private theorem edge_postcomp (f : C(Y, X)) (e : Simplex (TopCat.of Y) 1) :
    edgePath ((TopCat.toSSet.map (TopCat.ofHom f)).app _ e) = f.comp (edgePath e) := by
  unfold edgePath
  rw [P202.SingularChains.simplexEquiv_postcomp]
  rfl

theorem natural : Natural := by
  intro X Y P Q _ _ _ _ f B A F hF hact
  let s := chooseUnitVectors B
  let t := chooseUnitVectors A
  let a (x : Y) := fiberSign B (F (t.vector x)) (s.vector (f x))
    ((s.over _).trans ((hF _).trans (congrArg f (t.over x))).symm)
  let t' : UnitVectorChoice A :=
    ⟨fun x => A.action.act (t.vector x) (a x), fun x => (A.proj_act _ _).trans (t.over x)⟩
  have ht (x : Y) : F (t'.vector x) = s.vector (f x) :=
    (hact _ _).trans (fiberSign_spec B _ _ _).symm
  let φ := (ordinaryCochainFunctor F₂ F₂).map (TopCat.ofHom f).op
  have hcochain : φ.f 1 (cochain B s) = cochain A t' := by
    apply absolute_ext (n := 1)
    intro e
    erw [pullback_simplexValue (TopCat.ofHom f) 1 (cochain B s) e, cochain_value, cochain_value]
    let e' := (TopCat.toSSet.map (TopCat.ofHom f)).app _ e
    let L := edgeLift A t' e
    obtain ⟨g, hg, hd⟩ := discrepancyFormula A t' e L
      (edgeLift_over A t' e) (edgeLift_zero A t' e)
    change discrepancy B s e' = discrepancy A t' e
    change discrepancy A t' e = signBit g.down at hd
    rw [hd]
    apply discrepancy_eq_bit B s e' (F.comp L)
    · funext r
      rw [edge_postcomp]
      exact (hF _).trans (congrArg f (congrFun (edgeLift_over A t' e) r))
    · change F (L 0) = _
      rw [edgeLift_zero, ht, edge_postcomp]
      rfl
    · change F (L 1) = _
      rw [hg, hact, ht, edge_postcomp]
      rfl
  rw [← choiceIndependent A t']
  change classFromChoice A t' = homologyMap φ 1 (classFromChoice B s)
  rw [class_eq, class_eq, P202.UniversalCoefficientsCohomology.cycleClass_map]
  congr 1
  exact Subtype.ext hcochain.symm

theorem trivial : Trivial := by
  intro X P _ _ B s
  let t : UnitVectorChoice B := ⟨s.toFun, s.right_inv⟩
  rw [← choiceIndependent B t, class_eq]
  have hz : cochain B t = 0 := by
    apply absolute_ext (n := 1)
    intro e
    rw [cochain_value]
    have h := discrepancy_eq_bit B t e ((⟨s.toFun, s.continuous_toFun⟩ :
      C(X, P)).comp (edgePath e)) (funext fun r => s.right_inv _) rfl 1
      (B.action.act_one _).symm
    simpa [Cohomology.Spec.simplexValue, signBit_one] using h
  have he : cocycleOf B t = 0 := Subtype.ext hz
  rw [he]
  simp [cycleClass]

theorem vanishesOnOpen : VanishesOnOpen := by
  intro X P _ _ B U _ s hs
  let f : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let A := Specs.Geo0702.Core.Principal.pullback B f f.continuous
  let F : C(PullbackTotal B f, P) := ⟨fun z => z.val.2,
    continuous_snd.comp continuous_subtype_val⟩
  have hn := natural f B A F (fun z => z.property.symm) (fun _ _ => rfl)
  rw [← hn]
  apply trivial A
  exact ⟨fun x => ⟨(x, s x), (hs x).symm⟩, fun _ => rfl,
    (continuous_id.prodMk s.continuous).subtype_mk _⟩

private theorem edge_loopSimplex (l : C(unitInterval, X)) : edgePath (loopSimplex l) = l := by
  ext r
  simp [edgePath, loopSimplex]

theorem loopEvaluation : LoopEvaluation := by
  intro X P _ _ B l hl L hL g hg
  let e := loopSimplex l
  let K := ordinaryComplex F₂ F₂ (TopCat.of X)
  let z₀ : K.X 1 := (ordinaryNonnegativeIso F₂ F₂ (TopCat.of X) 1).inv (Finsupp.single e 1)
  have hz : z₀ ∈ P202Specs.UniversalCoefficientsCohomology.Algebraic.cycles K 1 := by
    apply LinearMap.mem_ker.mpr
    rw [ComplexShape.next_eq' _ (ComplexShape.down_mk (1 : ℤ) 0 rfl)]
    apply (ordinaryNonnegativeIso F₂ F₂ (TopCat.of X) 0).toLinearEquiv.injective
    have hb := congrArg (fun k => k (Finsupp.single e 1))
      (P202.SingularChains.ordinary_boundary F₂ F₂ (TopCat.of X) 0)
    change (ordinaryNonnegativeIso F₂ F₂ (TopCat.of X) 0).hom
      ((K.d 1 0).hom z₀) = boundary F₂ F₂ (TopCat.of X) 0 (Finsupp.single e 1) at hb
    rw [show (ordinaryNonnegativeIso F₂ F₂ (TopCat.of X) 0).toLinearEquiv
        ((K.d 1 0).hom z₀) = _ from hb, map_zero, P202.SingularChains.boundary_single]
    have hf : face 0 e = face 1 e := by
      apply (simplexEquiv (TopCat.of X) 0).injective
      ext v
      rw [Subsingleton.elim v (Convexity.StdSimplex.single 0), edge_face_vertex, edge_face_vertex]
      simpa [e, edge_loopSimplex] using hl.symm
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • Finsupp.single (face i e) (1 : F₂)) =
      (0 : Chains F₂ (TopCat.of X) 0)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul,
      one_zsmul, hf, add_neg_cancel]
  let z : P202Specs.UniversalCoefficientsCohomology.Algebraic.cycles K 1 := ⟨z₀, hz⟩
  refine ⟨z, rfl, ?_⟩
  let s := chooseUnitVectors B
  change Cohomology.Spec.eval F₂ (TopCat.of X) 1 (classFromChoice B s)
    (cycleClass F₂ K 1 z) = _
  rw [class_eq]
  refine (P202.UniversalCoefficients.evaluation_formula F₂ F₂ K 1 (cocycleOf B s) z).trans ?_
  change Cohomology.Spec.simplexValue (TopCat.of X) 1 (cochain B s) e = _
  rw [cochain_value]
  have h₀ : B.proj (L 0) = B.proj (s.vector (l 0)) :=
    (congrFun hL 0).trans (s.over _).symm
  let a := fiberSign B _ _ h₀
  have ha : L 0 = B.action.act (s.vector (l 0)) a := fiberSign_spec B _ _ h₀
  have he : edgePath e = l := edge_loopSimplex l
  have ht : L 1 = B.action.act (s.vector (edgePath e 1)) (a * g) := by
    calc
      L 1 = B.action.act (L 0) g := hg
      _ = B.action.act (s.vector (l 0)) (a * g) := by rw [ha, B.action.act_mul]
      _ = _ := congrArg (fun x => B.action.act (s.vector x) (a * g)) (hl.trans (congrArg (fun f : C(unitInterval, X) => f 1) he).symm)
  rw [discrepancy_from_lift B s e L (hL.trans (congrArg DFunLike.coe he.symm)) a (a * g) (by rwa [he]) ht, bit_mul]
  abel


section TensorFrames

variable {ι : Type v} {κ : Type w}

private abbrev Frames (T : RealMetricLine X ι) := (frameCore (liftTransitions T)).TotalSpace

private abbrev frameCoord (T : RealMetricLine X ι) (i : ι) (p : Frames T) :
    ULift.{u} Sign := ((frameCore (liftTransitions T)).localTriv i p).2

private abbrev FramePairs (T : RealMetricLine X ι) (U : RealMetricLine X κ) :=
  {q : Frames T × Frames U // q.1.proj = q.2.proj}

-- In a tensor-product unit frame the two unit coordinates multiply.
private def tensorFrame (T : RealMetricLine X ι) (U : RealMetricLine X κ)
    (q : FramePairs T U) : Frames (Lines.tensor T U) :=
  let i := (frameCore (liftTransitions (Lines.tensor T U))).indexAt q.val.1.proj
  ⟨q.val.1.proj, frameCoord T i.1 q.val.1 * frameCoord U i.2 q.val.2⟩

private theorem frameCoord_change (T : RealMetricLine X ι) (i j : ι) (p : Frames T)
    (hi : p.proj ∈ T.baseSet i) (hj : p.proj ∈ T.baseSet j) :
    ULift.up (T.g i j p.proj) * frameCoord T j p = frameCoord T i p := by
  let k := (frameCore (liftTransitions T)).indexAt p.proj
  change ULift.up (T.g i j p.proj) * (ULift.up (T.g j k p.proj) * (show ULift.{u} Sign from p.2)) =
    ULift.up (T.g i k p.proj) * (show ULift.{u} Sign from p.2)
  rw [← mul_assoc]
  congr 1
  exact ULift.ext (T.comp i j k p.proj hi hj
    ((frameCore (liftTransitions T)).mem_baseSet_at p.proj))

private theorem tensorFrame_coord (T : RealMetricLine X ι) (U : RealMetricLine X κ)
    (q : FramePairs T U) (i : ι × κ)
    (hi : q.val.1.proj ∈ (Lines.tensor T U).baseSet i) :
    frameCoord (Lines.tensor T U) i (tensorFrame T U q) =
      frameCoord T i.1 q.val.1 * frameCoord U i.2 q.val.2 := by
  let j := (frameCore (liftTransitions (Lines.tensor T U))).indexAt q.val.1.proj
  have hj : q.val.1.proj ∈ (Lines.tensor T U).baseSet j :=
    (frameCore (liftTransitions (Lines.tensor T U))).mem_baseSet_at _
  change (ULift.up (T.g i.1 j.1 q.val.1.proj) * ULift.up (U.g i.2 j.2 q.val.1.proj)) *
    (frameCoord T j.1 q.val.1 * frameCoord U j.2 q.val.2) = _
  rw [mul_mul_mul_comm, frameCoord_change T _ _ _ hi.1 hj.1]
  have hi' : q.val.2.proj ∈ U.baseSet i.2 := q.property ▸ hi.2
  have hj' : q.val.2.proj ∈ U.baseSet j.2 := q.property ▸ hj.2
  rw [show U.g i.2 j.2 q.val.1.proj = U.g i.2 j.2 q.val.2.proj from congrArg _ q.property,
    frameCoord_change U _ _ _ hi' hj']

private theorem tensorFrame_continuous (T : RealMetricLine X ι) (U : RealMetricLine X κ) :
    Continuous (tensorFrame T U) := by
  let Z := frameCore (liftTransitions (Lines.tensor T U))
  let p₁ : FramePairs T U → Frames T := fun q => q.val.1
  let p₂ : FramePairs T U → Frames U := fun q => q.val.2
  have hc₁ : Continuous p₁ := continuous_fst.comp continuous_subtype_val
  have hc₂ : Continuous p₂ := continuous_snd.comp continuous_subtype_val
  have hbase : Continuous (fun q => (p₁ q).proj) :=
    (frameCore (liftTransitions T)).continuous_proj.comp hc₁
  rw [continuous_iff_continuousAt]
  intro q
  let i := Z.indexAt (p₁ q).proj
  have hi : (p₁ q).proj ∈ (Lines.tensor T U).baseSet i := Z.mem_baseSet_at _
  have hi₂ : (p₂ q).proj ∈ U.baseSet i.2 := q.property ▸ hi.2
  have hn : {r : FramePairs T U | (p₁ r).proj ∈ (Lines.tensor T U).baseSet i} ∈ 𝓝 q :=
    (((Lines.tensor T U).isOpen_baseSet i).preimage hbase).mem_nhds hi
  let e := Z.localTriv i
  refine (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (f := tensorFrame T U) hn).2 ?_
  let e₁ := (frameCore (liftTransitions T)).localTriv i.1
  let e₂ := (frameCore (liftTransitions U)).localTriv i.2
  have h₁ : ContinuousAt (fun r => frameCoord T i.1 (p₁ r)) q :=
    continuous_snd.continuousAt.comp ((e₁.continuousAt (e₁.mem_source.mpr hi.1)).comp hc₁.continuousAt)
  have h₂ : ContinuousAt (fun r => frameCoord U i.2 (p₂ r)) q :=
    continuous_snd.continuousAt.comp ((e₂.continuousAt (e₂.mem_source.mpr hi₂)).comp hc₂.continuousAt)
  refine (hbase.continuousAt.prodMk (h₁.mul h₂)).congr ?_
  filter_upwards [hn] with r hr
  exact Prod.ext rfl (tensorFrame_coord T U r i hr).symm

private theorem tensorFrame_action (T : RealMetricLine X ι) (U : RealMetricLine X κ)
    (B : FramePrincipalType (liftTransitions T)) (A : FramePrincipalType (liftTransitions U))
    (D : FramePrincipalType (liftTransitions (Lines.tensor T U)))
    (hB : FramePrincipalFormula (liftTransitions T) B)
    (hA : FramePrincipalFormula (liftTransitions U) A)
    (hD : FramePrincipalFormula (liftTransitions (Lines.tensor T U)) D)
    (q : FramePairs T U) (a b : ULift.{u} Sign)
    (h : (B.action.act q.val.1 a).proj = (A.action.act q.val.2 b).proj) :
    tensorFrame T U ⟨(B.action.act q.val.1 a, A.action.act q.val.2 b), h⟩ =
      D.action.act (tensorFrame T U q) (a * b) := by
  rw [hD.2.1]
  cases q with
  | mk q hq =>
    obtain ⟨p, q⟩ := q
    have hp := hB.2.1 p a
    have hq' := hA.2.1 q b
    revert h
    rw [hp, hq']
    intro h
    change Bundle.TotalSpace.mk _ _ = Bundle.TotalSpace.mk _ _
    congr 1
    let i := (frameCore (liftTransitions (Lines.tensor T U))).indexAt p.proj
    let j := (frameCore (liftTransitions T)).indexAt p.proj
    let k := (frameCore (liftTransitions U)).indexAt q.proj
    let x : ULift.{u} Sign := p.2
    let y : ULift.{u} Sign := q.2
    change (ULift.up (T.g i.1 j p.proj) * (x * a)) *
      (ULift.up (U.g i.2 k q.proj) * (y * b)) =
      ((ULift.up (T.g i.1 j p.proj) * x) * (ULift.up (U.g i.2 k q.proj) * y)) * (a * b)
    ac_rfl

theorem tensor : Tensor := by
  intro X _ ι κ T U B A D hB hA hD
  change SignBundle X (Frames T) at B
  change SignBundle X (Frames U) at A
  change SignBundle X (Frames (Lines.tensor T U)) at D
  let s := chooseUnitVectors B
  let t := chooseUnitVectors A
  let q (x : X) : FramePairs T U := ⟨(s.vector x, t.vector x),
    ((hB.1 _).symm.trans (s.over x)).trans ((hA.1 _).symm.trans (t.over x)).symm⟩
  let k : UnitVectorChoice D := ⟨fun x => tensorFrame T U (q x),
    fun x => (hD.1 _).trans ((hB.1 (s.vector x)).symm.trans (s.over x))⟩
  have hbit (e : Simplex (TopCat.of X) 1) :
      discrepancy D k e = discrepancy B s e + discrepancy A t e := by
    let L := edgeLift B s e
    let K := edgeLift A t e
    have hproj (r : I) : (L r).proj = (K r).proj :=
      ((hB.1 _).symm.trans (congrFun (edgeLift_over B s e) r)).trans
        ((hA.1 _).symm.trans (congrFun (edgeLift_over A t e) r)).symm
    let J : C(I, Frames (Lines.tensor T U)) :=
      ⟨fun r => tensorFrame T U ⟨(L r, K r), hproj r⟩,
       (tensorFrame_continuous T U).comp ((L.continuous.prodMk K.continuous).subtype_mk _)⟩
    obtain ⟨a, ha, hda⟩ := discrepancyFormula B s e L
      (edgeLift_over B s e) (edgeLift_zero B s e)
    obtain ⟨b, hb, hdb⟩ := discrepancyFormula A t e K
      (edgeLift_over A t e) (edgeLift_zero A t e)
    have hJ0 : J 0 = k.vector (edgePath e 0) := by
      apply congrArg (tensorFrame T U)
      exact Subtype.ext (Prod.ext (edgeLift_zero B s e) (edgeLift_zero A t e))
    have hJ1 : J 1 = D.action.act (k.vector (edgePath e 1)) (a * b) := by
      have h := hproj 1
      rw [ha, hb] at h
      calc
        J 1 = tensorFrame T U ⟨(B.action.act (s.vector (edgePath e 1)) a,
            A.action.act (t.vector (edgePath e 1)) b), h⟩ :=
          congrArg (tensorFrame T U) (Subtype.ext (Prod.ext ha hb))
        _ = _ := tensorFrame_action T U B A D hB hA hD (q (edgePath e 1)) a b h
    have hJ : D.proj ∘ J = edgePath e := funext fun r =>
      (hD.1 _).trans ((hB.1 (L r)).symm.trans (congrFun (edgeLift_over B s e) r))
    exact (discrepancy_eq_bit D k e J hJ hJ0 _ hJ1).trans ((bit_mul a b).trans (congrArg₂ (· + ·) hda.symm hdb.symm))
  have hc : cocycleOf D k = cocycleOf B s + cocycleOf A t := by
    apply Subtype.ext
    change cochain D k = cochain B s + cochain A t
    apply absolute_ext (n := 1)
    intro e
    rw [cochain_value]
    exact (hbit e).trans (by
      unfold Cohomology.Spec.simplexValue
      rw [map_add, LinearMap.add_apply]
      exact (congrArg₂ (· + ·) (cochain_value B s e) (cochain_value A t e)).symm)
  rw [← choiceIndependent D k, class_eq]
  change cycleClass F₂ (SingularCochains X) 1 (cocycleOf D k) =
    classFromChoice B s + classFromChoice A t
  rw [class_eq, class_eq, hc]
  simp [cycleClass]

end TensorFrames

open private sign_cases sign_neg_mul_neg from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

private theorem dual_eq {ι : Type v} (T : RealMetricLine X ι) : Lines.dual T = T := by
  have h (g : Sign) : g⁻¹ = g := by
    obtain rfl | rfl := sign_cases g
    · exact inv_one
    · exact inv_eq_of_mul_eq_one_left sign_neg_mul_neg
  cases T
  unfold Lines.dual Specs.Geo0702.Spin.Lines.dual
  congr
  funext i j x
  exact h _

theorem dual : Dual := by
  intro X _ ι T B D hB hD
  have equalClass (V : RealMetricLine X ι) (h : V = T)
      (E : FramePrincipalType (liftTransitions V))
      (hE : FramePrincipalFormula (liftTransitions V) E) : w1 E = w1 B := by
    subst V
    change SignBundle X (Frames T) at B E
    have hn := natural (ContinuousMap.id X) B E (ContinuousMap.id (Frames T)) (fun p =>
      (hB.1 p).trans (hE.1 p).symm) (fun p g => (hE.2.1 p g).trans (hB.2.1 p g).symm)
    refine hn.trans ?_
    let F := ordinaryCohomologyFunctor F₂ F₂ 1
    have hm : F.map ((𝟙 (TopCat.of X)).op) = 𝟙 (F.obj (op (TopCat.of X))) :=
      F.map_id (op (TopCat.of X))
    exact congrArg (fun k : F.obj (op (TopCat.of X)) ⟶ F.obj (op (TopCat.of X)) =>
      k (w1 B)) hm
  exact equalClass _ (dual_eq T) D hD

end Geo0702.Spin.OrientationClass
