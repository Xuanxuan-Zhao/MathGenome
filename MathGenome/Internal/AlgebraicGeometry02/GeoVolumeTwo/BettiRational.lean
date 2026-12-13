import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GraphCycleOnClopenBlocks
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCartier
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiPush
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiDual
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiRational
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import Mathlib.LinearAlgebra.TensorProduct.Lift

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open P202Specs P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open GeoVolumeTwo.Analytification
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open SchemeFoundations.Specs.RationalEquivalenceByFibres
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)

namespace GeoVolumeTwo.Betti.Rational
open Fundamental GeoVolumeTwo.Betti.Dual

variable {X Y : Variety} {r : ℤ} {V : Type} [AddCommGroup V] [Module ℚ V]

omit [Module ℚ V] in
theorem killRelations [AlgebraicGeometry.IsNoetherian X.left] (hx : good X)
    (v : Cycles X.left r →+ V)
    (h : ∀ (a b : Endpoint ℂ), a.point ≠ b.point →
      ∀ A : HorizontalComponent X.hom r, v (projectedDifference X.hom r a b A) = 0) :
    RationalEquivalence X.left r ≤ v.ker := by
  have := hx.1
  have := hx.2.1
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨Z,i,hi,hZ,hd,D,hD,rfl⟩
  change v _ = 0
  rcases SchemeFoundations.RationalEquivalenceByFibres.principalIsFibreDifference
    X.hom i r hd D hD with e | ⟨a,b,hab,A,e⟩
  · rw [e,map_zero]
  · rw [e,h a b hab A]

variable [AlgebraicGeometry.IsNoetherian X.left]

def extend (v : Cycles X.left r →+ V) (h : RationalEquivalence X.left r ≤ v.ker) :
    ChowQ X.left r →ₗ[ℚ] V :=
  LinearMap.liftBaseChange ℚ
    (QuotientAddGroup.lift (RationalEquivalence X.left r) v h).toIntLinearMap

lemma extend_apply (v : Cycles X.left r →+ V) (h : RationalEquivalence X.left r ≤ v.ker)
    (c : Cycles X.left r) : extend v h (ofCycle X r c) = v c := by
  unfold extend ofCycle
  rw [LinearMap.liftBaseChange_one_tmul]
  rfl

lemma chow_ext {f g : ChowQ X.left r →ₗ[ℚ] V}
    (h : ∀ x : CyclePoint X.left r, f (ofCycle X r (Finsupp.single x 1)) =
      g (ofCycle X r (Finsupp.single x 1))) : f = g := by
  apply (LinearMap.liftBaseChangeEquiv ℚ).symm.injective
  apply LinearMap.ext
  intro c
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X.left r) c
  let a := ((LinearMap.liftBaseChangeEquiv ℚ).symm f).toAddMonoidHom.comp
    (QuotientAddGroup.mk' (RationalEquivalence X.left r))
  let b := ((LinearMap.liftBaseChangeEquiv ℚ).symm g).toAddMonoidHom.comp
    (QuotientAddGroup.mk' (RationalEquivalence X.left r))
  have hab : a = b := by
    apply Finsupp.addHom_ext'
    intro x
    apply AddMonoidHom.ext_int
    exact h x
  exact DFunLike.congr_fun hab z

omit [AlgebraicGeometry.IsNoetherian X.left] in
lemma support_projective (hx : projective X) (x : X.left) : projective (support X x) := by
  obtain ⟨n,i,hi,e⟩ := hx
  exact ⟨n,reducedClosureι x ≫ i,inferInstance,by rw [Category.assoc,e]; rfl⟩

omit [AlgebraicGeometry.IsNoetherian X.left] in
lemma support_dim (hm : models) (hx : projective X) (x : CyclePoint X.left r) :
    IntegralDim (support X x.val) r.toNat := by
  exact ⟨(hm _ (support_projective hx x.val)).1,
    SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x.val,
    (SchemeFoundations.ChowCycleGroups.reducedClosureDimension x.val).trans x.property.2⟩

omit [AlgebraicGeometry.IsNoetherian X.left] in
lemma model_unique {T U : Model X (full X)}
    (ht : ∀ t, T.incl t = t) (hu : ∀ t, U.incl t = t) : T = U := by
  have e : T.incl = U.incl := funext fun t => (ht t).trans (hu t).symm
  cases T
  cases U
  cases e
  rfl

omit [AlgebraicGeometry.IsNoetherian X.left] in
lemma full_ext {i j : full X ⟶ full Y} (h : ∀ t, i.map t = j.map t) : i = j := by
  have e : i.map = j.map := by ext t; exact h t
  cases i
  cases j
  cases e
  rfl

variable {n : ℕ} {M : Model X (full X)} (D : PD M n)

theorem class_unique (hm : models) (hi : integral) (hx : projective X)
    {a b : ClassMap X n r} (ha : RepresentsClass D r a) (hb : RepresentsClass D r b) :
    a = b := by
  apply chow_ext
  intro x
  obtain ⟨T,i,z,ht,hi',hz,hza⟩ := ha x
  obtain ⟨U,j,w,hu,hj,hw,hwb⟩ := hb x
  cases model_unique ht hu
  cases full_ext (i := i) (j := j) (fun t => (hi' t).trans (hj t).symm)
  cases (hi _ _ T _ (support_dim hm hx x)).unique hz hw
  exact (D.atDegree _).injective (hza.trans hwb.symm)


section Raw
omit [AlgebraicGeometry.IsNoetherian X.left]
variable (hx : projective X)

def orientation (x : CyclePoint X.left r) :
    H (full (support X x.val)) (2*r.toNat : ℕ) := by
  let T := ((modelsThm _ (support_projective hx x.val)).2).choose
  exact (integralThm _ _ T _ (support_dim modelsThm hx x)).exists.choose

lemma orientation_pos (x : CyclePoint X.left r) (T : Model (support X x.val) (full (support X x.val)))
    (ht : ∀ t, T.incl t = t) : Positive T r.toNat (orientation hx x) := by
  cases model_unique ht (modelsThm _ (support_projective hx x.val)).2.choose_spec
  exact (integralThm _ _ _ _ (support_dim modelsThm hx x)).exists.choose_spec

def fundamentalImage (x : CyclePoint X.left r) : H (full X) (2*r : ℤ) :=
  shift (full X) (show ((2*r.toNat : ℕ) : ℤ) = 2*r by have := x.property.1; omega)
    (Betti.push (onPoints (inclusion X x.val)) _ (orientation hx x))

def raw (r : ℤ) : Cycles X.left r →+ H (full X) (2*r : ℤ) :=
  Finsupp.liftAddHom (fun x => zmultiplesHom _ (fundamentalImage hx x))

lemma raw_single (x : CyclePoint X.left r) (k : ℤ) :
    raw hx r (Finsupp.single x k) = k • fundamentalImage hx x := by
  unfold raw
  rw [Finsupp.liftAddHom_apply_single]
  rfl
end Raw

theorem descent_of_fibres
    (hf : ∀ (X : Variety) (hx : projective X) (r : ℤ) (a b : Endpoint ℂ),
      a.point ≠ b.point → ∀ A : HorizontalComponent X.hom r,
        raw hx r (projectedDifference X.hom r a b A) = 0) : descent := by
  intro X _ n hx _ M _ D r
  have hk := killRelations (modelsThm X hx).1 (raw hx r) (hf X hx r)
  let a : ClassMap X n r := (D.atDegree (2*r)).symm.toLinearMap.comp (extend (raw hx r) hk)
  have ha : RepresentsClass D r a := by
    intro x
    obtain ⟨T,ht⟩ := (modelsThm _ (support_projective hx x.val)).2
    refine ⟨T,onPoints (inclusion X x.val),orientation hx x,ht,fun _ => rfl,
      orientation_pos hx x T ht,?_⟩
    change D.atDegree (2*r) ((D.atDegree (2*r)).symm
      (extend (raw hx r) hk (ofCycle X r (Finsupp.single x 1)))) = _
    rw [LinearEquiv.apply_symm_apply,extend_apply,raw_single,one_zsmul]
    rfl
  exact ⟨a,ha,fun _ hb => class_unique D modelsThm integralThm hx hb ha⟩

open private map_reducedClosureIdeal reducedClosure_genericPoint from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
open private residueDegree_preimmersion pointDim_map_le properPush_single from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_generic from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private residueDegree_comp from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
section Image
omit [AlgebraicGeometry.IsNoetherian X.left]
open TopologicalSpace
lemma imageFactor (f : X ⟶ Y) [IsProper f.left] (x : X.left) :
    ∃ g : support X x ⟶ support Y (f.left x),
      g ≫ inclusion Y (f.left x) = inclusion X x ≫ f ∧
      IsProper g.left ∧ Function.Surjective g.left ∧
      ∀ k, ProperPush.Degree g k → k = f.left.residueDegree x := by
  let i := reducedClosureι x
  let j := reducedClosureι (f.left x)
  let h := (reducedClosureIdeal x).subschemeMap (reducedClosureIdeal (f.left x)) f.left
    (map_reducedClosureIdeal f.left x).symm.le
  have he : h ≫ j = i ≫ f.left := Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hp : IsProper h := by
    have : IsProper (h ≫ j) := he.symm ▸ (inferInstance : IsProper (i ≫ f.left))
    exact IsProper.of_comp h j
  let g : support X x ⟶ support Y (f.left x) := Over.homMk h (by
    change h ≫ j ≫ Y.hom = i ≫ X.hom
    rw [← Category.assoc,he,Category.assoc,Over.w])
  have := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x
  have := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral (f.left x)
  have hi : i (genericPoint (reducedClosure x)) = x := reducedClosure_genericPoint x
  have hj : j (genericPoint (reducedClosure (f.left x))) = f.left x :=
    reducedClosure_genericPoint _
  have hg : h (genericPoint (reducedClosure x)) = genericPoint (reducedClosure (f.left x)) := by
    apply j.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,hi,hj]
  have : IsDominant h := by
    constructor
    rw [DenseRange,dense_iff_closure_eq]
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← genericPoint_closure (α := reducedClosure (f.left x))]
    apply closure_mono
    rintro _ (rfl : _ = _)
    exact ⟨_,hg⟩
  have : Surjective h := surjective_of_isDominant_of_isClosed_range h h.isClosedMap.isClosed_range
  refine ⟨g,Over.OverMorphism.ext he,hp,h.surjective,?_⟩
  rintro k ⟨_,_,e,hk⟩
  have hd := congrArg (fun q : reducedClosure x ⟶ Y.left =>
    q.residueDegree (genericPoint (reducedClosure x))) he
  rw [residueDegree_comp,residueDegree_comp,residueDegree_preimmersion j,
    residueDegree_preimmersion i,one_mul,mul_one,hi,residueDegree_generic] at hd
  rw [ProperPush.stalkTransport _ e.symm] at hk
  exact hk.2.symm.trans hd


open private pointDim_residue_trdeg from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

lemma push_shift {P Q : Pair.{0}} (i : P ⟶ Q) {a b : ℤ} (e : a = b) (z : H P a) :
    Betti.push i b (shift P e z) = shift Q e (Betti.push i a z) := by
  subst b
  rfl

lemma push_single (hx : projective X) (hy : projective Y) (f : X ⟶ Y)
    [IsProper f.left] (x : CyclePoint X.left r) :
    raw hy r (pushGenerator f.left x) =
      Betti.push (onPoints f) (2*r) (fundamentalImage hx x) := by
  have := (modelsThm Y hy).1.1
  have := (modelsThm Y hy).1.2.1
  obtain ⟨g,he,hp,hs,hd⟩ := imageFactor f x.val
  obtain ⟨T,ht⟩ := (modelsThm _ (support_projective hx x.val)).2
  obtain ⟨U,hu⟩ := (modelsThm _ (support_projective hy (f.left x.val))).2
  have hz := orientation_pos hx x T ht
  have hg : ProperPush.Presents g T U (onPoints g) := by
    intro t
    rw [ht,hu]
    rfl
  have sq : onPoints (inclusion X x.val) ≫ onPoints f =
      onPoints g ≫ onPoints (inclusion Y (f.left x.val)) := by
    apply full_ext
    intro t
    change Analytification.push f (Analytification.push (inclusion X x.val) t) =
      Analytification.push (inclusion Y (f.left x.val)) (Analytification.push g t)
    rw [← ComplexPoints.push_comp,← ComplexPoints.push_comp,he]
  unfold fundamentalImage
  rw [push_shift,ComplexOrientation.push_comp_apply,sq,← ComplexOrientation.push_comp_apply]
  unfold pushGenerator
  split
  next h =>
    let y : CyclePoint Y.left r := ⟨f.left x.val,h⟩
    obtain ⟨k,hk,hpush⟩ := ProperPush.equalThm _ _ g _ (support_dim modelsThm hx x)
      (support_dim modelsThm hy y) hp hs
    have eqn := hpush _ _ T U _ hg _ _ hz (orientation_pos hy y U hu)
    rw [hd k hk] at eqn
    rw [raw_single,eqn,map_smul,map_smul]
    unfold fundamentalImage
    rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_natCast]
  next h =>
    obtain ⟨e,he',_⟩ := pointDim_residue_trdeg Y.hom (f.left x.val)
    have lt : e < r.toNat := by
      have le := pointDim_map_le Y.hom f.left x.val
      change pointDim (f.left x.val) = _ at he'
      rw [he',x.property.2] at le
      refine lt_of_le_of_ne (by exact_mod_cast le) ?_
      intro eq
      exact h ⟨x.property.1,eq ▸ he'⟩
    have dim : IntegralDim (support Y (f.left x.val)) e :=
      ⟨(modelsThm _ (support_projective hy _)).1,
       SchemeFoundations.ChowCycleGroups.reducedClosureIntegral _,
       (SchemeFoundations.ChowCycleGroups.reducedClosureDimension _).trans he'⟩
    have zero := ProperPush.dropThm _ _ g _ _ (support_dim modelsThm hx x) dim hp hs lt
      _ _ T U _ hg _ hz
    rw [zero,map_zero,map_zero,map_zero]

theorem raw_push (hx : projective X) (hy : projective Y) (f : X ⟶ Y)
    [IsProper f.left] (c : Cycles X.left r) :
    raw hy r (properPush f.left r c) =
      Betti.push (onPoints f) (2*r) (raw hx r c) := by
  have eq : (raw hy r).comp (properPush f.left r) =
      (Betti.push (onPoints f) (2*r)).toAddMonoidHom.comp (raw hx r) := by
    apply Finsupp.addHom_ext'
    intro x
    apply AddMonoidHom.ext_int
    change raw hy r (properPush f.left r (Finsupp.single x 1)) =
      Betti.push (onPoints f) (2*r) (raw hx r (Finsupp.single x 1))
    rw [properPush_single,one_zsmul,raw_single,one_zsmul,push_single hx hy]
  exact DFunLike.congr_fun eq c
end Image

theorem class_on_cycles (hx : projective X) {a : ClassMap X n r}
    (ha : RepresentsClass D r a) (c : Cycles X.left r) :
    D.atDegree (2*r) (a (ofCycle X r c)) = raw hx r c := by
  let L := (D.atDegree (2*r)).toLinearMap.comp a
  let l := ((LinearMap.liftBaseChangeEquiv ℚ).symm L).toAddMonoidHom.comp
    (QuotientAddGroup.mk' (RationalEquivalence X.left r))
  have eq : l = raw hx r := by
    apply Finsupp.addHom_ext'
    intro x
    apply AddMonoidHom.ext_int
    change D.atDegree (2*r) (a (ofCycle X r (Finsupp.single x 1))) =
      raw hx r (Finsupp.single x 1)
    obtain ⟨T,i,z,ht,hi,hz,he⟩ := ha x
    have ei : i = onPoints (inclusion X x.val) := full_ext hi
    have ez := (integralThm _ _ T _ (support_dim modelsThm hx x)).unique hz
      (orientation_pos hx x T ht)
    rw [he,ei,ez,raw_single,one_zsmul]
    rfl
  exact DFunLike.congr_fun eq c

lemma rationalMap_cycle [AlgebraicGeometry.IsNoetherian Y.left] {s : ℤ}
    (g : Chow X.left r →+ Chow Y.left s) (l : Cycles X.left r →+ Cycles Y.left s)
    (h : g.comp (QuotientAddGroup.mk' (RationalEquivalence X.left r)) =
      (QuotientAddGroup.mk' (RationalEquivalence Y.left s)).comp l)
    (c : Cycles X.left r) :
    rationalMap g (ofCycle X r c) = ofCycle Y s (l c) := by
  unfold rationalMap ofCycle
  rw [LinearMap.baseChange_tmul]
  exact congrArg (fun z : Chow Y.left s => (1 : ℚ) ⊗ₜ[ℤ] z) (DFunLike.congr_fun h c)

theorem properThm : proper := by
  intro X Y _ _ n m hx hy _ _ M N _ _ D E f _ F hF r a b ha hb g hg
  have eF : F = onPoints f := full_ext hF
  subst F
  let L := (E.atDegree (2*r)).toLinearMap.comp (b.comp (rationalMap g))
  let R := (Betti.push (onPoints f) (2*r)).comp ((D.atDegree (2*r)).toLinearMap.comp a)
  have eq : L = R := by
    apply chow_ext (X := X)
    intro x
    let c := Finsupp.single x (1 : ℤ)
    change E.atDegree (2*r) (b (rationalMap g (ofCycle X r c))) =
      Betti.push (onPoints f) (2*r) (D.atDegree (2*r) (a (ofCycle X r c)))
    rw [rationalMap_cycle (Y := Y) g (properPush f.left r) hg,
      class_on_cycles E hy hb,class_on_cycles D hx ha,raw_push hx hy]
  exact DFunLike.congr_fun eq


open private proper_projection from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

open CategoryTheory.Limits SchemeFoundations.ProjectiveMorphismCalculus
section Graph
omit [AlgebraicGeometry.IsNoetherian X.left]

abbrev graph (A : HorizontalComponent X.hom r) : Variety :=
  Over.mk (A.projection ≫ X.hom)

abbrev down (A : HorizontalComponent X.hom r) : graph A ⟶ X := Over.homMk A.projection

lemma graph_projective (hx : projective X) (A : HorizontalComponent X.hom r) :
    projective (graph A) := by
  have hl : _root_.Specs.SchemeFoundations.ClassicalProjectiveMorphisms.ClassicallyProjective
      (lineMap ℂ) := ⟨1,𝟙 _,inferInstance,Category.id_comp _⟩
  have hp := classicallyProjective_baseChange
    (IsPullback.of_hasPullback X.hom (lineMap ℂ)).flip hl
  obtain ⟨n,i,hi,e⟩ := classicallyProjective_comp _ X.hom hp hx
  have := A.closed
  exact ⟨n,A.ι ≫ i,inferInstance,by
    rw [Category.assoc]
    exact (congrArg (fun l => A.ι ≫ l) e).trans (Category.assoc _ _ _).symm⟩

theorem descent_of_graph
    (hf : ∀ (X : Variety) (hx : projective X) (r : ℤ), 0 ≤ r →
      ∀ (A : HorizontalComponent X.hom r) (a b : Endpoint ℂ), a.point ≠ b.point →
      raw (graph_projective hx A) r (fibreCycle A.parameter a.point r) =
      raw (graph_projective hx A) r (fibreCycle A.parameter b.point r)) : descent := by
  apply descent_of_fibres
  intro X hx r a b hab A
  by_cases hr : 0 ≤ r
  · have : IsProper (down A).left := proper_projection A
    change raw hx r (properPush (down A).left r
      (fibreCycle A.parameter a.point r - fibreCycle A.parameter b.point r)) = 0
    rw [raw_push (graph_projective hx A) hx,map_sub,hf X hx r hr A a b hab,sub_self,map_zero]
  · have h : projectedDifference X.hom r a b A = 0 := by
      ext x
      exact (hr x.property.1).elim
    rw [h,map_zero]
end Graph

lemma heq_ext {P : Pair.{0}} {i j : ℤ} (e : i = j)
    (f : ChowQ X.left r →ₗ[ℚ] Co P i) (g : ChowQ X.left r →ₗ[ℚ] Co P j)
    (h : ∀ x, HEq (f (ofCycle X r (Finsupp.single x 1)))
      (g (ofCycle X r (Finsupp.single x 1)))) :
    ∀ c, HEq (f c) (g c) := by
  subst j
  rw [chow_ext (X := X) (f := f) (g := g) (fun x => eq_of_heq (h x))]
  intro c
  rfl

/-- It suffices to calculate on one reduced closure times the omitted factor.
The left side retains the scheme-theoretic multiplicities of the inverse image. -/
def ProjectionGenerators : Prop :=
  ∀ (X Y Z : Variety) [AlgebraicGeometry.IsNoetherian Z.left] (n m : ℕ)
    (hx : projective X), projective Y → ∀ (hz : projective Z),
    SmoothOfRelativeDimension n X.hom → SmoothOfRelativeDimension m Y.hom →
    SmoothOfRelativeDimension (n+m) Z.hom →
    ∀ (p : Z ⟶ X) (q : Z ⟶ Y), IsPullback p.left q.left X.hom Y.hom →
    ∀ (M : Model X (full X)) (N : Model Z (full Z)), (∀ t, M.incl t = t) →
    (∀ t, N.incl t = t) → ∀ (D : PD M n) (E : PD N (n+m))
    (r : ℤ) (x : CyclePoint X.left r),
    HEq ((E.atDegree (2*(r+m))).symm (raw hz (r+m)
      (closedCycle (r+m) (inverseImageClosure p.left x.val).subschemeι)))
      (((ordinaryCohomologyFunctor ℚ ℚ (degree n r)).map (onPoints p).map.op).hom
        ((D.atDegree (2*r)).symm (fundamentalImage hx x)))

theorem projection_of_generators (hgen : ProjectionGenerators) : projection := by
  intro X Y Z _ _ n m hx hy hz sx sy sz p q sq M N hM hN D E P hP _ e r h a b ha hb
  have ep : P = onPoints p := full_ext hP
  subst P
  apply heq_ext (X := X) (P := full Z) (i := degree (n+m) (r+m)) (j := degree n r)
    (by unfold degree; omega) (b.comp (rationalMap (quotientPull p.left r m e h)))
    ((((ordinaryCohomologyFunctor ℚ ℚ (degree n r)).map (onPoints p).map.op).hom).comp a)
  intro x
  let c := Finsupp.single x (1 : ℤ)
  have hp : rationalMap (quotientPull p.left r m e h) (ofCycle X r c) =
      ofCycle Z (r+m) (closedCycle (r+m) (inverseImageClosure p.left x.val).subschemeι) := by
    rw [rationalMap_cycle (Y := Z) _ (flatPull p.left r m e) (by rfl)]
    unfold flatPull c
    rw [Finsupp.liftAddHom_apply_single,zmultiplesHom_apply,one_zsmul]
  have hcl : a (ofCycle X r c) = (D.atDegree (2*r)).symm (fundamentalImage hx x) := by
    apply (D.atDegree (2*r)).injective
    rw [class_on_cycles D hx ha,LinearEquiv.apply_symm_apply]
    unfold c
    rw [raw_single,one_zsmul]
  have hcl' (w : Cycles Z.left (r+m)) : b (ofCycle Z (r+m) w) =
      (E.atDegree (2*(r+m))).symm (raw hz (r+m) w) := by
    apply (E.atDegree (2*(r+m))).injective
    rw [class_on_cycles E hz hb,LinearEquiv.apply_symm_apply]
  change HEq (b (rationalMap (quotientPull p.left r m e h) (ofCycle X r c)))
    (((ordinaryCohomologyFunctor ℚ ℚ (degree n r)).map (onPoints p).map.op).hom
      (a (ofCycle X r c)))
  rw [hp,hcl,hcl']
  exact hgen X Y Z n m hx hy hz sx sy sz p q sq M N hM hN D E r x

section Cuts
omit [AlgebraicGeometry.IsNoetherian X.left]
open Cartier RelativeCupProduct
attribute [local instance] specializationOrder

abbrev cutData (X : Variety) (S : Set (Points X)) : Cap.Data :=
  ⟨(full X).space,S,(full X).subspace⟩

structure Cut (M : Model X (full X)) (r : ℤ) (I : Type) where
  S : Set (Points X)
  good : Cap.Good (cutData X S)
  x : I → CyclePoint X.left r
  distinct : Function.Injective (fun i => (x i).val)
  codim : ∀ i, Order.coheight (x i).val = 1
  locus : ∀ t : Points X, M.incl t ∈ S ↔ ∃ i, underlying t ∈ closure {(x i).val}
  inside : ∀ i t, Analytification.push (inclusion X (x i).val) t ∈ S

variable {I : Type} (B : Cut M r I) (hx : projective X)

def Cut.into (i : I) : full (support X (B.x i).val) ⟶ Cap.out (cutData X B.S) :=
  ⟨TopCat.ofHom ⟨fun t => ⟨_,B.inside i t⟩,
    (ComplexPoints.continuousMaps (inclusion X (B.x i).val)).subtype_mk _⟩,
    fun _ h => (h trivial).elim⟩

def Cut.components (B : Cut M r I) (hx : projective X) (hm : ∀ t, M.incl t = t) :
    Components X (cutData X B.S) M r.toNat I where
  C i := ⟨_,support_dim modelsThm hx (B.x i),_,
    (modelsThm _ (support_projective hx (B.x i).val)).2.choose,B.into i⟩
  i j := inclusion X (B.x j).val
  closed _ := inferInstanceAs (IsClosedImmersion (reducedClosureι _))
  η j := (B.x j).val
  distinct := B.distinct
  codim := B.codim
  image j := by
    change Set.range (reducedClosureι (B.x j).val).base = _
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  presents j t := by
    rw [hm]
    exact congrArg (Analytification.push (inclusion X (B.x j).val))
      ((modelsThm _ (support_projective hx (B.x j).val)).2.choose_spec t)
  support := B.locus

lemma shift_of_heq {P : Pair.{0}} {i j k : ℤ} (e : i = k) (f : j = k)
    {z : H P i} {w : H P j} (h : HEq z w) : shift P e z = shift P f w := by
  subst i j
  rw [eq_of_heq h]

def Cut.cycle [Fintype I] (m : I → ℕ) : Cycles X.left r :=
  ∑ i, Finsupp.single (B.x i) (m i : ℤ)

def absoluteCut (X : Variety) (r : ℤ) (hr : 0 ≤ r) (u : Co (full X) 2)
    (z : H (full X) (2*(r.toNat+1) : ℕ)) : H (full X) (2*r : ℤ) :=
  shift (full X) (show ((2*(r.toNat+1) : ℕ) : ℤ) - (2 : ℕ) = 2*r by omega)
    ((P202.CapProducts.pairProductsData ℚ).absolute (full X) 2 (2*(r.toNat+1) : ℕ)
      (u ⊗ₜ[ℚ] z))

lemma raw_cut [Fintype I] (hm : ∀ t, M.incl t = t) (hr : 0 ≤ r)
    (hd : IntegralDim X (r.toNat+1)) (m : I → ℕ)
    (a : HC plane 2) (b : HC (Cap.co (cutData X B.S)) 2)
    (ha : PositiveOrigin a) (hb : LocalEquations (B.components hx hm) m a b)
    (z : H (full X) (2*(r.toNat+1) : ℕ)) (hz : Positive M (r.toNat+1) z) :
    raw hx r (B.cycle m) = absoluteCut X r hr (RelativeCupProduct.forget ℚ (Cap.co (cutData X B.S)) 2 b) z := by
  obtain ⟨⟨L⟩,hc⟩ := Cap.constructionThm
  obtain ⟨c,⟨hf,_,hforget,_⟩,_⟩ := hc L
  let T := cutData X B.S
  have h := divisorThm L c hf X _ hd T B.good M I (B.components hx hm) m a b ha hb z hz
    (fun i => orientation hx (B.x i))
    (fun i => orientation_pos hx (B.x i) _ (modelsThm _ (support_projective hx _)).2.choose_spec)
  let e : ((2*(r.toNat+1) : ℕ) : ℤ) - (2 : ℕ) = 2*r := by omega
  let f : ((2*r.toNat : ℕ) : ℤ) = 2*r := by omega
  have eq := congrArg (Betti.push (Cap.includeSupport T) (2*r)) (shift_of_heq e f h)
  rw [push_shift,push_shift,hforget (P202.CapProducts.pairProductsData ℚ)] at eq
  refine Eq.trans ?_ eq.symm
  unfold Cut.cycle
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [raw_single,map_smul,map_smul,Cap.push_comp]
  unfold fundamentalImage
  rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_natCast]
  rfl


open Supports Set BettiTriangulation
lemma good_closed (hx : projective X) (S : Set X.left) (hs : IsClosed S) :
    Cap.Good (cutData X (underlying ⁻¹' S)) := by
  obtain ⟨T,_⟩ := (modelsThm X hx).2
  refine ⟨T.compact,T.separated,hs.preimage (ComplexPoints.Holomorphic.underlying_continuous X),
    isOpen_univ.isClosed_compl,?_⟩
  obtain ⟨n,f,hf,he⟩ := hx
  let i : X ⟶ projectiveSpace base n := Over.homMk f he
  have : IsClosedImmersion i.left := hf
  let K := range i.left.base
  let L := i.left.base '' S
  have hK : IsClosed K := i.left.isClosedEmbedding.isClosed_range
  have hL : IsClosed L := i.left.isClosedMap _ hs
  obtain ⟨N,hn⟩ := realizationThm X n i inferInstance K ∅ hK isClosed_empty (by simp [K])
  have sur : Function.Surjective N.incl := by
    intro t
    change t ∈ range N.incl
    rw [N.image]
    exact fun h => h
  let e := N.embedding.toIsEmbedding.toHomeomorphOfSurjective sur
  have : CompactSpace (ProjectivePoints n) := ComplexPoints.compact_space n
  have hc := ComplexPoints.Holomorphic.underlying_continuous (projectiveSpace base n)
  have hk : IsCompact (locus K) := (hK.preimage hc).isCompact
  have hb : IsClosed (algebraicPair K L).subspace := (hL.preimage hc).preimage continuous_subtype_val
  obtain ⟨m,C,A,u,hu⟩ := (algebraicThm n K L hK.isLocallyClosed hk hL.isLocallyClosed hb).1
  refine ⟨m,C,A,RelativeParametrizations.Simplicial.Subcomplex.empty C,e.trans u,?_,?_⟩
  · ext t
    change underlying (X := X) t ∈ S ↔ e t ∈ u ⁻¹' A.carrier C
    rw [← hu]
    change underlying t ∈ S ↔ underlying (N.incl t).val ∈ L
    rw [hn]
    change underlying t ∈ S ↔ i.left.base (underlying t) ∈ i.left.base '' S
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨w,hw,e⟩ => i.left.isEmbedding.injective e ▸ hw⟩
  · ext t
    exact iff_of_false (fun h => h trivial) (fun h => h)

open private fibreCycle_apply coheight_of_cyclePoint mem_genericPointsIn_fibre
  singleton_closed_of_section fibreCycle_eq_localLength from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
open private principal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiNormalizationComponents
open private pointDim_add_coheight coheight_eq_zero_iff_generic from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

variable (q : X.left ⟶ Line ℂ) (a : Endpoint ℂ)
abbrev IndexAt (r : ℤ) (q : X.left ⟶ Line ℂ) (a : Endpoint ℂ) :=
  {x : CyclePoint X.left r // q x.val = a.point}

lemma fibreIndexFinite [AlgebraicGeometry.IsIntegral X.left]
    (hd : IntegralDim X (r.toNat+1)) (hr : 0 ≤ r)
    (hne : q (genericPoint X.left) ≠ a.point) : Finite (IndexAt (X := X) r q a) := by
  have := hd.1.1
  have := hd.1.2.1
  have := SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType X.hom
  have hdim : HasDimension (topologicalKrullDim X.left) (r+1) :=
    ⟨by omega,by rw [hd.2.2,show (r+1).toNat = r.toNat+1 by omega]⟩
  let f : IndexAt (X := X) r q a → genericPointsIn (q ⁻¹' {a.point}) :=
    fun x => ⟨x.val.val,(mem_genericPointsIn_fibre q _ hne _
      (coheight_of_cyclePoint X.hom hdim x.val)).mpr x.property⟩
  let := (finite_genericPointsIn (q ⁻¹' {a.point})).to_subtype
  exact Finite.of_injective f fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : genericPointsIn (q ⁻¹' {a.point}) => z.val) e))

open private principalQuotient_length_of_ringEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
open TopologicalSpace IsLocalRing

abbrev fibreData (q : X.left ⟶ Line ℂ) (a : Endpoint ℂ) :=
  cutData X (underlying ⁻¹' (q ⁻¹' {a.point}))

/-- Pullback of a local parameter, tested on scheme germs and in relative cohomology. -/
def ParameterCharts (M : Model X (full X)) (q : X.left ⟶ Line ℂ) (a : Endpoint ℂ)
    (u : HC plane 2) (b : HC (Cap.co (fibreData (X := X) q a)) 2) : Prop :=
  ∀ x : X.left, ∃ (U : Variety) (j : U ⟶ X) (_ : IsOpenImmersion j.left)
    (s : Γ(U.left,⊤)) (k : chartPair (D := fibreData (X := X) q a) M j ⟶
      Cap.co (fibreData (X := X) q a)) (t : chartPair (D := fibreData (X := X) q a) M j ⟶ plane),
    x ∈ range j.left.base ∧
    (∀ y : U.left, U.left.presheaf.germ ⊤ y trivial s ∈ nonZeroDivisors (U.left.presheaf.stalk y)) ∧
    (∀ y : U.left, ¬ IsUnit (U.left.presheaf.germ ⊤ y trivial s) ↔ q (j.left y) = a.point) ∧
    (∀ y : Points U, k.map y = M.incl (Analytification.push j y) ∧
      t.map y 0 = value (X := U) s y) ∧ pull k 2 b = pull t 2 u ∧
    ∀ y : U.left, q (j.left y) = a.point →
      ∃ n : (Line ℂ).presheaf.stalk (q (j.left y)), Ideal.span {n} = maximalIdeal _ ∧
        U.left.presheaf.germ ⊤ y trivial s = j.left.stalkMap y (q.stalkMap (j.left y) n)

variable [AlgebraicGeometry.IsIntegral X.left]

lemma fibre_locus (hd : IntegralDim X (r.toNat+1)) (hr : 0 ≤ r)
    (hne : q (genericPoint X.left) ≠ a.point)
    {u b} (hb : ParameterCharts M q a u b) (x : X.left) :
    q x = a.point ↔ ∃ i : IndexAt (X := X) r q a, x ∈ closure {i.val.val} := by
  have := hd.1.1
  have := hd.1.2.1
  have := SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType X.hom
  constructor
  · intro h
    obtain ⟨U,j,hj,s,k,t,⟨w,rfl⟩,_,hs,_⟩ := hb x
    have := LocallyOfFiniteType.isLocallyNoetherian j.left
    obtain ⟨y,hy,hc,he⟩ := principal s w ((hs w).mpr h)
    have he' := (hs y).mp he
    have hle : Order.coheight (j.left y) ≤ 1 := by
      rw [coheight_eq_of_isOpenImmersion]
      exact hc
    have hn : Order.coheight (j.left y) ≠ 0 := by
      intro hz
      rw [(coheight_eq_zero_iff_generic _ _).mp hz] at he'
      exact hne he'
    obtain ⟨d,l,hd',hl,eq⟩ := pointDim_add_coheight X.hom _ hd.2.2 (j.left y)
    rw [hl] at hn hle
    have ll : l ≤ 1 := by exact_mod_cast hle
    have ln : l ≠ 0 := by exact_mod_cast hn
    have ed : d = r.toNat := by omega
    exact ⟨⟨⟨j.left y,hr,by rw [hd',ed]⟩,he'⟩,
      specializes_iff_mem_closure.mp (hy.map j.left.continuous)⟩
  · rintro ⟨i,hi⟩
    exact (closure_minimal (singleton_subset_iff.mpr (show i.val.val ∈ q ⁻¹' {a.point} from i.property))
      ((singleton_closed_of_section a).preimage q.continuous)) hi

lemma fibre_raw (hx : projective X) (hd : IntegralDim X (r.toNat+1))
    (hr : 0 ≤ r) (hm : ∀ t, M.incl t = t) (hne : q (genericPoint X.left) ≠ a.point)
    {u b} (hu : PositiveOrigin u) (hb : ParameterCharts M q a u b)
    (z : H (full X) (2*(r.toNat+1) : ℕ)) (hz : Positive M (r.toNat+1) z) :
    raw hx r (fibreCycle q a.point r) = absoluteCut X r hr
      (RelativeCupProduct.forget ℚ (Cap.co (fibreData (X := X) q a)) 2 b) z := by
  classical
  have := hd.1.1
  have := hd.1.2.1
  have := SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType X.hom
  have hdim : HasDimension (topologicalKrullDim X.left) (r+1) :=
    ⟨by omega,by rw [hd.2.2,show (r+1).toNat = r.toNat+1 by omega]⟩
  let J := IndexAt (X := X) r q a
  let _ : Finite J := fibreIndexFinite q a hd hr hne
  let _ := Fintype.ofFinite J
  have loc := fibre_locus q a hd hr hne hb
  let C : Cut M r J := {
    S := underlying ⁻¹' (q ⁻¹' {a.point})
    good := good_closed hx _ ((singleton_closed_of_section a).preimage q.continuous)
    x := Subtype.val
    distinct := fun _ _ e => Subtype.ext (Subtype.ext e)
    codim := fun i => coheight_of_cyclePoint X.hom hdim i.val
    locus := fun t => by rw [hm]; exact loc _
    inside := by
      intro i t
      apply (loc _).mpr
      refine ⟨i,?_⟩
      have hrange : range (reducedClosureι i.val.val) = closure {i.val.val} := by
        rw [reducedClosureι,Scheme.IdealSheafData.range_subschemeι,reducedClosureIdeal,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        rfl
      rw [← hrange]
      exact ⟨underlying t,rfl⟩ }
  let m : J → ℕ := fun i => (fibreCycle q a.point r i.val).toNat
  have hc : fibreCycle q a.point r = C.cycle m := by
    ext x
    unfold Cut.cycle
    rw [Finsupp.finsetSum_apply]
    by_cases h : q x.val = a.point
    · let i : J := ⟨x,h⟩
      rw [Finset.sum_eq_single i]
      · change _ = Finsupp.single x (m i : ℤ) x
        rw [Finsupp.single_eq_same]
        symm
        apply Int.toNat_of_nonneg
        rw [fibreCycle_apply]
        split <;> simp
      · intro j _ hj
        exact Finsupp.single_eq_of_ne (fun e => hj (Subtype.ext e.symm))
      · simp
    · rw [fibreCycle_apply,dite_eq_right (fun e => h ((mem_genericPointsIn_fibre q _ hne _
        (coheight_of_cyclePoint X.hom hdim x)).mp e))]
      symm
      exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne
        (fun e => h ((congrArg (fun w : CyclePoint X.left r => q w.val) e).trans j.property))
  rw [hc]
  apply raw_cut C hx hm hr hd m u b hu _ z hz
  intro x
  obtain ⟨U,j,hj,s,k,t,hx',hn,hs,hp,he,hl⟩ := hb x
  refine ⟨U,j,hj,s,k,t,hx',hn,fun y => (hs y).trans (loc _),hp,he,?_⟩
  intro i y ey
  change j.left y = i.val.val at ey
  obtain ⟨v,hv,eq⟩ := hl y (by rw [ey]; exact i.property)
  let w : CyclePoint X.left r := ⟨j.left y,ey.symm ▸ i.val.property⟩
  change (fibreCycle q a.point r i.val).toNat = _
  rw [show i.val = w from Subtype.ext ey.symm,
    fibreCycle_eq_localLength q a.point r w hne (coheight_of_cyclePoint X.hom hdim w) v
      (by rw [ite_eq_left (show q w.val = a.point from (congrArg q ey).trans i.property)]; exact hv),
    Int.toNat_natCast,eq]
  exact congrArg ENat.toNat (principalQuotient_length_of_ringEquiv
    (asIso (j.left.stalkMap y)).commRingCatIsoToRingEquiv (q.stalkMap (j.left y) v)).symm


end Cuts

open private singleton_closed_of_section lineIntegral lineCharts genericPoint_ne_endpoint from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

/-- Remaining input on a graph. Each point has its own supported class
but all give the same ordinary cohomology class. -/
def CommonParameterClass : Prop :=
  ∀ (X : Variety) (_hx : projective X) (r : ℤ), 0 ≤ r →
  ∀ (A : HorizontalComponent X.hom r) (M : Model (graph A) (full (graph A))),
    (∀ t, M.incl t = t) → ∀ u, Cartier.PositiveOrigin u →
    ∃ v : Co (full (graph A)) 2, ∀ a : Endpoint ℂ,
      ∃ b, ParameterCharts M A.parameter a u b ∧
        RelativeCupProduct.forget ℚ (Cap.co (fibreData (X := graph A) A.parameter a)) 2 b = v

theorem descent_of_parameters (h : CommonParameterClass) : descent := by
  apply descent_of_graph
  intro X hx r hr A a b _
  have hg := graph_projective hx A
  have hd : IntegralDim (graph A) (r.toNat+1) := by
    refine ⟨(modelsThm _ hg).1,A.integral,?_⟩
    exact (A.dimension.2.trans (by rw [show (r+1).toNat = r.toNat+1 by omega]))
  have : AlgebraicGeometry.IsIntegral (graph A).left := A.integral
  have := A.integral
  have := A.dominant
  have hne (p : Endpoint ℂ) : A.parameter (genericPoint A.scheme) ≠ p.point := by
    have := lineIntegral ℂ
    rw [SchemeFoundations.Specs.IntegralCurves.map_genericPoint A.parameter]
    exact
      (genericPoint_ne_endpoint (lineCharts ℂ) p)
  obtain ⟨M,hm⟩ := (modelsThm _ hg).2
  obtain ⟨z,hz⟩ := (integralThm _ _ M _ hd).exists
  obtain ⟨u,hu⟩ := Cartier.generatorThm.exists
  obtain ⟨v,hv⟩ := h X hx r hr A M hm u hu
  obtain ⟨b₁,h₁,e₁⟩ := hv a
  obtain ⟨b₂,h₂,e₂⟩ := hv b
  have ea := fibre_raw (X := graph A) (r := r) A.parameter a hg hd hr hm (hne a) hu h₁ z hz
  have eb := fibre_raw (X := graph A) (r := r) A.parameter b hg hd hr hm (hne b) hu h₂ z hz
  rw [e₁] at ea
  rw [e₂] at eb
  exact ea.trans eb.symm


section Line
omit [AlgebraicGeometry.IsNoetherian X.left]
open Cartier Set IsLocalRing
open private stalkMap_injective_of_dominant from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

abbrev line : Variety := Over.mk (lineMap ℂ)
abbrev pointPair (a : Endpoint ℂ) : Pair.{0} :=
  ⟨(full line).space,(underlying (X := line) ⁻¹' {a.point})ᶜ⟩

abbrev pointChart {U : Variety} (j : U ⟶ line) (a : Endpoint ℂ) : Pair.{0} :=
  ⟨(full U).space,{t : Points U | j.left (underlying t) ≠ a.point}⟩

def pointChartMap {U : Variety} (j : U ⟶ line) (a : Endpoint ℂ) :
    pointChart j a ⟶ pointPair a :=
  ⟨(onPoints j).map,fun _ h => h⟩

def Parameter (a : Endpoint ℂ) {W : Scheme.{0}} (g : W ⟶ Line ℂ)
    (y : W) (s : W.presheaf.stalk y) : Prop :=
  ∃ n : (Line ℂ).presheaf.stalk (g y), n ≠ 0 ∧
    (¬ IsUnit n ↔ g y = a.point) ∧
    (g y = a.point → Ideal.span {n} = maximalIdeal _) ∧ s = g.stalkMap y n

def PointClass (a : Endpoint ℂ) (u : HC plane 2) (b : HC (pointPair a) 2) : Prop :=
  ∀ x : Line ℂ, ∃ (U : Variety) (j : U ⟶ line) (_ : IsOpenImmersion j.left)
    (s : Γ(U.left,⊤)) (t : pointChart j a ⟶ plane),
    x ∈ range j.left.base ∧
    (∀ y : U.left, Parameter a j.left y (U.left.presheaf.germ ⊤ y trivial s)) ∧
    (∀ y : Points U, t.map y 0 = value (X := U) s y) ∧
      pull (pointChartMap j a) 2 b = pull t 2 u

def pointPull (q : X ⟶ line) (a : Endpoint ℂ) :
    Cap.co (fibreData (X := X) q.left a) ⟶ pointPair a :=
  ⟨(onPoints q).map,fun _ h => h⟩

lemma Parameter.comp {U V : Scheme.{0}} {g : U ⟶ Line ℂ} (l : V ⟶ U)
    {a : Endpoint ℂ} {y : V} {s : U.presheaf.stalk (l y)} (h : Parameter a g (l y) s) :
    Parameter a (l ≫ g) y (l.stalkMap y s) := by
  obtain ⟨n,hn,h₁,h₂,rfl⟩ := h
  refine ⟨n,hn,h₁,h₂,?_⟩
  rw [Scheme.Hom.stalkMap_comp]
  rfl

lemma pull_parameter {U V : Variety} {i : V ⟶ X} {l : V ⟶ U}
    {q : X ⟶ line} {j : U ⟶ line} (e : l ≫ j = i ≫ q)
    {a : Endpoint ℂ} {s : Γ(U.left,⊤)}
    (h : ∀ y : U.left, Parameter a j.left y (U.left.presheaf.germ ⊤ y trivial s))
    (y : V.left) : Parameter a (i.left ≫ q.left) y
      (V.left.presheaf.germ ⊤ y trivial (l.left.appTop s)) := by
  have h' := Parameter.comp l.left (y := y) (h (l.left y))
  have ee : l.left ≫ j.left = i.left ≫ q.left := congrArg Over.Hom.left e
  rw [ee,l.left.germ_stalkMap_apply] at h'
  exact h'

lemma pointClass_pull [AlgebraicGeometry.IsIntegral X.left] (q : X ⟶ line)
    [IsDominant q.left] (hm : ∀ t, M.incl t = t)
    {a : Endpoint ℂ} {u b} (hb : PointClass a u b) :
    ParameterCharts M q.left a u (pull (pointPull q a) 2 b) := by
  intro x
  obtain ⟨U,j,hj,s,t,hx,hs,ht,he⟩ := hb (q.left x)
  let V : Variety := Over.mk (pullback.fst q.left j.left ≫ X.hom)
  let i : V ⟶ X := Over.homMk (pullback.fst q.left j.left)
  let l : V ⟶ U := Over.homMk (pullback.snd q.left j.left) (by
    change pullback.snd q.left j.left ≫ U.hom = pullback.fst q.left j.left ≫ X.hom
    rw [← Over.w j,← Over.w q,← Category.assoc,← Category.assoc,pullback.condition])
  have e : l ≫ j = i ≫ q := Over.OverMorphism.ext (pullback.condition.symm)
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (pullback.fst q.left j.left))
  have hxi : x ∈ range i.left.base := by
    change x ∈ range (pullback.fst q.left j.left)
    rw [Scheme.Pullback.range_fst]
    exact hx
  let P := chartPair (D := fibreData (X := X) q.left a) M i
  let k : P ⟶ Cap.co (fibreData (X := X) q.left a) :=
    ⟨(onPoints i).map,fun y h => by
      change M.incl (Analytification.push i y) ∉ _ at h
      rw [hm] at h
      exact h⟩
  let v : P ⟶ pointChart j a := ⟨(onPoints l).map,by
    intro y h
    change M.incl (Analytification.push i y) ∉ _ at h
    rw [hm] at h
    change underlying (Analytification.push j (Analytification.push l y)) ≠ a.point
    rw [← ComplexPoints.push_comp,e,ComplexPoints.push_comp]
    exact h⟩
  have sq : k ≫ pointPull q a = v ≫ pointChartMap j a := by
    apply PairMap.ext
    ext y
    exact ((ComplexPoints.push_comp i q y).symm.trans
      (by rw [← e,ComplexPoints.push_comp]; rfl))
  have : AlgebraicGeometry.IsIntegral line.left := lineIntegral ℂ
  have : Nonempty V.left := (show x ∈ range i.left.base from hxi).choose |> Nonempty.intro
  have : AlgebraicGeometry.IsIntegral V.left := isIntegral_of_isOpenImmersion i.left
  have hg := pull_parameter e hs
  refine ⟨V,i,hi,l.left.appTop s,k,v ≫ t,hxi,?_,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨n,hn,_,_,eq⟩ := hg y
    rw [eq,Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
    apply mem_nonZeroDivisors_of_ne_zero
    intro hz
    have hh := (asIso (i.left.stalkMap y)).commRingCatIsoToRingEquiv.injective
      (hz.trans (map_zero (i.left.stalkMap y).hom).symm)
    exact hn (stalkMap_injective_of_dominant q.left _ (hh.trans (map_zero _).symm))
  · intro y
    obtain ⟨n,_,hn,_,eq⟩ := hg y
    rw [eq]
    change ¬ IsUnit (((i.left ≫ q.left).stalkMap y).hom n) ↔ _
    rw [isUnit_map_iff]
    exact hn
  · intro y
    exact ⟨(hm _).symm,ht (Analytification.push l y)⟩
  · rw [Cap.pull_comp,sq,← Cap.pull_comp,he,Cap.pull_comp]
  · intro y hy
    obtain ⟨n,_,_,hn,eq⟩ := hg y
    refine ⟨n,hn hy,?_⟩
    rw [eq,Scheme.Hom.stalkMap_comp]
    rfl


def PointClasses : Prop :=
  ∀ u, PositiveOrigin u → ∃ v : Co (full line) 2, ∀ a : Endpoint ℂ,
    ∃ b, PointClass a u b ∧ RelativeCupProduct.forget ℚ (pointPair a) 2 b = v

lemma forget_pointPull (q : X ⟶ line) (a : Endpoint ℂ) (b : HC (pointPair a) 2) :
    RelativeCupProduct.forget ℚ (Cap.co (fibreData (X := X) q.left a)) 2
        (pull (pointPull q a) 2 b) =
      ((ordinaryCohomologyFunctor ℚ ℚ 2).map (onPoints q).map.op).hom
        (RelativeCupProduct.forget ℚ (pointPair a) 2 b) :=
  CategoryTheory.congr_fun
    (P202.AlexanderDuality.relativeToAbsolute_naturality ℚ _ _ (pointPull q a) 2) b

theorem parameters_of_points (h : PointClasses) : CommonParameterClass := by
  intro X _ r _ A M hm u hu
  obtain ⟨v,hv⟩ := h u hu
  let q : graph A ⟶ line := Over.homMk A.parameter (by
    change (A.ι ≫ pullback.snd _ _) ≫ lineMap ℂ = (A.ι ≫ pullback.fst _ _) ≫ X.hom
    rw [Category.assoc,Category.assoc,pullback.condition])
  have : AlgebraicGeometry.IsIntegral (graph A).left := A.integral
  have : IsDominant q.left := A.dominant
  refine ⟨((ordinaryCohomologyFunctor ℚ ℚ 2).map (onPoints q).map.op).hom v,?_⟩
  intro a
  obtain ⟨b,hb,he⟩ := hv a
  refine ⟨_,pointClass_pull q hm hb,?_⟩
  exact (forget_pointPull q a b).trans (congrArg _ he)

theorem descent_of_points (h : PointClasses) : descent :=
  descent_of_parameters (parameters_of_points h)

end Line

section Point
open Set Cartier LocalOrientation Topology
variable {a : Endpoint ℂ}

lemma line_projective : projective line :=
  ⟨1,𝟙 _,inferInstance,Category.id_comp _⟩

structure Center (a : Endpoint ℂ) where
  U : Variety
  j : U ⟶ line
  hj : IsOpenImmersion j.left
  p : U ⟶ A 1
  hp : IsIso p.left
  param : ∀ y : U.left, Parameter a j.left y
    (U.left.presheaf.germ ⊤ y trivial (p.left.appTop (AffineSpace.coord base (0 : Fin 1))))

namespace Center
variable (C : Center a)

abbrev s := C.p.left.appTop (AffineSpace.coord base (0 : Fin 1))
abbrev coord (y : Points C.U) := coords 1 (Analytification.push C.p y)
lemma coord_homeo : IsHomeomorph C.coord := by
  have := C.hp
  have : IsIso C.p := by
    let : IsIso ((Over.forget _).map C.p) := C.hp
    exact isIso_of_reflects_iso C.p (Over.forget _)
  have h : IsHomeomorph (Analytification.push C.p) := by
    refine ⟨ComplexPoints.continuousMaps _,?_,?_⟩
    · exact (ComplexPoints.openMaps C.p inferInstance).isOpenMap
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨Analytification.push (inv C.p),fun x => by
            rw [← ComplexPoints.push_comp,IsIso.hom_inv_id]; exact Category.comp_id _,
          fun x => by rw [← ComplexPoints.push_comp,IsIso.inv_hom_id]; exact Category.comp_id _⟩
  exact (ComplexPoints.affineComparison 1).comp h

lemma vanishes (x : Points C.U) : C.coord x = 0 ↔ C.j.left (underlying x) = a.point := by
  obtain ⟨n,_,h,_,e⟩ := C.param (underlying x)
  have h' := ComplexPoints.mem_basic x C.s
  rw [Scheme.mem_basicOpen] at h'
  change IsUnit (C.U.left.presheaf.germ ⊤ (underlying x) trivial C.s) ↔ C.coord x 0 ≠ 0 at h'
  rw [show C.U.left.presheaf.germ ⊤ (underlying x) trivial C.s = (C.j.left.stalkMap _).hom n from e,
    isUnit_map_iff] at h'
  refine Iff.trans ?_ h
  rw [h',not_not]
  exact ⟨fun e => congrFun e 0,fun e => line_ext e⟩

def toPlane : pointChart C.j a ⟶ plane :=
  ⟨TopCat.ofHom ⟨C.coord,C.coord_homeo.continuous⟩,
    fun x h e => h ((C.vanishes x).mp e)⟩

lemma center_mem : a.point ∈ range C.j.left.base := by
  obtain ⟨x,hx⟩ := C.coord_homeo.surjective 0
  exact ⟨_,(C.vanishes x).mp hx⟩

lemma extend (u : HC plane 2) :
    ∃ b, pull (pointChartMap C.j a) 2 b = pull C.toPlane 2 u := by
  have := C.hj
  have h := Cap.Germ.support_bij (pointChartMap C.j a) (ComplexPoints.openMaps C.j C.hj)
    (underlying (X := line) ⁻¹' {a.point})
    ((singleton_closed_of_section a).preimage (ComplexPoints.Holomorphic.underlying_continuous line))
    (fun t ht => (ComplexPoints.mem_range C.j t).mpr
      ((show underlying t = a.point from ht).symm ▸ C.center_mem))
    (fun _ => Iff.rfl) rfl 2
  let e := LinearEquiv.ofBijective _ h
  let D := Duality.evaluate (pointChart C.j a) 2
  refine ⟨(Duality.evaluate (pointPair a) 2).symm
    ((D (pull C.toPlane 2 u)).comp e.symm.toLinearMap),?_⟩
  apply D.injective
  apply LinearMap.ext
  intro z
  unfold D
  rw [pairing,LinearEquiv.apply_symm_apply]
  exact congrArg (D (pull C.toPlane 2 u)) (e.symm_apply_apply z)

end Center

lemma pointClass_of_chart (C : Center a) (u : HC plane 2) (b : HC (pointPair a) 2)
    (h : pull (pointChartMap C.j a) 2 b = pull C.toPlane 2 u) : PointClass a u b := by
  intro x
  by_cases e : x = a.point
  · subst x
    exact ⟨C.U,C.j,C.hj,C.s,C.toPlane,C.center_mem,C.param,fun _ => rfl,h⟩
  let W : line.left.Opens := ⟨{a.point}ᶜ,(singleton_closed_of_section a).isOpen_compl⟩
  let V : Variety := Over.mk (W.ι ≫ line.hom)
  let j : V ⟶ line := Over.homMk W.ι
  let t : pointChart j a ⟶ plane := ⟨TopCat.ofHom ⟨fun _ => (1 : E 1),continuous_const⟩,
    fun _ _ => (one_ne_zero : (1 : E 1) ≠ 0)⟩
  have miss (y : V.left) : j.left y ≠ a.point := y.property
  refine ⟨V,j,inferInstanceAs (IsOpenImmersion W.ι),1,t,⟨⟨x,e⟩,rfl⟩,?_,?_,?_⟩
  · intro y
    exact ⟨1,one_ne_zero,iff_of_false (fun h => h isUnit_one) (miss y),
      fun h => (miss y h).elim,(map_one _).trans (map_one _).symm⟩
  · intro y
    change (1 : ℂ) = value (X := V) 1 y
    exact ((congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (map_one (y : origin ⟶ V).left.appTop.hom)).trans (map_one _)).symm
  · have eq : (pointChart j a).subspace = univ := eq_univ_of_forall fun y => miss (underlying y)
    exact (ModuleCat.subsingleton_of_isZero
      (P202.ThomClass.relativeCohomology_isZero_of_subspace_eq_univ ℚ ℚ _ eq 2)).elim _ _

def atPoint (a : Endpoint ℂ) : full line ⟶ pointPair a :=
  ⟨𝟙 _,fun _ h => (h trivial).elim⟩

lemma forget_atPoint (a : Endpoint ℂ) (b : HC (pointPair a) 2) :
    RelativeCupProduct.forget ℚ (full line) 2 (pull (atPoint a) 2 b) =
    RelativeCupProduct.forget ℚ (pointPair a) 2 b := by
  have e := P202.AlexanderDuality.relativeToAbsolute_naturality ℚ _ _ (atPoint a) 2
  have h : (atPoint a).map.op = 𝟙 _ := rfl
  rw [h,CategoryTheory.Functor.map_id] at e
  exact CategoryTheory.congr_fun e b

lemma point_evaluation (C : Center a) {u : HC plane 2} (hu : PositiveOrigin u)
    {b : HC (pointPair a) 2} (hb : pull (pointChartMap C.j a) 2 b = pull C.toPlane 2 u)
    (M : Model line (full line)) (hm : ∀ t, M.incl t = t)
    {z : H (full line) 2} (hz : Positive M 1 z) :
    Duality.evaluate (full line) 2 (pull (atPoint a) 2 b) z = 1 := by
  have := C.hp
  let V : Set (Points C.U) := univ
  obtain ⟨x,hx⟩ := C.coord_homeo.surjective 0
  let y : V := ⟨x,trivial⟩
  let f := fun w : V => M.incl (Analytification.push C.j w.val)
  let g := fun w : V => C.coord w.val
  have hf : IsOpenEmbedding f := M.embedding.comp ((ComplexPoints.openMaps C.j C.hj).comp
    isOpen_univ.isOpenEmbedding_subtypeVal)
  have hg : IsOpenEmbedding g := C.coord_homeo.isOpenEmbedding.comp
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨w,hw,hw'⟩ := hz C.U C.j C.p C.hj inferInstance V y hf hg
  let l : localPair V y ⟶ pointChart C.j a :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,
      fun t h he => h (Subtype.ext (C.coord_homeo.injective (((C.vanishes t.val).mpr he).trans hx.symm)))⟩
  let k : localPair (full line).space (f y) ⟶ pointPair a :=
    ⟨𝟙 _,by
      intro t ht he
      change underlying (X := line) t = a.point at he
      apply ht
      change t = M.incl (Analytification.push C.j x)
      rw [hm]
      have := C.hj
      obtain ⟨v,rfl⟩ := (ComplexPoints.mem_range C.j t).mpr (he.symm ▸ C.center_mem)
      exact congrArg (Analytification.push C.j) (C.coord_homeo.injective
        (((C.vanishes v).mpr he).trans hx.symm))⟩
  have sq : localMap f hf y ≫ k = l ≫ pointChartMap C.j a :=
    PairMap.ext _ _ (by ext t; exact hm _)
  have eq : Betti.push (l ≫ pointChartMap C.j a) 2 w = Betti.push (atPoint a) 2 z := by
    rw [← sq,← Cap.push_comp]
    exact (congrArg (Betti.push k 2) hw).trans (Cap.push_comp _ k 2 z)
  rw [pairing,← eq,← Cap.push_comp,← pairing,hb,pairing,Cap.push_comp]
  have general (d : E 1) (h : g y = d) (v : localPair V y ⟶ localPair (E 1) d)
      (hv : ∀ t, v.map t = g t) :
      Represents (localPair (E 1) d) 2 (Finsupp.single (positiveSimplex 1 d) 1)
        (Betti.push v 2 w) := by
    subst d
    rw [show v = localMap g hg y from PairMap.ext _ _ (by ext t; exact hv t)]
    exact hw'
  exact hu _ (general 0 hx _ (fun _ => rfl))

lemma line_smooth : SmoothOfRelativeDimension 1 line.hom := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts base 1
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) C.opens C.cover
  intro i
  obtain ⟨e,he,_⟩ := C.affineCoordinates i
  change SmoothOfRelativeDimension 1 ((C.opens i).ι ≫ (projectiveSpace base 1).hom)
  rw [← C.over, ← he, MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension 1)]
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)]
  apply AffineSpace.smoothOfRelativeDimension_of_card_eq
  let σ : ULift.{0} (_root_.Specs.SchemeFoundations.RelativeProjectiveSpace.CoordinateIndices i) ≃ Fin 1 := Equiv.ulift.trans (finSuccAboveEquiv i).symm
  exact (Nat.card_congr σ).trans (Nat.card_fin _)

lemma line_connected : PreconnectedSpace (Points line) := by
  obtain ⟨_,q,hq,_⟩ := ComplexPoints.projectiveComparison 1
  have rank : 1 < Module.rank ℝ (Fin (1+1) → ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    norm_num [Complex.finrank_real_complex]
  have h : PreconnectedSpace {z : Fin (1+1) → ℂ // z ≠ 0} :=
    isPreconnected_iff_preconnectedSpace.mp
      (isConnected_compl_singleton_of_one_lt_rank rank 0).isPreconnected
  exact hq.surjective.denseRange.preconnectedSpace hq.continuous

lemma local_zero {P : Pair.{0}} (A : Manifold 2 P.space) (h : IsEmpty P.sub)
    (z : H P 2) :
    IsClopen {x : P.space | Betti.push (point P x (fun hx => h.false ⟨x,hx⟩)) 2 z = 0} := by
  let S := {x : P.space | Betti.push (point P x (fun hx => h.false ⟨x,hx⟩)) 2 z = 0}
  have loc (x : P.space) : ∃ V : Set P.space, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ S ↔ x ∈ S := by
    obtain ⟨B,hx,_⟩ := P202.LocalOrientation.coordinateBall_basis A x isOpen_univ (mem_univ _)
    let i : P ⟶ supportedPair P.space B.closed := ⟨𝟙 _,fun y hy => (h.false ⟨y,hy⟩).elim⟩
    have eq (y : P.space) (hy : y ∈ B.interior) : y ∈ S ↔ Betti.push i 2 z = 0 := by
      have hi := ((P202.LocalOrientation.ballRestriction ℚ 2 _ A B).2 y hy).injective
      rw [← hi.eq_iff,map_zero]
      exact iff_of_eq (congrArg (fun w => w = 0)
        (Cap.push_comp i (pointMap (B.interior_subset_closed hy)) 2 z).symm)
    exact ⟨_,P202.LocalOrientation.ball_interior_open B,hx,fun y hy => (eq y hy).trans (eq x hx).symm⟩
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V,hv,hxv,e⟩ := loc x
    exact ⟨V,fun y hy h => hx ((e y hy).mp h),hv,hxv⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V,hv,hxv,e⟩ := loc x
    exact ⟨V,fun y hy => (e y hy).mpr hx,hv,hxv⟩


lemma line_span {M : Model line (full line)} (D : PD M 1) (t : Points line)
    (w : H (full line) 2) : ∃ c : ℚ, c • D.top = w := by
  have hx := (modelsThm line line_projective).1
  obtain ⟨c,hc⟩ := (positive_generator M 1 hx line_smooth D.positive t).2 (valueAt M 1 w t)
  refine ⟨c,?_⟩
  have : PreconnectedSpace (full line).space := line_connected
  have hz : valueAt M 1 (c • D.top - w) t = 0 := by
    unfold valueAt at *
    rw [map_sub,map_smul,sub_eq_zero]
    exact hc
  have he := (local_zero D.manifold D.empty (c • D.top - w)).eq_univ ⟨M.incl t,hz⟩
  apply sub_eq_zero.mp
  apply smooth_detection M 1 hx line_smooth
  intro x
  have h := eq_univ_iff_forall.mp he (M.incl x)
  unfold valueAt
  rw [map_zero]
  exact h

open private finiteEndpoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
lemma classes_of_centers (h : ∀ a, Nonempty (Center a)) : PointClasses := by
  intro u hu
  let C := fun a => Classical.choice (h a)
  choose b hb using fun a => (C a).extend u
  obtain ⟨M,hm,⟨D⟩⟩ := projectiveDuality line_projective line_smooth
  let a₀ := finiteEndpoint (lineCharts ℂ) 0
  refine ⟨RelativeCupProduct.forget ℚ (pointPair a₀) 2 (b a₀),?_⟩
  intro a
  refine ⟨b a,pointClass_of_chart (C a) u _ (hb a),?_⟩
  have eq : pull (atPoint a) 2 (b a) = pull (atPoint a₀) 2 (b a₀) := by
    apply (Duality.evaluate (full line) 2).injective
    apply LinearMap.ext
    intro w
    obtain ⟨x,_⟩ := (C a).coord_homeo.surjective 0
    obtain ⟨c,rfl⟩ := line_span D (Analytification.push (C a).j x) w
    rw [map_smul,map_smul,point_evaluation (C a) hu (hb a) M hm D.positive,
      point_evaluation (C a₀) hu (hb a₀) M hm D.positive]
  rw [← forget_atPoint,← forget_atPoint a₀,eq]


open _root_.Specs.SchemeFoundations.GluedAffineLines (affineLine)
open private j lineChartIsOpenImmersion over_base endpoint_eq_finite_or_infinity
  affineEndpoint affinePoint chartCoordinate_span chartCoordinateAt chartCoordinateAt_map
  scalarAt scalarAt_chart from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

abbrev polyLine : Variety := Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))

def translateEquiv (c : ℂ) : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).trans (Polynomial.algEquivAevalXAddC (-c))

def translateIso (c : ℂ) : polyLine.left ≅ (A 1).left :=
  Scheme.Spec.mapIso (translateEquiv c).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso _ (CommRingCat.of ℂ)).symm

lemma translate_over (c : ℂ) : (translateIso c).hom ≫ (A 1).hom = polyLine.hom := by
  change (Spec.map (CommRingCat.ofHom (translateEquiv c).toRingEquiv.toRingHom) ≫
    (AffineSpace.SpecIso (Fin 1) (CommRingCat.of ℂ)).inv) ≫
    (AffineSpace (Fin 1) base ↘ base) = _
  rw [Category.assoc,AffineSpace.SpecIso_inv_over,← Spec.map_comp]
  exact congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of (Polynomial ℂ) => Spec.map f)
    (CommRingCat.hom_ext (RingHom.ext fun a => (translateEquiv c).commutes a))

lemma translate_coord (c : ℂ) :
    (translateIso c).hom.appTop (AffineSpace.coord base (0 : Fin 1)) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv (Polynomial.X - Polynomial.C c) := by
  let f := CommRingCat.ofHom (translateEquiv c).toRingEquiv.toRingHom
  change (Spec.map f ≫ (AffineSpace.SpecIso (Fin 1) (CommRingCat.of ℂ)).inv).appTop
    (AffineSpace.coord _ _) = _
  rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.SpecIso_inv_appTop_coord,
    ← CommRingCat.comp_apply,← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
  apply congrArg ((Scheme.ΓSpecIso _).inv)
  change translateEquiv c (MvPolynomial.X 0) = _
  unfold translateEquiv
  rw [AlgEquiv.trans_apply,show MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (MvPolynomial.X 0) =
    Polynomial.X from MvPolynomial.eval₂_X _ _ _]
  change Polynomial.aeval (Polynomial.X + Polynomial.C (-c)) Polynomial.X = _
  rw [Polynomial.aeval_X,map_neg,sub_eq_add_neg]

lemma center_chart (b : Bool) (c : ℂ) (ha : a.point = (affineEndpoint (lineCharts ℂ) b c).point) :
    Nonempty (Center a) := by
  classical
  let L := lineCharts ℂ
  have := lineChartIsOpenImmersion L b
  let i : polyLine ⟶ line := Over.homMk (j L b) (by
    change j L b ≫ lineMap ℂ = _
    unfold j
    rw [Category.assoc]
    exact over_base L b)
  let p : polyLine ⟶ A 1 := Over.homMk (translateIso c).hom (translate_over c)
  refine ⟨⟨polyLine,i,lineChartIsOpenImmersion L b,p,
    inferInstanceAs (IsIso (translateIso c).hom),?_⟩⟩
  intro y
  change Parameter a (j L b) y (polyLine.left.presheaf.germ ⊤ y trivial
    ((translateIso c).hom.appTop (AffineSpace.coord base (0 : Fin 1))))
  rw [translate_coord]
  let n := chartCoordinateAt L b y - scalarAt (lineMap ℂ) (j L b y) c
  have hn : (j L b).stalkMap y n =
      StructureSheaf.toStalk (Polynomial ℂ) y (Polynomial.X - Polynomial.C c) := by
    simp only [n,map_sub,chartCoordinateAt_map,scalarAt_chart]
  have he : (j L b) y = a.point ↔ y = affinePoint c := by
    rw [ha]
    exact (j L b).isEmbedding.injective.eq_iff
  have hs := chartCoordinate_span L b y c
  refine ⟨n,?_,?_,?_,hn.symm⟩
  · let z : affineLine ℂ := y
    let R := (affineLine ℂ).presheaf.stalk z
    let _ : Algebra (Polynomial ℂ) R := (StructureSheaf.toStalk (Polynomial ℂ) z).hom.toAlgebra
    let _ : IsLocalization.AtPrime R z.asIdeal := StructureSheaf.IsLocalization.to_stalk _ _
    have hdom : z.asIdeal.primeCompl ≤ nonZeroDivisors (Polynomial ℂ) :=
      fun w hw => mem_nonZeroDivisors_of_ne_zero fun h => hw (h ▸ z.asIdeal.zero_mem)
    intro h
    apply (IsLocalization.injective R hdom).ne (Polynomial.X_sub_C_ne_zero c)
    exact hn.symm.trans ((congrArg ((j L b).stalkMap y) h).trans
      ((map_zero _).trans (map_zero _).symm))
  · rw [he,← Ideal.span_singleton_eq_top,show Ideal.span {n} = _ from hs]
    split
    · exact iff_of_true (Ideal.IsMaximal.ne_top inferInstance) (by assumption)
    · exact iff_of_false (fun h => h rfl) (by assumption)
  · intro e
    exact hs.trans (ite_eq_left (he.mp e))

lemma centers (a : Endpoint ℂ) : Nonempty (Center a) := by
  rcases endpoint_eq_finite_or_infinity (lineCharts ℂ) a with h|⟨c,h⟩
  · exact center_chart true 0 h
  · exact center_chart false c h

theorem descentThm : descent := descent_of_points (classes_of_centers centers)

end Point
end GeoVolumeTwo.Betti.Rational

namespace GeoVolumeTwo.Betti.Rational
open Fundamental GeoVolumeTwo.Betti.Dual

section External
open P202Specs.SingularChains P202Specs.AlexanderWhitney HomologicalComplex
open P202.CupProduct
open P202Specs.CupProduct (hPullback)
open Set Topology

abbrev capOp := P202.CapProducts.pairProductsData.{0,0} ℚ
abbrev ringOp := naturalCupRing.{0,0} ℚ P202.EilenbergZilber.equivalence
abbrev crossOp : Cross.{0} := relativeKunnethThm.1.some

lemma shift_heq (P : Pair.{0}) {i j : ℤ} (e : i = j) (x : H P i) :
    HEq (shift P e x) x := by subst j; rfl

lemma cap_one (P : Pair.{0}) (k : ℕ) (x : H P k) :
    shift P (show (k : ℤ) - (0 : ℕ) = k by omega)
      (capOp.absolute P 0 k (hOne ℚ P.space ⊗ₜ[ℚ] x)) = x := by
  obtain ⟨c,hc⟩ := Shuffles.exists_rep P k x
  have h := Shuffles.cap_rep capOp P (Nat.zero_add k) (unitCycle ℚ P.space) hc
  rw [cocycleValue_unitCycle] at h
  have eq : CapProducts.capAt ℚ P.space 0 k k (Nat.zero_add k)
      (CupProduct.oneCochain ℚ P.space) c = c := by
    apply P202.CapProducts.chains_ext ℚ
    intro b
    rw [P202.CapProducts.cap_pairing,(cup_unit ℚ P.space k b).1]
  rw [eq] at h
  exact Shuffles.rep_unique h hc

lemma product_one (T : TopCat.{0}) (p : ℕ) (a : CupProduct.H ℚ T p) :
    (ringOp.ring T).product p 0 a (hOne ℚ T) = a := by
  obtain ⟨b,rfl⟩ := classMap_surjective ℚ T p a
  change hCup ℚ T p 0 _ (classMap ℚ T 0 (unitCycle ℚ T)) = _
  rw [hCup_rep]
  apply congrArg (classMap ℚ T p)
  apply cocycleValue_injective ℚ T p
  refine (cocycleValue_cycleCup ℚ T p 0 b (unitCycle ℚ T)).trans ?_
  rw [cocycleValue_unitCycle]
  exact (cup_unit ℚ T p _).2

lemma shift_cast (P : Pair.{0}) {i j : ℤ} (e : i = j) (x : H P i) :
    shift P e x = (e ▸ x : H P j) := by subst j; rfl

lemma cap_push {P Q : Pair.{0}} (f : P ⟶ Q) {n k p : ℕ} (h : p+k=n)
    (a : Co Q p) (x : H P n) :
    Betti.push f ((n : ℤ)-p)
      (capOp.absolute P p n (hPullback ℚ f.map p a ⊗ₜ[ℚ] x)) =
      capOp.absolute Q p n (a ⊗ₜ[ℚ] Betti.push f n x) := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains ℚ ℚ Q.space).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨c,hc⟩ := Shuffles.exists_rep P n x
  rw [hPullback_homologyπ]
  apply (shift Q (show (n : ℤ)-p = k by omega)).injective
  rw [← push_shift]
  have hp := Relative.rep_push f (Shuffles.cap_rep capOp P h
    (cyclesMap ((ordinaryCochainFunctor ℚ ℚ).map f.map.op) (p : ℤ) a) hc)
  rw [cocycleValue_pullback,P202.CapProducts.cap_natural] at hp
  rw [shift_cast,shift_cast]
  exact Shuffles.rep_unique hp (Shuffles.cap_rep capOp Q h a (Relative.rep_push f hc))

abbrev prodPair (X Y : Variety) := (box (full X) (full Y)).unionPair
variable {X Y Z : Variety} {n m : ℕ}
def compare (p : Z ⟶ X) (q : Z ⟶ Y) : full Z ⟶ prodPair X Y :=
  ⟨TopCat.ofHom ⟨fun t => (Analytification.push p t,Analytification.push q t),
    (ComplexPoints.continuousMaps p).prodMk (ComplexPoints.continuousMaps q)⟩,
      fun _ h => (h trivial).elim⟩

lemma compare_bij (p : Z ⟶ X) (q : Z ⟶ Y) (hz : projective Z)
    (hy : projective Y) (hx : projective X) (sq : IsPullback p.left q.left X.hom Y.hom)
    (k : ℤ) : Function.Bijective (Betti.push (compare p q) k) := by
  obtain ⟨T,_⟩ := (modelsThm _ hz).2
  obtain ⟨U,_⟩ := (modelsThm _ hx).2
  obtain ⟨V,_⟩ := (modelsThm _ hy).2
  have : CompactSpace (Points Z) := T.compact
  have : T2Space (Points X) := U.separated
  have : T2Space (Points Y) := V.separated
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (ComplexPoints.product_bijective p q sq))
    ((ComplexPoints.continuousMaps p).prodMk (ComplexPoints.continuousMaps q))
  let i := Duality.pairIso (full Z) (prodPair X Y) e
    (fun _ => iff_of_false (fun h => h.elim (fun h => h trivial) (fun h => h trivial))
      (fun h => h trivial))
  have he : compare p q = i.hom := PairMap.ext _ _ rfl
  rw [he]
  exact ConcreteCategory.bijective_of_isIso ((relativeHomologyFunctor ℚ ℚ k).map i.hom)


lemma transport {P Q : Pair.{0}} {M : Model Z P} {N : Model Z Q}
    (f : P ⟶ Q) (hf : IsOpenEmbedding f.map) (he : ∀ t, f.map (M.incl t) = N.incl t)
    {z : H P (2*n : ℕ)} (hz : Positive M n z) :
    Positive N n (Betti.push f (2*n : ℕ) z) := by
  intro U i p hi hp V t
  dsimp only
  intro h₁ h₂
  let u := fun y : V => M.incl (Analytification.push i y.val)
  have hu : IsOpenEmbedding u :=
    M.embedding.comp ((ComplexPoints.openMaps i hi).comp
      ((N.embedding.comp (ComplexPoints.openMaps i hi)).of_comp (Subtype.val : V → Points U) h₁))
  obtain ⟨w,hw,hw'⟩ := hz U i p hi hp V t hu h₂
  refine ⟨w,?_,hw'⟩
  let l := localMap f.map hf (u t)
  have a := congrArg (Betti.push l (2*n : ℕ)) hw
  unfold valueAt at a ⊢
  refine local_congr (P := Q) _ (f.map ∘ u) (funext fun y => (he _).symm)
    h₁ (hf.comp hu) t _ (fun h => outside N (Analytification.push i t.val) ((he (Analytification.push i t.val)) ▸ h)) _ w _ ?_
  rw [Cap.push_comp,Cap.push_comp] at a
  rw [Cap.push_comp]
  exact a

lemma prod_image (p : Z ⟶ X) (q : Z ⟶ Y)
    (hx : projective X) (hy : projective Y) (hz : projective Z)
    (sq : IsPullback p.left q.left X.hom Y.hom) :
    IsOpenEmbedding (compare p q).map := by
  obtain ⟨T,_⟩ := (modelsThm _ hz).2
  obtain ⟨U,_⟩ := (modelsThm _ hx).2
  obtain ⟨V,_⟩ := (modelsThm _ hy).2
  have : CompactSpace (Points Z) := T.compact
  have : T2Space (Points X) := U.separated
  have : T2Space (Points Y) := V.separated
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (ComplexPoints.product_bijective p q sq))
    ((ComplexPoints.continuousMaps p).prodMk (ComplexPoints.continuousMaps q))
  exact e.isOpenEmbedding

lemma cap_external (P Q : Pair.{0}) (n m k p : ℕ) (h : p+k=n)
    (x : H P n) (y : H Q m) (a : Co P p) :
    shift (box P Q).unionPair (show ((n+m : ℕ) : ℤ)-p = (k+m : ℕ) by omega)
      (capOp.absolute (box P Q).unionPair p (n+m : ℕ)
        (hPullback ℚ (firstProjection P.space Q.space) p a ⊗ₜ[ℚ] cross crossOp P Q n m x y)) =
      cross crossOp P Q k m (shift P (show (n : ℤ)-p = k by omega)
        (capOp.absolute P p n (a ⊗ₜ[ℚ] x))) y := by
  have h' := cap_product capOp ringOp crossOp P Q n m (n+m) p 0 k m h (Nat.zero_add _) rfl
    x y _ HEq.rfl a (hOne ℚ Q.space)
  have unit : hPullback ℚ (secondProjection P.space Q.space) 0 (hOne ℚ Q.space) =
      hOne ℚ (productSpace P.space Q.space) := unitClass_pullback ℚ _
  rw [unit,product_one,cap_one,zero_mul,pow_zero,one_smul] at h'
  exact eq_of_heq ((shift_heq _ _ _).trans h')


variable {M : Model X (full X)} {N : Model Y (full Y)} {L : Model Z (full Z)}
lemma top_compare (p : Z ⟶ X) (q : Z ⟶ Y)
    (hx : projective X) (hy : projective Y) (hz : projective Z)
    (sx : SmoothOfRelativeDimension n X.hom) (sy : SmoothOfRelativeDimension m Y.hom)
    (sz : SmoothOfRelativeDimension (n+m) Z.hom)
    (sq : IsPullback p.left q.left X.hom Y.hom)
    (hm : ∀ t, M.incl t = t) (hn : ∀ t, N.incl t = t) (hl : ∀ t, L.incl t = t)
    (D : PD M n) (F : PD N m) (E : PD L (n+m)) :
    HEq (cross crossOp (full X) (full Y) (2*n) (2*m) D.top F.top)
      (Betti.push (compare p q) (2*(n+m) : ℕ) E.top) := by
  obtain ⟨T,G,ht,hg⟩ := productDuality p q D F (modelsThm _ hx).1 (modelsThm _ hy).1 sx sy sq
  refine (hg crossOp).trans (heq_of_eq ?_)
  apply (smoothThm _ _ T _ (modelsThm _ hz).1 sz).unique G.positive
  apply transport (compare p q) (prod_image p q hx hy hz sq) _ E.positive
  intro t
  rw [hl,ht,hm,hn]
  rfl

lemma external_dual (p : Z ⟶ X) (q : Z ⟶ Y) (D : PD M n) (F : PD N m) (E : PD L (n+m))
    (ht : HEq (cross crossOp (full X) (full Y) (2*n) (2*m) D.top F.top)
      (Betti.push (compare p q) (2*(n+m) : ℕ) E.top))
    {k d : ℕ} (h : k+d=2*n) (a : Co (full X) k) :
    HEq (Betti.push (compare p q) _ (E.dual k (hPullback ℚ (onPoints p).map k a)))
      (cross crossOp (full X) (full Y) d (2*m)
        (shift _ (by omega) (D.dual k a)) F.top) := by
  rw [E.cap capOp,D.cap capOp]
  let b := hPullback ℚ (firstProjection (full X).space (full Y).space) k a
  have hp : hPullback ℚ (onPoints p).map k a = hPullback ℚ (compare p q).map k b := by
    let g := firstProjection (full X).space (full Y).space
    have e : (onPoints p).map = (compare p q).map ≫ g := rfl
    unfold CupProduct.hPullback
    rw [e,op_comp,CategoryTheory.Functor.map_comp]
    rfl
  rw [hp,cap_push (k := d+2*m) _ (by omega)]
  let t := 2*(n+m)
  have he : HEq (capOp.absolute (prodPair X Y) k t
      (b ⊗ₜ[ℚ] Betti.push (compare p q) t E.top))
      (capOp.absolute (prodPair X Y) k (2*n+2*m : ℕ)
        (b ⊗ₜ[ℚ] cross crossOp _ _ (2*n) (2*m) D.top F.top)) := by
    exact cap_congr (prodPair X Y) k b (by dsimp [t]; omega) ht.symm
  exact he.trans ((shift_heq _ (show ((2*n+2*m : ℕ) : ℤ)-k = (d+2*m : ℕ) by omega) _).symm.trans
    (heq_of_eq (cap_external _ _ _ _ _ _ h D.top F.top a)))
where
  cap_congr (P : Pair.{0}) (k : ℕ) (a : Co P k) {i j : ℤ}
      {x : H P i} {y : H P j} (e : i = j) (h : HEq x y) :
      HEq (capOp.absolute P k i (a ⊗ₜ[ℚ] x)) (capOp.absolute P k j (a ⊗ₜ[ℚ] y)) := by
    subst j
    rw [eq_of_heq h]

lemma degree_eq (P : Pair.{0}) {i j : ℤ} (h : i = j)
    (a : Co P i) : ∃ b : Co P j, HEq b a := by subst j; exact ⟨a,HEq.rfl⟩

lemma dual_heq {i j : ℤ} (D : PD M n) (h : ((2*n : ℕ) : ℤ)-j = i)
    {a : Co (full X) i} {b : Co (full X) (((2*n : ℕ) : ℤ)-j)} (he : HEq a b) :
    HEq (D.dual i a) (D.atDegree j b) := by
  subst i
  rw [eq_of_heq he]
  exact (shift_heq _ _ _).symm

lemma pull_heq {P Q : Pair.{0}} (f : P ⟶ Q) {i j : ℤ} (h : i = j)
    {a : Co Q i} {b : Co Q j} (he : HEq a b) :
    HEq (((ordinaryCohomologyFunctor ℚ ℚ i).map f.map.op).hom a)
      (((ordinaryCohomologyFunctor ℚ ℚ j).map f.map.op).hom b) := by
  subst j
  rw [eq_of_heq he]

lemma push_heq {P Q : Pair.{0}} (f : P ⟶ Q) {i j : ℤ} (h : i = j)
    {a : H P i} {b : H P j} (he : HEq a b) :
    HEq (Betti.push f i a) (Betti.push f j b) := by subst j; rw [eq_of_heq he]

def ExternalCycle : Prop :=
  ∀ (X Y Z : Variety) [AlgebraicGeometry.IsNoetherian Z.left] (m : ℕ)
    (hx : projective X) (_hy : projective Y) (hz : projective Z),
    SmoothOfRelativeDimension m Y.hom →
    ∀ (p : Z ⟶ X) (q : Z ⟶ Y), IsPullback p.left q.left X.hom Y.hom →
    ∀ (N : Model Y (full Y)), (∀ t, N.incl t = t) →
    ∀ (F : PD N m) (r : ℤ) (x : CyclePoint X.left r),
    HEq (Betti.push (compare p q) (2*(r+m)) (raw hz (r+m)
      (closedCycle (r+m) (inverseImageClosure p.left x.val).subschemeι)))
      (cross crossOp (full X) (full Y) (2*r.toNat) (2*m)
        (Betti.push (onPoints (inclusion X x.val)) _ (orientation hx x)) F.top)

theorem projection_of_external (ext : ExternalCycle) : projection := by
  apply projection_of_generators
  intro X Y Z _ n m hx hy hz sx sy sz p q sq M L hm hl D E r x
  let w := raw hz (r+m) (closedCycle (r+m) (inverseImageClosure p.left x.val).subschemeι)
  let a := (D.atDegree (2*r)).symm (fundamentalImage hx x)
  let h := ((ordinaryCohomologyFunctor ℚ ℚ (degree n r)).map (onPoints p).map.op).hom a
  have e : degree n r = ((2*(n+m) : ℕ) : ℤ)-2*(r+m) := by unfold degree; omega
  obtain ⟨b,hb⟩ := degree_eq (full Z) e h
  refine HEq.trans (heq_of_eq (show (E.atDegree (2*(r+m))).symm w = b from ?_)) hb
  by_cases hle : r.toNat ≤ n
  · obtain ⟨N,hn,⟨F⟩⟩ := projectiveDuality hy sy
    have hr := x.property.1
    let k := 2*n-2*r.toNat
    have ek : degree n r = k := by unfold degree k; omega
    obtain ⟨a',ea⟩ := degree_eq (full X) ek a
    have hp : HEq (hPullback ℚ (onPoints p).map k a') b :=
      (pull_heq (onPoints p) ek.symm ea).trans hb.symm
    have hd := external_dual p q D F E (top_compare p q hx hy hz sx sy sz sq hm hn hl D F E)
      (d := 2*r.toNat) (by unfold k; omega) a'
    have ex : shift (full X) (show ((2*n : ℕ) : ℤ)-k = (2*r.toNat : ℕ) by unfold k; omega)
        (D.dual k a') = Betti.push (onPoints (inclusion X x.val)) _ (orientation hx x) := by
      have t : HEq (D.dual k a') (fundamentalImage hx x) :=
        (dual_heq D ek ea).trans (heq_of_eq ((D.atDegree _).apply_symm_apply _))
      exact eq_of_heq ((shift_heq _ _ _).trans
        (t.trans (shift_heq _ (show ((2*r.toNat : ℕ) : ℤ) = 2*r by omega) _)))
    rw [ex] at hd
    apply (E.atDegree (2*(r+m))).injective
    rw [LinearEquiv.apply_symm_apply]
    apply (compare_bij p q hz hy hx sq _).injective
    have eq := dual_heq (j := 2*(r+m)) E (e.symm.trans ek) hp
    exact eq_of_heq ((ext X Y Z m hx hy hz sy p q sq N hn F r x).trans
      (hd.symm.trans (push_heq (compare p q) (by unfold k; omega) eq)))
  · exact (ModuleCat.subsingleton_of_isZero
      (((P202.CohomologyPairs.negative ℚ ℚ).1 (full Z).space
        (((2*(n+m) : ℕ) : ℤ)-2*(r+m)) (by omega)).2)).elim _ _

end External
section Components
open Set TopologicalSpace CategoryTheory.Limits
open _root_.Specs.SchemeFoundations.ChowIntersectionRing (ComponentPresentation)
open private properPush_closedCycle genericPoints_openImmersion_iff stalkLength_openImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GraphCycleOnClopenBlocks
open private closedCycle_apply_at closedCycle_apply_of_not_mem from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
open private pointDim_generic residueDegree_preimmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_generic from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private dim_rank from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiRegularOpen
variable {X Y Z W : Variety} {d m : ℕ} {r : ℤ}

lemma top_closed (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsIntegral X] (x : CyclePoint X r) (he : x.val = genericPoint X) :
    closedCycle r (𝟙 X) = Finsupp.single x 1 := by
  classical
  ext y
  rw [closedCycle_apply_at r (𝟙 X) _ y.val rfl,genericPoints_eq_singleton]
  by_cases h : y.val = genericPoint X
  · have ey : y = x := Subtype.ext (h.trans he.symm)
    rw [← ey,Finsupp.single_eq_same,h,ite_eq_left (mem_singleton _)]
    let : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
    rw [Module.length_eq_one]
    rfl
  · rw [ite_eq_right (show y.val ∉ ({genericPoint X} : Set X) from h),Finsupp.single_eq_of_ne (fun e => h ((congrArg Subtype.val e).trans he))]

lemma closed_raw [AlgebraicGeometry.IsNoetherian X.left] (hx : projective X)
    (hw : projective W) (hd : IntegralDim W d)
    (i : W ⟶ X) [IsClosedImmersion i.left] (T : Model W (full W)) (ht : ∀ t, T.incl t = t)
    (z : H (full W) (2*d : ℕ)) (hz : Positive T d z) (hr : r = d) :
    HEq (raw hx r (closedCycle r i.left)) (Betti.push (onPoints i) _ z) := by
  subst r
  have := hd.1.1
  have := hd.1.2.1
  have := hd.2.1
  have : AlgebraicGeometry.IsNoetherian W.left :=
    SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType W.hom
  let x : CyclePoint W.left d := ⟨genericPoint W.left,by
    refine ⟨by omega,?_⟩
    rw [pointDim_generic,hd.2.2,Int.toNat_natCast]⟩
  have hcl := properPush_closedCycle (d : ℤ) (𝟙 W.left) i.left
  simp only [Category.id_comp,top_closed _ x rfl] at hcl
  rw [← hcl,raw_push hw hx,raw_single,one_zsmul]
  apply push_heq _ (by omega)
  refine (shift_heq _ _ _).trans ?_
  let j := inclusion W x.val
  have hj : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (reducedClosureι x.val))
  have hs : Function.Surjective j.left := by
    apply range_eq_univ.mp
    change range (reducedClosureι (genericPoint W.left)) = _
    rw [reducedClosureι,Scheme.IdealSheafData.range_subschemeι,reducedClosureIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact genericPoint_closure W.left
  have hdx := support_dim modelsThm hw x
  rw [Int.toNat_natCast] at hdx
  obtain ⟨k,hk,eq⟩ := ProperPush.equalThm _ _ j d hdx hd inferInstance hs
  have hk1 : k = 1 := by
    obtain ⟨h₁,h₂,e,hf⟩ := hk
    have : IsDominant j.left := ⟨hs.denseRange⟩
    rw [ProperPush.stalkTransport _ e.symm] at hf
    exact hf.2.symm.trans ((residueDegree_generic j.left).symm.trans
      (residueDegree_preimmersion j.left _))
  obtain ⟨U,hu⟩ := (modelsThm _ (support_projective hw x.val)).2
  have hpos := orientation_pos hw x U hu
  have hp : ProperPush.Presents j U T (onPoints j) := by
    intro t
    rw [hu,ht]
    rfl
  exact positive_index j U T hp eq hk1 z hz _ hpos (Int.toNat_natCast d)
where
  positive_index {A B : Variety} (j : A ⟶ B) (U : Model A (full A)) (T : Model B (full B))
      (hp : ProperPush.Presents j U T (onPoints j)) {k : ℕ}
      (eq : ∀ (P Q : Pair.{0}) (M : Model A P) (N : Model B Q) (F : P ⟶ Q),
        ProperPush.Presents j M N F → ∀ v w, Positive M d v → Positive N d w →
          Betti.push F (2*d : ℕ) v = (k : ℚ) • w)
      (hk : k = 1) (z : H (full B) (2*d : ℕ)) (hz : Positive T d z)
      {e : ℕ} (v : H (full A) (2*e : ℕ)) (hv : Positive U e v) (he : e = d) :
      HEq (Betti.push (onPoints j) _ v) z := by
    subst e
    have h := eq _ _ U T _ hp v z hv hz
    rw [hk,Nat.cast_one,one_smul] at h
    exact heq_of_eq h

open SchemeFoundations.SmoothDimensionStrata
open ProperPush (fibre)
lemma open_value (j : W ⟶ Y) (hj : IsOpenImmersion j.left)
    (hw : good W) (sw : SmoothOfRelativeDimension m W.hom)
    (T : Model W (full W)) (ht : ∀ t, T.incl t = t)
    (N : Model Y (full Y)) (hn : ∀ t, N.incl t = t)
    {z : H (full W) (2*m : ℕ)} {w : H (full Y) (2*m : ℕ)}
    (hz : Positive T m z) (hw' : Positive N m w) (t : Points W) :
    valueAt N m (Betti.push (onPoints j) _ z) (Analytification.push j t) =
    valueAt N m w (Analytification.push j t) := by
  let F := onPoints j
  let y := Analytification.push j t
  have hp : ProperPush.Presents j T N F := by intro s; rw [ht,hn]; rfl
  have : T2Space (full W).space := T.separated
  let c : fibre F (N.incl y) := ⟨t,by rw [hn]; rfl⟩
  let : Unique (fibre F (N.incl y)) :=
    ⟨⟨c⟩,fun x => Subtype.ext ((ComplexPoints.openMaps j hj).injective
      (x.property.trans c.property.symm))⟩
  have h := ProperPush.localDegree F _ (outside N y) (Equiv.ofUnique _ (Fin 1)) (2*m) z w
  rw [Nat.cast_one,one_smul] at h
  apply h
  intro x
  obtain ⟨B,b,q,hB,hb,⟨s,hs⟩,hq⟩ := (ComplexPoints.smoothCharts W m hw sw).2.2 t
  refine ProperPush.sheetChart hp hw hz hw' b (b ≫ j) (𝟙 B) q hb
    (by rw [Over.comp_left]; infer_instance) (by rw [Over.id_left]; infer_instance) hq hB ?_ s _ x ?_
  · intro v
    rw [← ComplexPoints.push_comp,← ComplexPoints.push_comp,Category.id_comp]
  · rw [ht,hs,Subsingleton.elim x c]

variable {I : Type}
abbrev piece (B : ComponentPresentation Y.hom I) (i : I) : Variety :=
  Over.mk (B.inclusion i ≫ Y.hom)
def part (B : ComponentPresentation Y.hom I) (i : I) : piece B i ⟶ Y :=
  Over.homMk (B.inclusion i)

lemma part_smooth (B : ComponentPresentation Y.hom I) (i : I)
    (sy : SmoothOfRelativeDimension m Y.hom) :
    SmoothOfRelativeDimension m (piece B i).hom := by
  have := B.isOpen i
  exact (Nat.zero_add m) ▸ (inferInstance :
    SmoothOfRelativeDimension (0+m) (B.inclusion i ≫ Y.hom))

lemma part_dim (B : ComponentPresentation Y.hom I) (i : I)
    (sy : SmoothOfRelativeDimension m Y.hom) : IntegralDim (piece B i) m := by
  have h := (modelsThm (piece B i) (B.projective i)).1
  have hi : AlgebraicGeometry.IsIntegral (piece B i).left := B.integral i
  have hs := part_smooth B i sy
  have : Smooth (piece B i).hom := hs.smooth
  let x := genericPoint (piece B i).left
  refine ⟨h,hi,(dim_rank h x).trans ?_⟩
  exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (rankOfRelativeDimension (piece B i).hom m x)

lemma rectangle {V U : Variety} [AlgebraicGeometry.IsNoetherian Z.left]
    (p : Z ⟶ X) (q : Z ⟶ Y) (f : V ⟶ X) (g : U ⟶ Y)
    (a : W ⟶ V) (b : W ⟶ U) (j : W ⟶ Z) [IsClosedImmersion j.left]
    (hp : j ≫ p = a ≫ f) (hq : j ≫ q = b ≫ g)
    (sq : IsPullback a.left b.left V.hom U.hom)
    (hz : projective Z) (hv : projective V) (hu : projective U)
    (hd : IntegralDim V d) (hm : IntegralDim U m)
    (M : Model V (full V)) (hM : ∀ t, M.incl t = t)
    (N : Model U (full U)) (hN : ∀ t, N.incl t = t)
    {x : H (full V) (2*d : ℕ)} {y : H (full U) (2*m : ℕ)}
    (hx : Positive M d x) (hy : Positive N m y) (hr : r = ↑(d+m : ℕ)) :
    HEq (Betti.push (compare p q) (2*r) (raw hz r (closedCycle r j.left)))
      (cross crossOp (full X) (full Y) (2*d) (2*m)
        (Betti.push (onPoints f) _ x) (Betti.push (onPoints g) _ y)) := by
  have hw : projective W := by
    obtain ⟨n,i,hi,e⟩ := hz
    exact ⟨n,j.left ≫ i,inferInstance,by rw [Category.assoc,e,Over.w]⟩
  have hw' := RegularOpen.productIntegral a b d m hd.1 hd.2.1 hd.2.2 hm.1 hm.2.1 hm.2.2 sq
  obtain ⟨T,ht⟩ := (modelsThm _ hw).2
  obtain ⟨z,hz',_⟩ := integralThm _ _ T _ hw'
  refine (push_heq (compare p q) (by omega) (closed_raw hz hw hw' j T ht z hz' hr)).trans ?_
  have e : onPoints j ≫ compare p q = compare a b ≫ boxMap (onPoints f) (onPoints g) := by
    apply PairMap.ext
    ext t
    apply Prod.ext
    · change Analytification.push p (Analytification.push j t) =
        Analytification.push f (Analytification.push a t)
      rw [← ComplexPoints.push_comp,← ComplexPoints.push_comp,hp]
    · change Analytification.push q (Analytification.push j t) =
        Analytification.push g (Analytification.push b t)
      rw [← ComplexPoints.push_comp,← ComplexPoints.push_comp,hq]
  rw [Cap.push_comp,e,← Cap.push_comp,← cross_natural]
  apply push_heq _ (by omega)
  obtain ⟨L,hl⟩ := productModelThm _ _ _ a b _ _ M N hd.1 hm.1 sq
  obtain ⟨w,hwpos,he⟩ := productThm _ _ _ a b _ _ M N L d m hd hm sq hl crossOp x y hx hy
  refine HEq.trans (heq_of_eq ((integralThm _ _ L _ hw').unique ?_ hwpos)) he.symm
  exact transport _ (prod_image a b hv hu hw sq) (by intro t; rw [ht,hl,hM,hN]; rfl) hz'

variable [Fintype I]
lemma top_parts (B : ComponentPresentation Y.hom I) (hy : projective Y)
    (sy : SmoothOfRelativeDimension m Y.hom)
    (N : Model Y (full Y)) (hn : ∀ t, N.incl t = t) (F : PD N m)
    (T : ∀ i, Model (piece B i) (full (piece B i))) (ht : ∀ i t, (T i).incl t = t)
    (w : ∀ i, H (full (piece B i)) (2*m : ℕ)) (hw : ∀ i, Positive (T i) m (w i)) :
    ∑ i, Betti.push (onPoints (part B i)) _ (w i) = F.top := by
  classical
  have ho : ∀ i, IsOpenImmersion (part B i).left := B.isOpen
  apply smooth_detection N m (modelsThm Y hy).1 sy
  intro t
  have h : underlying t ∈ ⋃ i, range (B.inclusion i) := B.cover.symm ▸ mem_univ _
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  unfold valueAt
  rw [map_sum,Finset.sum_eq_single i]
  · obtain ⟨v,rfl⟩ := (ComplexPoints.mem_range (part B i) t).mpr hi
    exact open_value _ (ho i) (part_dim B i sy).1 (part_smooth B i sy)
      _ (ht i) _ hn (hw i) F.positive v
  · intro l _ hl
    rw [Cap.push_comp]
    have hr : ∀ s, (onPoints (part B l) ≫ point _ _ (outside N t)).map s ∈
        (P202Specs.LocalOrientation.localPair (full Y).space (N.incl t)).subspace := by
      intro s
      change Analytification.push (part B l) s ≠ N.incl t
      rw [hn]
      intro e
      exact disjoint_left.mp (B.disjoint hl)
        ((ComplexPoints.mem_range (part B l) t).mp ⟨s,e⟩) hi
    unfold Betti.push
    rw [P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset ℚ ℚ _ hr]
    rfl
  · simp

lemma split_closed [AlgebraicGeometry.IsNoetherian Z.left] (j : W ⟶ Z)
    [IsClosedImmersion j.left] (b : W ⟶ Y) (B : ComponentPresentation Y.hom I)
    [∀ i, IsClosedImmersion (B.inclusion i)] (r : ℤ) :
    closedCycle r j.left = ∑ i, closedCycle r (pullback.fst b.left (B.inclusion i) ≫ j.left) := by
  classical
  have : ∀ i, IsOpenImmersion (B.inclusion i) := B.isOpen
  let k := fun i => pullback.fst b.left (B.inclusion i)
  have hr (i) : range (k i) = b.left ⁻¹' range (B.inclusion i) :=
    Scheme.Pullback.range_fst _ _
  ext x
  rw [Finsupp.finsetSum_apply]
  by_cases h : x.val ∈ range j.left
  · obtain ⟨v,hv⟩ := h
    have hc : b.left v ∈ ⋃ i, range (B.inclusion i) := by rw [B.cover]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    obtain ⟨u,hu⟩ : v ∈ range (k i) := by rw [hr]; exact hi
    subst v
    rw [Finset.sum_eq_single i]
    · rw [closedCycle_apply_at r j.left x _ hv,closedCycle_apply_at r _ x u hv,
        genericPoints_openImmersion_iff (k i),stalkLength_openImmersion (k i)]
    · intro l _ hl
      apply closedCycle_apply_of_not_mem
      rintro ⟨t,ht⟩
      have hmem : k i u ∈ range (k l) :=
        ⟨t,j.left.isClosedEmbedding.injective (ht.trans hv.symm)⟩
      rw [hr] at hmem
      exact disjoint_left.mp (B.disjoint hl) hmem hi
    · simp
  · rw [closedCycle_apply_of_not_mem _ _ _ h]
    exact (Finset.sum_eq_zero fun i _ => closedCycle_apply_of_not_mem _ _ _
      (fun ⟨v,hv⟩ => h ⟨k i v,hv⟩)).symm
lemma rectangle_part {V U : Variety} [AlgebraicGeometry.IsNoetherian Z.left]
    (p : Z ⟶ X) (q : Z ⟶ Y) (f : V ⟶ X) (g : U ⟶ Y) [IsClosedImmersion g.left]
    (a : W ⟶ V) (b : W ⟶ Y) (j : W ⟶ Z) [IsClosedImmersion j.left]
    (hp : j ≫ p = a ≫ f) (hq : j ≫ q = b)
    (sq : IsPullback a.left b.left V.hom Y.hom)
    (hz : projective Z) (hv : projective V) (hu : projective U)
    (hd : IntegralDim V d) (hm : IntegralDim U m)
    (M : Model V (full V)) (hM : ∀ t, M.incl t = t)
    (N : Model U (full U)) (hN : ∀ t, N.incl t = t)
    {x : H (full V) (2*d : ℕ)} {y : H (full U) (2*m : ℕ)}
    (hx : Positive M d x) (hy : Positive N m y) (hr : r = ↑(d+m : ℕ)) :
    HEq (Betti.push (compare p q) (2*r)
      (raw hz r (closedCycle r (pullback.fst b.left g.left ≫ j.left))))
      (cross crossOp (full X) (full Y) (2*d) (2*m)
        (Betti.push (onPoints f) _ x) (Betti.push (onPoints g) _ y)) := by
  let A : Variety := Over.mk (pullback.fst b.left g.left ≫ W.hom)
  let k : A ⟶ W := Over.homMk (pullback.fst b.left g.left)
  let l : A ⟶ U := Over.homMk (pullback.snd b.left g.left) (by
    change pullback.snd b.left g.left ≫ U.hom = pullback.fst b.left g.left ≫ W.hom
    rw [← Over.w g,← Over.w b,← Category.assoc,← Category.assoc,pullback.condition])
  have e : k ≫ b = l ≫ g := Over.OverMorphism.ext pullback.condition
  have s : IsPullback (k ≫ a).left l.left V.hom U.hom := by
    have h := (IsPullback.of_hasPullback b.left g.left).paste_horiz sq
    rw [Over.w] at h
    exact h
  have : IsClosedImmersion (k ≫ j).left :=
    inferInstanceAs (IsClosedImmersion (pullback.fst b.left g.left ≫ j.left))
  exact rectangle p q f g (k ≫ a) l (k ≫ j) (by rw [Category.assoc,hp,Category.assoc])
    (by rw [Category.assoc,hq,e]) s hz hv hu hd hm M hM N hN hx hy hr

lemma sum_heq {P : Pair.{0}} {a b : ℤ} (h : a = b) (x : I → H P a) (y : I → H P b)
    (he : ∀ i, HEq (x i) (y i)) : HEq (∑ i, x i) (∑ i, y i) := by
  subst b
  exact heq_of_eq (Finset.sum_congr rfl (fun i _ => eq_of_heq (he i)))

open private idealComap_isPullback from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange

lemma cross_sum (P Q : Pair.{0}) (n m : ℕ) (x : H P n) (y : I → H Q m) :
    cross crossOp P Q n m x (∑ i, y i) = ∑ i, cross crossOp P Q n m x (y i) := by
  simp only [cross,TensorProduct.tmul_sum,map_sum]

theorem externalCycleThm : ExternalCycle := by
  classical
  intro X Y Z _ m hx hy hz sy p q sq N hn F r x
  have : Smooth Y.hom := sy.smooth
  obtain ⟨J,hJ,⟨B⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents Y.hom hy
  let _ := Fintype.ofFinite J
  have hc : ∀ i, IsClosedImmersion (B.inclusion i) := B.isClosed
  choose T ht using fun i => (modelsThm (piece B i) (B.projective i)).2
  choose w hw using fun i => (integralThm _ _ (T i) _ (part_dim B i sy)).exists
  let K := reducedClosureIdeal x.val
  let W : Variety := Over.mk ((K.comap p.left).subschemeι ≫ Z.hom)
  let j : W ⟶ Z := Over.homMk (K.comap p.left).subschemeι
  have hj : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (K.comap p.left).subschemeι)
  let f := inclusion X x.val
  let a : W ⟶ support X x.val := Over.homMk
    ((K.comap p.left).subschemeMap K p.left (K.le_map_comap p.left)) (by
      change _ ≫ (K.subschemeι ≫ X.hom) = (K.comap p.left).subschemeι ≫ Z.hom
      rw [← Category.assoc,← (idealComap_isPullback K p.left).w,Category.assoc,Over.w])
  have s : IsPullback j.left a.left p.left f.left := idealComap_isPullback K p.left
  have s' : IsPullback a.left (j ≫ q).left (support X x.val).hom Y.hom :=
    (s.paste_horiz sq.flip).flip
  obtain ⟨M,hM⟩ := (modelsThm _ (support_projective hx x.val)).2
  have h := split_closed j (j ≫ q) B (r+m)
  change closedCycle (r+m) (inverseImageClosure p.left x.val).subschemeι = _ at h
  rw [h,map_sum,map_sum,← top_parts B hy sy N hn F T ht w hw,cross_sum]
  have := x.property.1
  apply sum_heq (by omega)
  intro i
  have : IsClosedImmersion (part B i).left := B.isClosed i
  exact rectangle_part p q f (part B i) a (j ≫ q) j (Over.OverMorphism.ext s.w) rfl s'
    hz (support_projective hx x.val) (B.projective i) (support_dim modelsThm hx x)
    (part_dim B i sy) M hM (T i) (ht i) (orientation_pos hx x M hM) (hw i) (by omega)

theorem projectionThm : projection := projection_of_external externalCycleThm

end Components
end GeoVolumeTwo.Betti.Rational
