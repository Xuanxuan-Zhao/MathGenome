import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GraphPullbackAndChowProjection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowProjectionForFlatProperMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DiagonalCriteria
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationTorAlgebra
import Mathlib.RingTheory.Flat.CategoryTheory
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatChowComponentCoordinates
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GraphCycleOnClopenBlocks

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum BigOperators

universe u

namespace SchemeFoundations.GraphPullbackAndChowProjection

open ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing
open Specs.SchemeFoundations.FlatPullbackOfChowProducts
open Specs.SchemeFoundations.GraphPullbackAndChowProjection
open Specs.SchemeFoundations.ChowProjectionForFlatProperMaps (dimensionProduct)
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.ProperPushforwardOnChow (LiftsProperPush)

noncomputable section

set_option linter.style.haveILetI false

open private cycleClass_cast
  cycleProduct_cast cyclesMeetProperly_cast flat_preimage_dimension_bound closedCycle_cast flatPull_cast
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{u}}
variable {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}

omit [IsAlgClosed k] in
private theorem properChowExists (A : ChowVariety p) (B : ChowVariety q) (f : X ⟶ Y)
    [IsProper f] : Nonempty (ProperChow A B f) := by
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q B.projective
  have h (r : ℤ) : ∃ P : A.chow r →+ B.chow r,
      letI := A.noetherian
      letI := B.noetherian
      LiftsProperPush f r P := by
    obtain ⟨P, hP, _⟩ := ProperPushforwardOnChow.chowPushExists q f r
    exact ⟨P, hP⟩
  choose P hP using h
  exact ⟨⟨P, hP⟩⟩

private theorem flatChowExists (A : ChowVariety p) (B : ChowVariety q)
    (f : X ⟶ Y) [Flat f] (hf : f ≫ q = p) : Nonempty (FlatChow A B f) := by
  letI := A.integral
  letI := B.integral
  letI := A.noetherian
  letI := B.noetherian
  letI := A.smooth
  letI := B.smooth
  obtain ⟨e, hd, he, F, hF, _, _⟩ := FlatPullbackOfChowProducts.gradedRingPullback
    p q A.projective B.projective f hf A.dim B.dim A.dimension B.dimension
    A.ring B.ring A.isIntersectionRing B.isIntersectionRing
  exact ⟨⟨e, hd, he, F, hF⟩⟩

theorem productChowExists : productChowExistsType.{u} := by
  intro k _ _ X Y p q A B
  letI := A.integral
  letI := B.integral
  letI := A.smooth
  letI := B.smooth
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p A.projective
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q B.projective
  have hp₁ : ClassicallyProjective (pullback.fst p q) :=
    ProjectiveMorphismCalculus.classicallyProjective_baseChange (IsPullback.of_hasPullback p q).flip
      B.projective
  have hprojective : ClassicallyProjective (productMap p q) :=
    ProjectiveMorphismCalculus.classicallyProjective_comp (pullback.fst p q) p hp₁ A.projective
  have hsmooth : Smooth (productMap p q) := inferInstanceAs (Smooth (pullback.fst p q ≫ p))
  obtain ⟨hi, hn⟩ :=
    ProperIntersectionTorCycle.integralProductDimension p q A.dim B.dim A.dimension B.dimension
  letI := hi
  letI := hsmooth
  obtain ⟨hnoeth, R, hR⟩ := ChowIntersectionRing.intersectionRing (productMap p q)
    hprojective (A.dim + B.dim) hn
  let D : ChowVariety (productMap p q) :=
    ⟨hi, hnoeth, hsmooth, hprojective, A.dim + B.dim, hn, R, hR⟩
  obtain ⟨PX⟩ := properChowExists D A (pullback.fst p q)
  obtain ⟨PY⟩ := properChowExists D B (pullback.snd p q)
  obtain ⟨FX⟩ := flatChowExists D A (pullback.fst p q) rfl
  obtain ⟨FY⟩ := flatChowExists D B (pullback.snd p q) (pullback.condition (f := p) (g := q)).symm
  exact ⟨⟨D, rfl, inferInstance, inferInstance, inferInstance, inferInstance, PX, PY, FX, FY⟩⟩

noncomputable def graphPullback : graphPullbackType.{u} :=
  graphPullbackValue

omit [IsAlgClosed k] in
private theorem graph_fst (f : X ⟶ Y) (hf : f ≫ q = p) :
    graph f hf ≫ pullback.fst p q = 𝟙 X := by simp [graph]

omit [IsAlgClosed k] in
private theorem graph_snd (f : X ⟶ Y) (hf : f ≫ q = p) :
    graph f hf ≫ pullback.snd p q = f := by simp [graph]

omit [IsAlgClosed k] in
private theorem isClosedImmersion_graph (B : ChowVariety q) (f : X ⟶ Y) (hf : f ≫ q = p) :
    IsClosedImmersion (graph f hf) := by
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q B.projective
  exact DiagonalCriteria.graph_isClosedImmersion q p f hf.symm inferInstance

section Grading

variable {W : Scheme.{u}} [IsNoetherian W] {n : ℕ}
variable (R : DirectSum.GCommRing (GradedChow W n))

private def chowOf {r : ℤ} (a : Chow W r) : ⨁ j : ℤ, GradedChow W n j :=
  DirectSum.of (GradedChow W n) ((n : ℤ) - r) (cast (congrArg (Chow W) (by omega)) a)

private theorem chowOf_injective (r : ℤ) :
    Function.Injective (chowOf (W := W) (n := n) (r := r)) := by
  intro a b hab
  exact (cast_inj _).mp (DirectSum.of_injective _ hab)

private theorem of_cast {i j : ℤ} (h : i = j) (a : GradedChow W n i) :
    DirectSum.of (GradedChow W n) j (cast (congrArg (GradedChow W n) h) a) =
      DirectSum.of (GradedChow W n) i a := by
  subst j
  rfl

private theorem chowOf_mul {r j : ℤ} (a : Chow W r) (b : GradedChow W n j) :
    letI := R
    chowOf (n := n) (dimensionProduct R a b) =
      chowOf a * DirectSum.of (GradedChow W n) j b := by
  letI := R
  unfold chowOf dimensionProduct
  rw [DirectSum.of_mul_of]
  simp only [cast_cast]
  exact of_cast (by omega) _

private theorem chowOf_graded (j : ℤ) (b : GradedChow W n j) :
    chowOf (n := n) b = DirectSum.of (GradedChow W n) j b := by
  unfold chowOf
  exact of_cast (by omega) _

private theorem dimensionProduct_add_left {r j : ℤ}
    (a a' : Chow W r) (b : GradedChow W n j) :
    dimensionProduct R (a + a') b = dimensionProduct R a b + dimensionProduct R a' b := by
  change (AddEquiv.cast (by omega) : Chow W _ ≃+ Chow W _)
    (R.mul ((AddEquiv.cast (by omega) : Chow W _ ≃+ Chow W _) (a + a')) b) = _
  rw [map_add, R.add_mul, map_add]
  rfl

private theorem dimensionProduct_zero_left {r j : ℤ} (b : GradedChow W n j) :
    dimensionProduct R (0 : Chow W r) b = 0 := by
  have h := dimensionProduct_add_left R (0 : Chow W r) 0 b
  rw [zero_add] at h
  exact (add_eq_left.mp h.symm)

private theorem dimensionProduct_sum_left {ι : Type*} (t : Finset ι) {r j : ℤ}
    (a : ι → Chow W r) (b : GradedChow W n j) :
    dimensionProduct R (∑ i ∈ t, a i) b = ∑ i ∈ t, dimensionProduct R (a i) b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [dimensionProduct_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dimensionProduct_add_left, ih]

private theorem chowOf_cast {r s : ℤ} (h : r = s) (a : Chow W r) :
    chowOf (n := n) (cast (congrArg (Chow W) h) a) = chowOf (n := n) a := by
  subst s
  rfl

private theorem dimensionProduct_comm {i j : ℤ} (a : GradedChow W n i)
    (b : GradedChow W n j) :
    cast (congrArg (Chow W) (show (n : ℤ) - j - i = (n : ℤ) - i - j by omega))
      (dimensionProduct R b a) = dimensionProduct R a b := by
  letI := R
  refine (chowOf_injective (W := W) (n := n) _) ((chowOf_cast (n := n) (by omega) _).trans ?_)
  rw [chowOf_mul R, chowOf_mul R, chowOf_graded j b, chowOf_graded i a, mul_comm]

private theorem dimensionProduct_right_comm {r i j : ℤ} (a : Chow W r)
    (b : GradedChow W n i) (c : GradedChow W n j) :
    cast (congrArg (Chow W) (show r - j - i = r - i - j by omega))
      (dimensionProduct R (dimensionProduct R a c) b) =
        dimensionProduct R (dimensionProduct R a b) c := by
  letI := R
  refine (chowOf_injective (W := W) (n := n) _) ((chowOf_cast (n := n) (by omega) _).trans ?_)
  rw [chowOf_mul R, chowOf_mul R, chowOf_mul R, chowOf_mul R, mul_right_comm]

private theorem dimensionProduct_eq_cycleProduct
    (h : ∀ i j : ℤ, IsChowProduct n (i := i) (j := j) R.mul)
    {r j : ℤ} (a : Cycles W r) (b : Cycles W ((n : ℤ) - j))
    (hab : Specs.SchemeFoundations.ProperIntersectionTorCycle.CyclesMeetProperly n a b) :
    dimensionProduct R (cycleClass _ a) (cycleClass _ b) =
      cycleClass _ (cast (congrArg (Cycles W)
        (show r + ((n : ℤ) - j) - n = r - j by omega))
          (Specs.SchemeFoundations.ProperIntersectionTorCycle.cycleProduct n a b)) := by
  unfold dimensionProduct
  let e : r = (n : ℤ) - ((n : ℤ) - r) := by omega
  have hab' : Specs.SchemeFoundations.ProperIntersectionTorCycle.CyclesMeetProperly n
      (cast (congrArg (Cycles W) e) a) b :=
    cyclesMeetProperly_cast n e rfl a b hab
  rw [cycleClass_cast e, h _ _ _ _ hab',
    cycleClass_cast (show (n : ℤ) - ((n : ℤ) - r + j) = r - j by omega)]
  unfold gradedCycleProduct
  have he := cycleProduct_cast n e (rfl : (n : ℤ) - j = (n : ℤ) - j) a b
  simp only [cast_eq] at he
  rw [he, cast_cast, cast_cast]

private def dimensionProductHom {r j : ℤ} (a : Chow W r) :
    GradedChow W n j →+ Chow W (r - j) :=
  let a' : GradedChow W n ((n : ℤ) - r) := cast (congrArg (Chow W) (by omega)) a
  (AddEquiv.cast (M := Chow W) (by omega :
      (n : ℤ) - ((n : ℤ) - r + j) = r - j)).toAddMonoidHom.comp
    { toFun := R.mul a'
      map_zero' := R.mul_zero a'
      map_add' := R.mul_add a' }

end Grading

omit [IsAlgClosed k] in
private theorem properChow_apply_cycleClass
    {A : ChowVariety p} {B : ChowVariety q} {f : X ⟶ Y} [IsProper f]
    (P : ProperChow A B f) (r : ℤ) (c : Cycles X r) :
    letI := A.noetherian
    letI := B.noetherian
    P.push r (cycleClass _ c) = cycleClass _ (properPush f r c) := by
  exact DFunLike.congr_fun (P.lifts r) c

omit [IsAlgClosed k] in
private theorem properChow_comp_apply
    {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    [IsProper f] [IsProper g] [IsProper h] (he : f ≫ g = h)
    (F : ProperChow A B f) (G : ProperChow B C g) (H : ProperChow A C h)
    (r : ℤ) (a : A.chow r) :
    G.push r (F.push r a) = H.push r a := by
  subst h
  letI := A.noetherian
  letI := C.noetherian
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective s C.projective
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  change G.push r (F.push r (cycleClass _ c)) = H.push r (cycleClass _ c)
  rw [properChow_apply_cycleClass, properChow_apply_cycleClass, properChow_apply_cycleClass,
    ProperPushforwardOnChow.properPushComp s f g r]
  rfl

open Specs.SchemeFoundations.SpecializationCycleTransport (closedCyclePoint pushClosedCycle)
open private closedPointDim from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SpecializationCycleTransport
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open Specs.SchemeFoundations.ProperIntersectionTorCycle (cycleProduct CyclesMeetProperly)
open private properPush_eq_pushClosedCycle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowMovingLemma
open private moveAgainstCycle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts

private theorem cycle_lift_of_support {U W : Scheme.{u}} (i : U ⟶ W) [IsClosedImmersion i]
    {r : ℤ} {c : Cycles W r} (hc : cycleSupport c ⊆ Set.range i) :
    ∃ a : Cycles U r, properPush i r a = c := by
  classical
  rw [properPush_eq_pushClosedCycle]
  change c ∈ Set.range (Finsupp.mapDomain (closedCyclePoint i r))
  apply (Finsupp.mem_range_mapDomain_iff (f := closedCyclePoint i r)
    (closedCyclePoint i r).injective c).mpr
  intro x hx
  apply Finsupp.notMem_support_iff.mp
  intro hs
  obtain ⟨y, hy⟩ := hc (Set.mem_iUnion₂.mpr
    ⟨x, hs, subset_closure (Set.mem_singleton x.1)⟩)
  have hd : HasDimension (pointDim y) r := by
    rw [← closedPointDim i y, hy]
    exact x.2
  exact hx ⟨⟨y, hd⟩, Subtype.ext hy⟩

omit [IsAlgClosed k] in
private theorem properPush_comp_apply {U V W : Scheme.{u}}
    (t : W ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t]
    (f : U ⟶ V) (g : V ⟶ W) [IsProper f] [IsProper g]
    (r : ℤ) (a : Cycles U r) :
    properPush g r (properPush f r a) = properPush (f ≫ g) r a :=
  (DFunLike.congr_fun (ProperPushforwardOnChow.properPushComp t f g r) a).symm

private theorem cycleSupport_cast {W : Scheme.{u}} {r s : ℤ} (h : r = s) (c : Cycles W r) :
    cycleSupport (cast (congrArg (Cycles W) h) c) = cycleSupport c := by
  subst s
  rfl


private theorem properPush_congr {V W : Scheme.{u}} {f g : V ⟶ W}
    [IsProper f] [IsProper g] (h : f = g) (r : ℤ) :
    properPush f r = properPush g r := by
  subst g
  rfl

/-- On a cycle supported on the graph, pushing along either way to the target agrees. -/
private theorem graphPush_agreement_on_supported_classes
    {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B)
    (f : X ⟶ Y) (hf : f ≫ q = p) [IsProper f] (P : ProperChow A B f)
    (r j : ℤ) (c : Cycles (pullback p q) r) (b : D.product.graded j)
    (hc : cycleSupport c ⊆ Set.range (graph f hf)) :
    letI := D.product.noetherian
    letI := D.fstProper
    letI := D.sndProper
    P.push (r - j) (D.fstPush.push (r - j)
      (dimensionProduct D.product.ring (cycleClass _ c) b)) =
    D.sndPush.push (r - j) (dimensionProduct D.product.ring (cycleClass _ c) b) := by
  letI := D.product.noetherian
  letI := D.product.integral
  letI := D.product.smooth
  letI := D.fstProper
  letI := D.sndProper
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p A.projective
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q B.projective
  letI := isClosedImmersion_graph B f hf
  obtain ⟨b', hb'⟩ := QuotientAddGroup.mk'_surjective
    (RationalEquivalence (pullback p q) ((D.product.dim : ℤ) - j)) b
  change cycleClass _ b' = b at hb'
  obtain ⟨b'', hb'', hbc⟩ := moveAgainstCycle (productMap p q) D.product.projective
    D.product.dim D.product.dimension b' c
  have hcb : CyclesMeetProperly D.product.dim c b'' := by
    intro a ha b hb
    simpa [Set.inter_comm, Int.add_comm r] using hbc b hb a ha
  let e : r + ((D.product.dim : ℤ) - j) - D.product.dim = r - j := by omega
  let cb := cast (congrArg (Cycles (pullback p q)) e) (cycleProduct D.product.dim c b'')
  have hs : cycleSupport cb ⊆ Set.range (graph f hf) := by
    dsimp [cb]
    rw [cycleSupport_cast e]
    exact (AssociativityOfProperIntersections.cycleSupport_cycleProduct_subset
      D.product.dim c b'').trans (Set.inter_subset_left.trans hc)
  obtain ⟨a, ha⟩ := cycle_lift_of_support (graph f hf) hs
  have hclass : dimensionProduct D.product.ring (cycleClass _ c) b = cycleClass _ cb := by
    rw [← hb', ← hb'']
    exact dimensionProduct_eq_cycleProduct D.product.ring D.product.isIntersectionRing.1 c b'' hcb
  rw [hclass, properChow_apply_cycleClass, properChow_apply_cycleClass,
    properChow_apply_cycleClass, ← ha]
  rw [properPush_comp_apply p (graph f hf) (pullback.fst p q),
    properPush_congr (graph_fst f hf), ProperPushforwardOnChow.properPushId,
    AddMonoidHom.id_apply, properPush_comp_apply q (graph f hf) (pullback.snd p q),
    properPush_congr (graph_snd f hf)]


open scoped TensorProduct
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (Tor torRightEquiv)
open P103.Ch12.TorBaseChange (extendedResolution extendedResolution_projective firstTensorIso)
open P103.Specs.Ch12.TorBaseChange (coefficientComplex)
open P103.Ch11.ExtTorDefinitions (resolutionFamily)
open private categoricalHomologyEquiv from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport

set_option backward.isDefEq.respectTransparency false in
/-- Extend a projective resolution first to the ambient ring and then to the
closed subscheme's ring. Flatness of the composite gives exactness in positive degrees. -/
private theorem tor_subsingleton_of_flat_composite {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hf : f.Flat) (hgf : (g.comp f).Flat)
    (M : ModuleCat.{u} R) (i : ℕ) (hi : 0 < i) :
    letI : Algebra R S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    Subsingleton (Tor (ModuleCat.of S T) (ModuleCat.of S (S ⊗[R] M)) i) := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra R T := (g.comp f).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : Module.Flat R S := hf
  letI : Module.Flat R T := hgf
  let P := resolutionFamily R M
  let Q := extendedResolution (S := S) P.val
  let K := coefficientComplex (S := S) P.val.complex T
  let e₁ := torRightEquiv (ModuleCat.of S T) (ModuleCat.of S (S ⊗[R] M)) Q
    (extendedResolution_projective P.val P.property) i
  let e₂ := categoricalHomologyEquiv
    (coefficientComplex (R := S) (S := S) Q.complex T) i
  let e₃ := ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (firstTensorIso (S := S) P.val.complex T)).toLinearEquiv
  have he : K.ExactAt i := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    apply (HomologicalComplex.exactAt_iff' (K := K) (i := n + 2) (j := n + 1) (k := n)
      (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)).mpr
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact Module.Flat.lTensor_exact T (LinearMap.exact_iff.mpr (P.val.exact_succ n).symm)
  have hs : Subsingleton (K.homology i) :=
    ModuleCat.subsingleton_of_isZero he.isZero_homology
  exact ⟨fun x y => (e₁.trans (e₂.symm.trans e₃)).injective (hs.elim _ _)⟩


open Specs.SchemeFoundations.ProperIntersectionTorCycle
  (IntersectionSupport intersectionι stalkTor)
open CartierRestrictionStalkSpecs (chartIdealStalk)
open CartierRestrictionStalks (closedSubschemeStalkEquiv)
open private chartIdealStalk_comap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality
open private torCongr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationTorAlgebra
open private dim_range_closed from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFiberCycleProducts

/-- The pulled-back defining ideal gives scalar extension on the two stalks. -/
private theorem comapClosedModuleStalkEquiv {W T : Scheme.{u}} (π : W ⟶ T)
    (I : T.IdealSheafData) (x : W) :
    letI : Algebra (T.presheaf.stalk (π x)) (W.presheaf.stalk x) := (π.stalkMap x).hom.toAlgebra
    Nonempty (ModuleStalk (closedModule (I.comap π).subschemeι) x ≃ₗ[W.presheaf.stalk x]
      W.presheaf.stalk x ⊗[T.presheaf.stalk (π x)]
        ModuleStalk (closedModule I.subschemeι) (π x)) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (π x))
  obtain ⟨V, hV, hx, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ π ⁻¹ᵁ U from hy)
  let Ua : T.affineOpens := ⟨U, hU⟩
  let Va : W.affineOpens := ⟨V, hV⟩
  let y : Ua.1 := ⟨π x, hy⟩
  let x' : Va.1 := ⟨x, hx⟩
  let R := T.presheaf.stalk (π x)
  let S := W.presheaf.stalk x
  letI : Algebra R S := (π.stalkMap x).hom.toAlgebra
  let I' := chartIdealStalk I Ua y
  have he : ModuleStalk (closedModule (I.comap π).subschemeι) x ≃ₗ[S]
      S ⧸ I'.map (algebraMap R S) := by
    have hI : chartIdealStalk (I.comap π) Va x' = I'.map (algebraMap R S) :=
      chartIdealStalk_comap I π Ua Va hVU x'
    rw [← hI]
    exact closedSubschemeStalkEquiv (I.comap π) Va x'
  exact ⟨he.trans ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I').toLinearEquiv.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (closedSubschemeStalkEquiv I Ua y).symm))⟩

private theorem closedModule_tor_independent
    {U W T : Scheme.{u}} (i : U ⟶ W) [IsClosedImmersion i]
    (π : W ⟶ T) [Flat π] [Flat (i ≫ π)] (I : T.IdealSheafData)
    {x : W} (hx : x ∈ Set.range i) (j : ℕ) (hj : 0 < j) :
    Subsingleton (stalkTor (closedModule i) (closedModule (I.comap π).subschemeι) x j) := by
  obtain ⟨z, rfl⟩ := hx
  let R := T.presheaf.stalk (π (i z))
  let S := W.presheaf.stalk (i z)
  let T' := U.presheaf.stalk z
  let f : R →+* S := (π.stalkMap (i z)).hom
  let g : S →+* T' := (i.stalkMap z).hom
  letI : Algebra R S := f.toAlgebra
  letI : Algebra S T' := g.toAlgebra
  have hgf : (g.comp f).Flat := by
    change ((π.stalkMap (i z) ≫ i.stalkMap z).hom).Flat
    rw [← Scheme.Hom.stalkMap_comp]
    exact Flat.stalkMap (i ≫ π) z
  obtain ⟨e₁⟩ := ProperIntersectionTorCycle.closedModuleStalkEquiv i z
  obtain ⟨e₂⟩ := comapClosedModuleStalkEquiv π I (i z)
  let M := ModuleCat.of R (ModuleStalk (closedModule I.subschemeι) (π (i z)))
  let e := torCongr e₁.toModuleIso e₂.toModuleIso j
  have h := tor_subsingleton_of_flat_composite f g (Flat.stalkMap π _) hgf M j hj
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

private def closedIntersectionIso {U W T : Scheme.{u}} (i : U ⟶ W)
    (π : W ⟶ T) (I : T.IdealSheafData) :
    pullback i (I.comap π).subschemeι ≅ (I.comap (i ≫ π)).subscheme :=
  asIso (pullback.map _ _ _ _ (𝟙 _) (I.comapIso π).hom (𝟙 _) (by simp) (by simp)) ≪≫
    pullbackRightPullbackFstIso π I.subschemeι i ≪≫ (I.comapIso (i ≫ π)).symm

private theorem closedIntersectionIso_hom_ι {U W T : Scheme.{u}} (i : U ⟶ W)
    (π : W ⟶ T) (I : T.IdealSheafData) :
    (closedIntersectionIso i π I).hom ≫ ((I.comap (i ≫ π)).subschemeι ≫ i) =
      intersectionι i (I.comap π).subschemeι := by
  simp [closedIntersectionIso, intersectionι]

private theorem flatCyclePull_single {W T : Scheme.{u}} [IsNoetherian W]
    (π : W ⟶ T) [Flat π] {nw nt e : ℕ} (hd : nt + e = nw)
    (he : PureRelativeDimension π e) (j : ℤ) (y : CyclePoint T ((nt : ℤ) - j)) :
    gradedCyclePull π hd he j (Finsupp.single y 1) =
      closedCycle ((nw : ℤ) - j) (inverseImageClosure π y.1).subschemeι := by
  unfold gradedCyclePull
  rw [ChowCycleGroups.flatPullSingle, closedCycle_cast _
    (show (nt : ℤ) - j + e = (nw : ℤ) - j by omega)]

/-- A closed immersion intersects the flat inverse image with its full
scheme-theoretic multiplicities when the composite map is flat. -/
private theorem closedCycle_product_of_flat_composite {U W T : Scheme.{u}}
    {pU : U ⟶ Spec (.of k)} {pW : W ⟶ Spec (.of k)} {pT : T ⟶ Spec (.of k)}
    (A : ChowVariety pU) (B : ChowVariety pW) (C : ChowVariety pT)
    (i : U ⟶ W) [IsClosedImmersion i] (π : W ⟶ T) [IsProper π] [Flat π] [Flat (i ≫ π)]
    (F : FlatChow B C π) (H : FlatChow A C (i ≫ π))
    (j : ℤ) (y : CyclePoint T ((C.dim : ℤ) - j)) :
    letI := B.noetherian
    letI := A.noetherian
    let a := closedCycle (A.dim : ℤ) i
    let b := closedCycle ((B.dim : ℤ) - j) (inverseImageClosure π y.1).subschemeι
    CyclesMeetProperly B.dim a b ∧
      dimensionProduct B.ring (cycleClass _ a) (cycleClass _ b) =
        cycleClass _ (properPush i ((A.dim : ℤ) - j)
          (closedCycle ((A.dim : ℤ) - j) (inverseImageClosure (i ≫ π) y.1).subschemeι)) := by
  letI := A.noetherian
  letI := B.noetherian
  letI := B.integral
  letI := B.smooth
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective pW B.projective
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective pT C.projective
  let I := reducedClosureIdeal y.1
  let V := (I.comap π).subschemeι
  let E := (I.comap (i ≫ π)).subschemeι
  let d := (A.dim : ℤ) + ((B.dim : ℤ) - j) - B.dim
  have hd : d = (A.dim : ℤ) - j := by dsimp [d]; omega
  have hY : topologicalKrullDim (closure ({y.1} : Set T)) ≤ dimBound ((C.dim : ℤ) - j) := by
    rw [← pointDim, y.2.2, dimBound, ite_eq_left y.2.1]
  have hdim (L : Scheme.{u}) (l : L ⟶ T) [Flat l] [IsProper l] {e : ℕ}
      (he : PureRelativeDimension l e) :
      topologicalKrullDim ↥(Set.range (I.comap l).subschemeι) ≤
        dimBound ((C.dim : ℤ) - j + e) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    exact flat_preimage_dimension_bound pT l e he _ isClosed_closure hY
  have hV : topologicalKrullDim ↥(Set.range V) ≤ dimBound ((B.dim : ℤ) - j) := by
    have he : (C.dim : ℤ) - j + F.relDim = (B.dim : ℤ) - j := by
      have := F.dim_eq
      omega
    simpa only [he] using hdim W π F.pure
  have hE : topologicalKrullDim ↥(Set.range E) ≤ dimBound ((A.dim : ℤ) - j) := by
    have he : (C.dim : ℤ) - j + H.relDim = (A.dim : ℤ) - j := by
      have := H.dim_eq
      omega
    simpa only [he] using hdim U (i ≫ π) H.pure
  have hI : topologicalKrullDim ↥(Set.range i) ≤ dimBound (A.dim : ℤ) := by
    rw [dim_range_closed, A.dimension, dimBound, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
  have hInt : topologicalKrullDim (IntersectionSupport i V) ≤ dimBound d := by
    let e := closedIntersectionIso i π I
    have he : e.hom ≫ E ≫ i = intersectionι i V := closedIntersectionIso_hom_ι i π I
    rw [IntersectionSupport, ← Scheme.Pullback.range_fst_comp i V]
    change topologicalKrullDim ↥(Set.range (intersectionι i V)) ≤ _
    rw [← he, dim_range_closed, hd, (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq _,
      ← dim_range_closed E]
    exact hE
  have hF := ChowCycleGroups.closedModuleCoherent i
  have hG := ChowCycleGroups.closedModuleCoherent V
  have hsF := ChowCycleGroups.closedModuleSupport i
  have hsG := ChowCycleGroups.closedModuleSupport V
  choose Q hQ using fun t => ProperIntersectionTorCycle.coherentTor
    (closedModule i) (closedModule V) t hF hG
  have hab := (ProperIntersectionTorCycle.coherentProduct pW B.dim B.dimension
    (closedModule i) (closedModule V) (A.dim : ℤ) ((B.dim : ℤ) - j)
    hF hG (by rwa [hsF]) (by rwa [hsG]) (by rwa [hsF, hsG])
    Q (fun t => (hQ t).1)).1
  refine ⟨hab, ?_⟩
  change dimensionProduct B.ring (cycleClass _ (closedCycle (A.dim : ℤ) i))
    (cycleClass _ (closedCycle ((B.dim : ℤ) - j) V)) =
      cycleClass _ (properPush i ((A.dim : ℤ) - j) (closedCycle ((A.dim : ℤ) - j) E))
  rw [dimensionProduct_eq_cycleProduct B.ring B.isIntersectionRing.1
    (closedCycle (A.dim : ℤ) i) (closedCycle ((B.dim : ℤ) - j) V) hab]
  congr 1
  have hprod := SpecializationCycleTransport.closedProduct_eq_intersection pW B.dim B.dimension
    (A.dim : ℤ) ((B.dim : ℤ) - j) i V hI hV hInt
  rw [hprod, ProperIntersectionTorCycle.torIndependent d i V]
  · rw [closedCycle_cast _ hd, properPush_eq_pushClosedCycle,
      SpecializationCycleTransport.closedCycle_comp _ E i hE]
    exact SpecializationCycleTransport.closedCycle_iso _ _ _ (closedIntersectionIso i π I)
      (closedIntersectionIso_hom_ι i π I)
  · intro x hx t ht
    obtain ⟨z, _, rfl⟩ := hx
    exact closedModule_tor_independent i π I z.2.1 t ht


private theorem closedClass_product_of_flat_composite {U W T : Scheme.{u}}
    {pU : U ⟶ Spec (.of k)} {pW : W ⟶ Spec (.of k)} {pT : T ⟶ Spec (.of k)}
    (A : ChowVariety pU) (B : ChowVariety pW) (C : ChowVariety pT)
    (i : U ⟶ W) [IsClosedImmersion i] (π : W ⟶ T) [IsProper π] [Flat π] [Flat (i ≫ π)]
    (F : FlatChow B C π) (H : FlatChow A C (i ≫ π)) (J : ProperChow A B i)
    (j : ℤ) (a : C.graded j) :
    letI := B.noetherian
    dimensionProduct B.ring (cycleClass _ (closedCycle (A.dim : ℤ) i)) (F.pull j a) =
      J.push _ (H.pull j a) := by
  letI := A.noetherian
  letI := B.noetherian
  letI := C.noetherian
  let d := (C.dim : ℤ) - j
  let L := (dimensionProductHom B.ring (cycleClass _ (closedCycle (A.dim : ℤ) i))).comp
      ((F.pull j).comp (cycleClass d))
  let R := (J.push ((A.dim : ℤ) - j)).comp ((H.pull j).comp (cycleClass d))
  have h : L = R := by
    apply Finsupp.addHom_ext
    intro y m
    let c := Finsupp.single y (1 : ℤ)
    have he : L c = R c := by
      change dimensionProduct B.ring (cycleClass _ (closedCycle (A.dim : ℤ) i))
        (F.pull j (cycleClass _ (Finsupp.single y 1))) =
          J.push _ (H.pull j (cycleClass _ (Finsupp.single y 1)))
      rw [F.lifts, H.lifts, flatCyclePull_single, flatCyclePull_single, properChow_apply_cycleClass]
      exact (closedCycle_product_of_flat_composite A B C i π F H j y).2
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, he]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence T d) a
  exact DFunLike.congr_fun h c

omit [IsAlgClosed k] in
private theorem flatChow_congr {A : ChowVariety p} {B : ChowVariety q}
    {f g : X ⟶ Y} [Flat f] [Flat g] (h : f = g) (F : FlatChow A B f) :
    ∃ G : FlatChow A B g, G.pull = F.pull := by
  subst g
  exact ⟨F, rfl⟩

omit [IsAlgClosed k] in
private theorem flatChow_id_apply (A : ChowVariety p) (F : FlatChow A A (𝟙 X))
    (j : ℤ) (a : A.graded j) : F.pull j a = a := by
  letI := A.noetherian
  let d := (A.dim : ℤ) - j
  have h : (F.pull j).comp (cycleClass d) = cycleClass d := by
    apply Finsupp.addHom_ext
    intro y m
    have he : F.pull j (cycleClass d (Finsupp.single y 1)) =
        cycleClass d (Finsupp.single y 1) := by
      rw [F.lifts, flatCyclePull_single]
      change cycleClass _ (closedCycle _ ((reducedClosureIdeal y.1).comap (𝟙 X)).subschemeι) = _
      rw [Scheme.IdealSheafData.comap_id]
      exact congrArg (cycleClass d) (AssociativityOfProperIntersections.moduleCycle_reducedClosure y)
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
    exact congrArg (m • ·) he
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X d) a
  exact DFunLike.congr_fun h c

theorem graphIntersection : graphIntersectionType.{u} := by
  intro k _ _ X Y p q A B D f hf _ J j a
  letI := D.product.noetherian
  letI := D.fstFlat
  letI := D.fstProper
  let i := graph f hf
  letI : IsClosedImmersion i := isClosedImmersion_graph B f hf
  letI : Flat (i ≫ pullback.fst p q) := (graph_fst f hf).symm ▸ inferInstance
  obtain ⟨H⟩ := flatChowExists A A (𝟙 X) (Category.id_comp p)
  obtain ⟨H', hH⟩ := flatChow_congr (graph_fst f hf).symm H
  have h := closedClass_product_of_flat_composite A D.product A i (pullback.fst p q)
    D.fstPull H' J j a
  change dimensionProduct D.product.ring (cycleClass _ (closedCycle (A.dim : ℤ) i))
      (D.fstPull.pull j a) = J.push _ a
  rw [h, hH, flatChow_id_apply]

omit [IsAlgClosed k] in
private theorem graphChowPush_fst {A : ChowVariety p} {B : ChowVariety q}
    (D : ProductChow A B) (f : X ⟶ Y) (hf : f ≫ q = p)
    [IsProper (graph f hf)] (J : ProperChow A D.product (graph f hf))
    (r : ℤ) (a : A.chow r) :
    letI := D.fstProper
    D.fstPush.push r (J.push r a) = a := by
  letI := A.noetherian
  letI := D.fstProper
  let Id : ProperChow A A (𝟙 X) :=
    ⟨fun r => AddMonoidHom.id (A.chow r), ProperPushforwardOnChow.chowPushId X⟩
  exact properChow_comp_apply (graph_fst f hf) J D.fstPush Id r a

theorem agreesWithFlat : agreesWithFlatType.{u} := by
  intro k _ _ X Y p q A B D f hf _ F j b
  letI := D.product.noetherian
  letI := D.sndFlat
  letI := D.sndProper
  letI := D.fstProper
  let i := graph f hf
  letI : IsClosedImmersion i := isClosedImmersion_graph B f hf
  letI : Flat (i ≫ pullback.snd p q) := (graph_snd f hf).symm ▸ inferInstance
  obtain ⟨J⟩ := properChowExists A D.product i
  obtain ⟨F', hF⟩ := flatChow_congr (graph_snd f hf).symm F
  have h := closedClass_product_of_flat_composite A D.product B i (pullback.snd p q)
    D.sndPull F' J j b
  change D.fstPush.push _ (dimensionProduct D.product.ring
    (cycleClass _ (closedCycle (A.dim : ℤ) i)) (D.sndPull.pull j b)) = F.pull j b
  rw [h, hF, graphChowPush_fst D f hf J]

private def flatChowComp {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
    {f : X ⟶ Y} {g : Y ⟶ Z} [Flat f] [Flat g] [IsProper f] [IsProper g]
    (F : FlatChow A B f) (G : FlatChow B C g) : FlatChow A C (f ≫ g) := by
  letI := A.noetherian
  letI := B.noetherian
  letI := C.noetherian
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective s C.projective
  let e := G.relDim + F.relDim
  have hd : C.dim + e = A.dim := by
    have := F.dim_eq
    have := G.dim_eq
    dsimp [e]
    omega
  have hp : PureRelativeDimension (f ≫ g) e :=
    FlatPullbackOnChow.pureRelativeDimensionComp f g F.relDim G.relDim F.pure G.pure
  refine ⟨e, hd, hp, fun j => (F.pull j).comp (G.pull j), ?_⟩
  intro j c
  change F.pull j (G.pull j (cycleClass _ c)) = _
  rw [G.lifts, F.lifts]
  congr 1
  unfold gradedCyclePull
  rw [flatPull_cast f F.relDim F.pure (show (C.dim : ℤ) - j + G.relDim = (B.dim : ℤ) - j by
    have := G.dim_eq
    omega)]
  have he := FlatPullbackOnChow.cyclePullbackComp s f g F.relDim G.relDim F.pure G.pure hp
    ((C.dim : ℤ) - j) c
  rw [← he, cast_cast, cast_cast]

theorem compFlat : compFlatType.{u} := by
  intro k _ _ X Y Z p q s A B C D f g hf hg _ _ G H j b
  letI := D.product.noetherian
  letI := D.sndFlat
  letI := D.sndProper
  letI := D.fstProper
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q B.projective
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective s C.projective
  letI : IsProper (g ≫ s) := hg.symm ▸ inferInstance
  letI : IsProper g := IsProper.of_comp g s
  let i := graph f hf
  letI : IsClosedImmersion i := isClosedImmersion_graph B f hf
  let π := pullback.snd p q ≫ g
  have he : i ≫ π = f ≫ g := by rw [show π = pullback.snd p q ≫ g from rfl,
    ← Category.assoc, graph_snd]
  letI : Flat π := inferInstanceAs (Flat (pullback.snd p q ≫ g))
  letI : IsProper π := inferInstanceAs (IsProper (pullback.snd p q ≫ g))
  letI : Flat (i ≫ π) := he.symm ▸ inferInstance
  obtain ⟨J⟩ := properChowExists A D.product i
  obtain ⟨H', hH⟩ := flatChow_congr he.symm H
  let K : FlatChow D.product C π := flatChowComp D.sndPull G
  have h := closedClass_product_of_flat_composite A D.product C i π K H' J j b
  change D.fstPush.push _ (dimensionProduct D.product.ring (cycleClass _ (closedCycle (A.dim : ℤ) i))
    (K.pull j b)) = H.pull j b
  rw [h, hH, graphChowPush_fst D f hf J]


/-- The composition identity written with graph pullback on all three maps. -/
theorem graphPullback_comp_of_flat {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
    (DXY : ProductChow A B) (DYZ : ProductChow B C) (DXZ : ProductChow A C)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f ≫ q = p) (hg : g ≫ s = q)
    [Flat g] [Flat (f ≫ g)] (j : ℤ) (b : C.graded j) :
    let hfg : (f ≫ g) ≫ s = p := by rw [Category.assoc, hg, hf]
    graphPullbackValue DXY f hf j (graphPullbackValue DYZ g hg j b) =
      graphPullbackValue DXZ (f ≫ g) hfg j b := by
  let hfg : (f ≫ g) ≫ s = p := by rw [Category.assoc, hg, hf]
  obtain ⟨G⟩ := flatChowExists B C g hg
  obtain ⟨H⟩ := flatChowExists A C (f ≫ g) hfg
  change graphPullbackValue DXY f hf j (graphPullbackValue DYZ g hg j b) =
    graphPullbackValue DXZ (f ≫ g) hfg j b
  rw [agreesWithFlat DYZ g hg G, agreesWithFlat DXZ (f ≫ g) hfg H]
  exact compFlat DXY f g hf hg G H j b

private theorem cycleSupport_properPush_closed {U W : Scheme.{u}}
    (i : U ⟶ W) [IsClosedImmersion i] {r : ℤ} (a : Cycles U r) :
    cycleSupport (properPush i r a) ⊆ Set.range i := by
  classical
  rw [properPush_eq_pushClosedCycle]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  change y ∈ (Finsupp.mapDomain (closedCyclePoint i r) a).support at hy
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
  exact i.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
    (Set.singleton_subset_iff.mpr ⟨z, rfl⟩) hxy

private theorem graphPush_agreement
    {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B)
    (f : X ⟶ Y) (hf : f ≫ q = p) [IsProper f] (P : ProperChow A B f)
    [IsClosedImmersion (graph f hf)] (J : ProperChow A D.product (graph f hf))
    (r j : ℤ) (a : A.chow r) (b : D.product.graded j) :
    letI := D.product.noetherian
    letI := D.fstProper
    letI := D.sndProper
    let c := dimensionProduct D.product.ring (J.push r a) b
    P.push (r - j) (D.fstPush.push (r - j) c) = D.sndPush.push (r - j) c := by
  letI := A.noetherian
  letI := D.product.noetherian
  letI := D.fstProper
  letI := D.sndProper
  obtain ⟨a', rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  change P.push _ (D.fstPush.push _ (dimensionProduct D.product.ring
      (J.push r (cycleClass _ a')) b)) =
    D.sndPush.push _ (dimensionProduct D.product.ring (J.push r (cycleClass _ a')) b)
  rw [properChow_apply_cycleClass]
  exact graphPush_agreement_on_supported_classes D f hf P r j (properPush (graph f hf) r a') b
    (cycleSupport_properPush_closed (graph f hf) a')

omit [IsAlgClosed k] in
private theorem chowPush_cast {A : ChowVariety p} {B : ChowVariety q}
    {f : X ⟶ Y} [IsProper f] (P : ProperChow A B f) {r t : ℤ} (h : r = t) (a : A.chow r) :
    cast (congrArg B.chow h) (P.push r a) = P.push t (cast (congrArg A.chow h) a) := by
  subst t
  rfl

/-- Use the flat projection formula on the two product projections, with
associativity and commutativity in the graded intersection ring. -/
private theorem graphProjection_in_codimension
    (projection : Specs.SchemeFoundations.ChowProjectionForFlatProperMaps.projectionFormulaType.{u})
    {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B)
    (f : X ⟶ Y) (hf : f ≫ q = p) [IsProper f] (P : ProperChow A B f)
    (i j : ℤ) (a : A.graded i) (b : B.graded j) :
    letI := A.noetherian
    letI := B.noetherian
    let r := (A.dim : ℤ) - i
    P.push (r - j) (dimensionProduct A.ring a (graphPullbackValue D f hf j b)) =
      dimensionProduct B.ring (P.push r a) b := by
  letI := A.noetherian
  letI := B.noetherian
  letI := D.product.noetherian
  letI := A.integral
  letI := B.integral
  letI := D.product.integral
  letI := A.smooth
  letI := B.smooth
  letI := D.product.smooth
  letI := D.fstFlat
  letI := D.sndFlat
  letI := D.fstProper
  letI := D.sndProper
  letI := isClosedImmersion_graph B f hf
  obtain ⟨J⟩ := properChowExists A D.product (graph f hf)
  let r := (A.dim : ℤ) - i
  let t := (A.dim : ℤ) - j
  let γ := graphClass D f hf
  let a' := D.fstPull.pull i a
  let b' := D.sndPull.pull j b
  let c := dimensionProduct D.product.ring γ b'
  let e : t - i = r - j := by dsimp [t, r]; omega
  have h₁ := projection (productMap p q) p D.product.projective A.projective
    (pullback.fst p q) rfl D.product.dim A.dim D.product.dimension A.dimension
    D.product.ring A.ring D.product.isIntersectionRing A.isIntersectionRing
    D.fstPull.relDim D.fstPull.dim_eq D.fstPull.pure D.fstPull.pull D.fstPush.push
    D.fstPull.lifts D.fstPush.lifts t i c a
  have h₂ := projection (productMap p q) q D.product.projective B.projective
    (pullback.snd p q) (pullback.condition (f := p) (g := q)).symm
    D.product.dim B.dim D.product.dimension B.dimension D.product.ring B.ring
    D.product.isIntersectionRing B.isIntersectionRing
    D.sndPull.relDim D.sndPull.dim_eq D.sndPull.pure D.sndPull.pull D.sndPush.push
    D.sndPull.lifts D.sndPush.lifts r j (J.push r a) b
  have hΓ : dimensionProduct D.product.ring γ a' = J.push r a :=
    graphIntersection D f hf J i a
  have hcomm : cast (congrArg D.product.chow e)
      (dimensionProduct D.product.ring c a') =
        dimensionProduct D.product.ring (J.push r a) b' :=
    (dimensionProduct_right_comm D.product.ring γ a' b').trans
      (congrArg (fun x => dimensionProduct D.product.ring x b') hΓ)
  have hl : dimensionProduct A.ring a (graphPullbackValue D f hf j b) =
      D.fstPush.push (r - j) (dimensionProduct D.product.ring (J.push r a) b') := by
    change dimensionProduct A.ring a (D.fstPush.push t c) = _
    rw [← dimensionProduct_comm A.ring a (D.fstPush.push t c), ← h₁,
      chowPush_cast D.fstPush e, hcomm]
  change P.push (r - j) _ = _
  rw [hl, graphPush_agreement D f hf P J r j a b', h₂,
    properChow_comp_apply (graph_snd f hf) J D.sndPush P]

theorem projectionFormula : projectionFormulaType.{u} := by
  intro k _ _ X Y p q A B D f hf _ P r j a b
  letI := A.noetherian
  letI := B.noetherian
  let i := (A.dim : ℤ) - r
  have hr : (A.dim : ℤ) - i = r := by dsimp [i]; omega
  have h (a : A.graded i) := graphProjection_in_codimension ChowProjectionForFlatProperMaps.projectionFormula D f hf P i j a b
  change ∀ a : A.chow ((A.dim : ℤ) - i),
    P.push ((A.dim : ℤ) - i - j) (dimensionProduct A.ring a (graphPullbackValue D f hf j b)) =
      dimensionProduct B.ring (P.push ((A.dim : ℤ) - i) a) b at h
  rw [hr] at h
  exact h a


omit [IsAlgClosed k] in
private theorem properComponentFactorization
    {ι κ : Type u} (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [IsProper f] (i : ι) :
    ∃ (v : κ) (g : EX.scheme i ⟶ EY.scheme v), IsProper g ∧
      g ≫ EY.inclusion v = EX.inclusion i ≫ f := by
  letI := EX.integral i
  letI := EX.isClosed i
  let h := EX.inclusion i ≫ f
  have hη : h (genericPoint (EX.scheme i)) ∈ ⋃ v, Set.range (EY.inclusion v) := by
    rw [EY.cover]
    exact Set.mem_univ _
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hη
  letI := EY.isOpen v
  letI := EY.isClosed v
  have hs : Set.range h ⊆ Set.range (EY.inclusion v) := by
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map h.continuous).mem_closed
      (EY.inclusion v).isClosedEmbedding.isClosed_range hv
  let g := IsOpenImmersion.lift (EY.inclusion v) h hs
  exact ⟨v, g, MorphismProperty.of_isPullback (P := @IsProper)
    (IsOpenImmersion.isPullback_lift_id h (EY.inclusion v) hs).flip
    (inferInstance : IsProper h), IsOpenImmersion.lift_fac ..⟩

theorem componentwiseProjectionFormula : componentwiseProjectionFormulaType.{u} := by
  classical
  intro k _ _ X Y p q ι κ _ _ EX EY f _ hf A B
  choose t g hg hw using properComponentFactorization EX EY f
  have hc (i : ι) : g i ≫ (EY.inclusion (t i) ≫ q) = EX.inclusion i ≫ p := by
    rw [← Category.assoc, hw, Category.assoc, hf]
  refine ⟨t, g, hg, hw, hc, ?_⟩
  intro D P r j a b v
  letI := (B v).noetherian
  rw [dimensionProduct_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t i = v
  · subst v
    simp only [cast_eq]
    letI := hg i
    exact projectionFormula (D i) (g i) (hc i) (P i) r j (a i) (b (t i))
  · simp [h, dimensionProduct_zero_left]

theorem ambientProductChowExists : ambientProductChowExistsType.{u} := by
  classical
  intro k _ _ X Y p q _ _ ι κ _ _ EX EY RX RY hp hq
  let C : ProductBlockCover EX EY :=
    ⟨GraphCycleOnClopenBlocks.productBlockIsOpen EX EY,
      GraphCycleOnClopenBlocks.productBlockIsClosed EX EY,
      GraphCycleOnClopenBlocks.productBlocksDisjoint EX EY,
      GraphCycleOnClopenBlocks.productBlocksCover EX EY⟩
  let D : ComponentProducts RX RY := fun i v =>
    Classical.choice (productChowExists (RX.variety i) (RY.variety v))
  obtain ⟨DX, hDX⟩ := ChowIntersectionRing.chowDecomposition EX
  obtain ⟨DW, hDW⟩ := ChowIntersectionRing.chowDecomposition (C.presentation D)
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  have hpush (r : ℤ) : ∃ F : Chow (pullback p q) r →+ Chow X r,
      LiftsProperPush (pullback.fst p q) r F := by
    obtain ⟨F, hF, _⟩ := ProperPushforwardOnChow.chowPushExists p (pullback.fst p q) r
    exact ⟨F, hF⟩
  choose F hF using hpush
  exact ⟨⟨C, D, DX, hDX, DW, hDW, inferInstance, F, hF⟩⟩

theorem ambientProductSndPull : ambientProductSndPullType.{u} := by
  intro k _ _ X Y p q _ _ _ ι κ _ _ EX EY RX RY C D hp hq
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  let W := C.presentation D
  let t : ι × κ → κ := Prod.snd
  let g (a : ι × κ) : W.scheme a ⟶ EY.scheme (t a) :=
    pullback.snd (EX.inclusion a.1 ≫ p) (EY.inclusion a.2 ≫ q)
  have hg (a : ι × κ) : Flat (g a) := (D a.1 a.2).sndFlat
  let e (a : ι × κ) : ℕ := (D a.1 a.2).sndPull.relDim
  have hd (a : ι × κ) : EY.dim (t a) + e a = W.dim a := (D a.1 a.2).sndPull.dim_eq
  have he (a : ι × κ) : PureRelativeDimension (g a) (e a) := (D a.1 a.2).sndPull.pure
  have hw (a : ι × κ) : g a ≫ EY.inclusion (t a) = W.inclusion a ≫ pullback.snd p q := by
    change pullback.snd _ _ ≫ EY.inclusion a.2 = blockInclusion EX EY a.1 a.2 ≫ pullback.snd p q
    simp [blockInclusion]
  let F (a : ι × κ) (j : ℤ) : ComponentChow EY (t a) j →+ ComponentChow W a j :=
    (D a.1 a.2).sndPull.pull j
  refine ⟨t, g, e, hd, hw, ?_⟩
  exact FlatChowComponentCoordinates.assembleFlatPull W EY (pullback.snd p q) t g hg e hd he hw F
    (fun a => (D a.1 a.2).sndPull.lifts)

noncomputable def ambientGraphPullback : ambientGraphPullbackType.{u} :=
  ambientGraphPullbackValue


section Ambient

/-- The actual proper pushforward in clopen coordinates is the sum of the
component pushforwards landing in the chosen target component. -/
private theorem componentwiseProperPush
    {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {ι κ : Type u} [Finite ι]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (DX : ChowSplitting EX) (hDX : IsChowDecomposition EX DX)
    (DY : ChowSplitting EY) (hDY : IsChowDecomposition EY DY)
    (hq : ClassicallyProjective q) (f : X ⟶ Y) [IsProper f]
    (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)) [∀ i, IsProper (g i)]
    (hw : ∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f)
    (push : ∀ r, Chow X r →+ Chow Y r)
    (hpush : ∀ r, LiftsProperPush f r (push r))
    (pushPart : ∀ i r,
      @Chow (EX.scheme i) (EX.noetherian i) r →+ @Chow (EY.scheme (t i)) (EY.noetherian (t i)) r)
    (hpushPart : ∀ i r, letI := EX.noetherian i; letI := EY.noetherian (t i)
      LiftsProperPush (g i) r (pushPart i r))
    (r : ℤ) (a : Chow X r) (v : κ) :
    letI := Fintype.ofFinite ι
    letI := Classical.decEq κ
    DY r (push r a) v = ∑ i, if h : t i = v then
      cast (congrArg (fun w => @Chow (EY.scheme w) (EY.noetherian w) r) h)
        (pushPart i r (DX r a i)) else 0 := by
  classical
  letI := Fintype.ofFinite ι
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  letI (i : ι) := EX.noetherian i
  letI (v : κ) := EY.noetherian v
  letI (i : ι) := EX.isClosed i
  letI (v : κ) := EY.isClosed v
  have hc (i : ι) : ∃ c : Cycles (EX.scheme i) r, cycleClass r c = DX r a i :=
    QuotientAddGroup.mk'_surjective (RationalEquivalence (EX.scheme i) r) (DX r a i)
  choose c hc using hc
  have hasum : a = ∑ i, cycleClass r (properPush (EX.inclusion i) r (c i)) := by
    apply (DX r).injective
    rw [map_sum]
    symm
    calc
      _ = ∑ i, Pi.single i (DX r a i) := Finset.sum_congr rfl fun i _ => (hDX r i (c i)).trans
        (congrArg (Pi.single i) (hc i))
      _ = _ := Finset.univ_sum_single (DX r a)
  conv_lhs => rw [hasum, map_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : push r (cycleClass r (properPush (EX.inclusion i) r (c i))) =
      cycleClass r (properPush f r (properPush (EX.inclusion i) r (c i))) :=
    DFunLike.congr_fun (hpush r) _
  have h₂ : pushPart i r (cycleClass r (c i)) =
      cycleClass r (properPush (g i) r (c i)) :=
    DFunLike.congr_fun (hpushPart i r) _
  have he : properPush f r (properPush (EX.inclusion i) r (c i)) =
      properPush (EY.inclusion (t i)) r (properPush (g i) r (c i)) := by
    change ((properPush f r).comp (properPush (EX.inclusion i) r)) (c i) =
      ((properPush (EY.inclusion (t i)) r).comp (properPush (g i) r)) (c i)
    rw [← ProperPushforwardOnChow.properPushComp q, ← ProperPushforwardOnChow.properPushComp q]
    exact DFunLike.congr_fun (properPush_congr (hw i).symm r) _
  rw [h₁, he]
  have hcoord := congrFun (hDY r (t i) (properPush (g i) r (c i))) v
  rw [hcoord, ← h₂, hc]
  by_cases hv : t i = v
  · subst v
    simp
  · rw [dite_eq_right hv, Pi.single_eq_of_ne (Ne.symm hv)]

private theorem closedGraphOfSeparated {k : Type u} [Field k]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsSeparated q] (f : X ⟶ Y) (hf : f ≫ q = p) :
    IsClosedImmersion (graph f hf) := by
  subst p
  unfold graph
  infer_instance

theorem graphClassOnBlocks : graphClassOnBlocksType.{u} := by
  classical
  intro k _ X Y p q _ _ ι κ _ _ EX EY RX RY C D DW hDW f hf t g hfac hc r i v
  letI : DecidableEq (ι × κ) := Classical.decEq _
  letI : Fintype ι := Fintype.ofFinite ι
  let E := C.presentation D
  let b := E.inclusion
  let t' : ι → ι × κ := fun a => (a, t a)
  let g' : ∀ a, EX.scheme a ⟶ E.scheme (t' a) := fun a => graph (g a) (hc a)
  letI : IsClosedImmersion (graph f hf) :=
    closedGraphOfSeparated f hf
  letI (a : ι × κ) : IsNoetherian (E.scheme a) := E.noetherian a
  letI (a : ι × κ) : IsOpenImmersion (b a) := E.isOpen a
  letI (a : ι × κ) : IsClosedImmersion (b a) := E.isClosed a
  letI (a : ι) : IsClosedImmersion (g' a) := by
    letI := EY.isClosed (t a)
    exact closedGraphOfSeparated (g a) (hc a)
  have hg' (a : ι) : g' a ≫ b (t' a) = EX.inclusion a ≫ graph f hf := by
    apply pullback.hom_ext
    · simp [g', b, E, ProductBlockCover.presentation, t', Category.assoc, blockInclusion, graph]
    · simp [g', b, E, ProductBlockCover.presentation, t', Category.assoc, blockInclusion, graph, hfac]
  have hcycle := GraphCycleOnClopenBlocks.closedCycleDecomposition
    EX (graph f hf) b E.disjoint t' g' hg' r
  let evaluation : (∀ a, @Chow (E.scheme a) (E.noetherian a) r) →+
      @Chow (E.scheme (i, v)) (E.noetherian (i, v)) r :=
    Pi.evalAddMonoidHom _ (i, v)
  let coord := evaluation.comp ((DW r).toAddMonoidHom.comp (cycleClass r))
  change coord (closedCycle r (graph f hf)) = _
  rw [hcycle, map_sum]
  have hterm (a : ι) :
      coord (properPush (b (t' a)) r (closedCycle r (g' a))) =
        (Pi.single (t' a) (cycleClass r (closedCycle r (g' a))) :
          ∀ a, @Chow (E.scheme a) (E.noetherian a) r) (i, v) := by
    change DW r (cycleClass r (properPush (b (t' a)) r (closedCycle r (g' a)))) (i, v) = _
    exact congrFun (hDW r (t' a) (closedCycle r (g' a))) (i, v)
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_eq_single i]
  · by_cases h : t i = v
    · subst v
      simp [t', g', closedCycle]
      rfl
    · have hpair : t' i ≠ (i, v) := fun hp => h (congrArg Prod.snd hp)
      simp [h, Pi.single_eq_of_ne hpair.symm]
      rfl
  · intro a _ ha
    have hpair : (i, v) ≠ t' a := fun heq => ha (congrArg Prod.fst heq.symm)
    rw [Pi.single_eq_of_ne hpair]
  · simp

theorem ambientGraphPullbackOnComponents : ambientGraphPullbackOnComponentsType.{u} := by
  classical
  intro k _ _ X Y p q _ _ _ ι κ _ _ EX EY RX RY P hp f hf t g hw hc j b i
  letI : Fintype (ι × κ) := Fintype.ofFinite _
  letI := P.fstProper
  let E := P.cover.presentation P.block
  let d : (a : ι × κ) → E.scheme a ⟶ EX.scheme a.1 :=
    fun a => pullback.fst (EX.inclusion a.1 ≫ p) (EY.inclusion a.2 ≫ q)
  letI (a : ι × κ) : IsProper (d a) := (P.block a.1 a.2).fstProper
  letI (a : ι × κ) : Flat (snd (p := EX.inclusion a.1 ≫ p)
      (q := EY.inclusion a.2 ≫ q)) := (P.block a.1 a.2).sndFlat
  letI (a : ι × κ) : IsNoetherian
      (pullback (EX.inclusion a.1 ≫ p) (EY.inclusion a.2 ≫ q)) :=
    (P.block a.1 a.2).product.noetherian
  have hd (a : ι × κ) : d a ≫ EX.inclusion a.1 = E.inclusion a ≫ fst := by
    simp [E, d, ProductBlockCover.presentation, blockInclusion]
  let push' (a : ι × κ) (m : ℤ) :
      @Chow (E.scheme a) (E.noetherian a) m →+
        @Chow (EX.scheme a.1) (EX.noetherian a.1) m :=
    letI := (P.block a.1 a.2).fstProper
    (P.block a.1 a.2).fstPush.push m
  have hpush' (a : ι × κ) (m : ℤ) :
      letI := E.noetherian a
      letI := EX.noetherian a.1
      LiftsProperPush (d a) m (push' a m) :=
    letI := (P.block a.1 a.2).fstProper
    (P.block a.1 a.2).fstPush.lifts m
  let r : ℤ := EX.dim i
  let c : Chow (pullback p q) (r - j) :=
    ambientDimensionProduct (productRings P.cover P.block) P.productCoordinates
      (ambientGraphClass f hf r) (blockSndPull P.cover P.block j b)
  change P.sourceCoordinates (r - j) (P.fstPush (r - j) c) i = _
  rw [componentwiseProperPush E EX P.productCoordinates P.productDecomposition
    P.sourceCoordinates P.sourceDecomposition hp fst Prod.fst d hd P.fstPush P.fstPushLifts
    push' hpush' (r - j) c i, Finset.sum_eq_single (i, t i)]
  · simp only [dite_true, cast_eq]
    change push' (i, t i) (r - j) ((P.productCoordinates (r - j)) c (i, t i)) = _
    have hc_coord (a : ι × κ) : P.productCoordinates (r - j) c a =
        dimensionProduct (P.block a.1 a.2).product.ring
          (P.productCoordinates r (ambientGraphClass f hf r) a)
          ((P.block a.1 a.2).sndPull.pull j (b a.2)) := by
      simp only [c, ambientDimensionProduct, AddEquiv.apply_symm_apply]
      rfl
    rw [hc_coord, graphClassOnBlocks P.cover P.block P.productCoordinates
      P.productDecomposition f hf t g hw hc r i (t i)]
    change _ = graphPullbackValue (P.block i (t i)) (g i) (hc i) j (b (t i))
    simp only [dite_true, cast_eq]
    rfl
  · rintro ⟨i', v'⟩ _ hne
    by_cases hi : i' = i
    · subst i'
      letI := (P.block i v').product.noetherian
      letI := (P.block i v').sndFlat
      have hne' : t i ≠ v' := fun h => hne (by rw [h])
      simp only [dite_true, cast_eq]
      have hzero : P.productCoordinates r (ambientGraphClass f hf r) (i, v') = 0 := by
        rw [graphClassOnBlocks P.cover P.block P.productCoordinates
          P.productDecomposition f hf t g hw hc r i v', dite_eq_right hne']
        rfl
      change P.productCoordinates r (ambientGraphClass f hf r) (i, v') =
        (0 : (P.block i v').product.chow r) at hzero
      unfold c ambientDimensionProduct
      simp only [AddEquiv.apply_symm_apply]
      change push' (i, v') (r - j)
        (dimensionProduct (P.block i v').product.ring
          (P.productCoordinates r (ambientGraphClass f hf r) (i, v'))
          ((P.block i v').sndPull.pull j (b v'))) = _
      rw [hzero, dimensionProduct_zero_left (P.block i v').product.ring (r := r)
        ((P.block i v').sndPull.pull j (b v'))]
      exact (push' (i, v') (r - j)).map_zero
    · exact dite_eq_right hi
  · simp

theorem ambientProjectionFormula : ambientProjectionFormulaType.{u} := by
  classical
  intro k _ _ X Y p q _ _ _ ι κ _ _ EX EY RX RY P hp hq f hf _ push hpush DY hDY r j a b
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  letI := Fintype.ofFinite ι
  letI (i : ι) := EX.noetherian i
  letI (v : κ) := EY.noetherian v
  choose t g hg hw using properComponentFactorization EX EY f
  letI : ∀ i, IsProper (g i) := hg
  have hc (i : ι) : g i ≫ (EY.inclusion (t i) ≫ q) = EX.inclusion i ≫ p := by
    rw [← Category.assoc, hw, Category.assoc, hf]
  have hnonempty (i : ι) : Nonempty (ProperChow (RX.variety i) (RY.variety (t i)) (g i)) :=
    properChowExists (RX.variety i) (RY.variety (t i)) (g i)
  let Ppart (i : ι) : ProperChow (RX.variety i) (RY.variety (t i)) (g i) :=
    Classical.choice (hnonempty i)
  have hpushPart : ∀ i d, LiftsProperPush (g i) d ((Ppart i).push d) :=
    fun i => (Ppart i).lifts
  have hpushCoords d c v := componentwiseProperPush
    EX EY P.sourceCoordinates P.sourceDecomposition DY hDY
    hq f t g hw push hpush (fun i => (Ppart i).push) hpushPart d c v
  have hgraph (i : ι) := ambientGraphPullbackOnComponents P hp f hf t g hw hc j b i
  apply (DY (r - j)).injective
  funext v
  let c := ambientDimensionProduct RX P.sourceCoordinates a (P.pullback f hf j b)
  change DY (r - j) (push (r - j) c) v = _
  have hcoordX (i : ι) : P.sourceCoordinates (r - j) c i =
      dimensionProduct (RX.ring i) (P.sourceCoordinates r a i) (P.pullback f hf j b i) :=
    congrFun ((P.sourceCoordinates _).apply_symm_apply _) i
  have hcoordY : DY (r - j) (ambientDimensionProduct RY DY (push r a) b) v =
      dimensionProduct (RY.ring v) (DY r (push r a) v) (b v) :=
    congrFun ((DY _).apply_symm_apply _) v
  rw [hcoordY, hpushCoords (r - j) c v, hpushCoords r a v, dimensionProduct_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t i = v
  · subst v
    simp only [dite_eq_left, cast_eq]
    rw [hcoordX, hgraph]
    exact projectionFormula (P.block i (t i)) (g i) (hc i) (Ppart i)
      r j (P.sourceCoordinates r a i) (b (t i))
  · simp [h, dimensionProduct_zero_left]

section AmbientFlat

open FlatChowComponentCoordinates (ambientFlatPull_apply componentFlat)

omit [IsAlgClosed k] in
private theorem componentOverBase {ι κ : Type u}
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {f : X ⟶ Y} {t : ι → κ} {g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)}
    (hw : ∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f)
    (hf : f ≫ q = p) (i : ι) :
    g i ≫ (EY.inclusion (t i) ≫ q) = EX.inclusion i ≫ p := by
  rw [← Category.assoc, hw i, Category.assoc, hf]

private def componentFlatChow {ι κ : Type u}
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    (RX : ComponentRings EX) (RY : ComponentRings EY)
    {t : ι → κ} {g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)} (hg : ∀ i, Flat (g i))
    (hc : ∀ i, g i ≫ (EY.inclusion (t i) ≫ q) = EX.inclusion i ≫ p) (i : ι) :
    letI := hg i
    FlatChow (RX.variety i) (RY.variety (t i)) (g i) := by
  letI := hg i
  exact Classical.choice (flatChowExists (RX.variety i) (RY.variety (t i)) (g i) (hc i))

omit [IsAlgClosed k] in
private theorem actualFlatPull_apply
    [IsNoetherian X] [IsNoetherian Y] [LocallyOfFiniteType q] [QuasiCompact q]
    {ι κ : Type u} [Finite ι] [Finite κ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (f : X ⟶ Y) [Flat f] [IsProper f]
    (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)) (hg : ∀ i, Flat (g i))
    (hw : ∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f)
    (L : ∀ i, letI := hg i; FlatChow (RX.variety i) (RY.variety (t i)) (g i))
    (F : ∀ j, (∀ v, ComponentChow EY v j) →+ (∀ i, ComponentChow EX i j))
    (hF : IsActualGradedFlatPull EX EY f F) (j : ℤ) (b : ∀ v, ComponentChow EY v j)
    (i : ι) : F j b i = (letI := hg i; (L i).pull j (b (t i))) := by
  obtain ⟨t', g', e', hd', hw', hF'⟩ := hF
  letI (i : ι) := hg i
  exact ambientFlatPull_apply EX EY f t g hg (fun i => (L i).relDim) (fun i => (L i).dim_eq)
    (fun i => (L i).pure) hw (fun i => (L i).pull) (fun i => (L i).lifts)
    t' g' e' hd' F hw' hF' j b i

private theorem componentRingsExist {ι : Type u} (E : ComponentPresentation p ι) :
    Nonempty (ComponentRings E) := by
  have h (i : ι) : ∃ R : DirectSum.GCommRing (ComponentChow E i),
      letI := E.integral i
      letI := E.noetherian i
      IsIntersectionRing (E.dim i) (E.dimension i) R := by
    letI := E.integral i
    letI := E.smooth i
    obtain ⟨_, R, hR⟩ := ChowIntersectionRing.intersectionRing (E.inclusion i ≫ p)
      (E.projective i) (E.dim i) (E.dimension i)
    exact ⟨R, hR⟩
  choose R hR using h
  exact ⟨⟨R, hR⟩⟩

omit [IsAlgClosed k] in
private theorem properOverBase {f : X ⟶ Y} [IsProper p] [IsSeparated q]
    (hf : f ≫ q = p) : IsProper f := by
  letI : IsProper (f ≫ q) := hf.symm ▸ inferInstance
  exact IsProper.of_comp f q

theorem ambientAgreesWithFlat : ambientAgreesWithFlatType.{u} := by
  intro k _ _ X Y p q _ _ _ ι κ _ _ EX EY RX RY P hp hq f hf _ F hF j b
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  letI : IsProper f := properOverBase hf
  choose t g _ hw using properComponentFactorization EX EY f
  have hc := componentOverBase hw hf
  have hg := componentFlat EX EY f t g hw
  let L := componentFlatChow RX RY hg hc
  funext i
  rw [ambientGraphPullbackOnComponents P hp f hf t g hw hc j b i,
    actualFlatPull_apply f t g hg hw L F hF j b i]
  letI := hg i
  exact agreesWithFlat (P.block i (t i)) (g i) (hc i) (L i) j (b (t i))

theorem ambientCompFlat : ambientCompFlatType.{u} := by
  intro k _ _ X Y Z p q s _ _ _ _ ι κ μ _ _ _ EX EY EZ RX RY P hp hq hs f g hf hg
    _ _ G H hG hH j b
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  letI : IsProper s := ProjectiveMorphismCalculus.isProper_of_classicallyProjective s hs
  have hfg : (f ≫ g) ≫ s = p := by rw [Category.assoc, hg, hf]
  letI : IsProper f := properOverBase hf
  letI : IsProper g := properOverBase hg
  letI : IsProper (f ≫ g) := properOverBase hfg
  obtain ⟨RZ⟩ := componentRingsExist EZ
  choose t fi _ hwf using properComponentFactorization EX EY f
  choose v gi _ hwg using properComponentFactorization EY EZ g
  let w := fun i => v (t i)
  let hi : ∀ i, EX.scheme i ⟶ EZ.scheme (w i) := fun i => fi i ≫ gi (t i)
  have hwh (i : ι) : hi i ≫ EZ.inclusion (w i) = EX.inclusion i ≫ (f ≫ g) := by
    change (fi i ≫ gi (t i)) ≫ EZ.inclusion (v (t i)) = EX.inclusion i ≫ (f ≫ g)
    calc
      _ = (fi i ≫ EY.inclusion (t i)) ≫ g := by rw [Category.assoc, hwg, Category.assoc]
      _ = _ := by rw [hwf, Category.assoc]
  have hcf := componentOverBase hwf hf
  have hcg := componentOverBase hwg hg
  have hch := componentOverBase hwh hfg
  have hgi := componentFlat EY EZ g v gi hwg
  have hhi := componentFlat EX EZ (f ≫ g) w hi hwh
  let LG := componentFlatChow RY RZ hgi hcg
  let LH := componentFlatChow RX RZ hhi hch
  funext i
  rw [ambientGraphPullbackOnComponents P hp f hf t fi hwf hcf j (G j b) i,
    actualFlatPull_apply g v gi hgi hwg LG G hG j b (t i),
    actualFlatPull_apply (f ≫ g) w hi hhi hwh LH H hH j b i]
  letI := hgi (t i)
  letI : Flat (fi i ≫ gi (t i)) := hhi i
  exact compFlat (P.block i (t i)) (fi i) (gi (t i)) (hcf i) (hcg (t i))
    (LG (t i)) (LH i) j (b (w i))

end AmbientFlat

end Ambient

end

end SchemeFoundations.GraphPullbackAndChowProjection
