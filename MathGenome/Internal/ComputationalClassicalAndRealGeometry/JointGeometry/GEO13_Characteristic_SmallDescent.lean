import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic_SmallDescent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic_BundleAlgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BundleAlgebra
namespace JointGeometry.Characteristic.SmallDescent

noncomputable section

open JointGeometry.Characteristic.Specs (tangentClass characteristicNumber)
open JointGeometry.Characteristic.BundleAlgebraSpecs (tangentClass_localDiffeomorphism_type)
open JointGeometry.Characteristic.SmallDescentSpecs
open JointGeometry.Flags.Specs (cupRing)
open JointGeometry.WhitneySum.Specs (Cohomology homogeneous)
open P202Specs.CupProduct (hPullback)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂)
open scoped BigOperators

universe u v

section Boundary

open scoped JointGeometry.Characteristic.Specs
open CategoryTheory
open JointGeometry.Smooth (Manifold boundary IsClosedManifold)
open JointGeometry.Homology.Specs (HC H kronecker homologyFunctor cohomologyFunctor chains)
open P202Specs.RelativeFundamentalClass (boundaryPair)
open _root_.Specs.JointGeometry.GEO13_Fundamental (closedClassValue boundaryClassValue)
open SmoothManifolds (ModelKind)

private theorem evaluation_restriction {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℤ)
    (a : HC F₂ Y n) (z : H F₂ X n) :
    kronecker F₂ X n ((cohomologyFunctor F₂ n).map f.op a) z =
      kronecker F₂ Y n a ((homologyFunctor F₂ n).map f z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    ((chains F₂).map f) LinearMap.id n a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

/-- Restriction of any ambient cohomology class pairs trivially with the
boundary of the compact manifold, by the relative fundamental class. -/
private theorem boundary_restriction_evaluation {d : ℕ} {a : ModelKind}
    {W : Type u} [TopologicalSpace W] [CompactSpace W] (S : Manifold (d+1) a W)
    (c : HC F₂ (TopCat.of W) (d : ℤ)) :
    kronecker F₂ (TopCat.of (boundary S)) (d : ℤ)
      ((cohomologyFunctor F₂ (d : ℤ)).map (boundaryPair W (boundary S)).inclusion.op c)
      (boundaryClassValue S) = 0 := by
  let f : TopCat.of (boundary S) ⟶ TopCat.of W := (boundaryPair W (boundary S)).inclusion
  refine (evaluation_restriction f (d : ℤ) c (boundaryClassValue S)).trans ?_
  change kronecker F₂ (TopCat.of W) (d : ℤ) c
    ((homologyFunctor F₂ (d : ℤ)).map (boundaryPair W (boundary S)).inclusion
      (boundaryClassValue S)) = 0
  rw [JointGeometry.Fundamental.boundaryClass_pushforward S]
  exact (kronecker F₂ (TopCat.of W) (d : ℤ) c).map_zero

/-- The geometric input for applying boundary vanishing is an extension of
the tangent characteristic class to the ambient bordism. -/
private theorem characteristicNumber_eq_zero_of_boundary_extension
    {d : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold (d+1) a W) (T : Manifold d .euclidean (boundary S)) (hT : IsClosedManifold T)
    (lam : Nat.Partition d)
    (c : HC F₂ (TopCat.of W) (d : ℤ))
    (hc : tangentClass T lam d =
      (cohomologyFunctor F₂ (d : ℤ)).map (boundaryPair W (boundary S)).inclusion.op c) :
    characteristicNumber T hT lam = 0 := by
  have hfund : closedClassValue T hT = boundaryClassValue S :=
    (JointGeometry.Fundamental.boundaryClass_spec S).2 _
      (JointGeometry.Fundamental.closedClass_spec T hT).1
  change kronecker F₂ (TopCat.of (boundary S)) (d : ℤ) (tangentClass T lam d)
    (closedClassValue T hT) = 0
  rw [hc, hfund]
  exact boundary_restriction_evaluation S c

open HomologicalComplex
open P202Specs.LocalOrientation (IsGenerator localPair)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202Specs.RelativeSingularChains (projection projection_map)
open JointGeometry.Homology.Specs (relativeHomologyFunctor)

private theorem absoluteLocalValues_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : localPair X x ⟶ localPair Y y)
    (d : ℕ) (z : H F₂ (TopCat.of X) (d : ℤ)) :
    absoluteLocalValues F₂ d ((homologyFunctor F₂ (d : ℤ)).map f.map z) y =
      (relativeHomologyFunctor F₂ (d : ℤ)).map f (absoluteLocalValues F₂ d z x) := by
  erw [P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection,
    P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection]
  have h := congrArg (fun k => homologyMap k (d : ℤ)) (projection_map (chains F₂) f)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact congrArg (fun g => g z) h.symm

/-- Pullback acts on the degree components by the ordinary cohomology map. -/
private theorem pullback_component {X Y : TopCat.{u}} (f : X ⟶ Y)
    (a : Cohomology Y) (d : ℕ) :
    (cupRing.pullback f a) d = hPullback F₂ f d (a d) := by
  induction a using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    exact (map_zero (hPullback F₂ f d)).symm
  | of n b =>
    change (cupRing.pullback f (homogeneous n b)) d = hPullback F₂ f d ((homogeneous n b) d)
    rw [cupRing.pullback_homogeneous]
    by_cases h : n = d
    · subst n
      simp only [homogeneous, DirectSum.of_eq_same]
    · simp only [homogeneous, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  | add a b ha hb =>
    rw [map_add]
    change (cupRing.pullback f a) d + (cupRing.pullback f b) d =
      hPullback F₂ f d (a d + b d)
    rw [map_add, ha, hb]

open Topology
open P202Specs.RelativeSingularChains (inclusion)
open CategoryTheory.Limits

private theorem absoluteLocalValues_zero_of_missed {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {y : Y}
    (hy : y ∉ Set.range f) (d : ℕ) (z : H F₂ (TopCat.of X) (d : ℤ)) :
    absoluteLocalValues F₂ d ((homologyFunctor F₂ (d : ℤ)).map (TopCat.ofHom f) z) y = 0 := by
  let P := localPair Y y
  let g : TopCat.of X ⟶ P.sub :=
    TopCat.ofHom ⟨fun x => ⟨f x, fun h => hy ⟨x, h⟩⟩, f.continuous.subtype_mk _⟩
  have hf : TopCat.ofHom f = g ≫ P.inclusion := rfl
  erw [P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection, hf,
    Functor.map_comp]
  have h := congrArg (fun k => homologyMap k (d : ℤ))
    (cokernel.condition (inclusion (chains F₂) P))
  rw [homologyMap_comp, homologyMap_zero] at h
  exact congrArg (fun k => k ((homologyFunctor F₂ (d : ℤ)).map g z)) h

private theorem absoluteLocalValues_generator_of_openEmbedding {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (f : C(X, Y))
    (hf : IsOpenEmbedding f) (x : X) (d : ℕ) (z : H F₂ (TopCat.of X) (d : ℤ))
    (hz : IsGenerator F₂ (absoluteLocalValues F₂ d z x)) :
    IsGenerator F₂
      (absoluteLocalValues F₂ d ((homologyFunctor F₂ (d : ℤ)).map (TopCat.ofHom f) z) (f x)) := by
  let U := Set.range f
  let e : X ≃ₜ U := hf.isEmbedding.toHomeomorph
  let g := P202.LocalOrientation.localPairIsoOfHomeomorph e x
  let D := P202.LocalOrientation.openLocalExcisionData U hf.isOpen_range (e x)
  let j := P202.LocalOrientation.openLocalExcisionIso U hf.isOpen_range (e x)
  let k : localPair X x ⟶ localPair Y (f x) := g.hom ≫ j.hom ≫ D.inclusion
  have := P202.LocalOrientation.excision_integer F₂ D d
  let H := relativeHomologyFunctor F₂ (d : ℤ)
  have hiso : IsIso (H.map k) := by
    change IsIso (H.map (g.hom ≫ j.hom ≫ D.inclusion))
    simp only [Functor.map_comp]
    infer_instance
  let := hiso
  change IsGenerator F₂
    (absoluteLocalValues F₂ d ((homologyFunctor F₂ (d : ℤ)).map k.map z) (f x))
  erw [absoluteLocalValues_map k]
  exact (P202.LocalOrientation.generator_map_iff F₂ (asIso (H.map k)).toLinearEquiv _).mpr hz

private def absoluteLocalValues_additive {X : Type u} [TopologicalSpace X]
    (d : ℕ) (x : X) :
    H F₂ (TopCat.of X) (d : ℤ) →ₗ[F₂] P202Specs.LocalOrientation.LocalGroup F₂ X x d :=
  (homologyMap (projection (chains F₂) (localPair X x)) (d : ℤ)).hom

/-- The fundamental class of a finite clopen union is the sum of the
fundamental classes pushed forward along its open inclusions. -/
private theorem closedClass_sum_openEmbeddings {d : ℕ} {ι : Type v} [Fintype ι] {a : ModelKind}
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (T : Manifold d a Y) (hT : IsClosedManifold T)
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] {b : ι → ModelKind}
    (S : ∀ i, Manifold d (b i) (X i)) (hS : ∀ i, IsClosedManifold (S i))
    (f : ∀ i, C(X i, Y)) (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (Set.range (f i)) (Set.range (f j))))
    (hcover : ∀ y, ∃ i, y ∈ Set.range (f i)) :
    (∑ i, (homologyFunctor F₂ (d : ℤ)).map (TopCat.ofHom (f i)) (closedClassValue (S i) (hS i))) =
      closedClassValue T hT := by
  classical
  apply (JointGeometry.Fundamental.closedClass_spec T hT).2
  intro y
  obtain ⟨i, x, rfl⟩ := hcover y
  have he (z : H F₂ (TopCat.of Y) (d : ℤ)) :
      absoluteLocalValues F₂ d z (f i x) = absoluteLocalValues_additive d (f i x) z :=
    P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection F₂ d z (f i x)
  rw [he, map_sum, Finset.sum_eq_single i, ← he]
  · exact absoluteLocalValues_generator_of_openEmbedding (f i) (hf i) x d _
      ((JointGeometry.Fundamental.closedClass_spec (S i) (hS i)).1 x)
  · intro j _ hji
    rw [← he]
    exact absoluteLocalValues_zero_of_missed (f j)
      (fun h => Set.disjoint_left.mp (hdisj hji) h ⟨x, rfl⟩) d _
  · simp

/-- The tangent characteristic number is additive on the actual disjoint
union. The local diffeomorphisms supply the restriction of its tangent
classes to the summands. -/
private theorem characteristicNumber_sum_openEmbeddings
    (naturality : tangentClass_localDiffeomorphism_type.{u})
    {d : ℕ} {ι : Type v} [Fintype ι] {a : ModelKind}
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (T : Manifold d a Y) (hT : IsClosedManifold T)
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] {b : ι → ModelKind}
    (S : ∀ i, Manifold d (b i) (X i)) (hS : ∀ i, IsClosedManifold (S i))
    (f : ∀ i, C(X i, Y)) (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (Set.range (f i)) (Set.range (f j))))
    (hcover : ∀ y, ∃ i, y ∈ Set.range (f i))
    (hs : ∀ i, SmoothManifolds.TensorData.IsLocalDiffeomorphism (S i) T (f i))
    (lam : Nat.Partition d) :
    characteristicNumber T hT lam = ∑ i, characteristicNumber (S i) (hS i) lam := by
  change kronecker F₂ (TopCat.of Y) (d : ℤ) (tangentClass T lam d) (closedClassValue T hT) = _
  rw [← closedClass_sum_openEmbeddings T hT S hS f hf hdisj hcover, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = kronecker F₂ (TopCat.of (X i)) (d : ℤ) (tangentClass (S i) lam d)
    (closedClassValue (S i) (hS i))
  have h : tangentClass (S i) lam =
      cupRing.pullback (TopCat.ofHom (f i)) (tangentClass T lam) :=
    naturality (S i) T (f i) (hs i) lam
  rw [h, pullback_component]
  exact (evaluation_restriction (TopCat.ofHom (f i)) (d : ℤ)
    (tangentClass T lam d) (closedClassValue (S i) (hS i))).symm

end Boundary

section Bordism

open _root_.Specs.JointGeometry.GEO13_Bordism
  (Representative bordantValue emptyValue sumValue)
open _root_.Specs.JointGeometry.GEO13_BordismGroup (NValue classOfValue)

/-- A bordism-invariant additive evaluation on closed representatives
descends to the geometric quotient and is automatically mod-two linear. -/
private theorem linear_of_bordism_evaluation {d : ℕ} [AddCommGroup (NValue d)]
    [Module F₂ (NValue d)]
    (hzero : classOfValue (emptyValue d) = 0)
    (hadd : ∀ A B : Representative d,
      classOfValue (sumValue A B) = classOfValue A + classOfValue B)
    (number : Representative d → F₂)
    (hbord : ∀ A B, bordantValue A B → number A = number B)
    (hEmpty : number (emptyValue d) = 0)
    (hSum : ∀ A B, number (sumValue A B) = number A + number B) :
    ∃ L : NValue d →ₗ[F₂] F₂, ∀ A, L (classOfValue A) = number A := by
  let f : NValue d → F₂ := Quot.lift number hbord
  have hClass (A : Representative d) : f (classOfValue A) = number A := rfl
  let g : NValue d →+ F₂ :=
    { toFun := f
      map_zero' := by rw [← hzero, hClass, hEmpty]
      map_add' := fun x y => by
        refine Quot.inductionOn x (fun A => Quot.inductionOn y (fun B => ?_))
        change f (classOfValue A + classOfValue B) =
          f (classOfValue A) + f (classOfValue B)
        rw [← hadd, hClass, hClass, hClass, hSum] }
  exact ⟨g.toZModLinearMap 2, hClass⟩

open _root_.Specs.JointGeometry.GEO13_Bordism (ClosedPiece)

/-- The characteristic number summed over a coded representative's closed pieces. -/
def representativeNumber_conditional : representativeNumber_type :=
  representativeNumber_value

private theorem representativeNumber_empty {d : ℕ} (lam : Nat.Partition d) :
    representativeNumber_conditional lam (emptyValue d) = 0 := by
  let number (p : ClosedPiece d) : F₂ :=
    @characteristicNumber d p.kind p.points p.topology p.atlas p.closed lam
  change (∑ i : Fin 0, number (i.elim0 : ClosedPiece d)) = 0
  simp

private theorem representativeNumber_sum {d : ℕ} (lam : Nat.Partition d)
    (A B : Representative d) :
    representativeNumber_conditional lam (sumValue A B) =
      representativeNumber_conditional lam A + representativeNumber_conditional lam B := by
  let number (p : ClosedPiece d) : F₂ :=
    @characteristicNumber d p.kind p.points p.topology p.atlas p.closed lam
  change (∑ i : Fin (A.count + B.count), number (Fin.addCases A.piece B.piece i)) =
    (∑ i : Fin A.count, number (A.piece i)) + ∑ i : Fin B.count, number (B.piece i)
  rw [Fin.sum_univ_add]
  simp

open _root_.Specs.JointGeometry.GEO13_Bordism (onePiece)
open JointGeometry.Smooth (Manifold IsClosedManifold)
open SmoothManifolds (ModelKind)
open SmoothManifolds.MapData (IsSmoothMap)
open SmoothManifolds.TensorData (IsLocalDiffeomorphism)
open private onePieceHomeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
open Topology Filter

private theorem localDiffeomorphism_of_piece {d : ℕ} {a : ModelKind}
    {Y : Type} [TopologicalSpace Y] (T : Manifold d a Y)
    (A : Representative d) (D : (onePiece T).Diffeomorph A.manifold) (i : Fin A.count) :
    @IsLocalDiffeomorphism d d (A.piece i).kind a (A.piece i).points Y
      (A.piece i).topology inferInstance (A.piece i).atlas T
      (fun x => onePieceHomeomorph T (D.toEquiv.symm ⟨i, x⟩)) := by
  let := (A.piece i).topology
  let f (x : (A.piece i).points) := onePieceHomeomorph T (D.toEquiv.symm ⟨i, x⟩)
  have hf : IsSmoothMap (A.piece i).atlas T f := by
    intro x
    obtain ⟨j, g, hg, he⟩ := D.smooth_invFun i x
    change Fin 1 at j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact SmoothManifolds.manifoldContDiffAt_congr hg
      ((he.fun_comp (onePieceHomeomorph T)).symm)
  refine ⟨hf, fun x => ?_⟩
  have hx : D.toEquiv ⟨(0 : Fin 1), f x⟩ = ⟨i, x⟩ := by
    change D.toEquiv ((onePieceHomeomorph T).symm (f x)) = _
    exact (congrArg D.toEquiv ((onePieceHomeomorph T).symm_apply_apply _)).trans
      (D.toEquiv.apply_symm_apply _)
  let : TopologicalSpace ((onePiece T).Piece (0 : Fin 1)) := (onePiece T).topology (0 : Fin 1)
  obtain ⟨j, g, hg, hge⟩ := D.smooth_toFun (0 : Fin 1) (f x)
  have hpoint : (⟨i, x⟩ : A.manifold.Carrier) = ⟨j, g (f x)⟩ :=
    hx.symm.trans hge.eq_of_nhds
  have hi : i = j := congrArg Sigma.fst hpoint
  subst j
  change Y → (A.piece i).points at g
  refine ⟨g, hg, (eq_of_heq ((Sigma.mk.inj_iff.mp hpoint).2)).symm, ?_, ?_⟩
  · have hgerm := hge.comp_tendsto (hf x).1
    filter_upwards [hgerm] with y hy
    have hy' : D.toEquiv ((onePieceHomeomorph T).symm (f y)) = ⟨i, g (f y)⟩ := hy
    have ee : D.toEquiv ((onePieceHomeomorph T).symm (f y)) = ⟨i, y⟩ :=
      (congrArg D.toEquiv ((onePieceHomeomorph T).symm_apply_apply _)).trans
        (D.toEquiv.apply_symm_apply _)
    exact (Sigma.mk.inj_iff.mp (ee.symm.trans hy')).2 |> eq_of_heq |>.symm
  · filter_upwards [hge] with y hy
    have heq := congrArg (fun p : A.manifold.Carrier => onePieceHomeomorph T (D.toEquiv.symm p)) hy
    exact heq.symm.trans (congrArg (onePieceHomeomorph T) (D.toEquiv.symm_apply_apply _))

theorem representativeNumber_eq_characteristicNumber_conditional
    (naturality : tangentClass_localDiffeomorphism_type.{0}) :
    representativeNumber_eq_characteristicNumber_type := by
  intro d a Y _ T hT A D lam
  let (i : Fin A.count) := (A.piece i).topology
  let HT : Y ≃ₜ A.manifold.Carrier := (onePieceHomeomorph T).symm.trans D.toHomeomorph
  let f (i : Fin A.count) : C((A.piece i).points, Y) :=
    ⟨fun x => HT.symm ⟨i, x⟩, HT.symm.continuous.comp continuous_sigmaMk⟩
  have hf (i : Fin A.count) : IsOpenEmbedding (f i) :=
    HT.symm.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
  have hdisj : Pairwise (fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx⟩ ⟨z, hz⟩
    exact hij (congrArg Sigma.fst (HT.symm.injective (hx.trans hz.symm)))
  have hcover (y : Y) : ∃ i, y ∈ Set.range (f i) :=
    ⟨(HT y).1, (HT y).2, HT.symm_apply_apply y⟩
  let := T.topologicalManifold.hausdorff
  symm
  exact characteristicNumber_sum_openEmbeddings naturality T hT (fun i => (A.piece i).atlas)
    (fun i => (A.piece i).closed) f hf hdisj hcover
    (fun i => localDiffeomorphism_of_piece T A D i) lam


open JointGeometry.Smooth (boundary HasInducedBoundaryCharts)
open JointGeometry.Homology.Specs (HC cohomologyFunctor)
open P202Specs.RelativeFundamentalClass (boundaryPair)

private theorem representativeNumber_bordant_of_boundary_extension
    (naturality : tangentClass_localDiffeomorphism_type.{0})
    (hExtension : boundaryExtension_type)
    {d : ℕ} (lam : Nat.Partition d) (A B : Representative d)
    (h : bordantValue A B) : representativeNumber_conditional lam A = representativeNumber_conditional lam B := by
  obtain ⟨W, t, a, S, hc, T, _, hind, ⟨D⟩⟩ := h
  let _ : TopologicalSpace W := t
  let _ : CompactSpace W := hc
  have hT : IsClosedManifold T :=
    ⟨JointGeometry.Smooth.boundaryCompact S,
      SmoothManifolds.intrinsicBoundary_euclidean T⟩
  obtain ⟨c, he⟩ := hExtension S T hind lam
  have hzero := characteristicNumber_eq_zero_of_boundary_extension S T hT lam c he
  have hD : (onePiece T).Diffeomorph (sumValue A B).manifold := by
    rw [JointGeometry.Bordism.sumManifold]
    exact D
  have hsum : representativeNumber_conditional lam A + representativeNumber_conditional lam B = 0 :=
    (representativeNumber_sum lam A B).symm.trans
      ((representativeNumber_eq_characteristicNumber_conditional naturality T hT (sumValue A B) hD lam).trans hzero)
  rw [← ZMod.neg_eq_self_mod_two (representativeNumber_conditional lam B)]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Boundary vanishing makes the coded representative number descend to
a linear map with the required value on every quotient generator. -/
theorem representativeNumber_descends_of_boundary_extension_conditional
    (naturality : tangentClass_localDiffeomorphism_type.{0}) :
    representativeNumber_descends_of_boundary_extension_type := by
  intro hExtension d lam G V hzero hadd
  exact linear_of_bordism_evaluation hzero hadd (representativeNumber_conditional lam)
    (representativeNumber_bordant_of_boundary_extension naturality hExtension lam)
    (representativeNumber_empty lam) (representativeNumber_sum lam)

/-- Specialize the quotient evaluation to ordinary manifolds with small carriers. -/
theorem bordismFunctional_of_boundary_extension_conditional
    (naturality : tangentClass_localDiffeomorphism_type.{0}) :
    bordismFunctional_of_boundary_extension_type := by
  intro hExtension d lam G V hzero hadd
  obtain ⟨L, hL⟩ :=
    representativeNumber_descends_of_boundary_extension_conditional naturality
      hExtension d lam G hzero hadd
  refine ⟨L, ?_⟩
  intro a M _ S hS A hD
  obtain ⟨D⟩ := hD
  exact (hL A).trans
    (representativeNumber_eq_characteristicNumber_conditional naturality S hS A D lam)

end Bordism

end

end JointGeometry.Characteristic.SmallDescent

theorem _root_.«JointGeometry».«Characteristic».«SmallDescent».«bordismFunctional_of_boundary_extension» : _root_.«JointGeometry».«Characteristic».«SmallDescentSpecs».«bordismFunctional_of_boundary_extension_type» :=
  @_root_.«JointGeometry».«Characteristic».«SmallDescent».«bordismFunctional_of_boundary_extension_conditional» (@_root_.«JointGeometry».«Characteristic».«BundleAlgebra».«tangentClass_localDiffeomorphism».{0})
noncomputable def _root_.«JointGeometry».«Characteristic».«SmallDescent».«representativeNumber» : _root_.«JointGeometry».«Characteristic».«SmallDescentSpecs».«representativeNumber_type» :=
  @_root_.«JointGeometry».«Characteristic».«SmallDescent».«representativeNumber_conditional»
theorem _root_.«JointGeometry».«Characteristic».«SmallDescent».«representativeNumber_descends_of_boundary_extension» : _root_.«JointGeometry».«Characteristic».«SmallDescentSpecs».«representativeNumber_descends_of_boundary_extension_type» :=
  @_root_.«JointGeometry».«Characteristic».«SmallDescent».«representativeNumber_descends_of_boundary_extension_conditional» (@_root_.«JointGeometry».«Characteristic».«BundleAlgebra».«tangentClass_localDiffeomorphism».{0})
theorem _root_.«JointGeometry».«Characteristic».«SmallDescent».«representativeNumber_eq_characteristicNumber» : _root_.«JointGeometry».«Characteristic».«SmallDescentSpecs».«representativeNumber_eq_characteristicNumber_type» :=
  @_root_.«JointGeometry».«Characteristic».«SmallDescent».«representativeNumber_eq_characteristicNumber_conditional» (@_root_.«JointGeometry».«Characteristic».«BundleAlgebra».«tangentClass_localDiffeomorphism».{0})
