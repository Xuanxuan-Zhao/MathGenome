import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Covers
import MathGenome.Internal.AlgebraCore.P103.Ch01.BalancedTensor
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularComparison
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Homology.QuasiIso

/-! The cover is acted on from the left. The coefficient module is a right
module, so it is tensored in the first argument of the balanced tensor. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.Topology P202.Cellular
open scoped MonoidAlgebra

universe u v w

namespace KTheoryFoundations.CoverHomologySpec

section Linearization
variable {Q : Type u} [Group Q]
variable {V W : ModuleCat.{v} ℤ}

def endLinear (V : ModuleCat.{v} ℤ) : End V →* Module.End ℤ V where
  toFun f := f.asHom.hom
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev representation (a : Q →* End V) : Representation ℤ Q V :=
  (endLinear V).comp a

instance (a : Q →* End V) : AddCommGroup (representation a).asModule :=
  inferInstanceAs (AddCommGroup V)

def representedModule (a : Q →* End V) : ModuleCat.{v} ℤ[Q] :=
  ModuleCat.of ℤ[Q] (representation a).asModule

@[simp] lemma represented_smul_group (a : Q →* End V) (q : Q)
    (x : representedModule a) :
    (MonoidAlgebra.of ℤ Q q • x : representedModule a) = (a q).asHom x :=
  (representation a).asModuleEquiv_map_smul _ _ |>.trans
    (congrFun (congrArg DFunLike.coe ((representation a).asAlgebraHom_of q)) x)

def representedMap {a : Q →* End V} {b : Q →* End W} (f : V ⟶ W)
    (h : ∀ q, (a q).asHom ≫ f = f ≫ (b q).asHom) :
    representedModule a ⟶ representedModule b :=
  ModuleCat.ofHom (X := representedModule a) (Y := representedModule b) {
    toAddHom := f.hom.toAddHom
    map_smul' := fun r x => by
      change f.hom ((representation a).asAlgebraHom r x) =
        (representation b).asAlgebraHom r (f.hom x)
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs]
      | single q z =>
        simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply]
        rw [f.hom.map_smul]
        congr 1
        exact congrArg (fun t : V ⟶ W => t.hom x) (h q) }

section Complex
variable {ι : Type*} {c : ComplexShape ι}
variable {K L : HomologicalComplex (ModuleCat.{v} ℤ) c}

abbrev degreeAction (a : Q →* End K) (i : ι) :=
  (Functor.mapEnd K (HomologicalComplex.eval _ c i)).comp a

/-- Apply the given action in each degree without changing the differential. -/
def representedComplex (a : Q →* End K) :
    HomologicalComplex (ModuleCat.{v} ℤ[Q]) c where
  X i := representedModule (degreeAction a i)
  d i j := representedMap (K.d i j) (fun q => (a q).asHom.comm i j)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : K.X i ⟶ K.X j => f x) (K.shape i j h)
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : K.X i ⟶ K.X k => f x) (K.d_comp_d i j k)

def representedChainMap {a : Q →* End K} {b : Q →* End L}
    (f : K ⟶ L) (h : ∀ q, (a q).asHom ≫ f = f ≫ (b q).asHom) :
    representedComplex a ⟶ representedComplex b where
  f i := representedMap (f.f i) (fun q => by exact congrArg (fun g : K ⟶ L => g.f i) (h q))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun g : K.X i ⟶ L.X j => g x) (f.comm i j)

end Complex
end Linearization

section Singular
variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)

/-- The relative subspace upstairs is the full inverse image. -/
def liftedPair (A : Set Y) : Pair.{v} :=
  ⟨E, p ⁻¹' A⟩

/-- A fixed identification of the deck group with Q acts freely and transitively
on each fiber of a connected regular covering. -/
def IsRegular : Prop :=
  Covering p ∧ ∀ y (x x' : Fiber p y), ∃! q : Q, deckFiber p y (a q) x = x'

def liftedPairAction (A : Set Y) : Q →* End (liftedPair p A) where
  toFun q := End.of {
    map := TopCat.ofHom ⟨(a q).val, (a q).val.continuous⟩
    mapsTo e h := show p ((a q).val e) ∈ A from (show p ((a q).val e) = p e from congrFun (a q).property e).symm ▸ h }
  map_one' := by
    rw [map_one]
    rfl
  map_mul' q r := by
    rw [map_mul]
    rfl

abbrev integralRelativeFunctor : Pair.{v} ⥤ ChainComplex (ModuleCat.{v} ℤ) ℤ :=
  relativeFunctor (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ)

/-- Relative singular chains of the cover as left modules over the group ring. -/
def singularChains (A : Set Y) : ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ :=
  representedComplex ((Functor.mapEnd (liftedPair p A) integralRelativeFunctor).comp (liftedPairAction p a A))

def stagePair (S A : Set Y) : Pair.{v} :=
  ⟨TopCat.of (p ⁻¹' S : Set E), {x | p x.val ∈ A}⟩

lemma deck_projection (d : deck p) (e : E) : p (d.val e) = p e :=
  congrFun d.property e

def preimageDeck (S : Set Y) (d : deck p) :
    C((p ⁻¹' S : Set E), (p ⁻¹' S : Set E)) where
  toFun := fun (e : (p ⁻¹' S : Set E)) =>
    ⟨d.val e.val, (congrArg (fun y => y ∈ S) (deck_projection p d e.val)).mpr e.property⟩
  continuous_toFun := (d.val.continuous.comp continuous_subtype_val).subtype_mk _

def stageDeck (S A : Set Y) (d : deck p) : End (stagePair p S A) :=
  End.of {
    map := TopCat.ofHom (preimageDeck p S d)
    mapsTo e h := by
      change p (d.val e.val) ∈ A
      rw [deck_projection p d]
      exact h }

def stageAction (S A : Set Y) : Q →* End (stagePair p S A) where
  toFun q := stageDeck p S A (a q)
  map_one' := by
    rw [map_one]
    rfl
  map_mul' q r := by
    rw [map_mul]
    rfl

def stageChains (S A : Set Y) : ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ :=
  representedComplex ((Functor.mapEnd (stagePair p S A) integralRelativeFunctor).comp (stageAction p a S A))

def stageInclusion {S T : Set Y} (h : S ⊆ T) (A : Set Y) :
    stagePair p S A ⟶ stagePair p T A :=
  ⟨TopCat.ofHom ⟨fun e => ⟨e.val, h e.property⟩, continuous_subtype_val.subtype_mk _⟩,
    fun _ he => he⟩

def stageToTotal (S A : Set Y) : stagePair p S A ⟶ liftedPair p A :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩, fun _ he => he⟩

def stageMap {S T : Set Y} (h : S ⊆ T) (A : Set Y) :
    stageChains p a S A ⟶ stageChains p a T A :=
  representedChainMap (integralRelativeFunctor.map (stageInclusion p h A)) (fun q => by
    change integralRelativeFunctor.map ((stageAction p a S A q).asHom) ≫
      integralRelativeFunctor.map (stageInclusion p h A) =
      integralRelativeFunctor.map (stageInclusion p h A) ≫
        integralRelativeFunctor.map ((stageAction p a T A q).asHom)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl)

def stageToTotalMap (S A : Set Y) : stageChains p a S A ⟶ singularChains p a A :=
  representedChainMap (integralRelativeFunctor.map (stageToTotal p S A)) (fun q => by
    change integralRelativeFunctor.map ((stageAction p a S A q).asHom) ≫
      integralRelativeFunctor.map (stageToTotal p S A) =
      integralRelativeFunctor.map (stageToTotal p S A) ≫
        integralRelativeFunctor.map ((liftedPairAction p a A q).asHom)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl)

end Singular

section Cellular
variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)
variable [CWStructure Y] (A : Subcomplex Y)

/-- X^(n-1) is the n-th filtration stage, with stage zero empty. -/
abbrev filtration (n : ℕ) := stageChains p a (skeletonLT Y n) A.carrier

def cellularSequence (n : ℕ) :
    ShortComplex (ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ) :=
  ShortComplex.cokernelSequence
    (stageMap p a (P202Specs.CellularChains.skeletonLT_subset Y (Nat.le_succ n)) A.carrier)

abbrev layer (n : ℕ) := (cellularSequence p a A n).X₃

/-- Take the connecting morphism for two successive stages. -/
def cellularConnecting (n : ℕ) :
    (layer p a A (n+1)).homology ((n+1 : ℕ) : ℤ) ⟶
      (cellularSequence p a A (n+1)).X₁.homology (n : ℤ) :=
  open Classical in
  if h : DegreewiseShortExact (cellularSequence p a A (n+1)) then
    connecting h ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)
  else 0

def cellularBoundary (n : ℕ) :
    (layer p a A (n+1)).homology ((n+1 : ℕ) : ℤ) ⟶
      (layer p a A n).homology (n : ℤ) :=
  cellularConnecting p a A n ≫ homologyMap (cellularSequence p a A n).g (n : ℤ)

lemma cellularBoundary_sq (n : ℕ) :
    cellularBoundary p a A (n+1) ≫ cellularBoundary p a A n = 0 := by
  have hzero :
      homologyMap (cellularSequence p a A (n+1)).g ((n+1 : ℕ) : ℤ) ≫
        cellularConnecting p a A n = 0 := by
    classical
    by_cases h : DegreewiseShortExact (cellularSequence p a A (n+1))
    · rw [cellularConnecting, dite_eq_left h]
      exact (shortExact_of_degreewise_shortExact _ h).comp_δ _ _ _
    · rw [cellularConnecting, dite_eq_right h, comp_zero]
  simp only [cellularBoundary, Category.assoc]
  rw [← Category.assoc (homologyMap (cellularSequence p a A (n+1)).g _), hzero,
    zero_comp, comp_zero]

def cellularChains : ChainComplex (ModuleCat.{v} ℤ[Q]) ℕ :=
  ChainComplex.of (fun n => (layer p a A n).homology (n : ℤ))
    (cellularBoundary p a A) (cellularBoundary_sq p a A)

end Cellular

section Tensor
open P103.BalancedTensor

variable (R : Type w) [Ring R] (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Tensor the given right module with left modules, using the actual balanced
tensor product over a potentially noncommutative ring. -/
def rightTensor : ModuleCat.{v} R ⥤ ModuleCat.{max u v} ℤ where
  obj N := ModuleCat.of ℤ (Tensor R M N)
  map f := ModuleCat.ofHom (P103.BalancedTensor.map LinearMap.id f.hom).toIntLinearMap
  map_id N := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (P103.BalancedTensor.map_id (R := R) (A := M) (B := N)) z
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (P103.BalancedTensor.map_comp
      (LinearMap.id : M →ₗ[Rᵐᵒᵖ] M) f.hom LinearMap.id g.hom) z

instance rightTensor_additive : (rightTensor.{u,v,w} R M).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (map_add_right
      (LinearMap.id : M →ₗ[Rᵐᵒᵖ] M) f.hom g.hom) z

end Tensor

section Local
variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)

abbrev regularRight : Module ℤ[Q]ᵐᵒᵖ ℤ[Q] :=
  inferInstance

def augmentation : ℤ[Q] →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ Q (1 : Q →* ℤ)).toRingHom

@[instance_reducible] def trivialRight : Module ℤ[Q]ᵐᵒᵖ ℤ :=
  Module.compHom ℤ ((augmentation (Q := Q)).fromOpposite (fun _ _ => Commute.all _ _))

variable (M : Type*) [AddCommGroup M] [Module ℤ[Q]ᵐᵒᵖ M]

/-- Local-coefficient singular chains and homology for the coefficient system
obtained from the specified cover. -/
def localSingularChains (A : Set Y) :=
  ((rightTensor ℤ[Q] M).mapHomologicalComplex (ComplexShape.down ℤ)).obj (singularChains p a A)

def localSingularHomology (A : Set Y) (n : ℤ) :=
  (localSingularChains p a M A).homology n

def localCellularChains [CWStructure Y] (A : Subcomplex Y) :=
  ((rightTensor ℤ[Q] M).mapHomologicalComplex (ComplexShape.down ℕ)).obj (cellularChains p a A)

end Local


section Comparison

open P202Specs.SingularChains P103.BalancedTensor

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)

/-- The ordinary relative singular chain class of a simplex, zero on
simplices contained in the subspace. -/
def simplexClass (P : Pair.{v}) (n : ℕ) (s : Simplex P.space n) :
    (ordinary ℤ ℤ P).X (n : ℤ) :=
  (projection (ordinaryFunctor ℤ ℤ) P).f (n : ℤ)
    ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv (Finsupp.single s 1))

/-- Projection of an actual singular simplex, across either universe. -/
def projectedSimplex (n : ℕ) (s : Simplex E n) : Simplex Y n :=
  (simplexEquiv Y n).symm (p.comp (simplexEquiv E n s))

def downstairsPair (A : Set Y) : Pair.{u} := ⟨Y, A⟩

def regularTensorObj (R : Type w) [Ring R] (N : ModuleCat.{v} R) :
    ModuleCat.{max v w} R :=
  letI : Module R (Tensor R R N) := P103.BalancedTensor.leftModule
  ModuleCat.of R (Tensor R R N)

def regularTensor (R : Type w) [Ring R] : ModuleCat.{v} R ⥤ ModuleCat.{max v w} R where
  obj := regularTensorObj R
  map f := ModuleCat.ofHom (X := regularTensorObj R _) (Y := regularTensorObj R _)
    (mapLeftLinear LinearMap.id f.hom (fun _ _ => rfl))
  map_id N := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (P103.BalancedTensor.map_id (R := R) (A := R) (B := N)) z
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (P103.BalancedTensor.map_comp
      (LinearMap.id : R →ₗ[Rᵐᵒᵖ] R) f.hom LinearMap.id g.hom) z

instance regularTensor_additive (R : Type w) [Ring R] : (regularTensor.{v,w} R).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (map_add_right
      (LinearMap.id : R →ₗ[Rᵐᵒᵖ] R) f.hom g.hom) z

/-- Forgetting the group-ring scalar retains the actual integral chains,
and the group-ring basis element acts by the corresponding deck map. -/
def IntegralCoverComparison : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p) (A : Set Y),
    ∃ e : ((ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).mapHomologicalComplex
        (ComplexShape.down ℤ)).obj (singularChains p a A) ≅ ordinary ℤ ℤ (liftedPair p A),
      ∀ i (q : Q) (x : (singularChains p a A).X i),
        e.hom.f i (MonoidAlgebra.of ℤ Q q • x : (singularChains p a A).X i) =
          (integralRelativeFunctor.map ((liftedPairAction p a A q).asHom)).f i (e.hom.f i x)

/-- The regular comparison intertwines the residual left group-ring action
on the first factor with the deck action on the cover. -/
def RegularComparison : Prop :=
  ∀ (Q : Type w) [Group Q], ∀ {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} ℤ[Q]) c),
    ∃ e : ((regularTensor ℤ[Q]).mapHomologicalComplex c).obj K ≅
        ((ModuleCat.uliftFunctor.{w,v} ℤ[Q]).mapHomologicalComplex c).obj K,
      ∀ i (r : ℤ[Q]) (x : K.X i), e.hom.f i (tmul ℤ[Q] r x) = ULift.up (r • x)

/-- With augmentation coefficients the comparison is induced by projection
of singular simplices to the base. -/
def TrivialComparison : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p), IsRegular p a → ∀ A : Set Y,
    letI := trivialRight (Q := Q)
    ∃ e : ((ModuleCat.uliftFunctor.{u,v} ℤ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (localSingularChains p a ℤ A) ≅
      ((ModuleCat.uliftFunctor.{v,u} ℤ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (ordinary ℤ ℤ (downstairsPair A)),
      ∀ (n : ℕ) (s : Simplex E n),
        e.hom.f (n : ℤ) (ULift.up (tmul ℤ[Q] (1 : ℤ) (simplexClass (liftedPair p A) n s :
          (singularChains p a A).X (n : ℤ)))) =
          ULift.up (simplexClass (downstairsPair A) n (projectedSimplex p n s))

/-- A singular simplex outside the subspace downstairs has a torsor of
lifts outside the inverse-image subspace. -/
def SimplexLifts : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p), IsRegular p a → ∀ (n : ℕ),
    Function.Surjective (projectedSimplex p n) ∧
    ∀ (s t : Simplex E n), projectedSimplex p n s = projectedSimplex p n t →
      ∃! q : Q, simplexEquiv E n t =
        (⟨(a q).val, (a q).val.continuous⟩ : C(E, E)).comp (simplexEquiv E n s)

def SingularFree : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p), IsRegular p a →
    ∀ (A : Set Y) (n : ℕ),
      ∃ b : Module.Basis (Outside (downstairsPair A) n) ℤ[Q]
          ((singularChains p a A).X (n : ℤ)),
        ∀ s, ∃ t : Simplex E n, projectedSimplex p n t = s.val ∧
          b s = simplexClass (liftedPair p A) n t

variable [CWStructure Y]

def CellularExact : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p)
    [CWStructure Y] (A : Subcomplex Y) (n : ℕ),
      DegreewiseShortExact (cellularSequence p a A n)

/-- A lift of a characteristic disk maps the whole disk into the lifted skeleton. -/
def characteristicToStage (p : C(E, Y)) (A : Subcomplex Y)
    (n : ℕ) (c : Cell Y n) (L : C(Disk n, E))
    (hL : p.comp L = characteristic Y n c) :
    (P202Specs.CellularChains.referenceDiskPair.{v} n).space ⟶
      (stagePair p (skeletonLT Y (n+1)) A.carrier).space :=
  let f : C(ULift.{v} (Disk n), (p ⁻¹' skeletonLT Y (n + 1) : Set E)) := {
    toFun := fun (z : ULift.{v} (Disk n)) =>
      ⟨L z.down, (congrArg (fun y => y ∈ skeletonLT Y (n+1))
        (congrArg (fun f : C(Disk n, Y) => f z.down) hL)).mpr
        (diskToSkeleton Y CWStructure.boundary_lands n c z.down).property⟩
    continuous_toFun := (L.continuous.comp continuous_uliftDown).subtype_mk _ }
  TopCat.ofHom f

/-- The relative disk map is prescribed on the actual singular chains of the disk.
The image of every representative of the disk class has the specified class
in the equivariant skeletal layer. -/
def IsCharacteristicClass (A : Subcomplex Y) (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c)
    (ω : relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{v} n) (n : ℤ))
    (x : (cellularChains p a A).X n) : Prop :=
  let D := P202Specs.CellularChains.referenceDiskPair.{v} n
  let K := ordinary ℤ ℤ D
  let U := (ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).mapHomologicalComplex (ComplexShape.down ℤ)
  ∃ F : K ⟶ U.obj (layer p a A n),
    (∀ i (z : (ordinaryComplex ℤ ℤ D.space).X i),
      F.f i ((projection (ordinaryFunctor ℤ ℤ) D).f i z) =
        (cellularSequence p a A n).g.f i
          ((projection (ordinaryFunctor ℤ ℤ) (stagePair p (skeletonLT Y (n+1)) A.carrier)).f i
            (((ordinaryFunctor ℤ ℤ).map (characteristicToStage p A n c L hL)).f i z))) ∧
    ∀ z : K.cycles (n : ℤ), K.homologyπ (n : ℤ) z = ω →
      ∃ z' : (layer p a A n).cycles (n : ℤ),
        (layer p a A n).iCycles (n : ℤ) z' = F.f (n : ℤ) (K.iCycles (n : ℤ) z) ∧
        (layer p a A n).homologyπ (n : ℤ) z' = x

def CellularLayers : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p), IsRegular p a →
    ∀ [CWStructure Y] (A : Subcomplex Y) (n : ℕ),
      (∀ g : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{v} n) (n : ℤ),
        ∀ L : {c : Cell Y n // c ∉ A.cells n} → C(Disk n, E),
        ∀ hL : ∀ c, p.comp (L c) = characteristic Y n c.val,
        ∃ b : Module.Basis {c : Cell Y n // c ∉ A.cells n} ℤ[Q]
            ((cellularChains p a A).X n),
          ∀ c, IsCharacteristicClass p a A n c.val (L c) (hL c) (g 1) (b c)) ∧
      (∃ L : {c : Cell Y n // c ∉ A.cells n} → C(Disk n, E),
        ∀ c, p.comp (L c) = characteristic Y n c.val) ∧
      ∀ j : ℤ, j ≠ (n : ℤ) → IsZero ((layer p a A n).homology j)

abbrev cellularIntegralGraded (A : Subcomplex Y) :=
  (cellularChains p a A).extend (degreeEmbedding 0)

abbrev cellularDegreeIso (A : Subcomplex Y) (n : ℕ) :
    (cellularIntegralGraded p a A).X (n : ℤ) ≅ (cellularChains p a A).X n :=
  (cellularChains p a A).extendXIso (degreeEmbedding 0) (by
    change (0 : ℤ) + (n : ℤ) = n
    simp)

def localCellularChainsInt (A : Subcomplex Y) (M : Type*) [AddCommGroup M]
    [Module ℤ[Q]ᵐᵒᵖ M] :=
  ((rightTensor ℤ[Q] M).mapHomologicalComplex (ComplexShape.down ℤ)).obj
    (cellularIntegralGraded p a A)

/-- A cellular-to-singular comparison uses the actual filtration. In degree
n its associated graded sends each cellular class to a representative of
that class in the singular chains of the lifted skeleton. The same map works
after tensoring with every right module. -/
def LocalComparison : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p), IsRegular p a →
    ∀ [CWStructure Y] (A : Subcomplex Y),
    ∃ F : cellularIntegralGraded p a A ⟶ singularChains p a A.carrier,
      (∀ n : ℕ, ∃ lift : (cellularChains p a A).X n ⟶
          (filtration p a A (n + 1)).X (n : ℤ),
        F.f (n : ℤ) = (cellularDegreeIso p a A n).hom ≫ lift ≫
          (stageToTotalMap p a (skeletonLT Y (n + 1)) A.carrier).f (n : ℤ) ∧
        ∃ z : (cellularChains p a A).X n ⟶ (layer p a A n).cycles (n : ℤ),
          z ≫ (layer p a A n).iCycles (n : ℤ) =
            lift ≫ (cellularSequence p a A n).g.f (n : ℤ) ∧
          z ≫ (layer p a A n).homologyπ (n : ℤ) = 𝟙 _) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module ℤ[Q]ᵐᵒᵖ M],
        QuasiIso (((rightTensor ℤ[Q] M).mapHomologicalComplex (ComplexShape.down ℤ)).map F)

def LocalHomologyComparison : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p), IsRegular p a →
    ∀ [CWStructure Y] (A : Subcomplex Y) (M : Type*) [AddCommGroup M]
      [Module ℤ[Q]ᵐᵒᵖ M] (n : ℤ),
      Nonempty ((localCellularChainsInt p a A M).homology n ≅ localSingularHomology p a M A.carrier n)

end Comparison

section Types

set_option linter.checkUnivs false

def liftedPairType := type_of% (@liftedPair)
def IsRegularType := type_of% (@IsRegular)
def singularChainsType := type_of% (@singularChains)
def stageChainsType := type_of% (@stageChains)
def stageMapType := type_of% (@stageMap)
def stageToTotalMapType := type_of% (@stageToTotalMap)
def cellularSequenceType := type_of% (@cellularSequence)
def cellularChainsType := type_of% (@cellularChains)
def cellularBoundaryType := type_of% (@cellularBoundary)
def regularTensorType := type_of% (@regularTensor)
def trivialRightType := type_of% (@trivialRight)
def rightTensorType := type_of% (@rightTensor)
def localSingularChainsType := type_of% (@localSingularChains)
def localSingularHomologyType := type_of% (@localSingularHomology)
def localCellularChainsIntType := type_of% (@localCellularChainsInt)
def localCellularChainsType := type_of% (@localCellularChains)

end Types
end KTheoryFoundations.CoverHomologySpec
