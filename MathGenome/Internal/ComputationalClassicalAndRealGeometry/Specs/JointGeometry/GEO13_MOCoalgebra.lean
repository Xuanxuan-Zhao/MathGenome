import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OperationCoproduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FieldProducts
import Mathlib.Algebra.Module.ZMod

noncomputable section

open CategoryTheory Opposite
open scoped DirectSum TensorProduct

namespace JointGeometry.MOCoalgebra.Specs

open Spectra.Specs MO.Specs UniversalBundle
open Homology.Specs (reducedHC)
open EMSpaces.Specs (F₂)
open SpaceCofibers.Specs (pullback)
open MOClasses.Specs (stageCohomology evaluate stableThomSpectrum IsStageComparison
  IsThomComparison pointPairToReduced)
open StableExact.Specs (Cohomology)
open P202Specs.AlexanderWhitney (Diagonal)

abbrev T := finiteThomStage
abbrev Reduced (X : BasedSpace.{0}) (k : ℤ) := reducedHC F₂ X.space k
abbrev StagePair (n m N L : ℕ) := smash (T n N) (T m L)

def smashClass {X Y : BasedSpace.{0}} (x : X) (y : Y) : smash X Y := Quot.mk _ (x, y)

/-- The spectrum and normalized comparison used for all finite evaluations. -/
structure StableModel where
  D : EM.Specs.Family.{0}
  S : EM.Specs.ShiftModel.{0}
  c : EM.Specs.Comparison D
  maps : StructureMaps
  convenient : convenientStages (thomSpectrum maps)
  preadditive : Preadditive stableCategory.{0}
  module : letI := preadditive
    ∀ q : ℤ, Module F₂ (Cohomology (stableThomSpectrum maps convenient) (EM.Specs.spectrum D) q)
  b : ∀ n q, Cohomology
    (Telescope.Specs.approximation (stableThomSpectrum maps convenient) n)
      (EM.Specs.spectrum D) q ≃ stageCohomology n q
  thom : ∀ n d : ℕ, P202Specs.CupProduct.H F₂ (MOClasses.Specs.base n) d ≃ₗ[F₂]
    stageCohomology n d
  u : Cohomology (stableThomSpectrum maps convenient) (EM.Specs.spectrum D) 0
  geometricStructure : UsesLineStabilization maps
  ordinary : EM.Specs.IsOrdinaryComparison D c
  normalized : IsStageComparison (stableThomSpectrum maps convenient) D S c b
  additive : letI := preadditive
    ∀ n q x y, b n q (x + y) = b n q x + b n q y
  thomNormalized : ∀ n, IsThomComparison n (thom n)
  uNormalized : ∀ n, b n 0 (evaluate (stableThomSpectrum maps convenient)
    (EM.Specs.spectrum D) n 0 u) = thom n 0 (Flags.Specs.cohomologyUnit (MOClasses.Specs.base n))
  negative : ∀ q : ℤ, q < 0 →
    Subsingleton (Cohomology (stableThomSpectrum maps convenient) (EM.Specs.spectrum D) q)

abbrev StableModel.E (W : StableModel) := stableThomSpectrum W.maps W.convenient
abbrev StableModel.M (W : StableModel) (q : ℤ) := Cohomology W.E (EM.Specs.spectrum W.D) q

instance (W : StableModel) (q : ℤ) : AddCommGroup (W.M q) :=
  letI := W.preadditive
  inferInstance

instance (W : StableModel) (q : ℤ) : Module F₂ (W.M q) := W.module q

abbrev Grade (W : StableModel) (q : ℕ) := W.M (q : ℤ)
abbrev Total (W : StableModel) := ⨁ q : ℕ, Grade W q

def incl (W : StableModel) (q : ℕ) : Grade W q →ₗ[F₂] Total W :=
  DirectSum.lof F₂ ℕ (Grade W) q

abbrev TensorDegree (W : StableModel) (q : ℕ) :=
  ⨁ i : Diagonal q, (Grade W i.val.1 ⊗[F₂] Grade W i.val.2)

def inclTensor (W : StableModel) (q : ℕ) :
    TensorDegree W q →ₗ[F₂] Total W ⊗[F₂] Total W :=
  DirectSum.toModule F₂ _ _ fun i => TensorProduct.map (incl W i.val.1) (incl W i.val.2)

/-- Geometrically specified maps and the tests identifying them on representatives. -/
def IsFiniteInclusion (n N : ℕ) (f : BasedMap (T n N) (thomStage n)) : Prop :=
  ∀ x, f x = finiteToUniversalThom n N x

def IsAmbientInclusion (n N : ℕ) (f : BasedMap (T n N) (T n (N + 1))) : Prop :=
  ∀ x, f x = includeThom n N x

def IsFiniteStructure (n N : ℕ)
    (f : BasedMap (suspension (T n N)) (T (n + 1) (1 + N))) : Prop :=
  ∀ t p, f (suspMk (T n N) t (diskClass onSphere p)) =
    stabilizeThom n N (diskClass _ (lineParameter t, p))

def IsBlockMap (n m N L : ℕ)
    (β : BasedMap (StagePair n m N L) (T (n + m) (N + L))) : Prop :=
  ∃ e : ThomProduct n m (Fin N) (Fin L) ≃ₜ StagePair n m N L,
    e (basepoint _) = (StagePair n m N L).point ∧
    (∀ p q, e (diskClass _ (p, q)) = smashClass (diskClass onSphere p) (diskClass onSphere q)) ∧
    (∀ p q, β (e (diskClass _ (p, q))) = diskClass onSphere (productDisk p q))

/-- A specified class restricts by stable precomposition, the normalized comparison,
and pullback along the inclusion of the finite Thom space. -/
def restriction (W : StableModel) (n N : ℕ) (q : ℤ)
    (f : BasedMap (T n N) (thomStage n)) (x : W.M q) : Reduced (T n N) (n + q) :=
  pullback F₂ ((n : ℤ) + q) f (W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x))

/-- Suspension in the chosen ordinary cohomology model, transported to the
underlying based space of its CW realization. -/
def IsSuspension (W : StableModel) (X : BasedSpace.{0}) (k : ℤ)
    (s : Reduced X k ≃ₗ[F₂] Reduced (suspension X) (k + 1)) : Prop :=
  ∃ (C : BasedCW.{0}) (h : C.toBasedSpace = X), ∀ x : Reduced C.toBasedSpace k,
    s (cast (congrArg (fun Y : BasedSpace.{0} => (Reduced Y k : Type)) h) x) =
      cast (congrArg (fun Y : BasedSpace.{0} => (Reduced (suspension Y) (k + 1) : Type)) h)
        ((W.D.suspensionIso C k).hom x)

structure Restrictions (W : StableModel) where
  finite : ∀ n N, BasedMap (T n N) (thomStage n)
  finite_eq : ∀ n N, IsFiniteInclusion n N (finite n N)
  ambient : ∀ n N, BasedMap (T n N) (T n (N + 1))
  ambient_eq : ∀ n N, IsAmbientInclusion n N (ambient n N)
  structureMap : ∀ n N, BasedMap (suspension (T n N)) (T (n + 1) (1 + N))
  structure_eq : ∀ n N, IsFiniteStructure n N (structureMap n N)
  r : ∀ n N (q : ℤ), W.M q →ₗ[F₂] Reduced (T n N) ((n : ℤ) + q)
  evaluation : ∀ n N q x, r n N q x = restriction W n N q (finite n N) x
  ambientNatural : ∀ n N q x,
    pullback F₂ _ (ambient n N) (r n (N + 1) q x) = r n N q x
  suspensionNatural : ∀ n N q, ∃ s, IsSuspension W (T n N) ((n : ℤ) + q) s ∧
    ∀ x, s (r n N q x) = pullback F₂ _ (structureMap n N)
      (cast (congrArg (fun k : ℤ => (Reduced (T (n + 1) (1 + N)) k : Type))
        (show ((n + 1 : ℕ) : ℤ) + q = (n : ℤ) + q + 1 by omega)) (r (n + 1) (1 + N) q x))

abbrev p202Space (X : BasedSpace.{0}) : P202Specs.WedgeHomology.BasedSpace.{0} :=
  ⟨X.space, X.point⟩

abbrev wedgePair (X Y : BasedSpace.{0}) :=
  FieldProducts.Specs.wedgePair (p202Space X) (p202Space Y)

open P202Specs.GoodPairQuotient (quotientPair quotientPairMap quotientProjection)
open Homology.Specs (HCR relativeCohomologyFunctor cohomologyCross)
open FieldProducts.Specs (forget)

structure ExteriorProducts where
  smashComparison : ∀ n m N L,
    (quotientPair (wedgePair (T n N) (T m L))).space ≃ₜ StagePair n m N L
  onPairs : ∀ n m N L (p : T n N × T m L),
    smashComparison n m N L (quotientProjection (wedgePair (T n N) (T m L)) p) =
      smashClass p.1 p.2
  cross : ∀ n m N L p q : ℕ,
    Reduced (T n N) p →ₗ[F₂] Reduced (T m L) q →ₗ[F₂]
      Reduced (StagePair n m N L) ((p + q : ℕ) : ℤ)
  normalized : ∀ n m N L (p q : ℕ)
    (a : HCR F₂ (MOClasses.Specs.pointPair (T n N)) p)
    (b : HCR F₂ (MOClasses.Specs.pointPair (T m L)) q),
    let P := wedgePair (T n N) (T m L)
    let Q := quotientPair P
    ∃ y : HCR F₂ Q (p + q : ℕ),
        ((Homology.Specs.reducedCohomologyFunctor F₂ ((p + q : ℕ) : ℤ)).map
          (@TopCat.isoOfHomeo Q.space (StagePair n m N L).space
            (smashComparison n m N L)).hom.op)
          (cross n m N L p q (pointPairToReduced _ _ a) (pointPairToReduced _ _ b)) =
        HomologicalComplex.homologyMap
          ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
            (P202Specs.RelativeSingularChains.projection
              (P202Specs.SingularChains.reducedFunctor F₂ F₂) Q ≫
              (P202.GoodPairQuotient.relativeComparison F₂ Q).hom).op)
          ((p + q : ℕ) : ℤ) y ∧
      forget F₂ P (p + q)
        ((relativeCohomologyFunctor F₂ ((p + q : ℕ) : ℤ)).map (quotientPairMap P).op y) =
        cohomologyCross F₂ (T n N).space (T m L).space p q
          (forget F₂ (MOClasses.Specs.pointPair (T n N)) p a)
          (forget F₂ (MOClasses.Specs.pointPair (T m L)) q b)

def degreeCast (X : BasedSpace.{0}) {p q : ℤ} (h : p = q) : Reduced X p →ₗ[F₂] Reduced X q :=
  (eqToHom (congrArg (Reduced X) h)).hom

def comparison {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (q n m N L : ℕ) :
    TensorDegree W q →ₗ[F₂] Reduced (StagePair n m N L) ((n + m + q : ℕ) : ℤ) :=
  DirectSum.toModule F₂ _ _ fun i =>
    let h : ((n + i.val.1 + (m + i.val.2) : ℕ) : ℤ) = (n + m + q : ℕ) := by
      have := i.property
      omega
    degreeCast (StagePair n m N L) h ∘ₗ
      TensorProduct.lift (e.cross n m N L (n + i.val.1) (m + i.val.2)) ∘ₗ
      TensorProduct.map
        (degreeCast (T n N) (Nat.cast_add n i.val.1).symm ∘ₗ r.r n N i.val.1)
        (degreeCast (T m L) (Nat.cast_add m i.val.2).symm ∘ₗ r.r m L i.val.2)

def InStableRange {W : StableModel} (r : Restrictions W) (e : ExteriorProducts) : Prop :=
  ∀ q : ℕ, ∃ k : ℕ, ∀ n m : ℕ, k ≤ n → k ≤ m →
    ∃ B C : ℕ, ∀ N L : ℕ, B ≤ N → C ≤ L →
      Function.Bijective (comparison r e q n m N L)

def DetectsTensors {W : StableModel} (r : Restrictions W) (e : ExteriorProducts) : Prop :=
  ∀ q (x y : TensorDegree W q), (∀ n m N L, comparison r e q n m N L x =
    comparison r e q n m N L y) → x = y

def blockPullback {W : StableModel} (r : Restrictions W)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (q n m N L : ℕ) (x : Grade W q) :
    Reduced (StagePair n m N L) ((n + m + q : ℕ) : ℤ) :=
  pullback F₂ _ (β n m N L)
    (degreeCast (T (n + m) (N + L)) (by push_cast; rfl) (r.r (n + m) (N + L) q x))

/-- The two maps induced by based maps on the factors are specified on the
ordered pairs in the quotient. -/
def InducedSmash {X Y X' Y' : BasedSpace.{0}} (f : BasedMap X X') (g : BasedMap Y Y')
    (h : BasedMap (smash X Y) (smash X' Y')) : Prop :=
  ∀ x y, h (smashClass x y) = smashClass (f x) (g y)

structure BlockStages (W : StableModel) (r : Restrictions W) where
  β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L))
  geometric : ∀ n m N L, IsBlockMap n m N L (β n m N L)
  ambientLeft : ∀ n m N L, ∃ f : BasedMap (StagePair n m N L) (StagePair n m (N + 1) L),
    InducedSmash (r.ambient n N) (BasedMap.id _) f ∧
    ∀ q x, pullback F₂ _ f (blockPullback r β q n m (N + 1) L x) =
      blockPullback r β q n m N L x
  ambientRight : ∀ n m N L, ∃ f : BasedMap (StagePair n m N L) (StagePair n m N (L + 1)),
    InducedSmash (BasedMap.id _) (r.ambient m L) f ∧
    ∀ q x, pullback F₂ _ f (blockPullback r β q n m N (L + 1) x) =
      blockPullback r β q n m N L x
  suspensionLeft : ∀ n m N L,
    ∃ f : BasedMap (suspension (StagePair n m N L)) (StagePair (n + 1) m (1 + N) L),
      (∀ t x y, f (suspMk _ t (smashClass x y)) =
        smashClass (r.structureMap n N (suspMk _ t x)) y) ∧
      ∀ q, ∃ s, IsSuspension W (StagePair n m N L) ((n + m + q : ℕ) : ℤ) s ∧
        ∀ x, s (blockPullback r β q n m N L x) = pullback F₂ _ f
          (degreeCast (StagePair (n + 1) m (1 + N) L) (by omega)
            (blockPullback r β q (n + 1) m (1 + N) L x))
  suspensionRight : ∀ n m N L,
    ∃ f : BasedMap (suspension (StagePair n m N L)) (StagePair n (m + 1) N (1 + L)),
      (∀ t x y, f (suspMk _ t (smashClass x y)) =
        smashClass x (r.structureMap m L (suspMk _ t y))) ∧
      ∀ q, ∃ s, IsSuspension W (StagePair n m N L) ((n + m + q : ℕ) : ℤ) s ∧
        ∀ x, s (blockPullback r β q n m N L x) = pullback F₂ _ f
          (degreeCast (StagePair n (m + 1) N (1 + L)) (by omega)
            (blockPullback r β q n (m + 1) N (1 + L) x))

def rankZeroDisk : Disk 0 (Fin 0) :=
  ⟨zeroVector (zeroPlane (Fin 0)), by simp [squaredLength]⟩

/-- At rank zero the coefficient of the Thom class is evaluation at the
nonbasepoint of the two-point Thom space, relative to its basepoint. -/
def IsRankZeroEvaluation (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂) : Prop :=
  ∀ a : HCR F₂ (MOClasses.Specs.pointPair (T 0 0)) 0,
    (Homology.Specs.cohomologyFunctor F₂ 0).map
      (show TopCat.of Unit ⟶ (T 0 0).space from
        TopCat.ofHom ⟨fun _ => diskClass onSphere rankZeroDisk, continuous_const⟩).op
      (forget F₂ (MOClasses.Specs.pointPair (T 0 0)) 0 a) =
      v (pointPairToReduced (T 0 0) 0 a) • Flags.Specs.cohomologyUnit (TopCat.of Unit)

open EM.Specs (ShiftModel shiftedClassEquiv operationAction operationUnit)
open StableBasis.Specs (ShiftedComparison Normalized)
open HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open OperationCoproduct.Specs (Coh cohOf tensorAction)

/-- The action and Cartan coproduct of the actual graded stable maps. -/
def CompatibleAction (W : StableModel) (δ : Total W →ₗ[F₂] Total W ⊗[F₂] Total W)
    (A : AbsoluteFamily.{0}) : Prop :=
  ∃ (S : ShiftModel.{0}) (c : ShiftedComparison S W.D)
    (G : ∀ j : ℕ, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j))
    (V : ∀ j : ℕ, letI := G j; Module F₂ (OperationCoproduct.Specs.Grade S W.D j)),
    letI := G
    letI := V
    ∃ (g : DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)),
      letI := g
      let B := OperationCoproduct.Specs.Total S W.D
      ∃ b : Bialgebra F₂ B,
        letI := b
        letI : Module F₂ B := Algebra.toModule
        let ι := DirectSum.of (OperationCoproduct.Specs.Grade S W.D)
        ∃ (sq : ∀ j : ℕ, OperationCoproduct.Specs.Grade S W.D j)
          (act : B →ₐ[F₂] Module.End F₂ (Total W))
          (onSpaces : ∀ X : TopCat.{0}, B →ₐ[F₂] Module.End F₂ (Coh X))
          (cross : ∀ X Y : TopCat.{0}, Coh X ⊗[F₂] Coh Y →ₗ[F₂]
            Coh (P202Specs.AlexanderWhitney.productSpace X Y)),
          Normalized c ∧
          ι 0 (operationUnit S W.D) = 1 ∧
          (∀ p q (a : OperationCoproduct.Specs.Grade S W.D p)
              (d : OperationCoproduct.Specs.Grade S W.D q),
            ι (p + q) (cast (congrArg (StableBasis.Specs.HClass S W.D) (Nat.cast_add p q).symm)
              (operationAction S W.D a d)) = ι p a * ι q d) ∧
          (∀ q (t : F₂) a, ι q (t • a) = t • ι q a) ∧
          (∀ j, Bialgebra.comulAlgHom F₂ B (ι j (sq j)) =
            ∑ i ∈ Finset.antidiagonal j, ι i.1 (sq i.1) ⊗ₜ[F₂] ι i.2 (sq i.2)) ∧
          (∀ X n j x, onSpaces X (ι j (sq j)) (cohOf X n x) =
            cohOf X (n + j) (A X n j x)) ∧
          (∀ (X : BasedCW.{0}) (n j : ℕ) a x,
            ∃ y : Homology.Specs.HC F₂ X.space ((n+j : ℕ) : ℤ),
              onSpaces X.space (ι j a) (cohOf X.space n x) = cohOf X.space (n + j) y ∧
              Transgression.Specs.ordinaryToReduced X.space (n + j : ℕ) y =
                c X (n + j : ℕ)
                  (cast (congrArg (EM.Specs.ShiftedClass S W.D (convenientSuspensionSpectrum X))
                    (by simp [Nat.cast_add, add_comm]))
                    (operationAction S W.D a ((c X n).symm
                      (Transgression.Specs.ordinaryToReduced X.space n x))))) ∧
          (∀ X Y p q x y, cross X Y (cohOf X p x ⊗ₜ[F₂] cohOf Y q y) =
            cohOf (P202Specs.AlexanderWhitney.productSpace X Y) (p + q)
              (cohomologyCross F₂ X Y p q x y)) ∧
          (∀ X Y a z, onSpaces (P202Specs.AlexanderWhitney.productSpace X Y) a (cross X Y z) =
            cross X Y (tensorAction onSpaces X Y (Bialgebra.comulAlgHom F₂ B a) z)) ∧
          (∀ p q (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
            act (ι p a) (incl W q x) = incl W (p + q)
              ((shiftedClassEquiv S W.D W.E (p + q : ℕ)).symm
                (cast (congrArg (EM.Specs.ShiftedClass S W.D W.E) (Nat.cast_add p q).symm)
                  (operationAction S W.D a (shiftedClassEquiv S W.D W.E q x))))) ∧
          ∀ a x, δ (act a x) = Module.endTensorEndAlgHom (R := F₂) (S := F₂) (A := F₂)
            (Algebra.TensorProduct.map act act (Bialgebra.comulAlgHom F₂ B a)) (δ x)

namespace Expected

def stableSmashKunneth : Prop :=
  ∃ (W : StableModel) (r : Restrictions W) (e : ExteriorProducts),
    InStableRange r e ∧ DetectsTensors r e

def blockCoproduct : Prop :=
  ∃ (W : StableModel) (r : Restrictions W) (e : ExteriorProducts) (β : BlockStages W r)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (C : Coalgebra F₂ (Total W)) (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂),
    InStableRange r e ∧ DetectsTensors r e ∧ IsRankZeroEvaluation v ∧
    (∀ q x n m N L, comparison r e q n m N L (Δ q x) = blockPullback r β.β q n m N L x) ∧
    (∀ q x, ∃! y : TensorDegree W q, ∀ n m N L,
      comparison r e q n m N L y = blockPullback r β.β q n m N L x) ∧
    (∀ q x, C.comul (incl W q x) = inclTensor W q (Δ q x)) ∧
    (∀ x, C.counit (incl W 0 x) = v (r.r 0 0 0 x)) ∧
    (∀ q x, C.counit (incl W (q + 1) x) = 0) ∧
    (∀ x : Grade W 0, ∃ t : F₂, x = t • W.u) ∧
    C.counit (incl W 0 W.u) = 1 ∧
    C.comul (incl W 0 W.u) = incl W 0 W.u ⊗ₜ[F₂] incl W 0 W.u ∧
    ∀ (O : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
      (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
      Coherent O → IsAlexanderWhitney (O 0) → Laws O A R U → CompatibleAction W C.comul A

end Expected
end JointGeometry.MOCoalgebra.Specs
