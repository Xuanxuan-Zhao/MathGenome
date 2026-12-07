import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.OrderedCechRoofComparison

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.OrderedCechSource
open Specs.SchemeFoundations.OrderedCechRoofComparison
open _root_.SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open _root_.SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.CechEvaluationComposition

attribute [local instance] HasDerivedCategory.standard

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]

abbrev Front (a b : ℕ) : Fin (b + 1) ↪o Fin (a + b + 1) :=
  Fin.castLEOrderEmb (by omega)

abbrev Back (a b : ℕ) : Fin (a + 1) ↪o Fin (a + b + 1) :=
  (Fin.natAddOrderEmb b).trans (Fin.castOrderIso (by omega)).toOrderEmbedding

/-- Evaluation on the overlap of the first b+1 and last a+1 indices. -/
def evaluateOnTuple (p : X ⟶ Spec A) (U : J → X.Opens) {E W : X.Modules}
    (L : LocalCoefficients E W (internalHom E W)) (a b : ℕ)
    (x : (Cech p U E).X a) (y : (Cech p U (internalHom E W)).X b)
    (t : Fin (a + b + 1) ↪o J) : Γ(W, tupleOpen U t) :=
  let front := Front a b
  let back := Back a b
  let i : tupleOpen U t ⟶ tupleOpen U (front.trans t) :=
    homOfLE (tupleOpen_le U t front)
  let j : tupleOpen U t ⟶ tupleOpen U (back.trans t) :=
    homOfLE (tupleOpen_le U t back)
  ((L.toLocal _ (y (front.trans t))).restrict i).val.apply (Over.mk (𝟙 _))
    (E.presheaf.map j.op (x (back.trans t)))

def shiftedComposition {M N P : X.Modules} (a b : ℕ)
    (f : inDerived M ⟶ (inDerived N)⟦(a : ℤ)⟧)
    (g : inDerived N ⟶ (inDerived P)⟦(b : ℤ)⟧) :
    inDerived M ⟶ (inDerived P)⟦((a + b : ℕ) : ℤ)⟧ :=
  f ≫ (shiftFunctor _ (a : ℤ)).map g ≫
    (shiftFunctorAdd' _ (b : ℤ) (a : ℤ) ((a + b : ℕ) : ℤ) (by omega)).inv.app _

abbrev H (p : X ⟶ Spec A) (F : X.Modules) (n : ℕ) :=
  (baseCohomologyValue p ⊤ n).obj F

abbrev CohomologyComparison (p : X ⟶ Spec A) (U : J → X.Opens) :=
  CoverComparison p U

/-- The cup evaluation and its normalized comparisons with derived morphisms. -/
structure EvaluationPairing (p : X ⟶ Spec A) (U : J → X.Opens)
    (e : CohomologyComparison p U) (E W : X.Modules) (hW : W.IsQuasicoherent) where
  localHom : LocalCoefficients E W (internalHom E W)
  localSource : LocalCoefficients (unit X) E E
  localTarget : LocalCoefficients (unit X) W W
  hE : E.IsQuasicoherent
  hD : (internalHom E W).IsQuasicoherent
  alpha (a : ℕ) : (Cech p U E).homology a ≃+
    (inDerived (unit X) ⟶ (inDerived E)⟦(a : ℤ)⟧)
  beta (b : ℕ) : (Cech p U (internalHom E W)).homology b ≃+
    (inDerived E ⟶ (inDerived W)⟦(b : ℤ)⟧)
  gamma (c : ℕ) : (Cech p U W).homology c ≃+
    (inDerived (unit X) ⟶ (inDerived W)⟦(c : ℤ)⟧)
  cup (a b : ℕ) : H p E a →ₗ[A] H p (internalHom E W) b →ₗ[A] H p W (a + b)
  dualTensor : tensor (dual E) W ≅ internalHom E W
  dualTensor_eq (V : X.Opens) (f : HomOn E (unit X) V) (w : Γ(W, V)) (s : Γ(E, V)) :
    (localHom.toLocal V (dualTensor.hom.app V
      (tensorSection (dual E) W V ((homToSheaf E (unit X)).app (op V) f) w))).val.apply
        (Over.mk (𝟙 V)) s = (show Γ(X, V) from f.val.apply (Over.mk (𝟙 V)) s) • w
  localHom_eq : IsInternalHomCoefficients localHom
  localSource_eq : IsUnitCoefficients localSource
  localTarget_eq : IsUnitCoefficients localTarget
  source : Nonempty (CechSource U (unit X))
  middle : Nonempty (CechSource U E)
  alpha_eq : IsClassComparison p U localSource alpha
  beta_eq : IsClassComparison p U localHom beta
  gamma_eq : IsClassComparison p U localTarget gamma
  alpha_canonical :
    ∃ S : ∀ N : X.Modules, LocalCoefficients (unit X) N N,
      S E = localSource ∧ (∀ N, IsUnitCoefficients (S N)) ∧
      ∀ I : InjectiveResolution E,
        IsCanonicalComparison p U I I (fun n ↦ S (I.cocomplex.X n)) (e E hE) alpha
  beta_canonical :
    ∃ L : ∀ N : X.Modules, LocalCoefficients E N (internalHom E N),
      L W = localHom ∧ (∀ N, IsInternalHomCoefficients (L N)) ∧
      ∃ hA : (internalHomFunctor E).Additive,
        letI := hA
        ∃ hH : (internalHomFunctor E).PreservesHomology,
        letI := hH
        ∃ hI : (internalHomFunctor E).PreservesInjectiveObjects,
        letI := hI
        ∀ I : InjectiveResolution W,
          IsCanonicalComparison p U I (mapResolution (internalHomFunctor E) I)
            (fun n ↦ L (I.cocomplex.X n)) (e _ hD) beta
  gamma_canonical :
    ∃ S : ∀ N : X.Modules, LocalCoefficients (unit X) N N,
      S W = localTarget ∧ (∀ N, IsUnitCoefficients (S N)) ∧
      ∀ I : InjectiveResolution W,
        IsCanonicalComparison p U I I (fun n ↦ S (I.cocomplex.X n)) (e W hW) gamma
  onCocycles (a b : ℕ) (x : (Cech p U E).cycles a)
      (y : (Cech p U (internalHom E W)).cycles b) :
    ∃ z : (Cech p U W).cycles (a + b),
      (∀ t, (Cech p U W).iCycles (a + b) z t =
        evaluateOnTuple p U localHom a b ((Cech p U E).iCycles a x)
          ((Cech p U (internalHom E W)).iCycles b y) t) ∧
      cup a b ((e E hE a).inv ((Cech p U E).homologyπ a x))
          ((e (internalHom E W) hD b).inv ((Cech p U (internalHom E W)).homologyπ b y)) =
        (e W hW (a + b)).inv ((Cech p U W).homologyπ (a + b) z)
  composition (a b : ℕ) (x : H p E a) (y : H p (internalHom E W) b) :
    gamma (a + b) ((e W hW (a + b)).hom (cup a b x y)) =
      shiftedComposition a b (alpha a ((e E hE a).hom x))
        (beta b ((e (internalHom E W) hD b).hom y))

/-- The cup pairing in dual-tensor coefficients, via the canonical evaluation
identification of the dual tensor product with internal Hom. -/
def EvaluationPairing.tensorCup {p : X ⟶ Spec A} {U : J → X.Opens}
    {e : CohomologyComparison p U} {E W : X.Modules} {hW : W.IsQuasicoherent}
    (P : EvaluationPairing p U e E W hW) (a b : ℕ) :
    H p E a →ₗ[A] H p (tensor (dual E) W) b →ₗ[A] H p W (a + b) :=
  (LinearMap.lcomp A (H p W (a + b)) ((baseCohomologyValue p ⊤ b).map P.dualTensor.hom).hom)
    ∘ₗ P.cup a b

/-- Characterization of the sheaf map induced by maps in the two arguments. -/
def IsHomMap {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W')
    (h : internalHom E W ⟶ internalHom E' W') : Prop :=
  ∀ (V : X.Opens) (z : HomOn E W V),
    h.app V ((homToSheaf E W).app (op V) z) =
      (homToSheaf E' W').app (op V) (postcompose g (precompose f z))

def evaluationCompositionType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) [IsSeparated p]
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens),
    (⨆ i, U i) = ⊤ → (∀ i, IsAffineOpen (U i)) →
    ∃ (e : CohomologyComparison p U)
      (P : ∀ (E W : X.Modules), IsFiniteLocallyFree E →
        ∀ hW : W.IsQuasicoherent, EvaluationPairing p U e E W hW)
      (homMap : ∀ {E E' W W' : X.Modules}, (E' ⟶ E) → (W ⟶ W') →
        (internalHom E W ⟶ internalHom E' W')),
      (∀ {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W'), IsHomMap f g (homMap f g)) ∧
      (∀ {F G : X.Modules} (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent)
        (f : F ⟶ G) (q : ℕ),
        (baseCohomologyValue p ⊤ q).map f ≫ (e G hG q).hom =
          (e F hF q).hom ≫ homologyMap ((orderedCechValue p U).map f) q) ∧
      (∀ (F : X.Modules) (hF : F.IsQuasicoherent) (I : InjectiveResolution F),
        IsResolutionComparison p U I (e F hF)) ∧
      (∀ {E W W' : X.Modules} (hE : IsFiniteLocallyFree E)
        (hW : W.IsQuasicoherent) (hW' : W'.IsQuasicoherent) (g : W ⟶ W')
        (a b : ℕ) (x : H p E a) (y : H p (internalHom E W) b),
        (baseCohomologyValue p ⊤ (a + b)).map g ((P E W hE hW).cup a b x y) =
          (P E W' hE hW').cup a b x ((baseCohomologyValue p ⊤ b).map (homMap (𝟙 E) g) y)) ∧
      (∀ {E E' W : X.Modules} (hE : IsFiniteLocallyFree E)
        (hE' : IsFiniteLocallyFree E') (hW : W.IsQuasicoherent) (f : E ⟶ E')
        (a b : ℕ) (x : H p E a) (y : H p (internalHom E' W) b),
        (P E' W hE' hW).cup a b ((baseCohomologyValue p ⊤ a).map f x) y =
          (P E W hE hW).cup a b x ((baseCohomologyValue p ⊤ b).map (homMap f (𝟙 W)) y)) ∧
      ∀ {E E' W W' : X.Modules} (hE : IsFiniteLocallyFree E) (hE' : IsFiniteLocallyFree E')
        (hW : W.IsQuasicoherent) (hW' : W'.IsQuasicoherent) (f : E' ⟶ E) (g : W ⟶ W'),
        mapTensor (mapInternalHom f (𝟙 (unit X))) g ≫ (P E' W' hE' hW').dualTensor.hom =
          (P E W hE hW).dualTensor.hom ≫ homMap f g

end Specs.SchemeFoundations.CechEvaluationComposition
