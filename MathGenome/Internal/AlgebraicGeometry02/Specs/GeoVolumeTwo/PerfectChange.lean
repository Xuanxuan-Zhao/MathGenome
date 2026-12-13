import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.DG.Yoneda
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.FlatCoinductionBaseChange
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Coinduce
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.PerfectRelativeDual
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.PerfectHomBaseChange

namespace Specs.GeoVolumeTwo
open CategoryTheory Opposite
open Specs.DerivedFormalization
open Cochains CochainTensorTransport DerivedCoinduction PerfectRelativeDual
open DerivedScalarExtension ScalarExtensionTransport PerfectComplex
open DerivedHomAdjunction DerivedHomModels DerivedHomComparisonMaps PerfectDuals
attribute [local instance] HasDerivedCategory.standard
universe u w z v

/-- Unbounded B-linear evaluation including the comparison on replacements. -/
def perfectEvaluationType : Prop :=
  ∀ {A : Type u} {B : Type w} [CommRing A] [CommRing B] (f : A →+* B),
    isPerfectValue ((qValue A).obj (algebraStalk.{u,w,v} f)) →
    let e : A ≃+* ULift.{max u w v} A := ULift.ringEquiv.symm
    let d : B ≃+* ULift.{max u w v} B := ULift.ringEquiv.symm
    ∃ (MA : AdequateModel e) (MB : AdequateModel d)
      (T : DerivedTensor.Model MB) (L : Extension d f) (G : Coinduction.{max u v} f)
      (S : ModelStability d f) (η : source f e d T L G ⟶ G.functor), IsIso η ∧
      ∀ (I P J : compValue.{max u w v} A) (a : representedUnit e ⟶ I) [QuasiIso a]
        (hI : CochainModels.isKInjectiveValue I) (hP : CochainTensor.isKFlat P)
        (j : CochainTensor.tensor I P ⟶ J) [QuasiIso j] (_ : CochainModels.isKInjectiveValue J),
        QuasiIso (targetAugmentation.{u,w,v} e MA a j) ∧
        η.app ((qValue A).obj P) ≫
            G.functor.map ((qValue A).map (targetAugmentation.{u,w,v} e MA a j)) =
          (sourceModel f e d T L G a hI P hP).hom ≫
            (qValue B).map (PerfectRelativeDual.chainComparison.{u,w,v} f d S I P J j) ≫
            DerivedCoinduction.comparison.{max u v} f G.adjunction J

/-- Underlying comparison in D(S), natural for all derived endomorphisms of B. -/
def perfectComparisonType : Prop :=
  ∀ {A : Type u} {B : Type w} {S : Type z} [CommRing A] [CommRing B] [CommRing S]
    (f : A →+* B) (g : A →+* S),
    let P := (qValue A).obj (algebraStalk.{u,w,max z v} f)
    isPerfectValue P →
    let e : A ≃+* ULift.{max u w z v} A := ULift.ringEquiv.symm
    let d : S ≃+* ULift.{max u w z v} S := ULift.ringEquiv.symm
    ∃ (MA : AdequateModel e) (MS : AdequateModel d)
      (TA : DerivedTensor.Model MA) (TS : DerivedTensor.Model MS)
      (HA : Models.{u,max u w z v} A) (HS : Models.{z,max u w z v} S)
      (cA : Closed TA HA) (cS : Closed TS HS)
      (F : MonoidalChange e d g MA MS) (L : Extension d g)
      (m : MonoidalExtension TA.toDescent TS.toDescent F L),
      ∀ M : derivedValue.{max u w z v} A,
        IsIso (evaluationComparison cA P M) ∧
        IsIso (baseChangeValue cA cS m P M) ∧
        ∀ (N : derivedValue.{max u w z v} A) (x : P ⟶ P) (y : M ⟶ N),
          L.derived.map ((rHomValue HA).map (Prod.mkHom x.op y)) ≫ baseChangeValue cA cS m P N =
            baseChangeValue cA cS m P M ≫
              (rHomValue HS).map (Prod.mkHom (L.derived.map x).op (L.derived.map y))

open FlatCoinductionBaseChange CategoryTheory.Limits

/-- Flat change identifies the regular stalk and gives a counit-compatible
comparison of unbounded coinduction functors over the ordinary tensor ring. -/
def flatRegularChangeType : Prop :=
  ∀ (A : Type u) (B : Type w) (S : Type z) [CommRing A] [CommRing B] [CommRing S]
    [Algebra A B] [Algebra A S] [Module.Flat A S],
    ∃ (_ : PreservesFiniteLimits (extend.{u,z,max u w z v} (algebraMap A S)))
      (_ : PreservesFiniteLimits (extend.{w,max w z,max u w z v} (rightMap A B S)))
      (e : RestrictionSquare.{u,w,z,v} A B S)
      (G : Coinduction.{max u w z v} (algebraMap A B))
      (G' : Coinduction.{max u w z v} (bottomMap A B S)),
      TensorFormula.{u,w,z,v} A B S e ∧ TraceCompatibility.{u,w,z,v} A B S e G G' ∧
      ∀ {T : Type (max u w z v)} [CommRing T] (d : S ≃+* T) (L : Extension d (algebraMap A S)),
        Nonempty (L.derived.obj ((qValue A).obj (algebraStalk.{u,w,max u w z v} (algebraMap A B))) ≅
          (qValue S).obj (algebraStalk.{z,max w z,max u w z v} (bottomMap A B S)))

open CochainComplex.HomComplex CochainModels

/-- Extension of graded Hom respects precomposition and evaluation on
tensor generators, with both scalars arbitrary. Taking the input to be
the unit of an algebra gives the evaluation-at-one identity. -/
def respectsGradedEvaluation {A : Type u} {S : Type z} [CommRing A] [CommRing S]
    (g : A →+* S) (R M : compValue.{max z v} A)
    (θ : (extendC g).obj (internalHomValue R M) ⟶
      internalHomValue ((extendC g).obj R) ((extendC g).obj M)) : Prop :=
  let E := extend.{u,z,max z v} g
  (∀ (n : ℤ) (x : Cochain R M n) (s : S),
    θ.f n (pure g s x) = s • x.map E) ∧
  (∀ (i j n : ℤ) (h : i + j = n) (a : Cochain R R i) (x : Cochain R M j) (s t : S),
    θ.f n (pure g (s * t) (a.comp x h)) =
      (s • a.map E).comp (θ.f j (pure g t x)) h) ∧
  ∀ (i j n : ℤ) (h : i + j = n) (r : R.X i) (x : Cochain R M j) (s t : S),
    (θ.f j (pure g t x)).v i n h (pure g s r) = pure g (t * s) (x.v i n h r)

/-- Scalar extension for a K-projective perfect model, before localization.
Compatibility holds for homogeneous operators of every degree, including
operators which do not commute with the differential. -/
def gradedHomChangeType : Prop :=
  ∀ {A : Type u} {S : Type z} [CommRing A] [CommRing S] (g : A →+* S)
    (R M : compValue.{max z v} A), R.IsKProjective →
    isPerfectValue ((qValue A).obj R) →
    let C := extendC.{u,z,max z v} g
    ∃ θ : C.obj (internalHomValue R M) ⟶ internalHomValue (C.obj R) (C.obj M),
      QuasiIso θ ∧ respectsGradedEvaluation g R M θ

/-- With a K-flat representative for the coefficients, all three
degreewise extensions in gradedHomChange compute derived extensions. -/
def perfectHomModelsType : Prop :=
  ∀ {A : Type u} {S : Type z} [CommRing A] [CommRing S] (g : A →+* S)
    (R M : compValue.{max u z v} A), R.IsKProjective →
    isPerfectValue ((qValue A).obj R) → CochainTensor.isKFlat M →
    let d : S ≃+* ULift.{max u z v} S := ULift.ringEquiv.symm
    let C := extendC.{u,z,max u z v} g
    CochainTensor.isKFlat (internalHomValue R M) ∧
    ∃ L : Extension d g, (C.obj R).IsKProjective ∧
      ∀ X : compValue.{max u z v} A, CochainTensor.isKFlat X →
        Nonempty (L.derived.obj ((qValue A).obj X) ≅ (qValue S).obj (C.obj X))

open DerivedRestriction
/-- Compare the actual right adjoint after forgetting to A and changing
scalars with Hom on any K-projective resolution of the regular stalk.
The last arrow is given by extension of homogeneous maps. -/
def coinductionChangeModelsType : Prop :=
  ∀ {A : Type u} {B : Type w} {S : Type z} [CommRing A] [CommRing B] [CommRing S]
    (f : A →+* B) (g : A →+* S),
    let K := algebraStalk.{u,w,max u w z v} f
    isPerfectValue ((qValue A).obj K) →
    let C := extendC.{u,z,max u w z v} g
    let d : S ≃+* ULift.{max u w z v} S := ULift.ringEquiv.symm
    ∃ G : Coinduction.{max u w z v} f,
      (∃ (P : compValue.{max u w z v} A) (p : P ⟶ K), P.IsKProjective ∧ QuasiIso p) ∧
      ∀ (Y : derivedValue.{max u w z v} A) (R : compValue.{max u w z v} A)
        (p : R ⟶ K), R.IsKProjective → QuasiIso p →
        ∃ (M : compValue.{max u w z v} A) (L : Extension d g)
          (θ : C.obj (internalHomValue R M) ⟶ internalHomValue (C.obj R) (C.obj M)),
          CochainTensor.isKFlat M ∧ (C.obj R).IsKProjective ∧
          Nonempty (Y ≅ (qValue A).obj M) ∧
          Nonempty (L.derived.obj Y ≅ (qValue S).obj (C.obj M)) ∧
          Nonempty (L.derived.obj ((qValue A).obj K) ≅ (qValue S).obj (C.obj R)) ∧
          QuasiIso θ ∧
          respectsGradedEvaluation g R M θ ∧
          ∃ (α : (derivedRestrictScalarsValue f).obj (G.functor.obj Y) ≅
              (qValue A).obj (internalHomValue R M))
            (β : L.derived.obj ((qValue A).obj (internalHomValue R M)) ≅
              (qValue S).obj (C.obj (internalHomValue R M))),
            IsIso (L.derived.map α.hom ≫ β.hom ≫ (qValue S).map θ)

/-- Flat specialization of DAG06. The actual mate of the scalar restriction
square is invertible on the entire unbounded category. -/
def flatPerfectMateType : Prop :=
  ∀ (A : Type u) (B : Type w) (S : Type z) [CommRing A] [CommRing B] [CommRing S]
    [Algebra A B] [Algebra A S] [Module.Flat A S],
    isPerfectValue ((qValue A).obj (algebraStalk.{u,w,max u w z v} (algebraMap A B))) →
    ∃ (_ : PreservesFiniteLimits (extend.{u,z,max u w z v} (algebraMap A S)))
      (_ : PreservesFiniteLimits (extend.{w,max w z,max u w z v} (rightMap A B S)))
      (e : RestrictionSquare.{u,w,z,v} A B S),
      TensorFormula.{u,w,z,v} A B S e ∧
      ∀ (G : Coinduction.{max u w z v} (algebraMap A B))
        (G' : Coinduction.{max u w z v} (bottomMap A B S)),
        TraceCompatibility.{u,w,z,v} A B S e G G' ∧
        IsIso (FlatCoinductionBaseChange.comparison.{u,w,z,v} A B S e G G')

namespace AlgebraChange
open _root_.DerivedFormalization
open Specs.DerivedFormalization.DG.Basic (toDGCategory)
variable {A : Type u} [CommRing A] (R : DGAlgebraModel.{u,v} A)

abbrev modules := RightDGModuleModel (toDGCategory R)
abbrev underlying : modules R ⥤ compValue.{v} A := RightDGModuleModel.eval ()
def weak : MorphismProperty (modules R) := fun _ _ f => QuasiIso ((underlying R).map f)

/-- Coinduction with its actual dg action, counit, and localization. -/
def realizes (G : compValue.{v} A ⥤ modules R) (adj : underlying R ⊣ G) : Prop :=
    (∀ M : compValue.{v} A,
      ∃ e : (underlying R).obj (G.obj M) ≅ internalHomValue (R.hom () ()) M,
        (∀ (n : ℤ) (x : ((G.obj M).complex ()).X n),
          (adj.counit.app M).f n x = (e.hom.f n x).v 0 n (zero_add n) (R.id ())) ∧
        ∀ (i j n : ℤ) (h : i + j = n) (x : ((G.obj M).complex ()).X i)
          (a : (R.hom () ()).X j) (p q : ℤ) (hp : p + n = q) (b : (R.hom () ()).X p),
          (e.hom.f n ((G.obj M).act i j n h x a)).v p q hp b =
            (e.hom.f i x).v (j+p) q (by omega) (R.comp j p (j+p) rfl a b)) ∧
    (∀ {M N : compValue.{v} A} (f : M ⟶ N), QuasiIso f → weak R (G.map f)) ∧
    ∃ (U : (weak R).Localization ⥤ derivedValue.{v} A)
      (H : derivedValue.{v} A ⥤ (weak R).Localization)
      (_ : CatCommSq (underlying R) (weak R).Q (qValue A) U)
      (_ : CatCommSq G (qValue A) (weak R).Q H),
      Nonempty (U ⊣ H)

def coinductionData : Prop :=
  ∃ (G : compValue.{v} A ⥤ modules R) (adj : underlying R ⊣ G), realizes R G adj

def dgCoinductionType : Prop :=
  ∀ {A : Type u} [CommRing A] (R : DGAlgebraModel.{u,v} A),
    (R.hom () ()).IsKProjective → coinductionData R
/-- The scalar extension of a dg algebra and of its coinduced module.
All products and module structures are specified on homogeneous tensors.
The base change map is the transpose of scalar extension of the counit. -/
def dgPerfectChangeType : Prop :=
  ∀ {A : Type u} {S : Type z} [CommRing A] [CommRing S] (g : A →+* S)
    (R : DGAlgebraModel.{u,max u z v} A),
    let K := R.hom () ()
    K.IsKProjective → isPerfectValue ((qValue A).obj K) →
    let C := extendC.{u,z,max u z v} g
    ∃ (T : DGAlgebraModel.{z,max u z v} S) (e : C.obj K ≅ T.hom () ()),
      (T.hom () ()).IsKProjective ∧
      e.hom.f 0 (pure g 1 (R.id ())) = T.id () ∧
      (∀ (i j n : ℤ) (h : i+j=n) (a : K.X i) (b : K.X j) (s t : S),
        T.comp i j n h (e.hom.f i (pure g s a)) (e.hom.f j (pure g t b)) =
          e.hom.f n (pure g (s*t) (R.comp i j n h a b))) ∧
      ∃ (G : compValue.{max u z v} A ⥤ modules R) (adj : underlying R ⊣ G)
        (H : compValue.{max u z v} S ⥤ modules T) (adj' : underlying T ⊣ H),
        realizes R G adj ∧ realizes T H adj' ∧
        ∀ M : compValue.{max u z v} A,
          ∃ (X : modules T) (b : C.obj ((underlying R).obj (G.obj M)) ≅ (underlying T).obj X),
            (∀ (i j n : ℤ) (h : i+j=n) (x : ((G.obj M).complex ()).X i) (a : K.X j) (s t : S),
              X.act i j n h (b.hom.f i (pure g s x)) (e.hom.f j (pure g t a)) =
                b.hom.f n (pure g (s*t) ((G.obj M).act i j n h x a))) ∧
            let m := adj'.homEquiv X (C.obj M) (b.inv ≫ C.map (adj.counit.app M))
            weak T m ∧ IsIso ((weak T).Q.map m)

open CoinductionComplex (restrictedRegular)
noncomputable def residue {B : Type w} [CommRing B] (f : A →+* B)
    (R : DGAlgebraModel.{u,max u w v} A)
    (p : R.hom () () ⟶ algebraStalk.{u,w,v} f) (x : (R.hom () ()).X 0) : B :=
  ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (restrictedRegular.{max u v} f)).hom (p.f 0 x)).down

/-- A multiplicative resolution. As positive terms vanish and the target
is a stalk, only degree zero can contribute a nonzero product downstairs. -/
def resolves {B : Type w} [CommRing B] (f : A →+* B)
    (R : DGAlgebraModel.{u,max u w v} A)
    (p : R.hom () () ⟶ algebraStalk.{u,w,v} f) : Prop :=
  (R.hom () ()).IsStrictlyLE 0 ∧ (R.hom () ()).IsKProjective ∧ QuasiIso p ∧
  residue f R p (R.id ()) = 1 ∧
  ∀ x y : (R.hom () ()).X 0,
    residue f R p (R.comp 0 0 0 rfl x y) = residue f R p x * residue f R p y

def tensorResolutionType : Prop :=
  ∀ {A : Type u} {B : Type w} [CommRing A] [CommRing B] (f : A →+* B),
    ∃ (R : DGAlgebraModel.{u,max u w v} A) (p : R.hom () () ⟶ algebraStalk.{u,w,v} f),
      resolves f R p
open CoinductionComplex (coinduceValue evaluationValue)
open CochainModels (isKInjectiveValue)

/-- Models of the original adjoint and its counit over the resolution.
The two arrows to G(I) are dg weak equivalences, and the representative
G(M) can be extended degreewise to compute its derived extension. -/
def ordinaryModels {B : Type w} [CommRing B] (f : A →+* B)
    (R : DGAlgebraModel.{u,max u w v} A)
    (p : R.hom () () ⟶ algebraStalk.{u,w,v} f)
    (G : compValue.{max u w v} A ⥤ modules R) (a : underlying R ⊣ G) : Prop :=
  ∃ O : Coinduction.{max u w v} f, ∀ Y : derivedValue.{max u w v} A,
    ∃ (I M : compValue.{max u w v} A) (j : M ⟶ I),
      I.IsKInjective ∧ Nonempty (Y ≅ (qValue A).obj I) ∧
      Nonempty (O.functor.obj Y ≅ (qValue B).obj ((coinduceValue f).obj I)) ∧
      QuasiIso j ∧ CochainTensor.isKFlat M ∧
      CochainTensor.isKFlat ((underlying R).obj (G.obj M)) ∧ weak R (G.map j) ∧
      ∃ (X : modules R) (e : (underlying R).obj X ≅
        (restrictScalarsComplexValue f).obj ((coinduceValue f).obj I)),
        (∀ (i : ℤ) (x : (X.complex ()).X i) (b : (R.hom () ()).X 0),
          e.hom.f i (X.act i 0 i (add_zero i) x b) =
            (show ((coinduceValue f).obj I).X i from
              residue f R p b • (show ((coinduceValue f).obj I).X i from e.hom.f i x))) ∧
        (∀ (i k n : ℤ) (h : i+k=n), k ≠ 0 → X.act (a := ()) (b := ()) i k n h = 0) ∧
        weak R (a.homEquiv X I (e.hom ≫ evaluationValue f I))

/-- Arbitrary derived base change of the ordinary coinduction adjunction,
computed on a multiplicative resolution even in the presence of higher Tor. -/
def ordinaryDerivedChangeType : Prop :=
  ∀ {A : Type u} {B : Type w} {S : Type z} [CommRing A] [CommRing B] [CommRing S]
    (f : A →+* B) (g : A →+* S),
    isPerfectValue ((qValue A).obj (algebraStalk.{u,w,max z v} f)) →
    ∃ (R : DGAlgebraModel.{u,max u w z v} A)
      (p : R.hom () () ⟶ algebraStalk.{u,w,max z v} f),
    resolves.{u,w,max z v} f R p ∧
    let K := R.hom () ()
    let C := extendC.{u,z,max u w z v} g
    ∃ (T : DGAlgebraModel.{z,max u w z v} S) (e : C.obj K ≅ T.hom () ()),
      (T.hom () ()).IsKProjective ∧
      e.hom.f 0 (pure g 1 (R.id ())) = T.id () ∧
      (∀ (i j n : ℤ) (h : i+j=n) (a : K.X i) (b : K.X j) (s t : S),
        T.comp i j n h (e.hom.f i (pure g s a)) (e.hom.f j (pure g t b)) =
          e.hom.f n (pure g (s*t) (R.comp i j n h a b))) ∧
      ∃ (G : compValue.{max u w z v} A ⥤ modules R) (adj : underlying R ⊣ G)
        (H : compValue.{max u w z v} S ⥤ modules T) (adj' : underlying T ⊣ H),
        realizes R G adj ∧ realizes T H adj' ∧ ordinaryModels.{u,w,max z v} f R p G adj ∧
        ∀ M : compValue.{max u w z v} A,
          ∃ (X : modules T) (b : C.obj ((underlying R).obj (G.obj M)) ≅ (underlying T).obj X),
            (∀ (i j n : ℤ) (h : i+j=n) (x : ((G.obj M).complex ()).X i) (a : K.X j) (s t : S),
              X.act i j n h (b.hom.f i (pure g s x)) (e.hom.f j (pure g t a)) =
                b.hom.f n (pure g (s*t) ((G.obj M).act i j n h x a))) ∧
            let m := adj'.homEquiv X (C.obj M) (b.inv ≫ C.map (adj.counit.app M))
            weak T m ∧ IsIso ((weak T).Q.map m)

end AlgebraChange
end Specs.GeoVolumeTwo
