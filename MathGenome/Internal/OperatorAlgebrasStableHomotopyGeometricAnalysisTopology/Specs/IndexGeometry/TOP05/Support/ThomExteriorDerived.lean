import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped OnePoint
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block ThomLevels
open JointTopology.Homotopy
variable {B : BU} (F : BottSystem B) (M : Realization B)

structure DayModel where
  e : H ≌ SH
  [mc : ModelCategory Sp.{0}]
  [tensor : MonoidalCategory Sp.{0}]
  [sym : SymmetricCategory Sp.{0}]
  [cm : (cofibrantObjects Sp.{0}).IsMonoidal]
  [derivedTensor : MonoidalCategory SH]
  [derivedSym : SymmetricCategory SH]
  [braided : (CofibrantObject.ι ⋙ orthQ.{0}).Braided]
  d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)
  hw : weakEquivalences Sp.{0} = orthWeak
  hc : cofibrations Sp.{0} = LevelSpec.cof LevelSpec.orth
  maps : ∀ {A B C D : Sp.{0}} (i : A ⟶ B) (j : C ⟶ D),
    PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)
  loc : orthQ ⋙ e.inverse ≅ restriction ⋙ L
  sphere : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n
  base : ∀ n, sphere n ⟨∞⟩ = ((𝟙_ Sp.{0}).val.level n).point
  act : ∀ m n (j : J m n) k, (𝟙_ Sp.{0}).val.act j (sphere m ⟨k⟩) = sphere n ⟨compose j k⟩
  assoc : (∀ a b c, ∃ j : J (a+(b+c)) (a+b+c),
      (∀ (x : V a) (y : V b) (z : V c), realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) ∧
      ∀ (A B C : Sp.{0}) x y z,
        (show Map _ _ from (α_ A B C).hom).level _
          ((d (A ⊗ B) C).p _ c ((d A B).p a b x y) z) =
          (A ⊗ B ⊗ C).val.act j ((d A (B ⊗ C)).p a _ x ((d B C).p b c y z)))
  unitors : (∀ a, ∃ l : J a (0+a), ∃ r : J a (a+0),
      (∀ x, realizes l x (joinV (0 : V 0) x) ∧ realizes r x (joinV x (0 : V 0))) ∧
      ∀ (A : Sp.{0}) x,
        (show Map _ _ from (λ_ A).hom).level _ ((d _ A).p 0 a (sphere 0 ⟨unit 0⟩) x) = A.val.act l x ∧
        (show Map _ _ from (ρ_ A).hom).level _ ((d A _).p a 0 x (sphere 0 ⟨unit 0⟩)) = A.val.act r x)

def DayModel.compare (D : DayModel) (X : Sp.{0}) :
    orthQ.obj X ≅ D.e.functor.obj (L.obj (restriction.obj X)) :=
  (D.e.counitIso.app _).symm ≪≫ D.e.functor.mapIso (D.loc.app X)

structure Resolution (D : DayModel) (P : Base B) where
  C : Sp.{0}
  cof : letI := D.mc; IsCofibrant C
  E : Seq.{0}
  p : E ⟶ (M.obj P).E
  q : E ⟶ restriction.obj C
  hp : LevelSpec.weak LevelSpec.seq p
  hq : Sequential.stableEquivalences q
  iso : orthQ.obj C ≅ D.e.functor.obj (M.T P)
  formula : D.e.functor.map (L.map q) ≫ (D.compare C).inv ≫ iso.hom =
    D.e.functor.map (L.map p)

variable {M} {D : DayModel} {P Q : Base B}

structure FreeStage (A : Resolution M D P) (r : ℕ) where
  K : Spaces.Objects.{0}
  a : BasedMap K.val (level P M.A r)
  weak : HPi.Spec.weakEquivalence a.hom
  valid : IsSpectrum (free (2*r) K)
  cof : letI := D.mc; IsCofibrant (⟨free (2*r) K,valid⟩ : Sp.{0})
  i : (⟨free (2*r) K,valid⟩ : Sp.{0}) ⟶ A.C
  hi : orthWeak i
  lift : BasedMap K.val (A.E.obj.stage (2*r))
  project : ∀ x, HEq (A.p.hom.level _ (lift x)) (a x)
  generator : ∀ x, A.q.hom.level _ (lift x) = i.level _ (EnrichedSpec.gen _ K x)

abbrev FreeStage.obj {A : Resolution M D P} {r} (a : FreeStage A r) : Sp.{0} :=
  ⟨_,a.valid⟩

variable (M D)

abbrev Tobj (P : Base B) := D.e.functor.obj (M.T P)
abbrev UnitType := letI := D.derivedTensor; 𝟙_ SH ≅ Tobj M D (point B)
abbrev ExtType := letI := D.derivedTensor
                  ∀ P Q, Tobj M D P ⊗ Tobj M D Q ≅ Tobj M D (box F P Q)

def UnitFormula (u : UnitType M D) : Prop :=
  letI := D.mc
  letI := D.tensor
  letI := D.sym
  letI := D.cm
  letI := D.derivedTensor
  letI := D.derivedSym
  letI := D.braided
  ∃ v : restriction.obj (𝟙_ Sp.{0}) ≅ (M.obj (point B)).E,
    u = Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ.{0}) ≪≫
      D.compare _ ≪≫ D.e.functor.mapIso (L.mapIso v)

def Natural (ext : ExtType F M D) : Prop :=
  letI := D.derivedTensor
  ∀ {P Q R S : Base B} (u : Over P Q) (v : Over R S),
    (D.e.functor.map (M.arrow u) ⊗ₘ D.e.functor.map (M.arrow v)) ≫ (ext Q S).hom =
    (ext P R).hom ≫ D.e.functor.map (M.arrow (boxMap F u v))

variable (C : ∀ P : Base B, Resolution M D P)

/-- Coordinate expression of a derived pairing on the chosen cofibrant objects. -/
def onModels (ext : ExtType F M D) (P Q : Base B) :
    letI := D.tensor
    orthQ.obj ((C P).C ⊗ (C Q).C) ≅ orthQ.obj (C (box F P Q)).C :=
  letI := D.mc
  letI := D.tensor
  letI := D.sym
  letI := D.cm
  letI := D.derivedTensor
  letI := D.derivedSym
  letI := D.braided
  (Functor.Monoidal.μIso (CofibrantObject.ι ⋙ orthQ.{0})
    ⟨_,(C P).cof⟩ ⟨_,(C Q).cof⟩).symm ≪≫
  ((C P).iso ⊗ᵢ (C Q).iso) ≪≫ ext P Q ≪≫ (C (box F P Q)).iso.symm

def Geometric (ext : ExtType F M D) (R : ThomRingSpec.Ring M.A) (P Q : Base B) : Prop :=
  letI := D.tensor
  ∃ (r s : ℕ) (z : C(P.X × Q.X,B.Space)) (h : ContinuousMap.Homotopy z (box F P Q).f)
    (f : Family M P Q r s z) (a : FreeStage (C P) r) (b : FreeStage (C Q) s)
    (k : a.obj ⊗ b.obj ⟶ (C (target P Q z)).C),
    Presented P r ∧ Presented Q s ∧ Presented (target P Q z) (r+s) ∧
    Placed R P Q r s z ∧ Ordered M R P Q r s z f ∧ orthWeak k ∧
    (∃ g : BasedMap (smash a.K.val b.K.val) ((C (target P Q z)).E.obj.stage (2*(r+s))),
      ∀ x y, let t := g (pairClass (X := a.K.val) (Y := b.K.val) x y)
             HEq ((C (target P Q z)).p.hom.level _ t)
               (f 0 0 (pairClass (X := level P M.A r) (Y := level Q M.A s) (a.a x) (b.a y)))
             ∧ HEq ((C (target P Q z)).q.hom.level _ t)
               (k.level _ ((D.d a.obj b.obj).p _ _ (EnrichedSpec.gen _ a.K x) (EnrichedSpec.gen _ b.K y)))) ∧
    orthQ.map (a.i ⊗ₘ b.i) ≫ (onModels F M D C ext P Q).hom ≫
      (C (box F P Q)).iso.hom ≫ D.e.functor.map (M.arrow (lastFace h)) =
    orthQ.map k ≫ (C (target P Q z)).iso.hom ≫ D.e.functor.map (M.arrow (firstFace h))

structure BinaryModel where
  day : DayModel
  models : ∀ P : Base B, Resolution M day P
  u : UnitType M day
  ext : ExtType F M day
  unit_formula : UnitFormula M day u
  natural : Natural F M day ext
  roof : letI := day.tensor
         ∀ P Q, ∃ (Z : Sp.{0}) (i : (models P).C ⊗ (models Q).C ⟶ Z)
          (j : (models (box F P Q)).C ⟶ Z), orthWeak i ∧ orthWeak j ∧
            (onModels F M day models ext P Q).hom ≫ orthQ.map j = orthQ.map i
  ring : ThomRingSpec.Ring M.A
  comparison : ThomRingSpec.comparison ring
  swap : ThomRingSpec.swapHomotopy ring
  geometry : ∀ P Q : Base B, (CompactSpace P.X ∨ ∃ r, Presented P r) →
    (CompactSpace Q.X ∨ ∃ s, Presented Q s) → Geometric F M day models ext ring P Q

def binaryModelSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance → Nonempty (BinaryModel F M)

end IndexGeometry.TOP05.ThomFunctor.Exterior
