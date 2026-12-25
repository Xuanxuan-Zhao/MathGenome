import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableExcision.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)

universe u

namespace JointGeometry.Telescope.Specs

open private suspensionSpectrum_isCGWH backwardShift_isCGWH forwardShift_isCGWH
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- The free spectrum on a based space in level `n`, with point levels below `n`. -/
def freeAt (X : BasedSpace.{u}) (hX : IsCGWH X) : ℕ → ConvenientSpectrum.{u}
  | 0 => ⟨suspensionSpectrum X, suspensionSpectrum_isCGWH X hX⟩
  | n + 1 =>
    let F := freeAt X hX n
    ⟨backwardShift F.obj, backwardShift_isCGWH _ F.property⟩

/-- Extend a based map in level `n` by the spectrum structure maps. -/
def freeExtension : (n : ℕ) → (E : ConvenientSpectrum.{u}) →
    {X : BasedSpace.{u}} → (hX : IsCGWH X) →
    BasedMap X (E.obj.stage n) → (freeAt X hX n ⟶ E)
  | 0, E, _, _, a => ⟨suspensionSpectrumExtension a⟩
  | n + 1, E, X, hX, a =>
    let g := freeExtension n ⟨forwardShift E.obj, forwardShift_isCGWH _ E.property⟩ hX a
    ⟨{
      level := fun
        | 0 => BasedMap.const _ _
        | k + 1 => g.hom.level k
      commute := by
        intro k t x
        cases k with
        | zero =>
          change g.hom.level 0 _ =
            E.obj.structureMap 0 (suspMk _ t (E.obj.stage 0).point)
          rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
          exact (g.hom.level 0).point_eq
        | succ k => exact g.hom.commute k t x
    }⟩

theorem freeAt_stage (X : BasedSpace.{u}) (hX : IsCGWH X) (n : ℕ) :
    (freeAt X hX n).obj.stage n = X := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem freeAt_stage_succ (X : BasedSpace.{u}) (hX : IsCGWH X) (n : ℕ) :
    (freeAt X hX n).obj.stage (n + 1) = suspension X := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def approximation (E : ConvenientSpectrum.{u}) (n : ℕ) : ConvenientSpectrum.{u} :=
  freeAt (E.obj.stage n) (E.property n) n

def approximationMap (E : ConvenientSpectrum.{u}) (n : ℕ) : approximation E n ⟶ E :=
  freeExtension n E (E.property n) (BasedMap.id _)

def tailApproximation (E : ConvenientSpectrum.{u}) (n : ℕ) : ConvenientSpectrum.{u} :=
  freeAt (suspension (E.obj.stage n)) (suspension_isCGWH _ (E.property n)) (n + 1)

def tailInclusion (E : ConvenientSpectrum.{u}) (n : ℕ) :
    tailApproximation E n ⟶ approximation E n :=
  freeExtension (n + 1) (approximation E n) (suspension_isCGWH _ (E.property n))
    (cast (congrArg (BasedMap (suspension (E.obj.stage n)))
      (freeAt_stage_succ _ _ _).symm) (BasedMap.id _))

def tailTransition (E : ConvenientSpectrum.{u}) (n : ℕ) :
    tailApproximation E n ⟶ approximation E (n + 1) :=
  freeExtension (n + 1) (approximation E (n + 1)) (suspension_isCGWH _ (E.property n))
    (cast (congrArg (BasedMap (suspension (E.obj.stage n)))
      (freeAt_stage _ _ _).symm) (E.obj.structureMap n))

abbrev localized (E : ConvenientSpectrum.{u}) := stableLocalization.obj E

def step (E : ConvenientSpectrum.{u}) (n : ℕ)
    (h : ∀ k, convenientStableEquivalence (tailInclusion E k)) :
    localized (approximation E n) ⟶ localized (approximation E (n + 1)) :=
  letI : IsIso (stableLocalization.map (tailInclusion E n)) :=
    convenientStableEquivalence.Q_inverts _ (h n)
  inv (stableLocalization.map (tailInclusion E n)) ≫
    stableLocalization.map (tailTransition E n)

def localizedPi (j : ℤ) : stableCategory.{u} ⥤ AddCommGrpCat.{u} :=
  Localization.lift (convenientStages.ι ⋙ stablePiFunctor j)
    (W := convenientStableEquivalence) (fun _ _ _ h => h j) convenientStableEquivalence.Q

/-- `1 - shift` in product coordinates of contravariant cohomology. -/
def difference {A : ℕ → Type (u + 1)} [∀ n, AddCommGroup (A n)]
    (r : ∀ n, A (n + 1) →+ A n) : (∀ n, A n) →+ (∀ n, A n) where
  toFun x n := x n - r n (x (n + 1))
  map_zero' := funext fun n => by simp
  map_add' x y := funext fun n => by
    change x n + y n - r n (x (n + 1) + y (n + 1)) =
      (x n - r n (x (n + 1))) + (y n - r n (y (n + 1)))
    rw [map_add]
    abel

def stageRestriction {A : ℕ → ConvenientSpectrum.{u}}
    [Preadditive (stableCategory.{u})]
    (t : ∀ n, localized (A n) ⟶ localized (A (n + 1)))
    (H : ConvenientSpectrum.{u}) (q : ℤ) (n : ℕ) :
    Cohomology (A (n + 1)) H q →+ Cohomology (A n) H q where
  toFun a := t n ≫ a
  map_zero' := by simp
  map_add' _ _ := Preadditive.comp_add ..

def stageEvaluation {A : ℕ → ConvenientSpectrum.{u}} {E : ConvenientSpectrum.{u}}
    [Preadditive (stableCategory.{u})]
    (i : ∀ n, localized (A n) ⟶ localized E)
    (H : ConvenientSpectrum.{u}) (q : ℤ) :
    Cohomology E H q →+ (∀ n, Cohomology (A n) H q) where
  toFun a n := i n ≫ a
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => Preadditive.comp_add ..

/-- A strict cone presentation of the localized telescope. The summand
identities specify the difference and the restriction to every stage. -/
def sequentialWedge (A : ℕ → ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} :=
  convenientWedge (fun n : ULift.{u} ℕ => A n.down)

def sequentialSummand (A : ℕ → ConvenientSpectrum.{u}) (n : ℕ) :
    A n ⟶ sequentialWedge A :=
  convenientWedgeSummand (fun k : ULift.{u} ℕ => A k.down) (ULift.up n)

structure Presentation [Preadditive (stableCategory.{u})]
    (A : ℕ → ConvenientSpectrum.{u})
    (t : ∀ n, localized (A n) ⟶ localized (A (n + 1)))
    (E : ConvenientSpectrum.{u}) (i : ∀ n, localized (A n) ⟶ localized E) where
  source : ConvenientSpectrum.{u}
  target : ConvenientSpectrum.{u}
  map : source ⟶ target
  sourceCW : HasCWStructure source.obj
  targetCW : HasCWStructure target.obj
  sourceIso : localized (sequentialWedge A) ≅ localized source
  targetIso : localized (sequentialWedge A) ≅ localized target
  coneIso : localized (convenientMappingCofiber map) ≅ localized E
  difference_eq (n : ℕ) :
    stableLocalization.map (sequentialSummand A n) ≫ sourceIso.hom ≫
      stableLocalization.map map =
    stableLocalization.map (sequentialSummand A n) ≫ targetIso.hom -
      t n ≫ stableLocalization.map (sequentialSummand A (n + 1)) ≫ targetIso.hom
  inclusion_eq (n : ℕ) :
    stableLocalization.map (sequentialSummand A n) ≫ targetIso.hom ≫
      stableLocalization.map (convenientCofiberInclusion map) ≫ coneIso.hom = i n

/-- The actual stages are based CW spaces. The spectrum structure maps may
be arbitrary based maps. -/
def HasCWStages (E : Spectrum.{u}) : Prop :=
  ∀ n, ∃ X : BasedCW.{u},
    ∃ e : X.toBasedSpace ≃ₜ E.stage n, e X.point = (E.stage n).point

namespace Expected

def tailStable : Prop :=
  ∀ (E : ConvenientSpectrum.{u}) n, convenientStableEquivalence (tailInclusion E n)

def stabilization : Prop :=
  ∃ h : tailStable.{u}, ∀ (E : ConvenientSpectrum.{u}),
    ∃ _c : ∀ n, step E n (h E) ≫ stableLocalization.map (approximationMap E (n + 1)) =
      stableLocalization.map (approximationMap E n),
    ∀ j : ℤ, ∃ d : Cocone (Functor.ofSequence
        (fun n => (localizedPi j).map (step E n (h E)))),
      ∃ e : d.pt ≅ (localizedPi j).obj (localized E),
        Nonempty (IsColimit d) ∧ ∀ n, d.ι.app n ≫ e.hom =
          (localizedPi j).map (stableLocalization.map (approximationMap E n))

def cofiberPresentation : Prop :=
  ∀ p : Preadditive (stableCategory.{u}), letI := p
    ∃ h : tailStable.{u}, ∀ (E : ConvenientSpectrum.{u}),
      HasCWStages E.obj →
      (∀ n, HasCWStructure (approximation E n).obj) ∧
        Nonempty (Presentation (approximation E) (fun n => step E n (h E)) E
          (fun n => stableLocalization.map (approximationMap E n)))

/-- Use derived free stages for a general convenient spectrum, by applying
the stage construction to any levelwise CW replacement over it. The maps
into the original spectrum are induced by the replacement map. -/
def derivedCofiberPresentation : Prop :=
  ∀ p : Preadditive (stableCategory.{u}), letI := p
    ∃ h : tailStable.{u}, ∀ {C E : ConvenientSpectrum.{u}} (w : C ⟶ E),
      HasCWStages C.obj →
      (∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (w.hom.level n).hom) →
      (∀ n, HasCWStructure (approximation C n).obj) ∧
        Nonempty (Presentation (approximation C) (fun n => step C n (h C)) E
          (fun n => stableLocalization.map (approximationMap C n ≫ w)))

def eventualDifference : Prop :=
  ∀ {A : ℕ → Type (u + 1)} [∀ n, AddCommGroup (A n)]
    (r : ∀ n, A (n + 1) →+ A n),
    ((∃ N, ∀ n, N ≤ n → Function.Surjective (r n)) →
      Function.Surjective (difference r)) ∧
    (∀ N, (∀ n, N ≤ n → Function.Bijective (r n)) →
      Function.Bijective (fun x : (difference r).ker => x.val N))

def milnorExact : Prop :=
  ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∀ {A : ℕ → ConvenientSpectrum.{u}} (_hA : ∀ n, HasCWStructure (A n).obj)
      {E : ConvenientSpectrum.{u}}
      (t : ∀ n, localized (A n) ⟶ localized (A (n + 1)))
      (i : ∀ n, localized (A n) ⟶ localized E),
      Presentation A t E i → ∀ (H : ConvenientSpectrum.{u}) (q : ℤ),
      ∃ k : ((∀ n, Cohomology (A n) H (q - 1)) ⧸
          (difference (A := fun n => Cohomology (A n) H (q - 1))
            (stageRestriction t H (q - 1))).range) →+ Cohomology E H q,
        Function.Injective k ∧ Function.Exact k (stageEvaluation i H q) ∧
        (stageEvaluation i H q).range = (difference (A := fun n => Cohomology (A n) H q) (stageRestriction t H q)).ker

def stableValue : Prop :=
  ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∀ {A : ℕ → ConvenientSpectrum.{u}} (_hA : ∀ n, HasCWStructure (A n).obj)
      {E : ConvenientSpectrum.{u}}
      (t : ∀ n, localized (A n) ⟶ localized (A (n + 1)))
      (i : ∀ n, localized (A n) ⟶ localized E),
      Presentation A t E i → ∀ (H : ConvenientSpectrum.{u}) (q : ℤ) (N : ℕ),
      (∀ n, N ≤ n → Function.Bijective (stageRestriction t H q n)) →
      (∀ n, N ≤ n → Function.Bijective (stageRestriction t H (q - 1) n)) →
      Function.Bijective (fun a : Cohomology E H q => i N ≫ a)

end Expected
end JointGeometry.Telescope.Specs
