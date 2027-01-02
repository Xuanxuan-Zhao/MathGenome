import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreEvaluation

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreStableCone
open ThomFamily FibreEvaluationSpec FibreEvaluationSpec.FibreCone
universe u

def KernelWitness (O : Operations.{u}) : Prop :=
    ∀ {X : TopCat.{u}} (F D E : Sectioned X) (v : MapRel D E ∅),
      letI := O.group F D ∅
      letI := O.group F E ∅
      ∀ x : Stable F D ∅, O.push F (Set.Subset.refl ∅) v x = 0 ↔
        ∃ (n : ℕ) (f : MapRel (stage F n) (stage D n) ∅)
          (g : MapRel (stage F n).suspend (cone (O.liftMap v n)) ∅)
          (a b : MapRel (stage F n).suspend (stage D n).suspend ∅),
          x = cls (D := F) (E := D) n f ∧ Raises f b ∧ Track a b ∧
          ∀ z, a.map z = (boundary (O.liftMap v n)).map (g.map z)

variable (O : Operations.{u}) (L : Cancellation O)
variable {X : TopCat.{u}} {D E F G : Sectioned X}

def post (F : Sectioned X) (v : MapRel D E ∅) :=
  O.push F (Set.Subset.refl ∅) v

def comp (w : MapRel E G ∅) (v : MapRel D E ∅) : MapRel D G ∅ :=
  ⟨w.map.comp v.map,fun z => (w.over _).trans (v.over z),
    fun x => (congrArg w.map (v.based x)).trans (w.based x),fun _ h => h.elim⟩

/-- The signed comparison reverses the suspension coordinate, so the
boundary commutes without a sign and the inclusion carries the reflection. -/
structure StableConeLaws (O : Operations.{u}) (L : Cancellation O) : Prop where
  exactness : ∀ {X : TopCat.{u}} {D E : Sectioned X} (F : Sectioned X) (v : MapRel D E ∅),
    letI : ∀ K : Sectioned X, AddCommGroup (Stable F K ∅) := fun K => O.group F K ∅
    (∀ x, post O F (incl v) x = 0 ↔ ∃ y, post O F v y = x) ∧
    (∀ x, post O F (boundary v) x = 0 ↔ ∃ y, post O F (incl v) y = x) ∧
    (∀ x, post O F (O.liftMap v 1) x = 0 ↔ ∃ y, post O F (boundary v) y = x)
  natural : ∀ {X : TopCat.{u}} {D E : Sectioned X} (F : Sectioned X) (v : MapRel D E ∅)
    (x : Stable F.suspend D.suspend ∅),
    L.drop F E ∅ (post O F.suspend (O.liftMap v 1) x) = post O F v (L.drop F D ∅ x)
  composition : ∀ {X : TopCat.{u}} {D E G : Sectioned X} (F : Sectioned X)
    (w : MapRel E G ∅) (v : MapRel D E ∅) (x : Stable F D ∅),
    post O F w (post O F v x) = post O F (comp w v) x
  identity : ∀ {X : TopCat.{u}} {D : Sectioned X} (F : Sectioned X) (x : Stable F D ∅),
    post O F (ident D) x = x
  comparison : ∀ {X : TopCat.{u}} {D E : Sectioned X} (v : MapRel D E ∅),
    ∃ b : MapRel (cone (O.liftMap v 1)) (cone v).suspend ∅,
      (∀ s z, b.map ((incl (O.liftMap v 1)).map (E.latitude (s,z))) =
        (cone v).latitude (unitInterval.symm s,(incl v).map z)) ∧
      (∀ t s z, b.map (cyl (O.liftMap v 1) (t,D.latitude (s,z))) =
        (cone v).latitude (unitInterval.symm s,cyl v (t,z))) ∧
      Track (boundary (O.liftMap v 1)) (comp (O.liftMap (boundary v) 1) b)

def result : Prop := ∀ (O : Operations.{u}) (L : Cancellation O),
  KernelWitness O → StableConeLaws O L

end IndexGeometry.TOP08.FibreStableCone
