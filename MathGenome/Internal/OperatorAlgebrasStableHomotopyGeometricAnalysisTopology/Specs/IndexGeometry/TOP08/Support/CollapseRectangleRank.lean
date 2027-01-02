import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleMaps

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap.Coefficient
open ThomFamily FibreEvaluationSpec SectionModel FibreStableCone SectionDegree
open CollapseDualitySpec
open JointGeometry.Spectra.Specs
open FilteredPairing.Transport (flatten)
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Representative
/-- Remember the unaltered finite map through stage reindexing and cancellation. -/
def presents (O : Operations.{u}) {A B D E : Sectioned pt.{u}} (f : Maps A B)
    (m : ℕ) (x : ab O D E) : Prop :=
  ∃ (h : A = stage D m) (k : B = stage E m),
    x = cls (D := D) (E := E) m (renameMap h k f)
end Representative

namespace RectangleRank
open Representative
variable (O : Operations.{u}) {A B C D : Sectioned pt.{u}}

def input (l : ℕ) (i : ℤ) (m : ℕ) (a : Maps A B) :
    Maps (stage (stage A l) ((-i).toNat+m)) (stage (stage (stage B l) (-i).toNat) m) :=
  renameMap rfl (flatten (stage B l) (-i).toNat m).symm
    (O.liftMap (O.liftMap a l) ((-i).toNat+m))

def output (k : ℕ) (i : ℤ) (m : ℕ) (c : Maps C D) :
    Maps (stage (stage (stage C k) i.toNat) m) (stage (stage D (k+i.toNat)) m) :=
  renameMap rfl (congrArg (fun T => stage T m) (flatten D k i.toNat))
    (O.liftMap (O.liftMap (O.liftMap c k) i.toNat) m)

def entry (k l j m : ℕ) (i : ℤ) (a : Maps A B) (c : Maps C D)
    (f : Maps (stage (stage (stage (stage B l) (-i).toNat) m) j)
      (stage (stage (stage C k) i.toNat) m)) :=
  comp (output O k i m c) (comp f (O.liftMap (input O l i m a) j))

def naturalityType : Prop :=
  ∀ O : Operations.{u},
  ∀ (P : Precomposition O) {A B C D : Sectioned pt.{u}} (k l j m : ℕ) (b i : ℤ),
    i = (j : ℤ)-b → ∀ (a : Maps A B) (c : Maps C D)
    (f : Maps (stage (stage (stage (stage B l) (-i).toNat) m) j)
      (stage (stage (stage C k) i.toNat) m))
    (x : ab O (stage B (l+b.toNat)) (stage C (k+(-b).toNat))),
    presents O f (m+(i.toNat-(-b).toNat)) x →
    presents O (entry O k l j m i a c f) (m+(i.toNat-(-b).toNat))
      (post O _ (O.liftMap c (k+(-b).toNat)) (P.pre _ (O.liftMap a (l+b.toNat)) x))

def referenceType : Prop :=
  ∀ O : Operations.{u},
  ∀ (P : Precomposition O) {A B C D : Sectioned pt.{u}} (k l j m : ℕ) (b i : ℤ),
    i = (j : ℤ)-b → ∀ (v : Maps (sphere k) A) (a : Maps A B) (c : Maps C D)
    (f : Maps (stage (stage (stage (stage B l) (-i).toNat) m) j)
      (stage (stage (stage C k) i.toNat) m))
    (x : ab O (stage B (l+b.toNat)) (stage C (k+(-b).toNat))),
    presents O f (m+(i.toNat-(-b).toNat)) x →
    presents O (entry O k l j m i (comp a v) c f) (m+(i.toNat-(-b).toNat))
      (P.pre _ (O.liftMap v (l+b.toNat))
        (post O _ (O.liftMap c (k+(-b).toNat)) (P.pre _ (O.liftMap a (l+b.toNat)) x)))

end RectangleRank
end IndexGeometry.TOP08.CollapseCap.Coefficient
