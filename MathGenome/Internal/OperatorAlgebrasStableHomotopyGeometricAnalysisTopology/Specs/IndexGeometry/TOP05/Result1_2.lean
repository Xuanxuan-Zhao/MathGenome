import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cellular

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.CofiberSpec
open Spaces
variable {A X B Y : BasedSpace.{u}}

abbrev cls (b : BasedMap X Y) : Classes X Y := Quotient.mk _ b

def pull (f : BasedMap A X) (Y : BasedSpace.{u}) : Classes X Y → Classes A Y :=
  Quotient.lift (fun b => cls (b.comp f)) (by
    intro b c h
    apply Quotient.sound
    obtain ⟨H⟩ := (show b.hom.HomotopicRel c.hom {X.point} from h)
    refine ⟨⟨H.toHomotopy.compContinuousMap f.hom,?_⟩⟩
    rintro t _ (rfl : _ = A.point)
    exact H.eq_fst t (show f A.point ∈ ({X.point} : Set X) from f.point_eq))

def Exact (f : BasedMap A X) (g : BasedMap X B) : Prop :=
  ∀ Y : BasedSpace.{u},
    pull f Y (cls (.const X Y)) = cls (.const A Y) ∧
    pull g Y (cls (.const B Y)) = cls (.const X Y) ∧
    ∀ b, pull f Y b = cls (.const A Y) ↔ b ∈ Set.range (pull g Y)

def Stages : ∀ {A X B : BasedSpace.{u}}, BasedMap A X → BasedMap X B → ℕ → Prop
  | _, _, _, f, g, 0 => Exact f g
  | _, _, _, f, g, n+1 => Stages (suspMap f) (suspMap g) n

def Boundary (f : BasedMap A X) (p : BasedMap (mappingCone f) (suspension A)) : Prop :=
  (∀ x, p (coneInclusion f x) = (suspension A).point) ∧
  ∀ t a, p (coneCylinder f (t,a)) = suspMk A t a

/-- The usual unsigned sequence and the reflected attachment from rotation. -/
def sequence : Prop :=
  ∀ {A X : BasedSpace.{u}} (f : BasedMap A X),
    ∃ (p : BasedMap (mappingCone f) (suspension A))
      (m : BasedMap (suspension A) (suspension X)),
      Boundary f p ∧ (∀ t a, m (suspMk A t a) = suspMk X (unitInterval.symm t) (f a)) ∧
      ∀ n, Stages f (coneInclusion f) n ∧ Stages (coneInclusion f) p n ∧
        Stages p (suspMap f) n ∧ Stages p m n ∧ Stages m (suspMap (coneInclusion f)) n

def convenient : Prop :=
  ∀ {A X : BasedSpace.{u}} (f : BasedMap A X), IsCGWH A → IsCGWH X → IsCGWH (mappingCone f)

def commute : Prop :=
  ∀ {A X : BasedSpace.{u}} (f : BasedMap A X),
    ∃ e : suspension (mappingCone f) ≃ₜ mappingCone (suspMap f),
      e (suspension (mappingCone f)).point = (mappingCone (suspMap f)).point ∧
      (∀ t x, e (suspMk _ t (coneInclusion f x)) = coneInclusion (suspMap f) (suspMk X t x)) ∧
      ∀ t s a, e (suspMk _ t (coneCylinder f (s,a))) = coneCylinder (suspMap f) (s,suspMk A t a)

def inclusion : Prop :=
  ∀ (X : BasedSpace.{u}) (C : basedCells X) (D : pairs X C),
    letI := C.val
    let A := based ↥D.val.carrier ⟨X.point,D.property⟩
    let i : BasedMap A X := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
    let Q := based (Quot (collapseRel (· ∈ D.val.carrier))) (Quot.mk _ X.point)
    ∃ (q : BasedMap (mappingCone i) Q) (r : BasedMap Q (mappingCone i)),
      (∀ x, q (coneInclusion i x) = Quot.mk (collapseRel (· ∈ D.val.carrier)) x) ∧
      (∀ t a, q (coneCylinder i (t,a)) = Q.point) ∧
      (r.hom.comp q.hom).HomotopicRel (ContinuousMap.id _) {(mappingCone i).point} ∧
      (q.hom.comp r.hom).HomotopicRel (ContinuousMap.id _) {Q.point}

def Pinch (X Y : BasedSpace.{u}) (G : Group (Classes (suspension X) Y)) : Prop :=
  letI := G
  cls (.const (suspension X) Y) = 1 ∧
  ∀ a b : BasedMap (suspension X) Y, ∃ c : BasedMap (suspension X) Y,
    cls c = cls a * cls b ∧ ∀ x (t : I),
      (∀ r : I, (r : ℝ) = 2 * t → c (suspMk X t x) = a (suspMk X r x)) ∧
      (∀ r : I, (r : ℝ) = 2 * t - 1 → c (suspMk X t x) = b (suspMk X r x))

def groups : Prop :=
  (∀ X Y : BasedSpace.{u}, IsCGWH X → ∃ G, Pinch X Y G) ∧
  ∀ {A X : BasedSpace.{u}} (f : BasedMap A X) (Y : BasedSpace.{u})
    (G : Group (Classes (suspension A) Y)) (H : Group (Classes (suspension X) Y)),
    Pinch A Y G → Pinch X Y H →
    letI := G
    letI := H
    ∃ φ : Classes (suspension X) Y →* Classes (suspension A) Y, ⇑φ = pull (suspMap f) Y

end IndexGeometry.TOP05.CofiberSpec
