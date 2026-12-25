import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableChains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.ChainLongExactSequence
import Mathlib.Topology.CompactOpen

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval

universe u v

namespace JointGeometry.CellularSpectrum.Suspension.Specs

open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs.ConeGeometry (conePair)
open JointGeometry.Homology.Specs (reducedChains reducedHomologyFunctor reducedH)
open P202Specs.GoodPairQuotient (Data)

def basedArrow {X Y : BasedSpace.{u}} (f : BasedMap X Y) : X.space ⟶ Y.space :=
  TopCat.ofHom f.hom

/-- The same positive cylinder homotopy as that of a spectrum structure map. -/
def cylinder {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y) :
    TopCat.Homotopy (basedArrow (BasedMap.const X Y)) (basedArrow (BasedMap.const X Y)) where
  toFun p := f (suspMk X p.1 p.2)
  continuous_toFun := f.hom.continuous.comp (continuous_suspMk X)
  map_zero_left x := by
    change f (suspMk X 0 x) = Y.point
    rw [suspMk_eq_point (Or.inl rfl), f.point_eq]
  map_one_left x := by
    change f (suspMk X 1 x) = Y.point
    rw [suspMk_eq_point (Or.inr (Or.inl rfl)), f.point_eq]

variable (R : Type v) [CommRing R]

abbrev chain (X : BasedSpace.{u}) := (reducedChains R).obj X.space

abbrev prism {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y) (d : ℤ) :
    (chain R X).X d ⟶ (chain R Y).X (d + 1) :=
  (P202.PrismHomotopy.reducedPrism R R (cylinder f)).hom d (d + 1)

abbrev homologyMapOf {X Y : BasedSpace.{u}} (f : BasedMap X Y) (d : ℤ) :
    reducedH R X.space d ⟶ reducedH R Y.space d :=
  (reducedHomologyFunctor R d).map (basedArrow f)

abbrev classOf {X : BasedSpace.{u}} (d : ℤ) (z : (chain R X).X d)
    (hz : (chain R X).d d (d - 1) z = 0) : reducedH R X.space d :=
  (chain R X).homologyπ d
    ((chain R X).cyclesMk z (d - 1) (by simp) hz)

/-- The forward map is represented by the positive prism on every reduced cycle. -/
def Realizes {X : BasedSpace.{u}} {d : ℤ}
    (s : reducedH R X.space d ⟶ reducedH R (suspension X).space (d + 1)) : Prop :=
  ∀ (z : (chain R X).X d) (hz : (chain R X).d d (d - 1) z = 0),
    ∃ hw : (chain R (suspension X)).d (d + 1) d
        (prism R (BasedMap.id (suspension X)) d z) = 0,
      s (classOf R d z hz) =
        (chain R (suspension X)).homologyπ (d + 1)
          ((chain R (suspension X)).cyclesMk _ d (by simp) hw)

def suspensionIso : Prop :=
  ∀ (R : Type v) [CommRing R] (X : BasedSpace.{u}) [T1Space X]
    (D : Data.{u}), D.pair = conePair X → ∀ d : ℤ,
    ∃ s : reducedH R X.space d ≅ reducedH R (suspension X).space (d + 1),
      Realizes R s.hom

def cwSuspensionIso : Prop :=
  ∀ (R : Type v) [CommRing R] (X : BasedCW.{u}) (d : ℤ),
    ∃ s : reducedH R X.space d ≅ reducedH R (suspension X.toBasedSpace).space (d + 1),
      Realizes R s.hom

def suspensionNaturality : Prop :=
  ∀ (R : Type v) [CommRing R] {X Y : BasedSpace.{u}} (f : BasedMap X Y) (d : ℤ)
    (s : reducedH R X.space d ⟶ reducedH R (suspension X).space (d + 1))
    (t : reducedH R Y.space d ⟶ reducedH R (suspension Y).space (d + 1)),
    Realizes R s → Realizes R t →
    homologyMapOf R f d ≫ t = s ≫ homologyMapOf R (suspMap f) (d + 1)

def prismPostcomposition : Prop :=
  ∀ (R : Type v) [CommRing R] {X Y Z : BasedSpace.{u}}
    (f : BasedMap (suspension X) Y) (g : BasedMap Y Z) (d : ℤ),
    prism R (g.comp f) d =
      prism R f d ≫ ((reducedChains R).map (basedArrow g)).f (d + 1)

/-- A stage transition is suspension followed by the actual structure map, on cycle representatives. -/
def stageComparison : Prop :=
  ∀ (R : Type v) [CommRing R] (E : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (s : reducedH R (E.stage n).space (k + n) ⟶
      reducedH R (suspension (E.stage n)).space ((k + n) + 1)),
    Realizes R s →
    prism R (BasedMap.id (suspension (E.stage n))) (k + n) ≫
        ((reducedChains R).map (basedArrow (E.structureMap n))).f ((k + n) + 1) =
      (JointGeometry.StableChains.Specs.stageTransition R E n).f k ≫
        eqToHom (congrArg (chain R (E.stage (n + 1))).X
          (show k + ((n + 1 : ℕ) : ℤ) = (k + n) + 1 by omega))

/-- The compact-open loop space used in the levelwise loop tower. -/
abbrev loopSpace (X : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Path X.point X.point) (Path.refl X.point)

def iteratedLoops (X : BasedSpace.{u}) : ℕ → BasedSpace.{u}
  | 0 => X
  | k+1 => loopSpace (iteratedLoops X k)

def basepointPair (X : BasedSpace.{u}) : JointGeometry.Homology.Specs.Pair.{u} :=
  ⟨X.space, {X.point}⟩

def HasGoodBasepoint (X : BasedSpace.{u}) : Prop :=
  ∃ D : Data.{u}, D.pair = basepointPair X

def cwGoodBasepoint : Prop :=
  ∀ X : BasedCW.{u}, HasGoodBasepoint X.toBasedSpace

def loopGoodBasepoint : Prop :=
  ∀ X : BasedSpace.{u}, HasGoodBasepoint X → HasGoodBasepoint (loopSpace X)

def loopTowerSuspensionIso : Prop :=
  ∀ (R : Type v) [CommRing R] (X : BasedCW.{u}) (j : ℕ) (d : ℤ),
    let Y := iteratedLoops X.toBasedSpace j
    ∃ s : reducedH R Y.space d ≅ reducedH R (suspension Y).space (d+1),
      Realizes R s.hom

end JointGeometry.CellularSpectrum.Suspension.Specs
