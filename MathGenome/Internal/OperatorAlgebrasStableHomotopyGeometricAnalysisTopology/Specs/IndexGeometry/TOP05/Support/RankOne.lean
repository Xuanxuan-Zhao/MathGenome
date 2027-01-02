import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Orientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Thom
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels

noncomputable section
open JointGeometry.Spectra.Specs JointTopology JointTopology.Bundles Grass LineSpaces
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.RankOneSpec
open ThomLevels OrientationSpec Sequential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def signs : Prop :=
  ∃ (T : VBundle ℂ (LineSpaces.Infinite ℂ)) (_ : LineClass.Taut T) (h : T.rank = 1)
    (d : (T.pullback (incl ℂ)).dual.rank = 1)
    (a b : LineClass.H ℤ 2 CP),
    LineEuler.ComplexEuler (T.pullback (incl ℂ)) h a ∧
    LineEuler.ComplexEuler (T.pullback (incl ℂ)).dual d b ∧
    b = -a ∧ ∃ g, fundamental g ∧ eval a g = -1 ∧ eval b g = 1

abbrev P := LineSpaces.Infinite ℂ
def affine (z : ℂ) := Submodule.span ℂ {Projective.pad (n := 1) ![z,1]}
def infinity := Submodule.span ℂ {Projective.pad (n := 1) ![(1 : ℂ),0]}

variable (A : Utower) (R : ThomRingSpec.Ring A)

/-- h is the based comparison after dualization. H runs from the
dualized zero section to h along a radius over the distinguished line. -/
structure Coordinate where
  p : P
  base : p.space = infinity
  dual : P ≃ₜ P
  conjugate : ∀ (q : P) (v : ℕ → ℂ), v ∈ q.space ↔ (fun i => star (v i)) ∈ (dual q).space
  zero : C(P,A.level 1)
  section_eq : ∀ N (a : Frame ℂ 1 N), zero (extendPlane le_top (spanMap a)) = A.rep a 0
  h : P ≃ₜ A.level 1
  point : h p = A.pt 1
  H : C(I × P,A.level 1)
  start : ∀ q, H (0,q) = zero (dual q)
  finish : ∀ q, H (1,q) = h q
  radius : ∀ t : I, t ≠ 1 → H (t,p) =
    R.η 1 (OnePoint.some (fun _ => (((t : ℝ) / (1 - t) : ℝ) : ℂ)))
  fiber : ∀ q : P, ∀ z, q.space = affine z → h q = R.η 1 (OnePoint.some (fun _ => z))

def sphere : Prop := ContractibleSpace (Stiefel ℂ 1 ⊤)
def comparison : Prop := ∀ A R, Nonempty (Coordinate A R)

def unit0 : BasedMap S0 (A.level 0) :=
  ⟨⟨Sum.elim (fun _ => R.η 0 (OnePoint.some 0)) (fun _ => A.pt 0),
    continuous_const.sumElim continuous_const⟩, rfl⟩

def bottom (c : Coordinate A R) (M : ProjectiveModel) : BasedMap (infiniteCW M).val (A.level 1) :=
  ⟨⟨c.h, c.h.continuous⟩, by
    have e : (infiniteCW M).val.point = c.p := by
      have h : ((infiniteCW M).val.point : P).space = c.p.space := M.infinity.trans c.base.symm
      exact (show ∀ a b : P, a.space = b.space → a = b by
        rintro ⟨a,ha⟩ ⟨b,hb⟩ rfl; rfl) _ _ h
    exact (congrArg c.h e).trans c.point⟩

def Stage (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))) :=
  ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
    d r (suspMk _ t (suspMk _ u x)) = ThomRingSpec.shift R r ⟨chart t, chart u⟩ x

def normalization : Prop := ∀ A R (c : Coordinate A R) d, Stage A R d →
  ∀ M, (bottom A R c M).comp (bottomCell M) =
    (d 0).comp (suspMap (suspMap (unit0 A R)))

open CategoryTheory JointGeometry.StableModels.Specs

def realize (E : SequentialSpectrum.{0}) (e : A.level 1 = E.obj.stage 2)
    (X : Spaces.Objects.{0}) (f : BasedMap X.val (A.level 1)) :
    TheoriesSpec.reducedCohomology E 2 X :=
  localizeSpectrum.map (CategoryTheory.ObjectProperty.homMk
    (suspensionSpectrumExtension (E := (levelShift 2 E).obj)
      (show BasedMap X.val (E.obj.stage 2) from e ▸ f)))

def orientation : Prop := ∀ A R (c : Coordinate A R) d, Stage A R d →
  ∀ E (i : interleaves A.level d E) (M : ProjectiveModel),
  ∃ f : BasedMap (infiniteCW M).val (A.level 1),
    f = bottom A R c M ∧
    ∃ x : TheoriesSpec.reducedCohomology E 2 ⟨_,M.projectiveCW.1⟩,
      x = realize A E (i 1).1.symm ⟨_,M.projectiveCW.1⟩ f ∧
      realize A E (i 1).1.symm ⟨_,M.twoCW.1⟩ (f.comp (bottomCell M)) =
        realize A E (i 1).1.symm ⟨_,M.twoCW.1⟩
          ((d 0).comp (suspMap (suspMap (unit0 A R))))

def suspendMap {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) :
    suspensionSpectrumOf X ⟶ suspensionSpectrumOf Y :=
  ObjectProperty.homMk (suspensionSpectrumExtension (E := suspensionSpectrum Y.val) f)

/-- A coordinate-free stable class with an explicit positive complex chart.
The compactified standard complex line is the rank-one unit sphere of
the sphere spectrum. -/
def stableClass (c : Coordinate A R) (E : SequentialSpectrum.{0})
    (e : A.level 1 = E.obj.stage 2) : Prop :=
  ∃ (cg : IsCGWH (based P c.p)) (sg : IsCGWH (compactify (Frames.Std ℂ 1)))
    (j : BasedMap (compactify (Frames.Std ℂ 1)) (based P c.p)),
    (∀ v, (j (OnePoint.some v) : P).space = affine (v 0)) ∧
    Set.range j.hom = Set.range (incl ℂ) ∧
    let X : Spaces.Objects := ⟨_,cg⟩
    let Y : Spaces.Objects := ⟨_,sg⟩
    let f : BasedMap X.val (A.level 1) := ⟨⟨c.h,c.h.continuous⟩,c.point⟩
    ∃ x : TheoriesSpec.reducedCohomology E 2 X,
      x = realize A E e X f ∧
      localizeSpectrum.map (suspendMap (X := Y) (Y := X) j) ≫ x =
        realize A E e Y (R.η 1)

def stableOrientation : Prop :=
  ThomRingSpec.complex ∧
  ∀ A R (c : Coordinate A R) d, Stage A R d →
    ∀ E (i : interleaves A.level d E), stableClass A R c E (i 1).1.symm

end IndexGeometry.TOP05.RankOneSpec
