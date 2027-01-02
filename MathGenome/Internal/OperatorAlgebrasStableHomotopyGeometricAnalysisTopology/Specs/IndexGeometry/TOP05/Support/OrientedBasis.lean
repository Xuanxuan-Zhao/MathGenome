import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FinitePowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles
open scoped DirectSum OnePoint Classical
namespace IndexGeometry.TOP05.OrientedBasisSpec
open ThomSpectra ThomLevels OrthogonalSpec ThomHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]

/-- A free orthogonal spectrum, specified by evaluation on its generators. -/
structure Free (n : ℕ) (X : BasedSpace.{0}) where
  F : CofibrantObject C
  gen : BasedMap X (F.obj.val.level n)
  universal : ∀ (Z : C) (f : BasedMap X (Z.val.level n)),
    ∃! g : F.obj ⟶ Z, ∀ x, (show Map _ _ from g).level n (gen x) = f x

abbrev CP := Spaces.plus ComplexProjectiveSpec.limitSpace
abbrev d (i : ℕ) : ℤ := 2*i
variable (B : Presentation) (G : Grading)

/-- The realization of Result 4.3 with the stable maps retained. -/
structure MU where
  A : Utower
  R : ThomRingSpec.Ring A
  red : A.finiteReduction
  blocks : A.blocks
  cmp : ThomRingSpec.comparison R
  swap : ThomRingSpec.swapHomotopy R
  coord : RankOneSpec.Coordinate A R
  maps : StructureMaps A
  stage : RankOneSpec.Stage A R maps
  Y : U
  h : interleaves A.level maps Y
  M : H
  e : B.res.functor.obj M ≅ L.obj Y
  m : MonObj M
  g : ∀ r : ℕ, Generator Y (2*r)
  a : ∀ r, Q.obj (g r).F.obj ⟶ M
  incl : ∀ r, L.map (g r).compare ≫ (B.iso.app (g r).F.obj).inv ≫
      B.res.functor.map (a r) ≫ e.hom = L.map (g r).includeLevel
  comm : (β_ M M).hom ≫ m.mul = m.mul
  unital : ∃ u : 𝟙_ C ⟶ (g 0).F.obj,
      HEq ((show Map _ _ from u).level 0 (B.sphere 0 ⟨unit 0⟩))
        (point (g 0) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h 0).1.symm)
          (R.η 0 (OnePoint.some 0)))) ∧
      m.one = Functor.LaxMonoidal.ε D ≫ Q.map u ≫ a 0
  mult : ∀ r s, ∃ b : (g r).F.obj ⊗ (g s).F.obj ⟶ (g (r+s)).F.obj,
      (∀ x y, HEq ((show Map _ _ from b).level (2*r+2*s)
        ((B.day _ _).p _ _ (point (g r) x) (point (g s) y)))
        (point (g (r+s)) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h (r+s)).1.symm)
          (R.mul r s (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h r).1) x)
            (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h s).1) y))))) ∧
      (a r ⊗ₘ a s) ≫ m.mul = Functor.LaxMonoidal.μ D (g r).F (g s).F ≫ Q.map b ≫ a (r+s)

variable {B} (W : MU B)
def line (p : RankOneSpec.P) :=
  point (W.g 1) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (W.h 1).1.symm) (W.coord.h p))

/-- Identify reduced projective space desuspended twice with the first
Thom generator. The map from unreduced homology collapses the zero-cell. -/
structure Charts (B : Presentation) (G : Grading) (W : MU B) where
  P : Free 0 CP
  N : Free 2 OrientationSpec.S0
  neg : G.S (-2) ≅ Q.obj N.F.obj
  diag : P.F.obj ⟶ P.F.obj ⊗ P.F.obj
  diagonal : ∀ p, (show Map _ _ from diag).level 0 (P.gen p) =
    (B.day _ _).p 0 0 (P.gen p) (P.gen p)
  aug : P.F.obj ⟶ 𝟙_ C
  collapse : ∀ p : RankOneSpec.P, (show Map _ _ from aug).level 0 (P.gen (.inl p)) =
    B.sphere 0 ⟨unit 0⟩
  proj : P.F.obj ⊗ N.F.obj ⟶ (W.g 1).F.obj
  project : ∀ p : RankOneSpec.P, (show Map _ _ from proj).level 2
    ((B.day _ _).p 0 2 (P.gen (.inl p)) (N.gen (.inl PUnit.unit))) = line W p
  cell : Free 2 Sphere
  bottom : cell.F.obj ⟶ (W.g 1).F.obj
  affine : ∀ v : Frames.Std ℂ 1, ∀ p : RankOneSpec.P, p.space = RankOneSpec.affine (v 0) →
    (show Map _ _ from bottom).level 2 (cell.gen (OnePoint.some v)) = line W p
  infinity : (show Map _ _ from bottom).level 2 (cell.gen ∞) = line W W.coord.p
  eval : cell.F.obj ⟶ 𝟙_ C
  positive : ∀ v : Frames.Std ℂ 1, ∃ u : Total 0 2,
    u.vec 0 = (v 0).re ∧ u.vec 1 = (v 0).im ∧
    (show Map _ _ from eval).level 2 (cell.gen (OnePoint.some v)) = B.sphere 2 ⟨OnePoint.some u⟩
  stable : IsIso (Q.map eval)

variable {G W} (T : Charts B G W) {E : H} (r : MonObj E)
abbrev X := Q.obj T.P.F.obj
def epsilon : X T ⟶ 𝟙_ H := Q.map T.aug ≫ Functor.OplaxMonoidal.η D
def delta : X T ⟶ X T ⊗ X T := Q.map T.diag ≫ Functor.OplaxMonoidal.δ D T.P.F T.P.F
def reduce : X T ⊗ G.S (-2) ⟶ Q.obj (W.g 1).F.obj :=
  X T ◁ T.neg.hom ≫ Functor.LaxMonoidal.μ D T.P.F T.N.F ≫ Q.map T.proj

def Normalized (x : Q.obj (W.g 1).F.obj ⟶ E) : Prop :=
  Q.map T.bottom ≫ x = Q.map T.eval ≫ Functor.OplaxMonoidal.η D ≫ r.one

abbrev pi (G : Grading) (Y : H) (n : ℤ) := ↥((G.pi n).obj Y)
def extend {Y : H} {k : ℤ} (z : pi G (E ⊗ Y) k) :
    E ⊗ G.S k ⟶ E ⊗ Y :=
  E ◁ G.rep k _ z ≫ (α_ _ _ _).inv ≫ r.mul ▷ Y

/-- A graded basis specified on all homogeneous coefficient multiples. -/
def BasisAt {I : Type} (w : I → ℤ) (Y : H)
    (b : ∀ i, pi G (E ⊗ Y) (w i)) (n : ℤ) : Prop :=
  ∃ e : (⨁ i, pi G E (n - w i)) ≃+ pi G (E ⊗ Y) n,
    ∀ i a, G.rep n _ (e (DirectSum.of _ i a)) =
      eqToHom (congrArg G.S (sub_add_cancel n (w i)).symm) ≫
      (G.add (n-w i) (w i)).hom ≫ G.rep _ E a ▷ G.S (w i) ≫ extend (G := G) r (b i)

def lower {Y : H} (f : X T ⊗ G.S (-2) ⟶ Y) (i : ℕ)
    (z : pi G (E ⊗ X T) (d (i+1))) : pi G (E ⊗ Y) (d i) :=
  (G.rep _ _).symm (eqToHom (congrArg G.S (show d i = d (i+1) + -2 by unfold d; omega)) ≫
    (G.add _ _).hom ≫ G.rep _ _ z ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫ E ◁ f)

def capMap (x : Q.obj (W.g 1).F.obj ⟶ E) :
    (E ⊗ X T) ⊗ G.S (-2) ⟶ E ⊗ X T :=
  (α_ _ _ _).hom ≫ E ◁ (delta T ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫
    X T ◁ (reduce T ≫ x) ≫ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ r.mul ▷ X T

/-- Cap by x shifts down the dual basis, and augmentation extracts the
constant coordinate. Iteration evaluates against all powers of x. -/
def DualPowers (x : Q.obj (W.g 1).F.obj ⟶ E)
    (b : ∀ i, pi G (E ⊗ X T) (d i)) : Prop :=
  (∀ i, G.rep _ _ (b i) ≫ E ◁ epsilon T ≫ (ρ_ E).hom =
    if h : i = 0 then eqToHom (congrArg G.S (show d i = 0 by simp [d,h])) ≫ G.zero.hom ≫ r.one
    else G.rep (d i) E 0) ∧
  (G.add (d 0) (-2)).hom ≫ G.rep _ _ (b 0) ▷ G.S (-2) ≫ capMap T r x =
    G.rep _ (E ⊗ X T) 0 ∧
  ∀ i, (G.add (d (i+1)) (-2)).hom ≫ G.rep _ _ (b (i+1)) ▷ G.S (-2) ≫ capMap T r x =
    eqToHom (congrArg G.S (show d (i+1) + -2 = d i by unfold d; omega)) ≫ G.rep _ _ (b i)

def degree (a : Exp) := d (weight a)
def Polynomial (b : ∀ i, pi G (E ⊗ X T) (d i)) : Prop :=
  ∃ z : ∀ a, pi G (E ⊗ W.M) (degree a),
    (∀ n, BasisAt (G := G) r degree W.M z n) ∧
    G.rep _ _ (z 0) = eqToHom (congrArg G.S (show degree 0 = 0 by simp [degree,d,weight])) ≫
      G.zero.hom ≫ (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one) ∧
    (∀ i, HEq (z (match i with | 0 => 0 | j+1 => Finsupp.single j 1))
      (lower T (reduce T ≫ W.a 1) i (b (i+1)))) ∧
    ∀ a c, ∃ h : degree (a+c) = degree a + degree c,
      G.rep _ _ (z (a+c)) = eqToHom (congrArg G.S h) ≫ (G.add _ _).hom ≫
        (G.rep _ _ (z a) ⊗ₘ G.rep _ _ (z c)) ≫ tensorμ E W.M E W.M ≫ (r.mul ⊗ₘ W.m.mul)

def calculation : Prop :=
  ∃ (_ : ModelCategory C) (_ : MonoidalCategory C) (_ : SymmetricCategory C)
    (_ : (cofibrantObjects C).IsMonoidal) (_ : MonoidalCategory H) (_ : SymmetricCategory H)
    (_ : (CofibrantObject.ι ⋙ Q).Braided) (B : Presentation) (G : Grading)
    (W : MU B) (T : Charts B G W), B.coherent ∧
    ∀ (E : H) (r : MonObj E), (β_ E E).hom ≫ r.mul = r.mul →
    ∀ x, Normalized T r x → ∃ b : ∀ i, pi G (E ⊗ X T) (d i),
      DualPowers T r x b ∧ (∀ n, BasisAt (G := G) r d (X T) b n) ∧ Polynomial T r b

end IndexGeometry.TOP05.OrientedBasisSpec
