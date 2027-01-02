import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableTests

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open HomotopicalAlgebra JointTopology.Homotopy
open scoped unitInterval
namespace IndexGeometry.TOP05.StableModelSpec
open LevelSpec OrthogonalSpec Sequential
universe u
variable {D : Type (u+1)} [Category.{u} D] (E : Levels D) (U : D ⥤ Seq.{u})

def stable : MorphismProperty D := fun _ _ f => stableEquivalences (U.map f)

/-- The left and right objects represent loops and points. The map between
them represents the adjoint structure map, hence is the stabilizing map. -/
structure Stabilizer (n : ℕ) where
  A : D
  B : D
  map : A ⟶ B
  point : ∀ X : D, (B ⟶ X) ≃ (U.obj X).obj.stage n
  loop : ∀ X : D, (A ⟶ X) ≃ loops ((U.obj X).obj.stage (n+1))
  naturalPoint : ∀ {X Y : D} (f : B ⟶ X) (g : X ⟶ Y),
    point Y (f ≫ g) = (U.map g).hom.level n (point X f)
  naturalLoop : ∀ {X Y : D} (f : A ⟶ X) (g : X ⟶ Y) (t : I),
    asPath (loop Y (f ≫ g)) t = (U.map g).hom.level (n+1) (asPath (loop X f) t)
  adj : ∀ (X : D) (f : B ⟶ X),
    loop X (map ≫ f) = adjoint ((U.obj X).obj.structureMap n) (point X f)

/-- Tensor with a compact parameter space with disjoint basepoint. -/
structure Parameter (X : D) (K : Type) [TopologicalSpace K] where
  obj : D
  tag : K → (X ⟶ obj)
  cont : ∀ n, Continuous (fun z : E.obj X n × K => E.map (tag z.2) n z.1)
  universal : ∀ (Y : D) (f : K → (X ⟶ Y)),
    (∀ n, Continuous (fun z : E.obj X n × K => E.map (f z.2) n z.1)) →
    ∃! g : obj ⟶ Y, ∀ k, tag k ≫ g = f k

structure Cylinder {A B : D} (f : A ⟶ B) where
  interval : Parameter E A I
  obj : D
  leg : B ⟶ obj
  track : interval.obj ⟶ obj
  square : IsPushout f (interval.tag 0) leg track

variable {E U}
def Cylinder.inc {A B : D} {f : A ⟶ B} (c : Cylinder E f) := c.interval.tag 1 ≫ c.track

structure Box (E : Levels D) {A B : D} (i : A ⟶ B) (t : Test) where
  a : Parameter E A t.src
  b : Parameter E B t.src
  c : Parameter E A t.tgt
  d : Parameter E B t.tgt
  ab : a.obj ⟶ b.obj
  ac : a.obj ⟶ c.obj
  bd : b.obj ⟶ d.obj
  cd : c.obj ⟶ d.obj
  hab : ∀ k, a.tag k ≫ ab = i ≫ b.tag k
  hac : ∀ k, a.tag k ≫ ac = c.tag (t.inc k)
  hbd : ∀ k, b.tag k ≫ bd = d.tag (t.inc k)
  hcd : ∀ k, c.tag k ≫ cd = i ≫ d.tag k
  src : D
  l : b.obj ⟶ src
  r : c.obj ⟶ src
  square : IsPushout ab ac l r
  arrow : src ⟶ d.obj
  left : l ≫ arrow = bd
  right : r ≫ arrow = cd

structure Generators (E : Levels D) (U : D ⥤ Seq.{u}) where
  levelJ : System E cyl
  lambda : ∀ n, Stabilizer U n
  cylinder : ∀ n, Cylinder E (lambda n).map
  box : ∀ n m, Box E (cylinder n).inc (bd m)

def arrows (G : Generators E U) : MorphismProperty D :=
  gens G.levelJ ⊔ ofHoms (fun nm : ℕ × ℕ => (G.box nm.1 nm.2).arrow)

variable (E U) (R : MorphismProperty D)
def proper : Prop :=
  (∀ {A B C P : D} {i : A ⟶ B} {f : A ⟶ C} {g : B ⟶ P} {j : C ⟶ P},
    IsPushout i f g j → cof E i → stable U f → stable U g) ∧
  (∀ {P B C A : D} {g : P ⟶ B} {j : P ⟶ C} {p : B ⟶ A} {f : C ⟶ A},
    IsPullback g j p f → R p → stable U f → stable U g)

def mappingAxiom (H : Mapping E) : Prop :=
  ∀ {A B X Y : D} (i : A ⟶ B) (p : X ⟶ Y), cof E i → R p →
    letI := H.top A X
    letI := H.top B Y
    letI := H.top B X
    let P := {q : (A ⟶ X) × (B ⟶ Y) // q.1 ≫ p = i ≫ q.2}
    letI : TopologicalSpace P := TopologicalSpace.compactlyGenerated.{u} P
    ∃ r : C((B ⟶ X),P), (∀ f, (r f).val = (i ≫ f, f ≫ p)) ∧
      serre r ∧ (stable U i ∨ stable U p → HPi.Spec.weakEquivalence r)

def result {C : Type (u+1)} [Category.{u+1} C] (L : D ⥤ C) : Prop :=
  ∃ G : Generators E U, let J := arrows G
    (∀ n, stable U (G.lambda n).map) ∧
    cells J ≤ cof E ⊓ stable U ∧
    HasFunctorialFactorization (cells J) J.rlp ∧
    J.rlp.llp = cof E ⊓ stable U ∧
    proper E U J.rlp ∧
    (∀ (T : D), IsTerminal T → ∀ (X : D) (f : X ⟶ T),
      J.rlp f ↔ isOmegaSpectrum (U.obj X)) ∧
    (∃ H : Mapping E, enriched H ∧ mappingAxiom E U J.rlp H) ∧
    ∃ M : ModelCategory D, letI := M
      weakEquivalences D = stable U ∧ fibrations D = J.rlp ∧ cofibrations D = cof E ∧
        L.IsLocalization (weakEquivalences D)

def both : Prop :=
  result seq.{u} (𝟭 _) localizeSpectrum ∧
  result orth.{u} restriction (stable restriction).Q

end IndexGeometry.TOP05.StableModelSpec
