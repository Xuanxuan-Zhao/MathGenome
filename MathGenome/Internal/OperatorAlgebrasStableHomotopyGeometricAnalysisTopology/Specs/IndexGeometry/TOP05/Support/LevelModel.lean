import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Enriched
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HomotopyLES
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.SmallObject.Basic

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismProperty HomotopicalAlgebra JointTopology.Homotopy
open scoped unitInterval
namespace IndexGeometry.TOP05.LevelSpec
open OrthogonalSpec
universe u

structure Levels (D : Type (u+1)) [Category.{u} D] where
  obj : D → ℕ → BasedSpace.{u}
  map : ∀ {X Y : D}, (X ⟶ Y) → ∀ n, BasedMap (obj X n) (obj Y n)
  comp : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) n,
    map (f ≫ g) n = (map g n).comp (map f n)
  ident : ∀ (X : D) n, map (𝟙 X) n = BasedMap.id _

def seq : Levels Seq.{u} where
  obj X := X.obj.stage
  map f := f.hom.level
  comp _ _ _ := rfl
  ident _ _ := rfl

def orth : Levels OrthogonalSpectrum.{u} where
  obj X := X.val.level
  map f := f.level
  comp _ _ _ := rfl
  ident _ _ := rfl

abbrev Disk (n : ℕ) := Fin n → I

structure Test where
  src : TopCat.{0}
  tgt : TopCat.{0}
  inc : C(src,tgt)

def bd (n : ℕ) : Test :=
  ⟨TopCat.of (Cube.boundary (Fin n)), TopCat.of (Disk n), ⟨Subtype.val,continuous_subtype_val⟩⟩

def cyl (n : ℕ) : Test :=
  ⟨TopCat.of (Disk n), TopCat.of (Disk n × I), ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩⟩

def lifts (t : Test) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) : Prop :=
  ∀ (a : C(t.src,X)) (b : C(t.tgt,Y)), p.comp a = b.comp t.inc →
    ∃ l : C(t.tgt,X), l.comp t.inc = a ∧ p.comp l = b

def serre {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X,Y)) : Prop :=
  ∀ n, lifts (cyl n) p

variable {D : Type (u+1)} [Category.{u} D] (E : Levels D)

def weak : MorphismProperty D := fun _ _ f => ∀ n, HPi.Spec.weakEquivalence (E.map f n).hom
def fib : MorphismProperty D := fun _ _ f => ∀ n, serre (E.map f n).hom
def cof := (fib E ⊓ weak E).llp

/-- Representation of maps out of K with a disjoint basepoint adjoined. -/
structure FreeAt (m : ℕ) (K : TopCat.{0}) where
  obj : D
  gen : C(K,E.obj obj m)
  universal : ∀ X : D, Function.Bijective (fun f : obj ⟶ X => (E.map f m).hom.comp gen)

structure FreeTest (m : ℕ) (t : Test) where
  left : FreeAt E m t.src
  right : FreeAt E m t.tgt
  arrow : left.obj ⟶ right.obj
  comm : (E.map arrow m).hom.comp left.gen = right.gen.comp t.inc

abbrev System (t : ℕ → Test) := ∀ m n : ℕ, FreeTest E m (t n)
variable {E} {t : ℕ → Test}

def gens (G : System E t) : MorphismProperty D :=
  ofHoms (fun i : ℕ × ℕ => (G i.1 i.2).arrow)

def cells (P : MorphismProperty D) :=
  transfiniteCompositions.{u} (coproducts.{u} P).pushouts

def generated (G : System E t) (R : MorphismProperty D) : Prop :=
  (gens G).rlp = R ∧ HasFunctorialFactorization (cells (gens G)) R ∧
    R.llp = (cells (gens G)).retracts

variable (E)
def model : Prop :=
  ∃ M : ModelCategory D, letI := M
    weakEquivalences D = weak E ∧ fibrations D = fib E ∧ cofibrations D = cof E

/-- The based enriched hom, with compact Hausdorff probes fixing its topology. -/
structure Mapping where
  top : ∀ X Y : D, TopologicalSpace (X ⟶ Y)
  zero : ∀ X Y : D, X ⟶ Y
  constant : ∀ X Y n x, E.map (zero X Y) n x = (E.obj Y n).point
  convenient : ∀ X Y, letI := top X Y
    IsCGWH (based (X ⟶ Y) (zero X Y))
  probes : ∀ X Y (T : CompHaus.{u}) (f : T → (X ⟶ Y)), letI := top X Y
    Continuous f ↔ ∀ n, Continuous (fun p : T × E.obj X n => E.map (f p.1) n p.2)

variable {E}
def Mapping.space (H : Mapping E) (X Y : D) : BasedSpace.{u} :=
  letI := H.top X Y
  based (X ⟶ Y) (H.zero X Y)

def enriched (H : Mapping E) : Prop :=
  (∀ X Y Z : D, ∃ c : BasedMap (smash (H.space X Y) (H.space Y Z)) (H.space X Z),
    ∀ (f : X ⟶ Y) (g : Y ⟶ Z), c (Quot.mk _ (f,g)) = f ≫ g) ∧
  ∀ (K : Spaces.Objects.{u}) (X : D),
    (∃ (A : D) (a : BasedMap K.val (H.space X A)), ∀ Y : D,
      ∃ e : H.space A Y ≃ₜ Spaces.mappingSpace K.val (H.space X Y),
        ∀ (f : A ⟶ Y) k, (show BasedMap K.val (H.space X Y) from e f) k =
          (show X ⟶ A from a k) ≫ f) ∧
    (∃ (B : D) (b : BasedMap K.val (H.space B X)), ∀ Y : D,
      ∃ e : H.space Y B ≃ₜ Spaces.mappingSpace K.val (H.space Y X),
        ∀ (f : Y ⟶ B) k, (show BasedMap K.val (H.space Y X) from e f) k =
          f ≫ (show B ⟶ X from b k))

def sm7 (H : Mapping E) : Prop :=
  ∀ {A B X Y : D} (i : A ⟶ B) (p : X ⟶ Y), cof E i → fib E p →
    letI := H.top A X
    letI := H.top B Y
    letI := H.top B X
    let P := {q : (A ⟶ X) × (B ⟶ Y) // q.1 ≫ p = i ≫ q.2}
    letI : TopologicalSpace P := TopologicalSpace.compactlyGenerated.{u} P
    ∃ r : C((B ⟶ X),P), (∀ f, (r f).val = (i ≫ f, f ≫ p)) ∧
      serre r ∧ (weak E i ∨ weak E p → HPi.Spec.weakEquivalence r)

def level (E : Levels D) : Prop :=
  HasLimitsOfSize.{u,u} D ∧ HasColimitsOfSize.{u,u} D ∧ model E ∧
  (∃ (G : System E bd) (J : System E cyl),
    generated G (fib E ⊓ weak E) ∧ generated J (fib E) ∧ cells (gens J) ≤ weak E) ∧
  ∃ H : Mapping E, enriched H ∧ sm7 H

def both : Prop := level seq.{u} ∧ level orth.{u}

end IndexGeometry.TOP05.LevelSpec
