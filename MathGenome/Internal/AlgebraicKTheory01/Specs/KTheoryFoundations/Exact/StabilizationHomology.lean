import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MonoidCompletion
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialHomology
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.FilteredColumns
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial ZeroObject BigOperators MonoidAlgebra

universe u v

namespace KTheoryFoundations.StabilizationHomologySpec

open Specs.C07 TopologyModelSpec TopologyBisimplicialSpec SimplicialHomologySpec

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The relation of being isomorphic in the additive category. -/
def isoSetoid (E : Type u) [Category.{v} E] : Setoid E where
  r X Y := Nonempty (X ≅ Y)
  iseqv := ⟨fun X => ⟨Iso.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- The commutative monoid of isomorphism classes in the core. -/
def IsoClasses (E : Type u) [Category.{v} E] := Quotient (isoSetoid E)

def isoClass (X : E) : IsoClasses E := Quotient.mk _ X

omit [Preadditive E] [HasFiniteBiproducts E] in
theorem isoClass_eq {X Y : E} : isoClass X = isoClass Y ↔ Nonempty (X ≅ Y) :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := isoSetoid E) h⟩

instance : Zero (IsoClasses E) := ⟨isoClass (0 : E)⟩

instance : Add (IsoClasses E) :=
  ⟨Quotient.map₂ (fun X Y : E => X ⊞ Y)
    (fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨biprod.mapIso e f⟩)⟩

@[simp] theorem isoClass_zero : isoClass (0 : E) = 0 := rfl
@[simp] theorem isoClass_add (X Y : E) : isoClass (X ⊞ Y) = isoClass X + isoClass Y := rfl

instance : AddCommMonoid (IsoClasses E) where
  nsmul := nsmulRec
  zero_add a := Quotient.inductionOn a fun X => isoClass_eq.mpr ⟨leftUnit X⟩
  add_zero a := Quotient.inductionOn a fun X => isoClass_eq.mpr ⟨rightUnit X⟩
  add_assoc a b c := Quotient.inductionOn₃ a b c fun X Y Z =>
    isoClass_eq.mpr ⟨biprod.associator X Y Z⟩
  add_comm a b := Quotient.inductionOn₂ a b fun X Y =>
    isoClass_eq.mpr ⟨biprod.braiding X Y⟩

abbrev Completion (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] :=
  _root_.Specs.KTheoryFoundations.MonoidCompletion (IsoClasses E)

abbrev component (X : Fractions E) : PiZero (classifyingSpace.obj (Cat.of (Fractions E))) :=
  ZerothHomotopy.mk (classifyingVertex X)

/-- The equivalence identifies the actual tensor of pair vertices with addition,
and the map of the core with the canonical map into the group completion. -/
def componentCompletion : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E],
    ∃ e : PiZero (classifyingSpace.obj (Cat.of (Fractions E))) ≃ Completion E,
      (∀ L P : E, e (component (pair L P)) =
        _root_.Specs.KTheoryFoundations.MonoidCompletion.mk (isoClass P) (isoClass L)) ∧
      (∀ X Y : Fractions E, e (component (sumObj X Y)) =
        e (component X) + e (component Y)) ∧
      (∀ P : E, e (TopologyModelSpec.piZeroMap
        (classifyingSpace.map (inclusion (E := E)).toCatHom).hom
        (ZerothHomotopy.mk (classifyingVertex (⟨P⟩ : Core E)))) =
          _root_.Specs.KTheoryFoundations.MonoidCompletion.of (isoClass P)) ∧
      (∀ x, ∃ X : Fractions E, component X = x)

section SmallCategories

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

abbrev classifyingHomology (A : ModuleCat.{u} ℤ) (n : ℕ) : Cat.{u,u} ⥤ ModuleCat.{u} ℤ :=
  classifyingSpace ⋙ (singularHomology ℤ n).obj A

/-- The diagonal chains used in the comma comparison are built from a base string,
a total-category string, and an arrow from the latter to the former. -/
def CommaSimplex (F : C ⥤ D) (p q : ℕ) :=
  Σ (s : ComposableArrows D p) (t : ComposableArrows C q),
    F.obj (t.obj (Fin.last q)) ⟶ s.obj 0

abbrev changeString {p p' : SimplexCategory} (a : p' ⟶ p)
    (s : ComposableArrows D p.len) : ComposableArrows D p'.len :=
  s.whiskerLeft (SimplexCategory.toCat.map a).toFunctor

def changeCommaSimplex (F : C ⥤ D)
    {p p' q q' : SimplexCategory} (a : p' ⟶ p) (b : q' ⟶ q) :
    CommaSimplex F p.len q.len → CommaSimplex F p'.len q'.len :=
  fun ⟨s, t, h⟩ =>
    ⟨changeString a s, changeString b t,
      F.map (t.map (homOfLE (Fin.le_last (b.toOrderHom (Fin.last q'.len))))) ≫ h ≫
        s.map (homOfLE (Fin.zero_le (a.toOrderHom 0)))⟩

/-- The comma bisimplicial set for a cofibered functor, with base degree first. -/
def commaBisimplicial (F : C ⥤ D) : BisimplicialSet.{u} where
  obj pq := CommaSimplex F pq.1.unop.len pq.2.unop.len
  map f := ↾(changeCommaSimplex F f.1.unop f.2.unop)
  map_id pq := by
    ext ⟨s, t, h⟩
    change (⟨s, t, _⟩ : CommaSimplex F _ _) = ⟨s, t, h⟩
    congr 2
    change F.map (t.map (𝟙 _)) ≫ h ≫ s.map (𝟙 _) = h
    simp
  map_comp f g := by
    ext ⟨s, t, h⟩
    change (⟨_, _, _⟩ : CommaSimplex F _ _) = ⟨_, _, _⟩
    congr 2
    change F.map (t.map _) ≫ h ≫ s.map _ =
      F.map (t.map _) ≫ (F.map (t.map _) ≫ h ≫ s.map _) ≫ s.map _
    simp only [Category.assoc]
    erw [← Functor.map_comp_assoc, ← t.map_comp, ← s.map_comp]
    rfl

/-- Forget the base simplex and joining arrow on the diagonal. -/
def commaProjection (F : C ⥤ D) : bisimplicialDiagonal.obj (commaBisimplicial F) ⟶ nerve C where
  app _ := ↾fun x => x.2.1
  naturality _ _ _ := rfl

/-- A functor on the total category acts on the comma construction over the base. -/
def commaMap (F : C ⥤ D) (G : C ⥤ C) (η : G ⋙ F ⟶ F) :
    commaBisimplicial F ⟶ commaBisimplicial F where
  app _ := ↾fun ⟨s, t, h⟩ => ⟨s, (G.mapComposableArrows _).obj t,
    η.app (t.obj _) ≫ h⟩
  naturality _ _ f := by
    ext ⟨s, t, h⟩
    change (⟨_, _, _⟩ : CommaSimplex F _ _) = ⟨_, _, _⟩
    congr 2
    change η.app _ ≫ F.map (t.map _) ≫ h ≫ s.map _ =
      F.map (G.map (t.map _)) ≫ (η.app _ ≫ h) ≫ s.map _
    simp only [Category.assoc]
    rw [← η.naturality_assoc]
    rfl

end SmallCategories

end KTheoryFoundations.StabilizationHomologySpec

namespace KTheoryFoundations.StabilizationHomologySpec

open Specs.C07 TopologyModelSpec TopologyBisimplicialSpec SimplicialHomologySpec

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

abbrev CoreHomology (A : ModuleCat.{u} ℤ) (n : ℕ) :=
  (classifyingHomology A n).obj (Cat.of (Core E))

abbrev FractionHomology (A : ModuleCat.{u} ℤ) (n : ℕ) :=
  (classifyingHomology A n).obj (Cat.of (Fractions E))

abbrev ClassMonoid (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :=
  Multiplicative (IsoClasses E)

abbrev ClassRing (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :=
  MonoidAlgebra ℤ (ClassMonoid E)

abbrev classDenominators (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :
    Submonoid (ClassRing E) :=
  MonoidHom.mrange (MonoidAlgebra.of ℤ (ClassMonoid E))

/-- A representation of the class monoid induces a module over its integral monoid ring. -/
abbrev representationModule (H : ModuleCat.{u} ℤ)
    (ρ : ClassMonoid E →* Module.End ℤ H) : Module (ClassRing E) H :=
  Module.compHom H ((MonoidAlgebra.lift ℤ (Module.End ℤ H) (ClassMonoid E)) ρ).toRingHom

/-- The localization morphism is the one induced by the inclusion of the core.
Arbitrary abelian coefficient groups include the additive groups of all coefficient rings,
and permit the maps of coefficients given by multiplication in those rings. -/
def homologyLocalization : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ModuleCat.{u} ℤ) (n : ℕ),
    ∃ (ρ : ClassMonoid E →* Module.End ℤ (CoreHomology (E := E) A n))
      (σ : ClassMonoid E →* Module.End ℤ (FractionHomology (E := E) A n)),
      (∀ T : E, ρ (Multiplicative.ofAdd (isoClass T)) =
        ((classifyingHomology A n).map (addCore T).toCatHom).hom) ∧
      (∀ T : E, σ (Multiplicative.ofAdd (isoClass T)) =
        ((classifyingHomology A n).map (secondTranslation T).toCatHom).hom) ∧
      letI := representationModule _ ρ
      letI := representationModule _ σ
      ∃ f : CoreHomology (E := E) A n →ₗ[ClassRing E] FractionHomology (E := E) A n,
        (∀ x, f x = (classifyingHomology A n).map (inclusion (E := E)).toCatHom x) ∧
        IsLocalizedModule (classDenominators E) f

section SpectralSequence

abbrev CoefficientCategory := ModuleCat.{u} ℤ
abbrev CoefficientComplex := ChainComplex CoefficientCategory.{u} ℕ
abbrev CoefficientBicomplex := ChainComplex CoefficientComplex.{u} ℕ

/-- Normalize the vertical chains. The horizontal chains are kept unnormalized
so the first page is indexed by all strings, including the degenerate ones. -/
abbrev commaDoubleComplex {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (A : CoefficientCategory.{u}) : CoefficientBicomplex.{u} :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    (((SimplicialObject.whiskering _ _).obj ((normalizedChains ℤ).obj A)).obj
      (rows.obj (commaBisimplicial F)))

abbrev totalComplex (B : CoefficientBicomplex.{u}) : CoefficientComplex.{u} :=
  HomologicalComplex₂.total B (ComplexShape.down ℕ)

/-- Column filtration of the total complex, indexed from zero. -/
abbrev columnFiltration (B : CoefficientBicomplex.{u}) :=
  _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.columnFiltration B

/-- The chains in filtration p with boundary in filtration p-r. -/
abbrev filteredCycles (B : CoefficientBicomplex.{u}) :=
  _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.Z (columnFiltration B)

/-- Divide out the lower filtration cycles and the boundaries from filtration p+r-1. -/
abbrev pageRelations (B : CoefficientBicomplex.{u}) :=
  _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.relations (columnFiltration B)

/-- Image of the column filtration on total homology. -/
abbrev homologyFiltration (B : CoefficientBicomplex.{u}) :=
  _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.homologyFiltration (columnFiltration B)

abbrev FirstQuadrantSequence :=
  SpectralSequence CoefficientCategory.{u}
    (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1

structure ColumnSpectralSequence (B : CoefficientBicomplex.{u}) where
  sequence : FirstQuadrantSequence.{u}
  pageModel (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) :
    letI : Module ℤ (filteredCycles B r p (p + q)) := (filteredCycles B r p (p + q)).module
    letI := Submodule.Quotient.module (pageRelations B r p (p + q))
    (sequence.page r hr).X (p, q) ≃ₗ[ℤ]
      (filteredCycles B r p (p + q) ⧸ pageRelations B r p (p + q))
  differential (r : ℤ) (hr : 1 ≤ r) (p q p' q' : ℕ)
      (hp : (p : ℤ) - r = p') (hq : (q : ℤ) + (r - 1) = q')
      (x : filteredCycles B r p (p + q)) :
    letI : Module ℤ (filteredCycles B r p (p + q)) := (filteredCycles B r p (p + q)).module
    letI : Module ℤ (filteredCycles B r p' (p' + q')) := (filteredCycles B r p' (p' + q')).module
    ∃ y : filteredCycles B r p' (p' + q'),
      ∃ h : p + q - 1 = p' + q',
        y.val = (eqToHom (congrArg (totalComplex B).X h))
          ((totalComplex B).d (p + q) (p + q - 1) x.val) ∧
        pageModel r hr p' q' ((sequence.page r hr).d (p, q) (p', q')
          ((pageModel r hr p q).symm (Submodule.Quotient.mk x))) = Submodule.Quotient.mk y
  /-- A representative on page `r+1` represents a cycle on page `r`.
  The transition takes the homology class of that cycle to its original class. -/
  nextPage (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
      (x : filteredCycles B (r + 1) p (p + q)) :
    letI : Module ℤ (filteredCycles B r p (p + q)) := (filteredCycles B r p (p + q)).module
    letI : Module ℤ (filteredCycles B (r + 1) p (p + q)) :=
      (filteredCycles B (r + 1) p (p + q)).module
    let hr' : 1 ≤ r + 1 := by omega
    ∃ (y : filteredCycles B r p (p + q)) (z : (sequence.page r hr).cycles (p, q)),
      y.val = x.val ∧
      pageModel r hr p q ((sequence.page r hr).iCycles (p, q) z) = Submodule.Quotient.mk y ∧
      pageModel (r + 1) hr' p q ((sequence.iso r (r + 1) (p, q) rfl hr).hom
        ((sequence.page r hr).homologyπ (p, q) z)) = Submodule.Quotient.mk x
  converges (p q : ℕ) (r : ℤ) (hr : 1 ≤ r) (_ : (p : ℤ) < r) (_ : (q : ℤ) + 1 < r) :
    letI : Module ℤ (homologyFiltration B p (p + q)) := (homologyFiltration B p (p + q)).module
    letI := Submodule.Quotient.module
      ((homologyFiltration B ((p : ℤ) - 1) (p + q)).comap (homologyFiltration B p (p + q)).subtype)
    (sequence.page r hr).X (p, q) ≃ₗ[ℤ]
      (homologyFiltration B p (p + q) ⧸
        (homologyFiltration B ((p : ℤ) - 1) (p + q)).comap
          (homologyFiltration B p (p + q)).subtype)
  /-- The stable comparison sends a genuine cycle to its class in total homology. -/
  convergesOnCycles (p q : ℕ) (r : ℤ) (hr : 1 ≤ r) (hp : (p : ℤ) < r)
      (hq : (q : ℤ) + 1 < r) (x : filteredCycles B r p (p + q)) :
    letI : Module ℤ (filteredCycles B r p (p + q)) := (filteredCycles B r p (p + q)).module
    letI : Module ℤ (homologyFiltration B p (p + q)) := (homologyFiltration B p (p + q)).module
    ∃ (z : (totalComplex B).cycles (p + q)) (y : homologyFiltration B p (p + q)),
      (totalComplex B).iCycles (p + q) z = x.val ∧
      y.val = (totalComplex B).homologyπ (p + q) z ∧
      converges p q r hr hp hq ((pageModel r hr p q).symm (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk y
  bounded (n : ℕ) : homologyFiltration B (-1) n = ⊥ ∧ homologyFiltration B n n = ⊤

abbrev fractionRows (A : CoefficientCategory.{u}) :=
  ((SimplicialObject.whiskering _ _).obj ((normalizedChains ℤ).obj A)).obj
    (rows.obj (commaBisimplicial (denominator (E := E))))

abbrev normalizeComparison (A : CoefficientCategory.{u}) :
    ((totalNormalized ℤ).obj A).obj (commaBisimplicial (denominator (E := E))) ⟶
      totalComplex (commaDoubleComplex (denominator (E := E)) A) :=
  HomologicalComplex₂.total.map (AlgebraicTopology.inclusionOfMooreComplexMap (fractionRows (E := E) A))
    (ComplexShape.down ℕ)

/-- Numerator translation fixes the denominator functor. -/
def numeratorOverBase (T : E) :
    secondTranslation T ⋙ denominator ⟶ denominator where
  app _ := 𝟙 _
  naturality X Y f := by
    change denominator.map ((secondTranslation T).map f) ≫ 𝟙 (denominator.obj Y) =
      𝟙 (denominator.obj X) ≫ denominator.map f
    have h : denominator.map ((secondTranslation T).map f) = denominator.map f := by
      exact Quotient.inductionOn f fun _ => rfl
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

abbrev numeratorOnComma (T : E) :
    commaBisimplicial (denominator (E := E)) ⟶ commaBisimplicial (denominator (E := E)) :=
  commaMap denominator (secondTranslation T) (numeratorOverBase T)

/-- The chain endomorphism obtained by applying numerator translation to the
total-category string, leaving the base filtration fixed. -/
abbrev numeratorOnTotal (A : CoefficientCategory.{u}) (T : E) :
    totalComplex (commaDoubleComplex (denominator (E := E)) A) ⟶
      totalComplex (commaDoubleComplex (denominator (E := E)) A) :=
  HomologicalComplex₂.total.map
    ((AlgebraicTopology.alternatingFaceMapComplex _).map
      (((SimplicialObject.whiskering _ _).obj ((normalizedChains ℤ).obj A)).map
        (rows.map (numeratorOnComma T)))) (ComplexShape.down ℕ)

abbrev FractionBicomplex (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : CoefficientCategory.{u}) :=
  commaDoubleComplex (denominator (E := E)) A

abbrev BaseStrings (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] (p : ℕ) :=
  ComposableArrows (Addition E) p

omit [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] in
private theorem single_eq (L : Addition E) : single (L.obj ()) = L := by
  cases L
  congr

/-- Include a core simplex in the strict fiber at the first vertex of `s`,
then use the equality arrow from its denominator as the comma arrow. -/
def coreIntoRow {p : ℕ} (s : BaseStrings E p) :
    nerve (Core E) ⟶ (rows.obj (commaBisimplicial (denominator (E := E)))).obj (op ⦋p⦌) where
  app _ := ↾fun t => ⟨s, t ⋙ fixFirst ((s.obj 0).obj ()), eqToHom (single_eq (s.obj 0))⟩
  naturality q q' f := by
    apply ConcreteCategory.hom_ext
    intro t
    change (⟨s, _, _⟩ : CommaSimplex denominator _ _) = ⟨s, _, _⟩
    congr 2
    change eqToHom (single_eq (s.obj 0)) =
      denominator.map ((fixFirst _).map (t.map _)) ≫ eqToHom (single_eq (s.obj 0)) ≫ s.map (𝟙 _)
    erw [s.map_id, Category.comp_id]
    have h : denominator.map ((fixFirst ((s.obj 0).obj ())).map (t.map (homOfLE
        (Fin.le_last (f.unop.toOrderHom (Fin.last q'.unop.len)))))) =
        𝟙 (single ((s.obj 0).obj ())) := rfl
    erw [h, Category.id_comp]
    rfl

/-- The constant base string at the zero object. -/
abbrev zeroBaseString (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (p : ℕ) : BaseStrings E p :=
  (Functor.const (Fin (p + 1))).obj (single (0 : E))

open HomologicalComplex₂ CategoryTheory.Preadditive in
/-- The zeroth column is a subcomplex of the total via its actual injections. -/
def totalColumnZeroInclusion (B : CoefficientBicomplex.{u}) : B.X 0 ⟶ totalComplex B where
  f n := ιTotal B (ComplexShape.down ℕ) 0 n n (Nat.zero_add n)
  comm' i j hij := by
    rw [show (totalComplex B).d i j =
      D₁ B (ComplexShape.down ℕ) i j + D₂ B (ComplexShape.down ℕ) i j by rfl,
      comp_add, ι_D₁, ι_D₂]
    have h₀ : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
      rw [ChainComplex.next_nat_zero]
      decide
    rw [d₁_eq_zero B _ _ _ _ h₀, zero_add, d₂_eq B _ 0 hij j (Nat.zero_add j)]
    change (1 : ℤˣ) • _ = _
    rw [one_smul]

/-- The edge chain map is the strict-fiber summand over the zero vertex followed
by the actual zeroth-column injection. -/
def initialFiberChainMap (A : CoefficientCategory.{u}) :
    ((normalizedChains ℤ).obj A).obj (nerve (Core E)) ⟶ totalComplex (FractionBicomplex E A) :=
  ((normalizedChains ℤ).obj A).map (coreIntoRow (zeroBaseString E 0)) ≫
    totalColumnZeroInclusion (FractionBicomplex E A)

/-- The class monoid acts by morphisms of spectral sequences, so the action commutes
with the page transitions. Its action on quotients is induced by the actual filtered
chain maps, including on the associated graded of total homology. -/
structure NumeratorAction (A : CoefficientCategory.{u})
    (S : ColumnSpectralSequence (FractionBicomplex E A)) where
  action : ClassMonoid E →* CategoryTheory.End S.sequence
  onCycles (T : E) (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
      (x : filteredCycles (FractionBicomplex E A) r p (p + q)) :
    let B := FractionBicomplex E A
    letI : Module ℤ (filteredCycles B r p (p + q)) := (filteredCycles B r p (p + q)).module
    ∃ y : filteredCycles B r p (p + q),
      y.val = (numeratorOnTotal A T).f (p + q) x.val ∧
      S.pageModel r hr p q (((action (Multiplicative.ofAdd (isoClass T))).asHom.hom r hr).f (p, q)
        ((S.pageModel r hr p q).symm (Submodule.Quotient.mk x))) = Submodule.Quotient.mk y
  onAbutment (T : E) (p q : ℕ) (r : ℤ) (hr : 1 ≤ r)
      (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r)
      (x : homologyFiltration (FractionBicomplex E A) p (p + q)) :
    let B := FractionBicomplex E A
    letI : Module ℤ (homologyFiltration B p (p + q)) := (homologyFiltration B p (p + q)).module
    let c := S.converges p q r hr hp hq
    ∃ y : homologyFiltration B p (p + q),
      y.val = HomologicalComplex.homologyMap (numeratorOnTotal A T) (p + q) x.val ∧
      c (((action (Multiplicative.ofAdd (isoClass T))).asHom.hom r hr).f (p, q)
        (c.symm (Submodule.Quotient.mk x))) = Submodule.Quotient.mk y

/-- Identify the abutment via the actual diagonal projection, equivariantly. -/
structure AbutmentIdentification (A : CoefficientCategory.{u}) (n : ℕ) where
  comparison : totalHomology ℤ n ≅ simplicialHomology ℤ n ⋙
    (Functor.whiskeringLeft _ _ _).obj bisimplicialDiagonal.{u}
  abutment : (totalComplex (FractionBicomplex E A)).homology n ≅ FractionHomology (E := E) A n
  projection :
    let X := commaBisimplicial (denominator (E := E))
    let H := (simplicialHomology ℤ n).obj A
    HomologicalComplex.homologyMap (normalizeComparison (E := E) A) n ≫ abutment.hom =
      (comparison.hom.app A).app X ≫ H.map (commaProjection (denominator (E := E))) ≫
        H.map (sSetTopAdj.unit.app (nerve (Fractions E)))
  equivariant (T : E) :
    HomologicalComplex.homologyMap (numeratorOnTotal A T) n ≫ abutment.hom =
      abutment.hom ≫ (classifyingHomology A n).map (secondTranslation T).toCatHom

set_option backward.isDefEq.respectTransparency false in
/-- Under that same abutment identification, the zero-vertex edge gives the
map induced by the core inclusion. -/
def abutmentComparison (A : CoefficientCategory.{u}) (n : ℕ) : Prop :=
  let edge := HomologicalComplex.homologyMap (initialFiberChainMap (E := E) A) n
  let unitMap : ((simplicialHomology ℤ n).obj A).obj (nerve (Core E)) ⟶
      CoreHomology (E := E) A n :=
    ((simplicialHomology ℤ n).obj A).map (sSetTopAdj.unit.app (nerve (Core E)))
  ∃ c : AbutmentIdentification (E := E) A n,
    edge ≫ c.abutment.hom = unitMap ≫ (classifyingHomology A n).map (inclusion (E := E)).toCatHom

/-- The summand coordinates are given by the actual strict-fiber maps on
vertical cycles, followed by the indicated injections into the total complex. -/
def firstPageSummands (A : CoefficientCategory.{u})
    (S : ColumnSpectralSequence (FractionBicomplex E A))
    (firstPage : ∀ p q : ℕ, (S.sequence.page 1).X (p, q) ≃ₗ[ℤ]
      (BaseStrings E p →₀ CoreHomology (E := E) A q)) : Prop :=
  ∀ (p q : ℕ) (s : BaseStrings E p),
    let B := FractionBicomplex E A
    let K := ((normalizedChains ℤ).obj A).obj (nerve (Core E))
    let f := ((normalizedChains ℤ).obj A).map (coreIntoRow s)
    let j := HomologicalComplex₂.ιTotal B (ComplexShape.down ℕ) p q (p + q) rfl
    let u := ((simplicialHomology ℤ q).obj A).map (sSetTopAdj.unit.app (nerve (Core E)))
    letI : Module ℤ (filteredCycles B 1 p (p + q)) := (filteredCycles B 1 p (p + q)).module
    ∀ z : K.cycles q, ∃ y : filteredCycles B 1 p (p + q),
      y.val = j (f.f q (K.iCycles q z)) ∧
      firstPage p q ((S.pageModel 1 (by decide) p q).symm (Submodule.Quotient.mk y)) =
        Finsupp.single s (u (K.homologyπ q z))

/-- An individual row face transports the strict-fiber summand when it removes
the first vertex, and leaves the core factor fixed for all other faces. -/
def rowFaceTransport (A : CoefficientCategory.{u}) : Prop :=
  ∀ (p q : ℕ) (s : BaseStrings E (p + 1))
    (f : Slots.Rep (s.obj 0) (s.obj 1))
    (_ : Slots.arrow f = s.map (homOfLE (show (0 : Fin (p + 2)) ≤ 1 from Fin.zero_le _)))
    (i : Fin (p + 2)),
    let H := (simplicialHomology ℤ q).obj A
    let X := rows.obj (commaBisimplicial (denominator (E := E)))
    H.map (coreIntoRow s ≫ X.map (SimplexCategory.δ i).op) =
      H.map (if i = 0 then nerveMap (addCore f.summand) else 𝟙 _) ≫
        H.map (coreIntoRow ((nerve (Addition E)).δ i s))

/-- The first page and its alternating face differential. The chosen representative
of the first base arrow may be any summand representative of that arrow. -/
def homologySpectralSequence : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : CoefficientCategory.{u}),
    ∃ (S : ColumnSpectralSequence (FractionBicomplex E A))
      (act : NumeratorAction A S)
      (firstPage : ∀ p q : ℕ, (S.sequence.page 1).X (p, q) ≃ₗ[ℤ]
        (BaseStrings E p →₀ CoreHomology (E := E) A q)),
      firstPageSummands A S firstPage ∧ rowFaceTransport (E := E) A ∧
      (∀ n : ℕ, abutmentComparison (E := E) A n) ∧
      (∀ (T : E) (p q : ℕ) (s : BaseStrings E p) (x : CoreHomology (E := E) A q),
        firstPage p q (((act.action (Multiplicative.ofAdd (isoClass T))).asHom.hom 1).f (p, q)
          ((firstPage p q).symm (Finsupp.single s x))) =
          Finsupp.single s ((classifyingHomology A q).map (addCore T).toCatHom x)) ∧
      ∀ (p q : ℕ) (s : BaseStrings E (p + 1))
        (f : Slots.Rep (s.obj 0) (s.obj 1))
        (_ : Slots.arrow f = s.map (homOfLE (show (0 : Fin (p + 2)) ≤ 1 from Fin.zero_le _)))
        (x : CoreHomology (E := E) A q),
        firstPage p q ((S.sequence.page 1).d (p + 1, q) (p, q)
          ((firstPage (p + 1) q).symm (Finsupp.single s x))) =
          ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
            Finsupp.single ((nerve (Addition E)).δ i s)
              (if i = 0 then (classifyingHomology A q).map (addCore f.summand).toCatHom x else x)

end SpectralSequence

end KTheoryFoundations.StabilizationHomologySpec
