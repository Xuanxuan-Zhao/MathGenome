import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ComplexPoints
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Topology
open CategoryTheory.Limits
namespace GeoVolumeTwo.AnalyticD
open Analytification Differential
set_option backward.isDefEq.respectTransparency false

abbrev Vec := ModuleCat.{0} ℂ
abbrev Sh (T : TopCat.{0}) := T.Sheaf Vec
instance (T : TopCat.{0}) : HasDerivedCategory.{1} (Sh T) :=
  HasDerivedCategory.standard _
instance : HasDerivedCategory.{1} Vec := HasDerivedCategory.standard _
abbrev D (T : TopCat.{0}) := DerivedCategory (Sh T)
abbrev DV := DerivedCategory Vec

variable {T : TopCat.{0}}
abbrev Sec (F : Sh T) (U : Opens T) := ↥(F.obj.obj (op U))
abbrev restrict (F : Sh T) {U V : Opens T} (h : V ≤ U) :=
  F.obj.map (homOfLE h).op

def LocalSystem (F : Sh T) : Prop :=
  ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r : ℕ,
    let j : TopCat.of U ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    Nonempty ((TopCat.Sheaf.pullback Vec j).obj F ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of U)) Vec).obj
        (ModuleCat.of ℂ (Fin r → ℂ)))

def stalk (x : T) : Sh T ⥤ Vec :=
  TopCat.Sheaf.forget _ T ⋙ TopCat.Presheaf.stalkFunctor _ x

instance (x : T) : (stalk x).Additive := by unfold stalk; infer_instance

def HasStalk (x : T) (P : D T) (A : DV) : Prop :=
  ∃ K : CochainComplex (Sh T) ℤ, Nonempty (DerivedCategory.Q.obj K ≅ P) ∧
    Nonempty (DerivedCategory.Q.obj (((stalk x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K) ≅ A)

/-- Right derived sections with support at a closed point. -/
def HasCostalk (x : T) (P : D T) (A : DV) : Prop :=
  ∃ I : CochainComplex (Sh T) ℤ, I.IsKInjective ∧
    Nonempty (DerivedCategory.Q.obj I ≅ P) ∧
    ∃ C : CochainComplex Vec ℤ, Nonempty (DerivedCategory.Q.obj C ≅ A) ∧
    ∃ e : ∀ i, C.X i →ₗ[ℂ] Sec (I.X i) ⊤,
      (∀ i, Function.Injective (e i)) ∧
      (∀ i s, s ∈ Set.range (e i) ↔ ∀ U : Opens T, x ∉ U →
        restrict (I.X i) (show U ≤ ⊤ from le_top) s = 0) ∧
      ∀ i j s, e j (C.d i j s) = (I.d i j).hom.app (op ⊤) (e i s)


/-- A sheaf of functions, with faithful evaluation on every open. -/
structure Functions (T : TopCat.{0}) where
  F : Sh T
  ev : ∀ U : Opens T, Sec F U →ₗ[ℂ] (U → ℂ)
  faithful : ∀ U, Function.Injective (ev U)
  natural : ∀ {U V} (h : V ≤ U) (f : Sec F U) (x : V),
    ev V (restrict F h f) x = ev U f ⟨x.val, h x.property⟩
  one : ∀ U, Sec F U
  unit : ∀ U, ev U (one U) = 1
  mul : ∀ {U}, Sec F U → Module.End ℂ (Sec F U)
  product : ∀ {U} (f g : Sec F U), ev U (mul f g) = ev U f * ev U g

abbrev An (X : Space) := TopCat.of (Points X)

open Filter in
def Holomorphic (X : Space) [Fact (good X)] (B : AnalyticFunctor)
    (O : Functions (An X)) : Prop :=
  affineSheaf B ∧ closedSubspaces B ∧ etaleComparison B ∧ productGerms B ∧
  holomorphicAtlas B ∧ ∀ (U : Opens (An X)) (f : U → ℂ),
    f ∈ Set.range (O.ev U) ↔ ∀ x : U, ∃ s ∈ (B.O X).sections x.val,
      ∀ᶠ y in 𝓝 (x.val : Points X), ∀ h : y ∈ U, (B.O X).ev y (s y) = f ⟨y,h⟩

variable {O : Functions T} {U V : Opens T}
abbrev Operator (O : Functions T) (U : Opens T) :=
  ∀ W : Set.Iic U, Module.End ℂ (Sec O.F W.val)

def cut (h : V ≤ U) (P : Operator O U) : Operator O V :=
  fun W => P ⟨W.val,W.property.trans h⟩

def times (O : Functions T) (f : Sec O.F U) : Operator O U :=
  fun W => O.mul (restrict O.F W.property f)

def Natural (P : Operator O U) : Prop :=
  ∀ V (h : V ≤ U) W (k : W ≤ V) (f : Sec O.F V),
    restrict O.F k (P ⟨V,h⟩ f) = P ⟨W,k.trans h⟩ (restrict O.F k f)

def orderTest : ℕ → ∀ {U : Opens T}, Operator O U → Prop
  | 0, _, P => P = 0
  | m+1, U, P => ∀ V (h : V ≤ U) (f : Sec O.F V),
      orderTest m (cut h P * times O f - times O f * cut h P)

/-- Order need only be locally bounded on analytic opens. -/
def DifferentialOperator (P : Operator O U) : Prop :=
  Natural P ∧ ∀ x ∈ U, ∃ V : Opens T, ∃ h : V ≤ U, x ∈ V ∧
    ∃ m : ℕ, orderTest (m+1) (cut h P)

def VectorField (P : Operator O U) : Prop :=
  Natural P ∧ ∀ V (h : V ≤ U) (f g : Sec O.F V),
    P ⟨V,h⟩ (O.mul f g) = O.mul (P ⟨V,h⟩ f) g + O.mul f (P ⟨V,h⟩ g)

structure OModule (O : Functions T) where
  F : Sh T
  mul : ∀ {U}, Sec O.F U →ₗ[ℂ] Module.End ℂ (Sec F U)
  unit : ∀ U, mul (O.one U) = 1
  product : ∀ {U} (f g : Sec O.F U), mul (O.mul f g) = mul f * mul g
  natural : ∀ {U V} (h : V ≤ U) (f : Sec O.F U) (s : Sec F U),
    restrict F h (mul f s) = mul (restrict O.F h f) (restrict F h s)

abbrev Action (M : OModule O) :=
  ∀ {U : Opens T}, Operator O U → Module.End ℂ (Sec M.F U)

structure DModule (O : Functions T) extends OModule O where
  act : Action toOModule
  outside : ∀ {U} (P : Operator O U), ¬ DifferentialOperator P → act P = 0
  add : ∀ {U} (P Q : Operator O U), DifferentialOperator P → DifferentialOperator Q →
    act (P+Q) = act P + act Q
  comp : ∀ {U} (P Q : Operator O U), DifferentialOperator P → DifferentialOperator Q →
    act (P*Q) = act P * act Q
  functions : ∀ {U} (f : Sec O.F U), act (times O f) = mul f
  localAction : ∀ {U V} (h : V ≤ U) (P : Operator O U), DifferentialOperator P →
    ∀ s : Sec F U, restrict F h (act P s) = act (cut h P) (restrict F h s)

structure Connection (M : OModule O) where
  nabla : Action M
  outside : ∀ {U} (P : Operator O U), ¬ VectorField P → nabla P = 0
  add : ∀ {U} (P Q : Operator O U), VectorField P → VectorField Q →
    nabla (P+Q) = nabla P + nabla Q
  scalar : ∀ {U} (P : Operator O U) (f : Sec O.F U), VectorField P →
    nabla (times O f * P) = M.mul f * nabla P
  leibniz : ∀ {U} (P : Operator O U) (f : Sec O.F U), VectorField P →
    ∀ s : Sec M.F U, nabla P (M.mul f s) =
      M.mul (P ⟨U,show U ≤ U from le_rfl⟩ f) s + M.mul f (nabla P s)
  natural : ∀ {U V} (h : V ≤ U) (P : Operator O U), VectorField P →
    ∀ s : Sec M.F U, restrict M.F h (nabla P s) =
      nabla (cut h P) (restrict M.F h s)

variable {M : OModule O}

def Flat (c : Connection M) : Prop :=
  ∀ {U} (P Q : Operator O U), VectorField P → VectorField Q →
    c.nabla P * c.nabla Q - c.nabla Q * c.nabla P = c.nabla (P*Q-Q*P)

def Horizontal (c : Connection M) (H : Sh T) : Prop :=
  ∃ i : H ⟶ M.F, Mono i ∧ ∀ U (s : Sec M.F U),
    s ∈ Set.range (i.hom.app (op U)) ↔
    ∀ V (h : V ≤ U) (P : Operator O V), VectorField P →
      c.nabla P (restrict M.F h s) = 0

def Induces (L : DModule O) (c : Connection L.toOModule) : Prop :=
  ∀ {U} (P : Operator O U), VectorField P → c.nabla P = L.act P

def StructureModule (L : DModule O) : Prop :=
  ∃ i : L.F ≅ O.F, ∀ {U} (P : Operator O U), DifferentialOperator P →
    ∀ s : Sec L.F U, i.hom.hom.app (op U) (L.act P s) =
      P ⟨U,show U ≤ U from le_rfl⟩ (i.hom.hom.app (op U) s)

variable {L N : DModule O}

def LinearOverD (f : L.F ⟶ N.F) : Prop :=
  ∀ {U} (P : Operator O U), DifferentialOperator P → ∀ s : Sec L.F U,
    f.hom.app (op U) (L.act P s) = N.act P (f.hom.app (op U) s)

def DInjective (J : DModule O) : Prop :=
  ∀ (A B : DModule O) (i : A.F ⟶ B.F), Mono i → LinearOverD (L := A) (N := B) i →
    ∀ f : A.F ⟶ J.F, LinearOverD (L := A) (N := J) f →
      ∃ g : B.F ⟶ J.F, LinearOverD (L := B) (N := J) g ∧ i ≫ g = f

/-- A nonnegative injective resolution, with the underlying quasi-isomorphism
checked in the abelian category of complex sheaves. -/
structure Resolution (N : DModule O) where
  I : CochainComplex (Sh T) ℤ
  term : ℤ → DModule O
  iso : ∀ i, I.X i ≅ (term i).F
  inj : ∀ i, DInjective (term i)
  nonneg : ∀ i : ℤ, i < 0 → IsZero (I.X i)
  linear : ∀ i j, LinearOverD (L := term i) (N := term j)
    ((iso i).inv ≫ I.d i j ≫ (iso j).hom)
  aug : (CochainComplex.singleFunctor (Sh T) 0).obj N.F ⟶ I
  exact : QuasiIso aug
  augLinear : LinearOverD (L := N) (N := term 0)
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N.F).inv ≫ aug.f 0 ≫ (iso 0).hom)

abbrev Family (A B : DModule O) (U : Opens T) :=
  ∀ V : Set.Iic U, Sec A.F V.val →ₗ[ℂ] Sec B.F V.val

def LocalHom (A B : DModule O) (f : Family A B U) : Prop :=
  ∀ V (h : V ≤ U) (s : Sec A.F V),
    (∀ W (k : W ≤ V), restrict B.F k (f ⟨V,h⟩ s) =
      f ⟨W,k.trans h⟩ (restrict A.F k s)) ∧
    ∀ P : Operator O V, DifferentialOperator P →
      f ⟨V,h⟩ (A.act P s) = B.act P (f ⟨V,h⟩ s)

/-- In every degree the sections on U are all D-linear sheaf maps on U.
The differential is postcomposition with the resolution differential. -/
def HomComplex (A : DModule O) (R : Resolution N) (C : CochainComplex (Sh T) ℤ) : Prop :=
  ∃ e : ∀ i U, Sec (C.X i) U →ₗ[ℂ] Family A (R.term i) U,
    (∀ i U, Function.Injective (e i U)) ∧
    (∀ i U f, f ∈ Set.range (e i U) ↔ LocalHom A (R.term i) f) ∧
    (∀ i U V (h : V ≤ U) s (W : Set.Iic V),
      e i V (restrict (C.X i) h s) W = e i U s ⟨W.val,W.property.trans h⟩) ∧
    ∀ i j U s (V : Set.Iic U) t,
      e j U ((C.d i j).hom.app (op U) s) V t =
        ((R.iso i).inv ≫ R.I.d i j ≫ (R.iso j).hom).hom.app (op V.val) (e i U s V t)

def RHom (A B : DModule O) (K : D T) : Prop :=
  ∃ (R : Resolution B) (C : CochainComplex (Sh T) ℤ),
    HomComplex A R C ∧ Nonempty (DerivedCategory.Q.obj C ≅ K)

def DR (n : ℕ) (A : DModule O) (P : D T) : Prop :=
  ∃ (B : DModule O) (K : D T), StructureModule B ∧ RHom B A K ∧
    Nonempty (K⟦(n : ℤ)⟧ ≅ P)

def Sol (n : ℕ) (A : DModule O) (P : D T) : Prop :=
  ∃ (B : DModule O) (K : D T), StructureModule B ∧ RHom A B K ∧
    Nonempty (K⟦(n : ℤ)⟧ ≅ P)

section Algebraic
variable {X : Space}
def AlgebraicField {U : X.left.Opens} (P : Op X U) : Prop :=
  SheafEnd P ∧ ∀ V (h : V ≤ U) (f g : Γ(X.left,V)),
    P ⟨V,h⟩ (f*g) = P ⟨V,h⟩ f * g + f * P ⟨V,h⟩ g

structure AlgebraicConnection (X : Space) (E : X.left.Modules) where
  nabla : ∀ {U : X.left.Opens}, Op X U → AddMonoid.End Γ(E,U)
  outside : ∀ {U} (P : Op X U), ¬ AlgebraicField P → nabla P = 0
  add : ∀ {U} (P Q : Op X U), AlgebraicField P → AlgebraicField Q →
    nabla (P+Q) = nabla P + nabla Q
  scalar : ∀ {U} (P : Op X U) (f : Γ(X.left,U)), AlgebraicField P →
    ∀ s : Γ(E,U), nabla (mult f * P) s = f • nabla P s
  leibniz : ∀ {U} (P : Op X U) (f : Γ(X.left,U)), AlgebraicField P →
    ∀ s : Γ(E,U), nabla P (f • s) =
      P ⟨U,show U ≤ U from le_rfl⟩ f • s + f • nabla P s
  natural : ∀ {U V} (h : V ≤ U) (P : Op X U), AlgebraicField P →
    ∀ s : Γ(E,U), E.presheaf.map (homOfLE h).op (nabla P s) =
      nabla (res h P) (E.presheaf.map (homOfLE h).op s)

def AlgebraicFlat {E : X.left.Modules} (c : AlgebraicConnection X E) : Prop :=
  ∀ {U} (P Q : Op X U), AlgebraicField P → AlgebraicField Q →
    c.nabla P * c.nabla Q - c.nabla Q * c.nabla P = c.nabla (P*Q-Q*P)

def Above (X : Space) (V : Opens (An X)) (U : X.left.Opens) : Prop :=
  ∀ x : V, underlying (X := X) x.val ∈ U

variable [Fact (good X)] {B : AnalyticFunctor} {H : Functions (An X)}

structure RegularMap (X : Space) [Fact (good X)] (B : AnalyticFunctor)
    (H : Functions (An X)) where
  pull : ∀ {U V}, Above X V U → Γ(X.left,U) → Sec H.F V
  value : ∀ {U V} (h : Above X V U) f (x : V),
    H.ev V (pull h f) x = (B.O X).ev x.val ((B.O X).reg x.val
      (X.left.presheaf.germ U _ (h x) f))

variable {r : RegularMap X B H} {A : LeftModule X}

/-- Semilinear maps out of the inverse image, specified on all pairs of opens. -/
structure Comparison (r : RegularMap X B H) (A : LeftModule X) (E : OModule H) where
  pull : ∀ {U V}, Above X V U → Sections A U →+ Sec E.F V
  scalar : ∀ {U V} (h : Above X V U) (f : Γ(X.left,U)) s,
    pull h (f • s) = E.mul (r.pull h f) (pull h s)
  natural : ∀ {U V U' V'} (h : Above X V U) (h' : Above X V' U')
    (i : U' ≤ U) (j : V' ≤ V) s,
    restrict E.F j (pull h s) = pull h' (rest A i s)

/-- Universal property of O_an tensor over the inverse image of O_alg. -/
def ScalarExtension {E : OModule H} (a : Comparison r A E) : Prop :=
  ∀ (G : OModule H) (b : Comparison r A G), ∃! f : E.F ⟶ G.F,
    (∀ U (g : Sec H.F U) s, f.hom.app (op U) (E.mul g s) =
      G.mul g (f.hom.app (op U) s)) ∧
    ∀ U V (h : Above X V U) s, f.hom.app (op V) (a.pull h s) = b.pull h s

def ExtendsField {U V} (r : RegularMap X B H) (_h : Above X V U)
    (P : Op X U) (Q : Operator H V) : Prop :=
  AlgebraicField P ∧ VectorField Q ∧
    ∀ U' V' (i : U' ≤ U) (j : V' ≤ V) (k : Above X V' U') (f : Γ(X.left,U')),
      Q ⟨V',j⟩ (r.pull k f) = r.pull k (P ⟨U',i⟩ f)

def Analytifies (n : ℕ) (A : LeftModule X) (E : DModule H) : Prop :=
  SmoothOfRelativeDimension n X.hom ∧ SmoothVariety X ∧
  ∃ B : AnalyticFunctor, Holomorphic X B H ∧
  ∃ (r : RegularMap X B H) (a : Comparison r A E.toOModule), ScalarExtension a ∧
    (∀ U V (h : Above X V U) (P : Op X U), AlgebraicField P →
      ∃ Q : Operator H V, ExtendsField r h P Q) ∧
    ∀ U V (h : Above X V U) (P : Op X U) (Q : Operator H V), ExtendsField r h P Q →
      ∀ (g : Sec H.F V) s, E.act Q (E.mul g (a.pull h s)) =
        E.mul (Q ⟨V,show V ≤ V from le_rfl⟩ g) (a.pull h s) +
        E.mul g (a.pull h (A.act P s))
end Algebraic

def AlgebraicDR {X : Space} [Fact (good X)] (n : ℕ) (A : LeftModule X)
    (P : D (An X)) : Prop :=
  ∃ (H : Functions (An X)) (E : DModule H), Analytifies n A E ∧ DR n E P

def AlgebraicSol {X : Space} [Fact (good X)] (n : ℕ) (A : LeftModule X)
    (P : D (An X)) : Prop :=
  ∃ (H : Functions (An X)) (E : DModule H), Analytifies n A E ∧ Sol n E P

end GeoVolumeTwo.AnalyticD
namespace Specs.GeoVolumeTwo.DopAnalytic
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Analytification GeoVolumeTwo.Differential

def ShType := TopCat.{0} → Type 1

def DType := TopCat.{0} → Type 1

def DVType := Type 1

def LocalSystemType := {T : TopCat.{0}} → Sh T → Prop

def stalkType := {T : TopCat.{0}} → T → Sh T ⥤ Vec

def HasStalkType := {T : TopCat.{0}} → T → D T → DV → Prop

def HasCostalkType := {T : TopCat.{0}} → T → D T → DV → Prop

def FunctionsType := TopCat.{0} → Type 1

def HolomorphicType := (X : Space) → [Fact (good X)] → AnalyticFunctor → Functions (An X) → Prop

def OperatorType := {T : TopCat.{0}} → Functions T → Opens T → Type

def DifferentialOperatorType := {T : TopCat.{0}} → {O : Functions T} → {U : Opens T} → Operator O U → Prop

def VectorFieldType := {T : TopCat.{0}} → {O : Functions T} → {U : Opens T} → Operator O U → Prop

def OModuleType := {T : TopCat.{0}} → Functions T → Type 1

def DModuleType := {T : TopCat.{0}} → Functions T → Type 1

def ConnectionType := {T : TopCat.{0}} → {O : Functions T} → OModule O → Type

def FlatType := {T : TopCat.{0}} → {O : Functions T} → {M : OModule O} → Connection M → Prop

def HorizontalType := {T : TopCat.{0}} → {O : Functions T} → {M : OModule O} → Connection M → Sh T → Prop

def InducesType := {T : TopCat.{0}} → {O : Functions T} → (L : DModule O) → Connection L.toOModule → Prop

def StructureModuleType := {T : TopCat.{0}} → {O : Functions T} → DModule O → Prop

def LinearOverDType := {T : TopCat.{0}} → {O : Functions T} → {L N : DModule O} → (L.F ⟶ N.F) → Prop

def ResolutionType := {T : TopCat.{0}} → {O : Functions T} → DModule O → Type 1

def HomComplexType := {T : TopCat.{0}} → {O : Functions T} → {N : DModule O} → DModule O → Resolution N → CochainComplex (Sh T) ℤ → Prop

def RHomType := {T : TopCat.{0}} → {O : Functions T} → DModule O → DModule O → D T → Prop

def DRType := {T : TopCat.{0}} → {O : Functions T} → ℕ → DModule O → D T → Prop

def SolType := {T : TopCat.{0}} → {O : Functions T} → ℕ → DModule O → D T → Prop

def AlgebraicFieldType := {X : Space} → {U : X.left.Opens} → Op X U → Prop

def AlgebraicConnectionType := (X : Space) → X.left.Modules → Type

def AlgebraicFlatType := {X : Space} → {E : X.left.Modules} → AlgebraicConnection X E → Prop

def RegularMapType := (X : Space) → [Fact (good X)] → AnalyticFunctor → Functions (An X) → Type

def ComparisonType := {X : Space} → [Fact (good X)] → {B : AnalyticFunctor} → {H : Functions (An X)} → RegularMap X B H → LeftModule X → OModule H → Type

def ScalarExtensionType := {X : Space} → [Fact (good X)] → {B : AnalyticFunctor} → {H : Functions (An X)} → {r : RegularMap X B H} → {A : LeftModule X} → {E : OModule H} → Comparison r A E → Prop

def AnalytifiesType := {X : Space} → [Fact (good X)] → {H : Functions (An X)} → ℕ → LeftModule X → DModule H → Prop

def AlgebraicDRType := {X : Space} → [Fact (good X)] → ℕ → LeftModule X → D (An X) → Prop

def AlgebraicSolType := {X : Space} → [Fact (good X)] → ℕ → LeftModule X → D (An X) → Prop

def FunctionsValue := @GeoVolumeTwo.AnalyticD.Functions

def OModuleValue := @GeoVolumeTwo.AnalyticD.OModule

def DModuleValue := @GeoVolumeTwo.AnalyticD.DModule

def ConnectionValue := @GeoVolumeTwo.AnalyticD.Connection

def ResolutionValue := @GeoVolumeTwo.AnalyticD.Resolution

def AlgebraicConnectionValue := @GeoVolumeTwo.AnalyticD.AlgebraicConnection

def RegularMapValue := @GeoVolumeTwo.AnalyticD.RegularMap

def ComparisonValue := @GeoVolumeTwo.AnalyticD.Comparison

end Specs.GeoVolumeTwo.DopAnalytic
