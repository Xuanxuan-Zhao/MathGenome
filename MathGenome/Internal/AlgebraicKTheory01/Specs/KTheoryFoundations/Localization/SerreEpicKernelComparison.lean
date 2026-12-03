import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreQuotient
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuillenA
import Mathlib.CategoryTheory.Abelian.Subcategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v

namespace KTheoryFoundations.Specs.D04EpiKernel

open D04Serre (quotientFunctor)
open TopologyModelSpec (classifyingSpace IsWeakEquivalence)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The usual exact structure on an abelian category is characterized by short exactness. -/
def IsStandard {A : Type u} [Category.{v} A] [Abelian A]
    (E : ExactStructureData A) : Prop :=
  ∀ S : ShortComplex A, E.IsConflation S ↔ S.ShortExact

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]

/-- The Serre subcategory has finite products by extension closure. -/
theorem serreFiniteProducts : P.IsClosedUnderFiniteProducts := by
  let : P.IsClosedUnderBinaryProducts := IsClosedUnderLimitsOfShape.mk' (by
    rintro _ ⟨F, hF⟩
    let X := F.obj ⟨WalkingPair.left⟩
    let Y := F.obj ⟨WalkingPair.right⟩
    exact P.prop_of_iso (biprod.isoProd X Y ≪≫ HasLimit.isoOfNatIso (diagramIsoPair F).symm)
      (P.prop_X₂_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
        (hF _) (hF _)))
  exact IsClosedUnderFiniteProducts.mk'

attribute [local instance] serreFiniteProducts

/-- Ordinary arrows to `N` that become invertible in the Serre quotient. -/
structure Over (N : A) (E : ExactStructureData A) where
  obj : A
  hom : obj ⟶ N
  inverted : IsIso ((quotientFunctor P).map hom)

variable {P} {N : A}

/-- Span representatives of arrows in the comparison category over `N`. -/
def Compatible {E : ExactStructureData A} {X Y : Over P N E}
    (S : C03.AdmissibleSpan E X.obj Y.obj) : Prop :=
  S.l ≫ X.hom = S.r ≫ Y.hom

variable (E : ExactStructureData A)

/-- Compatibility is imposed on the usual isomorphism class of a Quillen span. -/
def Hom (X Y : Over P N E) :=
  {f : C03.SpanClass E X.obj Y.obj //
    ∃ S : C03.AdmissibleSpan E X.obj Y.obj, C03.spanClass S = f ∧ Compatible S}

variable (P N)

/-- Category of compatible Quillen spans over a fixed quotient target. -/
noncomputable instance overCategory : Category.{max u v} (Over P N E) where
  Hom := Hom E
  id X := ⟨C03.spanClass (Span.id X.obj), ⟨_, rfl, by simp [Compatible]⟩⟩
  comp {X Y Z} f g := ⟨C03.compClass E f.val g.val, by
    obtain ⟨S, hS, hs⟩ := f.property
    obtain ⟨T, hT, ht⟩ := g.property
    rw [← hS, ← hT]
    refine ⟨C03.compSpan E S T, rfl, ?_⟩
    change (pullback.fst S.r T.l ≫ S.l) ≫ X.hom =
      (pullback.snd S.r T.l ≫ T.r) ≫ Z.hom
    rw [Category.assoc, Category.assoc, hs, ← ht, ← Category.assoc, ← Category.assoc,
      pullback.condition]⟩
  id_comp {X Y} f := Subtype.ext (by
    let := C03.categoryValue E
    exact Category.id_comp (X := (⟨X.obj⟩ : QuillenObject E))
      (Y := (⟨Y.obj⟩ : QuillenObject E)) f.val)
  comp_id {X Y} f := Subtype.ext (by
    let := C03.categoryValue E
    exact Category.comp_id (X := (⟨X.obj⟩ : QuillenObject E))
      (Y := (⟨Y.obj⟩ : QuillenObject E)) f.val)
  assoc {X Y Z W} f g h := Subtype.ext (by
    let := C03.categoryValue E
    exact Category.assoc (W := (⟨X.obj⟩ : QuillenObject E))
      (X := (⟨Y.obj⟩ : QuillenObject E)) (Y := (⟨Z.obj⟩ : QuillenObject E))
      (Z := (⟨W.obj⟩ : QuillenObject E)) f.val g.val h.val)

/-- The full subcategory of epic arrows. -/
def epic : ObjectProperty (Over P N E) :=
  fun X => Epi X.hom

noncomputable abbrev EpicOver := (epic P N E).FullSubcategory

attribute [local instance] C03.categoryValue

/-- The target is Quillen's category of the Serre subcategory. -/
abbrev KernelTarget (B : ExactStructureData P.FullSubcategory) := QuillenObject B

variable {P N E}

private theorem kernel_mem (X : Over P N E) : P (kernel X.hom) :=
  ((SerreClassLocalization.isIso_map_iff (quotientFunctor P) P X.hom).1 X.inverted).1

/-- The actual kernel, regarded as an object of the Serre subcategory. -/
noncomputable def kernelObject (X : Over P N E) : P.FullSubcategory :=
  ⟨kernel X.hom, kernel_mem X⟩

/-- The span on kernels is characterized by the two commuting squares on its legs. -/
def Restricts {B : ExactStructureData P.FullSubcategory} {X Y : Over P N E}
    (S : C03.AdmissibleSpan E X.obj Y.obj)
    (T : C03.AdmissibleSpan B (kernelObject X) (kernelObject Y)) : Prop :=
  ∃ e : T.apex.obj ≅ kernel (S.l ≫ X.hom),
    T.l.hom ≫ kernel.ι X.hom = e.hom ≫ kernel.ι (S.l ≫ X.hom) ≫ S.l ∧
    T.r.hom ≫ kernel.ι Y.hom = e.hom ≫ kernel.ι (S.l ≫ X.hom) ≫ S.r

variable (P N E)

/-- The functor acts by taking kernels of the objects and restricting both legs of each span. -/
def IsKernelAction {B : ExactStructureData P.FullSubcategory}
    (F : (Over P N E ⥤ KernelTarget P B)) : Prop :=
  letI := overCategory P N E
  letI := C03.categoryValue B
  ∃ obj_eq : ∀ X, F.obj X = (⟨kernelObject X⟩ : KernelTarget P B),
    ∀ (X Y : Over P N E) (S : C03.AdmissibleSpan E X.obj Y.obj) (hS : Compatible S),
      ∃ T : C03.AdmissibleSpan B (kernelObject X) (kernelObject Y),
        Restricts S T ∧
        F.map (⟨C03.spanClass S, ⟨S, rfl, hS⟩⟩ : X ⟶ Y) =
          eqToHom (obj_eq X) ≫ C03.spanClass T ≫ eqToHom (obj_eq Y).symm

/-- The kernel construction gives a functor on the entire comparison category. -/
def KernelFunctorExists : Prop :=
  ∀ (B : ExactStructureData P.FullSubcategory), IsStandard B →
    ∃ F : (Over P N E ⥤ KernelTarget P B), IsKernelAction P N E F

/-- The kernel construction with the usual exact structure on the Serre subcategory. -/
def KernelConstruction : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    (N : A) (E : ExactStructureData A), KernelFunctorExists P N E

/-- The actual classifying-space map of the epic restriction is a weak equivalence. -/
def EpicKernelComparison : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    (N : A) (E : ExactStructureData A) (B : ExactStructureData P.FullSubcategory),
    IsStandard E → IsStandard B →
    ∀ F : Over P N E ⥤ KernelTarget P B, IsKernelAction P N E F →
      IsWeakEquivalence (classifyingSpace.map (((epic P N E).ι ⋙ F).toCatHom)).hom

section Reflection
variable {B : ExactStructureData P.FullSubcategory}

/-- The comma category of the epic kernel functor over a fixed object. -/
abbrev KernelComma (F : Over P N E ⥤ KernelTarget P B) (T : KernelTarget P B) :=
  CostructuredArrow ((epic P N E).ι ⋙ F) T

variable {P N E}

/-- The full subcategory where the right leg of the marking span is invertible. -/
def rightSaturated (F : Over P N E ⥤ KernelTarget P B) (T : KernelTarget P B) :
    ObjectProperty (KernelComma P N E F T) :=
  fun x => ∃ S : C03.AdmissibleSpan B (F.obj x.left.obj).obj T.obj,
    IsIso S.r ∧ C03.spanClass S = x.hom

/-- The identity epi over the fixed target. -/
def identityEpicOver : EpicOver P N E :=
  let x : Over P N E := ⟨N, 𝟙 N, by rw [CategoryTheory.Functor.map_id]; infer_instance⟩
  ⟨x, show Epi (𝟙 N) by infer_instance⟩

/-- The universal arrow into the right-saturated subcategory, with its pushout and quotient
descriptions. The quotient by the lower layer carries the induced inclusion of the source
kernel. The reflected extension is its pushout along the source kernel inclusion. -/
def HasKernelReflection (F : Over P N E ⥤ KernelTarget P B)
    (obj_eq : ∀ X, F.obj X = (⟨kernelObject X⟩ : KernelTarget P B))
    (T : KernelTarget P B) : Prop :=
  ∀ (x : KernelComma P N E F T)
    (S : C03.AdmissibleSpan B (kernelObject x.left.obj) T.obj),
    C03.spanClass S = eqToHom (obj_eq x.left.obj).symm ≫ x.hom →
    ∃ (y : KernelComma P N E F T) (η : x ⟶ y)
      (m : x.left.obj.obj ⟶ y.left.obj.obj) (t : T.obj.obj ⟶ y.left.obj.obj),
      IsPushout (S.l.hom ≫ kernel.ι x.left.obj.hom) S.r.hom m t ∧
      (∃ (Q : A) (v : T.obj.obj ⟶ Q) (k : kernel x.left.obj.hom ⟶ Q)
        (n : Q ⟶ y.left.obj.obj),
        (∃ w : (kernel.ι S.l.hom ≫ S.r.hom) ≫ v = 0,
          Nonempty (IsColimit (CokernelCofork.ofπ v w))) ∧
        IsPushout S.r.hom S.l.hom v k ∧ Mono k ∧
        IsPushout (kernel.ι x.left.obj.hom) k m n ∧ v ≫ n = t) ∧
      rightSaturated F T y ∧
      (∃ hm : C03.inflations E m,
        η.left.hom.val = C03.spanClass ⟨x.left.obj.obj, 𝟙 _, m, E.admissibleEpi_id _, hm⟩) ∧
      (∃ (q : T.obj ⟶ (F.obj y.left.obj).obj) (hq : C03.deflations B q),
        C03.spanClass ⟨T.obj, q, 𝟙 _, hq, B.admissibleMono_id _⟩ = y.hom ∧
        q.hom ≫ eqToHom (congrArg (fun V : KernelTarget P B => V.obj.obj) (obj_eq y.left.obj)) ≫
          kernel.ι y.left.obj.hom = t) ∧
      ∀ (z : KernelComma P N E F T), rightSaturated F T z →
        ∀ f : x ⟶ z,
          (∃! g : y ⟶ z, η ≫ g = f) ∧
          ∀ (g : y ⟶ z), η ≫ g = f →
            ∀ (D : C03.AdmissibleSpan E x.left.obj.obj z.left.obj.obj),
              C03.spanClass D = f.left.hom.val →
              ∃ (q : z.left.obj.obj ⟶ y.left.obj.obj) (hq : C03.deflations E q)
                (w : (kernel.ι D.l ≫ D.r) ≫ q = 0),
                Nonempty (IsColimit (CokernelCofork.ofπ q w)) ∧
                g.left.hom.val = C03.spanClass ⟨z.left.obj.obj, q, 𝟙 _,
                  hq, E.admissibleMono_id _⟩

/-- The identity arrow over the target, marked by the span with zero left leg and
identity right leg, is initial in the right-saturated comma subcategory. -/
def HasSaturatedInitial (F : Over P N E ⥤ KernelTarget P B) (T : KernelTarget P B) : Prop :=
  ∃ (x : (rightSaturated F T).FullSubcategory),
    x.obj.left = (identityEpicOver : EpicOver P N E) ∧
    (∃ hp : C03.deflations B (0 : T.obj ⟶ (F.obj x.obj.left.obj).obj),
      x.obj.hom = C03.spanClass ⟨T.obj, 0, 𝟙 _, hp, B.admissibleMono_id _⟩) ∧
    Nonempty (IsInitial x)

/-- The reflection and the initial object are valid for each object of the Serre subcategory. -/
def KernelCommaReflection : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    (N : A) (E : ExactStructureData A) (B : ExactStructureData P.FullSubcategory),
    IsStandard E → IsStandard B →
    ∀ (F : Over P N E ⥤ KernelTarget P B), IsKernelAction P N E F →
      ∃ obj_eq : ∀ X, F.obj X = (⟨kernelObject X⟩ : KernelTarget P B),
        ∀ T : KernelTarget P B, HasKernelReflection F obj_eq T ∧ HasSaturatedInitial F T

end Reflection

set_option linter.checkUnivs false

def OverType := type_of% (@Over)
abbrev overValue : OverType := @Over

def OverCategoryType := type_of% (@overCategory)
noncomputable abbrev overCategoryValue : OverCategoryType := @overCategory

def EpicOverType := type_of% (@EpicOver)
noncomputable abbrev epicOverValue : EpicOverType := @EpicOver

def KernelObjectType := type_of% (@kernelObject)
noncomputable abbrev kernelObjectValue : KernelObjectType := @kernelObject

end KTheoryFoundations.Specs.D04EpiKernel
