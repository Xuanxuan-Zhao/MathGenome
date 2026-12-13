import Mathlib.CategoryTheory.Adjunction.Additive
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhMonodromy
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh
namespace GeoVolumeTwo.Recollement
set_option backward.isDefEq.respectTransparency false
open scoped Classical

abbrev X := CochainComplex (Sh Line) ℤ
abbrev U := CochainComplex (Sh OpenLine) ℤ
abbrev V := CochainComplex Vec ℤ
abbrev J := TopCat.Sheaf.pushforward Vec RH.j
abbrev S := stalk origin
abbrev Zp : Vec ⥤ Sh Line := skyscraperSheafFunctor origin
abbrev oj : openPull ⊣ J := TopCat.Sheaf.pullbackPushforwardAdjunction Vec RH.j
abbrev pt : S ⊣ Zp := stalkSkyscraperSheafAdjunction origin
instance : J.Additive := ⟨by intros; rfl⟩
instance : Zp.Additive := by
  exact pt.right_adjoint_additive
abbrev push := J.mapHomologicalComplex (ComplexShape.up ℤ)
abbrev sky := Zp.mapHomologicalComplex (ComplexShape.up ℤ)
abbrev res := openPull.mapHomologicalComplex (ComplexShape.up ℤ)
abbrev atZero := S.mapHomologicalComplex (ComplexShape.up ℤ)
def unit (K : X) : K ⟶ sky.obj (atZero.obj K) where
  f n := pt.unit.app (K.X n)
  comm' := by intro i j _; exact (pt.unit.naturality (K.d i j)).symm
def diff (I : U) (A : V) (s : A ⟶ atZero.obj (push.obj I)) :=
  biprod.desc (unit (push.obj I)) (-sky.map s)
abbrev glue (I : U) (A : V) (s : A ⟶ atZero.obj (push.obj I)) :=
  mappingCocone (diff I A s)

variable (K : X) (I : U) (A : V) (s : A ⟶ atZero.obj (push.obj I))

abbrev DataAt (n : ℤ) :=
  Cochain (res.obj K) I n × Cochain (atZero.obj K) A n ×
    Cochain (atZero.obj K) (atZero.obj (push.obj I)) (n-1)

def pair {n : ℤ} (t : DataAt K I A n) :
    Cochain K (push.obj I ⊞ sky.obj A) n :=
  Cochain.mk fun p q h =>
    oj.homEquiv _ _ (t.1.v p q h) ≫ (biprod.inl : push.obj I ⟶ _ ⊞ sky.obj A).f q +
    pt.homEquiv _ _ (t.2.1.v p q h) ≫ (biprod.inr : sky.obj A ⟶ push.obj I ⊞ _).f q

def witness {n : ℤ} (t : DataAt K I A n) :
    Cochain K (sky.obj (atZero.obj (push.obj I))) (n-1) :=
  Cochain.mk fun p q h => pt.homEquiv _ _ (t.2.2.v p q h)

def pack (n : ℤ) (t : DataAt K I A n) : Cochain K (glue I A s) n :=
  mappingCocone.liftCochain (diff I A s) (pair K I A t) (witness K I A t) (by omega)

end GeoVolumeTwo.Recollement

namespace Specs.GeoVolumeTwo.RhRecollement
open _root_.GeoVolumeTwo.Recollement
set_option backward.isDefEq.respectTransparency false

def recovery : Prop :=
  ∀ (P : D Line) (L : LS), OpenShift P L.val → ∀ R : _root_.GeoVolumeTwo.Rh.Resolution L,
    ∃ (K : X) (_ : DerivedCategory.Q.obj K ≅ P) (u : K ⟶ push.obj R.I)
      (v : res.obj K ⟶ R.I), QuasiIso v ∧
      (∀ n, u.f n = oj.homEquiv _ _ (v.f n)) ∧
      ∃ f : K ⟶ glue R.I (atZero.obj K) (atZero.map u), QuasiIso f ∧
        f ≫ mappingCocone.fst _ = biprod.lift u (unit K)

def costalk : Prop :=
  ∀ (I : U), I.IsKInjective → ∀ (A : V) (s : A ⟶ atZero.obj (push.obj I)),
    (glue I A s).IsKInjective ∧
    HasCostalk origin (DerivedCategory.Q.obj (glue I A s))
      (DerivedCategory.Q.obj (mappingCocone s))

def uniqueness : Prop :=
  ∀ (P : D Line) (A B : DV),
    (HasStalk origin P A → HasStalk origin P B → Nonempty (A ≅ B)) ∧
    (HasCostalk origin P A → HasCostalk origin P B → Nonempty (A ≅ B))

def mappings : Prop :=
  ∀ (K : X) (I : U) (A : V) (s : A ⟶ atZero.obj (push.obj I)) (n : ℤ),
    Function.Bijective (pack K I A s n) ∧
    ∀ t, δ n (n+1) (pack K I A s n t) =
      (δ n (n+1) (pair K I A t)).comp (mappingCocone.inl (diff I A s)) (add_zero _) -
      (δ (n-1) n (witness K I A t) +
        (pair K I A t).comp (Cochain.ofHom (diff I A s)) (add_zero n)).comp
          (mappingCocone.inr (diff I A s)).1 rfl

def twoTerm : Prop :=
  ∀ (A C : V) (s : A ⟶ C) (W : Vec) (T : W ≅ W)
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj (cell T)),
    (∀ n, FiniteDimensional ℂ (HV (DerivedCategory.Q.obj A) n)) →
    (∀ n, 0 < n → IsZero (HV (DerivedCategory.Q.obj A) n)) →
    (∀ n, n < 0 → IsZero (HV (DerivedCategory.Q.obj (mappingCocone s)) n)) →
    ∃ (Y Z : Vec) (_ : FiniteDimensional ℂ Y) (_ : FiniteDimensional ℂ Z)
      (d : Y ⟶ Z) (a : double d step ⟶ A) (b : double d step ⟶ cell T),
      QuasiIso a ∧ DerivedCategory.Q.map (a ≫ s) ≫ e.hom = DerivedCategory.Q.map b ∧
      ∀ x : Y, d x = 0 → b.f (-1) ((doubleXIso₀ d step).inv x) = 0 → x = 0

end Specs.GeoVolumeTwo.RhRecollement
