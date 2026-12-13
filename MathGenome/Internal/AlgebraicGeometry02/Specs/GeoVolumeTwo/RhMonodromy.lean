import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic
import Mathlib.Algebra.Homology.Double
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology Filter
open GeoVolumeTwo.AnalyticD
namespace GeoVolumeTwo.Rh
set_option backward.isDefEq.respectTransparency false

abbrev line := TopCat.of ℂ
abbrev torus := TopCat.of {z : ℂ // z ≠ 0}
def j : torus ⟶ line := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
def base : torus := ⟨1, one_ne_zero⟩
def loop (t : unitInterval) : torus :=
  ⟨Complex.exp (t.val * (2 * Real.pi * Complex.I)), Complex.exp_ne_zero _⟩

theorem start : loop 0 = base := by
  apply Subtype.ext
  simp [loop, base]

theorem finish : loop 1 = base := by
  apply Subtype.ext
  simp [loop, base, Complex.exp_two_pi_mul_I]

abbrev LS := {F : Sh torus // LocalSystem F}
abbrev fiber (L : LS) := (stalk base).obj L.val
abbrev action {L M : LS} (f : L.val ⟶ M.val) := (stalk base).map f

/-- A continuation is locally represented by actual sections. -/
def Lift (L : LS) (s : ∀ t, (stalk (loop t)).obj L.val) : Prop :=
  ∀ t, ∃ (U : Opens torus) (a : Sec L.val U),
    ∀ᶠ u in 𝓝 t, ∃ h : loop u ∈ U, s u = TopCat.Presheaf.germ L.val.obj U (loop u) h a

def endValue (L : LS) (s : ∀ t, (stalk (loop t)).obj L.val)
    (t : unitInterval) (h : loop t = base) : fiber L :=
  (eqToHom (congrArg (fun x => (stalk x).obj L.val) h)) (s t)

def Transport (L : LS) (v w : fiber L) : Prop :=
  ∃ s, Lift L s ∧ endValue L s 0 start = v ∧ endValue L s 1 finish = w

def Positive (L : LS) (T : fiber L ≅ fiber L) : Prop :=
  ∀ v w, Transport L v w ↔ T.hom v = w

def boundary : Sh torus ⥤ Vec :=
  TopCat.Sheaf.forget Vec torus ⋙ TopCat.Presheaf.pushforward Vec j ⋙
    TopCat.Presheaf.stalkFunctor Vec (0 : ℂ)

instance : boundary.Additive := by
  have : (TopCat.Presheaf.pushforward Vec j).Additive := ⟨by intros; rfl⟩
  unfold boundary
  infer_instance

abbrev B := boundary.mapHomologicalComplex (ComplexShape.up ℤ)
abbrev single := CochainComplex.singleFunctor (Sh torus) (-1 : ℤ)

structure Resolution (L : LS) where
  I : CochainComplex (Sh torus) ℤ
  inj : I.IsKInjective
  aug : single.obj L.val ⟶ I
  exact : QuasiIso aug

abbrev step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
open HomologicalComplex
abbrev cell {V : Vec} (T : V ≅ V) := double (T.hom - 𝟙 V) step

def OnCells {V W : Vec} {T : V ≅ V} {S : W ≅ W} (f : V ⟶ W)
    (u : cell T ⟶ cell S) : Prop :=
  u.f (-1) ≫ (doubleXIso₀ _ step).hom = (doubleXIso₀ _ step).hom ≫ f ∧
  u.f 0 ≫ (doubleXIso₁ _ step (by decide)).hom =
    (doubleXIso₁ _ step (by decide)).hom ≫ f

end GeoVolumeTwo.Rh

namespace Specs.GeoVolumeTwo.RhMonodromy
open GeoVolumeTwo.Rh
set_option backward.isDefEq.respectTransparency false

def existsPositive : Prop :=
  ∀ L : LS, FiniteDimensional ℂ (fiber L) ∧ ∃! T, Positive L T

def intertwines : Prop :=
  ∀ (L M : LS) (T : fiber L ≅ fiber L) (S : fiber M ≅ fiber M),
    Positive L T → Positive M S → ∀ f : L.val ⟶ M.val,
      T.hom ≫ action (L := L) (M := M) f = action (L := L) (M := M) f ≫ S.hom

def fullyFaithful : Prop :=
  ∀ (L M : LS) (T : fiber L ≅ fiber L) (S : fiber M ≅ fiber M),
    Positive L T → Positive M S → ∀ u : fiber L ⟶ fiber M,
      T.hom ≫ u = u ≫ S.hom →
        ∃! f : L.val ⟶ M.val, action (L := L) (M := M) f = u

def realizes : Prop :=
  ∀ (V : Vec) [FiniteDimensional ℂ V] (T : V ≅ V),
    ∃ (L : LS) (S : fiber L ≅ fiber L) (e : fiber L ≅ V),
      Positive L S ∧ S.hom ≫ e.hom = e.hom ≫ T.hom

def cellularMap : Prop :=
  ∀ (V W : Vec) (T : V ≅ V) (S : W ≅ W) (f : V ⟶ W),
    T.hom ≫ f = f ≫ S.hom → ∃! u : cell T ⟶ cell S, OnCells f u

/-- Compute the stalk after derived direct image, with naturality for
every lift between K-injective resolutions of the shifted sheaves. -/
def comparison : Prop :=
  (∀ L : LS, Nonempty (GeoVolumeTwo.Rh.Resolution L)) ∧
  ∃ e : ∀ (L : LS) (T : fiber L ≅ fiber L), Positive L T →
      ∀ R : GeoVolumeTwo.Rh.Resolution L, DerivedCategory.Q.obj (B.obj R.I) ≅ DerivedCategory.Q.obj (cell T),
    ∀ (L M : LS) (T : fiber L ≅ fiber L) (S : fiber M ≅ fiber M)
      (h : Positive L T) (k : Positive M S) (R : GeoVolumeTwo.Rh.Resolution L) (P : GeoVolumeTwo.Rh.Resolution M)
      (f : L.val ⟶ M.val),
      (∃ g : R.I ⟶ P.I, Nonempty (Homotopy (R.aug ≫ g) (single.map f ≫ P.aug))) ∧
      ∀ g : R.I ⟶ P.I, Nonempty (Homotopy (R.aug ≫ g) (single.map f ≫ P.aug)) →
      ∀ u : cell T ⟶ cell S, OnCells (action (L := L) (M := M) f) u →
        DerivedCategory.Q.map (B.map g) ≫ (e M S k P).hom =
          (e L T h R).hom ≫ DerivedCategory.Q.map u

end Specs.GeoVolumeTwo.RhMonodromy
