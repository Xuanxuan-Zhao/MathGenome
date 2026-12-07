import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.CategoryTheory.Abelian.Exact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf

namespace Specs.SchemeFoundations.ConormalDifferentialSequence

universe u

noncomputable section

variable {X Y S : Scheme.{u}}

/-- The powers of the defining ideal on sections, before sheafification. -/
def kernelPower (i : X ⟶ Y) (n : ℕ) :
    (PresheafOfModules.unit Y.ringCatSheaf.obj).Submodule where
  obj U := RingHom.ker (i.app U.unop).hom ^ n
  map h := by
    intro r hr
    change Y.presheaf.map h r ∈ RingHom.ker (i.app _).hom ^ n
    have hker : (RingHom.ker (i.app _).hom).map (Y.presheaf.map h).hom ≤
        RingHom.ker (i.app _).hom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change i.app _ (Y.presheaf.map h a) = 0
      have hn := congrArg (fun g : Y.presheaf.obj _ ⟶ _ => g a) (i.c.naturality h)
      change i.app _ (Y.presheaf.map h a) =
        X.presheaf.map ((Opens.map i.base).map h.unop).op (i.app _ a) at hn
      rw [hn, show i.app _ a = 0 from ha, map_zero]
    have hm := Ideal.mem_map_of_mem (Y.presheaf.map h).hom hr
    rw [Ideal.map_pow] at hm
    exact pow_le_pow_left' hker n hm

/-- The presheaf quotient of the defining ideal by its sectionwise square. -/
def cotangentPresheaf (i : X ⟶ Y) : Y.PresheafOfModules :=
  cokernel (PresheafOfModules.Submodule.homOfLE
    (N₁ := kernelPower i 2) (N₂ := kernelPower i 1)
    (fun U => by
      change RingHom.ker (i.app U.unop).hom ^ 2 ≤ RingHom.ker (i.app U.unop).hom ^ 1
      exact (Ideal.pow_le_self (I := RingHom.ker (i.app U.unop).hom)
        (n := 2) (by decide)).trans_eq (pow_one _).symm))

/-- The conormal module on the closed subscheme, obtained from the sheaf
quotient of the defining ideal by its square. -/
def conormal (i : X ⟶ Y) [IsClosedImmersion i] : X.Modules :=
  (Scheme.Modules.pullback i).obj ((sheafifyModules Y).obj (cotangentPresheaf i))

/-- The section of a pulled-back module induced by an ambient section. -/
def pullSection (i : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (s : Γ(M, U)) : Γ((Scheme.Modules.pullback i).obj M, i ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U s

/-- The image of an ideal section in the conormal sheaf. -/
def conormalSection (i : X ⟶ Y) [IsClosedImmersion i] (U : Y.Opens)
    (r : RingHom.ker (i.app U).hom) : Γ(conormal i, i ⁻¹ᵁ U) :=
  pullSection i ((sheafifyModules Y).obj (cotangentPresheaf i)) U
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj)
      (𝟙 ((sheafifyModules Y).obj (cotangentPresheaf i)))).app (op U)
      ((cokernel.π _ : (kernelPower i 1).toPresheafOfModules ⟶ cotangentPresheaf i).app (op U)
        ⟨r.1, by
          change r.1 ∈ RingHom.ker (i.app U).hom ^ 1
          simpa only [pow_one] using r.2⟩))

/-- Right exactness for a closed immersion over a base, with both arrows
specified on ambient sections by the universal differentials. -/
def right_exact : Prop :=
  ∀ {X Y S : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S),
    ∃ (α : conormal i ⟶ (Scheme.Modules.pullback i).obj (relativeDifferentials p))
      (β : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶
        relativeDifferentials (i ≫ p)) (w : α ≫ β = 0),
      (ShortComplex.mk α β w).Exact ∧ Epi β ∧
      (∀ (U : Y.Opens) (r : RingHom.ker (i.app U).hom),
        α.app (i ⁻¹ᵁ U) (conormalSection i U r) =
          pullSection i (relativeDifferentials p) U ((relativeDifferential p).d r.1)) ∧
      (∀ (U : Y.Opens) (b : Γ(Y, U)),
        β.app (i ⁻¹ᵁ U)
            (pullSection i (relativeDifferentials p) U ((relativeDifferential p).d b)) =
          (relativeDifferential (i ≫ p)).d (i.app U b))

/-- The closed immersion gives the quotient ring on every affine target open,
and the powers of its defining ideal are the powers of the actual ring kernel. -/
def affine_ideal : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (U : Y.affineOpens),
    Function.Surjective (i.app U.1) ∧
      ∀ n : ℕ, (i.ker ^ n).ideal U = RingHom.ker (i.app U.1).hom ^ n

/-- The affine computation of the conormal sequence over any compatible
affine base open, using the actual ring homomorphisms of the schemes. -/
def affine_right_exact : Prop :=
  ∀ {X Y S : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S)
      (U : Y.affineOpens) (V : S.affineOpens) (h : U.1 ≤ p ⁻¹ᵁ V.1),
    let R := Γ(S, V.1)
    let A := Γ(Y, U.1)
    let B := Γ(X, i ⁻¹ᵁ U.1)
    let φ := p.appLE V.1 U.1 h
    let ψ := i.app U.1
    letI : Algebra R A := φ.hom.toAlgebra
    letI : Algebra A B := ψ.hom.toAlgebra
    letI : Algebra R B := (φ ≫ ψ).hom.toAlgebra
    letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
    Function.Exact (KaehlerDifferential.kerCotangentToTensor R A B)
      (KaehlerDifferential.mapBaseChange R A B) ∧
      Function.Surjective (KaehlerDifferential.mapBaseChange R A B)

end

end Specs.SchemeFoundations.ConormalDifferentialSequence
