import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
namespace GeoVolumeTwo.Etale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable (d : rootsDescent.{u}) (X : Scheme.{u}) (n : ℕ)

def kummerIn : rootsSheaf d X n ⟶ Gm d X where
  hom := {
    app U := AddCommGrpCat.ofHom
      ((Subgroup.inclusion (show rootsOfUnity n Γ(U.unop.left, ⊤) ≤ rootsOfUnity 0 _ from
        fun x _ => (mem_rootsOfUnity _ _).mpr (pow_zero x))).toAdditive)
    naturality := by intro U V g; ext x; rfl }

def kummerPower : Gm d X ⟶ Gm d X where
  hom := {
    app U := AddCommGrpCat.ofHom (nsmulAddMonoidHom (α := Roots 0 U.unop.left) n)
    naturality := by
      intro U V g
      ext x
      exact (map_nsmul (resRoot 0 g.unop.left) n x).symm }

abbrev cyclicPre := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (cyclicCoefficients X n))
end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaKummer
open _root_.GeoVolumeTwo.Etale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def exactSequence : Prop := ∀ (d : rootsDescent.{u}) (X : Scheme.{u}) (n : ℕ),
  0 < n → IsUnit (n : Γ(X, ⊤)) →
  Epi (kummerPower d X n) ∧ ∃ w : kummerIn d X n ≫ kummerPower d X n = 0,
    Nonempty (IsLimit (KernelFork.ofι (kummerIn d X n) w))

def compatibility : Prop := ∀ (d : rootsDescent.{u}) {c : continuousChange.{u}}
    (a : Adjoints AddCommGrpCat.{u} c) {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ),
  (inverseImage AddCommGrpCat f).map (kummerIn d Y n) ≫ rootsPull d (c := c) a f 0 =
    rootsPull d (c := c) a f n ≫ kummerIn d X n ∧
  (inverseImage AddCommGrpCat f).map (kummerPower d Y n) ≫ rootsPull d (c := c) a f 0 =
    rootsPull d (c := c) a f 0 ≫ kummerPower d X n

def trivialization : Prop := ∀ (d : rootsDescent.{u}) (R : Type u) [CommRing R] [IsDomain R]
    (n : ℕ) (_ : 0 < n) (_ : IsUnit (n : R)) (ζ : R) (_ : IsPrimitiveRoot ζ n)
    (X : Scheme.{u}) (i : R →+* Γ(X, ⊤)),
  ∃ e : (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X n)) ≅ rootsSheaf d X n,
    ∀ U : X.Etale, (show Roots n U.left from
      e.hom.hom.app (op U) ((toSheafify X.smallEtaleTopology (cyclicPre X n)).app (op U)
        (1 : cyclicCoefficients X n))).toMul.val.val = U.hom.appTop (i ζ)
end Specs.GeoVolumeTwo.EtaKummer
