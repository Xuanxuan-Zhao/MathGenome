import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGridRows
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison

noncomputable section
open CategoryTheory
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover)
open JointTopology.LocalSystems (System RelativeCochain relativeCoboundary)
open JointTopology.BCoverGrid
open Geo0702.TotalComparison Geo0702.TotalComparison.Spec

namespace JointTopology.CoverComparison
universe u v w z
variable {R : Type u} [CommRing R] {P : Pair.{w}} {ι : Type z} [LinearOrder ι]
  (L : System.{u,v} R P.space) (U : OpenCover P.space ι)

def Square : Prop := ∀ n b, relativeCoboundary P L (n+1) (relativeCoboundary P L n b) = 0

def full (h : Square L) : CochainComplex (ModuleCat.{max v w z} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (ULift.{z} (RelativeCochain P L n)))
    (fun n => ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
      ((relativeCoboundary P L n).comp ULift.moduleEquiv.toLinearMap))) (by
      intro n
      apply ModuleCat.hom_ext
      ext x : 1
      exact congrArg ULift.up (h n x.down))

def restrictSmall (n : ℕ) : RelativeCochain P L n →ₗ[R] relative L (smallFamily U) n where
  toFun b := ⟨fun s => b.val s.val, fun s hs => b.property s.val hs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def computesType : Prop :=
  ∀ {R : Type u} [CommRing R] {P : Pair.{w}} {ι : Type z} [LinearOrder ι]
    (L : System.{u,v} R P.space) (U : OpenCover P.space ι),
    ∃ (h : Square L) (f : full.{u,v,w,z} L h ⟶ smallComplex L U),
      (∀ n (x : ULift.{z} (RelativeCochain P L n)),
        f.f n x = ULift.up (restrictSmall L U n x.down)) ∧
      QuasiIso (f ≫ smallToTotal L U)

def columnsType : Prop := columnComparison_type.{u,v}

def shiftedType : Prop :=
  ∀ {R : Type u} [CommRing R] (r : ℕ) (B : Fin r → Grid.{u,v} R) (s : Fin r → ℕ)
    {K : Grid.{u,v} R} (f : shiftedGridSum r B s ⟶ K),
    (∀ p, QuasiIso ((shiftedGridSumColumn r B s p).inv ≫ f.f p)) →
      QuasiIso (totalMap f)

end JointTopology.CoverComparison
