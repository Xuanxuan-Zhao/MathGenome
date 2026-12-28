import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CupCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DiskProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open scoped TensorProduct
namespace JointTopology.ThomSumSpec
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems CupCapSpec
universe u
variable {X : Type u} [TopologicalSpace X] (V W : VBundle ℝ X)
  (O : Orientation V) (D : Orientation W) (S : Orientation (V.sum W))

theorem rankEq : V.rank + W.rank = (V.sum W).rank :=
  by exact Module.finrank_prod.symm

abbrev T := (punctured (V.sum W)).space
def left : T V W ⟶ (punctured V).space :=
  TopCat.ofHom ⟨fun z => ⟨z.1,z.2.1⟩,
    (FiberBundle.Prod.isInducing_diag V.F V.E W.F W.E).continuous.fst⟩
def right : T V W ⟶ (punctured W).space :=
  TopCat.ofHom ⟨fun z => ⟨z.1,z.2.2⟩,
    (FiberBundle.Prod.isInducing_diag V.F V.E W.F W.E).continuous.snd⟩
def U := left V W ⁻¹' (punctured V).subspace
def B := right V W ⁻¹' (punctured W).subspace

abbrev Raw := tensor (X := TopCat.of X) O.system D.system
abbrev Lines := tensor (X := TopCat.of X) (line V O ℤ) (line W D ℤ)
abbrev L := tensor (pullback (left V W) (coeff V O)) (pullback (right V W) (coeff W D))

def crossValue (x : X) (c : H (V.sum W) x) :=
  cast (congrArg (fun n : ℕ => ↥(relativeHomology ℤ ℤ
    (localPair ((V.sum W).E x) 0) (n : ℤ))) (rankEq V W).symm) c

/-- On every ordered pair of relative cycles, the shuffle represents
the inverse image of the pure tensor under both identifications. -/
def Ordered (i : S.system ≅ Raw V W O D)
    (j : line (V.sum W) S ℤ ≅ Lines V W O D) : Prop :=
  ∀ x (a : H V x) (b : H W x)
    (s : P202Specs.SingularChains.Chains ℤ (TopCat.of (V.E x)) V.rank)
    (t : P202Specs.SingularChains.Chains ℤ (TopCat.of (W.E x)) W.rank),
    DiskSpec.Represents ℤ (localPair (V.E x) 0) s a →
    DiskSpec.Represents ℤ (localPair (W.E x) 0) t b →
    ∃ c : H (V.sum W) x,
      DiskSpec.Represents ℤ (localPair ((V.sum W).E x) 0)
        (DiskSpec.cross ℤ s t) (crossValue V W x c) ∧
      i.hom.app ⟨x⟩ (S.fiber x c) = O.fiber x a ⊗ₜ[ℤ] D.fiber x b ∧
      j.hom.app ⟨x⟩ (image _ S ℤ x c) = image V O ℤ x a ⊗ₜ[ℤ] image W D ℤ x b

abbrev Z (A : VBundle ℝ X) (I : Orientation A) :=
  cycles ℤ (punctured A) (coeff A I) A.rank

def Thom (A : VBundle ℝ X) (I : Orientation A) (a : Z A I) : Prop :=
  ∀ e : Lift A, (∀ x, LiftCompatible A x (e x)) →
    normalized A I e (Submodule.Quotient.mk a)

def product (a : Z V O) (b : Z W D) : Cochain (L V W O D) (V.sum W).rank :=
  cup (rankEq V W) (pull (left V W) (K := coeff V O) (𝟙 _) _ a.val.val)
    (pull (right V W) (K := coeff W D) (𝟙 _) _ b.val.val)

def convertSum (j : line (V.sum W) S ℤ ≅ Lines V W O D) (c : Z (V.sum W) S) :
    Cochain (L V W O D) (V.sum W).rank :=
  fun s => j.hom.app ⟨(Top03Specs.LocalSingular.vertex s 0).1⟩ (c.val.val s)

def coverType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V W : VBundle ℝ X),
    IsOpen (U V W) ∧ IsOpen (B V W) ∧ U V W ∪ B V W = (punctured (V.sum W)).subspace

def sumType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V W : VBundle ℝ X)
    (O : Orientation V) (D : Orientation W) (S : Orientation (V.sum W)),
    ∃ (i : S.system ≅ Raw V W O D) (j : line (V.sum W) S ℤ ≅ Lines V W O D),
      Ordered V W O D S i j ∧
      ∀ (a : Z V O) (b : Z W D), Thom V O a → Thom W D b →
        ∃ c : Z (V.sum W) S, Thom (V.sum W) S c ∧
          exactIn (L V W O D) (U V W) (B V W) (V.sum W).rank
            (product V W O D a b - convertSum V W O D S j c)

end JointTopology.ThomSumSpec
