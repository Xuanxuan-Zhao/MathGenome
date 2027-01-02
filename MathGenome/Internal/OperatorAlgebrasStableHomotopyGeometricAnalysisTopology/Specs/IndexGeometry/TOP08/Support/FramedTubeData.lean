import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedBinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedArc
noncomputable section
namespace IndexGeometry.TOP08.FramedBinary
open FramedSumSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {n q k : ℕ}
open Set Filter FramedBinarySpec FramedArcSpec
variable {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h} {c : ℝ}

def Clear (l r : Sheet S R b h) (o : ι → Sheet S R b h) (c : ℝ) : Prop :=
  ∀ i k x y, i = none ∨ i = some none → (i,x) ≠ (k,y) →
    baseMap (family l r o i).lift x = baseMap (family l r o k).lift y → |S.radial x 0| < c

namespace Meridian
abbrev TubePoint (k : ℕ) := ℝ × E k × E (k-1)

def tail (k : ℕ) : E (k+1) →L[ℝ] E k :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

def atEnd (s : ℝ) (x : E (k+1)) : TubePoint k := (s,tail k x,0)
def firstColumn (s : ℝ) (p : ℝ × E (k-1)) : TubePoint k := (s*p.1,0,p.2)

namespace Cuts
def Cylinder (k : ℕ) (ε : ℝ) : Set (TubePoint k) :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ∧ ‖p.2.1‖ < ε ∧ ‖p.2.2‖ < ε}
end Cuts
open Cuts
def pushColumn (G : TubePoint P.dim → Total b) (q v : TubePoint P.dim) : E R.M.dim :=
  mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model (down ∘ G) q v

def Attached (a : Sheet S R b h) (s n ε : ℝ)
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (G : TubePoint P.dim → Total b) : Prop :=
  ∀ x, 0 < n*S.radial x 0 → atEnd s (S.radial x) ∈ Cylinder P.dim ε →
    G (atEnd s (S.radial x)) = a.lift x ∧
    ∀ i, pushColumn (R:=R) G (atEnd s (S.radial x)) (firstColumn n (J (Pi.single i 1))) = a.N i x

structure Tube (l r : Sheet S R b h) (o : ι → Sheet S R b h) (ε : ℝ) where
  J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)
  G : TubePoint P.dim → Total b
  cont : ∀ z ∈ Cylinder P.dim ε, ContinuousAt G z
  inside : ∀ z ∈ Cylinder P.dim ε, G z ∈ interiorLift b
  smooth : ∀ z ∈ Cylinder P.dim ε, ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ (down ∘ G) z
  regular : ∀ z ∈ Cylinder P.dim ε, Function.Injective
    (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model (down ∘ G) z)
  inj : InjOn (down ∘ G) (Cylinder P.dim ε)
  left : Attached l 0 1 ε J G
  right : Attached r 1 (-1) ε J G
  hitL : ∀ z ∈ Cylinder P.dim ε, ∀ x, down (G z) = baseMap l.lift x →
    z = atEnd 0 (S.radial x) ∧ 0 < S.radial x 0
  hitR : ∀ z ∈ Cylinder P.dim ε, ∀ x, down (G z) = baseMap r.lift x →
    z = atEnd 1 (S.radial x) ∧ S.radial x 0 < 0
  avoid : ∀ z ∈ Cylinder P.dim ε, ∀ i x, down (G z) ≠ baseMap (o i).lift x

def line (k : ℕ) : Set (TubePoint k) :=
  Icc (0 : ℝ) 1 ×ˢ {(0 : E k × E (k-1))}

def Contact (a : Sheet S R b h) (s n : ℝ) (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1))
    (G : TubePoint P.dim → Total b) (x : P) : Prop :=
  G (atEnd s (S.radial x)) = a.lift x ∧ ∀ i,
    pushColumn (R:=R) G (atEnd s (S.radial x)) (firstColumn n (J (Pi.single i 1))) = a.N i x

structure RegularAt (G : TubePoint P.dim → Total b) (z : TubePoint P.dim) : Prop where
  cont : ContinuousAt G z
  inside : G z ∈ interiorLift b
  smooth : ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ (down ∘ G) z
  regular : Function.Injective (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model (down ∘ G) z)

end Meridian

def latitude_boundsType : Prop :=
  ∀ {P : Space}
    (S : FramedSumSpec.Sphere P) (x : P),
    -1 ≤ S.radial x 0 ∧ S.radial x 0 ≤ 1

def smooth_of_radialType : Prop :=
  ∀ {P : Space}
    {Y : Type} [TopologicalSpace Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : Type} [TopologicalSpace Z] {I : ModelWithCorners ℝ V Z} [ChartedSpace Z Y] (S : FramedSumSpec.Sphere P) (r : C(Y,P))
    (sm : ContMDiff I 𝓘(ℝ,E (P.dim+1)) ∞ (S.radial ∘ r)),
    ContMDiff I P.model ∞ r

def poleType : Prop :=
  ∀ {P : Space}
    (S : FramedSumSpec.Sphere P) (s : ℝ) (hs : s ^ 2 = 1),
    ∃! x, S.radial x 0 = s

def Clear_uniqueType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h} {c : ℝ}
    (hc : Clear l r o c) {i : Option (Option ι)}
    (hi : i = none ∨ i = some none) {x : P} (hx : c ≤ |S.radial x 0|),
    ∀ k y, baseMap (family l r o k).lift y = baseMap (family l r o i).lift x → (k,y) = (i,x)

def normal_germType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
    (p : Sheet S R b h) (x : P) (t : ℝ) (i : Fin P.dim),
    ∃ g : ℝ → R.M, Germ p x t g ∧
      @id (E R.M.dim) (mfderiv 𝓘(ℝ,ℝ) R.M.model g t (1 : ℝ)) = p.N i x

def pole_arcType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h} {c : ℝ}
    [ConnectedSpace R.M] [Finite ι] (hc : Clear l r o c)
    (hc' : c < 1) {x y : P} (hx : S.radial x 0 = 1) (hy : S.radial y 0 = -1)
    (g k : ℝ → R.M) (hg : Germ l x 0 g) (hk : Germ r y 1 k),
    ∃ γ : ℝ → Total b, Continuous γ ∧ range γ ⊆ interiorLift b ∧
      γ 0 = l.lift x ∧ γ 1 = r.lift y ∧
      let f := fun t => down (γ t)
      InjOn f (Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), ContMDiffAt 𝓘(ℝ,ℝ) R.M.model ∞ f t ∧
        mfderiv 𝓘(ℝ,ℝ) R.M.model f t (1 : ℝ) ≠ 0) ∧
      (∀ t ∈ Ioo 0 1, ∀ i z, f t ≠ baseMap (family l r o i).lift z) ∧
      f =ᶠ[𝓝 0] g ∧ f =ᶠ[𝓝 1] k
namespace Meridian
open Cuts

def tail_applyType : Prop :=
  ∀ {k : ℕ}
    (x : E (k+1)) (i : Fin k), tail k x i = x i.succ

def tail_sqType : Prop :=
  ∀ {k : ℕ}
    {x : E (k+1)} (hx : ∑ i, x i ^ 2 = 1),
    ∑ i, (tail k x i)^2 = 1-(x 0)^2

def unitType : Prop :=
  ∀ {P : Space}
    (S : FramedSumSpec.Sphere P) (x : P), ∑ i, (S.radial x i)^2 = 1

def tail_uniqueType : Prop :=
  ∀ {P : Space}
    (S : FramedSumSpec.Sphere P) {x y : P}
    (e : tail P.dim (S.radial x) = tail P.dim (S.radial y))
    (sg : 0 ≤ S.radial x 0 * S.radial y 0), x = y

def shrinkType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h}
    [ConnectedSpace R.M] [Finite ι] {c : ℝ} (hc : Clear l r o c) (hi : c < 1)
    {x y : P} (hx : S.radial x 0 = 1) (hy : S.radial y 0 = -1)
    {G : TubePoint P.dim → Total b} {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)}
    (rg : ∀ᶠ z in 𝓝ˢ (line P.dim), RegularAt (R:=R) (P:=P) G z)
    (inj : InjOn (fun t => down (G (t,0))) (Icc (0:ℝ) 1))
    (avoid : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i z, down (G (t,0)) ≠ baseMap (family l r o i).lift z)
    (ctL : ∀ᶠ z in 𝓝 x, Contact l 0 1 J G z)
    (ctR : ∀ᶠ z in 𝓝 y, Contact r 1 (-1) J G z),
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : Tube l r o ε, B.G = G ∧ B.J = J

def end_coordinatesType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim} {n : ℝ}
    (a : Sheet S R b h) (s : ℝ) (hn : n^2 = 1) {x : P}
    (hx : S.radial x 0 = n) (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)),
    ∃ g : TubePoint P.dim → R.M,
      (∀ᶠ z in 𝓝 (s,0), ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ g z) ∧
      ∀ᶠ y in 𝓝 x, g (atEnd s (S.radial y)) = baseMap a.lift y ∧ ∀ i,
        (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (atEnd s (S.radial y))
          (firstColumn n (J (Pi.single i 1))) : E R.M.dim) = a.N i y

def end_regularType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
    (a : Sheet S R b h) (s n : ℝ) {x : P}
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (g : TubePoint P.dim → R.M)
    (hg : ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ g (atEnd s (S.radial x)))
    (he : ∀ᶠ y in 𝓝 x, g (atEnd s (S.radial y)) = baseMap a.lift y ∧ ∀ i,
        (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (atEnd s (S.radial y))
          (firstColumn n (J (Pi.single i 1))) : E R.M.dim) = a.N i y),
    Function.Bijective (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (atEnd s (S.radial x)))
end Meridian
end IndexGeometry.TOP08.FramedBinary
