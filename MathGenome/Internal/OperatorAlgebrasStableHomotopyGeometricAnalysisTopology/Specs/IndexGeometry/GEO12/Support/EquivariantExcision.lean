import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantQuantization

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Relative
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U M : Manifold}
  [MulAction G U] [MulAction G M]
  [ContMDiffSMul I U.model ∞ G U] [ContMDiffSMul I M.model ∞ G M]
  {D T : Psi.Summand U}

/-- Cylinder of rays, collapsed at radius zero. Over the core only the
outer boundary belongs to the relative pair. -/
def Edge (K : Set U) (x : U) (r : ℝ) (ξ : Cotangent U x) : Prop :=
  r ∈ Icc (0:ℝ) 1 ∧ (r = 1 ∨ x ∉ K) ∧ (r = 0 ∨ ξ ≠ 0)

def cov (a x : U) (v : Fin U.dim → ℝ) : Cotangent U x :=
  (chartBasis a x).constr ℝ v

def ContinuousSeam (K : Set U) (s : ℝ → ℝ → D.Symb T) : Prop :=
  ∀ a v, ContinuousOn (fun p : ℝ × U × ℝ × (Fin U.dim → ℝ) =>
    T.B.coord a p.2.1 (extendSym (s p.1 p.2.2.1) p.2.1 (cov a p.2.1 p.2.2.2)
      ((D.B.coord a p.2.1).symm v)))
    {p | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2.1 ∈ operatorPatch D.B T.B a ∧
      Edge K p.2.1 p.2.2.1 (cov a p.2.1 p.2.2.2)}

structure Seam (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T) where
  K : Set U
  compact : IsCompact K
  stable : ∀ g : G, ∀ x ∈ K, g • x ∈ K
  s : ℝ → D.Symb T
  continuous : ContinuousSeam K (fun _ => s)
  iso : ∀ x r ξ, Edge K x r ξ → Function.Bijective (s r x ξ)
  rays : ∀ x r ξ, Edge K x r ξ → ∀ c : ℝ, 0 < c → s r x (c • ξ) = s r x ξ
  center : ∀ x ∉ K, ∀ ξ, s 0 x ξ = s 0 x 0
  invariant : ∀ g x r ξ, Edge K x r ξ → symbolOrbit a b (s r) g x ξ = s r x ξ

variable {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

def Path (p q : Seam a b) : Prop :=
  ∃ K : Set U, IsCompact K ∧ (∀ g : G, ∀ x ∈ K, g • x ∈ K) ∧ p.K ⊆ K ∧ q.K ⊆ K ∧
  ∃ h : ℝ → Seam a b, ContinuousSeam K (fun t => (h t).s) ∧
    (∀ t ∈ Icc (0:ℝ) 1, (h t).K ⊆ K) ∧
    ∀ x r ξ, Edge K x r ξ → (h 0).s r x ξ = p.s r x ξ ∧ (h 1).s r x ξ = q.s r x ξ

def Flat (p : Seam a b) : Prop :=
  ∀ x ∉ p.K, ∀ r ξ, Edge p.K x r ξ → p.s r x ξ = p.s 0 x 0

/-- Continuous bundle maps along an equivariant inclusion, tested on fields. -/
structure Along {S : Psi.Summand M} (i : D01_02.Inclusion U M) (W : Set U)
    (a : SummandAction (G := G) I D) (c : SummandAction (G := G) I S) where
  f : ∀ x, D.fiber x →ₗ[ℂ] S.fiber (i.f x)
  continuous : ∀ u v w, ContinuousOn (fun x => S.B.coord v (i.f x)
    (f x (D.project x ((D.B.coord u x).symm w))).val)
    (W ∩ (D.B.patch u ∩ i.f ⁻¹' S.B.patch v))
  equiv : ∀ (g : G) x, x ∈ W → ∀ (s : ∀ y, D.fiber y) (t : ∀ y, S.fiber y),
    (∀ y ∈ W, t (i.f y) = f y (s y)) →
    f x (a.act g x (s _)) = c.act g (i.f x) (t _)

variable {S R : Psi.Summand M} {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}

/-- The common additional summand is the kernel of the retraction.
Its identification with the complementary target is independent of radius and ray. -/
structure Extension (i : D01_02.Inclusion U M) (p : Seam a b) (q : Seam c e) where
  W : Set U
  opened : IsOpen W
  stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W
  core : p.K ⊆ W
  image : q.K = i.f '' p.K
  src : Along i W a c
  dst : Along i W b e
  back : ∀ x, S.fiber (i.f x) →ₗ[ℂ] D.fiber x
  retract : ∀ x ∈ W, Function.LeftInverse (back x) (src.f x)
  continuous : ∀ u v w, ContinuousOn (fun x => D.B.coord v x
    (back x (S.project _ ((S.B.coord u (i.f x)).symm w))).val)
    (W ∩ (i.f ⁻¹' S.B.patch u ∩ D.B.patch v))
  equiv : ∀ (g : G) x, x ∈ W → ∀ (t : ∀ y, S.fiber y) (s : ∀ y, D.fiber y),
    (∀ y ∈ W, s y = back y (t (i.f y))) →
    back x (c.act g (i.f x) (t _)) = a.act g x (s _)
  extra : ∀ x, S.fiber (i.f x) →ₗ[ℂ] R.fiber (i.f x)
  regular : ∀ u v w, ContinuousOn (fun x => R.B.coord v (i.f x)
    (extra x (S.project _ ((S.B.coord u (i.f x)).symm w))).val)
    (W ∩ (i.f ⁻¹' S.B.patch u ∩ i.f ⁻¹' R.B.patch v))
  intertwine : ∀ (g : G) x, x ∈ W → ∀ (t : ∀ y, S.fiber y) (s : ∀ y, R.fiber y),
    (∀ y ∈ W, s (i.f y) = extra y (t (i.f y))) →
    extra x (c.act g (i.f x) (t _)) = e.act g (i.f x) (s _)
  target : ∀ x ∈ W, Function.Bijective (fun z : T.fiber x × LinearMap.ker (back x) =>
    dst.f x z.1 + extra x z.2.val)
  block : ∀ x ∈ W, ∀ r ξ, Edge p.K x r ξ → ∀ v (w : LinearMap.ker (back x)),
    q.s r (i.f x) (Excision.push i x ξ) (src.f x v + w.val) =
      dst.f x (p.s r x ξ v) + extra x w.val

def Computes (p : Seam a b) (k : G → ℂ → ℤ) : Prop :=
  ∀ {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b),
    (∃ A, Quantization X Y (p.s 1) A ∧ Intertwines X.unitary.u Y.unitary.u A) ∧
    ∀ A, Quantization X Y (p.s 1) A → ∀ h : Intertwines X.unitary.u Y.unitary.u A,
      ∃ f : IsFredholm A, index X.unitary.u Y.unitary.u A f h = k

abbrev Assignment (I : ModelWithCorners ℝ L H) (G : Type) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] :=
  ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T},
    Seam a b → G → ℂ → ℤ
end Relative

open Relative
def Spec.geometricExcision : Prop :=
  cutoffSpec → splittingSpec → bundleSpec → additiveSpec → unitarizeSpec →
  strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G ι : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∃ ind : Assignment I G, ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
      (p : Seam a b),
    (∀ q : Seam a b, Path p q → ind p = ind q) ∧
    (Closed U → Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) → Computes p (ind p)) ∧
    ∀ {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
      (i : D01_02.Inclusion U M), Closed M → (∀ (g : G) x, i.f (g • x) = g • i.f x) →
    (∀ {S R : Psi.Summand M} {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
      (q : Seam c e), Nonempty (Extension i p q) → ind p = ind q) ∧
    (∃ (p' : Seam a b) (S R : Psi.Summand M)
      (c : SummandAction (G := G) I S) (e : SummandAction (G := G) I R) (q : Seam c e),
      Path p p' ∧ Flat p' ∧ Nonempty (Extension i p' q) ∧ Flat q ∧
      Psi.HomogeneousSymbol 0 (extendSym (q.s 1)) ∧
      (∃ (d : PositiveDensity M) (ν : Sobolev.DensityMeasure d),
        Nonempty (InvariantSpace ν c) ∧ Nonempty (InvariantSpace ν e)) ∧ Computes q (ind p))
end IndexGeometry.GEO12.Equivariant
