import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantClosedSeamIndex
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}



variable {M N : Manifold} [MulAction G M] [MulAction G N]
  [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N]
  {A B : Psi.Summand M} {C E : Psi.Summand N}

structure PatchMap (i : D01_02.Inclusion U M) (j : D01_02.Inclusion U N)
    (W : Set U) (α : SummandAction (G := G) I A) (γ : SummandAction (G := G) I C) where
  f : ∀ x, A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x)
  continuous : ∀ u v w, ContinuousOn (fun x => C.B.coord v (j.f x)
    (f x (A.project _ ((A.B.coord u (i.f x)).symm w))).val)
    (W ∩ (i.f ⁻¹' A.B.patch u ∩ j.f ⁻¹' C.B.patch v))
  equiv : ∀ (g : G) x, x ∈ W → ∀ (s : ∀ y, A.fiber y) (t : ∀ y, C.fiber y),
    (∀ y ∈ W, t (j.f y) = f y (s (i.f y))) →
    f x (α.act g (i.f x) (s _)) = γ.act g (j.f x) (t _)

structure PatchEquiv (i : D01_02.Inclusion U M) (j : D01_02.Inclusion U N)
    (W : Set U) (α : SummandAction (G := G) I A) (γ : SummandAction (G := G) I C) where
  toMap : PatchMap i j W α γ
  invMap : PatchMap j i W γ α
  left : ∀ x ∈ W, Function.LeftInverse (invMap.f x) (toMap.f x)
  right : ∀ x ∈ W, Function.LeftInverse (toMap.f x) (invMap.f x)

variable {α : SummandAction (G := G) I A} {β : SummandAction (G := G) I B}
  {γ : SummandAction (G := G) I C} {δ : SummandAction (G := G) I E}

structure PatchMatch (i : D01_02.Inclusion U M) (j : D01_02.Inclusion U N)
    (p : Seam α β) (q : Seam γ δ) where
  hi : ∀ (g : G) x, i.f (g • x) = g • i.f x
  hj : ∀ (g : G) x, j.f (g • x) = g • j.f x
  K : Set U
  compact : IsCompact K
  stable : ∀ g : G, ∀ x ∈ K, g • x ∈ K
  W : Set U
  opened : IsOpen W
  invariant : ∀ g : G, ∀ x ∈ W, g • x ∈ W
  sub : K ⊆ W
  srcCore : p.K = i.f '' K
  dstCore : q.K = j.f '' K
  src : PatchEquiv i j W α γ
  dst : PatchEquiv i j W β δ
  block : ∀ x ∈ W, ∀ r ξ, Edge K x r ξ → ∀ v,
    q.s r (j.f x) (Excision.push j x ξ) (src.toMap.f x v) =
      dst.toMap.f x (p.s r (i.f x) (Excision.push i x ξ) v)

structure SmoothArrow (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T) where
  f : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x
  regular : ∀ u v w x, x ∈ D.B.patch u → x ∈ T.B.patch v →
    ContMDiffAt U.model 𝓘(ℝ,Fin T.B.rank → ℂ) ∞ (fun y => T.B.coord v y
      (f y (D.project y ((D.B.coord u y).symm w))).val) x
  equiv : ∀ (g : G) x v, f x (a.act g x v) = b.act g x (f _ v)

variable {F S R : Psi.Summand U} {h : SummandAction (G := G) I F}
  {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}

structure SumIdentification (a : SummandAction (G := G) I D)
    (h : SummandAction (G := G) I F) (c : SummandAction (G := G) I S) where
  inl : SmoothArrow a c
  inr : SmoothArrow h c
  fst : SmoothArrow c a
  snd : SmoothArrow c h
  first : ∀ x v w, fst.f x (inl.f x v + inr.f x w) = v
  second : ∀ x v w, snd.f x (inl.f x v + inr.f x w) = w
  total : ∀ x z, inl.f x (fst.f x z) + inr.f x (snd.f x z) = z

structure IdentityStabilization (p : Seam a b) (h : SummandAction (G := G) I F)
    (q : Seam c e) where
  src : SumIdentification a h c
  dst : SumIdentification b h e
  core : q.K = p.K
  block : ∀ x r ξ, Edge p.K x r ξ → ∀ v w,
    q.s r x ξ (src.inl.f x v + src.inr.f x w) =
      dst.inl.f x (p.s r x ξ v) + dst.inr.f x w

namespace ComparisonSpec

def patchComparison : Prop :=
  cutoffSpec → splittingSpec → bundleSpec → additiveSpec → unitarizeSpec →
  strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G ι : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {M N : Manifold} [MulAction G M] [MulAction G N]
      [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N]
      {A B : Psi.Summand M} {C E : Psi.Summand N}
      {α : SummandAction (G := G) I A} {β : SummandAction (G := G) I B}
      {γ : SummandAction (G := G) I C} {δ : SummandAction (G := G) I E}
      (hm : Closed M) (hn : Closed N) (i : D01_02.Inclusion U M) (j : D01_02.Inclusion U N)
      (p : Seam α β) (q : Seam γ δ), PatchMatch i j p q → ∀ k, ClosedValue p k ↔ ClosedValue q k

def stabilizationExists : Prop :=
  cutoffSpec → splittingSpec → bundleSpec → additiveSpec → unitarizeSpec →
  strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G ι : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {D T F : Psi.Summand U} {a : SummandAction (G := G) I D}
      {b : SummandAction (G := G) I T} (hu : Closed U) (p : Seam a b)
      (h : SummandAction (G := G) I F), ∃ (S R : Psi.Summand U)
      (c : SummandAction (G := G) I S) (e : SummandAction (G := G) I R)
      (q : Seam c e), Nonempty (IdentityStabilization p h q)

def stabilizationComparison : Prop :=
  cutoffSpec → splittingSpec → bundleSpec → additiveSpec → unitarizeSpec →
  strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G ι : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {D T F : Psi.Summand U} {a : SummandAction (G := G) I D}
      {b : SummandAction (G := G) I T} (hu : Closed U) (p : Seam a b)
      (h : SummandAction (G := G) I F)
      {S R : Psi.Summand U} {c : SummandAction (G := G) I S}
      {e : SummandAction (G := G) I R} (q : Seam c e),
      IdentityStabilization p h q → ∀ k, ClosedValue p k ↔ ClosedValue q k

end ComparisonSpec
end IndexGeometry.GEO12.Equivariant.Relative
