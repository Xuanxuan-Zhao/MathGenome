import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftApproximation

noncomputable section
open JointExpansions.AN19 Set
namespace IndexGeometry.GEO12.LiftSmoothKernel
open Psi LiftApproximation
variable {M : Manifold} {D T : SmoothBundle M ℂ}

def Conclusion (C : Presentation D T) (P : Action D T) : Prop :=
  (∃ K : BundleKernel C.src C.dst, Acts C K P ∧ SmoothKernel K) ∧
  Psi.Smoothing P ∧ PrincipalSymbol 1 P (fun _ _ => 0)

def WithFactors (C : Presentation D T) (P : Action D T) : Prop :=
  Conclusion C P ∧ ∀ f g : M → ℂ, ScalarOn M univ f → ScalarOn M univ g →
    ∃ (F : Action T T) (G : Action D D),
      (∀ s x, (F s).val x = f x • s.val x) ∧ (∀ s x, (G s).val x = g x • s.val x) ∧
      Conclusion C (F.comp (P.comp G))

def rectangleSmoothingType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ} {d : Sym M.dim},
    JointExpansions.AN19.Smoothing univ d →
    ∀ {C : Presentation D T} {W : BundleCalculus.Cutoffs C.atlas} {k : W.I}
      {j : C.atlas.Index} {η : TestSpace (patch C.atlas j)} {b : Fin D.rank} {r : Fin T.rank}
      {P : Action D T}, EntryAction d C W k j η b r P → WithFactors C P

def retainedSmoothingType : Prop :=
  Spec.liftOrder → ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    (R : Piece D T), JointExpansions.AN19.Smoothing univ R.a →
    ∀ ε : ℝ, 0 < ε → ∀ {P : Action D T}, R.Realizes (R.cut ε) P → WithFactors R.C P

def partialCompactType : Prop :=
  Spec.partialCompact → ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {n : ℕ} (R : Fin n → Piece D T) (P : Fin n → Action D T),
    (∀ i, JointExpansions.AN19.Smoothing univ (R i).a) →
    (∀ i, (R i).Realizes (R i).uncut (P i)) →
    ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
      {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
      (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O (s-1)),
      (∀ i, ∃ L, ExtendsAction ν X Y (P i) L ∧ IsCompactOperator L) ∧
      ∀ (F : Fin n → Action T T) (G : Fin n → Action D D),
        (∀ i, ∃ L, ExtendsAction ν Y Y (F i) L) →
        (∀ i, ∃ L, ExtendsAction ν X X (G i) L) →
        ∃ L, ExtendsAction ν X Y (∑ i, (F i).comp ((P i).comp (G i))) L ∧ IsCompactOperator L
end IndexGeometry.GEO12.LiftSmoothKernel
