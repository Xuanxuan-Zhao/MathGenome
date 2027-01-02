import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Integrated
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Completion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularFaithful

noncomputable section
namespace IndexGeometry.AN10.C04.GroupCstar
open MeasureTheory Haar.Spec
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G)

/-- The laws and compactly supported formulas for the chosen L¹ operations. -/
structure Laws (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
    (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1) where
  i : Cc G →ₗ[ℂ] ScalarLp μ 1
  c : Cc G → Cc G → Cc G
  a : Cc G → Cc G
  hd : DenseRange i
  rep : ∀ f, ⇑(i f) =ᵐ[μ] ⇑f
  cv : ∀ f g s, c f g s = ∫ t, f t * g (t⁻¹ * s) ∂μ
  ad : ∀ f s, a f s = (delta μ s)⁻¹ • star (f s⁻¹)
  mi : ∀ f g, m (i f) (i g) = i (c f g)
  ji : ∀ f, j (i f) = i (a f)
  assoc : ∀ x y z, m (m x y) z = m x (m y z)
  inv : ∀ x, j (j x) = x
  rev : ∀ x y, j (m x y) = m (j y) (j x)

structure Model (G : Type u) [TopologicalSpace G] [Group G] where
  H : Type u
  [ng : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  [cs : CompleteSpace H]
  U : Representation G H

attribute [instance] Model.ng Model.ip Model.cs

def Evaluates {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : UnitaryRep G H) (f : ScalarLp μ 1) (T : H →L[ℂ] H) : Prop :=
  ∀ x, T x = ∫ t, f t • U t x ∂μ

def full (f : ScalarLp μ 1) : ℝ :=
  sSup {r | ∃ (X : Model G) (T : X.H →L[ℂ] X.H), Evaluates μ X.U.val f T ∧ ‖T‖ = r}

variable (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
    (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1)

structure Inclusion (B : Type w) [NonUnitalCStarAlgebra B] where
  emb : ScalarLp μ 1 →L[ℂ] B
  inj : Function.Injective emb
  dense : DenseRange emb
  mul : ∀ x y, emb (m x y) = emb x * emb y
  adj : ∀ x, emb (j x) = star (emb x)
  bound : ∀ x, ‖emb x‖ ≤ ‖x‖
  identity : ∀ x, ‖emb (m (j x) x)‖ = ‖emb x‖ ^ 2

def Spec.construction : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ),
    ∃ m j, Nonempty (Laws μ m j) ∧
    ∃ (B : Type (u+1)) (_ : NonUnitalCStarAlgebra B) (b : Inclusion μ m j B)
      (C : Type u) (_ : NonUnitalCStarAlgebra C) (c : Inclusion μ m j C)
      (q : B →⋆ₙₐ[ℂ] C),
      Function.Surjective q ∧ (∀ f, q (b.emb f) = c.emb f) ∧
      (∀ f, ‖b.emb f‖ = full μ f) ∧
      ∀ f, ∃ T, Evaluates μ (leftRegular μ hμ) f T ∧ ‖c.emb f‖ = ‖T‖

def Spec.universal : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∀ (U : Representation G H) f T, Evaluates μ U.val f T → ‖T‖ ≤ full μ f) ∧
    ∀ m j, Laws μ m j → ∀ (B : Type w) [NonUnitalCStarAlgebra B]
      (b : Inclusion μ m j B), (∀ f, ‖b.emb f‖ = full μ f) →
    ∃ e : Representation G H ≃ {π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H) //
      Star.Spec.Nondegenerate B H π},
      ∀ U f, Evaluates μ U.val f ((e U).val (b.emb f))

end IndexGeometry.AN10.C04.GroupCstar
