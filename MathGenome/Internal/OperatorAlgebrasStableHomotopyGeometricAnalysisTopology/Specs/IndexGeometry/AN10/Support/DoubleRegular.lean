import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.DualAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FourierLCA
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch18.RadonProduct

noncomputable section
namespace IndexGeometry.AN10.DoubleRegular.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec Haar.Spec Specs.FourierAN06.LCA
open scoped ComplexConjugate
universe u v w z
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
set_option maxHeartbeats 1200000
local notation "U(" E ")" => E ≃ₗᵢ[ℂ] E

def faithful : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
  {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (α : System A G)
  (μ : Measure G), LeftHaar μ →
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (ρ : Star.Spec.Representation A E)
    (p : CovariantPair α (Lp E 2 μ)),
    Star.Spec.Nondegenerate A E ρ ∧ Function.Injective ρ ∧ Function.Injective p.val.1 ∧
    (∀ a x, ⇑(p.val.1 a x) =ᵐ[μ] fun s => ρ (α.val s⁻¹ a) (x s)) ∧
    ∀ t x, ⇑(p.val.2.val t x) =ᵐ[μ] fun s => x (t⁻¹*s)

/-- Applies at both stages of the iteration. -/
def realize : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
  {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (α : System A G)
  (μ : Measure G) (hμ : LeftHaar μ)
  {B : Type z} [NonUnitalCStarAlgebra B]
  (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
  ∃ β : System B (PontryaginDual G),
    (∀ χ (f : CompactlySupportedContinuousMap G A),
      ∃ g : CompactlySupportedContinuousMap G A,
        (∀ t, g t = (χ t : ℂ) • f t) ∧ β.val χ (j f) = j g) ∧
    ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Star.Spec.Representation A H), Star.Spec.Nondegenerate A H π →
      Function.Injective π →
      ∃ (R : Star.Spec.Representation B (Lp H 2 μ))
        (p : CovariantPair α (Lp H 2 μ))
        (M : PontryaginDual G → U(Lp H 2 μ)),
        Star.Spec.Nondegenerate B (Lp H 2 μ) R ∧ Isometry R ∧
        (∀ f x, R (j f) x = integrated μ hμ p f x) ∧
        (∀ a x, ⇑(p.val.1 a x) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (x s)) ∧
        (∀ t x, ⇑(p.val.2.val t x) =ᵐ[μ] fun s => x (t⁻¹*s)) ∧
        (∀ χ x, ⇑(M χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s) ∧
        ∀ χ b x, M χ (R (β.val χ⁻¹ b) x) = R b (M χ x)

def radon : Prop :=
  ∀ {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
  ∀ {Y : Type v} [TopologicalSpace Y] [CommGroup Y] [IsTopologicalGroup Y]
  [T2Space Y] [LocallyCompactSpace Y] (m : Measure Y), LeftHaar m →
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  let d := Specs.D11.Ch18.RadonProduct.radonProduct_value m μ
  let D := {x : Lp (Lp H 2 μ) 2 m | ∃ (g : Cc Y) (f : Cc G) (a : H),
    ∀ᵐ y ∂m, ⇑(x y) =ᵐ[μ] fun s => g y • f s • a}
  Dense (Submodule.span ℂ D : Set (Lp (Lp H 2 μ) 2 m)) ∧
  ∃ J : Lp (Lp H 2 μ) 2 m ≃ₗᵢ[ℂ] Lp H 2 d,
    ∀ (x : Lp (Lp H 2 μ) 2 m) (g : Cc Y) (f : Cc G) (a : H),
      (∀ᵐ y ∂m, ⇑(x y) =ᵐ[μ] fun s => g y • f s • a) →
      ⇑(J x) =ᵐ[d] fun z => g z.1 • f z.2 • a


/-- The second regular coefficient becomes the constant first representation under Q.
The final clause describes the same transport for the individual first generators. -/
def untwist : Prop :=
  ∀ {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (m : Measure (PontryaginDual G))
  {B : Type z} [NonUnitalCStarAlgebra B] (β : System B (PontryaginDual G))
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (R : Star.Spec.Representation B E)
  (q : CovariantPair β (Lp E 2 m)) (M : PontryaginDual G → U(E)) (Q : U(Lp E 2 m)),
  (∀ b x, ⇑(q.val.1 b x) =ᵐ[m] fun χ => R (β.val χ⁻¹ b) (x χ)) →
  (∀ χ b x, M χ (R (β.val χ⁻¹ b) x) = R b (M χ x)) →
  (∀ x, ⇑(Q x) =ᵐ[m] fun χ => M χ (x χ)) →
  (∀ b x, Q (q.val.1 b x) = (R b).compLpL 2 m (Q x)) ∧
  ∀ (S : E →L[ℂ] E) (x : Lp E 2 m),
    ⇑(Q.symm (S.compLpL 2 m (Q x))) =ᵐ[m] fun χ => (M χ).symm (S (M χ (x χ)))
def normalized : Prop :=
  ∀ {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
  ∃ (_ : μ.IsHaarMeasure) (_ : μ.Regular) (m : Measure (PontryaginDual G)),
    LeftHaar m ∧ isCompatibleDualHaarValue μ m

def changes : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
  {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (α : System A G)
  (μ : Measure G), LeftHaar μ → ∀ [μ.IsHaarMeasure] [μ.Regular]
  (m : Measure (PontryaginDual G)) (hm : LeftHaar m), isCompatibleDualHaarValue μ m →
  ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (p : CovariantPair α H) (q : CovariantPair α (Lp H 2 μ))
  (M : PontryaginDual G → U(Lp H 2 μ)),
  (∀ a x, ⇑(q.val.1 a x) =ᵐ[μ] fun s => p.val.1 (α.val s⁻¹ a) (x s)) →
  (∀ t x, ⇑(q.val.2.val t x) =ᵐ[μ] fun s => x (t⁻¹*s)) →
  (∀ χ x, ⇑(M χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s) →
  let E := Lp H 2 μ
  let D := Lp E 2 m
  let L := Lp E 2 μ
  ∃ (Q : U(D)) (T : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (F : D ≃ₗᵢ[ℂ] L) (C W : U(L)),
    (∀ x, ⇑(Q x) =ᵐ[m] fun χ => M χ (x χ)) ∧
    (∀ g : Lp ℂ 2 m, Integrable (⇑g) m →
      ⇑(T g) =ᵐ[μ] fun r => ∫ χ, g χ * conj (χ r : ℂ) ∂m) ∧
    (∀ (g : Lp ℂ 2 m) (a : E) (x : D), (⇑x =ᵐ[m] fun χ => g χ • a) →
      ⇑(F x) =ᵐ[μ] fun r => T g r • a) ∧
    (∀ x, ∀ᵐ r ∂μ, ⇑(C x r) =ᵐ[μ] fun u => x r (u*r)) ∧
    (∀ x, ∀ᵐ r ∂μ, ⇑(W x r) =ᵐ[μ] fun u => p.val.2.val r (x r u)) ∧
    (let V := (F.trans C).trans W
     (∀ (S : E →L[ℂ] E), ‖S.compLpL 2 μ‖ = ‖S‖) ∧
     (∀ a x, V ((q.val.1 a).compLpL 2 m x) = (q.val.1 a).compLpL 2 μ (V x)) ∧
     (∀ t x, V ((q.val.2.val t).toLinearIsometry.toContinuousLinearMap.compLpL 2 m x) =
       (q.val.2.val t).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ (V x)) ∧
     ∀ η (x y : D), (⇑y =ᵐ[m] fun χ => x (η⁻¹*χ)) →
       V (Q y) = (M η).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ (V (Q x)))

end IndexGeometry.AN10.DoubleRegular.Spec
