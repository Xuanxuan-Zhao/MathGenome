import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Regular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RegularPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Faithful

namespace IndexGeometry.AN10.D02.Regular
universe u v w

private theorem reflectLaws {V : Type*} [AddCommGroup V] [Module ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : V → V → V) (j : V → V) (T : V →ₗ[ℂ] (H →L[ℂ] H))
    (inj : Function.Injective T) (tm : ∀ f g, T (m f g) = T f * T g)
    (tj : ∀ f, T (j f) = star (T f)) :
      (∀ f g h, m (m f g) h = m f (m g h)) ∧
      (∀ f g h, m (f + g) h = m f h + m g h) ∧
      (∀ f g h, m f (g + h) = m f g + m f h) ∧
      (∀ (c : ℂ) f g, m (c • f) g = c • m f g) ∧
      (∀ (c : ℂ) f g, m f (c • g) = c • m f g) ∧
      (∀ f, j (j f) = f) ∧
      (∀ f g, j (m f g) = m (j g) (j f)) ∧
      (∀ f g, j (f + g) = j f + j g) ∧
      (∀ (c : ℂ) f, j (c • f) = star c • j f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g h
    apply inj
    rw [tm, tm, tm, tm, mul_assoc]
  · intro f g h
    apply inj
    rw [tm, map_add, map_add, tm, tm, add_mul]
  · intro f g h
    apply inj
    rw [tm, map_add, map_add, tm, tm, mul_add]
  · intro r f g
    apply inj
    rw [tm, map_smul, map_smul, tm, smul_mul_assoc]
  · intro r f g
    apply inj
    rw [tm, map_smul, map_smul, tm, mul_smul_comm]
  · intro f
    apply inj
    rw [tj, tj, star_star]
  · intro f g
    apply inj
    rw [tj, tm, tm, tj, tj, star_mul]
  · intro f g
    apply inj
    rw [tj, map_add, map_add, tj, tj, star_add]
  · intro r f
    apply inj
    rw [tj, map_smul, map_smul, tj, star_smul]

theorem algebra : Spec.algebra.{u,v} := by
  intro A _ G _ _ _ _ _ α μ hμ
  let V := CompactlySupportedContinuousMap G A
  choose m hm using fun f g : V => (Twist.closed α μ hμ f g).1
  choose j hj using fun f : V => (Twist.closed α μ hμ f f).2
  -- The direct sum over states supplies a separating coefficient representation.
  obtain ⟨H, n, i, c, _, _, ρ, _, _, hiso, hnd⟩ := C03.Faithful.faithfulSum A
  obtain ⟨p, _, _, hp⟩ := RegularPair.regular α μ hμ ρ hnd
  obtain ⟨T, hT, hmul, hstar, _⟩ := Twist.integratedRep μ hμ p
  have inj : Function.Injective T := by
    intro f g he
    apply (hp hiso.injective).2
    funext x
    rw [← hT, ← hT, he]
  have tm (f g : V) := hmul f g _ (hm f g)
  have tj (f : V) := hstar f _ (hj f)
  exact ⟨m, j, hm, hj, reflectLaws m j T inj tm tj⟩

theorem regular : Spec.regular.{u,v,w} :=
  ⟨algebra, Twist.integratedRep, RegularPair.regular⟩

end IndexGeometry.AN10.D02.Regular
