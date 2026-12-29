import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GContactNecessary
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GContactSufficient

open Set
universe u
namespace A056.Geometry

private theorem unique_by_normalization
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : ConvexBody V → Set V → Prop)
    (transport : ∀ (K L : ConvexBody V) (z : V) (T : V ≃ₗ[ℝ] V) (Q : Set V),
      (L : Set V) = (fun x => z + T x) '' (K : Set V) →
      P K Q → P L ((fun x => z + T x) '' Q))
    (ball_unique : ∀ L, P L (unitBody V) → ∀ F, P L F → F = (unitBody V : Set V))
    (K : ConvexBody V) (Q : Set V) (hq : IsEllipsoid Q) (hp : P K Q) :
    ∃! F, P K F := by
  obtain ⟨z,T,rfl⟩ := hq
  let f := fun x : V => -T.symm z + T.symm x
  have hc : Convex ℝ (f '' (K : Set V)) := by
    have h := (K.convex.linear_image T.symm.toLinearMap).translate (-T.symm z)
    rw [image_image] at h
    exact h
  have hf : Continuous f := continuous_const.add T.symm.continuous_of_finiteDimensional
  let L : ConvexBody V :=
    ⟨f '' (K : Set V), hc, K.isCompact.image hf, K.nonempty.image f⟩
  have move (S : Set V) : P K S → P L (f '' S) :=
    transport K L (-T.symm z) T.symm S rfl
  have hball := move _ hp
  have he : f '' ((fun x => z + T x) '' (unitBody V : Set V)) = (unitBody V : Set V) := by
    rw [image_image]
    simp [f]
  rw [he] at hball
  refine ⟨_,hp,fun F hF => ?_⟩
  have hi : Function.Injective f := fun _ _ h => T.symm.injective (add_left_cancel h)
  exact Set.image_injective.mpr hi ((ball_unique L hball _ (move F hF)).trans he.symm)

theorem john_loewner :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    (∃! Q : Set V, IsJohnEllipsoid K Q) ∧
    (∃! Q : Set V, IsLoewnerEllipsoid K Q) ∧
    ((unitBody V : Set V) ⊆ (K : Set V) →
      (IsJohnEllipsoid K (unitBody V) ↔ HasContactDecomposition K)) ∧
    ((K : Set V) ⊆ (unitBody V : Set V) →
      (IsLoewnerEllipsoid K (unitBody V) ↔ HasContactDecomposition K)) := by
  intro V _ _ _ _ _ K hK
  obtain ⟨⟨J,hJ⟩,⟨E,hE⟩⟩ := exists_extremal K hK
  refine ⟨unique_by_normalization IsJohnEllipsoid ?_ ?_ K J hJ.2.1 hJ,
    unique_by_normalization IsLoewnerEllipsoid ?_ ?_ K E hE.2.1 hE, ?_, ?_⟩
  · exact fun A L z T Q h => (affine_transport A L z T Q h).1.mp
  · intro L h
    exact ((contact_sufficient L h.1 (contactNecessary L (.inl h))).1 h.2.2.1).2
  · exact fun A L z T Q h => (affine_transport A L z T Q h).2.mp
  · intro L h
    exact ((contact_sufficient L h.1 (contactNecessary L (.inr h))).2 h.2.2.1).2
  · exact fun hb => ⟨fun h => contactNecessary K (.inl h),
      fun hc => ((contact_sufficient K hK hc).1 hb).1⟩
  · exact fun hb => ⟨fun h => contactNecessary K (.inr h),
      fun hc => ((contact_sufficient K hK hc).2 hb).1⟩

end A056.Geometry
