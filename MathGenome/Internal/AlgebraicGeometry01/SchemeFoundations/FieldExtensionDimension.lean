import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FieldExtensionDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineFiberProducts
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Invariance of Krull dimension under extension of the ground field. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace SchemeFoundations.FieldExtensionDimension

private theorem ringKrullDim_eq_of_integral_injection {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hint : g.IsIntegral) (hinj : Function.Injective g) :
    ringKrullDim S = ringKrullDim R := by
  algebraize [g]
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) :=
    hint.comap_surjective hinj
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun p q hpq => Ideal.IsIntegral.under_lt_under hpq)
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    rw [Order.krullDim, iSup_le_iff]
    intro chain
    obtain ⟨q, hq⟩ := hsurj chain.head
    let : q.asIdeal.LiesOver chain.head.asIdeal :=
      ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
    obtain ⟨lifted, hlength, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain q.asIdeal
    rw [← hlength]
    exact Order.LTSeries.length_le_krullDim lifted

private theorem ringKrullDim_tensor_field (k L A : Type*) [Field k] [Field L] [Algebra k L]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim (A ⊗[k] L) = ringKrullDim A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · let j : A →+* A ⊗[k] L := Algebra.TensorProduct.includeLeftRingHom
    have h01 : (0 : A ⊗[k] L) = 1 := by
      simpa only [map_zero, map_one] using congrArg j (Subsingleton.elim (0 : A) 1)
    let := subsingleton_of_zero_eq_one h01
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · obtain ⟨n, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
    let gL := Algebra.TensorProduct.lTensor (S := L) L g
    have hinjL : Function.Injective gL := by
      change Function.Injective (g.toLinearMap.lTensor L)
      exact Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hinj
    have hfinL : gL.Finite :=
      RingHom.Finite.tensorProductMap (AlgHom.Finite.id k L) hfin
    let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k L
    calc
      ringKrullDim (A ⊗[k] L) = ringKrullDim (L ⊗[k] A) :=
        ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm k A L).toRingEquiv
      _ = ringKrullDim (L ⊗[k] MvPolynomial (Fin n) k) :=
        ringKrullDim_eq_of_integral_injection gL.toRingHom hfinL.to_isIntegral hinjL
      _ = ringKrullDim (MvPolynomial (Fin n) L) := ringKrullDim_eq_of_ringEquiv e.toRingEquiv
      _ = ringKrullDim (MvPolynomial (Fin n) k) := by
        simp [ringKrullDim_eq_zero_of_field]
      _ = ringKrullDim A :=
        (ringKrullDim_eq_of_integral_injection g.toRingHom hfin.to_isIntegral hinj).symm

/-- Every chain of irreducible closed subsets meets a chart at its smallest member.
The same chart then meets each member of the chain. -/
private theorem topologicalKrullDim_eq_iSup_openCover {X : Scheme.{u}}
    (𝒰 : X.OpenCover.{v}) :
    topologicalKrullDim ↑X = ⨆ i, topologicalKrullDim ↑(𝒰.X i) := by
  apply le_antisymm
  · unfold topologicalKrullDim
    rw [Order.krullDim, iSup_le_iff]
    intro chain
    obtain ⟨x, hx⟩ := chain.head.isIrreducible.nonempty
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding
      (𝒰.f i) (𝒰.f i).isOpenEmbedding
    have hy (j : Fin (chain.length + 1)) : (𝒰.f i) y ∈ chain j :=
      (chain.monotone (Fin.zero_le j)) hx
    let lifted : LTSeries (TopologicalSpace.IrreducibleCloseds ↑(𝒰.X i)) :=
      { length := chain.length
        toFun := fun j => e.symm ⟨chain j, ⟨y, hy j⟩⟩
        step := fun j => e.symm.strictMono (chain.step j) }
    exact (Order.LTSeries.length_le_krullDim lifted).trans
      (le_iSup (fun j => topologicalKrullDim ↑(𝒰.X j)) i)
  · exact iSup_le fun i => (𝒰.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem topologicalKrullDim_affine_base_change {k L : Type u} [Field k] [Field L]
    {A : CommRingCat.{u}} (f : Spec A ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (i : CommRingCat.of k ⟶ CommRingCat.of L) :
    topologicalKrullDim ↑(pullback f (Spec.map i)) = topologicalKrullDim ↑(Spec A) := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  have : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom]
  let : Algebra k L := i.hom.toAlgebra
  let e := (SchemeFoundations.AffineFiberProducts.affine_fiber_product φ i).isoPullback
  rw [← (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (A ⊗[k] L)) = topologicalKrullDim (PrimeSpectrum A)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact ringKrullDim_tensor_field k L A

/-- A finite type scheme and its scalar extension along any extension of fields have
the same Krull dimension. -/
theorem dimension_base_change :
    Specs.SchemeFoundations.FieldExtensionDimension.dimensionBaseChangeType.{u} := by
  intro k L _ _ _ X f _ _
  let i := CommRingCat.ofHom (algebraMap k L)
  let 𝒰 := X.affineOpenCover
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰.openCover f (Spec.map i)
  change topologicalKrullDim ↑(pullback f (Spec.map i)) = topologicalKrullDim ↑X
  rw [topologicalKrullDim_eq_iSup_openCover 𝒱, topologicalKrullDim_eq_iSup_openCover 𝒰.openCover]
  apply congrArg iSup
  funext j
  have : IsOpenImmersion (𝒰.f j) := 𝒰.map_prop j
  exact topologicalKrullDim_affine_base_change (𝒰.f j ≫ f) i

end SchemeFoundations.FieldExtensionDimension
