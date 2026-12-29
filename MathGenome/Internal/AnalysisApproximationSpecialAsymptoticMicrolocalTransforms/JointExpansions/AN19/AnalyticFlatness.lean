import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AnalyticFlatness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SmoothPresentation
import MathGenome.Internal.AlgebraCore.P103.Ch07.CompletedFlatnessLocality

open FourVolumes.AN05 IsLocalRing AdicCompletion TensorProduct
namespace JointExpansions.AN19
open Parameters ParameterSpec
namespace Flatness

/-- Reflect injectivity after cancelling the intermediate base change. -/
lemma descent {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra B C] [Module.FaithfullyFlat B C] (f : A →+* B)
    (h : ((algebraMap B C).comp f).Flat) : f.Flat := by
  algebraize [f, (algebraMap B C).comp f]
  change Module.Flat A B
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ u hu
  change Function.Injective (AlgebraTensorModule.lTensor B B u)
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective B C]
  have hi := (Module.Flat.lTensor_preserves_injective_linearMap (M := C) u hu).comp
    (AlgebraTensorModule.cancelBaseChange A B B C N).injective
  have he := AlgebraTensorModule.lTensor_comp_cancelBaseChange A B B (M := C) u
  change Function.Injective ⇑(AlgebraTensorModule.lTensor B C u ∘ₗ
    (AlgebraTensorModule.cancelBaseChange A B B C N).toLinearMap) at hi
  rw [he] at hi
  intro x y hxy
  exact hi (congrArg (AlgebraTensorModule.cancelBaseChange A B B C P) hxy)

lemma completionFaithful {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {I : Ideal R} (h : I.IsMaximal) : Module.FaithfullyFlat R (AdicCompletion I R) := by
  apply (P103.Ch07.CompletedFlatnessLocality.faithfullyFlat_iff R I).mpr
  rw [ringJacobson_eq_maximalIdeal, eq_maximalIdeal h]

/-- The shared polynomial representatives identify the completion maps at every order. -/
lemma ofJets {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B)
    {I : Ideal A} {J : Ideal B} (hi : I.IsMaximal) (hj : J.IsMaximal)
    (hm : I.map f = J) {m : ℕ} {φ : affinePolynomials m →+* A}
    (ha : jets I φ) (hb : jets J (f.comp φ)) : f.Flat := by
  have := completionFaithful hi
  have := completionFaithful hj
  obtain ⟨F,hF⟩ := completionOfJets ha
  obtain ⟨G,hG⟩ := completionOfJets hb
  let E := F.symm.trans G
  have compat : (algebraMap B (AdicCompletion J B)).comp f =
      E.toRingHom.comp (algebraMap A (AdicCompletion I A)) := by
    apply RingHom.ext
    intro a
    apply ext_evalₐ
    intro d
    let s := F.symm (of I A a)
    have hs := hF d s
    rw [show F s = of I A a from F.apply_symm_apply _, evalₐ_of] at hs
    have hp : I ^ d ≤ (J ^ d).comap f := Ideal.map_le_iff_le_comap.mp
      (by rw [Ideal.map_pow, hm])
    change evalₐ J d (of J B (f a)) = evalₐ J d (G s)
    rw [evalₐ_of, hG]
    exact congrArg (Ideal.quotientMap (J ^ d) f hp) hs
  apply descent (C := AdicCompletion J B) f
  rw [compat]
  exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
    (RingHom.Flat.of_bijective E.bijective)

lemma quotientLocal {S : Type} [CommRing S] [IsLocalRing S]
    (K : Ideal S) (J : Ideal (S ⧸ K)) (h : J.IsMaximal) : IsLocalRing (S ⧸ K) := by
  have : Nontrivial (S ⧸ K) := by
    by_contra! hs
    exact h.ne_top (Subsingleton.elim _ _)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective

end Flatness

theorem analyticFlatness : FlatnessSpec.analyticFlatness := by
  intro n p h
  refine (smoothPresentation p h).elim fun m hm => hm.elim fun k hk =>
    hk.elim fun e he => he.elim fun g hg => ?_
  have H := formalParameters p e g hg.1 hg.2.1 hg.2.2
  have : IsRegularLocalRing (AlgebraicSpec.algebraicLocal p) := h
  have : IsNoetherianRing (Rn n) := (localGerms n).1
  have : IsLocalRing (AlgebraicSpec.analyticLocal p) :=
    Flatness.quotientLocal (S := Rn n) _ (anIdeal p) H.2.2.1
  refine Flatness.ofJets (A := AlgebraicSpec.algebraicLocal p) (B := AlgebraicSpec.analyticLocal p)
    (AlgebraicSpec.localComparison p) (I := algIdeal p) (J := anIdeal p) ?_ ?_ ?_ (m := m) (φ := params p e) ?_ ?_
  · exact H.2.1
  · exact H.2.2.1
  · exact map_max p
  · exact H.2.2.2.1
  · exact H.2.2.2.2

end JointExpansions.AN19
