import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackLocalLengths
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry BigOperators

universe u

namespace SchemeFoundations.FlatPullbackLocalLengths

open ChowCycleSpecs FlatPullbackLocalLengthSpecs
open private eq_of_generic_specializes from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private fromSpecStalk_chart_prime componentQuotientEquiv
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionCoefficients

noncomputable section

set_option linter.style.haveILetI false

variable {W : Scheme.{u}}

private theorem fromSpecStalk_specializes (w : W) (q : PrimeSpectrum (W.presheaf.stalk w)) :
    W.fromSpecStalk w q ⤳ w := by
  have h : W.fromSpecStalk w q ∈ Set.range (W.fromSpecStalk w) := ⟨q, rfl⟩
  rwa [W.range_fromSpecStalk] at h

private theorem mem_range_reducedClosure (η w : W) :
    w ∈ Set.range (reducedClosureι η) ↔ η ⤳ w := by
  rw [Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, specializes_iff_mem_closure]
  rfl

/-- Every nonclosed prime is the prime of a unique generic point specializing to the
chosen point. -/
theorem nonclosedPrimeComponents : NonclosedPrimeComponents.{u} := by
  intro W _ n w hw hdim
  let f := W.fromSpecStalk w
  have hf := f.isEmbedding.injective
  have hc : f (IsLocalRing.closedPoint (W.presheaf.stalk w)) = w :=
    Scheme.fromSpecStalk_closedPoint
  refine ⟨?_, hf.injOn, ?_⟩
  · intro q hq
    have hsp := fromSpecStalk_specializes w q
    have hn : f q ≠ w := fun he ↦ hq (hf (he.trans hc.symm))
    let C : irreducibleComponents W :=
      ⟨irreducibleComponent (f q), irreducibleComponent_mem_irreducibleComponents _⟩
    let η := genericPoints.ofComponent C
    have hη : η.1 ⤳ f q :=
      (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
    have he : f q = η.1 := by
      by_contra hne
      have h₁ := CartierCycleLocality.pointDim_step hsp hn.symm
      have h₂ := CartierCycleLocality.pointDim_step hη hne
      rw [hw] at h₁
      rw [hdim η.1 η.2] at h₂
      have h : (n : WithBot ℕ∞) + 1 + 1 ≤ ((n + 1 : ℕ) : WithBot ℕ∞) :=
        (add_le_add h₁ le_rfl).trans h₂
      norm_cast at h
      omega
    exact ⟨he ▸ η.2, hsp⟩
  · intro η hη
    have hmem : η ∈ Set.range f := Scheme.range_fromSpecStalk.symm ▸ hη.2
    obtain ⟨q, rfl⟩ := hmem
    refine ⟨q, ?_, rfl⟩
    intro hq
    have hqw : q = IsLocalRing.closedPoint (W.presheaf.stalk w) := hq
    have h := hdim (f q) hη.1
    rw [hqw, hc, hw] at h
    norm_cast at h
    omega

/-- Transport the length of a ring as a module over itself along a ring isomorphism. -/
private theorem selfLength_eq_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : Module.length A A = Module.length B B := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  let E := LinearEquiv.ofBijective (Algebra.linearMap A B) e.bijective
  exact E.length_eq.trans (Module.length_eq_of_surjective e.surjective)

set_option backward.isDefEq.respectTransparency false in
theorem localizedStalkLength : LocalizedStalkLength.{u} := by
  intro W w q
  dsimp only
  obtain ⟨U, hU, hw, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := w) (by simp)
  let V : W.affineOpens := ⟨U, hU⟩
  let x : U := ⟨w, hw⟩
  let η := W.fromSpecStalk w q
  obtain ⟨hη, hq⟩ := fromSpecStalk_chart_prime V x q
  let y : U := ⟨η, hη⟩
  let R := W.presheaf.stalk w
  let A := Γ(W, U)
  let B := W.presheaf.stalk η
  let T := Localization.AtPrime q.asIdeal
  letI : Algebra A R := W.presheaf.algebra_section_stalk x
  letI : Algebra A B := W.presheaf.algebra_section_stalk y
  letI algebraRT : Algebra R T := inferInstance
  letI algebraAT : Algebra A T := ((algebraMap R T).comp (algebraMap A R)).toAlgebra
  letI : SMul R T := algebraRT.toSMul
  letI : SMul A T := algebraAT.toSMul
  letI : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq' (R := A) (S := R) (A := T) rfl
  let Sx := (hU.primeIdealOf x).asIdeal.primeCompl
  let Sy := (hU.primeIdealOf y).asIdeal.primeCompl
  haveI : IsLocalization Sx R := hU.isLocalization_stalk x
  haveI : IsLocalization Sy B := hU.isLocalization_stalk y
  haveI : IsLocalization Sy T := by
    have he : Sy = (q.asIdeal.comap (algebraMap A R)).primeCompl :=
      congrArg (fun p : PrimeSpectrum A ↦ p.asIdeal.primeCompl) hq
    rw [he]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization Sx T q.asIdeal
  exact selfLength_eq_of_ringEquiv (IsLocalization.algEquiv Sy T B).toRingEquiv

private theorem componentStalkMap_surjective (η : W) (z : reducedClosure η) (w : W)
    (hz : reducedClosureι η z = w) : Function.Surjective (componentStalkMap η z w hz) := by
  subst w
  exact (reducedClosureι η).stalkMap_surjective z

private theorem componentStalkMap_ker_chart (η : W) (z : reducedClosure η) (w : W)
    (hz : reducedClosureι η z = w) (U : W.affineOpens) (hw : w ∈ U.1) :
    RingHom.ker (componentStalkMap η z w hz) =
      CartierRestrictionStalkSpecs.chartIdealStalk (reducedClosureIdeal η) U ⟨w, hw⟩ := by
  subst w
  exact CartierRestrictionStalks.closedImmersionStalkKer (reducedClosureIdeal η) z U hw

set_option backward.isDefEq.respectTransparency false in
theorem componentStalkKernel : ComponentStalkKernel.{u} := by
  intro W w q z hz
  obtain ⟨U, hU, hw, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := w) (by simp)
  let V : W.affineOpens := ⟨U, hU⟩
  let x : U := ⟨w, hw⟩
  obtain ⟨hη, hq⟩ := fromSpecStalk_chart_prime V x q
  rw [componentStalkMap_ker_chart _ _ _ hz V hw, CartierRestrictionStalkSpecs.chartIdealStalk,
    CartierRestrictionStalks.reducedClosureIdealOnChart V ⟨_, hη⟩, hq]
  letI := W.presheaf.algebra_section_stalk x
  let S := (hU.primeIdealOf x).asIdeal.primeCompl
  haveI : IsLocalization S (W.presheaf.stalk w) := hU.isLocalization_stalk x
  exact IsLocalization.map_under S (W.presheaf.stalk w) q.asIdeal

open Specs.SchemeFoundations.CartierRestrictionOfCycles (MulCoker mulMap mulEuler intLength)
open CartierRestrictionOfCycles (mulEuler_primeFiltration mulFiniteLength_of_support)

private theorem localizedModuleSelfLength {R : Type u} [CommRing R] (q : PrimeSpectrum R) :
    Module.length (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl R) =
      Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) := by
  let S := q.asIdeal.primeCompl
  let T := Localization.AtPrime q.asIdeal
  let e := IsLocalizedModule.linearEquiv S
    (LocalizedModule.mkLinearMap S R) (Algebra.linearMap R T)
  exact (e.extendScalarsOfIsLocalization S T).length_eq

private theorem quotientLength_of_surjective {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (hf : Function.Surjective f) (I : Ideal R) (hI : RingHom.ker f ≤ I) :
    Module.length R (R ⧸ I) = Module.length B (B ⧸ I.map f) := by
  let J := I.map f
  letI : Algebra R B := f.toAlgebra
  let g := Ideal.quotientMap (I := I) J f Ideal.le_comap_map
  have hg : Function.Bijective g := by
    refine ⟨?_, Ideal.quotientMap_surjective hf⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    change r ∈ J.comap f at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rwa [Ideal.comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hI] at hx
  let eg : (R ⧸ I) ≃ₐ[R] (B ⧸ J) :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) (fun r ↦ by
      change g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J (f r)
      exact Ideal.quotientMap_mk)
  exact eg.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective hf)

private theorem componentQuotientLength_eq_coker (w : W)
    (q : PrimeSpectrum (W.presheaf.stalk w)) (t : W.presheaf.stalk w) :
    componentQuotientLength (W.fromSpecStalk w q) w t =
      Module.length (W.presheaf.stalk w) (MulCoker ((W.presheaf.stalk w) ⧸ q.asIdeal) t) := by
  classical
  let η := W.fromSpecStalk w q
  have hz : w ∈ Set.range (reducedClosureι η) :=
    (mem_range_reducedClosure η w).mpr (fromSpecStalk_specializes w q)
  let f := componentStalkMap η hz.choose w hz.choose_spec
  have hf := componentStalkMap_surjective η hz.choose w hz.choose_spec
  have hk : RingHom.ker f = q.asIdeal := componentStalkKernel w q hz.choose hz.choose_spec
  have he := quotientLength_of_surjective f hf (Ideal.span {t} ⊔ q.asIdeal)
    (by rw [hk]; exact le_sup_right)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, (Ideal.map_eq_bot_iff_le_ker f).mpr hk.ge,
    sup_bot_eq] at he
  unfold FlatPullbackLocalLengthSpecs.componentQuotientLength
  rw [dite_eq_left hz]
  exact he.symm.trans (componentQuotientEquiv q t).length_eq.symm

private theorem componentQuotientLength_of_not_specializes (η w : W)
    (t : W.presheaf.stalk w) (h : ¬ η ⤳ w) : componentQuotientLength η w t = 0 := by
  unfold FlatPullbackLocalLengthSpecs.componentQuotientLength
  rw [dite_eq_right (mt (mem_range_reducedClosure η w).mp h)]

private theorem genericStalkLength_ne_top [IsLocallyNoetherian W]
    (η : W) (hη : η ∈ genericPoints W) :
    Module.length (W.presheaf.stalk η) (W.presheaf.stalk η) ≠ ⊤ := by
  let R := W.presheaf.stalk η
  have : Subsingleton (PrimeSpectrum R) := ⟨fun a b ↦
    (W.fromSpecStalk η).isEmbedding.injective
      ((eq_of_generic_specializes hη (fromSpecStalk_specializes η a)).trans
        (eq_of_generic_specializes hη (fromSpecStalk_specializes η b)).symm)⟩
  have : IsArtinianRing R := by
    apply isArtinianRing_iff_krullDimLE_zero.mpr
    rw [Ring.krullDimLE_iff, Nat.cast_zero, ringKrullDim]
    exact Order.krullDim_nonpos_of_subsingleton
  exact Module.length_ne_top

private theorem range_mul_self {R : Type u} [CommRing R] (t : R) :
    (mulMap R t).range = (Ideal.span {t} : Ideal R) := by
  ext a
  change (∃ b : R, t * b = a) ↔ a ∈ Ideal.span {t}
  rw [Ideal.mem_span_singleton]
  exact exists_congr (fun b ↦ eq_comm)

private theorem selfMulEuler {R : Type u} [CommRing R] (t : R) (ht : t ∈ nonZeroDivisors R) :
    mulEuler R t = ((Module.length R (R ⧸ Ideal.span {t})).toNat : ℤ) := by
  have hinj : Function.Injective (mulMap R t) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    exact (mem_nonZeroDivisors_iff_left.mp ht)
  unfold mulEuler intLength
  change ((Module.length R (R ⧸ (mulMap R t).range)).toNat : ℤ) -
    ((Module.length R (mulMap R t).ker).toNat : ℤ) = _
  rw [range_mul_self t, LinearMap.ker_eq_bot.mpr hinj, Module.length_bot]
  simp

/-- The local length of the Cartier cut, with scheme-theoretic generic weights. -/
theorem weightedQuotientLength : WeightedQuotientLength.{u} := by
  classical
  intro W _ n w hw hdim t ht hnz s hs
  dsimp only
  let R := W.presheaf.stalk w
  let m := IsLocalRing.closedPoint R
  let f : PrimeSpectrum R → W := W.fromSpecStalk w
  let T : Set (PrimeSpectrum R) := {m}ᶜ
  let V : Set W := {η ∈ genericPoints W | η ⤳ w}
  have hb : Set.BijOn f T V := nonclosedPrimeComponents n w hw hdim
  have hfin : T.Finite := hb.finite_iff_finite.mpr
    ((genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset fun _ h ↦ h.1)
  let Q := hfin.toFinset
  have hQ (q : PrimeSpectrum R) : q ∈ Q ↔ q ≠ m := Set.Finite.mem_toFinset _
  have hgeom (q : PrimeSpectrum R) (hq : q ∈ Q) : f q ∈ V :=
    hb.mapsTo ((hQ q).mp hq)
  have hanti (p : PrimeSpectrum R) (hp : p ∈ Q) (q : PrimeSpectrum R) (hq : q ∈ Q)
      (hpq : p.asIdeal ≤ q.asIdeal) : p = q := by
    apply hb.injOn ((hQ p).mp hp) ((hQ q).mp hq)
    exact eq_of_generic_specializes (hgeom q hq).1
      (((PrimeSpectrum.le_iff_specializes p q).mp hpq).map (W.fromSpecStalk w).continuous)
  have havoid (q : PrimeSpectrum R) (hq : q ∈ Q) : t ∉ q.asIdeal := by
    let η : genericPoints W := ⟨f q, (hgeom q hq).1⟩
    have hz : w ∈ Set.range (reducedClosureι η.1) :=
      (mem_range_reducedClosure η.1 w).mpr (hgeom q hq).2
    intro hmem
    apply hnz η hz.choose hz.choose_spec
    apply RingHom.mem_ker.mp
    rwa [componentStalkKernel w q hz.choose hz.choose_spec]
  have hbound : Module.support R R ⊆ insert m (↑Q : Set (PrimeSpectrum R)) := by
    intro q _
    by_cases hq : q = m
    · exact Or.inl hq
    · exact Or.inr ((hQ q).mpr hq)
  have hfiniteCoker (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
      IsFiniteLength R (MulCoker M t) :=
    (mulFiniteLength_of_support (M := M) t (by
      rintro q ⟨_, hqt⟩
      by_contra hneq
      exact havoid q ((hQ q).mpr hneq) (hqt (Ideal.mem_span_singleton_self t)))).2
  refine ⟨?_, ?_, ?_⟩
  · rw [← range_mul_self t]
    exact Module.length_ne_top_iff.mpr (hfiniteCoker R)
  · intro η
    refine ⟨genericStalkLength_ne_top η.1 η.2, ?_⟩
    by_cases hsp : η.1 ⤳ w
    · obtain ⟨q, _, hq⟩ := hb.surjOn (show η.1 ∈ V from ⟨η.2, hsp⟩)
      rw [← hq, componentQuotientLength_eq_coker]
      exact Module.length_ne_top_iff.mpr (hfiniteCoker (R ⧸ q.asIdeal))
    · simp [componentQuotientLength_of_not_specializes η.1 w t hsp]
  · rw [← selfMulEuler t ht]
    calc
      _ = ∑ q ∈ Q, ((Module.length (Localization.AtPrime q.asIdeal)
              (LocalizedModule q.asIdeal.primeCompl R)).toNat : ℤ) *
            intLength R (MulCoker (R ⧸ q.asIdeal) t) :=
        (mulEuler_primeFiltration t Q (fun q hq ↦ (hQ q).mp hq) hanti havoid R hbound).2
      _ = ∑ η ∈ s.filter (fun η ↦ η.1 ⤳ w),
            ((Module.length (W.presheaf.stalk η.1) (W.presheaf.stalk η.1)).toNat : ℤ) *
              ((componentQuotientLength η.1 w t).toNat : ℤ) := by
        apply Finset.sum_bij (fun q hq ↦ (⟨f q, (hgeom q hq).1⟩ : genericPoints W))
        · intro q hq
          exact Finset.mem_filter.mpr ⟨hs _, (hgeom q hq).2⟩
        · intro p hp q hq he
          have hval : f p = f q := congrArg (fun η : genericPoints W ↦ η.1) he
          exact hb.injOn ((hQ p).mp hp) ((hQ q).mp hq) hval
        · intro η hη
          obtain ⟨q, hq, he⟩ := hb.surjOn
            (show η.1 ∈ V from ⟨η.2, (Finset.mem_filter.mp hη).2⟩)
          exact ⟨q, (hQ q).mpr hq, Subtype.ext he⟩
        · intro q hq
          change _ = ((Module.length (W.presheaf.stalk (f q))
            (W.presheaf.stalk (f q))).toNat : ℤ) * _
          rw [localizedModuleSelfLength, localizedStalkLength w q, intLength]
          rw [show componentQuotientLength (f q) w t = _ from componentQuotientLength_eq_coker w q t]
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro η _
        by_cases hsp : η.1 ⤳ w
        · rw [ite_eq_left hsp]
        · simp [hsp, componentQuotientLength_of_not_specializes η.1 w t hsp]

/-- The coefficient may be evaluated at any specified lift to the reduced closure. -/
theorem componentQuotientLength_at (η w : W) (t : W.presheaf.stalk w)
    (z : reducedClosure η) (hz : reducedClosureι η z = w) :
    componentQuotientLength η w t =
      Module.length ((reducedClosure η).presheaf.stalk z)
        (((reducedClosure η).presheaf.stalk z) ⧸
          Ideal.span {componentStalkMap η z w hz t}) := by
  classical
  suffices ∀ h : w ∈ Set.range (reducedClosureι η), _ from this ⟨z, hz⟩
  intro h
  have he : z = h.choose :=
    (reducedClosureι η).isEmbedding.injective (hz.trans h.choose_spec.symm)
  subst z
  unfold FlatPullbackLocalLengthSpecs.componentQuotientLength
  rw [dite_eq_left h]


abbrev componentStalkMap := @FlatPullbackLocalLengthSpecs.componentStalkMap
abbrev componentQuotientLength := @FlatPullbackLocalLengthSpecs.componentQuotientLength

end

end SchemeFoundations.FlatPullbackLocalLengths
