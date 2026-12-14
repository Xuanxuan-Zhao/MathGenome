import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RealizeTaggedStep
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTags
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagFour
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTwoVariable
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.RealizeTaggedStep

universe u v

open GradedSpec InvTagsSpec InvTagModelSpec InvTwoVariableSpec InvMultidegreeDataSpec
open InvExtensionSpec InvRankDataSpec InvRankDataSpec.Filtration InvSizeSpec

noncomputable section

open private Q_mono power_mono height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private integer_single_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private controlledModel_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private controlledObservable_mono model_bracket_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelDescent
open private controlledFiltration_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

/-- The realization theorem reads the logarithm of the same tagged trajectory
to which the four-factor theorem and rank quotient apply. -/
theorem twoTagCoordinates_of_modelTrajectory
    {N : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold N t} {B : AdaptedIntegralBasis M d} {A : ℝ} {C : ℕ}
    (s : InvTagsSpec.CoefficientLifts B A C)
    {L : InvMultidegreeDataSpec.Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
    {m : ℕ}
    (constant : ∀ i : Fin (t + 1), InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
    (amplitude : ∀ i : Fin (t + 1), Fin m →
      InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
    (β : Fin m → ℝ) (h : ℤ) (p : G.space.AdaptedPolynomial)
    (hp : InvTagFourSpec.IsModelTrajectory s G constant amplitude β h p) (n : ℝ) :
    InvTwoVariableSpec.HasTwoTagCoordinates (F := M.toFilteredLieGroup) G
      (FilteredLieGroup.AdaptedPolynomial.eval p n)
      (fun i => n ^ (i.val + 1) • s.lift i.succ (constant i.succ))
      (fun i => ∑ j, Int.fract (β j * (h : ℝ)) •
        (n ^ (i.val + 1) • s.lift i.succ (amplitude i.succ j))) := by
  intro a i hi ha
  have hidx : tagDegree a = i.succ := Fin.ext hi
  change ((G.coordinates.symm (G.group.log (G.group.exp (∑ j : Fin (t + 1),
    n ^ j.val • p.coefficient j))) : Model L) a : N.Algebra) = _
  rw [(Bch.diffeomorphism G.group).1 _]
  rw [hp n a ha, hidx]
  by_cases hc : index a 1 = 0
  · simp [hc]
  · simp only [hc, ite_false, Submodule.coe_sum, Submodule.coe_smul, Fin.val_succ, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]

/-- On an additive quadruple the four coordinates from the one tagged model
give one controlled scalar sequence of lower degree. -/
theorem fourTagFactors (t C : ℕ) : ∃ D : ℕ, ∀ A, 2 ≤ A →
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {M : FilteredNilmanifold N t}
      (B : AdaptedIntegralBasis M d) (s : InvTagsSpec.CoefficientLifts B A C)
      {L : InvMultidegreeDataSpec.Filtration N (totalDegreeSet 2 t)}
      {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
      (ηplus : N.Algebra →ₗ[ℝ] ℝ)
      (ξ : InvRankDataSpec.Filtration.lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
      {r : ℕ} (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin r)),
      0 < t → InvTagsSpec.UsesOriginalLayers M.toFilteredLieGroup L →
      IsControlledBasis b B A C → 0 < q → (q : ℝ) ≤ Q A C →
      InvExtensionSpec.ControlledModel G.basis A C →
      InvTagsSpec.ControlledComponentCoordinates G A C →
      (∀ Z : InvRankDataSpec.Filtration.lieLayerSpace G.space.toFilteredLieGroup t,
        ξ Z = ηplus (GradedSpec.evaluate L (G.coordinates.symm (Z : G.group.Algebra)))) →
      InvPolySpec.IntegralFrequency G.space ξ →
      ControlledVectorObservable G.basis A C Θ → IsUnitVectorObservable Θ →
      HasVectorVerticalFrequency ξ Θ →
      ∀ (m : ℕ), ControlledCount A C m →
        ∀ (constant : ∀ i : Fin (t + 1),
            InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
          (amplitude : ∀ i : Fin (t + 1), Fin m →
            InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
          (β : Fin m → ℝ) (H : Finset ℕ) (p : ℕ → G.space.AdaptedPolynomial),
          (∀ h ∈ H, InvTagFourSpec.IsModelTrajectory s G constant amplitude β h (p h)) →
          (∀ h : Fin 4 → ℕ, (∀ j, h j ∈ H) → h 0 + h 1 = h 2 + h 3 →
            ∀ j, Int.fract (β j * (h 0 : ℝ)) + Int.fract (β j * (h 1 : ℝ)) =
                Int.fract (β j * (h 2 : ℝ)) + Int.fract (β j * (h 3 : ℝ))) →
          ∀ (h : Fin 4 → ℕ), (∀ j, h j ∈ H) → h 0 + h 1 = h 2 + h 3 →
            ∀ (a : Fin 4 → Fin r) (x : ℤ),
              IsControlledNilsequence.{0,0} A D (t - 1) (fun n =>
                let value (j : Fin 4) :=
                  Θ (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval (p (h j))
                    ((n + if j = 1 ∨ j = 3 then x else 0 : ℤ) : ℝ))) (a j)
                value 0 * value 1 * conjugate (value 2 * value 3)) := by
  obtain ⟨D, hD⟩ := InvTagFour.fourFactor.{u,v} t C
  refine ⟨D, ?_⟩
  intro A hA N d M B s L b q G ηplus ξ r Θ ht hL hb hq hqA hG hco hξ hInt hΘ hUnit hVert
    m hm constant amplitude β H p hp hfract h hh hsum a x
  have hz : (h 0 : ℤ) + (h 1 : ℤ) = (h 2 : ℤ) + (h 3 : ℤ) := by exact_mod_cast hsum
  obtain ⟨P, Y, e, E, g, F, hE, hF, hval⟩ :=
    hD A hA B s G ηplus ξ Θ ht hL hb hq hqA hG hco hξ hInt hΘ hUnit hVert
      m hm constant amplitude β (fun j => (h j : ℤ)) (fun j => p (h j)) hz
      (by simpa only [Int.cast_natCast] using hfract h hh hsum)
      (fun j => hp (h j) (hh j)) a (x : ℝ)
  refine ⟨⟨P, Y, e, E, g, F⟩, ⟨hE.1, ?_, hF⟩, ?_⟩
  · exact model_bracket_bound hE
  · funext n
    simpa [Nilsequence.eval, InvTagFourSpec.rectangleOffset] using hval (n : ℝ)


private theorem integerHeight {A : ℝ} {D : ℕ} (hA : 2 ≤ A)
    {z : ℤ} (hz : |(z : ℝ)| ≤ Q A D) :
    RationalEntryHeightAtMost (z : ℝ) (Q A D) := by
  refine ⟨(z : ℚ), by simp, ?_⟩
  have hQ : 1 ≤ Q A D := Real.one_le_exp (pow_nonneg (by linarith : 0 ≤ A) _)
  simpa [rationalHeight, Nat.cast_natAbs, Int.cast_abs, Nat.cast_max] using max_le hz hQ

private theorem topLayer_eq {N : NilpotentLieGroup.{u,v}} {t m : ℕ}
    {F : FilteredLieGroup N t} {L : InvMultidegreeDataSpec.Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} {G : GridModel b q (squareZeroSupport : Set _)}
    {A : ℝ} {C : ℕ} (S : SemidirectModel (F := F) G m A C) (ht : 0 < t) :
    (S.filtration.layer (bidegree 1 t) : Set S.group.Algebra) = S.space.lieLayer (t + 1) := by
  ext z
  obtain ⟨⟨x,U⟩, rfl⟩ := S.coordinates.surjective z
  change S.coordinates (x,U) ∈ S.filtration.layer (bidegree 1 t) ↔
    S.coordinates (x,U) ∈ S.space.lieLayer (t + 1)
  rw [S.layer_coordinates, S.ordinary_coordinates]
  simp only [lt_self_iff_false, false_or, ht, true_implies]
  simp only [show 1 < t + 1 by omega, true_implies,
    show ∀ i : Fin t, i.val + 1 < t + 1 from fun i => by omega]
  have he (i : Fin t) : i.val + 1 < t ↔ i.val + 2 < t + 1 := by omega
  simp [he]

/-- The ordinary adapted integral basis gives a basis of the top bidegree
layer. On its vectors the frequency is an integer of controlled size. -/
private theorem topFrequencyHeight {N : NilpotentLieGroup.{u,v}} {t m : ℕ}
    {F : FilteredLieGroup N t} {L : InvMultidegreeDataSpec.Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} {G : GridModel b q (squareZeroSupport : Set _)}
    {A : ℝ} {C : ℕ} (S : SemidirectModel (F := F) G m A C)
    (hA : 2 ≤ A) (ht : 0 < t)
    (η : S.filtration.layer (bidegree 1 t) →ₗ[ℝ] ℝ)
    (hη : InvPolySpec.IntegralFrequency S.space η)
    (hBound : ∀ (i : Fin S.dim) (hi : S.basis.basis i ∈ S.filtration.layer (bidegree 1 t)),
      |η ⟨S.basis.basis i, hi⟩| ≤ Q A C) :
    ∃ (e : ℕ) (Y : Module.Basis (Fin e) ℝ (S.filtration.layer (bidegree 1 t))),
      ControlledCount A C e ∧
      (∀ j i, RationalEntryHeightAtMost (S.basis.basis.repr (Y j : S.group.Algebra) i) (Q A C)) ∧
      ∀ j, RationalEntryHeightAtMost (η (Y j)) (Q A C) := by
  classical
  obtain ⟨k, _, hk⟩ := S.basis.adapted_tail (t + 1)
  let I := {i : Fin S.dim // k ≤ i.val}
  let e := Fintype.card I
  let idx : Fin e → Fin S.dim := Subtype.val ∘ (Fintype.equivFin I).symm
  have hinj : Function.Injective idx := Subtype.val_injective.comp (Fintype.equivFin I).symm.injective
  have hspan : Submodule.span ℝ (Set.range (fun i => S.basis.basis (idx i))) =
      S.filtration.layer (bidegree 1 t) := by
    apply SetLike.coe_injective
    rw [topLayer_eq S ht, hk, basisTail]
    congr 2
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨idx i, ((Fintype.equivFin I).symm i).property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fintype.equivFin I ⟨i, hi⟩, by simp [idx]⟩
  let Y := (Module.Basis.span (S.basis.basis.linearIndependent.comp idx hinj)).map
    (LinearEquiv.ofEq _ _ hspan)
  have hY (j : Fin e) : (Y j : S.group.Algebra) = S.basis.basis (idx j) := by
    simp [Y, Module.Basis.span_apply]
  have he : e ≤ S.dim := by simpa using Fintype.card_le_of_injective idx hinj
  refine ⟨e, Y, (Nat.cast_le.mpr he).trans S.control.1, ?_, ?_⟩
  · intro j i
    rw [hY, Module.Basis.repr_self]
    by_cases h : idx j = i
    · have hOne : 1 ≤ Q A C := Real.one_le_exp (pow_nonneg (by linarith : 0 ≤ A) C)
      simpa [h] using integerHeight hA (D := C) (z := 1)
        (by simpa only [Int.cast_one, abs_one] using hOne)
    · have hZero : 0 ≤ Q A C := Real.exp_nonneg _
      simpa [h, Finsupp.single_eq_of_ne (Ne.symm h)] using
        integerHeight hA (D := C) (z := 0) (by simpa only [Int.cast_zero, abs_zero] using hZero)
  · intro j
    have hmem : S.basis.basis (idx j) ∈ S.filtration.layer (bidegree 1 t) := hY j ▸ (Y j).property
    have hexp := integer_single_exp S.basis Bch.integerPower (idx j) 1
    obtain ⟨z, hz⟩ := hη ⟨S.basis.basis (idx j), hmem⟩ (by simpa using hexp)
    have hh := hBound (idx j) hmem
    rw [hz] at hh
    have hy : Y j = ⟨S.basis.basis (idx j), hmem⟩ := Subtype.ext (hY j)
    rw [hy, hz]
    exact integerHeight hA hh

private theorem nilsequence_weaken {t C D : ℕ} {A : ℝ} {R : Nilsequence.{u,v} t}
    (hA : 2 ≤ A) (h : C ≤ D) (hR : R.IsControlled A C) : R.IsControlled A D :=
  ⟨hR.1.trans (power_mono hA h),
    fun i j k => height_mono (hR.2.1 i j k) (Q_mono hA h),
    controlledObservable_mono hA h hR.2.2⟩

private def coefficientLifts_weaken {N : NilpotentLieGroup.{u,v}} {t d C D : ℕ}
    {M : FilteredNilmanifold N t} {B : AdaptedIntegralBasis M d} {A : ℝ}
    (hA : 2 ≤ A) (h : C ≤ D) (s : CoefficientLifts B A C) : CoefficientLifts B A D where
  lift := s.lift
  rightInverse := s.rightInverse
  rational i hi := by
    obtain ⟨e, b, he, hb⟩ := s.rational i hi
    exact ⟨e, b, he.trans (power_mono hA h), fun j k => height_mono (hb j k) (Q_mono hA h)⟩

set_option maxHeartbeats 1500000 in
theorem realization : RealizeTaggedStepSpec.realizationStatement.{u,v} := by
  classical
  intro t C
  obtain ⟨Cmodel, model⟩ := InvTags.modelWithCoordinateBounds.{u,v} t C
  let K := max C Cmodel
  obtain ⟨Crank, rank⟩ := InvTagModel.rankReduction.{u,v} t K
  obtain ⟨Cfour, four⟩ := fourTagFactors.{u,v} t K
  obtain ⟨Ctwo, two⟩ := InvTwoVariable.realization.{u,v} t K
  let D := max K (max Crank (max Cfour Ctwo))
  refine ⟨D, ?_⟩
  intro A hA N d M B l η s ht hl hRank hB hInt hCentral W L P hLW hPW hSpaces hPetal
    m hm constant amplitude β lo hi H petal u F hConstant hAmplitude hPetalValue hz hCoeff hF
    hWidth hWindow hFract
  have hCK : C ≤ K := le_max_left _ _
  have hModelK : Cmodel ≤ K := le_max_right _ _
  have hKD : K ≤ D := le_max_left _ _
  have hRankD : Crank ≤ D := by dsimp [D]; omega
  have hFourD : Cfour ≤ D := by dsimp [D]; omega
  have hTwoD : Ctwo ≤ D := by dsimp [D]; omega
  obtain ⟨ηplus, J, b, q, G, ξ, r, Θ, hηplus, _, hJ, hb, hq, hqA, hG, hξ,
    hIntG, hΘ, hUnit, hVert, hCo⟩ := model A hA N d M B l η ht hl hRank hB hInt hCentral
  let sK := coefficientLifts_weaken hA hCK s
  have hBK := controlledModel_mono B hA hCK hB
  have hmK := hm.trans (power_mono hA hCK)
  have hbK : IsControlledBasis b B A K :=
    ⟨hb.1.trans (power_mono hA hModelK),
      fun a i j => height_mono (hb.2.1 a i j) (Q_mono hA hModelK),
      fun a b c i j k h => height_mono (hb.2.2 a b c i j k h) (Q_mono hA hModelK)⟩
  have hqK := hqA.trans (Q_mono hA hModelK)
  have hGK := controlledModel_mono G.basis hA hModelK hG
  have hCoK : ControlledComponentCoordinates G A K :=
    fun a ha i j => height_mono (hCo a ha i j) (Q_mono hA hModelK)
  have hΘK : ControlledVectorObservable G.basis A K Θ :=
    ⟨hΘ.1.trans (Q_mono hA hModelK), controlledObservable_mono hA hModelK hΘ.2⟩
  have widenSpace (i : Fin (t + 1)) (V : Submodule ℝ (CoefficientSpace M.toFilteredLieGroup i))
      (hV : ControlledLiftedSpace s i V) : ControlledLiftedSpace sK i V := by
    obtain ⟨e, E, hd, he, hE, hIndep, hSpan⟩ := hV
    exact ⟨e, E, hd.trans (power_mono hA hCK), he.trans (power_mono hA hCK),
      (fun j k => (hE j k).trans (Q_mono hA hCK)), hIndep, hSpan⟩
  have hSpacesK (i : Fin (t + 1)) (hi : 0 < i.val) :
      ControlledLiftedSpace sK i (W i) ∧ ControlledLiftedSpace sK i (L i) ∧
        ControlledLiftedSpace sK i (P i) :=
    let ⟨hw, hl, hp⟩ := hSpaces i hi
    ⟨widenSpace i _ hw, widenSpace i _ hl, widenSpace i _ hp⟩
  choose p hp0 hp using fun h : ℕ =>
    InvTags.trajectory sK G hJ m hmK constant amplitude β (h : ℤ)
  obtain ⟨S, realize⟩ := two A hA N B G ht hBK hJ hbK hq hqK hGK hCoK m hmK
  obtain ⟨ζ, _, hζ, tests⟩ := realize r Θ ξ hΘK hUnit hVert
  obtain ⟨path, _, hTests⟩ := tests sK constant amplitude β lo hi hWidth
  have hMD := hModelK.trans hKD
  refine ⟨J, b, q, G, ξ, r, Θ, p, controlledModel_mono G.basis hA hKD hGK,
    (fun a ha i j => height_mono (hCoK a ha i j) (Q_mono hA hKD)),
    hIntG, ⟨hΘ.1.trans (Q_mono hA hMD), controlledObservable_mono hA hMD hΘ.2⟩,
    hUnit, hVert, (fun h _ => ⟨hp0 h, hp h⟩), ?_, ?_, ?_⟩
  · intro a
    obtain ⟨O, hO, hVertO, _, hAgree⟩ := hTests a
    let ψ : ShiftTest.{0,0} t :=
      { group := S.group
        ambientDegree := t + 1
        manifold := S.space
        dimension := S.dim
        basis := S.basis
        filtration := S.filtration
        test := ⟨path, O⟩
        frequency := ζ }
    obtain ⟨e, basis, he, hBasis, hFreq⟩ := topFrequencyHeight S hA ht ζ hVertO.2.1 hζ
    refine ⟨ψ, rfl, ⟨⟨controlledFiltration_weaken S.basis S.filtration hA hTwoD S.filtration_control,
      controlledObservable_mono hA hTwoD hO⟩, hVertO,
      e, basis, he.trans (power_mono hA hTwoD),
      (fun j i => height_mono (hBasis j i) (Q_mono hA hTwoD)),
      fun j => height_mono (hFreq j) (Q_mono hA hTwoD)⟩, ?_⟩
    intro h hh n
    have hAgreement := hAgree (h : ℤ)
      (by simpa only [Int.cast_natCast] using hWindow h hh) (n : ℝ) ((p h).eval G.space n)
      (twoTagCoordinates_of_modelTrajectory sK G constant amplitude β h (p h) (hp h) n)
    exact hAgreement
  · intro h hh a
    obtain ⟨R, hR, hRankR, hEval⟩ :=
      rank A hA N d M B l η sK ht hl hRank hBK W L P hLW hPW hSpacesK hPetal
        ηplus J b q G ξ r Θ hηplus hJ hbK hq hqK hGK hCoK hξ hΘK hUnit hVert
        m hmK constant amplitude β (h : ℤ) (petal h) hConstant hAmplitude (hPetalValue h hh)
        (u h) (p h) (F h) (hz h hh) (hp0 h)
        (by simpa only [Int.cast_natCast] using hCoeff h hh) (hp h)
        (controlledObservable_mono hA hCK (hF h hh).1) (hF h hh).2 a
    exact ⟨R, nilsequence_weaken hA hRankD hR, hRankR, hEval⟩
  · intro h hh hadd a x
    obtain ⟨R, hR, hEval⟩ := four A hA B sK G ηplus ξ Θ ht hJ hbK hq hqK hGK hCoK
      hξ hIntG hΘK hUnit hVert m hmK constant amplitude β H p (fun h _ => hp h) hFract
      h hh hadd a x
    refine ⟨R, nilsequence_weaken hA hFourD hR, ?_⟩
    funext n
    simpa using congrFun hEval n

end

end LocalUniformity.RealizeTaggedStep
