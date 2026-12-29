import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_02

open D13Unified Ch07.EvolutionMatrix
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_02

variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : TimeInterval}
  {A X : ℝ → Matrix (Fin n) (Fin n) 𝕂} {s : ℝ}

private lemma restrictSolution {x y : ℝ → Fin n → 𝕂}
    (hx : HomogeneousSolution I A x) (he : Set.EqOn y x I.carrier) :
    HomogeneousSolution I A y := by
  refine ⟨hx.1.congr he, fun t ht => ?_⟩
  rw [he ht]
  exact (hx.2 t ht).congr_of_mem he ht

theorem criterion : Specs.FourVolumes.EQ02.C04_02.criterion := by
  intro 𝕂 _ n I A hI hA X s hs
  let u : I.carrier := ⟨s, hs⟩
  obtain ⟨e, he⟩ := C04_01.evaluationEquiv I A u hI hA
  have ev (x : homogeneousSpace I A) : e x = x.val u :=
    DFunLike.congr_fun he x
  constructor
  · rintro ⟨B, hB⟩
    constructor
    · intro j
      obtain ⟨x, hx, ex⟩ := (B j).property
      apply restrictSolution hx
      intro t ht
      exact ((ex ⟨t, ht⟩).trans (funext (hB j ⟨t, ht⟩))).symm
    · have eq : ⇑(B.map e) = (X s).col := by
        funext j
        rw [Module.Basis.map_apply, ev]
        exact funext (hB j u)
      rw [← Matrix.linearIndependent_col_iff_isUnit, ← eq]
      exact (B.map e).linearIndependent
  · rintro ⟨hc, hu⟩
    let B := basisOfLinearIndependentOfCardEqFinrank' (X s).col
      (Matrix.linearIndependent_col_iff_isUnit.mpr hu) (by simp)
    refine ⟨B.map e.symm, fun j t i => ?_⟩
    let v : homogeneousSpace I A :=
      ⟨fun r k => X r k j, _, hc j, fun _ => rfl⟩
    have eq : (B.map e.symm) j = v := by
      apply e.injective
      rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, ev]
      unfold B
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']
      rfl
    rw [eq]

private lemma dataSolution (hA : ContinuousOn A I.carrier) (hs : s ∈ I.carrier)
    (ξ : Fin n → 𝕂) : LinearIVP I A 0 (fun t => U I A t s *ᵥ ξ) s ξ := by
  obtain ⟨_, hi, hd, hc, _⟩ :=
    Ch07.VariationConstants.variation_of_constants 𝕂 n I A 0 s ξ hs hA continuousOn_const
  refine ⟨⟨?_, ?_⟩, hs, ?_⟩
  · simpa using hc
  · simpa using hd
  · simpa using hi

private lemma readData (hA : ContinuousOn A I.carrier) (hs : s ∈ I.carrier)
    {t : ℝ} (ht : t ∈ I.carrier) {x} (hx : HomogeneousSolution I A x) :
    x t = U I A t s *ᵥ x s := by
  obtain ⟨_, _, _, _, hu, _⟩ :=
    Ch07.VariationConstants.variation_of_constants 𝕂 n I A 0 s (x s) hs hA continuousOn_const
  simpa using hu x hx.1.continuousOn rfl hx.2 ht

private lemma representation (hI : I.carrier.Nontrivial) (hA : ContinuousOn A I.carrier)
    (hs : s ∈ I.carrier) :
    FundamentalMatrix I A X ↔ IsUnit (X s) ∧
      Set.EqOn X (fun t => U I A t s * X s) I.carrier := by
  rw [criterion I A hI hA X s hs]
  constructor
  · rintro ⟨hc, hu⟩
    refine ⟨hu, fun t ht => ?_⟩
    ext i j
    exact congrFun (readData hA hs ht (hc j)) i
  · rintro ⟨hu, he⟩
    refine ⟨fun j => ?_, hu⟩
    apply restrictSolution (dataSolution hA hs ((X s).col j)).1
    intro t ht
    exact congrArg (fun M : Matrix (Fin n) (Fin n) 𝕂 => M.col j) (he ht)

theorem fundamental_iff : Specs.FourVolumes.EQ02.C04_02.fundamental_iff := by
  intro 𝕂 _ n I A hI hA X
  obtain ⟨s, hs⟩ := I.nonempty
  rw [representation hI hA hs, fundamental_characterization 𝕂 n I A hA s hs X]
  constructor
  · exact fun h => ⟨X s, h, fun C hC => fundamental_constant I A s hs hA X C hC.2⟩
  · rintro ⟨C, ⟨hu, he⟩, _⟩
    obtain rfl := fundamental_constant I A s hs hA X C he
    exact ⟨hu, he⟩

private lemma formula (hI : I.carrier.Nontrivial) (hA : ContinuousOn A I.carrier)
    (hs : s ∈ I.carrier) {t : ℝ} (ht : t ∈ I.carrier)
    (hX : FundamentalMatrix I A X) : U I A t s = X t * (X s)⁻¹ := by
  obtain ⟨hu, he⟩ := (representation hI hA hs).mp hX
  rw [he ht]
  exact (Matrix.mul_nonsing_inv_cancel_right _ _ ((X s).isUnit_iff_isUnit_det.mp hu)).symm

theorem changeBasis : Specs.FourVolumes.EQ02.C04_02.changeBasis := by
  intro 𝕂 _ n I A hI hA X hX Y
  obtain ⟨s, hs⟩ := I.nonempty
  obtain ⟨hu, he⟩ := (representation hI hA hs).mp hX
  rw [representation hI hA hs]
  constructor
  · rintro ⟨hv, hf⟩
    refine ⟨(X s)⁻¹ * Y s, (Matrix.isUnit_nonsing_inv_iff.mpr hu).mul hv, fun t ht => ?_⟩
    change Y t = X t * ((X s)⁻¹ * Y s)
    rw [← mul_assoc, ← formula hI hA hs ht hX]
    exact hf ht
  · rintro ⟨C, hc, hf⟩
    have ys : Y s = X s * C := hf hs
    refine ⟨ys.symm ▸ hu.mul hc, fun t ht => ?_⟩
    change Y t = U I A t s * Y s
    rw [ys, ← mul_assoc, ← show X t = U I A t s * X s from he ht]
    exact hf ht

theorem transport : Specs.FourVolumes.EQ02.C04_02.transport := by
  intro 𝕂 _ n I A hI hA s hs
  refine ⟨?_, U_self I A s hs hA, dataSolution hA hs, fun t ht =>
    ⟨fun _ hx => readData hA hs ht hx, fun _ hx => formula hI hA hs ht hx,
     fun r hr => composition 𝕂 n I A hA r hr s hs t ht,
     (inverse 𝕂 n I A hA s hs t ht).2, hasDerivWithinAt_U I A s hs hA t ht,
     starting_time_derivative 𝕂 n I A hA t ht s hs⟩⟩
  exact (fundamental_iff I A hI hA _).mpr
    ⟨contDiffOn_U I A s hs hA, hasDerivWithinAt_U I A s hs hA,
      fun t ht => (inverse 𝕂 n I A hA s hs t ht).1⟩

end FourVolumes.EQ02.C04_02
