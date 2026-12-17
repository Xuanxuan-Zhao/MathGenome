import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OrbitData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimePowerTranslate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EulerMeans
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalPA
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Projections
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTight
import Batteries.Tactic.OpenPrivate
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace ArithmeticShiftLaws.OrbitData

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators
open CoreSpec PhaseClassSpec OrbitDataSpec ResidueSpecs PartialDilationsSpec EulerMeansSpec
  RetainedModuleSpec RotatedScaleSpec ScaleEquationSpec

open private meanError error_limsup_le meanError_le_tail clip clip_eq
  pa_continuous_of_separatesPoints pa_eventual from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure

private theorem phaseEuler {N : ℕ → ℕ} (hN : IsCutoffSequence N)
    {T : ℕ → ℕ → ℂ} (hT : IsPhaseApproximable N T) :
    HasEulerApproximation N T := by
  intro ε hε
  obtain ⟨M, c, v, hc, hv, herr⟩ := pa_eventual hN hT (ε / 4) (by positivity)
  obtain ⟨A, hA, hEuler⟩ := EulerMeans.euler_mean
  let D : ℝ := (M : ℝ) * M
  let δ := min (1 / 8 : ℝ) (ε / (16 * (D * A + 1)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨w, hw⟩ := EulerMeans.exists_window δ hδ hδ'
  obtain ⟨B, hB, hb⟩ := hEuler w
  refine ⟨M, δ, w, c, v, hδ, hδ', hw, hc, hv, ?_, ?_⟩
  · exact (error_limsup_le N _ _ (herr.mono fun _ h => h.le)).trans_lt (by linarith)
  have hbound : D * A * δ ≤ ε / 16 := by
    calc
      _ ≤ (D * A + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ ≤ (D * A + 1) * (ε / (16 * (D * A + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 16 := by field_simp
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN.2
  have hlog : Tendsto (fun j => Real.log (2 * (N j : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (hNreal.const_mul_atTop (by norm_num))
  have hvary : Tendsto (fun j => D * A * (N j : ℝ)⁻¹ +
      D * B * (Real.log (2 * (N j : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hNreal).const_mul (D * A)).add
      ((tendsto_inv_atTop_zero.comp hlog).const_mul (D * B))
  have hsmall := hvary.eventually_lt_const (show 0 < ε / 4 by positivity)
  filter_upwards [herr, hsmall] with j hj hsmallj
  let P (n : ℕ) := ∑ a, c j a * (v j a n : ℂ)
  let E := ∑ a, c j a * truncatedMean (N j) (v j a) w
  have hp : prefixAverage (N j) P =
      ∑ a, c j a * prefixAverage (N j) (fun n => (v j a n : ℂ)) := by
    simp only [CoreSpec.prefixAverage, P, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext a
    congr 1
    ext n
    ring
  have hmean : ‖prefixAverage (N j) (T j) - prefixAverage (N j) P‖ ≤
      meanError N T (fun _ => P) j := by
    simp only [CoreSpec.prefixAverage, meanError, ← Finset.sum_sub_distrib, ← sub_div,
      norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
  have hterm : ‖prefixAverage (N j) P - E‖ ≤
      D * (A * (δ + (N j : ℝ)⁻¹) + B / Real.log (2 * (N j : ℝ))) := by
    rw [hp]
    dsimp [E]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a : Fin M, ‖c j a * prefixAverage (N j) (fun n => (v j a n : ℂ)) -
          c j a * truncatedMean (N j) (v j a) w‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin M, (M : ℝ) *
          (A * (δ + (N j : ℝ)⁻¹) + B / Real.log (2 * (N j : ℝ))) := by
        apply Finset.sum_le_sum
        intro a _
        rw [← mul_sub, norm_mul]
        have ht := hb δ hδ hδ' hw (N j) (v j a) (hN.1 j) (hv j a)
        exact mul_le_mul (hc j a) ht (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [D, mul_assoc, nsmul_eq_mul]
  have hlast : ‖prefixAverage (N j) (T j) - E‖ ≤ 3 * ε / 4 := by
    calc
      _ ≤ ‖prefixAverage (N j) (T j) - prefixAverage (N j) P‖ +
          ‖prefixAverage (N j) P - E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        change meanError N T (fun i n => ∑ a, c i a * (v i a n : ℂ)) j < ε / 4 at hj
        have hm : ‖prefixAverage (N j) (T j) - prefixAverage (N j) P‖ ≤ ε / 4 :=
          hmean.trans hj.le
        have ht : ‖prefixAverage (N j) P - E‖ ≤ ε / 16 + ε / 4 := by
          refine hterm.trans ?_
          change D * A * (N j : ℝ)⁻¹ + D * B *
            (Real.log (2 * (N j : ℝ)))⁻¹ < ε / 4 at hsmallj
          rw [div_eq_mul_inv]
          nlinarith only [hbound, hsmallj]
        linarith
  exact hlast.trans_lt (by linarith)


open private finiteDimensional_retained from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
open private embed_add from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule

private def extendRetained {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W) :
    B D G →ₗ[ℂ] (∀ k : Fin D.count, (D.factor k).Carrier) := by
  classical
  exact LinearMap.pi fun k =>
    if h : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G)
    then LinearMap.proj (⟨k, h⟩ : Retained D G) else 0

private def includeRetained {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W) :
    B D G →ₗ[ℂ] A :=
  W.val.toLinearMap.comp (D.equiv.symm.toLinearMap.comp (extendRetained D G))

private theorem includeRetained_apply {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W) (a : B D G) :
    includeRetained D G a = (embed D G a : A) := by
  have he : extendRetained D G a = RetainedModuleSpec.extend D G a := by
    funext k
    by_cases hk : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G) <;>
      simp [extendRetained, RetainedModuleSpec.extend, hk] <;> rfl
  exact congrArg (fun x => (D.equiv.symm x : A)) he

private def readCoordinate {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (k : Fin m) (i : Fin r) (j : ℕ) :
    B D G →ₗ[ℂ] (Fin 1 → ℂ) :=
  LinearMap.pi fun _ => (LinearMap.proj i).comp ((L j).comp
    ((LinearMap.mulLeft ℂ (b k : A)).comp (includeRetained D G)))

private theorem phaseOfMultiplicative (N : ℕ → ℕ) (C : ℕ → Phase)
    (hC : ∀ j, IsMultiplicative (C j)) :
    IsPhaseApproximable N (fun j n => (C j n : ℂ)) := by
  refine ⟨⟨1, fun j n _ => (mem_sphere_zero_iff_norm.mp (C j n).property).le⟩, ?_⟩
  intro ε hε
  refine ⟨1, fun _ _ => 1, fun j _ => C j, by simp, fun j _ => hC j, ?_⟩
  simpa [Fin.sum_univ_one, CoreSpec.prefixAverage] using hε

universe u v

theorem retainedTests : retainedTestsStatement.{u, v} := by
  classical
  intro A _ _ _ W D G hG V m r b N hN L ht C hC XOut _ F ψ
  letI : FiniteDimensional ℂ (B D G) := finiteDimensional_retained D G
  have hH := (RetainedModule.split W D G hG).1
  let X (j n : ℕ) : Coordinates m r := fun k => xi D G V L j n (b k)
  let T j n := ψ (sampleBase (N j) n, F (fun k => C j k n, X j n))
  apply phaseEuler hN (T := T)
  refine phaseApproximable_of_meanApprox N hN T ⟨‖ψ‖, fun j n _ =>
    ψ.norm_coe_le_norm _⟩ ?_
  intro ε hε
  let Q := 2 * ‖ψ‖
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let δ := ε / 2 / (Q + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K₀, hK₀⟩ := ht δ hδ
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let disk := Metric.closedBall (0 : ℂ) K
  letI : CompactSpace disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Z := SampleBase × (Torus D G × (Fin m → Fin r → disk))
  let Zrow (j n : ℕ) : Z :=
    (sampleBase (N j) n, (fun k => C j k n, fun k i => clip K hK (X j n k i)))
  let read : Z → SampleBase × XOut :=
    fun z => (z.1, F (z.2.1, fun k i => z.2.2 k i))
  have hread : Continuous read := by
    exact continuous_fst.prodMk (F.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk (continuous_pi fun k => continuous_pi fun i =>
        continuous_subtype_val.comp ((continuous_apply i).comp ((continuous_apply k).comp
          (continuous_snd.comp continuous_snd))))))
  let f : C(Z, ℂ) := ⟨ψ ∘ read, ψ.continuous.comp hread⟩
  let base (g : C(SampleBase, ℂ)) : C(Z, ℂ) :=
    ⟨fun z => g z.1, g.continuous.comp continuous_fst⟩
  let torus (k : Retained D G) : C(Z, ℂ) :=
    ⟨fun z => (z.2.1 k : ℂ), continuous_subtype_val.comp
      ((continuous_apply k).comp (continuous_fst.comp continuous_snd))⟩
  let coord (p : Fin m × Fin r) : C(Z, ℂ) :=
    ⟨fun z => (z.2.2 p.1 p.2 : ℂ), continuous_subtype_val.comp
      ((continuous_apply p.2).comp ((continuous_apply p.1).comp
        (continuous_snd.comp continuous_snd)))⟩
  let gens := Set.range base ∪ (Set.range torus ∪ Set.range coord)
  refine ⟨fun j n => f (Zrow j n), ?_, ?_⟩
  · refine pa_continuous_of_separatesPoints N hN Zrow gens ?_ ?_ f
    · rintro g (⟨a, rfl⟩ | ⟨k, rfl⟩ | ⟨⟨k,i⟩, rfl⟩)
      · exact ArithmeticShiftLaws.residuePositionPhaseApproximation N hN a
      · exact phaseOfMultiplicative N (fun j => C j k) (fun j => hC j k)
      · let Φ : BoundedContinuousFunction disk ℂ :=
          BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
        let φ : BoundedContinuousFunction (Fin 1 → ℂ) ℂ :=
          (Φ.compContinuous (clip K hK)).compContinuous ⟨fun z => z 0, continuous_apply 0⟩
        have tight : IsTight N hN (fun j => observe (H D G) (readCoordinate b L k i j)) := by
          intro η hη
          obtain ⟨R, hR⟩ := ht η hη
          refine ⟨R, fun j => (measure_mono ?_).trans_lt (hR j)⟩
          intro n hn
          have hcoord : ‖X j n k i‖ ≤ ‖X j n‖ :=
            (norm_le_pi_norm (X j n k) i).trans (norm_le_pi_norm (X j n) k)
          have hnorm : ‖observe (H D G) (readCoordinate b L k i j) n‖ = ‖X j n k i‖ := by
            -- the function has one constant coordinate
            change ‖fun _ : Fin 1 => L j ((b k : A) * includeRetained D G (H D G n)) i‖ = _
            rw [pi_norm_const, includeRetained_apply]
            rfl
          exact (hn.trans_le (hnorm.le.trans hcoord))
        have he j n : φ (observe (H D G) (readCoordinate b L k i j) n) =
            coord (k, i) (Zrow j n) := by
          change (clip K hK (L j ((b k : A) * includeRetained D G (H D G n)) i) : ℂ) =
            (clip K hK (X j n k i) : ℂ)
          rw [includeRetained_apply]
          rfl
        simpa only [he] using ApproxB.phaseApproximation (H D G) hH 1 N hN (readCoordinate b L k i) tight φ
    · intro x y hxy
      by_cases hbase : x.1 = y.1
      · by_cases htorus : x.2.1 = y.2.1
        · have hh : x.2.2 ≠ y.2.2 := fun h => hxy (Prod.ext hbase (Prod.ext htorus h))
          obtain ⟨k, i, hi⟩ : ∃ k i, x.2.2 k i ≠ y.2.2 k i := by
            by_contra! h
            exact hh (funext fun k => funext (h k))
          exact ⟨coord (k,i), Or.inr (Or.inr ⟨_, rfl⟩), fun h => hi (Subtype.ext h)⟩
        · obtain ⟨k, hk⟩ : ∃ k, x.2.1 k ≠ y.2.1 k := by
            by_contra! h
            exact htorus (funext h)
          exact ⟨torus k, Or.inr (Or.inl ⟨k, rfl⟩), fun h => hk (Subtype.ext h)⟩
      · obtain ⟨g, hg₁, hg₂, _⟩ := exists_continuous_zero_one_of_isClosed
          (isClosed_singleton (x := x.1)) (isClosed_singleton (x := y.1))
          (Set.disjoint_singleton.mpr hbase)
        let a : C(SampleBase, ℂ) :=
          ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
        refine ⟨base a, Or.inl ⟨a, rfl⟩, ?_⟩
        change (g x.1 : ℂ) ≠ (g y.1 : ℂ)
        rw [hg₁ (Set.mem_singleton _), hg₂ (Set.mem_singleton _)]
        norm_num
  · apply (error_limsup_le N _ _ (a := ε / 2) (Eventually.of_forall fun j => ?_)).trans_lt
      (by linarith)
    let bad : Set ℕ := {n | K < ‖X j n‖}
    have hbad : (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real bad ≤ δ := by
      rw [← ENNReal.toReal_ofReal hδ.le]
      apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
      exact (measure_mono (fun n hn => (le_max_right 1 K₀).trans_lt hn)).trans (hK₀ j).le
    calc
      _ ≤ Q * (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real bad := by
        apply meanError_le_tail N hN _ _ j bad Q
        · intro n
          refine (norm_sub_le _ _).trans ?_
          change ‖ψ (sampleBase (N j) n, F (fun k => C j k n, X j n))‖ +
            ‖ψ (read (Zrow j n))‖ ≤ Q
          simpa only [Q, two_mul] using add_le_add
            (ψ.norm_coe_le_norm (sampleBase (N j) n, F (fun k => C j k n, X j n)))
            (ψ.norm_coe_le_norm (read (Zrow j n)))
        · intro n hn
          change ψ (sampleBase (N j) n, F (fun k => C j k n, X j n)) =
            ψ (sampleBase (N j) n, F (fun k => C j k n,
              fun k i => (clip K hK (X j n k i) : ℂ)))
          have heq : (fun k i => (clip K hK (X j n k i) : ℂ)) = X j n := by
            funext k i
            exact clip_eq K hK _ ((norm_le_pi_norm _ i).trans
              ((norm_le_pi_norm _ k).trans (le_of_not_gt hn)))
          rw [heq]
      _ ≤ Q * δ := mul_le_mul_of_nonneg_left hbad hQ
      _ ≤ ε / 2 := by
        dsimp [δ]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < Q + 1)]
        nlinarith




theorem conditionalReadings : conditionalReadingsStatement := by
  intro m r μ ρ _ η hρ F hF hm hgen ψ g
  have hψ : StronglyMeasurable ψ := ψ.continuous.stronglyMeasurable
  have hg : StronglyMeasurable g := hψ.integral_kernel
  have hbounded (x : Space) : ‖g x‖ ≤ ‖ψ‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ x)
      (ae_of_all (ρ x) ψ.norm_coe_le_norm)
  have hg₂ : MemLp g 2 η := MemLp.of_bound hg.aestronglyMeasurable ‖ψ‖ (ae_of_all _ hbounded)
  have hgi : Integrable g η := hg₂.integrable (by norm_num)
  have he := Projections.l2Convergence F g hF hm hg₂
  let mSpace : MeasurableSpace Space := inferInstance
  have hid : η[g | mSpace] =ᵐ[η] g :=
    (condExp_of_stronglyMeasurable le_rfl hg hgi).eventuallyEq
  refine ⟨?_, ?_⟩
  · rw [hgen] at he
    convert he using 1
    ext n
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hid.symm)
  · intro n s hs
    rw [setIntegral_condExp (hF n) hgi hs, ← hρ]
    symm
    have hs' : MeasurableSet s := hF n s hs
    have hf : Integrable (fun p : Space × Coordinates m r => ψ p.2) (η ⊗ₘ ρ) :=
      (MemLp.of_bound ((hψ.comp_measurable measurable_snd).aestronglyMeasurable)
        ‖ψ‖ (ae_of_all _ fun p => ψ.norm_coe_le_norm p.2)).integrable (q := 2) (by norm_num)
    simpa only [Measure.restrict_univ, g] using
      Measure.setIntegral_compProd hs' MeasurableSet.univ hf.integrableOn


open OrbitCoordinatesSpec PrimeIncrementsSpec UnitCocycleSpec
open private translate_units_mul translate_cancel stabilizer_of_translate continuous_eval
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbitClosure
open private finiteDimensional_retained from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit

private theorem recoverByInverse
    {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (S : Submodule B E) (ρ : Kernel Space E) [IsMarkovKernel ρ]
    (ν : ProbabilityMeasure S) (pull : E → S)
    (hpull : Measurable pull) (hinv : Function.LeftInverse pull Subtype.val)
    (g : Space → (LawOrbitSpec.imageAlgebra S)ˣ)
    (hg : @Measurable _ _ _ (borel _) g)
    (hρ : ∀ᵐ x ∂LawOrbitSpec.baseMeasure, ρ x = Measure.map Subtype.val
      (LawOrbitSpec.translate (LawOrbitSpec.imageAlgebra S) ν (g x : _) : Measure S)) :
    Measure.map (fun p : Space × E =>
      (↑((g p.1)⁻¹) : LawOrbitSpec.imageAlgebra S).val (pull p.2))
      (LawOrbitSpec.baseMeasure ⊗ₘ ρ) = (ν : Measure S) := by
  let D := LawOrbitSpec.imageAlgebra S
  letI : MeasurableSpace Dˣ := borel Dˣ
  letI : BorelSpace Dˣ := ⟨rfl⟩
  let a (p : Space × E) : S := (↑((g p.1)⁻¹) : D).val (pull p.2)
  have ha : Measurable a :=
    (continuous_eval D).measurable.comp
      (((Units.continuous_coe_inv.measurable.comp hg).comp measurable_fst).prodMk
        (hpull.comp measurable_snd))
  ext t ht
  rw [Measure.map_apply ha ht, Measure.compProd_apply (ha ht)]
  calc
    _ = ∫⁻ _x : Space, (ν : Measure S) t ∂LawOrbitSpec.baseMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hρ] with x hx
      let f : E → S := fun y => (↑((g x)⁻¹) : D).val (pull y)
      have hf : Measurable f :=
        ((↑((g x)⁻¹) : D).val.continuous.measurable).comp hpull
      change ρ x (f ⁻¹' t) = _
      rw [← Measure.map_apply hf ht, hx, Measure.map_map hf measurable_subtype_coe]
      have heq : f ∘ (Subtype.val : S → E) = (↑((g x)⁻¹) : D).val := by
        funext y
        simp only [Function.comp_apply, f, hinv y]
      rw [heq]
      exact congrArg (fun law : ProbabilityMeasure S => (law : Measure S) t)
        (translate_cancel D ν (g x))
    _ = _ := by
      rw [lintegral_const]
      have hm : LawOrbitSpec.baseMeasure Set.univ = 1 := by
        change (ResidueSpecs.haarValue.prod volume).restrict
          (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) Set.univ = 1
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Measure.prod_prod, measure_univ, Real.volume_Ioo]
        norm_num
      rw [hm, mul_one]


open LawOrbitSpec
open private baseProbability orbit_translate from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem canonicalRepresentative : canonicalRepresentativeStatement := by
  classical
  intro B E _ _ _ _ _ _ _ _ _ _ A ρ _ hFixed
  unfold CanonicalRepresentative
  intro μ
  obtain ⟨S, hS, hzero, hnonzero⟩ := hFixed
  letI : IsProbabilityMeasure baseMeasure := baseProbability
  refine ⟨S, hS, ?_, ?_⟩
  · intro hs
    have he : ρ =ᵐ[baseMeasure] Kernel.const Space (Measure.dirac (0 : E)) :=
      (hzero hs).mono fun _ hx => by simpa using hx
    have he' := Measure.compProd_congr he
    rw [show μ = baseMeasure ⊗ₘ ρ from rfl, he']
    ext t ht
    rw [Measure.snd, Measure.map_apply measurable_snd ht, Measure.compProd_apply (measurable_snd ht)]
    simp only [Kernel.const_apply]
    change (∫⁻ _x : Space, (Measure.dirac (0 : E)) t ∂baseMeasure) = _
    simp
  intro hS₀
  obtain ⟨ν₀, K, hK, hgen, hstab, hcompact, orb, horb, b, hb, hbρ, hbeq, hintrinsic⟩ := hnonzero hS₀
  refine ⟨K, hK, hcompact, ?_⟩
  intro a c e rep hrep hsection
  letI : FiniteDimensional ℂ S :=
    inferInstanceAs (FiniteDimensional ℂ ↥(S.restrictScalars ℂ))
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS₀
  let D := imageAlgebra S
  letI : CommRing D := commutativeImage S
  let A' : PrimePowerLabels D := mapLabels (actionHom S).rangeRestrict.toRingHom A
  letI : MeasurableSpace Dˣ := borel Dˣ
  letI : BorelSpace Dˣ := ⟨rfl⟩
  letI : MeasurableSpace (Dˣ ⧸ K) := borel _
  letI : BorelSpace (Dˣ ⧸ K) := ⟨rfl⟩
  let f (x : Space) : GStar a c := (e (b x)).toAdd
  have hf : Measurable f := (continuous_toAdd.comp e.continuous).measurable.comp hb
  have hsol : SatisfiesAdditiveRescaling e A' f := by
    intro p q _ _ hpq
    filter_upwards [hbeq p q hpq] with x hx
    rw [PrimeIncrements.additiveIncrement_eq_unitClass e (actionHom S).rangeRestrict.toRingHom]
    change (e (b (dilation p q x))).toAdd - (e (b x)).toAdd = _
    have hx' := congrArg (fun y => (e y).toAdd) hx
    change (e (b (dilation p q x))).toAdd = _ at hx'
    rw [hx', map_mul]
    change (e (b x)).toAdd + (e (QuotientGroup.mk (imageUnit S
      (rescalingMultiplier A p q x.1)))).toAdd - (e (b x)).toAdd = _
    rw [add_sub_cancel_left]
    rfl
  obtain ⟨γ, ψ, hγ, hψ, henergy⟩ :=
    (PrimePowerTranslate.criterion e A').mp ⟨f, hf, hsol⟩
  obtain ⟨P, hP, hlim, hformula⟩ := PrimePowerTranslate.formula e A' γ ψ hγ hψ henergy
  obtain ⟨k, hk⟩ := (hformula f hf).mp hsol
  let b₀ := CompensatedSeriesSpec.translate γ ψ P
  let g := rep ∘ b₀
  let u := rep k
  let ν := LawOrbitSpec.translate D ν₀ (u : D)
  let pull (y : E) : S := if hy : y ∈ S then ⟨y, hy⟩ else 0
  have hSm : MeasurableSet (S : Set E) := (S.restrictScalars ℂ).closed_of_finiteDimensional.measurableSet
  have hpull : Measurable pull := measurable_id.dite measurable_const hSm
  have hpull' : Function.LeftInverse pull Subtype.val := fun y => by simp [pull, y.property]
  have hg : Measurable g :=
    hrep.comp (CompensatedSeries.construction e A' γ ψ hγ hψ P hP hlim).1
  have hcomm : Commutes D := fun x y => mul_comm x y
  have htransport : ∀ᵐ x ∂baseMeasure, ρ x =
      Measure.map Subtype.val (LawOrbitSpec.translate D ν (g x : D) : Measure S) := by
    filter_upwards [hbρ, hk] with x hx hfx
    have hmk : QuotientGroup.mk (s := K) (g x * u) = b x := by
      apply e.injective
      apply Multiplicative.toAdd.injective
      rw [QuotientGroup.mk_mul, map_mul]
      change unitClass e (rep (b₀ x)) + unitClass e (rep k) = f x
      rw [hsection _, hsection _, hfx]
    rw [hx, ← hmk, horb, translate_units_mul]
  refine ⟨γ, ψ, P, hγ, hψ, henergy, hP, hlim,
    ν, pull, hpull, hpull', LawOrbitClosure.generates_translate D hcomm ν₀ hgen u,
    ?_, htransport, recoverByInverse S ρ ν pull hpull hpull' g hg htransport, ?_⟩
  · intro a
    exact (hstab a).trans ((LawOrbitClosure.mem_stabilizer D ν₀ a).symm.trans
      (stabilizer_of_translate D hcomm ν₀ u a))
  · intro ν' hν'
    obtain ⟨horbits, hstabilizer⟩ := hintrinsic ν' hν'
    exact ⟨horbits.trans (orbit_translate D ν₀ u).symm, hstabilizer⟩


open private continuousScalarAction coordinateAction_eval from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

theorem rotatedTests : rotatedTestsStatement.{u} := by
  intro A _ _ _ W D G hG V m r b act hact N hN L ht t ψ
  let C (j : ℕ) (k : Retained D G) : Phase := fun n => ShiftLimits.Phase.twist (t j k) n
  have hC (j k) : IsMultiplicative (C j k) :=
    ⟨(ShiftLimits.Phase.twist (t j k)).one_apply,
      fun _ _ ha hb _ => (ShiftLimits.Phase.twist (t j k)).map_mul ha hb⟩
  let F : C(Torus D G × Coordinates m r, Coordinates m r) :=
    ⟨fun x => coordinateAction b act (scalarUnits D G x.1⁻¹) x.2, by
      have hh := (continuousScalarAction (r := r) b act hact 1).comp
        ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
      change Continuous (fun x : Torus D G × Coordinates m r =>
        coordinateAction b act (1 * scalarUnits D G x.1⁻¹) x.2) at hh
      simpa only [one_mul] using hh⟩
  let ψ' := ψ.compContinuous (⟨fun x : SampleBase × Coordinates m r =>
    ((x.1.1, (x.1.2 : ℝ)), x.2), by fun_prop⟩ :
      C(SampleBase × Coordinates m r, Space × Coordinates m r))
  have hf j n : F (fun k => C j k n, fun k => xi D G V L j n (b k)) =
      (fun k => rotatedObservation D G V L t j n (b k)) := by
    change coordinateAction b act (scalarUnits D G (rotationPhase D G t j n)⁻¹)
      (fun k => xi D G V L j n (b k)) = _
    rw [map_inv]
    change coordinateAction b act ((rotation D G t j n)⁻¹) _ = _
    rw [coordinateAction_eval, RotatedScale.rotatedObservationAction D G V r L t
      act (RetainedModule.rightAction D G act r) hact (fun _ _ _ => rfl)]
    rfl
  simpa only [hf, ψ', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    sampleBase] using retainedTests D G hG V b N hN L ht C hC F ψ'


theorem residuePositionFields : residuePositionFieldsStatement := by
  classical
  have hc : residuePositionEvents.Countable := (countable_range _).union (countable_range _)
  let m₀ : MeasurableSpace Space := inferInstance
  let m : MeasurableSpace Space := MeasurableSpace.generateFrom residuePositionEvents
  have hle : m ≤ m₀ := by
    apply MeasurableSpace.generateFrom_le
    rintro s (⟨⟨d, v⟩, rfl⟩ | ⟨t, rfl⟩)
    · have hv : Continuous (fun x : Space => residueValue d x.1) :=
        (OrdinaryV89.ProfiniteInt.continuous_residue (d : ℕ)).comp continuous_fst
      exact @IsClosed.measurableSet Space _ _ m₀ (by infer_instance)
        (isClosed_singleton.preimage hv)
    · exact measurableSet_lt measurable_snd measurable_const
  letI : @MeasurableSpace.CountablyGenerated Space m := ⟨⟨_, hc, rfl⟩⟩
  letI : @MeasurableSpace.SeparatesPoints Space m := @MeasurableSpace.separatesPoints_iff Space m |>.mpr fun x y h => by
    have hz : ∀ (d : ℕ) [NeZero d], residueValue d x.1 = residueValue d y.1 := by
      intro d hd
      let e : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd.out⟩
      let s := {w : Space | residueValue d w.1 = residueValue d x.1}
      have hs : s ∈ residuePositionEvents := Or.inl ⟨⟨e, residueValue d x.1⟩, rfl⟩
      exact ((h s (MeasurableSpace.measurableSet_generateFrom hs)).mp rfl).symm
    have hfst : x.1 = y.1 :=
      OrdinaryV89.ProfiniteInt.ext_of_residue hz
    have hmon {x y : Space}
        (hxy : ∀ s ∈ residuePositionEvents, x ∈ s → y ∈ s) : y.2 ≤ x.2 := by
      by_contra! hh
      obtain ⟨t, ht₁, ht₂⟩ := exists_rat_btwn hh
      exact (not_lt_of_ge ht₂.le) (hxy _ (Or.inr ⟨t, rfl⟩) ht₁)
    exact Prod.ext hfst (le_antisymm
      (hmon fun s hs => (h s (MeasurableSpace.measurableSet_generateFrom hs)).mpr)
      (hmon fun s hs => (h s (MeasurableSpace.measurableSet_generateFrom hs)).mp))
  have hId : @Measurable Space Space m₀ m id := fun _ hs => hle _ hs
  have hEmb : @MeasurableEmbedding Space Space m₀ m id := @Measurable.measurableEmbedding Space Space m id inferInstance m₀ inferInstance hId Function.injective_id
  have hgen : m = m₀ := le_antisymm hle (fun s hs => by
    simpa using @MeasurableEmbedding.measurableSet_image' Space Space m₀ m id hEmb s hs)
  have hsome : {x : Space | x.2 < (0 : ℚ)} ∈ residuePositionEvents :=
    Or.inr ⟨0, rfl⟩
  let t := Set.enumerateCountable hc {x : Space | x.2 < (0 : ℚ)}
  have ht : Set.range t = residuePositionEvents := Set.range_enumerateCountable_of_mem hc hsome
  refine ⟨t, ht, finite_memPartition _, ?_, ?_⟩
  · exact monotone_nat_of_le_succ (MeasurableSpace.generateFrom_memPartition_le_succ t)
  · rw [MeasurableSpace.iSup_generateFrom,
      MeasurableSpace.generateFrom_iUnion_memPartition, ht]
    exact hgen


theorem residuePositionReadings : residuePositionReadingsStatement := by
  obtain ⟨t, ht, _, hmono, hgen⟩ := residuePositionFields
  refine ⟨t, ht, ?_⟩
  intro m r μ ρ _ η hρ φ g F
  have hle (n : ℕ) : F n ≤ (inferInstance : MeasurableSpace Space) :=
    (le_iSup F n).trans hgen.le
  obtain ⟨hlim, hcells⟩ := conditionalReadings μ ρ hρ F hle hmono hgen φ
  exact ⟨hlim, fun n s hs => hcells n s (MeasurableSpace.measurableSet_generateFrom hs)⟩

theorem retainedObservation : retainedObservationStatement.{u} := by
  intro A _ _ _ V hV Q hQ W hW D G hG hGV m r b N hN L ht
  let R (j : ℕ) : B D G →ₗ[ℂ] Coordinates m r :=
    LinearMap.pi fun k => (L j).comp
      ((LinearMap.mulLeft ℂ (b k : A)).comp (includeRetained D G))
  have he j n k : R j (H D G n) k = xi D G V L j n (b k) := by
    change L j ((b k : A) * includeRetained D G (H D G n)) = _
    rw [includeRetained_apply]
    rfl
  have ht' := ArithmeticShiftLaws.scaleTight V hV Q hQ W hW D G hG hGV r N hN L ht 1 le_rfl m b
  have hfloor : (fun j => ⌊(1 : ℝ) * (N j : ℝ)⌋₊) = N := by
    funext j
    simp
  have ht'' : PhaseClassSpec.IsTight N hN (fun j n k => xi D G V L j n (b k)) := by
    revert ht'
    simp only [hfloor]
    exact id
  have hrow : (fun j n => R j (H D G n)) = (fun j n k => xi D G V L j n (b k)) :=
    funext fun j => funext fun n => funext (he j n)
  refine ⟨(RetainedModule.split W D G hG).1, R, he, ?_⟩
  rw [hrow]
  exact ht''

open private prefixMass from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

private theorem prefixAverage_complex (N : ℕ+) {f : ℕ → ℂ}
    (hf : Integrable f (uniformPrefix N N.pos : Measure ℕ)) :
    prefixAverage N f = ∫ n, f n ∂(uniformPrefix N N.pos : Measure ℕ) := by
  apply Complex.ext
  · rw [← show (∫ n, (f n).re ∂(uniformPrefix N N.pos : Measure ℕ)) =
          (∫ n, f n ∂(uniformPrefix N N.pos : Measure ℕ)).re from integral_re hf,
      ← ArithmeticShiftLaws.prefixAverage_eq_integral]
    simp [CoreSpec.prefixAverage, div_eq_mul_inv, Complex.mul_re]
  · rw [← show (∫ n, (f n).im ∂(uniformPrefix N N.pos : Measure ℕ)) =
          (∫ n, f n ∂(uniformPrefix N N.pos : Measure ℕ)).im from integral_im hf,
      ← ArithmeticShiftLaws.prefixAverage_eq_integral]
    simp [CoreSpec.prefixAverage, div_eq_mul_inv, Complex.mul_im]

theorem eulerLimit : eulerLimitStatement.{u} := by
  intro A _ _ _ W D G hG V m r b act hact N hN L ht t μ hμ φ ε hε
  let T (j n : ℕ) := φ (((n : profiniteIntValue), min 1 ((n : ℝ) / (N j : ℕ))),
      fun k => rotatedObservation D G V L t j n (b k))
  have hA : HasEulerApproximation (fun j => (N j : ℕ)) T :=
    rotatedTests D G hG V b act hact _ ⟨fun j => (N j).pos, hN⟩ L ht t φ
  have heq (j : ℕ) : prefixAverage (N j) (T j) =
      ∫ x, φ x ∂(empirical b N L t j : Measure (Space × Coordinates m r)) := by
    let f (n : ℕ) : Space × Coordinates m r :=
      (((n : profiniteIntValue), (n : ℝ) / (N j : ℕ)),
        fun k => rotatedObservation D G V L t j n (b k))
    have hf : Measurable f := measurable_of_countable f
    have hT : Integrable (T j) (uniformPrefix (N j) (N j).pos : Measure ℕ) :=
      (MemLp.of_bound (measurable_of_countable (T j)).aestronglyMeasurable ‖φ‖
        (ae_of_all _ fun _ => φ.norm_coe_le_norm _)).integrable (q := 2) (by norm_num)
    rw [prefixAverage_complex (N j) hT]
    change _ = ∫ x, φ x ∂((uniformPrefix (N j) (N j).pos).map f : Measure _)
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hf.aemeasurable φ.continuous.aestronglyMeasurable]
    apply integral_congr_ae
    have hsupport : ∀ᵐ n ∂(uniformPrefix (N j) (N j).pos : Measure ℕ), n ≤ (N j : ℕ) := by
      rw [ae_iff, prefixMass]
      simp
    filter_upwards [hsupport] with n hn
    have hpos : 0 < ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
    have hbound : (n : ℝ) / (N j : ℕ) ≤ 1 :=
      (div_le_iff₀ hpos).mpr (by
        simpa only [one_mul] using (show (n : ℝ) ≤ (N j : ℕ) by exact_mod_cast hn))
    simp only [T, f, min_eq_right hbound]
  have hconv : Tendsto (fun j => prefixAverage (N j) (T j)) atTop
      (𝓝 (∫ x, φ x ∂(μ : Measure (Space × Coordinates m r)))) := by
    simpa only [heq] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ φ
  obtain ⟨M, δ, w, c, v, hδ, hδ', hw, hc, hv, _, herr⟩ := hA (ε / 2) (by positivity)
  refine ⟨M, δ, w, c, v, hδ, hδ', hw, hc, hv, ?_⟩
  have hclose := (Metric.tendsto_nhds.mp hconv) (ε / 2) (by positivity)
  filter_upwards [herr, hclose] with j hj hj'
  rw [dist_comm, dist_eq_norm] at hj'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

private theorem baseMeasure_eq : (residuePositionLawValue : Measure Space) = baseMeasure := by
  change haarValue.prod positionMeasureValue =
    (haarValue.prod volume).restrict (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact congrArg (haarValue.prod) ArithmeticShiftLaws.positionMeasureOpen

theorem oneSiteOrbit : oneSiteOrbitStatement.{u} := by
  intro A _ _ _ V hV Q hQ W hW D G hG hGval m r b act hact N L t χ μ hN hχ hμ η
  obtain ⟨hη, hex, hH, hOne, M₀, tower, hcoord, hfixed⟩ :=
    LawOrbit.oneSiteFixedLaw V hV Q hQ W hW D G hG hGval b act hact N L t χ μ hN hχ hμ
  refine ⟨hη.trans baseMeasure_eq, hex, ?_, hH, hOne, M₀, tower, hcoord, ?_⟩
  · intro ρ ρ' _ _ hρ hρ'
    filter_upwards [eq_condKernel_of_measure_eq_compProd ρ hρ.symm,
      eq_condKernel_of_measure_eq_compProd ρ' hρ'.symm] with x hx hy
    exact hx.trans hy.symm
  · letI := M₀
    letI := tower
    intro ρ _ hρ
    letI : FiniteDimensional ℂ (B D G) := finiteDimensional_retained D G
    exact canonicalRepresentative _ ρ (hfixed ρ hρ)

open private probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem scalarDiracSupport (c : ℂ) : (Measure.dirac c).support = {c} := by
  ext x
  rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have ho : IsOpen ({c}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hx : x ∈ ({c}ᶜ : Set ℂ) := hne
    simpa [Measure.dirac_apply' _ ho.measurableSet] using h _ (ho.mem_nhds hx)
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem primeSeriesNonidentification : primeSeriesNonidentificationStatement := by
  classical
  unfold primeSeriesNonidentificationStatement
  intro V L row A S D K A'
  let : CommRing D := commutativeImage S
  let : MeasurableSpace Dˣ := borel Dˣ
  let : IsProbabilityMeasure baseMeasure := baseProbability
  have hact (a : ℂ) (x : S) : ((actionHom S a x : S) : ℂ) = a * (x : ℂ) := rfl
  have hinj : Function.Injective (actionHom S) := by
    intro a b hab
    let x : S := ⟨1, Submodule.mem_top⟩
    have hx := congrArg (fun f : S →L[ℂ] S => (f x : ℂ)) hab
    simpa [hact, x] using hx
  let : Nontrivial D := (AlgEquiv.ofInjective (actionHom S) hinj).injective.nontrivial
  let : IsModuleTopology ℂ D :=
    (isModuleTopologyOfFiniteDimensional : IsModuleTopology ℂ ↥D.toSubmodule)
  have hK : IsCompact (K : Set Dˣ) := by
    change IsCompact ((⊥ : Subgroup Dˣ) : Set Dˣ)
    simpa only [Subgroup.coe_bot] using (isCompact_singleton (x := (1 : Dˣ)))
  have hdim : 0 < Module.finrank ℂ D := Module.finrank_pos
  obtain ⟨a, b, e, rep, hrep, hsection⟩ :=
    OrbitCoordinates.quotientCoordinates D hdim K hK
  refine ⟨⟨rfl, fun _ _ _ _ _ => by simp [V]⟩,
    fun _ _ => rfl, ⟨AlgEquiv.ofInjective (actionHom S) hinj⟩, hK, a, b, e, rep, hrep, hsection, ?_⟩
  intro γ ψ P
  have hinc (p : Nat.Primes) (k : ℕ) :
      primeIncrement e A' γ ψ p k = 0 := by
    simp [primeIncrement, A', mapLabels, A, γ, ψ, unitClass]
  have hlift : principalLift (0 : GStar a b) = 0 := by
    refine Prod.ext rfl (funext fun i => ?_)
    change Complex.arg (↑(AddCircle.homeomorphCircle' (0 : AddCircle (2 * Real.pi))) : ℂ) = 0
    change Complex.arg (↑(Real.Angle.toCircle 0) : ℂ) = 0
    rw [Real.Angle.toCircle_zero]
    exact Complex.arg_one
  have hreduce : reduce (0 : (Fin a → ℝ) × (Fin b → ℝ)) = (0 : GStar a b) := by
    exact Prod.ext rfl (funext fun _ => AddCircle.coe_zero (2 * Real.pi))
  have hsum (y : ℕ) (z : profiniteIntValue) :
      compensatedSum e A' γ ψ y z = 0 := by
    unfold compensatedSum
    apply Finset.sum_eq_zero
    intro p _
    let p' : Nat.Primes := p
    change primeIncrement e A' γ ψ p' (valuationValue p' z) - compensator e A' γ ψ p' = 0
    rw [hinc, compensator, hinc, hlift]
    simp only [smul_zero, hreduce, sub_zero]
  have hrep₀ : rep 0 = 1 := by
    have h := hsection 0
    change (e (QuotientGroup.mk (rep 0))).toAdd = 0 at h
    have heq : e (QuotientGroup.mk (rep 0)) = 1 := Multiplicative.toAdd.injective h
    rw [← e.map_one] at heq
    exact Subgroup.mem_bot.mp ((QuotientGroup.eq_one_iff _).mp (e.injective heq))
  refine ⟨continuous_const, ⟨1, ⟨by decide⟩, 1, rfl⟩, measurable_const,
    hinc, ?_, hsum, ?_, ?_, ?_⟩
  · simp [energy, energyTerm, hinc, size, hlift]
  · intro ε hε
    simp [hsum, P, hε.not_ge]
  · intro x
    simp [CompensatedSeriesSpec.translate, γ, ψ, P, hrep₀]
  let μ (c : ℂ) := residuePositionLawValue.map (fun x : Space => (x, c))
  have hweak (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
      (c : ℂ) (hc : ∀ j, L (N j) 1 = c) :
      Tendsto (fun j => row (N j)) atTop (𝓝 (μ c)) := by
    let F : Space → Space × ℂ := fun x => (x, c)
    have hF : Continuous F := continuous_id.prodMk continuous_const
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ResidueLimits.residuePosition N hN) hF
    have hrow (j : ℕ) : row (N j) = ((uniformPrefix (N j) (N j).pos).map
        (fun n : ℕ => ((n : profiniteIntValue), (n : ℝ) / (N j : ℕ)))).map F := by
      rw [probability_map_comp _ (measurable_of_countable _) hF.measurable]
      simp only [row, V, hc, F]
      rfl
    simpa only [hrow] using h
  refine ⟨μ 1, μ 2, ?_, ?_, ?_, fun h => (by norm_num : (1 : ℂ) ≠ 2)
    (congrArg Subtype.val (injective_dirac h))⟩
  · apply hweak
    · exact tendsto_atTop_mono (fun j => by change j ≤ 2 * (j + 1); omega) tendsto_id
    · intro j
      have hj : (2 * (j + 1)) % 2 = 0 := by omega
      simp [L, hj]
  · apply hweak
    · exact tendsto_atTop_mono (fun j => by change j ≤ 2 * j + 1; omega) tendsto_id
    · intro j
      simp [L]
  intro c law hlaw ρ point ν
  have hcn : c ≠ 0 := by rcases hlaw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hμ : law = μ c := by rcases hlaw with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h
  have hjoint : (law : Measure (Space × ℂ)) = baseMeasure ⊗ₘ ρ := by
    rw [hμ]
    change (residuePositionLawValue.map (fun x : Space => (x, c)) : Measure _) =
      baseMeasure ⊗ₘ Kernel.const Space (Measure.dirac c)
    rw [ProbabilityMeasure.toMeasure_map, baseMeasure_eq, Measure.compProd_const, Measure.prod_dirac]
  refine ⟨hjoint, ?_, ?_, ?_⟩
  · intro x
    change Submodule.span ℂ (Measure.dirac c).support = S
    rw [scalarDiracSupport]
    apply top_unique
    intro z _
    exact Submodule.mem_span_singleton.mpr ⟨z / c, div_mul_cancel₀ z hcn⟩
  · intro h
    change h ∈ (⊥ : Subgroup Dˣ) ↔ _
    rw [Subgroup.mem_bot]
    constructor
    · rintro rfl
      exact LawOrbitClosure.translate_one D ν
    · intro hν
      have hm := congrArg ProbabilityMeasure.toMeasure hν
      change (ν.map (↑(h : D) : S → S) : Measure S) = Measure.dirac point at hm
      rw [ProbabilityMeasure.toMeasure_map] at hm
      change Measure.map ((h : D).val : S → S) (Measure.dirac point) = Measure.dirac point at hm
      rw [Measure.map_dirac' (h : D).val.continuous.measurable] at hm
      have hpoint := injective_dirac hm
      obtain ⟨d, hd⟩ := (actionHom S).rangeRestrict_surjective (h : D)
      have heq : (actionHom S d point : S) = point := by
        exact (congrArg (fun v : D => v.val point) hd).trans hpoint
      have hd1 : d = 1 := by
        apply mul_right_cancel₀ hcn
        simpa [point, hact] using congrArg Subtype.val heq
      apply Units.ext
      rw [← hd, hd1, map_one, Units.val_one]
  · let pull (z : ℂ) : S := ⟨z, Submodule.mem_top⟩
    have hpull : Measurable pull := measurable_id.subtype_mk
    have hg (x : Space) : rep (CompensatedSeriesSpec.translate γ ψ P x) = 1 := by
      simp [CompensatedSeriesSpec.translate, γ, ψ, P, hrep₀]
    simp only [hg, inv_one, Units.val_one, OneMemClass.coe_one, one_apply_eq_self, hjoint]
    change Measure.map (pull ∘ Prod.snd) (baseMeasure ⊗ₘ Kernel.const Space (Measure.dirac c)) = _
    rw [Measure.compProd_const, Measure.prod_dirac]
    have hpair : Measurable (fun x : Space => (x, c)) := measurable_id.prodMk measurable_const
    rw [Measure.map_map (hpull.comp measurable_snd) hpair]
    change Measure.map (fun _ : Space => point) baseMeasure = Measure.dirac point
    simp

end
end ArithmeticShiftLaws.OrbitData
