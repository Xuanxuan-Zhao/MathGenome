import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.FiniteIntegral
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_03
import MathGenome.Internal.MultivariableAnalysis.D04.C08.ProperDerivative
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace FourVolumeAnalysis.AN02.FiniteIntegral
open D04 JordanRegions ProperDerivative Module
open MeasureTheory hiding Integrable volume integral

abbrev CoordIntegrable := @Specs.FourVolumeAnalysis.AN02.FiniteIntegral.CoordIntegrableValue
abbrev coordIntegral := @Specs.FourVolumeAnalysis.AN02.FiniteIntegral.coordIntegralValue

variable {n : ℕ} {J : Set (E n)} {ι : Type} [Fintype ι]
open DiscontinuityCriterion

/-- Continuous scalar combinations of finitely many integrable coordinates. -/
private lemma combine (hJ : Jordan J) (g : J → ι → ℝ)
    (hg : ∀ i, RegionIntegrable (fun x => g x i))
    (p : (ι → ℝ) → ℝ) (hp : Continuous p) :
    RegionIntegrable (fun x => p (g x)) := by
  classical
  rcases n with _ | n
  · exact region_integrable_zero_dim _ _
  have hn : 0 < n+1 := Nat.succ_pos _
  choose M hM using fun i => (hg i).1
  have hk : IsCompact (Set.univ.pi (fun i => Metric.closedBall (0 : ℝ) (M i))) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hp.continuousOn
  let Q := enclosingBox J
  have hQ : Encloses J Q := enclosingBox_encloses (jordan_bounded hJ)
  let N := fun i => discontinuitySet (zeroExtension (fun x => g x i)) Q
  have hz : ∀ i, NullCovers.Null (N i) := by
    intro i
    have hi := (region_integrable_iff_box _ hQ).mp (hg i)
    exact (integrable_iff_null_discontinuitySet hn _ Q hi.1).mp hi
  apply Integration.regionOfContinuousOffNull hn hJ _
    ⟨C, fun x => hC (g x) (fun i _ => by simpa [Metric.mem_closedBall] using hM i x)⟩
    (NullCovers.null_iUnion_countable N hz)
  intro x hx
  apply hp.continuousAt.comp (f := g)
  apply continuousAt_pi.mpr
  intro i
  apply (region_continuity_iff _ x).mp
  have hc : ContinuousWithinAt (zeroExtension (fun y => g y i)) (Darboux.carrier Q) x :=
    by_contra fun h => hx (Set.mem_iUnion.mpr ⟨i, encloses_subset hQ x.property, h⟩)
  exact hc.mono (encloses_subset hQ)


theorem bridge {n : ℕ} {J : Set (E n)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (f : J → V) :
  Jordan J → CoordIntegrable b f →
  MeasureTheory.Integrable (zeroExtension f) MeasureTheory.volume ∧
  coordIntegral b f = ∫ x, zeroExtension f x := by
  intro _ hf
  let : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let g := fun i x => b.repr (f x) i
  let u := fun i (x : E n) => zeroExtension (g i) x • b i
  have hu : ∀ i ∈ Finset.univ, MeasureTheory.Integrable (u i) MeasureTheory.volume :=
    fun i _ => (Integration.regionLebesgue (g i) (hf i)).2.1.smul_const _
  have he : zeroExtension f = fun x => ∑ i, u i x := by
    funext x
    by_cases hx : x ∈ J
    · change zeroExtension f (⟨x,hx⟩ : J) = ∑ i, zeroExtension (g i) (⟨x,hx⟩ : J) • b i
      simp [zeroExtension, Specs.D04.C06.JordanRegions.Model.zeroExtension, hx, g, b.sum_repr]
    · simp [u, zeroExtension_of_not_mem _ hx]
  rw [he]
  refine ⟨integrable_finsetSum _ hu, ?_⟩
  rw [integral_finsetSum _ hu]
  apply Finset.sum_congr rfl
  intro i _
  change regionIntegral (g i) • b i = ∫ x, zeroExtension (g i) x • b i
  rw [integral_smul_const]
  exact congrArg (fun t : ℝ => t • b i) (Integration.regionLebesgue (g i) (hf i)).2.2

theorem linear {n : ℕ} {J : Set (E n)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V)
    {κ : Type} [Fintype κ]
    (c : Basis κ ℝ W) (f : J → V) (L : V →ₗ[ℝ] W) :
  Jordan J → CoordIntegrable b f →
  CoordIntegrable c (fun x => L (f x)) ∧ coordIntegral c (fun x => L (f x)) = L (coordIntegral b f) := by
  intro hJ hf
  let : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let : FiniteDimensional ℝ W := Module.Finite.of_basis c
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hi : CoordIntegrable c (fun x => L (f x)) := by
    intro i
    let T := (c.coord i).comp (L.comp b.equivFun.symm.toLinearMap)
    have h := combine hJ (fun x => b.equivFun (f x)) hf T T.continuous_of_finiteDimensional
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    exact h
  refine ⟨hi, ?_⟩
  rw [(bridge c _ hJ hi).2, (bridge b f hJ hf).2]
  have he : zeroExtension (fun x => L (f x)) = fun x => L (zeroExtension f x) := by
    funext x
    by_cases hx : x ∈ J
    · exact (zeroExtension_apply _ (⟨x,hx⟩ : J)).trans
        (congrArg L (zeroExtension_apply f ⟨x,hx⟩)).symm
    · simp [zeroExtension_of_not_mem _ hx]
  rw [he]
  exact L.toContinuousLinearMap.integral_comp_comm (bridge b f hJ hf).1

theorem changeBasis {n : ℕ} {J : Set (E n)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V)
    {κ : Type} [Fintype κ]
    (c : Basis κ ℝ V) (f : J → V) :
  Jordan J → CoordIntegrable b f →
  CoordIntegrable c f ∧ coordIntegral c f = coordIntegral b f := by
  exact linear b c f LinearMap.id

theorem normBound {n : ℕ} {J : Set (E n)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (f : J → V) :
  Jordan J → CoordIntegrable b f →
  RegionIntegrable (fun x => ‖f x‖) ∧ ‖coordIntegral b f‖ ≤ regionIntegral (fun x => ‖f x‖) := by
  intro hJ hf
  let : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have hi : RegionIntegrable (fun x => ‖f x‖) := by
    have h := combine hJ (fun x => b.equivFun (f x)) hf (fun z => ‖b.equivFun.symm z‖)
      b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.norm
    simp only [LinearEquiv.symm_apply_apply] at h
    exact h
  refine ⟨hi, ?_⟩
  rw [(bridge b f hJ hf).2]
  apply (norm_integral_le_integral_norm _).trans_eq
  refine Eq.trans ?_ (Integration.regionLebesgue _ hi).2.2.symm
  apply congrArg (fun g : E n → ℝ => ∫ x, g x)
  funext x
  by_cases hx : x ∈ J <;>
    simp [Integration.zeroExtension, zeroExtension, Specs.D04.C06.JordanRegions.Model.zeroExtension, hx]

theorem empty {n : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (f : (∅ : Set (E n)) → V) :
  CoordIntegrable b f ∧ coordIntegral b f = 0 := by
  refine ⟨fun i => (empty_region _).1, ?_⟩
  apply Finset.sum_eq_zero
  intro i _
  change regionIntegral (fun x => b.repr (f x) i) • b i = 0
  rw [(empty_region _).2, zero_smul]

theorem vector {n : ℕ} {J : Set (E n)} {k : ℕ} (f : J → E k) :
  Jordan J → (CoordIntegrable (standardBasis k) f ↔ VectorRegionIntegrable f) ∧
  coordIntegral (standardBasis k) f = vectorRegionIntegral f := by
  intro hJ
  have he (v : E k) (i : Fin k) : (standardBasis k).repr v i = v i := by
    simp [standardBasis, EuclideanSpace.basisFun_repr]
  constructor
  · change (∀ i, RegionIntegrable (fun x => (standardBasis k).repr (f x) i)) ↔ _
    simp only [he]
    exact ⟨fun h => ⟨jordan_bounded hJ, h⟩, fun h => h.2⟩
  · change (∑ i, regionIntegral (fun x => (standardBasis k).repr (f x) i) • standardBasis k i) = _
    simpa only [he, vector_coordinate] using (standardBasis k).sum_repr (vectorRegionIntegral f)

theorem operator {n : ℕ} {J : Set (E n)} {m k : ℕ}
    {ι : Type} [Fintype ι]
    (b : Basis ι ℝ (E m →L[ℝ] E k)) (A : J → E m →L[ℝ] E k) :
  Jordan J → (CoordIntegrable b A ↔ OperatorRegionIntegrable A) ∧
  (OperatorRegionIntegrable A ↔ ∀ v, VectorRegionIntegrable (fun x => A x v)) ∧
  (OperatorRegionIntegrable A → coordIntegral b A = operatorRegionIntegral A) := by
  intro hJ
  let ev := fun v : E m => (ContinuousLinearMap.apply ℝ (E k) v).toLinearMap
  have he (v : E m) := linear b (standardBasis k) A (ev v) hJ
  have hd : OperatorRegionIntegrable A ↔ ∀ v, VectorRegionIntegrable (fun x => A x v) :=
    ⟨fun h v => (integral_apply A h v).1, fun h => ⟨jordan_bounded hJ, fun j => h _⟩⟩
  have back (ha : OperatorRegionIntegrable A) : CoordIntegrable b A := by
    let T : (E m →L[ℝ] E k) →ₗ[ℝ] (Fin m × Fin k → ℝ) :=
      { toFun := fun L ij => L (standardBasis m ij.1) ij.2
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective T := by
      intro L R h
      apply ContinuousLinearMap.coe_injective
      apply (standardBasis m).ext
      intro i
      ext j
      exact congrFun h (i,j)
    obtain ⟨U,hU⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    intro i
    let p := (b.coord i).comp U
    have hc := combine hJ (fun x => T (A x)) (fun ij => (ha.2 ij.1).2 ij.2)
      p p.continuous_of_finiteDimensional
    have hu (L) : U (T L) = L := LinearMap.congr_fun hU L
    simp only [p, LinearMap.comp_apply, hu] at hc
    exact hc
  refine ⟨⟨fun h => hd.mpr (fun v => (vector _ hJ).1.mp (he v h).1), back⟩, hd, ?_⟩
  intro ha
  apply ContinuousLinearMap.ext
  intro v
  exact (he v (back ha)).2.symm.trans (((vector (fun x => A x v) hJ).2).trans
    (integral_apply A ha v).2.symm)

theorem multiFinite {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (r : ℕ) :
  FiniteDimensional ℝ (V [×r]→L[ℝ] W) := by
  let b := Module.finBasis ℝ V
  let T : (V [×r]→L[ℝ] W) →ₗ[ℝ] ((Fin r → Fin (finrank ℝ V)) → W) :=
    { toFun := fun L j => L (fun i => b (j i))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective T
  intro L R h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  exact Basis.ext_multilinear (fun _ => b) (fun j => congrFun h j)

theorem multiEval {n : ℕ} {J : Set (E n)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ}
    {ι : Type} [Fintype ι]
    (b : Basis ι ℝ (V [×r]→L[ℝ] W))
    {κ : Type} [Fintype κ]
    (c : Basis κ ℝ W) (f : J → (V [×r]→L[ℝ] W)) (v : Fin r → V) :
  Jordan J → CoordIntegrable b f →
  CoordIntegrable c (fun x => f x v) ∧ coordIntegral c (fun x => f x v) = coordIntegral b f v := by
  let T : (V [×r]→L[ℝ] W) →ₗ[ℝ] W :=
    { toFun := fun L => L v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact linear b c f T

end FourVolumeAnalysis.AN02.FiniteIntegral
