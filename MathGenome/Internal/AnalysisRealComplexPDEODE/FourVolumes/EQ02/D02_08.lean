import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LinearACGlobal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_08

noncomputable section
open Set MeasureTheory D13Unified Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace FourVolumes.EQ02.D02_08
variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
variable {I : Set ℝ} {A X Y : ℝ → Matrix (Fin n) (Fin n) 𝕂} {s t : ℝ}
  (hi : SolutionInterval I) (ha : LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I)

theorem globalIVP : Spec.globalIVP := LinearACGlobal.globalIVP

private def mat : (Fin n → Fin n → 𝕂) →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def act : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] (Fin n → 𝕂) →L[ℝ] (Fin n → 𝕂) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => ((Matrix.mulVecBilin ℝ ℝ) B).toContinuousLinearMap
    map_add' := by intro B C; ext v i; exact congrFun (Matrix.add_mulVec B C v) i
    map_smul' := by intro r B; ext v i; exact congrFun (Matrix.smul_mulVec r B v) i }

private def evaluate (v : Fin n → 𝕂) : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] (Fin n → 𝕂) :=
  ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap

private theorem diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] F)
    {x : ℝ → E} {y : ℝ → F} {dx : E} {dy : F}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun r => B (x r) (y r)) (B dx (y t) + B (x t) dy) t :=
  (B.hasFDerivAt.comp_hasDerivAt t hx).clm_apply hy

theorem normalized : Spec.normalized := by
  intro 𝕂 _ n I A hi ha s hs
  have h := ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) 𝕂)).comp mat).locallyIntegrableOn_comp ha
  obtain ⟨X,hX,uniq⟩ := LinearACGlobal.operatorIVP hi h
    (b := fun _ => 0) (locallyIntegrableOn_const _) s hs 1
  simp only [add_zero] at hX uniq
  have ex : ∃ Y, MatrixSolution I A Y ∧ Y s = 1 :=
    ⟨X, ⟨hX.1.2.2.1,hX.1.2.2.2⟩,hX.2.2⟩
  have hu : MatrixSolution I A (fun t => U I A t s) ∧ U I A s s = 1 :=
    Classical.epsilon_spec ex
  refine ⟨hu.1,hu.2,fun Y hy ey => ?_⟩
  exact (uniq Y ⟨⟨hi,fun _ _ => trivial,hy.1,hy.2⟩,hs,ey⟩).trans
    (uniq _ ⟨⟨hi,fun _ _ => trivial,hu.1.1,hu.1.2⟩,hs,hu.2⟩).symm

private def Sol (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (x : ℝ → (Fin n → 𝕂)) :=
  ACSolution univ (fun t v => A t *ᵥ v) I x

include hi in
private theorem col (hx : MatrixSolution I A X) (v : (Fin n → 𝕂)) :
    Sol I A (fun t => X t *ᵥ v) := by
  unfold Sol ACSolution
  refine ⟨hi, fun _ _ => trivial, fun a b sub => ?_, ?_⟩
  · have z := ACRules.lipschitzComp (hx.1 a b sub) (evaluate v).lipschitzWith.lipschitzOnWith
    exact z
  · filter_upwards [hx.2] with t ht
    rw [Matrix.mulVec_mulVec]
    have z := (evaluate v).hasFDerivAt.comp_hasDerivAt t ht
    exact z

include hi ha in
private theorem propagate {x : ℝ → (Fin n → 𝕂)} (hx : Sol I A x) (hs : s ∈ I) (ht : t ∈ I) :
    x t = U I A t s *ᵥ x s := by
  obtain ⟨h,e,_⟩ := normalized (A := A) hi ha s hs
  obtain ⟨z,_,uniq⟩ := globalIVP (A := A) (b := fun _ => 0) hi ha (locallyIntegrableOn_const _) s hs (x s)
  simp only [add_zero] at uniq
  exact (uniq x ⟨hx,hs,rfl⟩ ht).trans
    (uniq _ ⟨col hi h (x s),hs,by simp [e]⟩ ht).symm

include hi ha in
private theorem matrixProp (hx : MatrixSolution I A X) (hs : s ∈ I) (ht : t ∈ I) :
    X t = U I A t s * X s := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec]
  exact propagate hi ha (col hi hx v) hs ht

include hi ha in
private theorem unitU (hs : s ∈ I) (ht : t ∈ I) : IsUnit (U I A t s) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w e
  have h := (normalized (A := A) hi ha s hs).1
  have z := (propagate hi ha (col hi h v) ht hs).trans
    ((congrArg (U I A s t *ᵥ ·) e).trans (propagate hi ha (col hi h w) ht hs).symm)
  simpa [(normalized (A := A) hi ha s hs).2.1] using z

include hi ha in
private theorem basisIff (hs : s ∈ I) : Fundamental I A X ↔
    IsUnit (X s) ∧ ∀ t ∈ I, X t = U I A t s * X s := by
  constructor
  · intro h
    have formula : ∀ t ∈ I, X t = U I A t s * X s := by
      intro t ht
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      have mem : synthesis I X v ∈ solutions I A := h.2 ▸ (show synthesis I X v ∈
        Set.range (synthesis I X) from ⟨v,rfl⟩)
      obtain ⟨x,hx,e⟩ := mem
      rw [← Matrix.mulVec_mulVec]
      exact (e ⟨t,ht⟩).symm.trans ((propagate hi ha hx hs ht).trans
        (congrArg (U I A t s *ᵥ ·) (e ⟨s,hs⟩)))
    refine ⟨Matrix.mulVec_injective_iff_isUnit.mp ?_,formula⟩
    intro v w e
    apply h.1
    funext t
    change X t *ᵥ v = X t *ᵥ w
    rw [formula t t.property, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro ⟨unit,formula⟩
    refine ⟨fun v w e => Matrix.mulVec_injective_iff_isUnit.mpr unit
      (congrFun e ⟨s,hs⟩),Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨_,col hi (normalized (A := A) hi ha s hs).1 (X s *ᵥ v),fun t => ?_⟩
      change U I A t s *ᵥ (X s *ᵥ v) = X t *ᵥ v
      rw [formula t t.property, Matrix.mulVec_mulVec]
    · rintro y ⟨x,hx,e⟩
      obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (x s)
      refine ⟨v,funext fun t => ?_⟩
      change X t *ᵥ v = y t
      rw [formula t t.property, ← Matrix.mulVec_mulVec, hv, ← propagate hi ha hx hs t.property, e t]

theorem criterion : Spec.criterion := by
  rintro 𝕂 _ n I A hi ha X hx ⟨s,hs,u⟩
  exact (basisIff hi ha hs).mpr ⟨u,fun _ ht => matrixProp hi ha hx hs ht⟩

theorem transport : Spec.transport := by
  intro 𝕂 _ n I A hi ha s hs
  obtain ⟨h,e,_⟩ := normalized (A := A) hi ha s hs
  refine ⟨criterion (A := A) hi ha _ h ⟨s,hs,by rw [e]; exact isUnit_one⟩,fun t ht =>
    ⟨unitU hi ha hs ht,Matrix.inv_eq_left_inv ?_,fun r hr => (matrixProp hi ha h hr ht).symm⟩⟩
  exact (matrixProp hi ha h ht hs).symm.trans e

theorem basisChange : Spec.basisChange := by
  intro 𝕂 _ n I A hi ha X hx
  have aux : ∀ s ∈ I, IsUnit (X s) ∧ ∀ t ∈ I, U I A t s = X t * (X s)⁻¹ := by
    intro s hs
    obtain ⟨u,h⟩ := (basisIff hi ha hs).mp hx
    refine ⟨u,fun t ht => ?_⟩
    rw [h t ht, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u),
      mul_one]
  refine ⟨aux,fun Y => ?_⟩
  obtain ⟨s,hs⟩ := hi.2.nonempty
  rw [basisIff hi ha hs]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨(X s)⁻¹ * Y s,(Matrix.isUnit_nonsing_inv_iff.mpr (aux s hs).1).mul u,?_⟩
    intro t ht
    rw [h t ht,(aux s hs).2 t ht,mul_assoc]
  · rintro ⟨C,u,e⟩
    refine ⟨(e hs).symm ▸ ((aux s hs).1.mul u),fun t ht => ?_⟩
    exact (e ht).trans (by
      rw [e hs, ← mul_assoc, ← ((basisIff hi ha hs).mp hx).2 t ht])

theorem inverseAC : Spec.inverseAC := by
  intro 𝕂 _ n I A hi ha X hx ex a b sub
  have h := (basisChange (A := A) hi ha X (criterion (A := A) hi ha X hx ex)).1
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  apply ACRules.smoothComp (g := Ring.inverse) (hx.1 a b sub)
  intro t ht
  exact contDiffAt_ringInverse ℝ (h t (sub ht)).1.unit

theorem classical : Spec.classical := by
  intro 𝕂 _ n I A hn hc s hs t ht
  let L : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] (Fin n → Fin n → 𝕂) :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have ha := (L.continuous.comp_continuousOn hc).locallyIntegrableOn
    (μ := volume) I.ordConnected.measurableSet
  obtain ⟨h,e,_⟩ := normalized (A := A) ⟨I.ordConnected,hn⟩ ha s hs
  have c := ACPrimitive.continuous_of_local_ac I.ordConnected h.1
  have d := (ACVector.classical_of_ac I.ordConnected h.1 h.2 (hc.mul c)).2
  obtain ⟨_,_,_,_,_,uniq⟩ := Ch07.EvolutionMatrix.evolution 𝕂 n I A s hs hc
  exact uniq _ c e d ht

set_option maxHeartbeats 300000 in
theorem variation : Spec.variation := by
  intro 𝕂 _ n I A hi ha b _ s hs ξ x hx X hX e t ht
  have ex : ∃ r ∈ I, IsUnit (X r) := ⟨s,hs,by rw [e]; exact isUnit_one⟩
  have inv := inverseAC (A := A) hi ha X hX ex
  have unit := (basisChange (A := A) hi ha X (criterion (A := A) hi ha X hX ex)).1
  let y := fun r => (X r)⁻¹ *ᵥ x r
  have idy : ∀ r ∈ I, X r *ᵥ y r = x r := by
    intro r hr
    unfold y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (unit r hr).1),Matrix.one_mulVec]
  have sub := hi.1.uIcc_subset hs ht
  have ac : AbsolutelyContinuousOnInterval y s t := by
    exact ACRules.bilinearAC (act (n := n) (𝕂 := 𝕂)) (inv s t sub) (hx.1.2.2.1 s t sub)
  obtain ⟨v,hv,p⟩ := ACVector.ac_recovery ac
  have ae : ∀ᵐ r ∂volume.restrict (uIcc s t), r ∈ Ioo (min s t) (max s t) := by
    rw [uIcc, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have eq : v =ᵐ[volume.restrict (uIcc s t)] (fun r => (X r)⁻¹ *ᵥ b r) := by
    filter_upwards [ae,hv,ae_restrict_of_ae_restrict_of_subset sub hX.2,
      ae_restrict_of_ae_restrict_of_subset sub hx.1.2.2.2] with r hr dv dX dx
    have hI : I ∈ 𝓝 r := mem_of_superset (isOpen_Ioo.mem_nhds hr) (Ioo_subset_Icc_self.trans sub)
    have ri := mem_of_mem_nhds hI
    have dy : HasDerivAt x ((A r * X r) *ᵥ y r + X r *ᵥ v r) r := by
      have d : HasDerivAt (fun u => X u *ᵥ y u) ((A r * X r) *ᵥ y r + X r *ᵥ v r) r :=
        diff (act (n := n) (𝕂 := 𝕂)) dX dv
      exact d.congr_of_eventuallyEq (by filter_upwards [hI] with u hu using (idy u hu).symm)
    have a := dy.unique dx
    rw [← Matrix.mulVec_mulVec,idy r ri] at a
    apply Matrix.mulVec_injective_iff_isUnit.mpr (unit r ri).1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (unit r ri).1),Matrix.one_mulVec]
    exact add_left_cancel a
  obtain ⟨i,h⟩ := ACVector.primitive_change_velocity ordConnected_uIcc p eq
    s left_mem_uIcc t right_mem_uIcc
  have ys : y s = ξ := by simp [y,e,hx.2.2]
  rw [ys] at h
  exact ⟨i,by rw [← h, idy t ht]⟩

end FourVolumes.EQ02.D02_08
