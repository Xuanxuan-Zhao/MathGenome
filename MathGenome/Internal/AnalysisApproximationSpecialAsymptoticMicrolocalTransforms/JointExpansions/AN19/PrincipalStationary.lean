import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SymbolStationary
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalQuadratic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PrincipalStationary

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseConversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalSlice
noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion
variable {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
variable {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N}
private theorem stationaryDerivative (hφ : IsPhase Ω φ) {p : Base i k} {u : E k × E N}
    (hu : slicePoint p.1 u ∈ Ω) :
    fderiv ℝ (slicePhase φ p) u =
      (fderiv ℝ φ (slicePoint p.1 u)).comp direction -
        (InnerProductSpace.toDual ℝ (E k) p.2).comp (ContinuousLinearMap.fst ℝ (E k) (E N)) := by
  have hd := ((hφ.2.1.contDiffAt (hφ.1.1.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hv : HasFDerivAt (slicePoint p.1) direction u :=
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 u).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have he := (hd.comp u hv).sub
    ((InnerProductSpace.toDual ℝ (E k) p.2).hasFDerivAt.comp u hasFDerivAt_fst)
  refine HasFDerivAt.fderiv (he.congr_of_eventuallyEq ?_)
  filter_upwards with v
  simp [slicePhase,real_inner_comm]

def sliceAxis : Idx k N → E k × E N
  | .inl j => (EuclideanSpace.single j 1,0)
  | .inr j => (0,EuclideanSpace.single j 1)

theorem sliceHessian (hφ : IsPhase Ω φ) {p : Base i k} {u : E k × E N}
    (hu : slicePoint p.1 u ∈ Ω) (j l : Idx k N) :
    AN15.hess (slicePhase φ p) u (sliceAxis l) (sliceAxis j) =
      H φ (slicePoint p.1 u) j l := by
  let D := direction (i := i) (k := k) (N := N)
  let L : (Space i k N →L[ℝ] ℝ) →L[ℝ] ((E k × E N) →L[ℝ] ℝ) := D.precomp ℝ
  let B := (InnerProductSpace.toDual ℝ (E k) p.2).comp (ContinuousLinearMap.fst ℝ (E k) (E N))
  have hv : HasFDerivAt (slicePoint p.1) D u :=
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 u).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hd := (((hφ.2.1.contDiffAt (hφ.1.1.mem_nhds hu)).fderiv_right
    (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (L.hasFDerivAt.comp u (hd.comp u hv)).sub_const B
  have eq : fderiv ℝ (slicePhase φ p) =ᶠ[𝓝 u]
      fun z => L (fderiv ℝ φ (slicePoint p.1 z)) - B := by
    filter_upwards [hv.continuousAt.eventually (hφ.1.1.mem_nhds hu)] with z hz
    exact stationaryDerivative (p := p) hφ hz
  have ha (r : Idx k N) : D (sliceAxis r) = axis r := by cases r <;> rfl
  unfold AN15.hess
  rw [(he.congr_of_eventuallyEq eq).fderiv]
  change AN15.hess φ _ (D (sliceAxis l)) (D (sliceAxis j)) = _
  rw [ha,ha]
  rfl

theorem Chart.regular (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    (conv : Conversion.Expected.conversion) {p} (hp : p ∈ W) :
    let u := ((Q p).1.2,(Q p).2)
    let A : Matrix (Idx k N) (Idx k N) ℝ := fun j l =>
      AN15.hess (slicePhase φ p) u (sliceAxis l) (sliceAxis j)
    fderiv ℝ (slicePhase φ p) u = 0 ∧ A = H φ (Q p) ∧ A.det ≠ 0 := by
  intro u A
  have hq := hc.2.2.1 _ hp
  have he : slicePoint p.1 u = Q p := by
    unfold slicePoint u
    rw [← hq.2.1]
  have hu : slicePoint p.1 u ∈ Ω := he.symm ▸ hq.1.1
  have e : A = H φ (Q p) := by
    ext j l
    exact (sliceHessian (p := p) hφ.1 hu j l).trans (by rw [he])
  refine ⟨(st hc hφ hu).mpr ⟨hp,he.symm⟩,e,?_⟩
  rw [e, ← (conv hφ _ hq.1).1]
  exact hq.2.2.2.1

theorem stationaryConstant (d k N : ℕ) :
    phaseFactor d N * (↑((2 * π : ℝ) ^ (((N : ℝ) + k) / 2)) : ℂ) =
      ↑((2 * π : ℝ) ^ k) * phaseFactor d k := by
  unfold phaseFactor
  have hp : 0 < 2 * π := by positivity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_natCast (2 * π) k,
    ← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 2
  ring
end JointExpansions.AN19.Principal

end

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion
variable {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
  {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
  {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N}
section Morse
open Module

def components (u : E k × E N) : Idx k N → ℝ := Sum.elim (fun j => u.1 j) (fun j => u.2 j)

theorem sum_axes (u : E k × E N) :
    ∑ j : Idx k N, components u j • sliceAxis j = u := by
  have e {d : ℕ} (t : E d) :
      ∑ j, t j • (EuclideanSpace.single j (1 : ℝ) : E d) = t := by
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr t
  rw [Fintype.sum_sum_type]
  apply Prod.ext <;> simp [components,sliceAxis,Prod.fst_sum,Prod.snd_sum,e]

private lemma hessianInjective (B : (E k × E N) →L[ℝ] ((E k × E N) →L[ℝ] ℝ))
    (A : Matrix (Idx k N) (Idx k N) ℝ) (hA : A.det ≠ 0)
    (he : ∀ j l, B (sliceAxis l) (sliceAxis j) = A j l) :
    Function.Injective B.toLinearMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change B u = 0 at hu
  have h : A.mulVec (components u) = A.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext j
    have h' := congrArg (fun L : (E k × E N) →L[ℝ] ℝ => L (sliceAxis j)) hu
    rw [← sum_axes u,map_sum] at h'
    simp only [map_smul,sum_apply,smul_apply,
      he,smul_eq_mul,zero_apply] at h'
    simpa only [Matrix.mulVec,dotProduct,Pi.zero_apply,mul_comm] using h'
  have hz := (Matrix.mulVec_injective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA))) h
  exact (sum_axes u).symm.trans (by simp [hz])

def centeredPhase (φ : Space i k N → ℝ) (Q : Base i k → Space i k N)
    (p : Base i k) (w : E k × E N) := slicePhase φ p (center Q p + w)

theorem Chart.centerPoint (hc : Chart Ω φ χ W Q) {p} (hp : p ∈ W) :
    slicePoint p.1 (center Q p) = Q p := by
  unfold slicePoint center
  rw [← (hc.2.2.1 _ hp).2.1]

theorem Chart.centerSmooth (hc : Chart Ω φ χ W Q) (hφ : IsPhase Ω φ) {p} (hp : p ∈ W) :
    ∀ᶠ x in 𝓝 (p,(0 : E k × E N)), ContDiffAt ℝ ∞ (Function.uncurry (centeredPhase φ Q)) x := by
  let u := fun z : Base i k × (E k × E N) => center Q z.1 + z.2
  let t := fun z => slicePoint z.1.1 (u z)
  have h (z) (hz : z.1 ∈ W) : ContDiffAt ℝ ∞ u z := by
    have hd := (hc.2.1.contDiffAt (hc.1.1.mem_nhds hz)).comp z contDiffAt_fst
    exact (hd.fst.snd.prodMk hd.snd).add contDiffAt_snd
  have ht (z) (hz : z.1 ∈ W) : ContDiffAt ℝ ∞ t z :=
    ((contDiffAt_fst.fst.prodMk (h z hz).fst).prodMk (h z hz).snd)
  have ho : t (p,0) ∈ Ω := by
    simpa [t,u,hc.centerPoint hp] using (show slicePoint p.1 (center Q p) ∈ Ω by
      rw [hc.centerPoint hp]; exact (hc.2.2.1 _ hp).1.1)
  filter_upwards [continuousAt_fst.eventually (hc.1.1.mem_nhds hp),
    (ht (p,0) hp).continuousAt.eventually (hφ.1.1.mem_nhds ho)] with z hz hm
  exact ((hφ.2.1.contDiffAt (hφ.1.1.mem_nhds hm)).comp z (ht z hz)).sub
    ((h z hz).fst.inner ℝ contDiffAt_fst.snd)

theorem Chart.centerCritical (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {p} (hp : p ∈ W) : fderiv ℝ (centeredPhase φ Q p) 0 = 0 := by
  unfold centeredPhase
  rw [fderiv_comp_add_left,add_zero]
  have he := hc.centerPoint hp
  have hu : slicePoint p.1 (center Q p) ∈ Ω := he.symm ▸ (hc.2.2.1 _ hp).1.1
  exact (st hc hφ hu).mpr ⟨hp,he.symm⟩

theorem centeredHessian (p : Base i k) :
    AN15.hess (centeredPhase φ Q p) 0 = AN15.hess (slicePhase φ p) (center Q p) := by
  unfold AN15.hess centeredPhase
  have eq : fderiv ℝ (fun w => slicePhase φ p (center Q p + w)) =
      fun w => fderiv ℝ (slicePhase φ p) (center Q p + w) :=
    funext fun _ => fderiv_comp_add_left _
  rw [eq,fderiv_comp_add_left,add_zero]

theorem Chart.centerRegular (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    (conv : Conversion.Expected.conversion) {p} (hp : p ∈ W) :
    AN15.RegularCenter (centeredPhase φ Q p) := by
  have hf : ContDiffAt ℝ ∞ (centeredPhase φ Q p) 0 :=
    (hc.centerSmooth hφ.1 hp).self_of_nhds.comp (0 : E k × E N)
      (f := fun w => (p,w)) (by fun_prop)
  refine ⟨hc.centerCritical st hφ hp,hf.isSymmSndFDerivAt (by simp),?_⟩
  rw [centeredHessian]
  have hi := hessianInjective (AN15.hess (slicePhase φ p) (center Q p))
    _ (hc.regular st hφ conv hp).2.2 (fun _ _ => rfl)
  have dim : finrank ℝ (E k × E N) = finrank ℝ ((E k × E N) →L[ℝ] ℝ) := by
    have e : ((E k × E N) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((E k × E N) →L[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,finrank_linearMap ℝ ℝ]; simp
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩).toContinuousLinearEquiv,rfl⟩


open private fixedFactor localInverse from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalQuadratic

/-- Normal coordinates retaining the actual Hessian at the chosen parameter.
Both changes of variables have Jacobian one there. -/
def FixedQuadratic {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : P → Z → ℝ) (p : P) : Prop :=
  ∃ Y X : P × Z → Z, Y (p,0) = 0 ∧ X (p,0) = 0 ∧
    HasFDerivAt (fun z => Y (p,z)) (ContinuousLinearMap.id ℝ Z) 0 ∧
    HasFDerivAt (fun z => X (p,z)) (ContinuousLinearMap.id ℝ Z) 0 ∧
    (∀ᶠ z in 𝓝 (p,(0:Z)), ContDiffAt ℝ ∞ Y z ∧ X (z.1,Y z) = z.2 ∧
      f z.1 z.2 - f z.1 0 = (1/2:ℝ) * AN15.hess (f p) 0 (Y z) (Y z)) ∧
    ∀ᶠ z in 𝓝 (p,(0:Z)), ContDiffAt ℝ ∞ X z ∧ Y (z.1,X z) = z.2

private theorem fixedQuadratic {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]
    {f : P → Z → ℝ} {p : P}
    (hf : ∀ᶠ x in 𝓝 (p,(0:Z)), ContDiffAt ℝ ∞ (Function.uncurry f) x)
    (hc : ∀ᶠ a in 𝓝 p, fderiv ℝ (f a) 0 = 0)
    (h : AN15.RegularCenter (f p)) : FixedQuadratic f p := by
  obtain ⟨B,hB,he⟩ := fixedFactor hf hc h
  let Y := fun z : P × Z => B z z.2
  let F := fun z : P × Z => (z.1,Y z)
  have sy : ∀ᶠ z in 𝓝 (p,(0:Z)), ContDiffAt ℝ ∞ Y z :=
    he.mono (fun _ h => h.1.clm_apply contDiffAt_snd)
  have db := (he.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have df : HasFDerivAt F (ContinuousLinearMap.id ℝ (P × Z)) (p,0) := by
    apply (hasFDerivAt_fst.prodMk (db.clm_apply hasFDerivAt_snd)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [hB]
  have f0 : F (p,0) = (p,0) := Prod.ext rfl (map_zero _)
  obtain ⟨G,hl,hr⟩ := localInverse (F := F) (p := (p,0))
    (sy.mono fun _ h => contDiffAt_fst.prodMk h) rfl
    (fun v hv => by rw [df.fderiv] at hv; exact hv)
  rw [f0] at hr
  have g0 : G (p,0) = (p,0) := by simpa only [f0] using hl.self_of_nhds
  have dg : HasFDerivAt G (ContinuousLinearMap.id ℝ (P × Z)) (p,0) := by
    have d := (hr.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have d' : HasFDerivAt F (ContinuousLinearMap.id ℝ (P × Z)) (G (p,0)) := by
      rw [g0]; exact df
    have e : F ∘ G =ᶠ[𝓝 (p,0)] id := hr.mono fun _ h => h.2
    have eq := (d'.comp (p,0) d).unique ((hasFDerivAt_id _).congr_of_eventuallyEq e)
    exact d.congr_fderiv eq
  have shift := hasFDerivAt_prodMk_right (𝕜 := ℝ) p (0 : Z)
  refine ⟨Y,fun z => (G z).2,map_zero _,congrArg Prod.snd g0,?_,?_,?_,?_⟩
  · exact (df.comp (0 : Z) shift).snd
  · exact (dg.comp (0 : Z) shift).snd
  · filter_upwards [he,hl,sy] with z hz hg hy
    exact ⟨hy,congrArg Prod.snd hg,hz.2.1.trans (congrArg ((1/2:ℝ) * ·) (hz.2.2 z.2 z.2).symm)⟩
  · filter_upwards [hr] with z hz
    have fst : (G z).1 = z.1 := by exact (congrArg Prod.fst hz.2 : (F (G z)).1 = z.1)
    refine ⟨hz.1.snd,?_⟩
    rw [show (z.1,(G z).2) = G z by rw [← fst]]
    exact congrArg Prod.snd hz.2

theorem Chart.quadratic (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    (conv : Conversion.Expected.conversion) {p} (hp : p ∈ W) :
    FixedQuadratic (centeredPhase φ Q) p :=
  fixedQuadratic (hc.centerSmooth hφ.1 hp)
    ((hc.1.1.eventually_mem hp).mono fun _ h => hc.centerCritical st hφ h)
    (hc.centerRegular st hφ conv hp)

abbrev split (k N : ℕ) : E (k+N) ≃L[ℝ] (E k × E N) :=
  EuclideanSpace.finAddEquivProd

theorem split_volume : MeasurePreserving (split k N) volume (volume.prod volume) := by
  let A := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := k) (n := N)).symm
  let B : EuclideanSpace ℝ (Idx k N) ≃ₗᵢ[ℝ] WithLp 2 (E k × E N) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ)
  exact (WithLp.volume_preserving_ofLp (E k) (E N)).comp (B.measurePreserving.comp A.measurePreserving)

theorem split_components (v : E (k+N)) (j : Idx k N) :
    components (split k N v) j = v (finSumFinEquiv j) := by cases j <;> rfl

def normalMatrix (φ : Space i k N → ℝ) (q : Space i k N) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (H φ q)

theorem Chart.normalMatrix_data (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    (conv : Conversion.Expected.conversion) {p} (hp : p ∈ W) :
    let A := normalMatrix φ (Q p)
    A.IsHermitian ∧ A.det = (H φ (Q p)).det ∧ A.det ≠ 0 ∧
    AN15.hessianSignature A = sig (H φ (Q p)) := by
  intro A
  have e : A.det = (H φ (Q p)).det := Matrix.det_reindex_self _ _
  refine ⟨?_,e,?_,rfl⟩
  · apply Matrix.IsHermitian.ext
    intro j l
    have es := (hc.centerRegular st hφ conv hp).2.1
    rw [centeredHessian] at es
    obtain ⟨_,eq,_⟩ := hc.regular st hφ conv hp
    simp only [A,normalMatrix,← eq,
      star_trivial]
    exact es _ _
  · rw [e,← (conv hφ _ (hc.2.2.1 _ hp).1).1]
    exact (hc.2.2.1 _ hp).2.2.2.1

theorem Chart.normalMatrix_form (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    (conv : Conversion.Expected.conversion) {p} (hp : p ∈ W) (v : E (k+N)) :
    AN15.hess (centeredPhase φ Q p) 0 (split k N v) (split k N v) =
      dot v ((normalMatrix φ (Q p)).toEuclideanLin v) := by
  let A := normalMatrix φ (Q p)
  let e : Idx k N ≃ Fin (k+N) := finSumFinEquiv
  have em (j l : Idx k N) :
      AN15.hess (centeredPhase φ Q p) 0 (sliceAxis l) (sliceAxis j) = A (e j) (e l) := by
    rw [centeredHessian]
    obtain ⟨_,eq,_⟩ := hc.regular st hφ conv hp
    change _ = H φ (Q p) (e.symm (e j)) (e.symm (e l))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,← eq]
    rfl
  have et : split k N v = ∑ j : Idx k N, v (e j) • sliceAxis j := by
    simpa only [split_components] using (sum_axes (split k N v)).symm
  rw [et,map_sum,dot,PiLp.inner_apply,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.inner_apply]
  change _ = (∑ l, A (e j) l * v l) * v (e j)
  rw [map_sum,sum_apply]
  rw [← e.sum_comp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_smul,smul_apply,smul_eq_mul,em]
  ring


def jacWeight (X : Base i k × (E k × E N) → E k × E N)
    (q : Base i k) (v : E k × E N) :=
  |(fderiv ℝ (fun w => X (q,w)) v).det|

theorem Chart.localIntegral (val : SliceExpected.value) (st : SliceExpected.stationary) (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    (conv : Conversion.Expected.conversion) {p} (hp : p ∈ W) :
    ∃ (Y X : Base i k × (E k × E N) → E k × E N) (D : Set (Base i k))
      (V : Set (E k × E N)), IsOpen D ∧ p ∈ D ∧ D ⊆ W ∧ IsOpen V ∧ 0 ∈ V ∧
      X (p,0) = 0 ∧ jacWeight X p 0 = 1 ∧ ContDiffOn ℝ ∞ X (D ×ˢ V) ∧
      Y (p,0) = 0 ∧ ContinuousAt Y (p,0) ∧
      (∀ᶠ z in 𝓝 (p,(0:E k × E N)), X (z.1,Y z) = z.2) ∧
      (∀ q ∈ D, ∀ v ∈ V, Y (q,X (q,v)) = v) ∧
      (fderiv ℝ (fun v => X (p,v)) 0).det = 1 ∧
      ∀ q ∈ D, ∀ (R : ℝ) (g : E k × E N → ℂ),
      (∫ w in (fun v => X (q,v)) '' V,
        Complex.exp (Complex.I * R * ↑(centeredPhase φ Q q w - generating Q q)) * g w
          ∂(volume.prod volume)) =
      ∫ v in (split k N) ⁻¹' V,
        Complex.exp (Complex.I * R *
          ↑((1/2:ℝ) * dot v ((normalMatrix φ (Q p)).toEuclideanLin v))) *
          (jacWeight X q (split k N v) • g (X (q,split k N v))) := by
  obtain ⟨Y,X,y0,x0,_,dx,hl,hr⟩ := hc.quadratic st hφ conv hp
  let G := fun z : Base i k × (E k × E N) => (z.1,X z)
  have hg : Tendsto G (𝓝 (p,0)) (𝓝 (p,0)) := by
    have tg := (continuousAt_fst.prodMk hr.self_of_nhds.1.continuousAt :
      ContinuousAt G (p,0)).tendsto
    rw [x0] at tg
    exact tg
  obtain ⟨D,hd,V,hv,sub⟩ := mem_nhds_prod_iff.mp (hr.and (hg.eventually hl))
  obtain ⟨D',hd',ho,hp'⟩ := mem_nhds_iff.mp (inter_mem hd (hc.1.1.mem_nhds hp))
  obtain ⟨V',hv',hvo,hz⟩ := mem_nhds_iff.mp hv
  have good (q) (hq : q ∈ D') (v) (hy : v ∈ V') :=
    sub (Set.mk_mem_prod (hd' hq).1 (hv' hy))
  refine ⟨Y,X,D',V',ho,hp',fun _ h => (hd' h).2,hvo,hz,x0,?_,?_,y0,
    hl.self_of_nhds.1.continuousAt,hl.mono fun _ h => h.2.1,
    fun q hq v hv => (good q hq v hv).1.2,?_,?_⟩
  · rw [jacWeight,dx.fderiv]
    change |LinearMap.det (LinearMap.id : Module.End ℝ (E k × E N))| = 1
    simp
  · exact fun z h => (good z.1 h.1 z.2 h.2).1.1.contDiffWithinAt
  · rw [dx.fderiv]
    change LinearMap.det (LinearMap.id : Module.End ℝ (E k × E N)) = 1
    simp
  intro q hq R g
  let T := fun v => X (q,v)
  have ht : Set.LeftInvOn (fun w => Y (q,w)) T V' :=
    fun v hv => (good q hq v hv).1.2
  have dt : ∀ v ∈ V', HasFDerivWithinAt T (fderiv ℝ T v) V' v := by
    intro v hv
    have e : ContDiffAt ℝ ∞ T v := (good q hq v hv).1.1.comp v
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (e.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul _ hvo.measurableSet dt ht.injOn,
    ← split_volume.setIntegral_preimage_emb (split k N).toHomeomorph.measurableEmbedding]
  apply setIntegral_congr_fun (hvo.preimage (split k N).continuous).measurableSet
  intro v hv
  have eq : centeredPhase φ Q q (T (split k N v)) - centeredPhase φ Q q 0 =
      (1/2:ℝ) * AN15.hess (centeredPhase φ Q p) 0
        (Y (q,T (split k N v))) (Y (q,T (split k N v))) := (good q hq _ hv).2.2.2
  have e0 : centeredPhase φ Q q 0 = generating Q q := by
    rw [centeredPhase,add_zero]; exact val hc hφ (hd' hq).2
  have ey : Y (q,T (split k N v)) = split k N v := ht hv
  rw [ey,hc.normalMatrix_form st hφ conv hp,e0] at eq
  dsimp only
  rw [eq,mul_smul_comm]
  rfl

end Morse
end JointExpansions.AN19.Principal

end

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion Mixed.Localization
variable {i k N : ℕ} {U : Opens (Base i k)} {a : Space i k N → ℂ}
open private fixedJets affineJet from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
open private partialSmooth jets jets.mul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private pullJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
private lemma patchPartialPull {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) {V : Set Y}
    (hv : IsOpen V) {g : Y → ℂ} (hg : ContDiffOn ℝ ∞ g V) (l : List X)
    {x : X} (hx : A x ∈ V) :
    partials l (g ∘ A) x = partials (l.map A) g (A x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have he : partials l (g ∘ A) =ᶠ[𝓝 x] partials (l.map A) g ∘ A := by
      filter_upwards [A.continuous.continuousAt.eventually (hv.mem_nhds hx)] with y hy
      exact ih hy
    have hd := ((partialSmooth hv hg (l.map A)).contDiffAt (hv.mem_nhds hx)).differentiableAt
      (by simp)
    change fderiv ℝ (partials l (g ∘ A)) x v = fderiv ℝ (partials (l.map A) g) (A x) (A v)
    rw [he.fderiv_eq, (hd.hasFDerivAt.comp x A.hasFDerivAt).fderiv]
    rfl

private lemma patchSymbolPull {d : ℕ} (A : E d ≃L[ℝ] Base i k)
    {μ : ℝ} (ha : phaseSymbol U μ a) :
    phaseSymbol (⟨A ⁻¹' (U : Set _), U.isOpen.preimage A.continuous⟩ : Opens (E d)) μ
      (a ∘ A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))) := by
  let T := (A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))).toContinuousLinearMap
  refine ⟨ha.1.comp T.contDiff.contDiffOn (fun _ h => ⟨h.1,trivial⟩),?_⟩
  intro L hl hk v w
  obtain ⟨C,hC,h⟩ := ha.2 (A '' L) (Set.image_subset_iff.mpr hl)
    (hk.image A.continuous) (v.map A) w
  refine ⟨C,hC,?_⟩
  rintro ⟨x,t⟩ hx
  have e := patchPartialPull T (U.isOpen.prod isOpen_univ) ha.1
    (v.map (fun x => (x,0)) ++ w.map (fun u => (0,u))) (x := (x,t)) ⟨hl hx.1,trivial⟩
  change ‖partials _ (a ∘ T) (x,t)‖ ≤ _
  rw [e]
  simpa [T,List.map_append,List.map_map,Function.comp_def] using
    h (A x,t) ⟨⟨x,hx.1,rfl⟩,trivial⟩

private def patchInput (a : Space i k N → ℂ) (μ R : ℝ) (q : Space i k N) :=
  (R ^ (-μ) : ℝ) • a (q.1,R • q.2)

private lemma patchJetsFor {μ : ℝ} (ha : phaseSymbol U μ a)
    {L : Set (Space i k N)} (hk : IsCompact L)
    (hs : L ⊆ (U : Set _) ×ˢ {t | t ≠ 0}) (M : ℕ) {ι : Type} (R : ι → ℝ) (hr : ∀ n, 1 ≤ R n) :
    jets L M (fun n : ι => patchInput a μ (R n)) := by
  let A : E (i+k) ≃L[ℝ] Base i k := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod]; simp [E])
  let T := A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))
  let V : Opens (E (i+k)) := ⟨A ⁻¹' (U : Set _), U.isOpen.preimage A.continuous⟩
  have ht : phaseSymbol V μ (a ∘ T) := patchSymbolPull A ha
  have hm : T.symm '' L ⊆ (V : Set _) ×ˢ {t | t ≠ 0} := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨?_,(hs hq).2⟩
    change A (A.symm q.1) ∈ U
    rw [A.apply_symm_apply]
    exact (hs hq).1
  let g := fun (n : ι) (z : E (i+k) × E N) =>
    ((R n) ^ (-μ) : ℝ) • (a ∘ T) (z.1, (R n) • z.2)
  have hg (n : ι) : ContDiffOn ℝ ∞ (g n) ((V : Set _) ×ˢ Set.univ) :=
    by
      let D : E (i+k) × E N → E (i+k) × E N := fun z => (z.1,(R n) • z.2)
      have hd : ContDiff ℝ ∞ D := by unfold D; fun_prop
      have hm : Set.MapsTo D ((V : Set _) ×ˢ Set.univ) ((V : Set _) ×ˢ Set.univ) :=
        fun _ h => ⟨h.1,trivial⟩
      exact (contDiffOn_const (c := ((R n)^(-μ) : ℝ))).smul (ht.1.comp hd.contDiffOn hm)
  intro j _
  obtain ⟨C,hC⟩ := Shells.rescaling ht _ hm (hk.image T.symm.continuous) j
  have hmap : Set.MapsTo T.symm L ((V : Set _) ×ˢ Set.univ) :=
    fun q hq => ⟨(hm ⟨q,hq,rfl⟩).1,trivial⟩
  have h := pullJets T.symm T.symm.continuous (map_add T.symm) (map_smul T.symm)
    (V.isOpen.prod isOpen_univ) hg hmap (Set.Subset.rfl) j (C := C)
    (fun n q hq => hC _ (hr n) _ ⟨q,hq,rfl⟩)
  have eg (n : ι) : g n ∘ T.symm = patchInput a μ (R n) := by
    ext q
    simp [g,T,patchInput]
  simp_rw [eg] at h
  exact h

theorem JetBound.of_normalized {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L O : Set X} (hk : IsCompact L) (ho : IsOpen O) (hs : L ⊆ O)
    {F : ℝ → X → ℂ} {s : ℝ} (j : ℕ)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ioi 0 ×ˢ O))
    (he : ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x ∈ L,
      jetNorm j (fun z => (R ^ (-s) : ℝ) • F R z) x ≤ C) :
    JetBound L F s j := by
  let g := fun z : ℝ × X => (z.1 ^ (-s) : ℝ) • F z.1 z.2
  have hg : ContDiffOn ℝ ∞ g (Set.Ioi 0 ×ˢ O) :=
    (contDiff_fst.contDiffOn.rpow_const_of_ne (p := -s) (fun _ h => ne_of_gt h.1)).smul hf
  obtain ⟨C,h⟩ := he
  obtain ⟨T,ht⟩ := eventually_atTop.1 h
  have hsub : Set.Icc 1 T ×ˢ L ⊆ Set.Ioi (0:ℝ) ×ˢ O :=
    fun _ h => ⟨lt_of_lt_of_le zero_lt_one h.1.1,hs h.2⟩
  have hop : IsOpen (Set.Ioi (0:ℝ) ×ˢ O) := isOpen_Ioi.prod ho
  obtain ⟨B,hB,b⟩ := fixedJets (ι := Unit) (isCompact_Icc.prod hk) hop hsub hg j j le_rfl
  let A := ContinuousLinearMap.inr ℝ ℝ X
  refine ⟨max C (B * ‖A‖ ^ j),le_max_of_le_right (by positivity),?_⟩
  intro R hr x hx
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hb : jetNorm j (fun z => (R ^ (-s) : ℝ) • F R z) x ≤ max C (B * ‖A‖ ^ j) := by
    rcases le_total T R with ht'|ht'
    · exact (ht R ht' x hx).trans (le_max_left _ _)
    have e : (fun z => (R ^ (-s) : ℝ) • F R z) = fun z => g ((R,(0:X)) + A z) := by
      funext z; simp [g,A]
    have hm : (R,(0:X)) + A x ∈ Set.Icc 1 T ×ˢ L := by
      simpa [A] using (Set.mk_mem_prod (show R ∈ Set.Icc 1 T from ⟨hr,ht'⟩) hx)
    rw [e]
    exact (affineJet A _ hop hg (hsub hm) j).trans
      ((mul_le_mul_of_nonneg_right (b () _ hm) (by positivity)).trans (le_max_right _ _))
  have hd : ContDiffAt ℝ ∞ (F R) x :=
    (hf.contDiffAt (hop.mem_nhds (Set.mk_mem_prod hp (hs hx)))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  unfold jetNorm at *
  change ‖iteratedFDeriv ℝ j ((R ^ (-s) : ℝ) • F R) x‖ ≤ _ at hb
  rw [iteratedFDeriv_const_smul_apply (hd.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    Real.rpow_neg hp.le,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm] at hb
  exact hb

set_option maxHeartbeats 650000 in
theorem inputExpansion {μ : ℝ} (ha : classicalPhaseAmplitude U μ a) :
    ∃ c, ∀ L ⊆ (U : Set _) ×ˢ {t : E N | t ≠ 0}, IsCompact L →
      PatchExpansion L (fun R q => a (q.1,R • q.2)) μ c := by
  obtain ⟨ha,χ,c,hχ,hc,hr⟩ := ha
  let O := (U : Set (Base i k)) ×ˢ {t : E N | t ≠ 0}
  have ho : IsOpen O := U.isOpen.prod isClosed_singleton.isOpen_compl
  refine ⟨c,?_⟩
  intro L hs hk
  refine ⟨fun j => (hc j).1.mono hs,?_⟩
  intro l j
  apply JetBound.of_normalized hk ho hs
  · let D := Set.Ioi (0:ℝ) ×ˢ O
    have hd : ContDiffOn ℝ ∞ (fun z : ℝ × Space i k N => (z.2.1,z.1 • z.2.2)) D := by
      apply ContDiff.contDiffOn
      fun_prop
    apply (ha.1.comp hd (fun _ h => ⟨h.2.1,trivial⟩)).sub
    apply ContDiffOn.sum
    intro n _
    exact (contDiff_fst.contDiffOn.rpow_const_of_ne (p := μ - n)
      (fun _ h => ne_of_gt h.1)).smul
        ((hc n).1.comp contDiff_snd.contDiffOn (fun _ h => h.2))
  let b := fun q => a q - ∑ n ∈ Finset.range l, χ q.2 * c n q
  have hb : phaseSymbol U (μ-l) b := by
    cases l with
    | zero => simpa [b] using ha
    | succ n => exact hr _ (by omega)
  obtain ⟨C,_,hC⟩ := patchJetsFor hb hk hs j (fun R : Set.Ici (1:ℝ) => R.val)
    (fun R => R.property) j le_rfl
  obtain ⟨T,ht⟩ := hχ.2.2
  obtain ⟨δ,hδ,hmin⟩ := hk.exists_forall_le'
    (f := fun q => ‖q.2‖) continuous_snd.norm.continuousOn
    (fun q h => norm_pos_iff.mpr (show q.2 ≠ 0 from (hs h).2))
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (T/δ)] with R hR ht'
  intro x hx
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hx' : T < ‖R • x.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact ((div_lt_iff₀ hδ).mp ht').trans_le (mul_le_mul_of_nonneg_left (hmin x hx) hp.le)
  have eq : (fun z => (R ^ (-(μ-l)) : ℝ) •
      errorTerm (fun r q => a (q.1,r • q.2)) μ c l R z) =ᶠ[𝓝 x] patchInput b (μ-l) R := by
    filter_upwards [ho.mem_nhds (hs hx),
      (show Continuous (fun z : Space i k N => ‖R • z.2‖) by fun_prop).continuousAt.eventually (Ioi_mem_nhds hx')]
      with z hz hz'
    unfold patchInput b errorTerm
    congr 2
    apply Finset.sum_congr rfl
    intro n _
    rw [ht _ hz',one_mul,(hc n).2 z.1 hz.1 z.2 hz.2 R hp]
  unfold jetNorm
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hC ⟨R,hR⟩ x hx

end JointExpansions.AN19.Principal

end

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal.Quadratic
open AN15 Mixed.Localization
open private jets boundedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private derivJets affineJet smoothInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ℕ}
  {K : Set (P × E d)} {a : ι → P × E d → ℂ}

structure Family (K : Set (P × E d)) (a : ι → P × E d → ℂ) : Prop where
  compact : IsCompact K
  smooth : ∀ i, ContDiff ℝ ∞ (a i)
  supp : ∀ i, tsupport (a i) ⊆ K
  bounds : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖iteratedFDeriv ℝ j (a i) x‖ ≤ C

def partialP (a : ι → P × E d → ℂ) : List P → ι → P × E d → ℂ
  | [] => a
  | v::w => fun i z => fderiv ℝ (partialP a w i) z (v,0)

theorem Family.partialP_data (ha : Family K a) (w : List P) : Family K (partialP a w) := by
  induction w with
  | nil => exact ha
  | cons v w ih =>
    refine ⟨ha.compact,fun i => ((ih.smooth i).fderiv_right (by simp)).clm_apply contDiff_const,?_,?_⟩
    · intro i
      apply Set.Subset.trans _ (ih.supp i)
      apply closure_minimal _ (isClosed_tsupport _)
      intro z hz
      by_contra h
      have eq : fderiv ℝ (partialP a w i) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => h (tsupport_fderiv_subset ℝ hz))
      exact hz (by simp [partialP,eq])
    · intro j
      have hj : ∀ n, jets Set.univ n (partialP a w) := by
        intro n l _
        obtain ⟨C,hC,b⟩ := ih.bounds l
        exact ⟨C,hC,fun i z _ => b i z⟩
      obtain ⟨C,hC,b⟩ := derivJets isOpen_univ (Set.Subset.rfl)
        (fun i => (ih.smooth i).contDiffOn) hj (v,0) j j le_rfl
      exact ⟨C,hC,fun i z => b i z trivial⟩

def translations (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (R : ι → ℝ) (hr : ∀ i, 1 ≤ R i) : SymbolStationary.Chart (ι × P) P where
  R s := R s.1
  lower s := hr s.1
  radial _ := false
  path v s t := (s.1,s.2 + t • v)
  interval _ _ := Set.univ
  start _ _ := by simp
  mem _ _ := trivial
  convex _ _ := convex_univ
  speed _ s _ _ := (hasDerivAt_const _ (R s.1)).hasDerivWithinAt

variable {R : ι → ℝ}

theorem Family.stationary (ha : Family K a) (hr : ∀ i, 1 ≤ R i) :
    SymbolStationary.Amplitude (translations P R hr) (Prod.snd '' K)
      (fun w s x => partialP a w s.1 (s.2,x)) := by
  refine ⟨ha.compact.image continuous_snd,?_,?_,?_,?_⟩
  · intro w s
    exact ((ha.partialP_data w).smooth s.1).comp (contDiff_const.prodMk contDiff_id)
  · intro w s
    apply closure_minimal _ (ha.compact.image continuous_snd).isClosed
    intro x hx
    exact ⟨_,(ha.partialP_data w).supp s.1 (subset_tsupport _ hx),rfl⟩
  · intro w m
    let A := ContinuousLinearMap.inr ℝ P (E d)
    choose C hc b using (ha.partialP_data w).bounds
    refine ⟨∑ j ∈ Finset.range (m+1), C j * ‖A‖ ^ j,
      Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (by positivity)),?_⟩
    intro s j hj x _
    have e : (fun y => partialP a w s.1 (s.2,y)) =
        fun y => partialP a w s.1 ((s.2,0) + A y) := by funext y; simp [A]
    rw [e]
    exact (affineJet A _ isOpen_univ ((ha.partialP_data w).smooth s.1).contDiffOn
      (Set.mem_univ _) j).trans ((mul_le_mul_of_nonneg_right (b j s.1 _) (by positivity)).trans
      (Finset.single_le_sum (f := fun l => C l * ‖A‖ ^ l)
        (fun l _ => mul_nonneg (hc l) (by positivity)) (Finset.mem_range.mpr (by omega))))
  · intro x w v s t _
    have h : HasDerivAt (fun u : ℝ => (s.2 + u • v,x)) (v,0) t := by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add s.2).prodMk
        (hasDerivAt_const t x)
    exact ((((ha.partialP_data w).smooth s.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t h).hasDerivWithinAt

theorem translation_bound [CompleteSpace P] (hr : ∀ i, 1 ≤ R i) (L : ℕ)
    {r : List P → ι × P → ℂ}
    (h : SymbolStationary.Jets (translations P R hr) r)
    (b : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖r w s‖ ≤ C * (R s.1 ^ L)⁻¹)
    (hs : ∀ i, ContDiff ℝ ∞ (fun p => r [] (i,p))) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p,
      jetNorm j (fun x => r [] (i,x)) p ≤ C * (R i ^ L)⁻¹ := by
  have dir (n : ℕ) (w : List P) (hw : ∀ i, ContDiff ℝ ∞ (fun p => r w (i,p)))
      (v : Fin n → P) : ∃ C : ℝ, ∀ i p,
        ‖iteratedFDeriv ℝ n (fun x => r w (i,x)) p v‖ ≤ C * (R i ^ L)⁻¹ := by
    induction n generalizing w with
    | zero =>
      obtain ⟨C,_,hb⟩ := b w
      exact ⟨C,fun i p => by rw [iteratedFDeriv_zero_apply]; exact hb (i,p)⟩
    | succ n ih =>
      let u := v (Fin.last n)
      have eq (i : ι) : (fun p => fderiv ℝ (fun x => r w (i,x)) p u) =
          fun p => r (u::w) (i,p) := by
        funext p
        have e : HasDerivAt (fun t : ℝ => r w (i,p+t • u)) (r (u::w) (i,p)) 0 := by
          have he := (h w u (i,p) 0 trivial).hasDerivAt (univ_mem : Set.univ ∈ 𝓝 (0:ℝ))
          simpa [translations] using he
        have hd : HasDerivAt (fun t : ℝ => p+t • u) u 0 := by
          simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p
        have du := (((hw i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd).unique e
        simpa using du
      have hc (i) := (hw i).fderiv_right (m := ∞) (by simp)
      obtain ⟨C,hC⟩ := ih (u::w)
        (fun i => by rw [← eq i]; exact (hc i).clm_apply contDiff_const) (Fin.init v)
      refine ⟨C,fun i p => ?_⟩
      rw [iteratedFDeriv_succ_apply_right,← iteratedFDeriv_clm_apply_const_apply (hc i) (by simp)]
      exact (eq i).symm ▸ hC i p
  let T := fun z : ι × P => (R z.1 ^ L) • iteratedFDeriv ℝ j
    (fun x => r [] (z.1,x)) z.2
  obtain ⟨C,hC⟩ := boundedJets T (by
    intro v
    obtain ⟨A,hA⟩ := dir j [] hs v
    refine ⟨A,fun z => ?_⟩
    have hp := zero_lt_one.trans_le (hr z.1)
    unfold T
    rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hA z.1 z.2) (by positivity)).trans (le_of_eq (by field_simp)))
  refine ⟨max C 0,le_max_right _ _,fun i p => ?_⟩
  have hp := zero_lt_one.trans_le (hr i)
  have hh := hC (i,p)
  simp only [T,norm_smul,Real.norm_of_nonneg (pow_nonneg hp.le L)] at hh
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact hh.trans (le_max_left _ _)

variable (H : Matrix (Fin d) (Fin d) ℝ)

def factor (R : ℝ) : ℂ :=
  ↑((2 * π / R) ^ ((d : ℝ) / 2) : ℝ) *
    Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)

def mean (R : ℝ) (f : P × E d → ℂ) (p : P) :=
  (∫ y, Complex.exp (Complex.I * R * ↑(dot y (H.toEuclideanLin y)) / 2) * f (p,y)) /
    factor H R

def coeff (n : ℕ) (f : P × E d → ℂ) (p : P) : ℂ :=
  (Complex.I / 2) ^ n / n.factorial * quadraticOpIterate H n (fun y => f (p,y)) 0

def remainder (R : ℝ) (f : P × E d → ℂ) (L : ℕ) (p : P) :=
  mean H R f p - ∑ n ∈ Finset.range L, (R ^ n : ℝ)⁻¹ • coeff H n f p

theorem factor_ne (hd : H.det ≠ 0) {R : ℝ} (hr : 0 < R) : factor H R ≠ 0 := by
  have det := abs_pos.mpr hd
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr (by positivity))

theorem mean_smooth {f : P × E d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (r : ℝ) : ContDiff ℝ ∞ (mean H r f) := by
  let w := fun z : P × E d => Complex.exp (Complex.I * r * ↑(dot z.2 (H.toEuclideanLin z.2)) / 2)
  have hw : ContDiff ℝ ∞ w := by
    have ht : ContDiff ℝ ∞ (fun y => H.toEuclideanLin y) :=
      H.toEuclideanLin.toContinuousLinearMap.contDiff
    unfold w dot
    have ht' := ht.comp (contDiff_snd (E := P))
    have hol : ContDiff ℝ ∞ (fun z : P × E d => (inner ℝ z.2 (H.toEuclideanLin z.2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ ht')
    exact (contDiff_const.mul hol |>.div_const 2).cexp
  exact (smoothInt volume (hw.mul hf) (hk.mul_left)).div_const _

theorem coord_smooth {f : P × E d → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (fun z : P × E d => coordPartial j (fun y => f (z.1,y)) z.2) := by
  convert (hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := ((0:P),(EuclideanSpace.single j (1:ℝ) : E d)))) using 1
  funext z
  unfold coordPartial
  rw [show (fun y => f (z.1,y)) = f ∘ (fun y => (z.1,y)) from rfl,
    ((hf.differentiable (by simp) _).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right z.1 z.2)).fderiv]
  rfl

theorem coeff_smooth {f : P × E d → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (coeff H n f) := by
  have aux (l : ℕ) : ContDiff ℝ ∞ (fun z : P × E d =>
      quadraticOpIterate H l (fun y => f (z.1,y)) z.2) := by
    induction l with
    | zero => exact hf
    | succ l ih =>
      simp only [quadraticOpIterate,Function.iterate_succ_apply',quadraticOp]
      exact ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
        contDiff_const.mul (coord_smooth (coord_smooth ih k) j)
  exact contDiff_const.mul ((aux n).comp (contDiff_id.prodMk contDiff_const))

theorem remainder_smooth {f : P × E d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (r : ℝ) (L : ℕ) : ContDiff ℝ ∞ (remainder H r f L) :=
  (mean_smooth H hf hk r).sub (ContDiff.sum fun j _ => (coeff_smooth H hf j).const_smul _)

theorem Family.expansion [CompleteSpace P] (ha : Family K a) (hr : ∀ i, 1 ≤ R i)
    (hh : H.IsHermitian) (hd : H.det ≠ 0) (L j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p,
      jetNorm j (remainder H (R i) (a i) L) p ≤ C * (R i ^ L)⁻¹ := by
  obtain ⟨r,hj,hb,he⟩ := SymbolStationary.expansion (ha.stationary hr) H hh hd L
  have eq (i : ι) : remainder H (R i) (a i) L = fun p => r [] (i,p) := by
    funext p
    have e : mean H (R i) (a i) p =
        (∑ n ∈ Finset.range L, (Complex.I / 2) ^ n / (n.factorial * (R i : ℂ) ^ n) *
           quadraticOpIterate H n (fun y => a i (p,y)) 0) + r [] (i,p) := by
      unfold mean
      apply (div_eq_iff (factor_ne H hd (zero_lt_one.trans_le (hr i)))).mpr
      rw [mul_comm _ (factor H (R i))]
      exact he (i,p)
    have es : (∑ n ∈ Finset.range L, (Complex.I / 2) ^ n / (n.factorial * (R i : ℂ) ^ n) *
        quadraticOpIterate H n (fun y => a i (p,y)) 0) =
        ∑ n ∈ Finset.range L, (R i ^ n : ℝ)⁻¹ • coeff H n (a i) p := by
      apply Finset.sum_congr rfl
      intro n _
      rw [coeff,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
      ring
    rw [remainder,e,es,add_sub_cancel_left]
  have hs (i : ι) : ContDiff ℝ ∞ (fun p => r [] (i,p)) := by
    rw [← eq i]
    exact remainder_smooth H (ha.smooth i)
      (HasCompactSupport.of_support_subset_isCompact ha.compact
        (Set.Subset.trans (subset_tsupport _) (ha.supp i))) _ _
  simp_rw [eq]
  exact translation_bound hr L hj hb hs j

end JointExpansions.AN19.Principal.Quadratic

end

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal.Quadratic
open AN15 Mixed.Localization
open private sliceInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ℕ}
  {K : Set (P × E d)} {s : ℝ}
  {a : ℕ → ℝ → P × E d → ℂ} {c : ℕ → P × E d → ℂ}

abbrev Scale := Set.Ici (1:ℝ)

/-- Successive remainders before quadratic integration, with uniform support. -/
structure SymbolData (K : Set (P × E d)) (s : ℝ) (a : ℕ → ℝ → P × E d → ℂ)
    (c : ℕ → P × E d → ℂ) : Prop where
  terms : ∀ l, Family K (fun _ : Scale => c l)
  errors : ∀ l : ℕ, Family K (fun R : Scale => ((R.val ^ (-(s-l)) : ℝ) • a l R.val))
  smooth : ∀ l R, 1 ≤ R → ContDiff ℝ ∞ (a l R)
  support : ∀ l R, 1 ≤ R → HasCompactSupport (a l R)
  step : ∀ l R, 1 ≤ R → a l R = (R ^ (s-l) : ℝ) • c l + a (l+1) R

variable (H : Matrix (Fin d) (Fin d) ℝ)

theorem mean_smul (R t : ℝ) (f : P × E d → ℂ) :
    mean H R (t • f) = t • mean H R f := by
  funext p
  simp only [mean,Pi.smul_apply,mul_smul_comm,integral_smul,smul_div_assoc]

theorem mean_add (R : ℝ) {f g : P × E d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgk : HasCompactSupport g) :
    mean H R (f+g) = mean H R f + mean H R g := by
  let w := fun z : P × E d => Complex.exp (Complex.I * R * ↑(dot z.2 (H.toEuclideanLin z.2)) / 2)
  have hw : ContDiff ℝ ∞ w := by
    have ht : ContDiff ℝ ∞ (fun y => H.toEuclideanLin y) := H.toEuclideanLin.toContinuousLinearMap.contDiff
    have hol : ContDiff ℝ ∞ (fun z : P × E d => (inner ℝ z.2 (H.toEuclideanLin z.2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ (ht.comp contDiff_snd))
    exact (contDiff_const.mul hol |>.div_const 2).cexp
  funext p
  simp only [mean,Pi.add_apply,mul_add]
  rw [integral_add (sliceInt volume (hw.mul hf) hk.mul_left p)
    (sliceInt volume (hw.mul hg) hgk.mul_left p),add_div]

def convolution (c : ℕ → P × E d → ℂ) (l : ℕ) : ℕ → P → ℂ
  | 0 => coeff H 0 (c l)
  | n+1 => coeff H (n+1) (c l) + convolution c (l+1) n

def residual (s : ℝ) (a : ℕ → ℝ → P × E d → ℂ) (c : ℕ → P × E d → ℂ)
    (l n : ℕ) := errorTerm (fun R => mean H R (a l R)) (s-l) (convolution H c l) n

theorem SymbolData.termSmooth (h : SymbolData K s a c) (l : ℕ) :
    ContDiff ℝ ∞ (c l) := (h.terms l).smooth ⟨1,show (1:ℝ) ≤ 1 from le_rfl⟩

theorem SymbolData.termSupport (h : SymbolData K s a c) (l : ℕ) :
    HasCompactSupport (c l) := HasCompactSupport.of_support_subset_isCompact
      (h.terms l).compact ((subset_tsupport _).trans ((h.terms l).supp ⟨1,show (1:ℝ) ≤ 1 from le_rfl⟩))

theorem SymbolData.coefficients (h : SymbolData K s a c) (l n : ℕ) :
    ContDiff ℝ ∞ (convolution H c l n) := by
  induction n generalizing l with
  | zero => exact coeff_smooth H (h.termSmooth l) 0
  | succ n ih => exact (coeff_smooth H (h.termSmooth l) _).add (ih (l+1))

theorem SymbolData.residualSmooth (h : SymbolData K s a c) (l n : ℕ) (R : ℝ) (hr : 1 ≤ R) :
    ContDiff ℝ ∞ (residual H s a c l n R) :=
  (mean_smooth H (h.smooth l R hr) (h.support l R hr) R).sub
    (ContDiff.sum fun j _ => (h.coefficients H l j).const_smul _)

theorem SymbolData.recursion (h : SymbolData K s a c) (l n : ℕ) (R : ℝ) (hr : 1 ≤ R) :
    residual H s a c l (n+1) R =
      (R ^ (s-l) : ℝ) • remainder H R (c l) (n+1) + residual H s a c (l+1) n R := by
  have hp := zero_lt_one.trans_le hr
  have eq : mean H R (a l R) = (R ^ (s-l) : ℝ) • mean H R (c l) + mean H R (a (l+1) R) := by
    rw [h.step l R hr,mean_add H R (f := (R ^ (s-l) : ℝ) • c l) (g := a (l+1) R) ((h.termSmooth l).const_smul (R ^ (s-l) : ℝ)) (by exact HasCompactSupport.intro (h.termSupport l) fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
      (h.smooth _ R hr) (h.support _ R hr),mean_smul]
  funext p
  simp only [residual,errorTerm,eq,Pi.add_apply,Pi.smul_apply,remainder,
    Finset.sum_range_succ',convolution, Nat.cast_zero, sub_zero, pow_zero, inv_one,
    one_smul,smul_add,Finset.sum_add_distrib,smul_sub,Finset.smul_sum,smul_smul]
  have pow (j : ℕ) : R ^ (s - l - ↑(j+1)) = R ^ (s - l) * (R ^ (j+1) : ℝ)⁻¹ := by
    rw [Real.rpow_sub hp,Real.rpow_natCast,div_eq_mul_inv]
  have shift (j : ℕ) : R ^ (s - l - ↑(j+1)) = R ^ (s - ↑(l+1) - j) := by
    congr 1; push_cast; ring
  simp_rw [← pow,← shift]
  abel

theorem SymbolData.expansion [CompleteSpace P] (h : SymbolData K s a c)
    (hh : H.IsHermitian) (hd : H.det ≠ 0) (l : ℕ) :
    PatchExpansion Set.univ (fun R => mean H R (a l R)) (s-l) (convolution H c l) := by
  refine ⟨fun n => (h.coefficients H l n).contDiffOn,?_⟩
  intro n j
  change JetBound _ (residual H s a c l n) _ _
  have hr : ∀ r : Scale, (1:ℝ) ≤ r.val := fun r => r.property
  induction n generalizing l with
  | zero =>
    obtain ⟨C,hC,hb⟩ := (h.errors l).expansion H hr hh hd 0 j
    refine ⟨C,hC,fun R hR p _ => ?_⟩
    have hp := zero_lt_one.trans_le hR
    have hs := mean_smooth H (h.smooth l R hR) (h.support l R hR) R
    have e := hb ⟨R,hR⟩ p
    have eq : remainder H R ((R ^ (-(s-l)) : ℝ) • a l R) 0 =
        (R ^ (-(s-l)) : ℝ) • mean H R (a l R) := by
      funext x
      simp [remainder,mean_smul]
    rw [eq,jetNorm,iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_of_nonneg (by positivity),Real.rpow_neg hp.le,
      inv_mul_le_iff₀ (by positivity),mul_comm] at e
    have ex : residual H s a c l 0 R = mean H R (a l R) := by funext p; simp [residual,errorTerm]
    rw [ex]
    simpa [jetNorm] using e
  | succ n ih =>
    obtain ⟨A,hA,h₁⟩ := (h.terms l).expansion H hr hh hd (n+1) j
    obtain ⟨B,hB,h₂⟩ := ih (l+1)
    refine ⟨A+B,add_nonneg hA hB,fun R hR p _ => ?_⟩
    have hp := zero_lt_one.trans_le hR
    have hs := remainder_smooth H (h.termSmooth l) (h.termSupport l) R (n+1)
    have ht := h.residualSmooth H (l+1) n R hR
    rw [h.recursion H l n R hR,jetNorm,iteratedFDeriv_add_apply
      (f := (R ^ (s-l) : ℝ) • remainder H R (c l) (n+1))
      (g := residual H s a c (l+1) n R)
      ((hs.const_smul (R ^ (s-l) : ℝ)).contDiffAt.of_le (by simp)) (ht.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)),add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      apply (mul_le_mul_of_nonneg_left (h₁ ⟨R,hR⟩ p) (by positivity)).trans
      rw [Real.rpow_sub hp (s-l) (↑(n+1)),Real.rpow_natCast,div_eq_mul_inv]
      dsimp; exact le_of_eq (by ring)
    · rw [show s - l - ↑(n+1) = s - ↑(l+1) - n by push_cast; ring]
      exact h₂ R hR p trivial

end JointExpansions.AN19.Principal.Quadratic

end


noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal.Quadratic
open AN15 Mixed.Localization
open private jets jets.common jets.mul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private fixedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem compBounds {K O : Set X} {U : Set Y} {g : X → Y} {f : ι → Y → ℂ}
    (hk : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O) (hu : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g O) (hm : Set.MapsTo g O U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (m : ℕ) (hb : jets (g '' K) m f) :
    jets K m (fun i => f i ∘ g) := by
  obtain ⟨C,hC⟩ := jets.common hb
  have hd (l : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ l g x‖ ≤ B := by
    obtain ⟨B,b⟩ := hk.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ l g)
      fun x hx => (((hg.contDiffAt (ho.mem_nhds (hs hx))).iteratedFDeriv_right
        (m := ∞) (by simp)).continuousAt.continuousWithinAt)
    exact ⟨max B 0,le_max_right _ _,fun x hx => (b x hx).trans (le_max_left _ _)⟩
  choose B hB b using hd
  let D := max 1 (∑ j ∈ Finset.range (m+1), B j)
  have hD : 1 ≤ D := le_max_left _ _
  intro n hn
  refine ⟨n.factorial * max C 0 * D ^ n,by have : 0 < D := zero_lt_one.trans_le hD; positivity,?_⟩
  intro i x hx
  rw [← iteratedFDerivWithin_of_isOpen n ho (hs hx)]
  apply norm_iteratedFDerivWithin_comp_le (hf i) hg (by simp)
    hu.uniqueDiffOn ho.uniqueDiffOn hm (hs hx)
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j hu (hm (hs hx))]
    exact (hC i (g x) ⟨x,hx,rfl⟩ j (hj.trans hn)).trans (le_max_left _ _)
  · intro j hj hj'
    rw [iteratedFDerivWithin_of_isOpen j ho (hs hx)]
    apply (b j x hx).trans
    have h : B j ≤ D := (Finset.single_le_sum (f := B) (fun j _ => hB j)
      (Finset.mem_range.mpr (show j < m+1 by omega))).trans (le_max_right _ _)
    exact h.trans (le_self_pow₀ hD (by omega))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ℕ}
  {K : Set (P × E d)} {s : ℝ}

private theorem family_of_jets {f : ι → P × E d → ℂ} (hk : IsCompact K)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, tsupport (f i) ⊆ K)
    (hb : ∀ m, jets K m f) : Family K f := by
  refine ⟨hk,hf,hs,?_⟩
  intro j
  obtain ⟨C,hC,b⟩ := hb j j le_rfl
  refine ⟨C,hC,fun i x => ?_⟩
  by_cases hx : x ∈ K
  · exact b i x hx
  have eq : iteratedFDeriv ℝ j (f i) x = 0 := image_eq_zero_of_notMem_tsupport
    fun h => hx (hs i (tsupport_iteratedFDeriv_subset _ h))
  rw [eq,norm_zero]
  exact hC

variable {O : Set (P × E d)} {U : Set Y} {g : P × E d → Y} {w : P × E d → ℂ}

theorem weighted_smooth (ho : IsOpen O) (hw : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ O) (hg : ContDiffOn ℝ ∞ g O) (hm : Set.MapsTo g O U)
    {f : Y → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun z => w z * f (g z)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport w
  · exact hw.contDiffAt.mul ((hf.comp hg hm).contDiffAt (ho.mem_nhds (hs hx)))
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  exact mul_eq_zero_of_left hz _

theorem weighted_support (w : X → ℂ) (f : X → ℂ) :
    tsupport (fun z => w z * f z) ⊆ tsupport w := by
  apply closure_minimal _ (isClosed_tsupport _)
  exact fun z hz => subset_tsupport _ (fun h => hz (mul_eq_zero_of_left h _))

theorem weightedSymbol (ho : IsOpen O) (hu : IsOpen U) (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hs : tsupport w ⊆ O)
    (hg : ContDiffOn ℝ ∞ g O) (hm : Set.MapsTo g O U)
    {F : ℝ → Y → ℂ} {c : ℕ → Y → ℂ}
    (hf : ∀ R, 1 ≤ R → ContDiffOn ℝ ∞ (F R) U)
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) U)
    (he : PatchExpansion (g '' tsupport w) F s c) :
    SymbolData (tsupport w) s
      (fun l R z => w z * errorTerm F s c l R (g z)) (fun j z => w z * c j (g z)) := by
  have hd (l : ℕ) (R : ℝ) (hR : 1 ≤ R) : ContDiffOn ℝ ∞ (errorTerm F s c l R) U :=
    (hf R hR).sub (ContDiffOn.sum fun j _ => (contDiffOn_const (c := (R ^ (s-j) : ℝ))).smul (hc j))
  have hsm (l R) (hR : 1 ≤ R) := weighted_smooth ho hw hs hg hm (hd l R hR)
  refine ⟨?_,?_,hsm,?_,?_⟩
  · intro l
    apply family_of_jets hk (fun i => weighted_smooth ho hw hs hg hm (hc l))
      (fun _ => weighted_support _ _)
    exact fixedJets hk isOpen_univ (Set.subset_univ _) (weighted_smooth ho hw hs hg hm (hc l)).contDiffOn
  · intro l
    let b := fun r : Scale => (r.val ^ (-(s-l)) : ℝ) • errorTerm F s c l r.val
    have sb (r : Scale) : ContDiffOn ℝ ∞ (b r) U :=
      (contDiffOn_const (c := (r.val ^ (-(s-l)) : ℝ))).smul (hd l r.val r.property)
    have jb (m : ℕ) : jets (g '' tsupport w) m b := by
      intro j _
      obtain ⟨C,hC,bnd⟩ := he.2 l j
      refine ⟨C,hC,fun r x hx => ?_⟩
      obtain ⟨z,hz,rfl⟩ := hx
      have hp := zero_lt_one.trans_le (show 1 ≤ r.val from r.property)
      have h := (hd l r.val r.property).contDiffAt (hu.mem_nhds (hm (hs hz)))
      unfold b
      rw [iteratedFDeriv_const_smul_apply (h.of_le (by simp)),norm_smul,
        Real.norm_of_nonneg (by positivity),Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity),mul_comm]
      exact bnd r.val r.property _ ⟨z,hz,rfl⟩
    have eq : (fun r : Scale => (r.val ^ (-(s-l)) : ℝ) •
        (fun z => w z * errorTerm F s c l r.val (g z))) =
        (fun r z => w z * (b r ∘ g) z) := by
      funext r z; simp [b]; ring
    rw [eq]
    apply family_of_jets hk (fun r => weighted_smooth ho hw hs hg hm (sb r))
      (fun _ => weighted_support _ _)
    intro m
    exact jets.mul (fixedJets hk ho hs hw.contDiffOn m)
      (compBounds hk ho hs hu hg hm sb m (jb m)) ho hs
      (fun _ => hw.contDiffOn) (fun r => (sb r).comp hg hm)
  · intro l R _
    exact HasCompactSupport.of_support_subset_isCompact hk
      ((subset_tsupport _).trans (weighted_support _ _))
  · intro l R _
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,errorTerm,Finset.sum_range_succ,← sub_sub,
      mul_sub,mul_smul_comm]
    abel

theorem weightedExpansion [CompleteSpace P] [LocallyCompactSpace Y]
    (H : Matrix (Fin d) (Fin d) ℝ) (hh : H.IsHermitian) (hd : H.det ≠ 0)
    (ho : IsOpen O) (hu : IsOpen U) (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hs : tsupport w ⊆ O)
    (hg : ContDiffOn ℝ ∞ g O) (hm : Set.MapsTo g O U)
    {F : ℝ → Y → ℂ} {c : ℕ → Y → ℂ}
    (hf : ∀ R, 1 ≤ R → ContDiffOn ℝ ∞ (F R) U)
    (he : ∀ L ⊆ U, IsCompact L → PatchExpansion L F s c) :
    ∃ b, PatchExpansion Set.univ
      (fun R => mean H R (fun z => w z * F R (g z))) s b ∧
      ∀ p, b 0 p = w (p,0) * c 0 (g (p,0)) := by
  have hc (j : ℕ) : ContDiffOn ℝ ∞ (c j) U := by
    intro x hx
    obtain ⟨L,hL,hi,hs⟩ := exists_compact_subset hu hx
    exact (((he L hs hL).1 j).contDiffAt (mem_interior_iff_mem_nhds.mp hi)).contDiffWithinAt
  have hb := weightedSymbol ho hu hw hk hs hg hm hf hc
    (he _ (Set.image_subset_iff.mpr fun _ h => hm (hs h))
      (hk.image_of_continuousOn (hg.continuousOn.mono hs)))
  have e := hb.expansion H hh hd 0
  have eq (R : ℝ) (z : P × E d) : errorTerm F s c 0 R (g z) = F R (g z) := by
    simp [errorTerm]
  simp only [eq,Nat.cast_zero,sub_zero] at e
  exact ⟨_,e,fun p => by simp [convolution,coeff,quadraticOpIterate]⟩

end JointExpansions.AN19.Principal.Quadratic

end

open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal

private theorem smallCut {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {x : Z} {s : Set Z} (hs : s ∈ 𝓝 x) :
    ∃ b : Z → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ s ∧
      ∀ᶠ y in 𝓝 x, b y = 1 := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨b,hb,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_ball (x := x) (ε := r)) (Metric.isClosed_closedBall (x := x) (ε := r/2))
    (Metric.closedBall_subset_ball (by linarith))
  have h : tsupport (Complex.ofRealCLM ∘ b) ⊆ Metric.closedBall x r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply Set.Subset.trans _ Metric.ball_subset_closedBall
    rw [← he]
    exact fun y hy hy' => hy (by simp [show b y = 0 from hy'])
  exact ⟨_,Complex.ofRealCLM.contDiff.comp hb,
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) h,h.trans sub,
    Filter.Eventually.mono (Metric.closedBall_mem_nhds x (half_pos hr))
      fun y hy => by simp [(h1 y).mp hy]⟩

private theorem smoothDet {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] : ContDiff ℝ ∞ (fun A : Z →L[ℝ] Z => A.det) := by
  classical
  let b := Module.finBasis ℝ Z
  change ContDiff ℝ ∞ (fun A : Z →L[ℝ] Z => LinearMap.det A.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply, LinearMap.toMatrix_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiff_const.mul
  generalize (Finset.univ : Finset (Fin (Module.finrank ℝ Z))) = s
  induction s using Finset.induction_on with
  | empty => simp; exact contDiff_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    apply ContDiff.mul _ ih
    exact (b.coord (σ j)).toContinuousLinearMap.contDiff.comp
      (contDiff_id.clm_apply (contDiff_const (c := b j)))

private theorem smoothJac {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {X : P × Z → Z} {z : P × Z} (h : ContDiffAt ℝ ∞ X z) :
    ContDiffAt ℝ ∞ (fun y : P × Z => (fderiv ℝ (fun v => X (y.1,v)) y.2).det) z := by
  have e : ContDiffAt ℝ ∞ (Function.uncurry (fun y : P × Z => fun v => X (y.1,v))) (z,z.2) :=
    h.comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact smoothDet.contDiffAt.comp z (e.fderiv contDiffAt_snd (by simp))
open Conversion Mixed.Localization
variable {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
  {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
  {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N}

private theorem shiftPatch {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Set X} (ho : IsOpen V) {F G : ℝ → X → ℂ} {s t : ℝ} {A : ℂ}
    {c : ℕ → X → ℂ} (h : PatchExpansion Set.univ F s c)
    (hf : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (F R))
    (he : ∀ R : ℝ, 1 ≤ R → ∀ x ∈ V, G R x = (R ^ t : ℝ) • (A * F R x)) :
    PatchExpansion V G (s+t) (fun n x => A * c n x) := by
  refine ⟨fun n => contDiffOn_const.mul ((h.1 n).mono (Set.subset_univ _)),?_⟩
  intro l j
  obtain ⟨C,hC,hb⟩ := h.2 l j
  refine ⟨‖A‖ * C,by positivity,?_⟩
  intro R hr x hx
  have hp := zero_lt_one.trans_le hr
  have eq : errorTerm G (s+t) (fun n x => A * c n x) l R =ᶠ[𝓝 x]
      (R ^ t : ℝ) • (A • errorTerm F s c l R) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [errorTerm,Pi.smul_apply,he R hr y hy,smul_eq_mul,mul_sub,Finset.mul_sum,smul_sub,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [show s+t-n = t+(s-n) by ring, Real.rpow_add hp, mul_smul, mul_smul_comm]
  have hd : ContDiff ℝ ∞ (errorTerm F s c l R) :=
    (hf R hr).sub (ContDiff.sum fun n _ =>
      (contDiff_const (c := (R ^ (s - n) : ℝ))).smul (contDiffOn_univ.mp (h.1 n)))
  have hd' : ContDiff ℝ ∞ (A • errorTerm F s c l R) := contDiff_const.smul hd
  unfold jetNorm
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (hd'.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by simp)),
    norm_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hb R hr x trivial) (norm_nonneg A)) (Real.rpow_nonneg hp.le t)).trans
  rw [show s+t-l = t+(s-l) by ring, Real.rpow_add hp]
  exact le_of_eq (by ring)

private theorem leadLimit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {F : ℝ → X → ℂ} {s : ℝ} {d : ℕ → X → ℂ}
    (he : PatchExpansion {x} F s d) :
    Tendsto (fun R : ℝ => (R ^ (-s) : ℝ) • F R x) atTop (𝓝 (d 0 x)) := by
  obtain ⟨C,_,hC⟩ := he.2 1 0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (C/ε)] with R hR hεR
  have hr := zero_lt_one.trans_le hR
  have e := hC R hR x (Set.mem_singleton x)
  simp only [jetNorm,norm_iteratedFDeriv_zero,Nat.cast_one] at e
  rw [dist_eq_norm]
  calc
    _ = ‖(R ^ (-s) : ℝ) • errorTerm F s d 1 R x‖ := by
      simp only [errorTerm,Finset.sum_range_one,Nat.cast_zero,sub_zero,smul_sub,smul_smul,← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero,one_smul]
    _ ≤ R ^ (-s) * (C * R ^ (s - 1)) := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left e (by positivity)
    _ = C/R := by
      rw [mul_left_comm,← Real.rpow_add hr,show -s+(s-1) = -1 by ring,
        Real.rpow_neg_one,div_eq_mul_inv]
    _ < ε := (div_lt_iff₀ hr).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hεR)

open Quadratic
private noncomputable def principalFactor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℂ :=
  Complex.exp (Complex.I * π * ↑(AN15.hessianSignature A) / 4) / ↑(Real.sqrt |A.det|)

private theorem normalize (i k N : ℕ) (A : Matrix (Fin (k+N)) (Fin (k+N)) ℝ)
    (hd : A.det ≠ 0) {R : ℝ} (hr : 0 < R) (b : ℂ) :
    phaseFactor (i+k) N * ↑(R ^ N) / (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k) * b =
      (R ^ (((N:ℝ)-k)/2) : ℝ) • (principalFactor A * (b / factor A R)) := by
  have hp : 0 < 2 * π := by positivity
  have h : phaseFactor (i+k) N * ↑(R ^ N) /
      (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k) * factor A R =
      ↑(R ^ (((N:ℝ)-k)/2) : ℝ) * principalFactor A := by
    have e : (R ^ N : ℝ) * ((2 * π / R) ^ (((k+N:ℕ):ℝ) / 2)) =
        R ^ (((N:ℝ)-k)/2) * (2 * π) ^ (((N:ℝ)+k)/2) := by
      rw [Real.div_rpow hp.le hr.le, ← Real.rpow_natCast R N, Nat.cast_add,
        ← mul_div_assoc, mul_div_right_comm, ← Real.rpow_sub hr,add_comm (k:ℝ)]
      congr 2
      ring
    have hz : phaseFactor (i+k) N ≠ 0 := by unfold phaseFactor; exact_mod_cast (by positivity : (2 * π : ℝ) ^ (-(N:ℝ)/2-((↑(i+k):ℝ))/4) ≠ 0)
    rw [← stationaryConstant, factor,principalFactor]
    push_cast at *
    have ec := congrArg Complex.ofReal e
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at ec
    have hp' : (↑((2 * π : ℝ) ^ (((N:ℝ)+k)/2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd' : (↑(Real.sqrt |A.det|) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
    rw [ec,mul_comm]
  rw [Complex.real_smul,← mul_assoc,← h, mul_assoc,mul_div_cancel₀ _ (factor_ne A hd hr)]

private theorem weightedNear (ha : phaseRepresentation U Ω φ m a K)
    (a₀ : Space i k N → ℂ)
    (hl : ∀ q ∈ Ω, Tendsto (fun r : ℝ =>
      (r ^ (-phaseOrder (i+k) N m) : ℝ) • a (q.1,r • q.2)) atTop (𝓝 (a₀ q)))
    {p : Base i k} (hq : Q p ∈ Ω)
    {A : Matrix (Fin (k+N)) (Fin (k+N)) ℝ} (hh : A.IsHermitian) (hd : A.det ≠ 0)
    {O : Set (Base i k × E (k+N))} (ho : IsOpen O)
    {g : Base i k × E (k+N) → Space i k N} (hg : ContDiffOn ℝ ∞ g O)
    (hm : Set.MapsTo g O Ω) (eg : g (p,0) = Q p)
    {w : Base i k × E (k+N) → ℂ} (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    (hs : tsupport w ⊆ O) (ew : w (p,0) = 1)
    {V : Set (Base i k)} (hv : IsOpen V) {G : ℝ → Base i k → ℂ}
    (eq : ∀ R : ℝ, 1 ≤ R → ∀ q ∈ V, G R q =
      phaseFactor (i+k) N * ↑(R ^ N) / (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k) *
      ∫ y, Complex.exp (Complex.I * R * ↑(dot y (A.toEuclideanLin y)) / 2) *
        (w (q,y) * a ((g (q,y)).1,R • (g (q,y)).2))) :
    ∃ d, PatchExpansion V G (Reduction.order (phaseOrder (i+k) N m) N k 0) d ∧
      d 0 p = principalFactor A * a₀ (Q p) := by
  have hc := ha.2.2.2.1
  have dim : Module.finrank ℝ (Base i k) = i+k := by rw [Module.finrank_prod]; simp [E]
  rw [dim] at hc
  obtain ⟨c,he⟩ := inputExpansion hc
  let F := fun (R : ℝ) (q : Space i k N) => a (q.1,R • q.2)
  let L := (U : Set (Base i k)) ×ˢ {t : E N | t ≠ 0}
  have hu : IsOpen L := U.isOpen.prod isClosed_singleton.isOpen_compl
  have sub : Ω ⊆ L := fun q h => ⟨(ha.1 h).1,(ha.2.1.1.1.2 q h).1⟩
  have hf (R : ℝ) (_ : 1 ≤ R) : ContDiffOn ℝ ∞ (F R) L :=
    hc.1.1.comp (f := fun q : Space i k N => (q.1,R • q.2))
      (by fun_prop) (fun _ h => ⟨h.1,trivial⟩)
  have hm' : Set.MapsTo g O L := fun _ h => sub (hm h)
  obtain ⟨b,hb,eb⟩ := weightedExpansion A hh hd ho hu hw hk hs hg hm' hf he
  have hsmooth (R : ℝ) (hr : 1 ≤ R) :=
    mean_smooth A (weighted_smooth ho hw hs hg hm' (hf R hr)) hk.mul_right R
  have ec : c 0 (Q p) = a₀ (Q p) :=
    tendsto_nhds_unique (leadLimit (he _ (Set.singleton_subset_iff.mpr (sub hq))
      isCompact_singleton)) (hl _ hq)
  unfold Reduction.order
  rw [Nat.cast_zero,add_zero]
  refine ⟨_,shiftPatch (A := principalFactor A) hv hb hsmooth ?_,?_⟩
  · intro R hr q hq'
    rw [eq R hr q hq',normalize i k N A hd (zero_lt_one.trans_le hr)]
    rfl
  · rw [eb,eg,ew,one_mul,ec]

private theorem originalCut (hc : Chart Ω φ χ W Q) (hφ : IsPhase Ω φ)
    {p : Base i k} (hp : p ∈ W)
    {X Y : Base i k × (E k × E N) → E k × E N}
    (hy : ContinuousAt Y (p,0)) (ey : Y (p,0) = 0)
    (hl : ∀ᶠ z in 𝓝 (p,(0:E k × E N)), X (z.1,Y z) = z.2)
    {V : Set (E k × E N)} (hv : IsOpen V) (hz : 0 ∈ V)
    {γ : Base i k × E (k+N) → ℂ} (hγ : ∀ᶠ z in 𝓝 (p,(0:E (k+N))), γ z = 1) :
    ∃ β, Admissible Ω W β ∧ (∀ᶠ z in 𝓝 (p,center Q p), β z = 1) ∧
      ∀ q u, β (q,center Q q + u) ≠ 0 →
      χ (slicePoint q.1 (center Q q + u)).1 = 1 ∧ Y (q,u) ∈ V ∧
      X (q,Y (q,u)) = u ∧ γ (q,(split k N).symm (Y (q,u))) = 1 := by
  let C := fun z : Base i k × (E k × E N) => (z.1,z.2 - center Q z.1)
  let B := fun z : Base i k × (E k × E N) => slicePoint z.1.1 z.2
  let x := (p,center Q p)
  have tc : Tendsto C (𝓝 x) (𝓝 (p,0)) := by
    have hq : ContinuousAt (Q ∘ Prod.fst) x := (hc.2.1.continuousOn.continuousAt (hc.1.1.mem_nhds hp)).comp
      (continuousAt_fst (p := x))
    have ht : ContinuousAt C x :=
      continuousAt_fst.prodMk (continuousAt_snd.sub (hq.fst.snd.prodMk hq.snd))
    simpa [x,C] using ht.tendsto
  have ty : Tendsto (Y ∘ C) (𝓝 x) (𝓝 0) := by
    have t := hy.tendsto
    rw [ey] at t
    exact t.comp tc
  have tg : Tendsto (fun z => (z.1,(split k N).symm (Y (C z)))) (𝓝 x) (𝓝 (p,0)) := by
    have t := (split k N).symm.continuous.continuousAt.tendsto.comp ty
    rw [map_zero] at t
    exact continuousAt_fst.tendsto.prodMk_nhds t
  have tb : Tendsto B (𝓝 x) (𝓝 (Q p)) := by
    rw [← hc.centerPoint hp]
    exact (show Continuous B by unfold B slicePoint; fun_prop).continuousAt.tendsto
  have h := hc.2.2.1 _ hp
  have hs := (continuousAt_fst.tendsto (x := x) |>.eventually (hc.1.1.mem_nhds hp)).and
    ((tb.eventually (hφ.1.1.mem_nhds h.1.1)).and
    (((continuousAt_fst.tendsto.comp tb).eventually h.2.2.2.2).and ((ty.eventually (hv.mem_nhds hz)).and
      ((tc.eventually hl).and (tg.eventually hγ)))))
  obtain ⟨β,hb,hk,hs',e⟩ := smallCut hs
  refine ⟨β,⟨hb,hk,fun z h => ⟨(hs' h).1,(hs' h).2.1⟩⟩,e,?_⟩
  intro q u hu
  have hh := (hs' (subset_tsupport β hu)).2.2
  simp only [B,Function.comp_apply,C,add_sub_cancel_left] at hh
  exact hh

set_option maxHeartbeats 1500000 in
theorem stationaryContribution_conditional (conv : Conversion.Expected.conversion)
    (st : SliceExpected.stationary) (val : SliceExpected.value) :
    Expected.stationaryContribution := by
  intro i k N U Ω φ a K m ha χ W Q hc a₀ hl p hp
  have hφ := ha.2.1
  obtain ⟨Y,X,D,V,ho,hp',hs,hv,hz,x0,j0,hx,y0,hy,left,right,det0,intEq⟩ :=
    hc.localIntegral val st hφ conv hp
  let A := normalMatrix φ (Q p)
  obtain ⟨hh,ed,hd,es⟩ := hc.normalMatrix_data st hφ conv hp
  let S := fun z : Base i k × E (k+N) => (z.1,split k N z.2)
  let T := fun z => center Q z.1 + X (S z)
  let g := fun z => slicePoint z.1.1 (T z)
  let J := fun z : Base i k × (E k × E N) =>
    (fderiv ℝ (fun w => X (z.1,w)) z.2).det
  let L := S ⁻¹' (D ×ˢ V)
  have hS : ContDiff ℝ ∞ S := contDiff_fst.prodMk ((split k N).contDiff.comp contDiff_snd)
  have hL : IsOpen L := (ho.prod hv).preimage hS.continuous
  have pL : (p,0) ∈ L := ⟨hp',by simpa [S] using hz⟩
  have ht : ContDiffOn ℝ ∞ T L := by
    have hq := hc.2.1.comp (contDiff_fst.contDiffOn (s := L)) (fun z h => hs h.1)
    exact (hq.fst.snd.prodMk hq.snd).add (hx.comp hS.contDiffOn (fun _ h => h))
  have hg : ContDiffOn ℝ ∞ g L :=
    (contDiff_fst.fst.contDiffOn.prodMk ht.fst).prodMk ht.snd
  have eg : g (p,0) = Q p := by simp only [g,T,S,map_zero,x0,add_zero,hc.centerPoint hp]
  have hj : ContDiffOn ℝ ∞ (J ∘ S) L := by
    apply ContDiffOn.comp _ hS.contDiffOn (show Set.MapsTo S L (D ×ˢ V) from fun _ h => h)
    exact fun z h => (smoothJac (hx.contDiffAt ((ho.prod hv).mem_nhds h))).contDiffWithinAt
  have he : (J ∘ S) (p,0) = 1 := by simp only [Function.comp_apply,S,map_zero]; exact det0
  have hq := (hc.2.2.1 _ hp).1.1
  have hn := hL.mem_nhds pL
  have hm : ∀ᶠ z in 𝓝 (p,(0:E (k+N))), z ∈ L ∧ g z ∈ Ω ∧ 0 < J (S z) := by
    exact (hL.eventually_mem pL).and
      (((hg.contDiffAt hn).continuousAt.eventually (hφ.1.1.1.mem_nhds (eg.symm ▸ hq))).and
      ((hj.contDiffAt hn).continuousAt.eventually (Ioi_mem_nhds (by rw [he]; norm_num))))
  obtain ⟨O,hO,hopen,hpO⟩ := mem_nhds_iff.mp hm
  obtain ⟨γ,hγ,kγ,sγ,eγ⟩ := smallCut (hopen.mem_nhds hpO)
  obtain ⟨β,hβ,eβ,beta⟩ := originalCut hc hφ.1 hp hy y0 left hv hz eγ
  let w := fun z => γ z * (↑|J (S z)| * β (z.1,T z))
  have hw : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport γ
    · have h := hO (sγ hz)
      have nz := hL.mem_nhds h.1
      exact hγ.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((hj.contDiffAt nz).congr_of_eventuallyEq (f₁ := fun y => |J (S y)|)
          ((hopen.eventually_mem (sγ hz)).mono fun y hy => abs_of_pos (hO hy).2.2))).mul
          (hβ.1.contDiffAt.comp z (contDiffAt_fst.prodMk (ht.contDiffAt nz))))
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      exact mul_eq_zero_of_left hy _
  have ew : w (p,0) = 1 := by
    have ej : J (S (p,0)) = 1 := he
    simp only [w,eγ.self_of_nhds,ej,abs_one,Complex.ofReal_one,one_mul]
    simp only [T,S,map_zero,x0,add_zero,eβ.self_of_nhds]
  refine ⟨β,hβ,eβ,D,ho,hp',hs,?_⟩
  have hresult := weightedNear ha a₀ hl hq hh hd hopen
    (hg.mono (fun _ h => (hO h).1)) (fun _ h => (hO h).2.1) eg hw kγ.mul_right
    ((weighted_support γ _).trans sγ) ew ho (G := near φ a χ Q β)
  suffices eq : _ by
    obtain ⟨d,h,heq⟩ := hresult eq
    refine ⟨d,h,?_⟩
    rw [heq,principalFactor,ed,es]
    ring
  intro R hr q hqd
  unfold near
  congr 1
  let f := fun u : E k × E N => β (q,center Q q + u) *
    χ (slicePoint q.1 (center Q q + u)).1 *
    a ((slicePoint q.1 (center Q q + u)).1,R • (center Q q + u).2)
  let B := (fun v => X (q,v)) '' V
  rw [← integral_add_left_eq_self _ (center Q q)]
  calc
    _ = ∫ u in B, Complex.exp (Complex.I * R *
        ↑(centeredPhase φ Q q u - generating Q q)) * f u ∂(volume.prod volume) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · apply integral_congr_ae
        filter_upwards with u
        simp only [centeredPhase,f,mul_assoc]
      intro u hu
      have ez : β (q,center Q q + u) = 0 := by
        by_contra h
        obtain ⟨_,hv',ex,_⟩ := beta q u h
        exact hu ⟨_,hv',ex⟩
      simp [f,ez]
    _ = _ := by
      rw [intEq q hqd R f]
      symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := (split k N) ⁻¹' V) (μ := volume) (f := fun y =>
          Complex.exp (Complex.I * R * ↑(dot y (A.toEuclideanLin y)) / 2) *
            (w (q,y) * a ((g (q,y)).1,R • (g (q,y)).2)))]
      · apply setIntegral_congr_fun (hv.preimage (split k N).continuous).measurableSet
        intro y hy'
        have ee : Complex.I * R *
            ↑((1/2:ℝ) * dot y (A.toEuclideanLin y)) =
            Complex.I * R * ↑(dot y (A.toEuclideanLin y)) / 2 := by push_cast; ring
        dsimp only
        rw [ee]
        congr 1
        by_cases hb : β (q,center Q q + X (q,split k N y)) = 0
        · simp only [w,g,T,S,f,hb,mul_zero,zero_mul,smul_zero]
        obtain ⟨ec,_,_,eg'⟩ := beta q _ hb
        rw [right q hqd _ hy',(split k N).symm_apply_apply] at eg'
        simp only [w,g,T,S,f,eg',ec,one_mul,Complex.real_smul,jacWeight,J,mul_assoc]
        rfl
      intro y hy'
      have eg' : γ (q,y) = 0 := by
        by_contra hh'
        exact hy' (hO (sγ (subset_tsupport γ hh'))).1.2
      simp [w,eg']

end JointExpansions.AN19.Principal

theorem _root_.«JointExpansions».«AN19».«Principal».«stationaryContribution» : _root_.«JointExpansions».«AN19».«Principal».«Expected».«stationaryContribution» :=
  @_root_.«JointExpansions».«AN19».«Principal».«stationaryContribution_conditional» (@_root_.«JointExpansions».«AN19».«Conversion».«conversion») (@_root_.«JointExpansions».«AN19».«Principal».«Chart».«stationary») (@_root_.«JointExpansions».«AN19».«Principal».«Chart».«value»)
