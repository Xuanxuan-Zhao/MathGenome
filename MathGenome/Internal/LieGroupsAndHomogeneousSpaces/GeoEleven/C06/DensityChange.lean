import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityMeasure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityChange
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Filter Module MeasureTheory
open scoped ContDiff Manifold ENNReal Topology Function

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace GeoEleven

open private coordinateAbsDet_same coordinateAbsDet_comp coordinateAbsDet_id_self
  coordinateAbsDet_eq_zero_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs

noncomputable abbrev pullbackDensity := @Specs.GeoEleven.DensityChange.pullbackDensity

theorem absJacobian_comp : Specs.GeoEleven.DensityChange.absJacobian_compType := by
  intro E F G M N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h k f g d u v x hd hu hf hg
  classical
  let b := (Module.finBasis ℝ E).map (tangentSpaceCastModel 𝓘(ℝ, E) x).symm.toLinearEquiv
  let c := (Module.finBasisOfFinrankEq ℝ F h.symm).map
    (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm.toLinearEquiv
  let a := (Module.finBasisOfFinrankEq ℝ G (h.trans k).symm).map
    (tangentSpaceCastModel 𝓘(ℝ, G) (g (f x))).symm.toLinearEquiv
  rw [absJacobian_apply (h.trans k) (g ∘ f) d v hd x b a (Equiv.refl _),
    absJacobian_apply k g u v hu (f x) c a (Equiv.refl _),
    absJacobian_apply h f d u hd x b c (Equiv.refl _)]
  rw [mfderiv_comp x hg hf]
  dsimp only [Function.comp_apply]
  have hr := coordinateAbsDet_comp b c a (Equiv.refl _) (Equiv.refl _)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) g (f x)).toLinearMap
  rw [Equiv.refl_trans] at hr
  erw [hr]
  change (v (g (f x))).val a * (_ * _) / (d x).val b = _
  field_simp [ne_of_gt (hd x b), ne_of_gt (hu (f x) c)]


theorem pullbackDensity_apply : Specs.GeoEleven.DensityChange.pullbackDensity_applyType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ h f s hf d u hd x ι _ b
  classical
  let A := (hf x.1 x.2).choose
  have hA : A.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x.1 :=
    (hf x.1 x.2).choose_spec
  change (u (f x.1)).val (b.map A.toLinearEquiv) = _
  erw [absJacobian_apply h f d u hd x.1 b (b.map A.toLinearEquiv) (Equiv.refl _), ← hA,
    coordinateAbsDet_same]
  have hmat : LinearMap.toMatrix b (b.map A.toLinearEquiv) A.toLinearMap = 1 := by
    classical
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    change ((b.map A.toLinearEquiv).repr ((b.map A.toLinearEquiv) j)) i = _
    rw [Basis.repr_self_apply, Matrix.one_apply, eq_comm (a := j)]
  erw [hmat, Matrix.det_one, abs_one, mul_one, div_mul_cancel₀ _ (ne_of_gt (hd x.1 b))]

theorem pullbackDensity_positive :
    Specs.GeoEleven.DensityChange.pullbackDensity_positiveType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ f s hf u hu x ι _ b
  exact hu (f x.1) (b.map (hf x.1 x.2).choose.toLinearEquiv)

theorem isInvertible_mfderiv_openDiffeomorph :
    Specs.GeoEleven.DensityChange.isInvertible_mfderiv_openDiffeomorphType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ f hf hg x hx
  have hm : f.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) :=
    ⟨hf.mdifferentiableOn (by simp), hg.mdifferentiableOn (by simp)⟩
  exact ⟨hm.mfderiv hx, rfl⟩

section Charts

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "𝕀" => 𝓘(ℝ, E)
local notation "𝕁" => 𝓘(ℝ, F)
local notation "φ" => extChartAt 𝕀
local notation "ψ" => extChartAt 𝕁

private noncomputable def chartMap (A : F ≃L[ℝ] E) (f : M → N) (p : M) (q : N) : E → E :=
  A ∘ ψ q ∘ f ∘ (φ p).symm

private noncomputable def chartPatch (f : M → N) (s : Set M) (p : M) (q : N) : Set M :=
  (φ p).source ∩ (s ∩ f ⁻¹' (ψ q).source)

private theorem chartPatch_open {f : M → N} {s : Set M} (hs : IsOpen s)
    (hf : ContinuousOn f s) (p : M) (q : N) : IsOpen (chartPatch (E := E) (F := F) f s p q) :=
  (isOpen_extChartAt_source (I := 𝕀) p).inter
    (hf.isOpen_inter_preimage hs (isOpen_extChartAt_source (I := 𝕁) q))

private theorem chartMap_contDiffAt {A : F ≃L[ℝ] E} {f : M → N} {p : M} {q : N} {x : M}
    (hp : x ∈ (φ p).source) (hq : f x ∈ (ψ q).source)
    (hf : ContMDiffAt 𝕀 𝕁 ∞ f x) :
    ContDiffAt ℝ ∞ (chartMap A f p q) ((φ p) x) := by
  have hy := (φ p).map_source hp
  have hi := (contMDiffOn_extChartAt_symm (I := 𝕀) (n := ∞) p _ hy).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hy)
  have ho := (contMDiffOn_extChartAt (I := 𝕁) (n := ∞) (x := q) _ (by simpa using hq)).contMDiffAt
    (by simpa using (isOpen_extChartAt_source (I := 𝕁) q).mem_nhds hq)
  have hA : ContMDiffAt 𝕁 𝕀 ∞ A ((ψ q) (f x)) :=
    contMDiffAt_iff_contDiffAt.mpr A.toContinuousLinearMap.contDiff.contDiffAt
  exact contMDiffAt_iff_contDiffAt.mp
    (((hA.comp _ ho).comp _ hf).comp_of_eq hi ((φ p).left_inv hp))

private theorem chartMap_det {ι : Type} [Fintype ι] (b : Basis ι ℝ E) (c : Basis ι ℝ F)
    (A : F ≃L[ℝ] E) (hA : ∀ i, A (c i) = b i)
    {f : M → N} {p : M} {q : N} {x : M}
    (hp : x ∈ (φ p).source) (hq : f x ∈ (ψ q).source)
    (hf : ContMDiffAt 𝕀 𝕁 ∞ f x) :
    coordinateAbsDet (DensityField.chartFrame 𝕀 b hp) (DensityField.chartFrame 𝕁 c hq)
        (Equiv.refl ι) (mfderiv 𝕀 𝕁 f x).toLinearMap =
      |(fderiv ℝ (chartMap A f p q) ((φ p) x)).det| := by
  classical
  let L := mfderiv 𝕀 𝕁 f x
  let b' := DensityField.chartFrame 𝕀 b hp
  let c' := DensityField.chartFrame 𝕁 c hq
  have hψ := mdifferentiableAt_extChartAt (I := 𝕁) (x := q) (y := f x) (by simpa using hq)
  have hφ := mdifferentiableAt_extChartAt (I := 𝕀) (x := p) (y := x) (by simpa using hp)
  have hm := hf.mdifferentiableAt (by simp)
  have hA' : MDifferentiableAt 𝕁 𝕀 A ((ψ q) (f x)) :=
    mdifferentiableAt_iff_differentiableAt.mpr A.differentiableAt
  have ht : MDifferentiableAt 𝕀 𝕀 (chartMap A f p q) ((φ p) x) :=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((chartMap_contDiffAt (A := A) hp hq hf).differentiableAt (by simp))
  have heq : chartMap A f p q ∘ (φ p) =ᶠ[𝓝 x] A ∘ (ψ q) ∘ f :=
    eventuallyEq_of_mem ((isOpen_extChartAt_source p).mem_nhds hp)
      (fun y hy => congrArg (fun z => A ((ψ q) (f z))) ((φ p).left_inv hy))
  have heq' : mvfderiv 𝕀 (chartMap A f p q ∘ (φ p)) x =
      mvfderiv 𝕀 (A ∘ (ψ q) ∘ f) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hrepr : c'.repr.toLinearMap =
      c.repr.toLinearMap.comp (mvfderiv 𝕁 (ψ q) (f x)).toLinearMap := by
    apply c'.ext
    intro i
    change c'.repr (c' i) = c.repr (mvfderiv 𝕁 (ψ q) (f x) (c' i))
    rw [DensityField.mvfderiv_chartFrame, Basis.repr_self, Basis.repr_self]
  have hreprA : b.repr.toLinearMap.comp A.toLinearMap = c.repr.toLinearMap := by
    apply c.ext
    intro i
    change b.repr (A (c i)) = c.repr (c i)
    rw [hA, Basis.repr_self, Basis.repr_self]
  have hframe (i : ι) :
      fderiv ℝ (chartMap A f p q) ((φ p) x) (b i) =
        A (mvfderiv 𝕁 (ψ q) (f x) (L (b' i))) := by
    have hh := mvfderiv_comp_apply x ht hφ (b' i)
    rw [heq', mvfderiv_eq_fderiv] at hh
    have hi : (mfderiv 𝕀 𝕀 (φ p) x) (b' i) =
        (tangentSpaceCastModel 𝕀 ((φ p) x)).symm (b i) :=
      DensityField.mvfderiv_chartFrame b hp i
    rw [ContinuousLinearMap.comp_apply, hi] at hh
    have hh' := mvfderiv_comp_apply x hA' (hψ.comp x hm) (b' i)
    have ha (y : F) : fderiv ℝ (A : F → E) y = A.toContinuousLinearMap :=
      A.toContinuousLinearMap.fderiv
    rw [mvfderiv_eq_fderiv, ha, mfderiv_comp x hψ hm, ContinuousLinearMap.comp_apply] at hh'
    exact hh.symm.trans hh'
  change Specs.GeoEleven.DensityDefs.coordinateAbsDet b' c' (Equiv.refl ι) L.toLinearMap = _
  rw [coordinateAbsDet_same]
  change |(LinearMap.toMatrix b' c' L.toLinearMap).det| =
    |LinearMap.det (fderiv ℝ (chartMap A f p q) ((φ p) x)).toLinearMap|
  rw [← LinearMap.det_toMatrix b]
  congr 2
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change c'.repr (L (b' j)) i = b.repr (fderiv ℝ (chartMap A f p q) ((φ p) x) (b j)) i
  rw [hframe]
  exact congrArg (fun l : ι →₀ ℝ => l i)
    ((DFunLike.congr_fun hrepr _).trans (DFunLike.congr_fun hreprA _).symm)


private theorem chartCoefficient_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : DensityField (M := N) 𝕁) (b : Basis ι ℝ F) (e : ι ≃ κ) (q : N) :
    DensityField.chartCoefficient 𝕁 u (b.reindex e) q =
      DensityField.chartCoefficient 𝕁 u b q := by
  classical
  funext y
  by_cases hy : y ∈ (ψ q).source
  · rw [DensityField.chartCoefficient_of_mem u (b.reindex e) hy,
      DensityField.chartCoefficient_of_mem u b hy]
    have h : DensityField.chartFrame 𝕁 (b.reindex e) hy =
        (DensityField.chartFrame 𝕁 b hy).reindex e := by
      ext i
      simp [DensityField.chartFrame, Specs.GeoEleven.DensityDefs.chartFrameValue]
    rw [h]
    exact (u y).property.reindex _ _
  · have hn : y ∉ (chartAt F q).source := by simpa using hy
    simp [DensityField.chartCoefficient, Specs.GeoEleven.DensityDefs.chartCoefficientValue, hn]

private theorem absJacobian_chart {ι : Type} [Fintype ι]
    (h : finrank ℝ E = finrank ℝ F)
    (b : Basis ι ℝ E) (c : Basis ι ℝ F) (A : F ≃L[ℝ] E) (hA : ∀ i, A (c i) = b i)
    {f : M → N} (d : DensityField (M := M) 𝕀) (u : DensityField (M := N) 𝕁)
    (hd : DensityField.IsPositive 𝕀 d) {p : M} {q : N} {x : M}
    (hp : x ∈ (φ p).source) (hq : f x ∈ (ψ q).source)
    (hf : ContMDiffAt 𝕀 𝕁 ∞ f x) :
    absJacobian 𝕀 𝕁 h f d u x =
      DensityField.chartCoefficient 𝕁 u c q (f x) *
        |(fderiv ℝ (chartMap A f p q) ((φ p) x)).det| /
      DensityField.chartCoefficient 𝕀 d b p x := by
  change Specs.GeoEleven.DensityDefs.absJacobianValue 𝕀 𝕁 h f d u x = _
  erw [absJacobian_apply h f d u hd x (DensityField.chartFrame 𝕀 b hp)
    (DensityField.chartFrame 𝕁 c hq) (Equiv.refl ι),
    DensityField.chartCoefficient_of_mem u c hq, DensityField.chartCoefficient_of_mem d b hp]
  exact congrArg (fun a : ℝ => (u (f x)).val (DensityField.chartFrame 𝕁 c hq) * a /
    (d x).val (DensityField.chartFrame 𝕀 b hp)) (chartMap_det b c A hA hp hq hf)

theorem absJacobian_continuousOn :
    Specs.GeoEleven.DensityChange.absJacobian_continuousOnStatement (E := E) (F := F) (M := M) (N := N) := by
  intro h f s d u hs hf hd hu hdp _
  classical
  let b := Module.finBasis ℝ E
  let c := Module.finBasisOfFinrankEq ℝ F h.symm
  let A := (c.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hA : ∀ i, A (c i) = b i := fun i => by simp [A, Basis.equiv_apply]
  intro x hx
  let S := chartPatch (E := E) (F := F) f s x (f x)
  have hS : IsOpen S := chartPatch_open hs hf.continuousOn x (f x)
  have hxS : x ∈ S := ⟨mem_extChartAt_source x, hx, mem_extChartAt_source (f x)⟩
  suffices hlocal : ContinuousOn (absJacobian 𝕀 𝕁 h f d u) S from
    (hlocal x hxS).continuousAt (hS.mem_nhds hxS) |>.continuousWithinAt
  have hc : ContinuousOn (DensityField.chartCoefficient 𝕁 u c (f x)) (ψ (f x)).source := by
    unfold c Module.finBasisOfFinrankEq
    rw [chartCoefficient_reindex]
    exact (hu (f x)).continuousOn
  have hsub : S ⊆ s := fun _ hy => hy.2.1
  have hm : ContinuousOn (DensityField.chartCoefficient 𝕀 d b x) S :=
    (hd x).continuousOn.mono fun _ hy => hy.1
  have hn := hc.comp (hf.continuousOn.mono hsub) (fun _ hy => hy.2.2)
  have hdet : ContinuousOn (fun z => |(fderiv ℝ (chartMap A f x (f x)) ((φ x) z)).det|) S := by
    intro z hz
    have hT := chartMap_contDiffAt (A := A) hz.1 hz.2.2
      ((hf z hz.2.1).contMDiffAt (hs.mem_nhds hz.2.1))
    have hD := continuous_abs.continuousAt.comp
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        (hT.continuousAt_fderiv (by simp)))
    exact (hD.comp ((continuousOn_extChartAt (I := 𝕀) x z hz.1).continuousAt
      ((isOpen_extChartAt_source x).mem_nhds hz.1))).continuousWithinAt
  refine ((hn.mul hdet).div hm (fun z hz => ?_)).congr (fun z hz => ?_)
  · rw [DensityField.chartCoefficient_of_mem d b hz.1]
    exact ne_of_gt (hdp z _)
  · exact absJacobian_chart h b c A hA d u hdp hz.1 hz.2.2
      ((hf z hz.2.1).contMDiffAt (hs.mem_nhds hz.2.1))


private theorem pullbackDensity_chart {ι : Type} [Fintype ι]
    (b : Basis ι ℝ E) (c : Basis ι ℝ F) (A : F ≃L[ℝ] E) (hA : ∀ i, A (c i) = b i)
    {f : M → N} {s : Set M} (hi : ∀ x ∈ s, (mfderiv 𝕀 𝕁 f x).IsInvertible)
    (u : DensityField (M := N) 𝕁) (v : DensityField (M := M) 𝕀)
    (hv : ∀ x : s, v x.1 = pullbackDensity f s hi u x)
    {p : M} {q : N} {x : M} (hx : x ∈ s)
    (hp : x ∈ (φ p).source) (hq : f x ∈ (ψ q).source)
    (hf : ContMDiffAt 𝕀 𝕁 ∞ f x) :
    DensityField.chartCoefficient 𝕀 v b p x =
      |(fderiv ℝ (chartMap A f p q) ((φ p) x)).det| *
        DensityField.chartCoefficient 𝕁 u c q (f x) := by
  classical
  let B := (hi x hx).choose
  let b' := DensityField.chartFrame 𝕀 b hp
  let c' := DensityField.chartFrame 𝕁 c hq
  have hB : B.toContinuousLinearMap = mfderiv 𝕀 𝕁 f x := (hi x hx).choose_spec
  rw [DensityField.chartCoefficient_of_mem v b hp, DensityField.chartCoefficient_of_mem u c hq]
  have hvx : v x = pullbackDensity f s hi u ⟨x, hx⟩ := hv ⟨x, hx⟩
  rw [hvx]
  change (u (f x)).val (b'.map B.toLinearEquiv) = _ * (u (f x)).val c'
  rw [(u (f x)).property.change c' (b'.map B.toLinearEquiv)]
  congr 1
  rw [← chartMap_det b c A hA hp hq hf, ← hB]
  change Specs.GeoEleven.DensityDefs.coordinateAbsDet (b'.map B.toLinearEquiv) c'
    (Equiv.refl ι) LinearMap.id = Specs.GeoEleven.DensityDefs.coordinateAbsDet b' c'
      (Equiv.refl ι) B.toLinearMap
  rw [coordinateAbsDet_same, coordinateAbsDet_same]
  congr 2

private theorem contDiff_det_clm : ContDiff ℝ ∞ (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply',
    LinearMap.toMatrix_apply]
  apply ContDiff.sum
  intro σ _
  refine contDiff_const.mul ?_
  apply contDiff_prod
  intro i _
  let l : E →ₗ[ℝ] ℝ := (Finsupp.lapply (σ i)).comp b.repr.toLinearMap
  exact l.toContinuousLinearMap.contDiff.comp
    (ContinuousLinearMap.apply ℝ E (b i)).contDiff

theorem pullbackDensity_smooth : Specs.GeoEleven.DensityChange.pullbackDensity_smoothStatement (E := E) (F := F) (M := M) (N := N) := by
  intro f s hi u v hs hf hu hv p x hx
  classical
  let B : E ≃ₗ[ℝ] F := (hi x hx.1).choose.toLinearEquiv
  have h : finrank ℝ E = finrank ℝ F := B.finrank_eq
  let b := Module.finBasis ℝ E
  let c := Module.finBasisOfFinrankEq ℝ F h.symm
  let A := (c.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hA : ∀ i, A (c i) = b i := fun i => by simp [A, Basis.equiv_apply]
  let q := f x
  let S := chartPatch (E := E) (F := F) f s p q
  have hS : IsOpen S := chartPatch_open hs hf.continuousOn p q
  have hxS : x ∈ S := ⟨hx.2, hx.1, mem_extChartAt_source q⟩
  have hc : ContMDiffOn 𝕁 𝓘(ℝ, ℝ) ∞ (DensityField.chartCoefficient 𝕁 u c q) (ψ q).source := by
    unfold c Module.finBasisOfFinrankEq
    rw [chartCoefficient_reindex]
    exact hu q
  have hxq : f x ∈ (ψ q).source := hxS.2.2
  have hfx := (hf x hx.1).contMDiffAt (hs.mem_nhds hx.1)
  have hT := chartMap_contDiffAt (A := A) hx.2 hxq hfx
  have hdet : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ (chartMap A f p q) z).det) ((φ p) x) :=
    (contDiff_det_clm (E := E)).contDiffAt.comp _ (hT.fderiv_right (by simp))
  have hne : (fderiv ℝ (chartMap A f p q) ((φ p) x)).det ≠ 0 := by
    have hi' : Function.Injective (mfderiv 𝕀 𝕁 f x).toLinearMap :=
      (show Function.Injective (mfderiv 𝕀 𝕁 f x) from
        (hi x hx.1).choose_spec ▸ (hi x hx.1).choose.injective)
    intro hzero
    have hh := chartMap_det b c A hA hx.2 hxq hfx
    rw [hzero, abs_zero] at hh
    exact ((coordinateAbsDet_eq_zero_iff _ _ _).mp hh) hi'
  have hp : ContMDiffAt 𝕀 𝕀 ∞ (φ p) x :=
    (contMDiffOn_extChartAt (I := 𝕀) (n := ∞) (x := p) x (by simpa using hx.2)).contMDiffAt
      (by simpa using (isOpen_extChartAt_source (I := 𝕀) p).mem_nhds hx.2)
  have hd := (contMDiffAt_iff_contDiffAt.mpr (hdet.abs hne)).comp x hp
  have hc' := ((hc (f x) hxq).contMDiffAt ((isOpen_extChartAt_source q).mem_nhds hxq)).comp x hfx
  apply ContMDiffAt.contMDiffWithinAt
  apply (hd.mul hc').congr_of_eventuallyEq
  exact eventuallyEq_of_mem (hS.mem_nhds hxS) fun y hy =>
    pullbackDensity_chart b c A hA hi u v hv hy.2.1 hy.1 hy.2.2
      ((hf y hy.2.1).contMDiffAt (hs.mem_nhds hy.2.1))


section Measure

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]

open private chartInv chartInv_eq measurable_chartInv extChart_image_eq
  measurable_extChart_image chartIntegral_basis chartMeasure densityMeasure_restrict
  chartCoefficient_continuousOn from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityMeasure

private theorem setLIntegral_density_chart
    {d : DensityField (M := M) 𝕀} {μ : Measure M} (hμ : IsDensityMeasure d μ)
    (hd : DensityField.IsSmooth 𝕀 d) {p : M} {s : Set M} (hs : MeasurableSet s)
    (hp : s ⊆ (φ p).source) {w : M → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x in s, w x ∂μ) = ∫⁻ y in (φ p) '' s,
      ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d (Module.finBasis ℝ E) p ((φ p).symm y)) *
        w ((φ p).symm y) ∂(Module.finBasis ℝ E).addHaar := by
  let b := Module.finBasis ℝ E
  have hm := measurable_chartInv (E := E) p
  have hms := measurable_extChart_image hs hp
  rw [← Measure.restrict_restrict_of_subset hp, densityMeasure_restrict b hμ,
    chartMeasure, setLIntegral_map hs hw hm, Measure.restrict_restrict (hm hs),
    ← extChart_image_eq hp]
  have hcoeff : AEMeasurable (fun y => ENNReal.ofReal
      (DensityField.chartCoefficient 𝕀 d b p ((φ p).symm y)))
      (b.addHaar.restrict ((φ p) '' s)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((chartCoefficient_continuousOn d hd p).mono (mapsTo_iff_image_subset.mp ((φ p).mapsTo.mono_left hp)))).aemeasurable hms
  rw [restrict_withDensity hms]
  calc
    _ = ∫⁻ y in (φ p) '' s, ENNReal.ofReal
        (DensityField.chartCoefficient 𝕀 d b p ((φ p).symm y)) * w (chartInv p y) ∂b.addHaar :=
      lintegral_withDensity_eq_lintegral_mul₀ hcoeff ((hw.comp hm).aemeasurable)
    _ = _ := by
      apply setLIntegral_congr_fun hms
      rintro y ⟨x, hx, rfl⟩
      dsimp only
      rw [chartInv_eq ((φ p).map_source (hp hx))]

private theorem openDiffeomorph_measurable_image (f : OpenPartialHomeomorph M N)
    {s : Set M} (hs : MeasurableSet s) (h : s ⊆ f.source) : MeasurableSet (f '' s) := by
  have hm := f.isOpenEmbedding_restrict.measurableEmbedding
  have he : f.source.domRestrict f '' (Subtype.val ⁻¹' s) = f '' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, h hx⟩, hx, rfl⟩
  rw [← he]
  exact hm.measurableSet_image.mpr (measurable_subtype_coe hs)


private theorem densityMeasure_image_chart
    (h : finrank ℝ E = finrank ℝ F) (f : OpenPartialHomeomorph M N)
    {d : DensityField (M := M) 𝕀} {u : DensityField (M := N) 𝕁}
    {μ : Measure M} {ν : Measure N}
    (hf : ContMDiffOn 𝕀 𝕁 ∞ f f.source) (hd : DensityField.IsSmooth 𝕀 d)
    (hdp : DensityField.IsPositive 𝕀 d)
    (hμ : IsDensityMeasure d μ) (hν : IsDensityMeasure u ν)
    {s : Set M} {p : M} {q : N} (hs : MeasurableSet s)
    (hpatch : s ⊆ chartPatch (E := E) (F := F) f f.source p q)
    {w : M → ℝ≥0∞} (hw : Measurable w)
    (hwJ : EqOn w (fun x => ENNReal.ofReal (absJacobian 𝕀 𝕁 h f d u x)) f.source) :
    ν (f '' s) = ∫⁻ x in s, w x ∂μ := by
  classical
  let b := Module.finBasis ℝ E
  let c := Module.finBasisOfFinrankEq ℝ F h.symm
  let A := (c.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hA : ∀ i, A (c i) = b i := fun i => by simp [A, Basis.equiv_apply]
  let a := A.toHomeomorph.toMeasurableEquiv
  let T := chartMap A f p q
  let S := (φ p) '' s
  let V := (ψ q) '' (f '' s)
  let U : F → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (DensityField.chartCoefficient 𝕁 u c q ((ψ q).symm y))
  have hp : s ⊆ (φ p).source := fun _ hx => (hpatch hx).1
  have hfs : s ⊆ f.source := fun _ hx => (hpatch hx).2.1
  have hq : MapsTo f s (ψ q).source := fun _ hx => (hpatch hx).2.2
  have hS : MeasurableSet S := measurable_extChart_image hs hp
  have hfs' := openDiffeomorph_measurable_image f hs hfs
  have hq' : f '' s ⊆ (ψ q).source := mapsTo_iff_image_subset.mp hq
  have he : T '' S = a '' V := by
    dsimp only [S, V]
    simp only [image_image]
    apply EqOn.image_eq
    intro x hx
    change A ((ψ q) (f ((φ p).symm ((φ p) x)))) = A ((ψ q) (f x))
    rw [(φ p).left_inv (hp hx)]
  have hderiv : ∀ y ∈ S, HasFDerivWithinAt T (fderiv ℝ T y) S y := by
    rintro y ⟨x, hx, rfl⟩
    exact ((chartMap_contDiffAt (A := A) (hp hx) (hq hx)
      ((hf x (hfs hx)).contMDiffAt (f.open_source.mem_nhds (hfs hx)))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn T S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ heq
    change A ((ψ q) (f ((φ p).symm ((φ p) x)))) =
      A ((ψ q) (f ((φ p).symm ((φ p) z)))) at heq
    rw [(φ p).left_inv (hp hx), (φ p).left_inv (hp hz)] at heq
    exact congrArg (φ p) (f.injOn (hfs hx) (hfs hz) ((ψ q).injOn (hq hx) (hq hz) (A.injective heq)))
  -- The two bases normalize the chart measures compatibly under the model equivalence.
  have hhaar : Measure.map a c.addHaar = b.addHaar := by
    change Measure.map A c.addHaar = _
    rw [Basis.map_addHaar]
    congr 1
    ext i
    exact hA i
  have hshift : (∫⁻ y in V, U y ∂c.addHaar) =
      ∫⁻ z in T '' S, U (a.symm z) ∂b.addHaar := by
    rw [he, ← hhaar, a.restrict_map, a.preimage_image, lintegral_map_equiv]
    simp
  rw [hν q _ hfs' hq']
  change chartIntegral (Module.finBasis ℝ F) u q (f '' s) = _
  rw [chartIntegral_basis _ c u hfs' hq']
  change (∫⁻ y in V, U y ∂c.addHaar) = _
  rw [hshift, lintegral_image_eq_lintegral_abs_det_fderiv_mul b.addHaar hS hderiv hinj,
    setLIntegral_density_chart hμ hd hs hp hw]
  apply setLIntegral_congr_fun hS
  rintro y ⟨x, hx, rfl⟩
  have hcx : 0 < DensityField.chartCoefficient 𝕀 d b p x := by
    rw [DensityField.chartCoefficient_of_mem d b (hp hx)]
    exact hdp x _
  have hT : a.symm (T ((φ p) x)) = (ψ q) (f x) := by
    change A.symm (A ((ψ q) (f ((φ p).symm ((φ p) x))))) = _
    rw [A.symm_apply_apply, (φ p).left_inv (hp hx)]
  dsimp only [U]
  rw [hT, (ψ q).left_inv (hq hx), (φ p).left_inv (hp hx), hwJ (hfs hx)]
  dsimp only
  erw [absJacobian_chart h b c A hA d u hdp (hp hx) (hq hx)
      ((hf x (hfs hx)).contMDiffAt (f.open_source.mem_nhds (hfs hx)))]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hcx.le]
  congr 1
  field_simp
  ring


theorem densityMeasure_image :
    Specs.GeoEleven.DensityChange.densityMeasure_imageStatement (E := E) (F := F)
      (M := M) (N := N) := by
  intro h f d u μ ν hf _ hd hu hdp hup hμ hν s hs hfs
  classical
  let J := absJacobian 𝕀 𝕁 h f d u
  let w : M → ℝ≥0∞ := f.source.piecewise (fun x => ENNReal.ofReal (J x)) 0
  have hJ := absJacobian_continuousOn h f f.source d u f.open_source hf hd hu hdp hup
  have hw : Measurable w := (ENNReal.continuous_ofReal.comp_continuousOn hJ).measurable_piecewise
    continuous_const.continuousOn f.open_source.measurableSet
  have hwJ : EqOn w (fun x => ENNReal.ofReal (J x)) f.source :=
    fun _ hx => piecewise_eq_of_mem _ _ _ hx
  rw [← setLIntegral_congr_fun hs (fun x hx => hwJ (hfs hx))]
  rcases isEmpty_or_nonempty M with hm | hm
  · simp [Set.eq_empty_of_isEmpty s]
  let U (p : M) := chartPatch (E := E) (F := F) f f.source p (f p)
  have hUo (p : M) : IsOpen (U p) := chartPatch_open f.open_source f.continuousOn p (f p)
  have hU : f.source ⊆ ⋃ p, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source x, hx, mem_extChartAt_source (f x)⟩
  obtain ⟨p, hp⟩ := (HereditarilyLindelofSpace.isLindelof f.source).indexed_countable_subcover
    U hUo hU
  -- Each Borel piece lies in one pair of charts, and injectivity separates their images.
  let V := disjointed (fun i => U (p i))
  let W (i : ℕ) := s ∩ V i
  have hVm : ∀ i, MeasurableSet (V i) :=
    MeasurableSet.disjointed fun i => (hUo (p i)).measurableSet
  have hWm (i : ℕ) : MeasurableSet (W i) := hs.inter (hVm i)
  have hWs (i : ℕ) : W i ⊆ s := inter_subset_left
  have hWd : Pairwise (Disjoint on W) := by
    intro i j hij
    exact ((disjoint_disjointed (fun i => U (p i))) hij).mono inter_subset_right inter_subset_right
  have hId : Pairwise (Disjoint on fun i => f '' W i) := by
    intro i j hij
    change Disjoint (Set.image f (W i)) (Set.image f (W j))
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    have hxz := f.injOn (hfs (hWs j hz)) (hfs (hWs i hx)) heq
    exact (Set.disjoint_left.mp (hWd hij)) hx (hxz ▸ hz)
  have hW : ⋃ i, W i = s := by
    change (⋃ i, s ∩ V i) = s
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr (hfs.trans hp)]
  have hI : f '' s = ⋃ i, f '' W i := by rw [← image_iUnion, hW]
  rw [hI, measure_iUnion hId (fun i => openDiffeomorph_measurable_image f (hWm i) ((hWs i).trans hfs)),
    ← hW, lintegral_iUnion hWm hWd]
  congr 1
  funext i
  exact densityMeasure_image_chart h f hf hd hdp hμ hν (hWm i)
    (inter_subset_right.trans (disjointed_subset _ _)) hw hwJ

private theorem absJacobian_nonneg (h : finrank ℝ E = finrank ℝ F) (f : M → N)
    (d : DensityField (M := M) 𝕀) (u : DensityField (M := N) 𝕁)
    (hd : DensityField.IsPositive 𝕀 d) (hu : DensityField.IsPositive 𝕁 u) (x : M) :
    0 ≤ absJacobian 𝕀 𝕁 h f d u x := by
  change 0 ≤ Specs.GeoEleven.DensityDefs.absJacobianValue 𝕀 𝕁 h f d u x
  unfold Specs.GeoEleven.DensityDefs.absJacobianValue Specs.GeoEleven.DensityDefs.coordinateAbsDet
  exact div_nonneg (mul_nonneg (hu (f x) _).le (abs_nonneg _)) (hd x _).le

private theorem densityMeasure_map
    (h : finrank ℝ E = finrank ℝ F) (f : OpenPartialHomeomorph M N)
    {d : DensityField (M := M) 𝕀} {u : DensityField (M := N) 𝕁}
    {μ : Measure M} {ν : Measure N}
    (hf : ContMDiffOn 𝕀 𝕁 ∞ f f.source) (hg : ContMDiffOn 𝕁 𝕀 ∞ f.symm f.target)
    (hd : DensityField.IsSmooth 𝕀 d) (hu : DensityField.IsSmooth 𝕁 u)
    (hdp : DensityField.IsPositive 𝕀 d) (hup : DensityField.IsPositive 𝕁 u)
    (hμ : IsDensityMeasure d μ) (hν : IsDensityMeasure u ν)
    {s : Set M} (hs : MeasurableSet s) (hfs : s ⊆ f.source) :
    Measure.map f ((μ.restrict s).withDensity (fun x => ENNReal.ofReal (absJacobian 𝕀 𝕁 h f d u x))) =
      ν.restrict (f '' s) := by
  let w : M → ℝ≥0∞ := fun x => ENNReal.ofReal (absJacobian 𝕀 𝕁 h f d u x)
  have he := f.isOpenEmbedding_restrict.measurableEmbedding
  have hfm := (f.continuousOn.mono hfs).aemeasurable (μ := μ) hs
  ext t ht
  rw [Measure.map_apply_of_aemeasurable
    (hfm.mono_ac (withDensity_absolutelyContinuous (μ.restrict s) w)) ht,
    Measure.restrict_apply ht]
  let v := s ∩ f ⁻¹' t
  have hvm : MeasurableSet v := by
    have hv : v = (Subtype.val : f.source → M) '' (Subtype.val ⁻¹' s ∩ (f.source.domRestrict f) ⁻¹' t) := by
      ext x
      exact ⟨fun hx => ⟨⟨x, hfs hx.1⟩, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => hxy ▸ hy⟩
    rw [hv]
    exact (MeasurableEmbedding.subtype_coe f.open_source.measurableSet).measurableSet_image.mpr
      ((measurable_subtype_coe hs).inter (he.measurable ht))
  have hvt : v ⊆ f.source := fun _ hx => hfs hx.1
  have hfvt : f '' v = t ∩ f '' s := by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨hy ▸ hx.2, x, hx.1, hy⟩,
      fun ⟨hyt, x, hxs, hxy⟩ => ⟨x, ⟨hxs, show f x ∈ t by rwa [hxy]⟩, hxy⟩⟩
  rw [← hfvt, densityMeasure_image h f d u μ ν hf hg hd hu hdp hup hμ hν v hvm hvt]
  have hr : (μ.restrict s).restrict (f ⁻¹' t) = μ.restrict v := by
    rw [Measure.restrict_restrict' hs, inter_comm]
  rw [withDensity_apply₀ w (hfm.nullMeasurable ht), hr]

theorem densityMeasure_lintegral_image :
    Specs.GeoEleven.DensityChange.densityMeasure_lintegral_imageStatement (E := E) (F := F)
      (M := M) (N := N) := by
  intro h f d u μ ν hf hg hd hu hdp hup hμ hν s hs hfs g hm
  let w : M → ℝ≥0∞ := fun x => ENNReal.ofReal (absJacobian 𝕀 𝕁 h f d u x)
  have hmap := densityMeasure_map h f hf hg hd hu hdp hup hμ hν hs hfs
  have hfm := (f.continuousOn.mono hfs).aemeasurable (μ := μ) hs
  have hwm : AEMeasurable w (μ.restrict s) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((absJacobian_continuousOn h f f.source d u f.open_source hf hd hu hdp hup).mono hfs)).aemeasurable hs
  rw [← hmap, lintegral_map' hm.aemeasurable (hfm.mono_ac (withDensity_absolutelyContinuous _ w))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hwm (hm.comp_aemeasurable hfm)

/-- Bochner substitution on a Borel piece of the source of an open diffeomorphism. -/
theorem densityMeasure_integral_image_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (h : finrank ℝ E = finrank ℝ F) (f : OpenPartialHomeomorph M N)
    {d : DensityField (M := M) 𝕀} {u : DensityField (M := N) 𝕁}
    {μ : Measure M} {ν : Measure N}
    (hf : ContMDiffOn 𝕀 𝕁 ∞ f f.source) (hg : ContMDiffOn 𝕁 𝕀 ∞ f.symm f.target)
    (hd : DensityField.IsSmooth 𝕀 d) (hu : DensityField.IsSmooth 𝕁 u)
    (hdp : DensityField.IsPositive 𝕀 d) (hup : DensityField.IsPositive 𝕁 u)
    (hμ : IsDensityMeasure d μ) (hν : IsDensityMeasure u ν)
    {s : Set M} (hs : MeasurableSet s) (hfs : s ⊆ f.source) (g : N → B)
    (hm : IntegrableOn g (f '' s) ν) :
    (∫ y in f '' s, g y ∂ν) =
      ∫ x in s, absJacobian 𝕀 𝕁 h f d u x • g (f x) ∂μ := by
  let w : M → ℝ≥0∞ := fun x => ENNReal.ofReal (absJacobian 𝕀 𝕁 h f d u x)
  have hmap := densityMeasure_map h f hf hg hd hu hdp hup hμ hν hs hfs
  have hfm := (f.continuousOn.mono hfs).aemeasurable (μ := μ) hs
  have hwm : AEMeasurable w (μ.restrict s) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((absJacobian_continuousOn h f f.source d u f.open_source hf hd hu hdp hup).mono hfs)).aemeasurable hs
  have hg' := hm.aestronglyMeasurable
  rw [← hmap] at hg' ⊢
  rw [integral_map (hfm.mono_ac (withDensity_absolutelyContinuous _ w)) hg']
  calc
    _ = ∫ x in s, (w x).toReal • g (f x) ∂μ :=
      integral_withDensity_eq_integral_toReal_smul₀ hwm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (g ∘ f)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [w, Function.comp_apply]
      rw [ENNReal.toReal_ofReal (absJacobian_nonneg h f d u hdp hup x)]

theorem densityMeasure_integral_image :
    Specs.GeoEleven.DensityChange.densityMeasure_integral_imageStatement (E := E) (F := F)
      (M := M) (N := N) := by
  intro h f d u μ ν hf hg hd hu hdp hup hμ hν s hs hfs g hm
  exact densityMeasure_integral_image_smul h f hf hg hd hu hdp hup hμ hν hs hfs g hm

theorem densityMeasure_preserving :
    Specs.GeoEleven.DensityChange.densityMeasure_preservingStatement (E := E) (F := F)
      (M := M) (N := N) := by
  intro h f hi d u μ ν hf hg hd hu hdp hup hμ hν hp
  have heq (x : M) (hx : x ∈ f.source) : absJacobian 𝕀 𝕁 h f d u x = 1 := by
    let b := (Module.finBasis ℝ E).map (tangentSpaceCastModel 𝕀 x).symm.toLinearEquiv
    have hh := pullbackDensity_apply h f f.source hi d u hdp ⟨x, hx⟩ b
    rw [hp ⟨x, hx⟩] at hh
    exact (mul_right_cancel₀ (ne_of_gt (hdp x b)) (hh.symm.trans (one_mul _).symm))
  have hmap := densityMeasure_map h f hf hg hd hu hdp hup hμ hν
    f.open_source.measurableSet (Subset.rfl : f.source ⊆ f.source)
  rw [f.image_source_eq_target] at hmap
  have hw : (fun x => ENNReal.ofReal (absJacobian 𝕀 𝕁 h f d u x)) =ᵐ[μ.restrict f.source] 1 :=
    ae_restrict_of_forall_mem f.open_source.measurableSet fun x hx => by simp [heq x hx]
  rwa [withDensity_congr_ae hw, withDensity_one] at hmap

end Measure
end Charts
end GeoEleven
