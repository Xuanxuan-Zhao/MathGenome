import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedSubmersionFubini
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Constructions.Pi

/-! Signed coordinate Fubini for the compact submersion in D04.05. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped BigOperators

namespace Geo06.OrientedSubmersionFubini

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.ExteriorData
  SmoothManifolds.OrientationData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.FormPullbackData
open Specs.Geo06.OrientedIntegration (integralValue)
open MeasureTheory Set

universe u v w

abbrev RespectsOrderedWedgeRays :
    Specs.Geo06.OrientedSubmersionFubini.RespectsOrderedWedgeRaysType.{u,v,w} :=
  @Specs.Geo06.OrientedSubmersionFubini.RespectsOrderedWedgeRaysValue

abbrev HasBaseFirstFiberOrientation :
    Specs.Geo06.OrientedSubmersionFubini.HasBaseFirstFiberOrientationType.{u} :=
  @Specs.Geo06.OrientedSubmersionFubini.HasBaseFirstFiberOrientationValue

private theorem signValue_mul (a b : Bool) :
    signValue (a == b) = signValue a * signValue b := by
  cases a <;> cases b <;> norm_num [signValue]

private theorem signValue_eq_of_positive {X : Type u} [AddCommGroup X] [Module ℝ X]
    (ray : Module.Ray ℝ X) (z : X) (a b : Bool)
    (ha : IsPositive ray (signValue a • z)) (hb : IsPositive ray (signValue b • z)) :
    signValue a = signValue b := by
  cases a <;> cases b <;> try rfl
  · exact (SmoothManifolds.LocalIntegrationResults.positive_not_neg ray z
      (by simpa [signValue] using hb) (by simpa [signValue] using ha)).elim
  · exact (SmoothManifolds.LocalIntegrationResults.positive_not_neg ray z
      (by simpa [signValue] using ha) (by simpa [signValue] using hb)).elim

/-- The sign of a frame built with the prescribed quotient and kernel
blocks is the product of the signs of those blocks. -/
theorem signValue_eq_mul_of_ordered {K : Type u} {L : Type v} {Q : Type w}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] {r s t : ℕ}
    (i : K →ₗ[ℝ] L) (j : L →ₗ[ℝ] Q) (h : s + r = t)
    (kernelRay : Module.Ray ℝ (⋀[ℝ]^r K))
    (quotientRay : Module.Ray ℝ (⋀[ℝ]^s Q))
    (totalRay : Module.Ray ℝ (⋀[ℝ]^t L))
    (hrays : RespectsOrderedWedgeRays i j h kernelRay quotientRay totalRay)
    (v : Fin s → Q) (w : Fin r → K) (lift : Fin s → L) (frame : Fin t → L)
    (hlift : ∀ k, j (lift k) = v k)
    (hframe : frame ∘ Fin.cast h = Fin.append lift (fun k => i (w k)))
    (eq ek et : Bool)
    (hq : IsPositive quotientRay (signValue eq • exteriorPower.ιMulti ℝ s v))
    (hk : IsPositive kernelRay (signValue ek • exteriorPower.ιMulti ℝ r w))
    (ht : IsPositive totalRay (signValue et • exteriorPower.ιMulti ℝ t frame)) :
    signValue et = signValue eq * signValue ek := by
  have hp := hrays v w lift (signValue eq) (signValue ek) hlift hq hk
  cases h
  have he : frame = Fin.append lift (fun k => i (w k)) := by simpa using hframe
  rw [← he, ← signValue_mul] at hp
  exact (signValue_eq_of_positive _ _ _ _ ht hp).trans (signValue_mul eq ek)

private theorem exists_append_measurePreserving (s r : ℕ) :
    ∃ e : (Euclidean s × Euclidean r) ≃ᵐ Euclidean (s + r),
      MeasurePreserving e volume volume ∧ ∀ z, e z = Fin.append z.1 z.2 := by
  let a := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin r => ℝ)).symm
  let b := MeasurableEquiv.piCongrLeft (fun _ : Fin (s + r) => ℝ) finSumFinEquiv
  let e := a.trans b
  have ha : MeasurePreserving a volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have hb : MeasurePreserving b volume volume :=
    volume_measurePreserving_piCongrLeft _ _
  have heq (x : Euclidean s) (y : Euclidean r) : e (x, y) = Fin.append x y := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [e, b, a, MeasurableEquiv.trans_apply,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply,
        finSumFinEquiv_apply_left, Fin.append_left] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (s + r) => ℝ) finSumFinEquiv (a (x, y)) (.inl i)
    · simpa only [e, b, a, MeasurableEquiv.trans_apply,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply,
        finSumFinEquiv_apply_right, Fin.append_right] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (s + r) => ℝ) finSumFinEquiv (a (x, y)) (.inr i)
  exact ⟨e, hb.comp ha, fun z => heq z.1 z.2⟩

/-- Fubini for the quotient-first coordinate order, including empty blocks. -/
theorem integral_fin_append (s r : ℕ)
    (f : Euclidean (s + r) → ℝ) (hf : Integrable f) :
    (∫ z, f z) = ∫ x : Euclidean s, ∫ y : Euclidean r, f (Fin.append x y) := by
  obtain ⟨e, he, heq⟩ := exists_append_measurePreserving s r
  rw [← he.integral_comp' f]
  have hi : Integrable (fun z => f (e z))
      ((volume : Measure (Euclidean s)).prod (volume : Measure (Euclidean r))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp only [heq]

/-- In a product chart the two orientation signs multiply, even when one or
both coordinate blocks have dimension zero. -/
theorem signed_integral_fin_append (s r : ℕ) (eq ep : Bool)
    (f : Euclidean (s + r) → ℝ) (hf : Integrable f) :
    ((signValue eq * signValue ep) * ∫ z, f z) =
      ∫ x : Euclidean s, signValue eq * ∫ y : Euclidean r,
        signValue ep * f (Fin.append x y) := by
  simp_rw [integral_const_mul]
  rw [integral_fin_append s r f hf]
  simp only [mul_assoc]

/-- Reindexing the ambient coordinates along the rank equality preserves
the quotient-first product measure. -/
theorem integral_fin_append_cast {s r t : ℕ} (h : s + r = t)
    (f : Euclidean t → ℝ) (hf : Integrable f) :
    (∫ z, f z) = ∫ x : Euclidean s, ∫ y : Euclidean r,
      f (Fin.append x y ∘ Fin.cast h.symm) := by
  subst t
  simpa using integral_fin_append s r f hf

theorem integrable_fin_append_cast {s r t : ℕ} (h : s + r = t)
    (f : Euclidean t → ℝ) (hf : Integrable f) :
    Integrable (fun z : Euclidean s × Euclidean r =>
      f (Fin.append z.1 z.2 ∘ Fin.cast h.symm))
      ((volume : Measure (Euclidean s)).prod (volume : Measure (Euclidean r))) := by
  subst t
  obtain ⟨e, he, heq⟩ := exists_append_measurePreserving s r
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [Measure.volume_eq_prod] at hi
  change Integrable (fun z => f (e z)) _ at hi
  simp_rw [heq] at hi
  simpa using hi

/-- A positive-dimensional fiber contributes the final coordinate of an
ordinary half-space. When its dimension is zero the base coordinates must
themselves belong to the total-space model. -/
theorem append_mem_model {s r t : ℕ} (h : s + r = t) (a : ModelKind)
    (x : Euclidean s) (z : Euclidean r) (hzero : r = 0 → x ∈ modelSet s a) :
    (Fin.append x z ∘ Fin.cast h.symm) ∈ modelSet t a ↔ z ∈ modelSet r a := by
  subst t
  cases a with
  | euclidean => simp [modelSet]
  | halfSpace =>
    cases r with
    | zero =>
      have hz : Fin.append x z = x := by
        funext i
        simpa using Fin.append_left x z i
      rw [show (Fin.append x z ∘ Fin.cast (rfl : s + 0 = s)) = x from hz]
      exact iff_of_true (hzero rfl) (Set.mem_univ _)
    | succ r =>
      change 0 ≤ Fin.append x z (Fin.last (s + r)) ↔ 0 ≤ z (Fin.last r)
      rw [← Fin.natAdd_last, Fin.append_right]

theorem tail_mem_model {s r t : ℕ} (h : s + r = t) (a : ModelKind)
    (z : ModelSpace t a) :
    (fun j => z.val (Fin.cast h (Fin.natAdd s j))) ∈ modelSet r a := by
  subst t
  cases a with
  | euclidean => exact Set.mem_univ _
  | halfSpace =>
    cases r with
    | zero => exact Set.mem_univ _
    | succ r =>
      change 0 ≤ z.val (Fin.natAdd s (Fin.last r))
      rw [Fin.natAdd_last]
      exact z.property


section FiberCharts

open SmoothManifolds.BoundaryData
open Specs.Geo06.OrientedFiberIntegral
open SmoothManifolds.GlobalConstructionResults (weightForm weight_support)
open private fiberDifferential_surjective from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)


variable {m s : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold s b B}
    {f : E → B} {hf : IsSmoothMap S T f} {V : VerticalTangentBundle S T f hf}

/-- Localization on the base pulls back to multiplication by a constant
on the contracted top form on each fiber. -/
theorem isFiberIntegralInDegree_weight
    {o : VerticalOrientation V} {l : ℕ}
    {ω : Field S (l + (m - s))} {β : Field T l}
    (hβ : IsFiberIntegralInDegree o ω β) (ρ : B → ℝ) :
    IsFiberIntegralInDegree o (fun p => ρ (f p) • ω p) (fun y => ρ y • β y) := by
  intro y G v
  obtain ⟨q, θ, hq, hθ, hval⟩ := hβ y G v
  let θ' := weightForm (fun _ => ρ y) continuous_const θ
  refine ⟨q, θ', hq, ?_, ?_⟩
  · intro x lift w hlift
    simp only [θ', weightForm, map_smul, smul_apply, smul_eq_mul ]
    rw [hθ x lift w hlift, show f x.val = y from x.property]
  · have hI := (Geo06.OrientedIntegration.integral_spec q).2.1 (ρ y) θ θ' rfl
    rw [hI, ← hval]
    simp only [map_smul, smul_apply, smul_eq_mul]

/-- Contraction into a fiber cannot create support outside the inverse
image of the support of the original form. -/
theorem fiber_form_support_subset {y : B} (G : FiberGeometry V y) {l : ℕ}
    {ω : Field S (l + (m - s))} {v : Fin l → TangentSpace T y}
    {θ : Field G.manifold (m - s)} (hθ : IsFiberForm G ω v θ) :
    sectionSupport θ ⊆ Subtype.val ⁻¹' sectionSupport ω := by
  classical
  apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
  intro x hx
  change x.val ∈ sectionSupport ω
  apply subset_closure
  intro hz
  apply hx
  choose lift hlift using fun i : Fin l =>
    fiberDifferential_surjective (V := V) x (v i)
  obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x (m - s)).injective
  ext w
  simpa [hz] using hθ x lift w hlift

open SmoothManifolds.LocalIntegrationResults (signedCoefficient_at signedCoefficient_nonzero)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.VerticalBundle (verticalSpace)

/-- Records the projection equation on the source of a total chart.
Only the first block is constrained here. -/
structure ProjectsInCoordinates
    (c : ModelChart m a E) (d : ModelChart s b B) (h : s + (m - s) = m) : Prop where
  mapsTo : MapsTo f c.source d.source
  firstBlock : ∀ x ∈ c.source, ∀ i : Fin s,
    (c x).val (Fin.cast h (Fin.castAdd (m - s) i)) = (d (f x)).val i

/-- The chart on the genuine fiber is obtained by taking the vertical
coordinate block of the total chart. The image can be a varying open slice. -/
structure IsFiberSliceChart {y : B}
    (c : ModelChart m a E) (d : ModelChart s b B)
    (e : ModelChart (m - s) a (fiber f y)) (h : s + (m - s) = m) : Prop where
  source_eq : e.source = Subtype.val ⁻¹' c.source
  coordinates : ∀ x ∈ e.source,
    ((c x.val).val ∘ Fin.cast h) = Fin.append (d y).val (e x).val

/-- On the genuine chart slice, the zero-extended signed coefficients
match as soon as their ordinary chart evaluations match with both signs. -/
theorem signedCoordinateCoefficient_slice {y : B} (G : FiberGeometry V y)
    {c : ModelChart m a E} {d : ModelChart s b B}
    {e : ModelChart (m - s) a (fiber f y)}
    (hc : c ∈ S.smoothStructure.val) (he : e ∈ G.manifold.smoothStructure.val)
    (h : s + (m - s) = m) (hproj : ProjectsInCoordinates (f := f) c d h)
    (hslice : IsFiberSliceChart c d e h) (hy : y ∈ d.source)
    (σ : SignedCharts S) (τ : SignedCharts G.manifold)
    (KS : FiberCoordinates S) (KF : FiberCoordinates G.manifold)
    (η : Field S m) (θ : Field G.manifold (m - s)) (ε : ℝ)
    (hcoeff : ∀ (x : fiber f y) (hx : x ∈ e.source),
      let hx' : x.val ∈ c.source := by
        change x ∈ Subtype.val ⁻¹' c.source
        rwa [← hslice.source_eq]
      signValue (σ.sign c hc ⟨x.val, hx'⟩) * topCoefficient KS c hc x.val hx' η =
        ε * (signValue (τ.sign e he ⟨x, hx⟩) * topCoefficient KF e he x hx θ))
    (z : Euclidean (m - s)) :
    signedCoordinateCoefficient σ KS c hc η
      (Fin.append (d y).val z ∘ Fin.cast h.symm) =
        ε * signedCoordinateCoefficient τ KF e he θ z := by
  classical
  by_cases hx : ∃ x ∈ e.source, (e x).val = z
  · obtain ⟨x, hx, hxz⟩ := hx
    have hx' : x.val ∈ c.source := by
      change x ∈ Subtype.val ⁻¹' c.source
      rwa [← hslice.source_eq]
    have hcz : (c x.val).val = Fin.append (d y).val z ∘ Fin.cast h.symm := by
      funext j
      have hh := congrFun (hslice.coordinates x hx) (Fin.cast h.symm j)
      simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, hxz] using hh
    rw [← hcz, ← hxz, signedCoefficient_at σ KS c hc η ⟨x.val, hx'⟩,
      signedCoefficient_at τ KF e he θ ⟨x, hx⟩]
    exact hcoeff x hx
  · have hθ : signedCoordinateCoefficient τ KF e he θ z = 0 := by
      by_contra hne
      obtain ⟨x, _, hx', hxz⟩ := signedCoefficient_nonzero τ KF e he θ z hne
      exact hx ⟨x, hx', hxz⟩
    rw [hθ, mul_zero]
    by_contra hne
    obtain ⟨x, _, hx', hxz⟩ := signedCoefficient_nonzero σ KS c hc η _ hne
    have hfxy : f x = y := by
      apply d.injOn (hproj.mapsTo hx') hy
      apply Subtype.ext
      funext i
      rw [← hproj.firstBlock x hx' i, hxz]
      simp
    let x' : fiber f y := ⟨x, hfxy⟩
    have hxe : x' ∈ e.source := hslice.source_eq.symm ▸ hx'
    apply hx
    refine ⟨x', hxe, ?_⟩
    funext j
    have heq := congrFun (hslice.coordinates x' hxe) (Fin.natAdd s j)
    change (c x).val (Fin.cast h (Fin.natAdd s j)) =
      Fin.append (d y).val (e x').val (Fin.natAdd s j) at heq
    rw [hxz] at heq
    simpa using heq.symm

open SmoothManifolds.CovectorData renaming coordinateVector → chartFrame
open scoped Topology

private theorem chartFrame_wedge {n : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold n k M}
    (K : FiberCoordinates R) (c : ModelChart n k M)
    (hc : c ∈ R.smoothStructure.val) (x : c.source) :
    SmoothManifolds.OrientationData.coordinateVector K c hc x =
      exteriorPower.ιMulti ℝ n (chartFrame K c hc x.val x.property) := by
  simp only [SmoothManifolds.OrientationData.coordinateVector, Pi.basisFun_apply]
  rfl

/-- The first block of a coordinate frame lifts the base coordinate frame. -/
theorem projection_chartFrame
    {c : ModelChart m a E} {d : ModelChart s b B}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (h : s + (m - s) = m) (proj : ProjectsInCoordinates (f := f) c d h)
    (KS : FiberCoordinates S) (KT : FiberCoordinates T)
    (x : E) (hx : x ∈ c.source) (i : Fin s) :
    differentialValue S T f hf x (chartFrame KS c hc x hx (Fin.cast h (Fin.castAdd _ i))) =
      chartFrame KT d hd (f x) (proj.mapsTo hx) i := by
  let first : Fin s ↪ Fin m :=
    (Fin.castAddEmb (m - s)).trans (finCongr h).toEmbedding
  let A : Euclidean m →L[ℝ] Euclidean s :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (first i))
  have heq : (fun x => A (c x).val) =ᶠ[𝓝 x] (fun x => (d (f x)).val) := by
    filter_upwards [c.open_source.mem_nhds hx] with z hz
    funext j
    exact proj.firstBlock z hz j
  let v := chartFrame KS c hc x hx (first i)
  have hL := Geo06.TangentDifferential.differential_jacobian S T f hf x
    (differentialValue S T f hf x) (Geo06.TangentDifferential.differential_spec S T f hf x)
    c d hc hd hx (proj.mapsTo hx) (KS.equiv c hc x hx) (KT.equiv d hd (f x) (proj.mapsTo hx))
    (KS.isCoordinates c hc x hx) (KT.isCoordinates d hd (f x) (proj.mapsTo hx))
    univ A isOpen_univ (mem_univ _) A.contDiff.contDiffOn heq v
  apply (KT.equiv d hd (f x) (proj.mapsTo hx)).injective
  change KT.equiv d hd (f x) (proj.mapsTo hx) (differentialValue S T f hf x v) = _
  rw [hL, ContinuousLinearMap.fderiv]
  simp only [v, chartFrame, LinearEquiv.apply_symm_apply]
  funext j
  change (Pi.single (first i) 1 : Euclidean m) (first j) = (Pi.single i 1 : Euclidean s) j
  by_cases hij : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (fun he => hij (first.injective he))]

/-- The second block is the image of the coordinate frame of the
canonical fiber under its actual inclusion differential. -/
theorem inclusion_chartFrame {y : B} (G : FiberGeometry V y)
    {c : ModelChart m a E} {d : ModelChart s b B}
    {e : ModelChart (m - s) a (fiber f y)}
    (hc : c ∈ S.smoothStructure.val) (he : e ∈ G.manifold.smoothStructure.val)
    (h : s + (m - s) = m) (slice : IsFiberSliceChart c d e h)
    (KS : FiberCoordinates S) (KF : FiberCoordinates G.manifold)
    (x : fiber f y) (hx : x ∈ e.source) (hx' : x.val ∈ c.source) (i : Fin (m - s)) :
    (G.tangent.equiv x (chartFrame KF e he x hx i)).val =
      chartFrame KS c hc x.val hx' (Fin.cast h (Fin.natAdd s i)) := by
  let A : Euclidean (m - s) →L[ℝ] Euclidean m :=
    ContinuousLinearMap.pi (fun j =>
      Fin.addCases (fun _ => 0) (fun k => ContinuousLinearMap.proj k) (Fin.cast h.symm j))
  let c₀ : Euclidean m := Fin.append (d y).val 0 ∘ Fin.cast h.symm
  let H : Euclidean (m - s) → Euclidean m := fun z => A z + c₀
  have hH (z : Euclidean (m - s)) :
      H z = Fin.append (d y).val z ∘ Fin.cast h.symm := by
    funext j
    let k := Fin.cast h.symm j
    change (@Fin.addCases s (m - s) (fun _ => Euclidean (m - s) →L[ℝ] ℝ) (fun _ => 0)
      (fun k => ContinuousLinearMap.proj k) k) z + Fin.append (d y).val 0 k =
        Fin.append (d y).val z k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp
  have heq : (fun q => H (e q).val) =ᶠ[𝓝 x] (fun q => (c q.val).val) := by
    filter_upwards [e.open_source.mem_nhds hx] with q hq
    rw [hH]
    funext j
    have hh := congrFun (slice.coordinates q hq) (Fin.cast h.symm j)
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using hh.symm
  let u := chartFrame KF e he x hx i
  let hi := G.tangent.inclusion_smooth
  have hL := Geo06.TangentDifferential.differential_jacobian G.manifold S Subtype.val hi x
    (differentialValue G.manifold S Subtype.val hi x)
    (Geo06.TangentDifferential.differential_spec G.manifold S Subtype.val hi x)
    e c he hc hx hx' (KF.equiv e he x hx) (KS.equiv c hc x.val hx')
    (KF.isCoordinates e he x hx) (KS.isCoordinates c hc x.val hx') univ H
    isOpen_univ (mem_univ _) (A.contDiff.add contDiff_const).contDiffOn heq u
  rw [G.tangent.equiv_eq]
  apply (KS.equiv c hc x.val hx').injective
  change KS.equiv c hc x.val hx'
    (differentialValue G.manifold S Subtype.val hi x u) = _
  rw [hL, show fderiv ℝ H (e x).val = A by
    rw [show H = (fun z => A z + c₀) from rfl, fderiv_add_const, ContinuousLinearMap.fderiv]]
  simp only [u, chartFrame, LinearEquiv.apply_symm_apply]
  funext j
  let k := Fin.cast h.symm j
  have hj : j = Fin.cast h k := by simp [k]
  rw [hj]
  change (@Fin.addCases s (m - s) (fun _ => Euclidean (m - s) →L[ℝ] ℝ) (fun _ => 0)
      (fun k => ContinuousLinearMap.proj k) (Fin.cast h.symm (Fin.cast h k))) (Pi.single i 1) =
      (Pi.single (Fin.cast h (Fin.natAdd s i)) 1 : Euclidean m) (Fin.cast h k)
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have hne : Fin.cast h (Fin.castAdd (m - s) j) ≠ Fin.cast h (Fin.natAdd s i) := by
      intro heq'
      have hv := congrArg Fin.val heq'
      simp at hv
      omega
    simp [Pi.single_eq_of_ne hne]
  · by_cases hji : j = i
    · subst j
      simp
    · have hne : Fin.cast h (Fin.natAdd s j) ≠ Fin.cast h (Fin.natAdd s i) := by
        intro heq'
        have hv := congrArg Fin.val heq'
        apply hji
        apply Fin.ext
        simp at hv
        omega
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]

/-- The fiber slice of a projected chart is itself an open chart on the
exact subspace. This construction also permits an empty slice. -/
theorem exists_fiber_slice_chart {y : B} [Nonempty (fiber f y)]
    (c : ModelChart m a E) (d : ModelChart s b B) (hy : y ∈ d.source)
    (h : s + (m - s) = m) (proj : ProjectsInCoordinates (f := f) c d h)
    (hInsert : ∀ z : ModelSpace (m - s) a,
      (Fin.append (d y).val z.val ∘ Fin.cast h.symm) ∈ modelSet m a)
    (hTail : ∀ z : ModelSpace m a,
      (fun j => z.val (Fin.cast h (Fin.natAdd s j))) ∈ modelSet (m - s) a) :
    ∃ e : ModelChart (m - s) a (fiber f y), IsFiberSliceChart c d e h := by
  classical
  let insert : ModelSpace (m - s) a → ModelSpace m a :=
    fun z => ⟨Fin.append (d y).val z.val ∘ Fin.cast h.symm, hInsert z⟩
  let tail : ModelSpace m a → ModelSpace (m - s) a :=
    fun z => ⟨fun j => z.val (Fin.cast h (Fin.natAdd s j)), hTail z⟩
  have hinsert : Continuous insert := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun z : ModelSpace (m - s) a =>
      Fin.append (d y).val z.val (Fin.cast h.symm i))
    exact Fin.addCases
      (motive := fun j => Continuous (fun z : ModelSpace (m - s) a =>
        Fin.append (d y).val z.val j))
      (fun j => by simp only [Fin.append_left]; exact continuous_const)
      (fun j => by simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_subtype_val)
      (Fin.cast h.symm i)
  have htail : Continuous tail := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    change Continuous (fun z : ModelSpace m a => z.val (Fin.cast h (Fin.natAdd s j)))
    exact (continuous_apply _).comp continuous_subtype_val
  have hti (z : ModelSpace (m - s) a) : tail (insert z) = z := by
    apply Subtype.ext
    funext j
    change Fin.append (d y).val z.val (Fin.cast h.symm (Fin.cast h (Fin.natAdd s j))) = z.val j
    simp
  have hit (p : fiber f y) (hp : p.val ∈ c.source) : insert (tail (c p.val)) = c p.val := by
    apply Subtype.ext
    funext j
    change Fin.append (d y).val (tail (c p.val)).val (Fin.cast h.symm j) = (c p.val).val j
    let k := Fin.cast h.symm j
    have hk : j = Fin.cast h k := by simp [k]
    change Fin.append (d y).val (tail (c p.val)).val k = (c p.val).val j
    rw [hk]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left, proj.firstBlock p.val hp i, show f p.val = y from p.property]
    · rw [Fin.append_right]
  have hy' (z : ModelSpace (m - s) a) (hz : insert z ∈ c.target) :
      f (c.symm (insert z)) = y := by
    apply d.injOn (proj.mapsTo (c.map_target hz)) hy
    apply Subtype.ext
    funext i
    rw [← proj.firstBlock _ (c.map_target hz) i, c.right_inv hz]
    change Fin.append (d y).val z.val (Fin.cast h.symm (Fin.cast h (Fin.castAdd (m - s) i))) = _
    simp
  let e : ModelChart (m - s) a (fiber f y) := {
    toFun := fun p => tail (c p.val)
    invFun := fun z => if hz : insert z ∈ c.target then
      ⟨c.symm (insert z), hy' z hz⟩ else Classical.choice inferInstance
    source := Subtype.val ⁻¹' c.source
    target := insert ⁻¹' c.target
    map_source' := fun p hp => by
      change insert (tail (c p.val)) ∈ c.target
      rw [hit p hp]
      exact c.map_source hp
    map_target' := fun z hz => by
      change insert z ∈ c.target at hz
      simp only [dite_eq_left hz, mem_preimage]
      exact c.map_target hz
    left_inv' := fun p hp => by
      have hz : insert (tail (c p.val)) ∈ c.target := by
        rw [hit p hp]
        exact c.map_source hp
      simp only [dite_eq_left hz]
      apply Subtype.ext
      change c.symm (insert (tail (c p.val))) = p.val
      rw [hit p hp, c.left_inv hp]
    right_inv' := fun z hz => by
      change insert z ∈ c.target at hz
      simp only [dite_eq_left hz]
      rw [c.right_inv hz, hti]
    open_source := c.open_source.preimage continuous_subtype_val
    open_target := c.open_target.preimage hinsert
    continuousOn_toFun := htail.comp_continuousOn
      (c.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz))
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      refine (c.symm.continuousOn.comp hinsert.continuousOn (fun _ hz => hz)).congr ?_
      intro z hz
      change insert z ∈ c.target at hz
      simp only [Function.comp_apply, dite_eq_left hz]
  }
  refine ⟨e, rfl, ?_⟩
  intro p hp
  funext j
  have heq := congrArg (fun z : ModelSpace m a => z.val (Fin.cast h j)) (hit p hp)
  change Fin.append (d y).val (e p).val (Fin.cast h.symm (Fin.cast h j)) =
    (c p.val).val (Fin.cast h j) at heq
  simpa [Function.comp_apply] using heq.symm


/-- A smooth embedded fiber chart has a local ambient coordinate
retraction. The affine thickening in the immersion theorem gives the
extension even where a chart meets the boundary. -/
private theorem fiber_chart_retraction {y : B} (G : FiberGeometry V y)
    (c : ModelChart m a E) (hc : c ∈ S.smoothStructure.val)
    (d : ModelChart (m - s) a (fiber f y)) (hd : d ∈ G.manifold.smoothStructure.val)
    (x : fiber f y) (hx : x ∈ d.source) (hxc : x.val ∈ c.source) :
    LocalCoordinateExtension ⊤ (fun z : fiber f y => (c z.val).val) (fun z => (d z).val) x := by
  let hi := G.tangent.inclusion_smooth
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := (hi x).2 d hd c hc hx hxc
  have hDF := ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  let KS := V.source.tangent.fiberCoordinates
  let KF := G.tangent.tangent.fiberCoordinates
  let L := differentialValue G.manifold S Subtype.val hi x
  have hinj : Function.Injective (fderiv ℝ F (d x).val) := by
    intro v w h
    let J := KF.equiv d hd x hx
    have hdiff (u : TangentSpace G.manifold x) :
        KS.equiv c hc x.val hxc (L u) = fderiv ℝ F (d x).val (J u) :=
      Geo06.TangentDifferential.differential_jacobian G.manifold S Subtype.val hi x L
        (Geo06.TangentDifferential.differential_spec G.manifold S Subtype.val hi x)
        d c hd hc hx hxc J (KS.equiv c hc x.val hxc) (KF.isCoordinates d hd x hx)
        (KS.isCoordinates c hc x.val hxc) U F hU hxU hF heq u
    have hv := hdiff (J.symm v)
    have hw := hdiff (J.symm w)
    rw [J.apply_symm_apply] at hv hw
    have hh := hv.trans (h.trans hw.symm)
    have hL := (KS.equiv c hc x.val hxc).injective hh
    have hE : G.tangent.equiv x (J.symm v) = G.tangent.equiv x (J.symm w) := by
      apply Subtype.ext
      simpa only [G.tangent.equiv_eq] using hL
    exact J.symm.injective ((G.tangent.equiv x).injective hE)
  obtain ⟨_, H, hH, _, O, hO, hxO, hform⟩ :=
    SmoothManifolds.BoundaryImmersion.euclidean_immersion ⊤ le_top F U hU hF (d x).val hxU _ hDF hinj
  refine ⟨H.source, H.open_source, ?_, fun z => (H z).1, hH.fst, ?_⟩
  · change (c x.val).val ∈ H.source
    rw [← heq.eq_of_nhds]
    exact (hform _ hxO).1
  · have hcont : ContinuousAt (fun z : fiber f y => (d z).val) x :=
      continuous_subtype_val.continuousAt.comp (d.continuousAt hx)
    filter_upwards [heq, hcont.preimage_mem_nhds (hO.mem_nhds hxO)] with z hz hzO
    exact congrArg Prod.fst (hz ▸ (hform _ hzO).2)

/-- Any genuine coordinate slice of a projected chart belongs to the
canonical fiber atlas. Both chart changes factor through the same
ambient chart using local coordinate retractions. -/
theorem fiber_slice_chart_mem {y : B} (G : FiberGeometry V y)
    {c : ModelChart m a E} {d : ModelChart s b B}
    {e : ModelChart (m - s) a (fiber f y)} (hc : c ∈ S.smoothStructure.val)
    (h : s + (m - s) = m) (hslice : IsFiberSliceChart c d e h) :
    e ∈ G.manifold.smoothStructure.val := by
  let A := G.manifold.smoothStructure.val
  have hA := G.manifold.smoothStructure.property.1
  have hmax := G.manifold.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA)
    (SmoothManifolds.subset_maximalExtension hA)
  rw [← hmax]
  intro j hj
  have haff : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Euclidean (m - s) => Fin.append (d y).val z ∘ Fin.cast h.symm) := by
    apply contDiff_pi.mpr
    intro k
    let l := Fin.cast h.symm k
    exact Fin.addCases
      (motive := fun i => ContDiff ℝ (⊤ : ℕ∞) (fun z : Euclidean (m - s) =>
        Fin.append (d y).val z i))
      (fun i => by simp only [Fin.append_left]; exact contDiff_const)
      (fun i => by simp only [Fin.append_right]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m - s) => ℝ) i).contDiff)
      l
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Euclidean m => fun i : Fin (m - s) => z (Fin.cast h (Fin.natAdd s i))) := by
    apply contDiff_pi.mpr
    exact fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ)
      (Fin.cast h (Fin.natAdd s i))).contDiff
  apply SmoothManifolds.contDiffCompatible_of_germs
  all_goals
    intro x hx h'x
    have hxe : x ∈ e.source := by assumption
    have hxj : x ∈ j.source := by assumption
    have hxc : x.val ∈ c.source := by
      change x ∈ Subtype.val ⁻¹' c.source
      rwa [← hslice.source_eq]
    have hxin : ChartContDiffAt (⊤ : ℕ∞) e c Subtype.val x := by
      refine ⟨univ, isOpen_univ, mem_univ _, _, haff.contDiffOn, ?_⟩
      filter_upwards [e.open_source.mem_nhds hxe] with z hz
      funext i
      have hv := congrFun (hslice.coordinates z hz) (Fin.cast h.symm i)
      simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using hv.symm
    have hxret : LocalCoordinateExtension (⊤ : ℕ∞)
        (fun z : fiber f y => (c z.val).val) (fun z => (e z).val) x := by
      refine ⟨univ, isOpen_univ, mem_univ _, _, hlin.contDiffOn, ?_⟩
      filter_upwards [e.open_source.mem_nhds hxe] with z hz
      funext i
      have hv := congrFun (hslice.coordinates z hz) (Fin.natAdd s i)
      simpa only [Function.comp_apply, Fin.append_right] using hv
    first
    | exact SmoothManifolds.LocalCoordinateExtension.comp
        (fiber_chart_retraction G c hc j hj x hxj hxc) hxin
    | exact SmoothManifolds.LocalCoordinateExtension.comp hxret
        ((G.tangent.inclusion_smooth x).2 j hj c hc hxj hxc)


open private tangentTransport differential_transport_apply exterior_ray_map_trans
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

private theorem chartFrame_transport
    (d : ModelChart s b B) (hd : d ∈ T.smoothStructure.val) (K : FiberCoordinates T)
    {x y : B} (e : x = y) (hx : x ∈ d.source) (hy : y ∈ d.source) (i : Fin s) :
    tangentTransport (T := T) e (chartFrame K d hd y hy i) = chartFrame K d hd x hx i := by
  subst y
  rfl

private theorem ray_positive_map {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y) (ray : Module.Ray ℝ X) (z : X)
    (hz : IsPositive ray z) : IsPositive (Module.Ray.map e ray) (e z) := by
  obtain ⟨hne, hray⟩ := hz
  exact ⟨e.map_ne_zero_iff.mpr hne, by rw [← hray, Module.Ray.map_apply]⟩

private theorem exterior_positive_of_map {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (k : ℕ) (e : X ≃ₗ[ℝ] Y)
    (ray : Module.Ray ℝ (⋀[ℝ]^k Y)) (z : ⋀[ℝ]^k X)
    (hz : IsPositive (Module.Ray.map (exteriorEquiv k e.symm) ray) z) :
    IsPositive ray (exteriorEquiv k e z) := by
  have hp := ray_positive_map (exteriorEquiv k e) _ z hz
  have hrefl : exteriorEquiv k (LinearEquiv.refl ℝ Y) = LinearEquiv.refl ℝ _ :=
    LinearEquiv.ext (fun q => LinearMap.congr_fun exteriorPower.map_id q)
  rwa [← exterior_ray_map_trans k e.symm e ray, LinearEquiv.symm_trans_self,
    hrefl, Module.Ray.map_refl] at hp

/-- Linearity on finite sums of the original bundled compact top forms. -/
private theorem integral_sum_of_field_eq {n : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold n k M}
    (o : Orientation R) {ι : Type v} (t : Finset ι) (ω : ι → CompactTopForm R)
    (ζ : CompactTopForm R) (hζ : ζ.field = ∑ i ∈ t, (ω i).field) :
    integralValue o ζ = ∑ i ∈ t, integralValue o (ω i) := by
  classical
  let I := integralValue o
  have hI := Geo06.OrientedIntegration.integral_spec o
  induction t using Finset.induction_on generalizing ζ with
  | empty =>
    have hz : ζ.field = (0 : ℝ) • ζ.field := by simpa using hζ
    simpa using hI.2.1 0 ζ ζ hz
  | @insert i t hi ih =>
    obtain ⟨ξ, hξ⟩ := SmoothManifolds.GlobalConstructionResults.exists_sumForm t ω
    have hζ' : ζ.field = (ω i).field + ξ.field := by
      rw [hζ, hξ, Finset.sum_insert hi]
    rw [hI.1 (ω i) ξ ζ hζ', ih ξ hξ, Finset.sum_insert hi]

/-- A finite family of weights summing to one on the support gives the
usual finite decomposition in the original space of top forms. -/
private theorem integral_weighted_sum {n : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold n k M}
    (o : Orientation R) (ω : CompactTopForm R) {ι : Type v} [Fintype ι]
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hone : ∀ x ∈ sectionSupport ω.field, ∑ i, ρ i x = 1) :
    integralValue o ω = ∑ i, integralValue o (weightForm (ρ i) (hρ i) ω) := by
  apply integral_sum_of_field_eq o Finset.univ
  funext x
  simp only [Finset.sum_apply, weightForm]
  by_cases hx : ω.field x = 0
  · simp [hx]
  · rw [← Finset.sum_smul, hone x (subset_closure hx), one_smul]

/-- For a compact set inside an open cover there is a finite family of
continuous localizers in those open sets summing to one on the compact set. -/
private theorem exists_finite_localizers {M : Type u} [TopologicalSpace M]
    [T2Space M] [LocallyCompactSpace M] {K : Set M} (hK : IsCompact K)
    {ι : Type v} (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∃ z : Fin n → ι, ∃ ρ : Fin n → M → ℝ,
      (∀ i, Continuous (ρ i)) ∧ (∀ i, sectionSupport (ρ i) ⊆ U (z i)) ∧
      ∀ x ∈ K, ∑ i, ρ i x = 1 := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  let e := (Fintype.equivFin ↥t).symm
  have ht' : K ⊆ ⋃ i, U (e i).val := by
    intro x hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hi, hix'⟩ := mem_iUnion.mp hix
    exact mem_iUnion.mpr ⟨e.symm ⟨i, hi⟩, by simpa using hix'⟩
  obtain ⟨ρ, hρ, hsum, _, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i => hU (e i).val) hK ht'
  refine ⟨_, fun i => (e i).val, fun i => ρ i, fun i => (ρ i).continuous, hρ, ?_⟩
  intro x hx
  have h := hsum hx
  simpa only [ContinuousMap.sum_apply, Finset.sum_apply, Pi.one_apply] using h

private theorem sectionSupport_comp_subset {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) (ρ : Y → ℝ) :
    sectionSupport (ρ ∘ f) ⊆ f ⁻¹' sectionSupport ρ :=
  closure_minimal (fun _ h => subset_closure h) (isClosed_closure.preimage hf)

private theorem field_cast_weight {n k l : ℕ} {a : ModelKind} {E : Type u}
    [TopologicalSpace E] {S : SmoothManifold n a E} (h : k = l) (η : Field S l)
    (ρ : E → ℝ) :
    (h.symm ▸ (fun x => ρ x • η x : Field S l) : Field S k) =
      (fun x => ρ x • (h.symm ▸ η : Field S k) x) := by
  subst l
  rfl


open SmoothManifolds.BoundaryData SmoothManifolds.BoundaryRegularLevelData

open private mem_modelFace_iff_not_mem_interior from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary

private theorem exists_append_mem_interior {s r t : ℕ} (h : s + r = t)
    (a : ModelKind) (x : Euclidean s)
    (hz : r = 0 → x ∈ interior (modelSet s a)) :
    ∃ z : Euclidean r, (Fin.append x z ∘ Fin.cast h.symm) ∈ interior (modelSet t a) := by
  subst t
  cases r with
  | zero =>
    have he : Fin.append x (0 : Euclidean 0) = x := by
      funext i
      exact Fin.append_left x 0 i
    refine ⟨0, ?_⟩
    change Fin.append x (0 : Euclidean 0) ∈ interior (modelSet s a)
    rw [he]
    exact hz rfl
  | succ r =>
    refine ⟨1, ?_⟩
    cases a with
    | euclidean => simp [modelSet]
    | halfSpace =>
      let i := Fin.last (s + r)
      have ho : IsOpen {z : Euclidean (s + (r + 1)) | 0 < z i} :=
        isOpen_lt continuous_const (continuous_apply i)
      have hsub : {z : Euclidean (s + (r + 1)) | 0 < z i} ⊆
          modelSet (s + (r + 1)) .halfSpace :=
        fun z hz => by
          change 0 ≤ z i
          exact le_of_lt hz
      apply interior_maximal hsub ho
      change 0 < Fin.append x (1 : Euclidean (r + 1)) i
      dsimp only [i]
      rw [← Fin.natAdd_last, Fin.append_right]
      exact zero_lt_one

include V in
/-- Projection charts over any fixed compatible base chart at interior
points. The chosen base coordinates need to lie in the interior of the
total model when there is no vertical block to carry the last coordinate. -/
theorem projected_chart_at_interior
    (x : E) (hx : x ∉ intrinsicBoundary S)
    (d : ModelChart s b B) (hd : d ∈ T.smoothStructure.val) (hdx : f x ∈ d.source)
    (h : s + (m - s) = m)
    (hzero : m - s = 0 → (d (f x)).val ∈ interior (modelSet s a)) :
    ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧ ProjectsInCoordinates (f := f) c d h := by
  obtain ⟨e, he, hxe⟩ := S.smoothStructure.property.1.1 x
  have heint : (e x).val ∈ interior (modelSet m a) := by
    by_contra hne
    exact hx ((SmoothManifolds.intrinsicBoundary_iff_chart S e he x hxe).mpr
      ((mem_modelFace_iff_not_mem_interior (e x)).mpr hne))
  obtain ⟨U, hU, hxU, G, hG, heq⟩ := (hf x).2 e he d hd hxe hdx
  let L := fderiv ℝ G (e x).val
  have hL : HasFDerivAt G L (e x).val :=
    ((hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  let KS := V.source.tangent.fiberCoordinates
  let KT := V.target.tangent.fiberCoordinates
  let ES := KS.equiv e he x hxe
  let ET := KT.equiv d hd (f x) hdx
  have hJac (v : TangentSpace S x) : ET (differentialValue S T f hf x v) = L (ES v) :=
    Geo06.TangentDifferential.differential_jacobian S T f hf x _
      (Geo06.TangentDifferential.differential_spec S T f hf x) e d he hd hxe hdx ES ET
      (KS.isCoordinates e he x hxe) (KT.isCoordinates d hd (f x) hdx) U G hU hxU hG heq v
  have hLsurj : Function.Surjective L := by
    have hsurj := (V.exact x).2.2
    rw [V.differential_eq] at hsurj
    intro z
    obtain ⟨v, hv⟩ := hsurj (ET.symm z)
    refine ⟨ES v, ?_⟩
    rw [← hJac, hv, ET.apply_symm_apply]
  obtain ⟨K, hK⟩ := SmoothManifolds.BoundaryConstruction.exists_linear_complement L hLsurj
  let A : (Euclidean s × Euclidean (m - s)) ≃L[ℝ] Euclidean m :=
    (SmoothManifolds.BoundaryConstruction.appendEquiv s (m - s)).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin m => ℝ) (finCongr h))
  have hA (u : Euclidean s × Euclidean (m - s)) (i : Fin s) :
      A u (Fin.cast h (Fin.castAdd (m - s) i)) = u.1 i := by
    change (Equiv.piCongrLeft (fun _ : Fin m => ℝ) (finCongr h)
      (Fin.append u.1 u.2)) (finCongr h (Fin.castAdd (m - s) i)) = _
    rw [Equiv.piCongrLeft_apply_apply, Fin.append_left]
  obtain ⟨z₀, hz₀⟩ := exists_append_mem_interior h a (d (f x)).val hzero
  let H : Euclidean m → Euclidean m :=
    fun z => A (G z, K z - K (e x).val + z₀)
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H U :=
    A.contDiff.comp_contDiffOn (hG.prodMk ((K.contDiff.sub contDiff_const).add
      contDiff_const).contDiffOn)
  have hHx : H (e x).val ∈ interior (modelSet m a) := by
    change A (G (e x).val, K (e x).val - K (e x).val + z₀) ∈ interior (modelSet m a)
    rw [sub_self, zero_add]
    have heqx : G (e x).val = (d (f x)).val := heq.eq_of_nhds
    rw [heqx]
    exact hz₀
  let LH := A.toContinuousLinearMap.comp (L.prod K)
  have hdH : HasFDerivAt H LH (e x).val :=
    A.hasFDerivAt.comp _ (hL.prodMk ((K.hasFDerivAt.sub_const _).add_const _))
  have hLH : Function.Bijective LH := A.bijective.comp (Prod.swap_bijective.comp hK)
  obtain ⟨j₀, hxj, hj₀, hji₀⟩ := SmoothManifolds.InteriorInverse.euclidean_inverse
    ⊤ le_top H U hU hH (e x).val hxU LH hdH hLH
  let W := U ∩ interior (modelSet m a) ∩ (fun z => j₀ z) ⁻¹' interior (modelSet m a)
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun z => j₀ z) (U ∩ interior (modelSet m a)) := by
      rw [hj₀]
      exact hH.continuousOn.mono inter_subset_left
    exact hc.isOpen_inter_preimage (hU.inter isOpen_interior) isOpen_interior
  have hxW : (e x).val ∈ W := by
    refine ⟨⟨hxU, heint⟩, ?_⟩
    change j₀ (e x).val ∈ interior (modelSet m a)
    rw [hj₀]
    exact hHx
  let j := j₀.restrOpen W hW
  have hsame : j.IsImage (modelSet m a) (modelSet m a) :=
    fun p hp => iff_of_true (interior_subset hp.2.2) (interior_subset hp.2.1.2)
  let r := SmoothManifolds.BoundaryInverse.restrictInvariant j _ hsame (e x)
  have hev : {y : E | G (e y).val = (d (f y)).val ∧ f y ∈ d.source} ∈ 𝓝 x :=
    heq.and ((hf x).1.preimage_mem_nhds (d.open_source.mem_nhds hdx))
  obtain ⟨V₀, hVsub, hV, hxV⟩ := _root_.mem_nhds_iff.mp hev
  let c : ModelChart m a E := (e.restrOpen V₀ hV).trans r
  have hform (y : E) (hy : y ∈ c.source) : (e y).val ∈ j.source ∧
      (c y).val = j (e y).val :=
    ⟨hy.2, SmoothManifolds.BoundaryInverse.restrictInvariant_val j _ hsame (e x) (e y) hy.2⟩
  have hj : ContDiffOn ℝ (⊤ : ℕ∞) j j.source := by
    change ContDiffOn ℝ (⊤ : ℕ∞) j₀ j.source
    rw [hj₀]
    exact hH.mono (fun _ hz => hz.2.1.1)
  have hji : ContDiffOn ℝ (⊤ : ℕ∞) j.symm j.target :=
    hji₀.mono (fun _ hz => hz.1)
  have hcomp := SmoothManifolds.BoundaryRegularLevels.compatibleChart_of_model_change
    S e he c j hj hji (fun _ hz => hz.1.1) hform
  have hmax := S.smoothStructure.property.2 _
    (SmoothManifolds.maximalExtension_isContDiffAtlas S.smoothStructure.property.1)
    (SmoothManifolds.subset_maximalExtension S.smoothStructure.property.1)
  refine ⟨c, ?_, ⟨⟨hxe, hxV⟩, hxj, hxW⟩, ⟨fun _ hz => (hVsub hz.1.2).2, ?_⟩⟩
  · rw [← hmax]
    intro j hj
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun z hz hz' => (hcomp j hj z hz hz').1)
      (fun z hz hz' => (hcomp j hj z hz' hz).2)
  · intro y hy i
    rw [(hform y hy).2]
    change j₀ (e y).val _ = _
    rw [hj₀]
    exact (hA _ i).trans (congrFun (hVsub hy.1.2).1 i)


private theorem evaluate_field_cast {n k l : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold n a M} (h : k = l)
    (η : Field R l) (x : M) (v : Fin l → TangentSpace R x) :
    evaluate (TangentSpace R x) k ((h.symm ▸ η : Field R k) x) (v ∘ Fin.cast h) =
      evaluate (TangentSpace R x) l (η x) v := by
  subst k
  rfl

private theorem chart_sign_positive {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold n a M}
    (o : Orientation R) (σ : SignedCharts R) (hσ : RepresentsSignedCharts o.val σ)
    (K : FiberCoordinates R) (c : ModelChart n a M) (hc : c ∈ R.smoothStructure.val)
    (x : c.source) :
    IsPositive (o.val x.val) (signValue (σ.sign c hc x) •
      exteriorPower.ιMulti ℝ n (chartFrame K c hc x.val x.property)) :=
  chartFrame_wedge K c hc x ▸ hσ K c hc x

private theorem exteriorEquiv_smul_wedge {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (k : ℕ) (e : X ≃ₗ[ℝ] Y) (r : ℝ) (v : Fin k → X) :
    exteriorEquiv k e (r • exteriorPower.ιMulti ℝ k v) =
      r • exteriorPower.ιMulti ℝ k (fun i => e (v i)) := by
  rw [map_smul]
  exact congrArg (r • ·) (exteriorPower.map_apply_ιMulti e.toLinearMap v)

private theorem exterior_positive_wedge {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (k : ℕ) (e : X ≃ₗ[ℝ] Y) (ray : Module.Ray ℝ (⋀[ℝ]^k Y))
    (r : ℝ) (v : Fin k → X)
    (hv : IsPositive (Module.Ray.map (exteriorEquiv k e.symm) ray)
      (r • exteriorPower.ιMulti ℝ k v)) :
    IsPositive ray (r • exteriorPower.ιMulti ℝ k (fun i => e (v i))) :=
  exteriorEquiv_smul_wedge k e r v ▸ exterior_positive_of_map k e ray _ hv

set_option backward.isDefEq.respectTransparency false in
private theorem fiber_positive_wedge {y : B} (G : FiberGeometry V y) (o : VerticalOrientation V)
    (x : fiber f y) (r : ℝ) (w : Fin (m - s) → TangentSpace G.manifold x)
    (hw : IsPositive (fiberRay G o x) (r • exteriorPower.ιMulti ℝ (m - s) w)) :
    IsPositive (o.val x.val) (r • exteriorPower.ιMulti ℝ (m - s) (fun i => G.tangent.equiv x (w i))) :=
  @exterior_positive_wedge (TangentSpace G.manifold x) (↥(verticalSpace S T f hf x.val))
    inferInstance (Specs.Geo06.VerticalBundle.verticalAddCommGroup S T f hf x.val)
    inferInstance (Specs.Geo06.VerticalBundle.verticalModule S T f hf x.val)
    (m - s) (G.tangent.equiv x) (o.val x.val) r w hw

set_option maxHeartbeats 85000 in
/-- With the actual contracted form and the induced orientation on the fiber,
the signed total coefficient equals the product of the base sign and the
signed fiber coefficient at each coordinate point of the slice. -/
theorem contracted_signedCoefficient_slice {y : B} (G : FiberGeometry V y)
    {c : ModelChart m a E} {d : ModelChart s b B}
    {e : ModelChart (m - s) a (fiber f y)}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (he : e ∈ G.manifold.smoothStructure.val) (hy : y ∈ d.source)
    (h : s + (m - s) = m) (proj : ProjectsInCoordinates (f := f) c d h)
    (slice : IsFiberSliceChart c d e h)
    (KS : FiberCoordinates S) (KT : FiberCoordinates T) (KF : FiberCoordinates G.manifold)
    (oS : Orientation S) (oT : Orientation T) (o : VerticalOrientation V)
    (ho : HasBaseFirstFiberOrientation h oS oT o)
    (oF : Orientation G.manifold) (hoF : oF.val = fiberRay G o)
    (σS : SignedCharts S) (σT : SignedCharts T) (σF : SignedCharts G.manifold)
    (hσS : RepresentsSignedCharts oS.val σS) (hσT : RepresentsSignedCharts oT.val σT)
    (hσF : RepresentsSignedCharts oF.val σF)
    (η : Field S m) (θ : Field G.manifold (m - s))
    (hθ : IsFiberForm G (h.symm ▸ η) (chartFrame KT d hd y hy) θ)
    (z : Euclidean (m - s)) :
    signedCoordinateCoefficient σS KS c hc η (Fin.append (d y).val z ∘ Fin.cast h.symm) =
      signValue (σT.sign d hd ⟨y, hy⟩) * signedCoordinateCoefficient σF KF e he θ z := by
  apply signedCoordinateCoefficient_slice G hc he h proj slice hy
  intro x hx
  have hx' : x.val ∈ c.source := by
    change x ∈ Subtype.val ⁻¹' c.source
    rwa [← slice.source_eq]
  let l : Fin s → TangentSpace S x.val := fun j =>
    chartFrame KS c hc x.val hx' (Fin.cast h (Fin.castAdd (m - s) j))
  let w := chartFrame KF e he x hx
  let v := chartFrame KT d hd y hy
  have hdp (j : Fin s) : differentialValue S T f hf x.val (l j) =
      chartFrame KT d hd (f x.val) (proj.mapsTo hx') j :=
    projection_chartFrame hc hd h proj KS KT x.val hx' j
  have hy' : f x.val = y := x.property
  have hlift (j : Fin s) : fiberDifferential (hp := hf) x (l j) = v j :=
    differential_transport_apply x.val y hy' (v j) (l j)
      ((hdp j).trans (chartFrame_transport d hd KT hy' (proj.mapsTo hx') hy j).symm)
  have hframe : chartFrame KS c hc x.val hx' ∘ Fin.cast h =
      Fin.append l (fun j => (G.tangent.equiv x (w j)).val) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [l]
    · rw [Fin.append_right]
      exact (inclusion_chartFrame G hc he h slice KS KF x hx hx' i).symm
  have hunsigned : topCoefficient KS c hc x.val hx' η = topCoefficient KF e he x hx θ := by
    let u := chartFrame KS c hc x.val hx'
    let ξ : Field S (s + (m - s)) := h.symm ▸ η
    have heval := hθ x l w hlift
    have hEval :
        evaluate (TangentSpace S x.val) (s + (m - s)) (ξ x.val)
          (Fin.append l (fun j => (G.tangent.equiv x (w j)).val)) =
        topCoefficient KS c hc x.val hx' η := calc
      _ = evaluate (TangentSpace S x.val) (s + (m - s)) (ξ x.val) (u ∘ Fin.cast h) :=
        congrArg (evaluate (TangentSpace S x.val) (s + (m - s)) (ξ x.val)) hframe.symm
      _ = _ := evaluate_field_cast (R := S) h η x.val u
    exact (heval.trans hEval).symm
  have hb := chart_sign_positive oT σT hσT KT d hd ⟨f x.val, proj.mapsTo hx'⟩
  have hS := chart_sign_positive oS σS hσS KS c hc ⟨x.val, hx'⟩
  have hF' := chart_sign_positive oF σF hσF KF e he ⟨x, hx⟩
  have hFr : oF.val x = fiberRay G o x := congrArg (fun r : RayField G.manifold => r x) hoF
  have hF : IsPositive (fiberRay G o x)
      (signValue (σF.sign e he ⟨x, hx⟩) • exteriorPower.ιMulti ℝ (m - s) w) := hFr ▸ hF'
  let q := f x.val
  let wK : Fin (m - s) → ↥(verticalSpace S T f hf x.val) :=
    fun i => G.tangent.equiv x (w i)
  let frame := chartFrame KS c hc x.val hx'
  let vq := chartFrame KT d hd q (proj.mapsTo hx')
  let εF := σF.sign e he ⟨x, hx⟩
  let εS := σS.sign c hc ⟨x.val, hx'⟩
  let εT := σT.sign d hd ⟨q, proj.mapsTo hx'⟩
  have hv : IsPositive (o.val x.val) (signValue εF • exteriorPower.ιMulti ℝ (m - s) wK) :=
    fiber_positive_wedge G o x (signValue εF) w hF
  have hsign : signValue εS = signValue εT * signValue εF :=
    @signValue_eq_mul_of_ordered (↥(verticalSpace S T f hf x.val)) (TangentSpace S x.val)
      (TangentSpace T q)
      (Specs.Geo06.VerticalBundle.verticalAddCommGroup S T f hf x.val)
      (Specs.Geo06.VerticalBundle.verticalModule S T f hf x.val)
      inferInstance inferInstance inferInstance inferInstance (m - s) s m
      (verticalSpace S T f hf x.val).subtype (differentialValue S T f hf x.val) h
      (o.val x.val) (oT.val q) (oS.val x.val) (ho x.val)
      vq wK l frame hdp hframe εT εF εS hb hv hS
  have hbSign : σT.sign d hd ⟨f x.val, proj.mapsTo hx'⟩ = σT.sign d hd ⟨y, hy⟩ :=
    congrArg (σT.sign d hd) (Subtype.ext hy')
  change εT = σT.sign d hd ⟨y, hy⟩ at hbSign
  change signValue εS * _ = signValue (σT.sign d hd ⟨y, hy⟩) * (signValue εF * _)
  rw [hsign, hbSign, hunsigned, mul_assoc]

private theorem signedCoordinateCoefficient_zero_outside_image
    {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold n k M} (σ : SignedCharts R) (K : FiberCoordinates R)
    (c : ModelChart n k M) (hc : c ∈ R.smoothStructure.val) (η : Field R n)
    (z : Euclidean n) (hz : ¬ ∃ p ∈ c.source, (c p).val = z) :
    signedCoordinateCoefficient σ K c hc η z = 0 := by
  by_contra hne
  obtain ⟨p, _, hp, he⟩ := signedCoefficient_nonzero σ K c hc η z hne
  exact hz ⟨p, hp, he⟩

/-- The fiber form construction commutes with arbitrary continuous chart
weights restricted to the fiber. At top degree the rank equality can be
used before or after weighting. -/
private theorem fiber_form_weight {y : B} (G : FiberGeometry V y)
    (h : s + (m - s) = m) (η : Field S m) (v : Fin s → TangentSpace T y)
    (θ : Field G.manifold (m - s)) (hθ : IsFiberForm G (h.symm ▸ η) v θ)
    (ρ : E → ℝ) :
    IsFiberForm G (h.symm ▸ (fun p => ρ p • η p : Field S m)) v
      (fun x => ρ x.val • θ x) := by
  rw [field_cast_weight h]
  intro x l w hl
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hθ x l w hl]

private theorem field_cast_support {n k l : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold n a M} (h : k = l) (η : Field R l) :
    sectionSupport (h.symm ▸ η : Field R k) = sectionSupport η := by
  subst k
  rfl

/-- Fubini on a single base chart after a finite total-space localization.
The given fiber charts are on the actual canonical fibers. In particular,
the slice coefficient is computed by the same intrinsic contraction as
the pushforward. -/
theorem integral_fiberIntegral_localized
    (h : s + (m - s) = m) (oS : Orientation S) (oT : Orientation T)
    (o : VerticalOrientation V) (ho : HasBaseFirstFiberOrientation h oS oT o)
    (KS : FiberCoordinates S) (KT : FiberCoordinates T)
    (σS : SignedCharts S) (σT : SignedCharts T)
    (hσS : RepresentsSignedCharts oS.val σS) (hσT : RepresentsSignedCharts oT.val σT)
    (d : ModelChart s b B) (hd : d ∈ T.smoothStructure.val)
    (η : CompactTopForm S) (α : CompactTopForm T)
    (hα : sectionSupport α.field ⊆ d.source)
    (hIntegral : IsFiberIntegralInDegree o (l := s) (h.symm ▸ η.field) α.field)
    {ι : Type v} [Fintype ι] (c : ι → ModelChart m a E)
    (hc : ∀ i, c i ∈ S.smoothStructure.val)
    (proj : ∀ i, ProjectsInCoordinates (f := f) (c i) d h)
    (ρ : ι → E → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hsub : ∀ i, sectionSupport (ρ i) ⊆ (c i).source)
    (hone : ∀ x ∈ sectionSupport η.field, ∑ i, ρ i x = 1)
    (slices : ∀ y ∈ d.source, ∃ G : FiberGeometry V y,
      ∃ e : ι → ModelChart (m - s) a (fiber f y),
        (∀ i, e i ∈ G.manifold.smoothStructure.val) ∧
          ∀ i, IsFiberSliceChart (c i) d (e i) h) :
    integralValue oS η = integralValue oT α := by
  classical
  let F : ι → Euclidean m → ℝ := fun i =>
    signedCoordinateCoefficient σS KS (c i) (hc i) (fun p => ρ i p • η.field p)
  let G : ι → Euclidean s → Euclidean (m - s) → ℝ :=
    fun i x z => F i (Fin.append x z ∘ Fin.cast h.symm)
  have hF (i : ι) : Integrable (F i) := by
    let W := weightForm (ρ i) (hρ i) η
    have hW : sectionSupport W.field ⊆ (c i).source :=
      SmoothManifolds.GlobalConstructionResults.weighted_chart_support c ρ hρ hsub η i
    exact Geo06.OrientedIntegration.coordinate_integrable S σS KS (c i) (hc i) W hW
  have hs : integralValue oS η = ∑ i, ∫ z, F i z := by
    rw [integral_weighted_sum oS η ρ hρ hone]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Geo06.OrientedIntegration.integral_spec oS).2.2 σS hσS KS (c i) (hc i)
      (weightForm (ρ i) (hρ i) η) (fun _ hx => hsub i (weight_support η.field (ρ i) hx).1)
  have ht := (Geo06.OrientedIntegration.integral_spec oT).2.2 σT hσT KT d hd α hα
  have hcoeff (x : Euclidean s) :
      signedCoordinateCoefficient σT KT d hd α.field x = ∑ i, ∫ z, G i x z := by
    by_cases hx : ∃ y ∈ d.source, (d y).val = x
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨A, e, he, hslice⟩ := slices y hy
      obtain ⟨oF, θ, hoF, hθ, hval⟩ := hIntegral y A (chartFrame KT d hd y hy)
      obtain ⟨σF, hσF, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs A.manifold oF
      let KF := A.tangent.tangent.fiberCoordinates
      have hsupp : sectionSupport θ.field ⊆ Subtype.val ⁻¹' sectionSupport η.field := by
        have hh := fiber_form_support_subset A hθ
        rwa [field_cast_support h η.field] at hh
      let ρF := fun i (x : fiber f y) => ρ i x.val
      have hρF (i : ι) : Continuous (ρF i) := (hρ i).comp continuous_subtype_val
      have hθsum := integral_weighted_sum oF θ ρF hρF (fun x hx => hone x.val (hsupp hx))
      have hloc (i : ι) :
          integralValue oF (weightForm (ρF i) (hρF i) θ) =
            coordinateIntegral σF KF (e i) (he i) (fun x => ρF i x • θ.field x) := by
        apply (Geo06.OrientedIntegration.integral_spec oF).2.2 σF hσF KF (e i) (he i)
        intro x hx
        have hxρ := (weight_support θ.field (ρF i) hx).1
        have hin : x.val ∈ sectionSupport (ρ i) :=
          sectionSupport_comp_subset (Subtype.val : fiber f y → E) continuous_subtype_val (ρ i) hxρ
        rw [(hslice i).source_eq]
        exact hsub i hin
      simp_rw [hloc] at hθsum
      rw [signedCoefficient_at σT KT d hd α.field ⟨y, hy⟩]
      change signValue (σT.sign d hd ⟨y, hy⟩) *
        evaluate (TangentSpace T y) s (α.field y) (chartFrame KT d hd y hy) = _
      rw [hval, hθsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold coordinateIntegral
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      symm
      exact contracted_signedCoefficient_slice A (hc i) hd (he i) hy h (proj i) (hslice i)
        KS KT KF oS oT o ho oF hoF σS σT σF hσS hσT hσF
        (fun p => ρ i p • η.field p) (fun x => ρ i x.val • θ.field x)
        (fiber_form_weight A h η.field _ θ.field hθ (ρ i)) z
    · rw [signedCoordinateCoefficient_zero_outside_image σT KT d hd α.field x hx]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hz (z : Euclidean (m - s)) : G i x z = 0 := by
        apply signedCoordinateCoefficient_zero_outside_image
        rintro ⟨p, hp, hpz⟩
        apply hx
        refine ⟨f p, (proj i).mapsTo hp, ?_⟩
        funext j
        rw [← (proj i).firstBlock p hp j, hpz]
        simp
      simp only [hz, integral_zero]
  rw [hs, ht]
  unfold coordinateIntegral
  simp_rw [hcoeff]
  have hi (i : ι) : Integrable (fun x : Euclidean s => ∫ z : Euclidean (m - s), G i x z) :=
    (integrable_fin_append_cast h (F i) (hF i)).integral_prod_left
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ => integral_fin_append_cast h _ (hF i))

end FiberCharts
open SmoothManifolds.BoundaryData SmoothManifolds.BoundaryRegularLevelData

/-- At a boundary point the straightening along the given base coordinates
preserves the normal coordinate. Translating the first block removes the
centering of the boundary submersion normal form. -/
theorem projected_chart_at_boundary {s k : ℕ} {b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold ((s + k) + 1) .halfSpace E)
    (T : SmoothManifold s b B) (f : E → B) (hf : IsSmoothMap S T f)
    (D : SmoothManifold (s + k) .euclidean (intrinsicBoundary S))
    (hD : IsNaturalBoundaryStructure S D) (x : intrinsicBoundary S)
    (hsub : SmoothManifolds.MapClassData.IsSubmersionAt D T (fun q => f q.val) x)
    (d : ModelChart s b B) (hd : d ∈ T.smoothStructure.val) (hx : f x.val ∈ d.source)
    (h : s + (((s + k) + 1) - s) = (s + k) + 1) :
    ∃ c ∈ S.smoothStructure.val, x.val ∈ c.source ∧ ProjectsInCoordinates (f := f) c d h := by
  obtain ⟨e, he, hxe⟩ := S.smoothStructure.property.1.1 x.val
  obtain ⟨_, c, hc, hxc, _, hmap, hform⟩ :=
    Geo06.BoundarySubmersionFibers.boundary_submersion_form S T D hD f hf x hsub
      e he d hd hxe hx
  have hA := S.smoothStructure.property.1
  have hmax := S.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA)
    (SmoothManifolds.subset_maximalExtension hA)
  have hc' : c ∈ S.smoothStructure.val := by
    rw [← hmax]
    intro j hj
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun z hz hz' => (hc j hj z hz' hz).2)
      (fun z hz hz' => (hc j hj z hz hz').1)
  let v : Euclidean ((s + k) + 1) := Fin.append (m := s) (n := k + 1) (d (f x.val)).val
    (0 : Euclidean (k + 1))
  let j : OpenPartialHomeomorph (Euclidean ((s + k) + 1)) (Euclidean ((s + k) + 1)) :=
    (Homeomorph.addRight v).toOpenPartialHomeomorph
  have hlast : v (Fin.last (s + k)) = 0 := by
    rw [← Fin.natAdd_last]
    exact Fin.append_right _ (0 : Euclidean (k + 1)) (Fin.last k)
  have hjImage : j.IsImage (halfSpaceSet ((s + k) + 1)) (halfSpaceSet ((s + k) + 1)) := by
    intro z _
    change 0 ≤ z (Fin.last (s + k)) + v (Fin.last (s + k)) ↔ 0 ≤ z (Fin.last (s + k))
    simp [hlast]
  let J := SmoothManifolds.BoundaryInverse.restrictInvariant j _ hjImage (c x.val)
  let C : ModelChart ((s + k) + 1) .halfSpace E := c.trans J
  have hC (z : E) (hz : z ∈ C.source) : (C z).val = (c z).val + v :=
    SmoothManifolds.BoundaryInverse.restrictInvariant_val j _ hjImage (c x.val) (c z) hz.2
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) j j.source := (contDiff_id.add contDiff_const).contDiffOn
  have hJ' : ContDiffOn ℝ (⊤ : ℕ∞) j.symm j.target := (contDiff_id.sub contDiff_const).contDiffOn
  have hcomp := SmoothManifolds.BoundaryRegularLevels.compatibleChart_of_model_change
    S c hc' C j hJ hJ' (fun _ hz => hz.1) (fun z hz => ⟨hz.2, hC z hz⟩)
  refine ⟨C, ?_, ⟨hxc, Set.mem_univ _⟩, ⟨fun _ hz => hmap hz.1, ?_⟩⟩
  · rw [← hmax]
    intro j hj
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun z hz hz' => (hcomp j hj z hz hz').1)
      (fun z hz hz' => (hcomp j hj z hz' hz).2)
  · intro z hz i
    have hi : Fin.cast h (Fin.castAdd (((s + k) + 1) - s) i) =
        Fin.castSucc (Fin.castAdd k i) := Fin.ext rfl
    have hv : v (Fin.castSucc (Fin.castAdd k i)) = (d (f x.val)).val i := by
      change Fin.append (d (f x.val)).val (0 : Euclidean (k + 1))
        (Fin.castSucc (Fin.castAdd k i)) = _
      exact Fin.append_left _ _ i
    rw [hC z hz, hi, Pi.add_apply, hv, (hform z hz.1).2.1 i]
    exact sub_add_cancel _ _


section ProjectedCovers
open private mem_modelFace_iff_not_mem_interior from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
open Specs.Geo06.OrientedFiberIntegral (IsFiberSubmersion)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open scoped Topology
variable {m s : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold s b B}
    {f : E → B} {hf : IsSmoothMap S T f} {V : VerticalTangentBundle S T f hf}

/-- The remaining geometric input is a base chart whose inverse image
is covered by genuine projection coordinates. The rank-zero condition
ensures that a zero-dimensional slice can be inserted in the total model. -/
structure HasProjectedChartCover (d : ModelChart s b B) (h : s + (m - s) = m) : Prop where
  model_zero : m - s = 0 → ∀ y ∈ d.source, (d y).val ∈ modelSet s a
  charts : ∀ x : E, f x ∈ d.source →
    ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧ ProjectsInCoordinates (f := f) c d h

private theorem exists_base_chart_interior_model
    (hT : intrinsicBoundary T = ∅) (a : ModelKind) (y : B) :
    ∃ d ∈ T.smoothStructure.val, y ∈ d.source ∧
      ∀ z ∈ d.source, (d z).val ∈ interior (modelSet s a) := by
  obtain ⟨d, hd, hy⟩ := T.smoothStructure.property.1.1 y
  cases a with
  | euclidean =>
    exact ⟨d, hd, hy, fun z _ => by simp [modelSet]⟩
  | halfSpace =>
    cases b with
    | halfSpace =>
      refine ⟨d, hd, hy, fun z hz => ?_⟩
      by_contra hn
      have hz' := (SmoothManifolds.intrinsicBoundary_iff_chart T d hd z hz).mpr
        ((mem_modelFace_iff_not_mem_interior (d z)).mpr hn)
      simp [hT] at hz'
    | euclidean =>
      let v : Euclidean s := 1 - (d y).val
      let j : OpenPartialHomeomorph (Euclidean s) (Euclidean s) :=
        (Homeomorph.addRight v).toOpenPartialHomeomorph
      have him : j.IsImage (modelSet s .euclidean) (modelSet s .euclidean) :=
        fun _ _ => by simp [modelSet]
      let r := SmoothManifolds.BoundaryInverse.restrictInvariant j _ him (d y)
      let C : ModelChart s .euclidean B := d.trans r
      have hCy : y ∈ C.source := ⟨hy, mem_univ _⟩
      have hC (x : B) (hx : x ∈ C.source) : (C x).val = (d x).val + v :=
        SmoothManifolds.BoundaryInverse.restrictInvariant_val j _ him (d y) (d x) hx.2
      have h1 : (1 : Euclidean s) ∈ interior (modelSet s .halfSpace) := by
        cases s with
        | zero => simp [modelSet, halfSpaceSet]
        | succ s =>
          have hopen : IsOpen {w : Euclidean (s + 1) | 0 < w (Fin.last s)} :=
            isOpen_lt continuous_const (continuous_apply _)
          have hsub : {w : Euclidean (s + 1) | 0 < w (Fin.last s)} ⊆
              modelSet (s + 1) .halfSpace := fun z hz => by
                change 0 ≤ z (Fin.last s)
                exact le_of_lt hz
          apply interior_maximal hsub hopen
          change 0 < (1 : ℝ)
          exact zero_lt_one
      have hCyi : (C y).val ∈ interior (modelSet s .halfSpace) := by
        rw [hC y hCy, show (d y).val + v = 1 by simp [v]]
        exact h1
      let W := C.source ∩ (fun z => (C z).val) ⁻¹' interior (modelSet s .halfSpace)
      have hW : IsOpen W := C.isOpen_inter_preimage
        (isOpen_interior.preimage continuous_subtype_val)
      let c := C.restrOpen W hW
      have hj : ContDiffOn ℝ (⊤ : ℕ∞) j j.source :=
        (contDiff_id.add contDiff_const).contDiffOn
      have hji : ContDiffOn ℝ (⊤ : ℕ∞) j.symm j.target :=
        (contDiff_id.sub contDiff_const).contDiffOn
      have hcompat := SmoothManifolds.BoundaryRegularLevels.compatibleChart_of_model_change
        T d hd c j hj hji (fun _ hz => hz.1.1) (fun z hz => ⟨hz.1.2, hC z hz.1⟩)
      have hmax := T.smoothStructure.property.2 _
        (SmoothManifolds.maximalExtension_isContDiffAtlas T.smoothStructure.property.1)
        (SmoothManifolds.subset_maximalExtension T.smoothStructure.property.1)
      refine ⟨c, ?_, ⟨hCy, hCy, hCyi⟩, fun _ hz => hz.2.2⟩
      rw [← hmax]
      intro e he
      exact SmoothManifolds.contDiffCompatible_of_germs
        (fun z hz hz' => (hcompat e he z hz hz').1)
        (fun z hz hz' => (hcompat e he z hz' hz).2)

include V in
theorem projected_chart_cover_of_submersion (H : IsFiberSubmersion S T f)
    (h : s + (m - s) = m) (y : B) :
    ∃ d ∈ T.smoothStructure.val, y ∈ d.source ∧
      HasProjectedChartCover (S := S) (f := f) d h := by
  obtain ⟨d, hd, hy, hmod⟩ := exists_base_chart_interior_model (T := T) H.base_boundary a y
  refine ⟨d, hd, hy, ⟨fun _ z hz => interior_subset (hmod z hz), ?_⟩⟩
  intro x hx
  by_cases hb : x ∈ intrinsicBoundary S
  · cases a with
    | euclidean =>
      change x ∈ SmoothManifolds.intrinsicBoundary S at hb
      rw [SmoothManifolds.intrinsicBoundary_euclidean S] at hb
      exact (notMem_empty _ hb).elim
    | halfSpace =>
      obtain ⟨D, hD, hsubD⟩ := H.boundary_submersion
      let x' : intrinsicBoundary S := ⟨x, hb⟩
      have hm := SmoothManifolds.BoundaryRegularLevels.submersionAt_dimension_le
        D T (fun q => f q.val) x' (hsubD x')
      have hm0 : 0 < m := by
        by_contra! h
        have hmz : m = 0 := Nat.eq_zero_of_le_zero h
        subst m
        change x ∈ SmoothManifolds.intrinsicBoundary S at hb
        rw [SmoothManifolds.intrinsicBoundary_zero S] at hb
        exact notMem_empty _ hb
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (s + k) + 1 := ⟨m - s - 1, by omega⟩
      exact projected_chart_at_boundary S T f hf D hD x' (hsubD x') d hd hx h
  · exact projected_chart_at_interior (V := V) x hb d hd hx h (fun _ => hmod (f x) hx)

open Specs.Geo06.OrientedFiberIntegral
open SmoothManifolds.GlobalConstructionResults (weightForm weight_support)
open SmoothManifolds.BundleOperationsData (CotangentBundle)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)

/-- The scalar integral comparison from a cover by adapted base charts.
The model and differential facts for individual fiber slices are derived
from their inherited topology and the canonical smoothness test. -/
theorem integral_fiberIntegral_of_projected_chart_cover
    [CompactSpace E] [CompactSpace B] (hsub : IsFiberSubmersion S T f)
    (hsurj : Function.Surjective f)
    (h : s + (m - s) = m) (oS : Orientation S) (oT : Orientation T)
    (o : VerticalOrientation V) (ho : HasBaseFirstFiberOrientation h oS oT o)
    (η : CompactTopForm S) (α : CompactTopForm T)
    (hα : IsFiberIntegralInDegree o (l := s) (h.symm ▸ η.field) α.field)
    (cover : ∀ y : B, ∃ d ∈ T.smoothStructure.val,
      y ∈ d.source ∧ HasProjectedChartCover (S := S) (f := f) d h) :
    integralValue oS η = integralValue oT α := by
  classical
  letI : T2Space E := S.topologicalManifold.hausdorff
  letI : T2Space B := T.topologicalManifold.hausdorff
  let I := {d : ModelChart s b B // d ∈ T.smoothStructure.val ∧
    HasProjectedChartCover (S := S) (f := f) d h}
  have hcover : (univ : Set B) ⊆ ⋃ i : I, i.val.source := by
    intro y _
    obtain ⟨d, hd, hy, hcd⟩ := cover y
    exact mem_iUnion.mpr ⟨⟨d, hd, hcd⟩, hy⟩
  obtain ⟨n, D, ρ, hρ, hD, hsum⟩ := exists_finite_localizers isCompact_univ
    (fun i : I => i.val.source) (fun i => i.val.open_source) hcover
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).1)
  let ηi := fun i => weightForm (ρ i ∘ f) ((hρ i).comp hcont) η
  let αi := fun i => weightForm (ρ i) (hρ i) α
  let KS := V.source.tangent.fiberCoordinates
  let KT := V.target.tangent.fiberCoordinates
  obtain ⟨σS, hσS, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs S oS
  obtain ⟨σT, hσT, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs T oT
  rw [integral_weighted_sum oS η (fun i => ρ i ∘ f) (fun i => (hρ i).comp hcont)
      (fun x _ => hsum (f x) (mem_univ _)),
    integral_weighted_sum oT α ρ hρ (fun x _ => hsum x (mem_univ _))]
  apply Finset.sum_congr rfl
  intro i _
  let d := (D i).val
  have hd := (D i).property.1
  have hcd := (D i).property.2
  let J := {c : ModelChart m a E // c ∈ S.smoothStructure.val ∧
    ProjectsInCoordinates (f := f) c d h}
  have hcoverE : sectionSupport (ηi i).field ⊆ ⋃ j : J, j.val.source := by
    intro x hx
    have hSupp := (weight_support η.field (ρ i ∘ f) hx).1
    have hb := hD i (sectionSupport_comp_subset f hcont (ρ i) hSupp)
    obtain ⟨c, hc, hx', proj⟩ := hcd.charts x hb
    exact mem_iUnion.mpr ⟨⟨c, hc, proj⟩, hx'⟩
  obtain ⟨k, C, χ, hχ, hC, hone⟩ := exists_finite_localizers (ηi i).compact_support
    (fun j : J => j.val.source) (fun j => j.val.open_source) hcoverE
  have hpushed : IsFiberIntegralInDegree o (h.symm ▸ (ηi i).field) (αi i).field := by
    rw [show (ηi i).field = (fun x => (ρ i ∘ f) x • η.field x) from rfl, field_cast_weight h]
    exact isFiberIntegralInDegree_weight hα (ρ i)
  have hαloc : sectionSupport (αi i).field ⊆ d.source :=
    fun _ hx => hD i (weight_support α.field (ρ i) hx).1
  apply integral_fiberIntegral_localized h oS oT o ho KS KT σS σT hσS hσT d hd
    (ηi i) (αi i) hαloc hpushed (fun j => (C j).val)
    (fun j => (C j).property.1) (fun j => (C j).property.2) χ hχ hC hone
  intro y hy
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hf hsub V y
  obtain ⟨x, hx⟩ := hsurj y
  letI : Nonempty (fiber f y) := ⟨⟨x, hx⟩⟩
  have hIns (z : ModelSpace (m - s) a) :
      (Fin.append (d y).val z.val ∘ Fin.cast h.symm) ∈ modelSet m a :=
    (append_mem_model h a (d y).val z.val (fun hz => hcd.model_zero hz y hy)).mpr z.property
  choose e he using fun j =>
    exists_fiber_slice_chart (C j).val d hy h (C j).property.2 hIns (tail_mem_model h a)
  exact ⟨G, e, fun j => fiber_slice_chart_mem G (C j).property.1 h (he j), he⟩

private theorem regular_field_cast {n k l : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold n a M} (C : CotangentBundle R)
    (h : k = l) (η : Field R l) (hη : SmoothManifolds.ExteriorDerivativeData.IsRegularField C ⊤ l η) :
    SmoothManifolds.ExteriorDerivativeData.IsRegularField C ⊤ k (h.symm ▸ η) := by
  subst k
  exact hη

end ProjectedCovers

/-- Fubini for the actual compact ordinary-boundary submersion, with the
total orientation induced in base-first order. -/
theorem integral_fiberIntegral : Specs.Geo06.OrientedSubmersionFubini.integral_fiberIntegralType.{u} := by
  intro m s a b E B _ _ _ _ S T f hf V hs hsurj h oS oT o ho η α hη hα
  let ω : Field S (s + (m - s)) := h.symm ▸ η.field
  have hreg : SmoothManifolds.ExteriorDerivativeData.IsRegularField V.source ⊤ (s + (m - s)) ω :=
    regular_field_cast (R := S) V.source h η.field hη
  have hout := (Geo06.OrientedFiberIntegral.fiber_integral_spec o hs ω hreg).1
  have ha : Specs.Geo06.OrientedFiberIntegral.IsFiberIntegralInDegree o ω α.field :=
    hα.symm ▸ hout
  exact integral_fiberIntegral_of_projected_chart_cover hs hsurj h oS oT o ho η α ha
    (projected_chart_cover_of_submersion (V := V) hs h)


end Geo06.OrientedSubmersionFubini
