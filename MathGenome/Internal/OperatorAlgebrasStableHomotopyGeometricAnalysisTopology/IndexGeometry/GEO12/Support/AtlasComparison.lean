import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.AtlasComparison
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open scoped Manifold ContDiff Topology
open SmoothManifolds Filter Set
namespace IndexGeometry.GEO12.Support.AtlasComparison
open IndexGeometry.GEO12.Atlas

theorem maximal : Specs.IndexGeometry.GEO12.Atlas.maximal := by
  intro M
  have h := M.presentation.smoothStructure.property
  have hc : IsContDiffAtlas ⊤ (chartsOf M) :=
    ⟨fun p => ⟨chart M p, chart_mem_atlas _ p, mem_chart_source _ p⟩,
      fun c hc d hd => h.1.2 c (M.compatible hc) d (M.compatible hd)⟩
  exact h.2 _ (maximalExtension_isContDiffAtlas hc)
    (atlas_subset_maximalExtension h.1 M.compatible)

variable {M N : Manifold} {f : M → N}

theorem extValue (M : Manifold) (x y : M) :
    extChartAt M.model x y = (chart M x y).val :=
  M.inclusion _

theorem writtenGerm (x : M) (H : ModelData.Euclidean M.dim → ModelData.Euclidean N.dim)
    (he : (fun y => H (chart M x y).val) =ᶠ[𝓝 x] (fun y => (chart N (f x) (f y)).val)) :
    writtenInExtChartAt M.model N.model x f =ᶠ[𝓝[range M.model] extChartAt M.model x x] H := by
  rw [← map_extChartAt_nhds]
  apply eventually_map.mpr
  filter_upwards [he, extChartAt_source_mem_nhds (I := M.model) x] with y hy hs
  change extChartAt N.model (f x) (f ((extChartAt M.model x).symm (extChartAt M.model x y))) =
    H (extChartAt M.model x y)
  rw [(extChartAt M.model x).left_inv hs, extValue, extValue, hy]

theorem smoothOfGenome (h : IsSmoothMap M.presentation N.presentation f) : Smooth M N f := by
  intro x
  refine contMDiffAt_iff.mpr ⟨(h x).1, ?_⟩
  obtain ⟨U, ho, hx, H, hd, he⟩ := (h x).2 (chart M x) (M.compatible (chart_mem_atlas _ x))
    (chart N (f x)) (N.compatible (chart_mem_atlas _ _)) (mem_chart_source _ _) (mem_chart_source _ _)
  change (chart M x x).val ∈ U at hx
  rw [← extValue] at hx
  exact (hd.contDiffAt (ho.mem_nhds hx)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    (writtenGerm (f := f) x H he) (mem_range_self _)

theorem differentialComparison : Specs.IndexGeometry.GEO12.Atlas.differentialComparison := by
  intro M N f h x v
  have hm := M.compatible (chart_mem_atlas _ x)
  have hn := N.compatible (chart_mem_atlas _ (f x))
  obtain ⟨U, ho, hx, H, hd, he⟩ := (h x).2 (chart M x) hm (chart N (f x)) hn
    (mem_chart_source _ _) (mem_chart_source _ _)
  have jac := differential_jacobian M.presentation N.presentation f h x _
    (differential_spec _ _ _ h x) (chart M x) (chart N (f x)) hm hn
    (mem_chart_source _ _) (mem_chart_source _ _) (coords M x) (coords N (f x))
    ⟨coordinateGerm _ _ _ hm (mem_chart_source _ _), fun _ => rfl, fun _ _ => rfl⟩
    ⟨coordinateGerm _ _ _ hn (mem_chart_source _ _), fun _ => rfl, fun _ _ => rfl⟩
    U H ho hx hd he (tangentEquiv M x v)
  change (chart M x x).val ∈ U at hx
  rw [← extValue] at hx
  have ge := writtenGerm (f := f) x H he
  have der := ((hd.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have eq := (der.hasFDerivWithinAt.congr_of_eventuallyEq ge
    (ge.self_of_nhdsWithin (mem_range_self _))).fderivWithin
      (M.model.uniqueDiffWithinAt_image)
  apply (coords N (f x)).injective
  rw [jac, ← extValue]
  have md : MDifferentiableAt M.model N.model f x :=
    (show ContMDiffAt M.model N.model ∞ f x from smoothOfGenome h x).mdifferentiableAt (by simp)
  simp only [tangentEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    mfderiv, ite_eq_left md, eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]

theorem pullbacks : Specs.IndexGeometry.GEO12.Atlas.pullbacks := by
  intro M N E R f hf
  let S : RealForm N (E.pullback f hf) :=
    { B := R.B.pullback f hf
      indices := R.indices
      e := fun x => R.e (f x)
      patch := by
        funext x
        exact congrArg (fun P => f ⁻¹' P) (congrFun R.patch (f x))
      re := fun a x => R.re (f a) (f x)
      im := fun a x => R.im (f a) (f x) }
  exact ⟨S, rfl, fun _ _ => HEq.rfl⟩

theorem complexScalar {U : Set M} {g : M → ℂ} :
    ScalarOn M U g ↔ ScalarOn M U (fun x => (g x).re) ∧ ScalarOn M U (fun x => (g x).im) := by
  constructor
  · intro h
    exact ⟨Complex.reCLM.contMDiff.comp_contMDiffOn h,
      Complex.imCLM.contMDiff.comp_contMDiffOn h⟩
  · rintro ⟨hr, hi⟩
    unfold ScalarOn at hr hi
    exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (hr.prodMk_space hi)

variable {E : SmoothBundle M ℂ} (R : RealForm M E)

theorem transport_iff (U : Set M) (s : ∀ x, E.fiber x) :
    E.SectionOn U s ↔ R.B.SectionOn U (R.transport s) := by
  unfold SmoothBundle.SectionOn RealForm.transport
  rw [R.patch]
  constructor
  · intro h a j
    obtain ⟨i, rfl⟩ := R.indices.surjective j
    cases i with
    | inl i => rw [funext fun x => R.re a x (s x) i]; exact (complexScalar.mp (h a i)).1
    | inr i => rw [funext fun x => R.im a x (s x) i]; exact (complexScalar.mp (h a i)).2
  · intro h a i
    apply complexScalar.mpr
    rw [← funext fun x => R.re a x (s x) i, ← funext fun x => R.im a x (s x) i]
    exact And.intro (h a (R.indices (.inl i))) (h a (R.indices (.inr i)))

def back (s : ∀ x, R.B.fiber x) : ∀ x, E.fiber x := fun x => (R.e x).symm (s x)

@[simp] theorem transport_back (s : ∀ x, R.B.fiber x) : R.transport (back R s) = s :=
  funext fun x => (R.e x).apply_symm_apply _

@[simp] theorem back_transport (s : ∀ x, E.fiber x) : back R (R.transport s) = s :=
  funext fun x => (R.e x).symm_apply_apply _

theorem back_smooth {U : Set M} {s : ∀ x, R.B.fiber x} (h : R.B.SectionOn U s) :
    E.SectionOn U (back R s) := (transport_iff R _ _).mpr (by rwa [transport_back])

theorem J_apply (x : M) (v : E.fiber x) :
    R.J x (R.e x v) = R.e x (Complex.I • v) := by
  unfold RealForm.J
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, (R.e x).symm_apply_apply v]
  rfl

theorem realSections : Specs.IndexGeometry.GEO12.Atlas.realSections := by
  intro M E R
  refine ⟨transport_iff R, ?_, ?_⟩
  · intro x v
    obtain ⟨w, rfl⟩ := (R.e x).surjective v
    change E.fiber x at w
    rw [J_apply, J_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
    exact map_neg (R.e x) w
  · intro U s h
    have hs := back_smooth R h
    have hI : E.SectionOn U (fun y => Complex.I • back R s y) := by
      intro a i
      simp_rw [map_smul, Pi.smul_apply]
      exact (Complex.I • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn (hs a i)
    convert (transport_iff R _ _).mp hI using 1
    funext x
    exact (congrArg (R.J x) ((R.e x).apply_symm_apply (s x)).symm).trans (J_apply R x _)

private def splitFrame {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (L : V ≃ₗ[ℂ] (Fin n → ℂ)) :
    RestrictScalars ℝ ℂ V ≃ₗ[ℝ] (Fin (n + n) → ℝ) where
  toFun v j := Sum.elim (fun i => (L v i).re) (fun i => (L v i).im) (finSumFinEquiv.symm j)
  invFun w := L.symm (fun i => ⟨w (finSumFinEquiv (.inl i)), w (finSumFinEquiv (.inr i))⟩)
  left_inv v := by
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    exact L.symm_apply_apply v
  right_inv w := by
    funext j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> simp only [Equiv.symm_apply_apply, L.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  map_add' u v := by
    funext j
    change V at u v
    change Sum.elim (fun i => (L (u + v) i).re) (fun i => (L (u + v) i).im)
      (finSumFinEquiv.symm j) = _
    cases h : finSumFinEquiv.symm j <;> simp [h]
  map_smul' r v := by
    funext j
    change V at v
    change Sum.elim (fun i => (L ((r : ℂ) • v) i).re) (fun i => (L ((r : ℂ) • v) i).im)
      (finSumFinEquiv.symm j) = _
    cases h : finSumFinEquiv.symm j <;> simp only [map_smul, Pi.smul_apply, h, Sum.elim_inl, Sum.elim_inr, RingHom.id_apply] <;> simp

private theorem split_apply {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (L : V ≃ₗ[ℂ] (Fin n → ℂ)) (v : RestrictScalars ℝ ℂ V) (j : Fin n ⊕ Fin n) :
    splitFrame L v (finSumFinEquiv j) =
      Sum.elim (fun i => (L v i).re) (fun i => (L v i).im) j :=
  congrArg (Sum.elim (fun i => (L v i).re) (fun i => (L v i).im))
    (finSumFinEquiv.symm_apply_apply j)

theorem realForms : Specs.IndexGeometry.GEO12.Atlas.realForms := by
  intro M E
  let B : SmoothBundle M ℝ :=
    { rank := E.rank + E.rank
      fiber := fun x => RestrictScalars ℝ ℂ (E.fiber x)
      module := fun x => RestrictScalars.module ℝ ℂ (E.fiber x)
      patch := E.patch
      opened := E.opened
      covers := E.covers
      coord := fun a x => splitFrame (E.coord a x)
      transition := by
        intro a b v j
        let w : Fin E.rank → ℂ := fun i =>
          ⟨v (finSumFinEquiv (.inl i)), v (finSumFinEquiv (.inr i))⟩
        obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
        cases i with
        | inl i =>
          refine Eq.mpr (congrArg (ScalarOn M (E.patch a ∩ E.patch b)) (funext fun x => split_apply (E.coord a x) ((splitFrame (E.coord b x)).symm v) (.inl i))) ?_
          exact (complexScalar.mp (E.transition a b w i)).1
        | inr i =>
          refine Eq.mpr (congrArg (ScalarOn M (E.patch a ∩ E.patch b)) (funext fun x => split_apply (E.coord a x) ((splitFrame (E.coord b x)).symm v) (.inr i))) ?_
          exact (complexScalar.mp (E.transition a b w i)).2 }
  exact ⟨{ B := B
           indices := finSumFinEquiv
           e := fun _ => LinearEquiv.refl ℝ _
           patch := rfl
           re := fun a x v i => split_apply (E.coord a x) v (.inl i)
           im := fun a x v i => split_apply (E.coord a x) v (.inr i) }⟩

theorem metrics : Specs.IndexGeometry.GEO12.Atlas.metrics := by
  intro M E R h
  let g : R.B.Metric :=
    { h := fun x v w => (h.h x ((R.e x).symm v) ((R.e x).symm w)).re
      add := by
        intro x u v w
        erw [map_add, h.add, Complex.add_re]
      linear := by
        intro x a v w
        rw [map_smul]
        change (h.h x ((a : ℂ) • (@id (E.fiber x) ((R.e x).symm v))) _).re = _
        erw [h.linear]
        simp; exact Or.inl rfl
      hermitian := by
        intro x v w
        erw [h.hermitian]
        simp
      positive := by
        intro x v hv
        exact h.positive x _ ((map_ne_zero_iff (R.e x).symm (R.e x).symm.injective).mpr hv)
      smooth := by
        intro U ho s t hs ht
        exact (complexScalar.mp (h.smooth U ho _ _ (back_smooth R hs) (back_smooth R ht))).1 }
  have hg (x : M) (v w : E.fiber x) : g.h x (R.e x v) (R.e x w) = (h.h x v w).re := by
    change (h.h x ((R.e x).symm (R.e x v)) ((R.e x).symm (R.e x w))).re = _
    rw [(R.e x).symm_apply_apply v, (R.e x).symm_apply_apply w]
  refine ⟨g, fun x v w => ?_⟩
  rw [J_apply, hg, hg, h.hermitian x (Complex.I • w) v, h.linear, h.hermitian x v w]
  apply Complex.ext <;> simp

theorem complexDerivative {g : M → ℝ} {x : M} (hg : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ g x)
    (v : Tangent M x) :
    @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (Complex.ofRealCLM ∘ g) x v) =
      ((@id ℝ (mfderiv M.model 𝓘(ℝ, ℝ) g x v)) : ℂ) := by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ Complex.ofRealCLM (g x) :=
    Complex.ofRealCLM.contMDiff _
  rw [mfderiv_comp x (hc.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

theorem connections : Specs.IndexGeometry.GEO12.Atlas.connections := by
  intro M E R D
  let A : R.B.Connection :=
    { D := fun s x => (R.e x).toLinearMap.comp (D.D (back R s) x)
      smooth := by
        intro U ho s X hs hX
        exact (transport_iff R _ _).mp (D.smooth U ho _ X (back_smooth R hs) hX)
      locality := by
        intro U ho s t hs ht he x hx
        rw [D.locality U ho _ _ (back_smooth R hs) (back_smooth R ht)
          (fun y hy => congrArg (R.e y).symm (he y hy)) x hx]
      add := by
        intro U ho s t hs ht x hx
        have hb : back R (fun y => s y + t y) = fun y => back R s y + back R t y :=
          funext fun y => map_add (R.e y).symm _ _
        rw [hb, D.add U ho _ _ (back_smooth R hs) (back_smooth R ht) x hx]
        exact LinearMap.ext fun v => map_add (R.e x) _ _
      leibniz := by
        intro U ho g s hg hs x hx v
        have hb : back R (fun y => g y • s y) =
            fun y => (Complex.ofRealCLM ∘ g) y • back R s y :=
          funext fun y => map_smul (R.e y).symm (g y) (s y)
        have hd := D.leibniz U ho (Complex.ofRealCLM ∘ g) (back R s)
          (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hg) (back_smooth R hs) x hx v
        have hg' : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ g x :=
          ContMDiffOn.contMDiffAt hg (ho.mem_nhds hx)
        rw [complexDerivative hg' v] at hd
        rw [hb]
        let r := @id ℝ (mfderiv M.model 𝓘(ℝ, ℝ) g x v)
        let w := D.D (back R s) x v
        have key : D.D (fun y => (Complex.ofRealCLM ∘ g) y • back R s y) x v =
            r • (R.e x).symm (s x) + g x • w := hd
        change R.e x (D.D _ x v) = r • s x + g x • R.e x w
        rw [key, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply] }
  refine ⟨A, fun s x v => ?_⟩
  change R.e x (D.D (back R (R.transport s)) x v) = _
  rw [back_transport]

/-- Local extension on a relative neighborhood. The single open set works
for every order of differentiation. -/
def ExtendsAt {n : ℕ} (A : Set (ModelData.Euclidean n)) (p : ModelData.Euclidean n) :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (g : ModelData.Euclidean n → F) (s : Set (ModelData.Euclidean n)),
    s ∈ 𝓝[A] p → ContDiffOn ℝ ∞ g s →
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ H, ContDiffOn ℝ ∞ H U ∧ H =ᶠ[𝓝[A] p] g

theorem extendsAtInterior {n : ℕ} {A : Set (ModelData.Euclidean n)} {p}
    (h : p ∈ interior A) : ExtendsAt A p := by
  intro F _ _ _ g s hs hg
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h)] at hs
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp hs
  exact ⟨U, ho, hp, g, hg.mono hU, EventuallyEq.rfl⟩

theorem modelRange (M : Manifold) :
    range M.model = ModelData.modelSet M.dim M.kind := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    rw [M.inclusion]
    exact u.property
  · intro hz
    exact ⟨⟨z,hz⟩, M.inclusion _⟩

theorem genomeOfExtensions (h : Smooth M N f)
    (ext : ∀ x : M, ExtendsAt (range M.model) (extChartAt M.model x x)) :
    IsSmoothMap M.presentation N.presentation f := by
  intro x
  obtain ⟨hc, hd⟩ := contMDiff_iff.mp h
  refine (manifoldContDiffAt_iff_oneChart ⊤ _ _ M.presentation.smoothStructure.property.1
    N.presentation.smoothStructure.property.1 f x).mpr
    ⟨hc.continuousAt, chart M x, M.compatible (chart_mem_atlas _ x), chart N (f x),
      N.compatible (chart_mem_atlas _ _), mem_chart_source _ _, mem_chart_source _ _, ?_⟩
  have hn := hc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := N.model) (f x))
  rw [← map_extChartAt_symm_nhdsWithin_range (I := M.model) x] at hn
  obtain ⟨U, ho, hx, H, hH, he⟩ := ext x _ _ _
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := M.model) x) hn) (hd x (f x))
  rw [extValue] at hx
  refine ⟨U, ho, hx, H, hH, ?_⟩
  rw [← map_extChartAt_nhds] at he
  filter_upwards [eventually_map.mp he, extChartAt_source_mem_nhds (I := M.model) x] with y hy hs
  change H (extChartAt M.model x y) =
    extChartAt N.model (f x) (f ((extChartAt M.model x).symm (extChartAt M.model x y))) at hy
  rw [(extChartAt M.model x).left_inv hs, extValue, extValue] at hy
  exact hy

theorem scalarOfAmbient {U : Set M} {g : M → ℝ} (h : ambientScalar M U g) :
    ScalarOn M U g := by
  intro x hx
  obtain ⟨hc, hd⟩ := (scalarContDiffAt_iff _ _ _ _).mp (h x hx)
  obtain ⟨V, ho, hp, H, hH, he⟩ := hd (chart M x) (M.compatible (chart_mem_atlas _ _))
    (mem_chart_source _ _)
  apply ContMDiffAt.contMDiffWithinAt
  refine contMDiffAt_iff.mpr ⟨hc, ?_⟩
  rw [← extValue] at hp
  apply (hH.contDiffAt (ho.mem_nhds hp)).contDiffWithinAt.congr_of_eventuallyEq_of_mem _
    (show extChartAt M.model x x ∈ range M.model from ⟨chart M x x, rfl⟩)
  rw [← map_extChartAt_nhds]
  apply eventually_map.mpr
  filter_upwards [he, extChartAt_source_mem_nhds (I := M.model) x] with y hy hs
  change g ((extChartAt M.model x).symm (extChartAt M.model x y)) = H (extChartAt M.model x y)
  rw [(extChartAt M.model x).left_inv hs, extValue, hy]

theorem scalarOfExtensions {U : Set M} (ho : IsOpen U) {g : M → ℝ} (h : ScalarOn M U g)
    (ext : ∀ x ∈ U, ExtendsAt (range M.model) (extChartAt M.model x x)) :
    ambientScalar M U g := by
  intro x hx
  apply scalarContDiffAt_of_chart M.presentation.smoothStructure.property.1
    (M.compatible (chart_mem_atlas _ x)) (mem_chart_source _ _)
  have hd := (contMDiffOn_iff.mp h).2 x (g x)
  rw [extChartAt_model_space_eq_id] at hd
  have hn := ho.mem_nhds hx
  rw [← map_extChartAt_symm_nhdsWithin_range (I := M.model) x] at hn
  obtain ⟨V, hv, hp, H, hH, he⟩ := ext x hx ℝ (g ∘ (extChartAt M.model x).symm) _
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := M.model) x) hn)
    (hd.mono (fun _ hy => ⟨hy.1, hy.2, trivial⟩))
  rw [extValue] at hp
  refine ⟨V, hv, hp, H, hH, ?_⟩
  rw [← map_extChartAt_nhds] at he
  filter_upwards [eventually_map.mp he, extChartAt_source_mem_nhds (I := M.model) x] with y hy hs
  change H (extChartAt M.model x y) = g ((extChartAt M.model x).symm (extChartAt M.model x y)) at hy
  rw [(extChartAt M.model x).left_inv hs, extValue] at hy
  exact hy

theorem atNonboundary (x : M) (h : x ∉ M.model.boundary M) :
    ExtendsAt (range M.model) (extChartAt M.model x x) :=
  extendsAtInterior ((M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr h)

theorem mapsWithoutBoundary (h : M.model.boundary M = ∅) :
    Smooth M N f ↔ IsSmoothMap M.presentation N.presentation f :=
  ⟨fun hf => genomeOfExtensions hf (fun x => atNonboundary x (by simp [h])), smoothOfGenome⟩

theorem scalarsAwayFromBoundary {U : Set M} (ho : IsOpen U)
    (hb : Disjoint U (M.model.boundary M)) (g : M → ℝ) :
    ScalarOn M U g ↔ ambientScalar M U g :=
  ⟨fun hg => scalarOfExtensions ho hg (fun x hx => atNonboundary x (Set.disjoint_left.mp hb hx)),
    scalarOfAmbient⟩

theorem sectionComparison {B : SmoothBundle M ℝ} {U : Set M} (ho : IsOpen U)
    (ext : ∀ x ∈ U, ExtendsAt (range M.model) (extChartAt M.model x x)) (s : ∀ x, B.fiber x) :
    B.SectionOn U s ↔ ∀ a i, ambientScalar M (U ∩ B.patch a)
      (fun x => B.coord a x (s x) i) :=
  ⟨fun h a i => scalarOfExtensions (ho.inter (B.opened a)) (h a i) (fun x hx => ext x hx.1),
    fun h a i => scalarOfAmbient (h a i)⟩

/-- The Euclidean extension problem left after localization. -/
def HalfSpaceExtension : Prop :=
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (g : ModelData.Euclidean (n + 1) → F), HasCompactSupport g →
    ContDiffOn ℝ ∞ g (ModelData.halfSpaceSet (n + 1)) →
    ∃ H, ContDiff ℝ ∞ H ∧ EqOn H g (ModelData.halfSpaceSet (n + 1))

theorem localizeExtension {n : ℕ} {A : Set (ModelData.Euclidean n)}
    (globalExt : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (g : ModelData.Euclidean n → F), HasCompactSupport g → ContDiffOn ℝ ∞ g A →
      ∃ H, ContDiff ℝ ∞ H ∧ EqOn H g A) (p : ModelData.Euclidean n) :
    ExtendsAt A p := by
  intro F _ _ _ g s hs hd
  obtain ⟨V, hv, ho, hp⟩ := mem_nhdsWithin.mp hs
  obtain ⟨b, hb, hk, hdiff, _, hone⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hv.mem_nhds ho)
  let c := fun y => Real.smoothTransition (2 * b y)
  have hc : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hdiff)
  have hsup : tsupport (fun y => c y • g y) ⊆ tsupport b := by
    apply closure_mono
    intro y hy
    contrapose! hy
    simp only [Function.mem_support, ne_eq, not_not] at hy ⊢
    simp [c, hy]
  have hd' : ContDiffOn ℝ ∞ (fun y => c y • g y) A := by
    intro y hy
    by_cases ht : y ∈ tsupport b
    · exact hc.contDiffWithinAt.smul ((hd y (hp ⟨hb ht, hy⟩)).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (hb ht)))
          self_mem_nhdsWithin) hp))
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsup y) ht)) |>.contDiffWithinAt
  obtain ⟨H, hH, he⟩ := globalExt F _ (hk.of_isClosed_subset (isClosed_tsupport _) hsup) hd'
  refine ⟨univ, isOpen_univ, mem_univ _, H, hH.contDiffOn, ?_⟩
  have hn : ∀ᶠ y in 𝓝 p, (1 : ℝ) < 2 * b y :=
    (continuous_const.mul hdiff.continuous).continuousAt.eventually
      (lt_mem_nhds (by simp [hone]))
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with y hy hby
  exact (he hy).trans (by simp [c, Real.smoothTransition.one_of_one_le hby.le])

theorem allModels (h : HalfSpaceExtension) (n : ℕ) (k : ModelKind) (p : ModelData.Euclidean n) :
    ExtendsAt (ModelData.modelSet n k) p := by
  cases k with
  | euclidean => exact extendsAtInterior (by simp [ModelData.modelSet])
  | halfSpace =>
    cases n with
    | zero => exact extendsAtInterior (by simp [ModelData.modelSet, ModelData.halfSpaceSet])
    | succ n => exact localizeExtension (h n) p

theorem allCharts (h : HalfSpaceExtension) (M : Manifold) (x : M) :
    ExtendsAt (range M.model) (extChartAt M.model x x) := by
  rw [modelRange]
  exact allModels h _ _ _

theorem remainingOfHalfSpace (h : HalfSpaceExtension) :
    Specs.IndexGeometry.GEO12.Atlas.maps ∧ Specs.IndexGeometry.GEO12.Atlas.scalars ∧
    Specs.IndexGeometry.GEO12.Atlas.sections := by
  refine ⟨fun M N f => ⟨fun hf => genomeOfExtensions hf (allCharts h M), smoothOfGenome⟩,
    fun M U ho g => ⟨fun hg => scalarOfExtensions ho hg (fun x _ => allCharts h M x),
      scalarOfAmbient⟩, fun M B U ho s => sectionComparison ho (fun x _ => allCharts h M x) s⟩

end IndexGeometry.GEO12.Support.AtlasComparison

namespace IndexGeometry.GEO12.Support.AtlasComparison.Seeley
open Filter

/-! Seeley reflection on a half-space. Compare Hanusch, arXiv:2002.05125,
§4, formula (26). Localization has already given compact support. We use
dilations by powers of 8 and construct the coefficients here.

Writing A(k) and B(k) for the moments of a and b against 8^(j*k), the
recursion gives A(k+1) = (1 - 8^k) A(k), hence all positive moments vanish.
Then B(k+1) + B(k) = A(k), and B(1) is positive by the geometric tail bound.
Normalizing the shifted moments gives total mass one at each derivative
order. Each normal differentiation increments the index of the coefficients,
whereas a tangential differentiation leaves the index unchanged. -/

def a : ℕ → ℝ
  | 0 => 1
  | j+1 => -a j / (8^(j+1) - 1)

def b (j : ℕ) : ℝ := a j / (8^j + 1)
def weight (k j : ℕ) : ℝ := ((8:ℝ)^j)^k

theorem weight_pos (k j : ℕ) : 0 < weight k j := by unfold weight; positivity

theorem den (j : ℕ) : (7:ℝ) ≤ 8^(j+1) - 1 := by
  rw [pow_succ]
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 8 by norm_num) (n := j)]

theorem next_weight (k j : ℕ) : weight k (j+1) = 8^k * weight k j := by
  unfold weight
  rw [pow_succ, mul_pow, mul_comm]

theorem sum_a (k : ℕ) : Summable (fun j => a j * weight k j) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop k] with j hj
  have hp : (0:ℝ) < 8^(j+1)-1 := by linarith [den j]
  have ht : 2 * (8:ℝ)^k ≤ 8^(j+1)-1 := by
    rw [pow_succ]
    linarith [pow_le_pow_right₀ (show (1:ℝ) ≤ 8 by norm_num) hj,
      one_le_pow₀ (show (1:ℝ) ≤ 8 by norm_num) (n := j)]
  rw [a, next_weight, norm_mul, norm_div, norm_neg, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (mul_pos (by positivity) (weight_pos k j)).le, norm_mul,
    Real.norm_of_nonneg (weight_pos k j).le]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg (a j)) (weight_pos k j).le)]

theorem b_le (j : ℕ) : ‖b j‖ ≤ ‖a j‖ := by
  rw [b, norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 8^j + 1)]
  exact div_le_self (norm_nonneg _) (by simp)

theorem sum_b (k : ℕ) : Summable (fun j => b j * weight k j) := by
  apply (sum_a k).norm.of_norm_bounded
  intro j
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (b_le j) (norm_nonneg _)

def moment (u : ℕ → ℝ) (k : ℕ) := ∑' j, u j * weight k j

theorem moment_a (k : ℕ) : moment a (k+1) = 0 := by
  have recA (l : ℕ) : moment a (l+1) - moment a l = -(8^l) * moment a l := by
    unfold moment
    rw [← (sum_a _).tsum_sub (sum_a _), (Summable.sub (sum_a _) (sum_a _)).tsum_eq_zero_add,
      ← tsum_mul_left]
    have hz : a 0 * weight (l+1) 0 - a 0 * weight l 0 = 0 := by simp [weight]
    simp only [hz, zero_add]
    apply tsum_congr
    intro j
    have hp : (8:ℝ)^(j+1)-1 ≠ 0 := by linarith [den j]
    rw [show weight (l+1) (j+1) = weight l (j+1) * 8^(j+1) from pow_succ _ _,
      next_weight, a]
    field_simp
    ring
  induction k with
  | zero => simpa using recA 0
  | succ k ih => simpa [ih] using recA (k+1)

theorem moment_b (k : ℕ) : moment b (k+1) + moment b k = moment a k := by
  unfold moment
  rw [← (sum_b _).tsum_add (sum_b _)]
  apply tsum_congr
  intro j
  rw [show weight (k+1) j = weight k j * 8^j from pow_succ _ _, b]
  field_simp

theorem bound_a (j : ℕ) : ‖a j‖ ≤ (1/7 : ℝ)^j := by
  induction j with
  | zero => simp [a]
  | succ j ih =>
    have h : (0:ℝ) ≤ 8^(j+1)-1 := by linarith [den j]
    rw [a, norm_div, norm_neg, Real.norm_of_nonneg h, pow_succ (1/7 : ℝ), ← div_eq_mul_one_div]
    exact div_le_div₀ (by positivity) ih (by norm_num) (den j)

theorem moment_bound (u : ℕ → ℝ) (hu : Summable (fun j => u j * weight 0 j))
    (hle : ∀ j, ‖u j‖ ≤ ‖a j‖) : ‖moment u 0 - u 0‖ ≤ 1/6 := by
  have h : Summable u := by simpa [weight] using hu
  have hg := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/7 by norm_num)
    (show (1:ℝ)/7 < 1 by norm_num)
  have htail := (summable_nat_add_iff 1).mpr hg
  have hh : ∑' j : ℕ, (1/7:ℝ)^(j+1) = 1/6 := by
    have t := hg.tsum_eq_zero_add
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at t
    norm_num at t
    linarith
  simp only [moment, weight, pow_zero, mul_one]
  rw [h.tsum_eq_zero_add, add_sub_cancel_left, ← hh]
  have ht : Summable (fun j : ℕ => u (j+1)) := (summable_nat_add_iff 1).mpr h
  exact (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum (fun j => (hle _).trans (bound_a _)) htail)

theorem positive : 0 < moment b 1 := by
  have ha := abs_le.mp (moment_bound a (sum_a 0) (fun _ => le_rfl))
  have hb := abs_le.mp (moment_bound b (sum_b 0) b_le)
  norm_num [a,b] at ha hb
  linarith [moment_b 0]

def coeff (k j : ℕ) : ℝ := ((-1:ℝ)^k / moment b 1) * (b j * weight (k+1) j)

theorem coeff_summable (k : ℕ) : Summable (coeff k) :=
  (sum_b (k+1)).mul_left _

theorem total (k : ℕ) : ∑' j, coeff k j = 1 := by
  have hm : moment b (k+1) = (-1:ℝ)^k * moment b 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      linarith [moment_b (k+1), moment_a k]
  unfold coeff
  rw [tsum_mul_left, ← moment, hm, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]
  simp [positive.ne']

theorem coeff_next (k j : ℕ) : coeff (k+1) j = coeff k j * (-(8:ℝ)^j) := by
  unfold coeff weight
  rw [pow_succ (-1:ℝ), pow_succ ((8:ℝ)^j) (k+1)]
  ring


open Set
open scoped Topology ContDiff
abbrev Space (n : ℕ) := ModelData.Euclidean (n+1)
variable {n : ℕ}
abbrev posSide (n : ℕ) := ModelData.halfSpaceSet (n+1)
def negSide (n : ℕ) := {x : Space n | x (Fin.last n) ≤ 0}
def normal (n : ℕ) : Space n →L[ℝ] Space n :=
  (ContinuousLinearMap.proj (Fin.last n) : Space n →L[ℝ] ℝ).smulRight
    (Pi.single (Fin.last n) 1)
def along (n : ℕ) := ContinuousLinearMap.id ℝ (Space n) - normal n
def reflect (n j : ℕ) := along n + (-(8:ℝ)^j) • normal n

theorem last (j : ℕ) (x : Space n) :
    reflect n j x (Fin.last n) = -(8:ℝ)^j * x (Fin.last n) := by
  simp [reflect, along, normal]

theorem fixed (j : ℕ) {x : Space n} (h : x (Fin.last n) = 0) :
    reflect n j x = x := by simp [reflect, along, normal, h]

theorem into (j : ℕ) : MapsTo (reflect n j) (negSide n) (posSide n) := by
  intro x hx
  change 0 ≤ reflect n j x (Fin.last n)
  rw [last]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hx

theorem closedPos : IsClosed (posSide n) :=
  isClosed_le continuous_const (continuous_apply (Fin.last n))

theorem closedNeg : IsClosed (negSide n) :=
  isClosed_le (continuous_apply (Fin.last n)) continuous_const

theorem convexNeg : Convex ℝ (negSide n) :=
  convex_halfSpace_le (ContinuousLinearMap.proj (Fin.last n) : Space n →L[ℝ] ℝ).isLinear 0

theorem closureNeg : closure (interior (negSide n)) = negSide n := by
  have h : (interior (negSide n)).Nonempty := by
    refine ⟨fun _ => -1, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(continuous_apply (Fin.last n) : Continuous (fun x : Space n => x (Fin.last n))).continuousAt.eventually
      (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with y hy using le_of_lt hy
  exact (convexNeg.closure_interior_eq_closure_of_nonempty_interior h).trans closedNeg.closure_eq

theorem cover : posSide n ∪ negSide n = univ :=
  eq_univ_of_forall fun x => le_total 0 (x (Fin.last n))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {g : Space n → F}

def series (k : ℕ) (g : Space n → F) (x : Space n) :=
  ∑' j, coeff k j • g (reflect n j x)

def extend (k : ℕ) (g : Space n → F) (x : Space n) :=
  if 0 ≤ x (Fin.last n) then g x else series k g x

omit [FiniteDimensional ℝ F] in
theorem agrees (k : ℕ) (g : Space n → F) : EqOn (extend k g) g (posSide n) :=
  fun _ h => ite_eq_left h

omit [FiniteDimensional ℝ F] in
theorem agreesNeg (k : ℕ) (g : Space n → F) : EqOn (extend k g) (series k g) (negSide n) := by
  intro x hx
  unfold extend
  split
  next h =>
    have he := le_antisymm (show x (Fin.last n) ≤ 0 from hx) h
    simp only [series, fixed _ he, (coeff_summable k).tsum_smul_const, total, one_smul]
  next => rfl

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem bounded (hk : HasCompactSupport g) (hg : ContinuousOn g (posSide n)) :
    ∃ C, ∀ x ∈ posSide n, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hk.inter_right closedPos).exists_bound_of_continuousOn
    (hg.mono inter_subset_right)
  refine ⟨max C 0, fun x hx => ?_⟩
  by_cases ht : x ∈ tsupport g
  · exact (hC x ⟨ht,hx⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_right _ _

omit [FiniteDimensional ℝ F] in
theorem majorant (k : ℕ) (hk : HasCompactSupport g) (hg : ContinuousOn g (posSide n)) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ j x, x ∈ negSide n → ‖coeff k j • g (reflect n j x)‖ ≤ u j := by
  obtain ⟨C, hC⟩ := bounded hk hg
  refine ⟨_, (coeff_summable k).norm.mul_right C, fun j x hx => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ (into j hx)) (norm_nonneg _)

theorem continuousExtend (k : ℕ) (hk : HasCompactSupport g) (hg : ContinuousOn g (posSide n)) :
    Continuous (extend k g) := by
  obtain ⟨u, hu, hm⟩ := majorant k hk hg
  have hc : ContinuousOn (series k g) (negSide n) :=
    continuousOn_tsum (fun j => continuousOn_const.smul
      (hg.comp (reflect n j).continuous.continuousOn (into j))) hu hm
  exact continuousOn_univ.mp (cover ▸ (hg.congr (agrees k g)).union_of_isClosed
    (hc.congr (agreesNeg k g)) closedPos closedNeg)

def part (g : Space n → F) (P : Space n →L[ℝ] Space n) (x : Space n) :=
  (fderivWithin ℝ g (posSide n) x).comp P

omit [FiniteDimensional ℝ F] in
theorem partSupport (hk : HasCompactSupport g) (P : Space n →L[ℝ] Space n) :
    HasCompactSupport (part g P) := by
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  by_contra h
  have he : fderivWithin ℝ g (posSide n) x = 0 := by
    by_cases hs : x ∈ posSide n
    · exact (HasFDerivWithinAt.of_notMem_tsupport ℝ h).fderivWithin
        (uniqueDiffOn_halfSpaceSet (n+1) x hs)
    · exact fderivWithin_zero_of_notMem_closure (by rwa [closedPos.closure_eq])
  exact hx (by simp [part, he])

omit [FiniteDimensional ℝ F] in
theorem partSmooth (hg : ContDiffOn ℝ ∞ g (posSide n)) (P : Space n →L[ℝ] Space n) :
    ContDiffOn ℝ ∞ (part g P) (posSide n) :=
  ((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_halfSpaceSet (n+1))).mp hg).2.clm_comp
    contDiffOn_const

def derivative (k : ℕ) (g : Space n → F) (x : Space n) :=
  extend k (part g (along n)) x + extend (k+1) (part g (normal n)) x

omit [FiniteDimensional ℝ F] in
theorem derivativePos (k : ℕ) (g : Space n → F) {x : Space n} (hx : x ∈ posSide n) :
    derivative k g x = fderivWithin ℝ g (posSide n) x := by
  unfold derivative
  rw [agrees _ _ hx, agrees _ _ hx]
  unfold part along
  rw [← ContinuousLinearMap.comp_add, sub_add_cancel]
  rfl

theorem derivativeNeg (k : ℕ) (hk : HasCompactSupport g) (hg : ContDiffOn ℝ ∞ g (posSide n))
    {x : Space n} (hx : x ∈ interior (negSide n)) :
    HasFDerivAt (extend k g) (derivative k g x) x := by
  let t := fun (l : ℕ) (P : Space n →L[ℝ] Space n) j y =>
    coeff l j • part g P (reflect n j y)
  let T := t k (along n)
  let Q := t (k+1) (normal n)
  obtain ⟨u, hu, hT⟩ := majorant k (partSupport hk (along n))
    (partSmooth hg (along n)).continuousOn
  obtain ⟨v, hv, hQ⟩ := majorant (k+1) (partSupport hk (normal n))
    (partSmooth hg (normal n)).continuousOn
  obtain ⟨w, hw, hW⟩ := majorant k hk hg.continuousOn
  have hsum : HasFDerivAt (series k g) (∑' j, (T j x + Q j x)) x := by
    apply hasFDerivAt_tsum_of_isPreconnected
      (f := fun j y => coeff k j • g (reflect n j y))
      (f' := fun j y => T j y + Q j y)
      (hu.add hv) isOpen_interior convexNeg.interior.isPreconnected _ _ hx _ hx
    · intro j y hy
      have hy' := interior_subset hy
      have d := (hg.differentiableOn (by simp) _ (into j hy')).hasFDerivWithinAt
      have dc := (d.comp y (reflect n j).hasFDerivAt.hasFDerivWithinAt (into j)).hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hy)
      have eq : T j y + Q j y =
          coeff k j • (fderivWithin ℝ g (posSide n) (reflect n j y)).comp (reflect n j) := by
        unfold T Q t part
        rw [coeff_next, mul_smul, ← smul_add, ← ContinuousLinearMap.comp_smul,
          ← ContinuousLinearMap.comp_add]
        rfl
      rw [eq]
      exact dc.const_smul _
    · intro j y hy
      exact (norm_add_le _ _).trans (add_le_add (hT j y (interior_subset hy))
        (hQ j y (interior_subset hy)))
    · exact hw.of_norm_bounded (fun j => hW j x (interior_subset hx))
  have st : Summable (fun j => T j x) := hu.of_norm_bounded (fun j => hT j x (interior_subset hx))
  have sq : Summable (fun j => Q j x) := hv.of_norm_bounded (fun j => hQ j x (interior_subset hx))
  rw [st.tsum_add sq] at hsum
  unfold derivative
  rw [agreesNeg _ _ (interior_subset hx), agreesNeg _ _ (interior_subset hx)]
  apply hsum.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy using agreesNeg k g hy

/-- Extend the derivative from the open negative side to its closure.
Both closed sides now have the same derivative at every point of the face. -/
theorem hasDerivative (k : ℕ) (hk : HasCompactSupport g) (hg : ContDiffOn ℝ ∞ g (posSide n))
    (x : Space n) : HasFDerivAt (extend k g) (derivative k g x) x := by
  have hp : HasFDerivWithinAt (extend k g) (derivative k g x) (posSide n) x := by
    by_cases hx : x ∈ posSide n
    · rw [derivativePos k g hx]
      exact (hg.differentiableOn (by simp) x hx).hasFDerivWithinAt.congr
        (agrees k g) (agrees k g hx)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closedPos.closure_eq])
  have hc : Continuous (derivative k g) :=
    (continuousExtend k (partSupport hk (along n)) (partSmooth hg _).continuousOn).add
      (continuousExtend (k+1) (partSupport hk (normal n)) (partSmooth hg _).continuousOn)
  have hn : HasFDerivWithinAt (extend k g) (derivative k g x) (negSide n) x := by
    rw [← closureNeg]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (derivativeNeg k hk hg hy).differentiableAt.differentiableWithinAt)
      convexNeg.interior isOpen_interior
      (fun y _ => (continuousExtend k hk hg.continuousOn).continuousWithinAt)
    apply (hc.continuousWithinAt (x := x) (s := interior (negSide n))).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (derivativeNeg k hk hg hy).fderiv.symm
  exact (hp.union hn).hasFDerivAt (by rw [cover]; exact univ_mem)

theorem extendFinite (r k : ℕ) (hk : HasCompactSupport g) (hg : ContDiffOn ℝ ∞ g (posSide n)) :
    ContDiff ℝ r (extend k g) := by
  induction r generalizing F k with
  | zero => simpa using continuousExtend k hk hg.continuousOn
  | succ r ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨derivative k g, (ih k (partSupport hk (along n)) (partSmooth hg _)).add
      (ih (k+1) (partSupport hk (normal n)) (partSmooth hg _)), hasDerivative k hk hg⟩

theorem halfSpaceExtension : HalfSpaceExtension := by
  intro n F _ _ _ g hk hg
  exact ⟨extend 0 g, contDiff_iff_forall_nat_le.mpr (fun r _ => extendFinite r 0 hk hg), agrees 0 g⟩

end IndexGeometry.GEO12.Support.AtlasComparison.Seeley

namespace IndexGeometry.GEO12.Support.AtlasComparison

theorem maps : Specs.IndexGeometry.GEO12.Atlas.maps :=
  (remainingOfHalfSpace Seeley.halfSpaceExtension).1

theorem scalars : Specs.IndexGeometry.GEO12.Atlas.scalars :=
  (remainingOfHalfSpace Seeley.halfSpaceExtension).2.1

theorem sections : Specs.IndexGeometry.GEO12.Atlas.sections :=
  (remainingOfHalfSpace Seeley.halfSpaceExtension).2.2

end IndexGeometry.GEO12.Support.AtlasComparison

namespace IndexGeometry.GEO12.Support.AtlasComparison
open BundleData
variable {M : Manifold}

private theorem smoothPi {r : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set M} {g : M → Fin r → V}
    (h : ∀ i, SmoothOnBase M.presentation (fun x => g x i) U) :
    SmoothOnBase M.presentation g U := by
  intro x hx
  refine ⟨continuousAt_pi.mpr (fun i => (h i x hx).1), ?_⟩
  intro c hc hcx
  choose W ho hp H hd he using fun i => (h i x hx).2 c hc hcx
  refine ⟨⋂ i, W i, isOpen_iInter_of_finite ho, mem_iInter.mpr hp, fun z i => H i z,
    contDiffOn_pi.mpr (fun i => (hd i).mono (iInter_subset _ i)), ?_⟩
  filter_upwards [eventually_all.mpr he] with y hy using funext hy

private theorem smoothOperator {r : ℕ} {U : Set M}
    {g : M → ModelData.Euclidean r →L[ℝ] ModelData.Euclidean r}
    (h : ∀ v i, Atlas.ambientScalar M U (fun x => g x v i)) :
    SmoothOnBase M.presentation g U := by
  let evals : (ModelData.Euclidean r →L[ℝ] ModelData.Euclidean r) →ₗ[ℝ]
      (Fin r → ModelData.Euclidean r) :=
    { toFun := fun L i => L ((Pi.basisFun ℝ (Fin r)) i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hin : Function.Injective evals := by
    intro L K he
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro i
    exact congrFun he i
  obtain ⟨A, ha⟩ := evals.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  have inv (L) : A.toContinuousLinearMap (evals L) = L := DFunLike.congr_fun ha L
  have hv : SmoothOnBase M.presentation (fun x => evals (g x)) U := by
    apply smoothPi
    intro i
    apply smoothPi
    intro j x hx
    exact (scalarContDiffAt_iff _ _ _ _).mp (h ((Pi.basisFun ℝ (Fin r)) i) j x hx)
  intro x hx
  have eq : A.toContinuousLinearMap ∘ (fun y => evals (g y)) = g := funext fun y => inv _
  refine ⟨eq ▸ A.toContinuousLinearMap.continuous.continuousAt.comp (hv x hx).1, ?_⟩
  intro c hc hcx
  obtain ⟨W, ho, hp, H, hd, he⟩ := (hv x hx).2 c hc hcx
  refine ⟨W, ho, hp, A.toContinuousLinearMap ∘ H,
    A.toContinuousLinearMap.contDiff.comp_contDiffOn hd, ?_⟩
  filter_upwards [he] with y hy using (congrArg A.toContinuousLinearMap hy).trans (inv _)

def cocycle (B : SmoothBundle M ℝ) : BundleData.SmoothCocycle M.presentation B.rank M where
  baseSet := B.patch
  isOpen_baseSet := B.opened
  covers x := ⟨x, B.covers x⟩
  g a b x := ((B.coord a x).symm.trans (B.coord b x)).toContinuousLinearEquiv
  self a x _ := by
    apply ContinuousLinearEquiv.ext
    exact funext fun v => (B.coord a x).apply_symm_apply v
  comp a b c x _ _ _ := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (B.coord c x) ((B.coord b x).symm_apply_apply ((B.coord a x).symm v))
  smooth a b := by
    apply smoothOperator
    intro v i
    apply (scalars M _ ((B.opened a).inter (B.opened b)) _).mp
    rw [inter_comm]
    exact B.transition b a v i

theorem realization : Specs.IndexGeometry.GEO12.Atlas.realization := by
  intro M B
  obtain ⟨G⟩ := exists_gluedBundle (cocycle B)
  let := G.addCommGroup
  let := G.module
  let := G.topology
  have hb : G.bundle.baseSet = B.patch := funext G.realizes.1
  have hx (x : M) : x ∈ G.bundle.baseSet x := hb.symm ▸ B.covers x
  let e := fun x => (B.coord x x).trans (G.bundle.fiberCoordinates x x (hx x)).symm
  refine ⟨G.Fiber, G.addCommGroup, G.module, G.topology, G.bundle, e, hb, ?_⟩
  intro a x ha v
  rw [G.bundle.coordinates_transition G.realizes x a x (B.covers x) ha]
  change B.coord a x ((B.coord x x).symm (G.bundle.fiberCoordinates x x (hx x) (e x v))) = _
  rw [show e x v = (G.bundle.fiberCoordinates x x (hx x)).symm (B.coord x x v) from rfl,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

end IndexGeometry.GEO12.Support.AtlasComparison
