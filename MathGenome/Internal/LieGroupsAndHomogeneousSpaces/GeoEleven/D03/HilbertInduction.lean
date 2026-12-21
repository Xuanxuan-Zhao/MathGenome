import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HilbertInduction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.SectionCompletion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.InductionAverage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.InductionFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilProbability
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Operator.Extend

open Set Filter MeasureTheory Topology Function MulOpposite
open scoped Manifold ContDiff CompactlySupported

namespace GeoEleven.D03.HilbertInduction

open AN06.Groups AN06.Groups.Haar
open Specs.GeoEleven.AssociatedBundle Specs.GeoEleven.EquivariantBundles
open Specs.GeoEleven.D03.HomogeneousHermitian
open Specs.GeoEleven.D03.BundleSectionSpace Specs.GeoEleven.D03.SectionCompletion
open Specs.GeoEleven.D03.HilbertInduction
open BochnerTranslations

open private mk_eq_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle
open private continuous_unitary_eval from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.TwistedRightAction

noncomputable section

section Geometry

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : Subgroup G}
  (σ : UnitaryRepresentation H W)

local notation "TotalSpace" =>
  @Total H G W inferInstance (Specs.GeoEleven.CosetPrincipal.rightMulAction H) (unitaryAction σ)
local notation "bundleMk" =>
  @mk H G W inferInstance (Specs.GeoEleven.CosetPrincipal.rightMulAction H) (unitaryAction σ)

omit [IsTopologicalGroup G] in
private theorem mk_injective (g : G) : Injective (bundleMk g : W → TotalSpace) := by
  intro v w eq
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let := unitaryAction σ
  obtain ⟨h, hg, hw⟩ := mk_eq_iff.mp eq
  change g * (h : G) = g at hg
  have h1 : h = 1 := Subtype.ext (mul_left_cancel (hg.trans (mul_one g).symm))
  simpa [h1] using hw

omit [IsTopologicalGroup G] in
private theorem mk_mul (g : G) (h : H) (w : W) :
    bundleMk g w = bundleMk (g * (h : G)) (σ h⁻¹ w) := by
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let := unitaryAction σ
  exact mk_eq_iff.mpr ⟨h, rfl, rfl⟩

variable {β : @Total H G W inferInstance (Specs.GeoEleven.CosetPrincipal.rightMulAction H)
    (unitaryAction σ) → G ⧸ H}
  [∀ b, AddCommGroup (Fiber β b)] [∀ b, Module ℂ (Fiber β b)]
  {m : ∀ b, Fiber β b → Fiber β b → ℂ}
  (C : Atlas W m (LocalLift H))
  (hC : ∀ i, ∃ h : (C.chart i).domain = i.domain,
    ∀ (b : (C.chart i).domain) (w : W),
      (((C.chart i).coord b).symm w).val =
        @mk H G W inferInstance (Specs.GeoEleven.CosetPrincipal.rightMulAction H)
          (unitaryAction σ) (i.lift ⟨b, h ▸ b.property⟩) w)

include hC in
private theorem continuousCorrespondence :
    ∃ c : continuousInducedSubspace H σ ≃ₗ[ℂ] continuousSections C,
      ∀ f, Matches σ β (c f).val f.val := by
  classical
  let i (b : G ⧸ H) := (C.cover b).choose
  let p (b : G ⧸ H) : (C.chart (i b)).domain := ⟨b, (C.cover b).choose_spec⟩
  let l (k : LocalLift H) (b : (C.chart k).domain) : G :=
    k.lift ⟨b, (hC k).choose ▸ b.property⟩
  have hl (k : LocalLift H) : Continuous (l k) :=
    k.continuous_lift.comp (continuous_subtype_val.subtype_mk _)
  have hproj (k : LocalLift H) (b : (C.chart k).domain) : proj H (l k b) = b :=
    k.over _
  have hframe (k : LocalLift H) (b : (C.chart k).domain) (w : W) :
      (((C.chart k).coord b).symm w).val = bundleMk (l k b) w :=
    (hC k).choose_spec b w
  let raw (f : continuousInducedSubspace H σ) (b : G ⧸ H) : Fiber β b :=
    ((C.chart (i b)).coord (p b)).symm (f.val (l (i b) (p b)))
  have hraw (f : continuousInducedSubspace H σ) : Matches σ β (raw f) f.val := by
    intro g
    let b := proj H g
    let t := l (i b) (p b)
    let h : H := ⟨t⁻¹ * g, QuotientGroup.eq.mp (hproj (i b) (p b))⟩
    have hg : t * (h : G) = g := mul_inv_cancel_left t g
    change (raw f b).val = _
    rw [show (raw f b).val = bundleMk t (f.val t) from hframe _ _ _,
      mk_mul σ t h, ← f.property h t, hg]
  have hcoords (f : continuousInducedSubspace H σ) (k : LocalLift H)
      (b : (C.chart k).domain) :
      (C.chart k).coord b (raw f b) = f.val (l k b) := by
    apply ((C.chart k).coord b).symm.injective
    apply Subtype.ext
    rw [LinearEquiv.symm_apply_apply, hframe k b (f.val (l k b))]
    have hm := hraw f (l k b)
    change (raw f (proj H (l k b))).val = bundleMk (l k b) (f.val (l k b)) at hm
    rwa [hproj k b] at hm
  let T : continuousInducedSubspace H σ →ₗ[ℂ] continuousSections C :=
    { toFun := fun f => ⟨raw f, fun k => (f.val.continuous.comp (hl k)).congr (fun b => (hcoords f k b).symm)⟩
      map_add' := fun f u => Subtype.ext (funext fun b => map_add ((C.chart (i b)).coord (p b)).symm _ _)
      map_smul' := fun a f => Subtype.ext (funext fun b => map_smul ((C.chart (i b)).coord (p b)).symm _ _) }
  have hinj : Injective T := by
    intro f u he
    apply Subtype.ext
    ext g
    apply mk_injective σ g
    exact (hraw f g).symm.trans
      ((congrArg (fun s : continuousSections C => (s.val (proj H g)).val) he).trans (hraw u g))
  -- Recover the function from its local frame on each inverse image of a chart.
  have hsurj : Surjective T := by
    intro s
    let q (g : G) := proj H g
    let gcoord (g : G) (k : LocalLift H) (b : (C.chart k).domain)
        (hb : b.val = q g) : H :=
      ⟨(l k b)⁻¹ * g, QuotientGroup.eq.mp ((hproj k b).trans hb)⟩
    let f (g : G) : W :=
      σ (gcoord g (i (q g)) (p (q g)) rfl)⁻¹ ((C.chart (i (q g))).coord (p (q g)) (s.val (q g)))
    have localFormula (g : G) (k : LocalLift H) (b : (C.chart k).domain)
        (hb : b.val = q g) :
        bundleMk g (σ (gcoord g k b hb)⁻¹ ((C.chart k).coord b (s.val b))) =
          (s.val (q g)).val := by
      let j := gcoord g k b hb
      let w := (C.chart k).coord b (s.val b)
      calc
        bundleMk g (σ j⁻¹ w) = bundleMk (l k b * (j : G)) (σ j⁻¹ w) :=
          congrArg (fun t => bundleMk t (σ j⁻¹ w)) (mul_inv_cancel_left (l k b) g).symm
        _ = bundleMk (l k b) w := (mk_mul σ _ _ _).symm
        _ = (s.val b).val := by
          rw [← hframe k b w]
          exact congrArg Subtype.val (((C.chart k).coord b).symm_apply_apply (s.val b))
        _ = (s.val (q g)).val := congrArg (fun x => (s.val x).val) hb
    have hf (g : G) : bundleMk g (f g) = (s.val (q g)).val :=
      localFormula g _ _ rfl
    have hlocal (g : G) (k : LocalLift H) (b : (C.chart k).domain) (hb : b.val = q g) :
        f g = σ (gcoord g k b hb)⁻¹ ((C.chart k).coord b (s.val b)) :=
      mk_injective σ g ((hf g).trans (localFormula g k b hb).symm)
    have hq : Continuous q := QuotientGroup.continuous_mk
    have hcont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro g
      let k := i (q g)
      let U := q ⁻¹' (C.chart k).domain
      have ho : IsOpen U := (C.chart k).domain.isOpen.preimage hq
      let x : U := ⟨g, (p (q g)).property⟩
      let b (z : U) : (C.chart k).domain := ⟨q z, z.property⟩
      have hb : Continuous b := (hq.comp continuous_subtype_val).subtype_mk _
      have hc : Continuous (fun z : U => gcoord z k (b z) rfl) :=
        (((hl k).comp hb).inv.mul continuous_subtype_val).subtype_mk _
      have h := (continuous_unitary_eval σ).comp
        (hc.inv.prodMk ((s.property k).comp hb))
      have h' : Continuous (fun z : U => f z) :=
        h.congr fun z => (hlocal z k (b z) rfl).symm
      exact ((continuousOn_iff_continuous_domRestrict.mpr h').continuousAt (ho.mem_nhds x.property))
    have hcov (j : H) (g : G) : f (g * (j : G)) = σ j⁻¹ (f g) := by
      apply mk_injective σ (g * (j : G))
      rw [hf, ← mk_mul σ, hf]
      exact congrArg (fun x => (s.val x).val) (QuotientGroup.eq.mpr (by simp))
    refine ⟨⟨⟨f, hcont⟩, hcov⟩, Subtype.ext (funext fun b => ?_)⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := H) b
    exact Subtype.ext ((hraw _ g).trans (hf g))
  exact ⟨LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, hraw⟩

end Geometry

private theorem sq_norm_continuousToL2
    {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (f : C(G, W)) :
    ‖continuousToL2 G W f‖ ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂compactHaar G := by
  let x := continuousToL2 G W f
  have hx : (x : G → W) =ᵐ[compactHaar G] f := f.coeFn_toLp (p := 2) (𝕜 := ℂ) (compactHaar G)
  have h : inner ℂ x x = ((∫ g, ‖f g‖ ^ 2 ∂compactHaar G : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hx] with g hg
    rw [hg, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm.trans (congrArg Complex.re h)

private theorem extend_dense_isometry {U X Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (i : U →ₗ[ℂ] X) (k : U →ₗ[ℂ] Y)
    (hi : DenseRange i) (hk : DenseRange k) (hn : ∀ f, ‖k f‖ = ‖i f‖) :
    ∃ e : X ≃ₗᵢ[ℂ] Y, (∀ f, e (i f) = k f) ∧
      ∀ e' : X ≃ₗᵢ[ℂ] Y, (∀ f, e' (i f) = k f) → e' = e := by
  let e := (LinearEquiv.refl ℂ U).extendOfIsometry i k hi hk hn
  have he (f : U) : e (i f) = k f := LinearEquiv.extendOfIsometry_eq _ _ _ hi hk hn f
  refine ⟨e, he, fun e' h => LinearIsometryEquiv.ext ?_⟩
  exact congrFun (hi.equalizer e'.continuous e.continuous (funext fun f => (h f).trans (he f).symm))

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

set_option maxHeartbeats 650000 in
theorem hilbertInduction : hilbertInductionType := by
  classical
  intro D G W _ _ _ _ _ _ _ _ _ _ _ H hH _ _ _ σ
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, D) ∞
  let : IsClosed (H : Set G) := hH
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace D G
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let := unitaryAction σ
  let : SecondCountableTopology W :=
    (stdOrthonormalBasis ℂ W).repr.toHomeomorph.secondCountableTopology
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let μ := compactHaar G
  let ν := μ.map (proj H)
  obtain ⟨hover, A, M, m, C, hC, hprob, n, P, htest, hspace, hcomp⟩ :=
    GeoEleven.D03.SectionCompletion.homogeneousSectionCompletion (D := D) H hH σ μ
  let := A
  let := M
  obtain ⟨hcomplete, j, _, hj, hjrep⟩ := hcomp
  let := hcomplete
  obtain ⟨c, hc⟩ := continuousCorrespondence σ C hC
  let k := continuousInducedToL2 σ
  let i := j.comp c.toLinearMap
  have hi : DenseRange i := by
    apply hj.mono
    rintro _ ⟨s, rfl⟩
    exact ⟨c.symm s, congrArg j (c.apply_symm_apply s)⟩
  have hk : DenseRange k := continuousInducedToL2_denseRange σ hH
  have hnorm (f : continuousInducedSubspace H σ) : ‖k f‖ = ‖i f‖ := by
    have hpull (g : G) : fiberNorm (m := m) (c f).val (proj H g) = ‖f.val g‖ := by
      let b := proj H g
      obtain ⟨a, ha⟩ := C.cover b
      obtain ⟨he, heq⟩ := hC a
      let x : (C.chart a).domain := ⟨b, ha⟩
      let t := a.lift ⟨x, he ▸ x.property⟩
      have ht : proj H t = b := a.over _
      let h : H := ⟨t⁻¹ * g, QuotientGroup.eq.mp ht⟩
      have hg : t * (h : G) = g := mul_inv_cancel_left t g
      have hw : f.val g = σ h⁻¹ (f.val t) := hg ▸ f.property h t
      have hcoord : (C.chart a).coord x ((c f).val b) = f.val t := by
        apply ((C.chart a).coord x).symm.injective
        apply Subtype.ext
        rw [LinearEquiv.symm_apply_apply, heq x (f.val t)]
        have hm := hc f t
        change ((c f).val (proj H t)).val = mk (H := H) t (f.val t) at hm
        rwa [ht] at hm
      change Real.sqrt (m b ((c f).val b) ((c f).val b)).re = _
      rw [← (C.chart a).pairing x, hcoord, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), hw, LinearIsometryEquiv.norm_map]
    have hInt : (∫ g, ‖f.val g‖ ^ 2 ∂μ) =
        ∫ b, (fiberNorm (m := m) (c f).val b) ^ 2 ∂ν := by
      obtain ⟨_, _, hWeil⟩ := GeoEleven.C06.WeilProbability.weilProbability
        (E := D) H hH μ (compactHaar H)
        (compactHaar_leftHaar G) (compactHaar_leftHaar H)
        (measure_univ (μ := μ)) (measure_univ (μ := compactHaar H))
      obtain ⟨T, _, hT, _, hIntegral, _⟩ := hWeil
      let F : C_c(G, ℝ) := ⟨⟨fun g => ‖f.val g‖ ^ 2, f.val.continuous.norm.pow 2⟩,
        HasCompactSupport.of_compactSpace _⟩
      have hF (b : G ⧸ H) : T F b = (fiberNorm (m := m) (c f).val b) ^ 2 := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
        rw [hT.1]
        change (∫ h : H, ‖f.val (g * (h : G))‖ ^ 2 ∂compactHaar H) = _
        have hnormconst (h : H) : ‖f.val (g * (h : G))‖ ^ 2 = ‖f.val g‖ ^ 2 := by
          rw [show f.val (g * (h : G)) = σ h⁻¹ (f.val g) from f.property h g,
            LinearIsometryEquiv.norm_map]
        simp only [hnormconst, integral_const, probReal_univ, one_smul, hpull]
      exact (hIntegral F).trans (integral_congr_ae (Eventually.of_forall hF))
    have hs : ‖k f‖ ^ 2 = ‖i f‖ ^ 2 :=
      (sq_norm_continuousToL2 f.val).trans (hInt.trans (hjrep (c f)).2.symm)
    exact (pow_left_inj₀ (norm_nonneg (k f)) (norm_nonneg (i f)) (by decide : 2 ≠ 0)).mp hs
  obtain ⟨e, he, heunique⟩ := extend_dense_isometry i k.toLinearMap hi hk hnorm
  let S : SectionModel σ P :=
    ⟨j, e, c, hj, fun s => (hjrep s).1, hc, fun f => congrArg Subtype.val (he f)⟩
  refine ⟨hover, A, M, m, C, hC, hprob, n, P, htest, hspace, S, ?_⟩
  intro e' he'
  apply heunique e'
  intro f
  exact Subtype.ext (he' f)

section Compatibility

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : Subgroup G}
  (σ : UnitaryRepresentation H W)

variable {β : @Total H G W inferInstance (Specs.GeoEleven.CosetPrincipal.rightMulAction H)
    (unitaryAction σ) → G ⧸ H}
  [∀ b, AddCommGroup (Fiber β b)] [∀ b, Module ℂ (Fiber β b)]
  {m : ∀ b, Fiber β b → Fiber β b → ℂ} {I ι : Type*} [Fintype ι]
  {C : Atlas W m I} (P : Partition C ι)

open Specs.GeoEleven.D03.ComplexActions (Hom) in
private theorem naturality_aux
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ W]
    (τ : UnitaryRepresentation H V)
    {β' : @Total H G V inferInstance (Specs.GeoEleven.CosetPrincipal.rightMulAction H)
      (unitaryAction τ) → G ⧸ H}
    [∀ b, AddCommGroup (Fiber β' b)] [∀ b, Module ℂ (Fiber β' b)]
    {m' : ∀ b, Fiber β' b → Fiber β' b → ℂ} {I' ι' : Type*} [Fintype ι']
    {C' : Atlas V m' I'} (P' : Partition C' ι') :
    naturalityStatement σ P τ P' := by
  intro S S' b
  let B := S'.toInduced.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((inductionMap b).comp S.toInduced.toContinuousLinearEquiv.toContinuousLinearMap)
  have hB (x) : S'.toInduced (B x) = inductionMap b (S.toInduced x) :=
    S'.toInduced.apply_symm_apply _
  refine ⟨B, hB, ?_⟩
  intro f
  let bf : continuousInducedSubspace H τ :=
    ⟨(⟨b, b.toLinearMap.toContinuousLinearMap.continuous⟩ : C(W, V)).comp f.val,
      inductionMap_continuous_covariance b f⟩
  refine ⟨S'.continuousEquiv bf, S'.toInduced.injective ?_, S'.matches_function bf⟩
  rw [hB]
  apply Subtype.ext
  rw [S'.class_eq]
  exact (inductionMap_continuous b _ f.val (S.class_eq f).symm).symm

private theorem translation_aux : translationStatement σ P := by
  intro _ S
  let e := S.toInduced
  let ρ := inducedLeft σ
  let ρS : UnitaryRepresentation G _ :=
    { toMonoidHom :=
        { toFun := fun a => (e.trans (ρ a)).trans e.symm
          map_one' := by
            apply LinearIsometryEquiv.ext
            intro x
            change e.symm (ρ.toMonoidHom 1 (e x)) = x
            rw [map_one]
            exact e.symm_apply_apply _
          map_mul' := by
            intro a b
            apply LinearIsometryEquiv.ext
            intro x
            change e.symm (ρ.toMonoidHom (a * b) (e x)) =
              e.symm (ρ a (e (e.symm (ρ b (e x)))))
            rw [map_mul, e.apply_symm_apply]
            rfl }
      continuous_orbit := fun x => e.symm.continuous.comp (ρ.continuous_orbit (e x)) }
  have Hinter (a : G) (x) : e (ρS a x) = ρ a (e x) := e.apply_symm_apply _
  refine ⟨ρ, ρS, inducedLeft_ae σ, Hinter, ?_⟩
  intro a f
  let af : continuousInducedSubspace H σ :=
    ⟨f.val.comp ⟨fun g => a⁻¹ * g, continuous_const.mul continuous_id⟩, fun h x => by
      change f.val (a⁻¹ * (x * (h : G))) = σ h⁻¹ (f.val (a⁻¹ * x))
      rw [← mul_assoc]
      exact f.property h _⟩
  refine ⟨S.continuousEquiv af, e.injective ?_, S.matches_function af⟩
  rw [Hinter]
  apply Subtype.ext
  rw [S.class_eq, inducedLeft_coe, S.class_eq]
  exact leftRegular_continuousToL2 a f.val

end Compatibility

theorem naturality : naturalityType := by
  intro G W V _ _ _ _ _ _ _ _ _ _ _ H σ τ β β' _ _ _ _ m m' I ι I' ι' _ _ C C' P P'
  exact naturality_aux σ P τ P'

theorem translation : translationType := by
  intro G W _ _ _ _ _ _ _ _ H σ β _ _ m I ι _ C P
  exact translation_aux σ P

theorem analyticModel : analyticModelType := by
  intro G W _ _ _ _ _ _ _ _ _ H σ hH
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact ⟨twistedRightAction σ, inducedLeft σ, twistedRightAction_ae σ,
    mem_inducedSubspace_iff_fixed σ, inducedLeft_ae σ, inferInstance,
    continuousToL2_mem_inducedSubspace σ, inducedProjection_continuousToL2 σ hH,
    continuousInducedToL2_properties σ hH⟩

private theorem trivial_apply {H : Type*} [Group H] [TopologicalSpace H] (h : H) (z : ℂ) :
    trivial h z = z := rfl

set_option maxHeartbeats 650000 in
private theorem trivialPullback {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    let ν := (compactHaar G).map (proj H)
    ∃ e : Lp ℂ 2 ν ≃ₗᵢ[ℂ] inducedSubspace H trivial,
      ∀ x, ((e x).val : G → ℂ) =ᵐ[compactHaar G] x ∘ proj H := by
  let μ := compactHaar G
  let q := proj H
  let ν := μ.map q
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hp : MeasurePreserving q μ ν := ⟨hq.measurable, rfl⟩
  let p := Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2) q hp
  have hcoset (g : G) (h : H) : q (g * (h : G)) = q g :=
    (QuotientGroup.eq.mpr (by simp)).symm
  have hcov (x : Lp ℂ 2 ν) : p x ∈ inducedSubspace H trivial := by
    intro h
    have hx := Lp.coeFn_compMeasurePreserving x hp
    have hr := (compactHaar_measurePreserving_mul_right G (h : G)).quasiMeasurePreserving
    filter_upwards [hx, hr.ae_eq_comp hx] with g hg hh
    change trivial h (p x (g * (h : G))) = p x g
    rw [trivial_apply, show p x (g * (h : G)) = x (q (g * (h : G))) from hh,
      hcoset, show p x g = x (q g) from hg]
  let T : Lp ℂ 2 ν →ₗᵢ[ℂ] inducedSubspace H trivial :=
    { toLinearMap := p.toLinearMap.codRestrict _ hcov
      norm_map' := p.norm_map }
  have hd : DenseRange T := by
    apply (continuousInducedToL2_denseRange (J := H) trivial hH).mono
    rintro _ ⟨f, rfl⟩
    let u : G ⧸ H → ℂ := Quotient.lift f.val fun x y h => by
      let j : H := ⟨x⁻¹ * y, QuotientGroup.eq.mp (Quotient.sound h)⟩
      have hj := f.property j x
      change f.val (x * (x⁻¹ * y)) = trivial j⁻¹ (f.val x) at hj
      rw [mul_inv_cancel_left, trivial_apply] at hj
      exact hj.symm
    have hu : Continuous u := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr f.val.continuous
    let : CompactSpace (G ⧸ H) := ⟨by
      rw [← QuotientGroup.mk_surjective.range_eq]
      exact isCompact_range hq⟩
    let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    let U : C(G ⧸ H, ℂ) := ⟨u, hu⟩
    refine ⟨ContinuousMap.toLp 2 ν ℂ U, Subtype.ext (Lp.ext ?_)⟩
    have hU := U.coeFn_toLp (p := 2) (𝕜 := ℂ) ν
    exact (Lp.coeFn_compMeasurePreserving _ hp).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp hU).trans (f.val.coeFn_toLp (p := 2) (𝕜 := ℂ) μ).symm)
  have hs : Surjective T := fun y => by
    have hy := hd y
    rwa [T.isometry.isClosedEmbedding.isClosed_range.closure_eq] at hy
  exact ⟨LinearIsometryEquiv.ofSurjective T hs, fun x => Lp.coeFn_compMeasurePreserving x hp⟩

private theorem eq_ae_of_isometric_pullback
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {q : X → Y} {v : Y → Y}
    (hq : MeasurePreserving q μ ν) (hv : MeasurePreserving v ν ν)
    {S : Submodule ℂ (Lp ℂ 2 μ)} (e : Lp ℂ 2 ν ≃ₗᵢ[ℂ] S)
    (he : ∀ x, ((e x).val : X → ℂ) =ᵐ[μ] x ∘ q)
    (x z : Lp ℂ 2 ν) (hz : ((e z).val : X → ℂ) =ᵐ[μ] fun g => x (v (q g))) :
    (z : Y → ℂ) =ᵐ[ν] fun b => x (v b) := by
  let y : Lp ℂ 2 ν := Lp.compMeasurePreserving v hv x
  have hpb : (y : Y → ℂ) =ᵐ[ν] fun b => x (v b) := Lp.coeFn_compMeasurePreserving x hv
  have hy : ((e y).val : X → ℂ) =ᵐ[μ] fun g => x (v (q g)) := by
    have hpb' : ∀ᵐ g ∂μ, y (q g) = x (v (q g)) := hq.quasiMeasurePreserving.ae hpb
    filter_upwards [he y, hpb'] with g hg hv
    exact hg.trans hv
  have heq : z = y := e.injective (Subtype.ext (Lp.ext (hz.trans hy.symm)))
  rw [heq]
  exact hpb

set_option maxHeartbeats 500000 in
private theorem quotientTranslation_ae {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [CompactSpace G] (H : Subgroup G)
    {S : Submodule ℂ (HaarL2 G ℂ)}
    (e : Lp ℂ 2 ((compactHaar G).map (proj H)) ≃ₗᵢ[ℂ] S)
    (he : ∀ x, ((e x).val : G → ℂ) =ᵐ[compactHaar G] x ∘ proj H)
    (a : G) (x : Lp ℂ 2 ((compactHaar G).map (proj H))) (w : S)
    (hw : ∀ᵐ g ∂compactHaar G, w.val g = (e x).val (a⁻¹ * g)) :
    (e.symm w : G ⧸ H → ℂ) =ᵐ[(compactHaar G).map (proj H)]
      fun b => x (a⁻¹ • b) := by
  let μ := compactHaar G
  let q := proj H
  let ν := μ.map q
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hp : MeasurePreserving q μ ν := ⟨hq.measurable, rfl⟩
  let z := e.symm w
  have hz : e z = w := e.apply_symm_apply _
  have hm : MeasurePreserving (fun b : G ⧸ H => a⁻¹ • b) ν ν := by
    have hb : Measurable (fun b : G ⧸ H => a⁻¹ • b) := (continuous_const_smul _).measurable
    have ha := compactHaar_measurePreserving_mul_left G a⁻¹
    refine ⟨hb, ?_⟩
    rw [show ν = μ.map q from rfl, Measure.map_map hb hq.measurable,
      show (fun b : G ⧸ H => a⁻¹ • b) ∘ q = q ∘ (fun g => a⁻¹ * g) from rfl,
      ← Measure.map_map hq.measurable ha.measurable, ha.map_eq]
  have htranslate := (compactHaar_measurePreserving_mul_left G a⁻¹).quasiMeasurePreserving
  have hshift : ∀ᵐ g ∂μ, (e x).val (a⁻¹ * g) = x (q (a⁻¹ * g)) :=
    htranslate.ae (p := fun g : G => (e x).val g = x (q g)) (he x)
  have Hae : ((e z).val : G → ℂ) =ᵐ[μ] fun g => x (a⁻¹ • q g) := by
    rw [hz]
    filter_upwards [hw, hshift] with g hl hg
    exact hl.trans (hg.trans (congrArg (fun b => x b) (proj_smul H a⁻¹ g)))
  exact eq_ae_of_isometric_pullback hp hm e he x z Hae

theorem trivialInduction : trivialInductionType := by
  intro G _ _ _ _ _ _ H hH
  let ν := (compactHaar G).map (proj H)
  obtain ⟨e, he⟩ := trivialPullback H hH
  let ρ := inducedLeft (J := H) trivial
  let quotientAction : UnitaryRepresentation G (Lp ℂ 2 ν) :=
    { toMonoidHom :=
        { toFun := fun a => (e.trans (ρ a)).trans e.symm
          map_one' := by
            apply LinearIsometryEquiv.ext
            intro x
            change e.symm (ρ.toMonoidHom 1 (e x)) = x
            rw [map_one]
            exact e.symm_apply_apply _
          map_mul' := by
            intro a b
            apply LinearIsometryEquiv.ext
            intro x
            change e.symm (ρ.toMonoidHom (a * b) (e x)) =
              e.symm (ρ a (e (e.symm (ρ b (e x)))))
            rw [map_mul, e.apply_symm_apply]
            rfl }
      continuous_orbit := fun x => e.symm.continuous.comp (ρ.continuous_orbit (e x)) }
  have Hinter (a : G) (x : Lp ℂ 2 ν) : e (quotientAction a x) = ρ a (e x) :=
    e.apply_symm_apply _
  refine ⟨e, ρ, quotientAction, he, inducedLeft_ae trivial, ?_, Hinter⟩
  intro a x
  exact quotientTranslation_ae H e he a x (ρ a (e x)) (inducedLeft_ae trivial a (e x))

end

end GeoEleven.D03.HilbertInduction
