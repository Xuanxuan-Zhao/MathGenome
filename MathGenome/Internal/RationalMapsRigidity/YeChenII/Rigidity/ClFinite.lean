import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFinite
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClExample
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRoots
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHyper
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology D12Complex
open scoped unitInterval

namespace YeChenII

open ClFiniteSpec ClRootsSpec ClRootcoverSpec
open DiskSpec (S)
open DegreeDefsSpec (criticalSet)
open ClProjectiveSpec (coefficientTopology)
open private coefficientQuotient coefficientComplement_mk from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClProjective
open private parameterSphereContinuousAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti

local instance (d : ℕ) : TopologicalSpace (Rat d) := RatdefsSpec.ratTopology d
local instance (d : ℕ) : TopologicalSpace (ProjectiveCoefficients d) := coefficientTopology d

def finiteCriticalLocus : finiteCriticalLocus_type := ClFiniteSpec.finiteCriticalLocus

theorem simpleCritical_discriminant : simpleCritical_discriminant_type := by
  intro d hd
  obtain ⟨F, hF, hdisc⟩ := criticalDiscriminant_polynomial hd
  obtain ⟨e, he⟩ := rat_coefficient_homeomorph hd
  refine ⟨F, e, hF, he, ?_⟩
  ext f
  let p := e.symm f
  have hp : e p = f := e.apply_symm_apply f
  rw [← hp, e.injective.mem_set_image]
  change (∀ z ∈ criticalSet univ (e p).val, localDegree (e p).val z = 2) ↔
    p.val ∈ coefficientComplement (fun _ : Fin 1 => F)
  let M : RatdefsSpec.AdmissiblePair d :=
    ⟨(ClParamdefsSpec.pairCoefficients d).symm p.val.rep, p.property⟩
  have h₀ : (e p).val = RatdefsSpec.evalHomogeneousPair M :=
    congrArg Subtype.val (he p)
  have h₁ : MvPolynomial.eval p.val.rep F =
      ClDivisorSpec.projectiveDiscriminant (by omega : 2 ≤ 2 * d - 2)
        (RamSpec.binaryJacobian M.val) := by
    simpa only [M, Equiv.apply_symm_apply] using hdisc M.val
  rw [h₀]
  refine (criticalDiscriminant_simple hd M).symm.trans ?_
  rw [← h₁]
  exact ⟨fun hz => ⟨p.property, fun _ => hz⟩, fun hz => hz.2 0⟩

private theorem singletonCoefficientComplement_open {d : ℕ} (hd : 1 ≤ d)
    (F : MvPolynomial (CoefficientIndex d) ℂ) (hF : ∃ m, F.IsHomogeneous m) :
    IsOpen (coefficientComplement (fun _ : Fin 1 => F)) := by
  apply (coefficientQuotient d).isOpen_preimage.mp
  have h : (Projectivization.mk' ℂ : {v : CoefficientIndex d → ℂ // v ≠ 0} → _) ⁻¹'
      coefficientComplement (fun _ : Fin 1 => F) =
      (Projectivization.mk' ℂ) ⁻¹' rationalCoefficientLocus d ∩
        {v : {v : CoefficientIndex d → ℂ // v ≠ 0} | MvPolynomial.eval v.val F ≠ 0} := by
    ext v
    change Projectivization.mk ℂ v.val v.property ∈ coefficientComplement _ ↔
      (Projectivization.mk ℂ v.val v.property ∈ rationalCoefficientLocus d ∧
        MvPolynomial.eval v.val F ≠ 0)
    rw [coefficientComplement_mk (fun _ => hF) v.val v.property]
    rw [rationalCoefficientLocus_mk]
    exact and_congr_right fun _ => ⟨fun h => h 0, fun h _ => h⟩
  rw [h]
  exact ((rationalCoefficientLocus_open hd).preimage (coefficientQuotient d).continuous).inter
    (isOpen_ne_fun (F.continuous_eval.comp continuous_subtype_val) continuous_const)

theorem simpleCritical_properties : simpleCritical_properties_type := by
  intro d hd
  obtain ⟨F, e, hF, _, he⟩ := simpleCritical_discriminant hd
  obtain ⟨f, hf, _⟩ := criticalExample_separating hd 0
  have hn : (simpleCriticalLocus d).Nonempty := ⟨f, hf⟩
  let D : Set (ProjectiveCoefficients d) := coefficientComplement (fun _ : Fin 1 => F)
  let V : Set (rationalCoefficientLocus d) := Subtype.val ⁻¹' D
  change simpleCriticalLocus d = e '' V at he
  rw [he] at hn ⊢
  have hVn : V.Nonempty := by
    obtain ⟨_, p, hp, _⟩ := hn
    exact ⟨p, hp⟩
  have hDn : D.Nonempty := hVn.image Subtype.val |>.mono (image_preimage_subset _ _)
  have hD : IsPathConnected D := by
    obtain ⟨p, hp⟩ := hDn
    exact ⟨p, hp, fun q hq =>
      (coefficientComplement_by_lines (by omega : 1 ≤ d) _ (fun _ => hF)
        p hp q hq).mono inter_subset_left⟩
  have hV : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr <| by
    let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp hD
    let g : D → V := fun p => ⟨⟨p.val, p.property.1⟩, p.property⟩
    exact (show Function.Surjective g from fun p => ⟨⟨p.val.val, p.property⟩, rfl⟩).pathConnectedSpace (by fun_prop)
  exact ⟨e.isOpenMap _ ((singletonCoefficientComplement_open (by omega) F hF).preimage
    continuous_subtype_val), hV.image e.continuous,
    e.surjective.denseRange.dense_image e.continuous (coefficientComplement_dense (by omega : 1 ≤ d) _ (fun _ => hF) hDn)⟩

private abbrev CriticalRoot (d : ℕ) :=
  {p : simpleCriticalLocus d × S | p.2 ∈ criticalSet univ p.1.val.val}

private abbrev criticalProjection {d : ℕ} (p : CriticalRoot d) : simpleCriticalLocus d := p.val.1

private def firstRoot {d : ℕ} (p : CriticalPair d) : CriticalRoot d :=
  ⟨(p.val.1, p.val.2.1), p.property.1⟩

private def secondRoot {d : ℕ} (p : CriticalPair d) : CriticalRoot d :=
  ⟨(p.val.1, p.val.2.2), p.property.2⟩

private theorem criticalWeight_pos {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (t : rationalChartDomain i) (z : S) :
    0 < criticalWeight i t.val z ↔ z ∈ criticalSet univ
      (ClParamdefsSpec.ratInCoefficientChart (by omega) i t).val := by
  rw [(criticalRootVariation hd i).2.2 t z]
  change 0 < _ - 1 ↔ z ∈ univ ∧ 1 < _
  simp

private structure CriticalBall (d : ℕ) (hd : 2 ≤ d) where
  index : CoefficientIndex d
  center : ParameterSpace (2 * d + 1)
  radius : ℝ
  subsetDomain : Metric.ball center radius ⊆ rationalChartDomain index
  map : Metric.ball center radius → simpleCriticalLocus d
  openEmbedding : IsOpenEmbedding map
  map_eq : ∀ t, (map t).val =
    ClParamdefsSpec.ratInCoefficientChart (by omega) index ⟨t.val, subsetDomain t.property⟩

private abbrev CriticalBall.domain {d : ℕ} {hd : 2 ≤ d} (B : CriticalBall d hd) :=
  Metric.ball B.center B.radius

private theorem criticalBall_exists {d : ℕ} (hd : 2 ≤ d) (f : simpleCriticalLocus d) :
    ∃ (B : CriticalBall d hd) (t : B.domain), B.map t = f := by
  obtain ⟨hU, hEmb, hcover⟩ := rat_coefficient_charts hd
  obtain ⟨i, t, ht⟩ := hcover f.val
  let U := rationalChartDomain i
  let V : Set U := ClParamdefsSpec.ratInCoefficientChart (by omega) i ⁻¹' simpleCriticalLocus d
  have hV : IsOpen V := (simpleCritical_properties hd).1.preimage (hEmb i).continuous
  let W : Set (ParameterSpace (2 * d + 1)) := Subtype.val '' V
  have hW : IsOpen W := (hU i).isOpenMap_subtype_val _ hV
  have htV : t ∈ V := by
    change ClParamdefsSpec.ratInCoefficientChart _ i t ∈ simpleCriticalLocus d
    rw [ht]
    exact f.property
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (show t.val ∈ W from ⟨t, htV, rfl⟩))
  let B := Metric.ball t.val r
  have hBU : B ⊆ U := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := hsub hx
    exact u.property
  let a (x : B) : U := ⟨x.val, hBU x.property⟩
  have ha (x : B) : a x ∈ V := by
    obtain ⟨u, hu, he⟩ := hsub x.property
    have hua : u = a x := Subtype.ext he
    rwa [← hua]
  let e (x : B) : simpleCriticalLocus d := ⟨ClParamdefsSpec.ratInCoefficientChart (by omega) i (a x), ha x⟩
  have ha' : IsOpenEmbedding a :=
    IsOpenEmbedding.of_comp a (hU i).isOpenEmbedding_subtypeVal
      Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have he : IsOpenEmbedding e := by
    have hu : IsOpenEmbedding (Subtype.val ∘ e) := (hEmb i).comp ha'
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hu.toIsEmbedding, ?_⟩
    have heq : range e = Subtype.val ⁻¹' range (Subtype.val ∘ e) := by
      ext p
      simp [Subtype.ext_iff]
    rw [heq]
    exact hu.isOpen_range.preimage continuous_subtype_val
  exact ⟨⟨i, t.val, r, hBU, e, he, fun _ => rfl⟩,
    ⟨t.val, Metric.mem_ball_self hr⟩, Subtype.ext ht⟩

private structure CriticalLabels {d : ℕ} {hd : 2 ≤ d} (B : CriticalBall d hd) where
  ι : Type
  finite : Finite ι
  label : ι → B.domain → S
  holomorphic : ∀ j, IsRootLabel (rootRelation (criticalWeight B.index)) (label j)
  critical : ∀ j t, label j t ∈ criticalSet univ (B.map t).val.val
  injective : ∀ t, Function.Injective (fun j => label j t)
  exhaustive : ∀ t, ∀ z ∈ criticalSet univ (B.map t).val.val, ∃ j, label j t = z

private theorem CriticalBall.labels {d : ℕ} {hd : 2 ≤ d} (B : CriticalBall d hd)
    (t₀ : B.domain) : Nonempty (CriticalLabels B) := by
  let i := B.index
  let a (t : B.domain) : rationalChartDomain i := ⟨t.val, B.subsetDomain t.property⟩
  have hroot (t : B.domain) (z : S) :
      rootRelation (criticalWeight i) t.val z ↔ z ∈ criticalSet univ (B.map t).val.val := by
    rw [B.map_eq]
    exact criticalWeight_pos hd i (a t) z
  have hs (t : B.domain) (z : S) (hz : 0 < criticalWeight i t.val z) :
      criticalWeight i t.val z = 1 := by
    have hc := (B.map t).property z ((hroot t z).mp hz)
    rw [B.map_eq] at hc
    change DegreeDefsSpec.localDegree
      (ClParamdefsSpec.ratInCoefficientChart (by omega) i (a t)).val z = 2 at hc
    rw [(criticalRootVariation hd i).2.2 (a t) z, hc]
  obtain ⟨g, ⟨hg, hinj⟩, _⟩ :=
    (criticalRootVariation hd i).2.1.2.2 B.center B.radius B.subsetDomain
      (fun t ht => hs ⟨t, ht⟩) t₀
  have hfin := (criticalRootVariation hd i).1.1 (a t₀)
  let : Finite {z : S // rootRelation (criticalWeight i) t₀.val z} := hfin.to_subtype
  exact ⟨⟨_, inferInstance, g, fun j => (hg j).1,
    fun j t => (hroot t _).mp ((hg j).1.1 t), fun t => (hinj t).1,
    fun t z hz => (hinj t).2 z ((hroot t z).mpr hz)⟩⟩

private def CriticalLabels.mark {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j : L.ι) (t : B.domain) : CriticalRoot d :=
  ⟨(B.map t, L.label j t), L.critical j t⟩

open private continuous_isRootLabel from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRootcover

private theorem CriticalLabels.mark_openEmbedding {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j : L.ι) : IsOpenEmbedding (L.mark j) := by
  have hc : Continuous (L.mark j) :=
    (B.openEmbedding.continuous.prodMk (continuous_isRootLabel (L.holomorphic j))).subtype_mk _
  exact (criticalRootCover hd).1.isLocalHomeomorph.isOpenEmbedding_of_comp B.openEmbedding hc

private def CriticalLabels.markPair {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j k : L.ι) (t : B.domain) : CriticalPair d :=
  ⟨(B.map t, (L.label j t, L.label k t)), L.critical j t, L.critical k t⟩

private theorem CriticalLabels.markPair_openEmbedding {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j k : L.ι) : IsOpenEmbedding (L.markPair j k) := by
  have h₁ : Continuous (firstRoot : CriticalPair d → _) :=
    (continuous_fst.comp continuous_subtype_val |>.prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have h₂ : Continuous (secondRoot : CriticalPair d → _) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hm := L.mark_openEmbedding j
  have hk := L.mark_openEmbedding k
  have hc : Continuous (L.markPair j k) :=
    (B.openEmbedding.continuous.prodMk
      ((continuous_isRootLabel (L.holomorphic j)).prodMk
        (continuous_isRootLabel (L.holomorphic k)))).subtype_mk _
  refine ⟨?_, ?_⟩
  · exact IsEmbedding.of_comp hc h₁ hm.toIsEmbedding
  · have he : range (L.markPair j k) =
        firstRoot ⁻¹' range (L.mark j) ∩ secondRoot ⁻¹' range (L.mark k) := by
      ext p
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
      · rintro ⟨⟨t, ht⟩, ⟨u, hu⟩⟩
        have ht' := congrArg Subtype.val ht
        have hu' := congrArg Subtype.val hu
        have htu : t = u := B.openEmbedding.injective
          ((congrArg Prod.fst ht').trans (congrArg Prod.fst hu').symm)
        subst u
        have hb : B.map t = p.val.1 := congrArg Prod.fst ht'
        have hj : L.label j t = p.val.2.1 := congrArg Prod.snd ht'
        have hk' : L.label k t = p.val.2.2 := congrArg Prod.snd hu'
        exact ⟨t, Subtype.ext (Prod.ext hb (Prod.ext hj hk'))⟩
    rw [he]
    exact (hm.isOpen_range.preimage h₁).inter (hk.isOpen_range.preimage h₂)

private def sphereExtension {n : ℕ} {U : Set (ParameterSpace n)} (f : U → S)
    (t : ParameterSpace n) : S := by
  classical
  exact if h : t ∈ U then f ⟨t, h⟩ else sphereInfty

private theorem sphereExtension_apply {n : ℕ} {U : Set (ParameterSpace n)} (f : U → S)
    (t : U) : sphereExtension f t.val = f t := by
  classical
  simp [sphereExtension, t.property]

private def CriticalLabels.orbit {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j : L.ι) (n : ℕ) (t : B.domain) : S :=
  RatdefsSpec.ratIterate (B.map t).val n (L.label j t)

private theorem CriticalLabels.orbit_holomorphic {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j : L.ι) (n : ℕ) :
    ClParamdefsSpec.ParameterSphereHolomorphicOn B.domain (sphereExtension (L.orbit j n)) := by
  refine ⟨Metric.isOpen_ball, ?_⟩
  intro t ht
  let g := sphereExtension (L.label j)
  have hg : ClParamdefsSpec.ParameterSphereHolomorphicOn B.domain g := (L.holomorphic j).2
  obtain ⟨c, W, hW, htW, hWB, hmap, hdiff⟩ := hg.2 t ht
  let G (x : ParameterSpace (2 * d + 1)) := (x, sphereCoordinate c (g x))
  have hG : DifferentiableOn ℂ G W := differentiable_id.differentiableOn.prodMk hdiff
  obtain ⟨F, hF, hloc⟩ := ratIterate_jointHolomorphic (by omega : 1 ≤ d) B.index n c
  have htG : G t ∈ ClParamdefsSpec.rationalChartDomain B.index ×ˢ (sphereCoordinate c).target :=
    ⟨B.subsetDomain ht, (sphereCoordinate c).map_source (hmap htW)⟩
  obtain ⟨b, V, hV, htV, _, hFV, hdiffF⟩ := hloc (G t) htG
  let W' := W ∩ G ⁻¹' V
  have hW' : IsOpen W' := hG.continuousOn.isOpen_inter_preimage hW hV
  have hagree (x : ParameterSpace (2 * d + 1)) (hx : x ∈ W') :
      F (G x) = sphereExtension (L.orbit j n) x := by
    let y : B.domain := ⟨x, hWB hx.1⟩
    let u : ClParamdefsSpec.rationalChartDomain B.index := ⟨x, B.subsetDomain y.property⟩
    have h₀ : (sphereCoordinate c).symm (sphereCoordinate c (g x)) = L.label j y :=
      ((sphereCoordinate c).left_inv (hmap hx.1)).trans (sphereExtension_apply _ y)
    rw [show G x = (u.val, sphereCoordinate c (g x)) from rfl, hF, h₀,
      sphereExtension_apply (L.orbit j n) y, CriticalLabels.orbit, B.map_eq]
  refine ⟨b, W', hW', ⟨htW, htV⟩, fun x hx => hWB hx.1, ?_, ?_⟩
  · intro x hx
    rw [← hagree x hx]
    exact hFV hx.2
  · exact (hdiffF.comp (hG.mono inter_subset_left) (fun x hx => hx.2)).congr
      (fun x hx => congrArg (sphereCoordinate b) (hagree x hx).symm)

private theorem CriticalLabels.orbit_continuous {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j : L.ι) (n : ℕ) : Continuous (L.orbit j n) := by
  have h : ContinuousOn (sphereExtension (L.orbit j n)) B.domain :=
    fun _ ht => (parameterSphereContinuousAt (L.orbit_holomorphic j n) ht).continuousWithinAt
  exact (continuousOn_iff_continuous_domRestrict.mp h).congr (sphereExtension_apply _)

private theorem CriticalLabels.eqOn_orbit_of_germ {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j k : L.ι) (n m : ℕ) (t : B.domain)
    (h : L.orbit j n =ᶠ[𝓝 t] L.orbit k m) : L.orbit j n = L.orbit k m := by
  have h₀ : sphereExtension (L.orbit j n) =ᶠ[𝓝 t.val] sphereExtension (L.orbit k m) := by
    rw [← Metric.isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq t]
    exact h.mono fun u hu => (sphereExtension_apply _ u).trans (hu.trans (sphereExtension_apply _ u).symm)
  have he := parameterSphereIdentity (convex_ball B.center B.radius).isPreconnected t.property
    (L.orbit_holomorphic j n) (L.orbit_holomorphic k m) h₀
  exact funext fun u => (sphereExtension_apply _ u).symm.trans ((he u.property).trans
    (sphereExtension_apply _ u))

private theorem CriticalLabels.collisionGerm_iff {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (j k : L.ι) (n m : ℕ) (t : B.domain) :
    CriticalCollisionGerm n m (L.markPair j k t) ↔ L.orbit j n = L.orbit k m := by
  unfold CriticalCollisionGerm
  rw [← (L.markPair_openEmbedding j k).map_nhds_eq t]
  change (L.orbit j n =ᶠ[𝓝 t] L.orbit k m) ↔ _
  exact ⟨L.eqOn_orbit_of_germ j k n m t, fun h => h.eventuallyEq⟩

private theorem collisionGerm_clopen {d : ℕ} (hd : 2 ≤ d) (n m : ℕ) :
    IsClopen {p : CriticalPair d | CriticalCollisionGerm n m p} := by
  have hlocal (p : CriticalPair d) :
      ∀ᶠ q : CriticalPair d in 𝓝 p, CriticalCollisionGerm n m q ↔ CriticalCollisionGerm n m p := by
    obtain ⟨B, t, ht⟩ := criticalBall_exists hd p.val.1
    obtain ⟨L⟩ := B.labels t
    obtain ⟨j, hj⟩ := L.exhaustive t p.val.2.1 (ht.symm ▸ p.property.1)
    obtain ⟨k, hk⟩ := L.exhaustive t p.val.2.2 (ht.symm ▸ p.property.2)
    have hp : L.markPair j k t = p := Subtype.ext (Prod.ext ht (Prod.ext hj hk))
    rw [← hp, ← (L.markPair_openEmbedding j k).map_nhds_eq t]
    change ∀ᶠ u : B.domain in 𝓝 t,
      CriticalCollisionGerm n m (L.markPair j k u) ↔ CriticalCollisionGerm n m (L.markPair j k t)
    exact Eventually.of_forall fun u =>
      (L.collisionGerm_iff j k n m u).trans (L.collisionGerm_iff j k n m t).symm
  constructor
  · apply isOpen_compl_iff.mp
    exact isOpen_iff_mem_nhds.mpr fun p hp => (hlocal p).mono fun q hq => fun h => hp (hq.mp h)
  · exact isOpen_iff_mem_nhds.mpr fun p hp => (hlocal p).mono fun q hq => hq.mpr hp

theorem criticalCollision_continuation : criticalCollision_continuation_type := by
  intro d hd n m γ p hp hgerm
  have hc := criticalRootCover hd
  obtain ⟨a, ⟨ha₀, ha⟩, _⟩ := hc.2.2.2 γ p.val.2.1 (hp ▸ p.property.1)
  obtain ⟨b, ⟨hb₀, hb⟩, _⟩ := hc.2.2.2 γ p.val.2.2 (hp ▸ p.property.2)
  let q (t : I) : CriticalPair d := ⟨(γ t, (a t, b t)), ha t, hb t⟩
  have hq : Continuous q :=
    (γ.continuous.prodMk (a.continuous.prodMk b.continuous)).subtype_mk _
  have hq₀ : q 0 = p := Subtype.ext (Prod.ext hp.symm (Prod.ext ha₀ hb₀))
  have hg : IsClopen (q ⁻¹' {p | CriticalCollisionGerm n m p}) :=
    (collisionGerm_clopen hd n m).preimage hq
  have hall := hg.eq_univ ⟨0, show CriticalCollisionGerm n m (q 0) from hq₀.symm ▸ hgerm⟩
  have same (t : I) (ht : a t = b t) : a = b := by
    have h := hc.1.eq_of_comp_eq
      ((show Continuous firstRoot from by unfold firstRoot; fun_prop).comp hq)
      ((show Continuous secondRoot from by unfold secondRoot; fun_prop).comp hq)
      (show criticalProjection ∘ firstRoot ∘ q = criticalProjection ∘ secondRoot ∘ q from rfl)
      t (Subtype.ext (Prod.ext rfl ht))
    exact ContinuousMap.ext fun u => congrArg (fun g : I → CriticalRoot d => (g u).val.2) h
  refine ⟨a, b, ha₀, hb₀, fun t => ⟨q t, rfl, ?_, ?_⟩⟩
  · exact (show t ∈ q ⁻¹' {p | CriticalCollisionGerm n m p} from hall.symm ▸ mem_univ t)
  · refine ⟨fun e => ha₀.symm.trans ((congrArg (fun g : C(I, S) => g 0) (same t e)).trans hb₀),
      fun e => congrArg (fun g : C(I, S) => g t) (same 0 (ha₀.trans (e.trans hb₀.symm)))⟩

private theorem CriticalLabels.orbit_ne_of_indices_ne {d N : ℕ} {hd : 2 ≤ d}
    {B : CriticalBall d hd} (L : CriticalLabels B) (t : B.domain)
    (u v : L.ι × Fin (N + 1)) (huv : u ≠ v) :
    ¬ CriticalCollisionGerm u.2.val v.2.val (L.markPair u.1 v.1 t) := by
  intro hg
  obtain ⟨f, hf, hsep⟩ := criticalExample_separating hd N
  let f₁ : simpleCriticalLocus d := ⟨f, hf⟩
  let : PathConnectedSpace (simpleCriticalLocus d) :=
    isPathConnected_iff_pathConnectedSpace.mp (simpleCritical_properties hd).2.1
  let γ := PathConnectedSpace.somePath (B.map t) f₁
  have hγ₀ : (L.markPair u.1 v.1 t).val.1 = γ 0 := γ.source.symm
  obtain ⟨a, b, _, _, h⟩ :=
    criticalCollision_continuation hd u.2.val v.2.val γ.toContinuousMap _ hγ₀ hg
  obtain ⟨q, hq, hger, hsame⟩ := h 1
  have hbase : q.val.1 = f₁ := (congrArg Prod.fst hq).trans γ.target
  have he : RatdefsSpec.ratIterate f u.2.val q.val.2.1 =
      RatdefsSpec.ratIterate f v.2.val q.val.2.2 := by
    have h₀ := hger.self_of_nhds
    change RatdefsSpec.ratIterate q.val.1.val u.2.val q.val.2.1 =
      RatdefsSpec.ratIterate q.val.1.val v.2.val q.val.2.2 at h₀
    rwa [hbase] at h₀
  have ha := q.property.1
  have hb := q.property.2
  rw [hbase] at ha hb
  have hidx : ((⟨q.val.2.1, ha⟩, u.2) : criticalSet univ f.val × Fin (N + 1)) =
      (⟨q.val.2.2, hb⟩, v.2) := hsep he
  have hpoint : a 1 = b 1 := by
    have h₀ := congrArg (fun x : criticalSet univ f.val × Fin (N + 1) => x.1.val) hidx
    change q.val.2.1 = q.val.2.2 at h₀
    rw [hq] at h₀
    exact h₀
  have htime : u.2 = v.2 :=
    congrArg (fun x : criticalSet univ f.val × Fin (N + 1) => x.2) hidx
  exact huv (Prod.ext (L.injective t (hsame.mp hpoint)) htime)

private theorem CriticalLabels.finite_locus_preimage {d : ℕ} {hd : 2 ≤ d} {B : CriticalBall d hd}
    (L : CriticalLabels B) (N : ℕ) :
    let e : B.domain → Rat d := Subtype.val ∘ B.map
    IsOpen (e ⁻¹' finiteCriticalLocus d N) ∧ Dense (e ⁻¹' finiteCriticalLocus d N) := by
  let e : B.domain → Rat d := Subtype.val ∘ B.map
  let J := L.ι × Fin (N + 1)
  let K := {p : J × J // p.1 ≠ p.2}
  let U (p : K) : Set B.domain :=
    {t | L.orbit p.val.1.1 p.val.1.2.val t ≠ L.orbit p.val.2.1 p.val.2.2.val t}
  have hU : e ⁻¹' finiteCriticalLocus d N = ⋂ p, U p := by
    ext t
    refine ⟨?_, ?_⟩
    · intro ht
      apply mem_iInter.mpr
      intro p h
      let u : criticalSet univ (B.map t).val.val × Fin (N + 1) := (⟨L.label p.val.1.1 t, L.critical p.val.1.1 t⟩, p.val.1.2)
      let v : criticalSet univ (B.map t).val.val × Fin (N + 1) := (⟨L.label p.val.2.1 t, L.critical p.val.2.1 t⟩, p.val.2.2)
      have he : u = v := ht.2 h
      have hlabel := congrArg (fun x : criticalSet univ (B.map t).val.val × Fin (N + 1) =>
        x.1.val) he
      have htime : p.val.1.2 = p.val.2.2 :=
        congrArg (fun x : criticalSet univ (B.map t).val.val × Fin (N + 1) => x.2) he
      exact p.property (Prod.ext (L.injective t hlabel) htime)
    · intro ht
      refine ⟨(B.map t).property, ?_⟩
      intro u v huv
      obtain ⟨j, hj⟩ := L.exhaustive t u.1.val u.1.property
      obtain ⟨k, hk⟩ := L.exhaustive t v.1.val v.1.property
      have he : L.orbit j u.2.val t = L.orbit k v.2.val t := by
        simpa only [CriticalLabels.orbit, hj, hk, e, Function.comp_apply] using huv
      have heq : (j, u.2) = (k, v.2) := by
        by_contra hn
        exact (mem_iInter.mp ht ⟨((j, u.2), (k, v.2)), hn⟩) he
      have htime : u.2 = v.2 := congrArg (fun x : J => x.2) heq
      exact Prod.ext (Subtype.ext (hj.symm.trans ((congrArg (fun x : J => L.label x.1 t) heq).trans hk)))
        htime
  have ho (p : K) : IsOpen (U p) :=
    isOpen_ne_fun (L.orbit_continuous _ _) (L.orbit_continuous _ _)
  have hden (p : K) : Dense (U p) := by
    rw [dense_iff_inter_open]
    intro V hV hVn
    by_contra hn
    obtain ⟨t, ht⟩ := hVn
    have hloc : L.orbit p.val.1.1 p.val.1.2.val =ᶠ[𝓝 t] L.orbit p.val.2.1 p.val.2.2.val :=
      Filter.mem_of_superset (hV.mem_nhds ht) fun s hs => not_ne_iff.mp (fun he => hn ⟨s, hs, he⟩)
    exact L.orbit_ne_of_indices_ne t p.val.1 p.val.2 p.property
      ((L.collisionGerm_iff _ _ _ _ t).mpr (L.eqOn_orbit_of_germ _ _ _ _ t hloc))
  let : Finite L.ι := L.finite
  let : LocallyCompactSpace B.domain := Metric.isOpen_ball.locallyCompactSpace
  have h := And.intro (isOpen_iInter_of_finite ho) (dense_iInter_of_isOpen ho hden)
  change IsOpen (e ⁻¹' finiteCriticalLocus d N) ∧ Dense (e ⁻¹' finiteCriticalLocus d N)
  rwa [hU]

theorem finiteCritical_properties : finiteCritical_properties_type := by
  intro d hd N
  have ball (f : simpleCriticalLocus d) :
      ∃ (B : CriticalBall d hd) (t : B.domain), B.map t = f ∧
        let e : B.domain → Rat d := Subtype.val ∘ B.map
        IsOpenEmbedding e ∧ IsOpen (e ⁻¹' finiteCriticalLocus d N) ∧
          Dense (e ⁻¹' finiteCriticalLocus d N) := by
    obtain ⟨B, t, ht⟩ := criticalBall_exists hd f
    obtain ⟨L⟩ := B.labels t
    exact ⟨B, t, ht, (simpleCritical_properties hd).1.isOpenEmbedding_subtypeVal.comp
      B.openEmbedding, L.finite_locus_preimage N⟩
  constructor
  · refine isOpen_iff_mem_nhds.mpr fun f hf => ?_
    obtain ⟨B, t, ht, he, ho, _⟩ := ball ⟨f, hf.1⟩
    let e : B.domain → Rat d := Subtype.val ∘ B.map
    have ht' : e t = f := congrArg Subtype.val ht
    have hmem : t ∈ e ⁻¹' finiteCriticalLocus d N := by
      change e t ∈ finiteCriticalLocus d N
      rwa [ht']
    change finiteCriticalLocus d N ∈ 𝓝 f
    rw [← ht']
    exact Filter.mem_of_superset (he.image_mem_nhds.mpr (ho.mem_nhds hmem))
      (image_preimage_subset e (finiteCriticalLocus d N))
  · rw [dense_iff_inter_open]
    intro V hV hVn
    obtain ⟨f, hfV, hf⟩ := (simpleCritical_properties hd).2.2.inter_open_nonempty V hV hVn
    obtain ⟨B, t, ht, he, _, hden⟩ := ball ⟨f, hf⟩
    let e : B.domain → Rat d := Subtype.val ∘ B.map
    have ht' : e t = f := congrArg Subtype.val ht
    have htV : t ∈ e ⁻¹' V := by
      change e t ∈ V
      rwa [ht']
    obtain ⟨s, hsV, hs⟩ := hden.inter_open_nonempty (e ⁻¹' V) (hV.preimage he.continuous) ⟨t, htV⟩
    exact ⟨e s, hsV, hs⟩

end YeChenII
