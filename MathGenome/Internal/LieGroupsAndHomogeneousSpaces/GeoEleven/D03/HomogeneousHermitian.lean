import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HomogeneousHermitian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.EquivariantBundles
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.SmoothRepresentation
import Batteries.Tactic.OpenPrivate

open Set Filter Topology Function MulOpposite
open scoped Manifold ContDiff

namespace GeoEleven.D03

open AN06.Groups
open Specs.GeoEleven.AssociatedBundle Specs.GeoEleven.EquivariantBundles
open Specs.GeoEleven.BundleCharts Specs.GeoEleven.D03.HomogeneousHermitian

open private mk_eq_iff base_unit from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle

set_option backward.isDefEq.respectTransparency false in
private theorem unitaryAction_smooth {D H W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace D H] [LieGroup 𝓘(ℝ, D) ∞ H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (σ : UnitaryRepresentation H W) :
    let := unitaryAction σ
    ContMDiffSMul 𝓘(ℝ, D) 𝓘(ℝ, W) ∞ H W := by
  let := unitaryAction σ
  constructor
  let b := Module.finBasis ℂ W
  let e := b.equivFun.toContinuousLinearEquiv
  have he : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Fin (Module.finrank ℂ W) → ℂ) ∞ e :=
    (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff
  have hr : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℂ W) → ℂ) 𝓘(ℝ, W) ∞ e.symm :=
    (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff
  have hi := he.of_comp_isOpenEmbedding e.toHomeomorph.isOpenEmbedding (f := id)
  let := e.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  have ho := hr.comp (contMDiff_isOpenEmbedding e.toHomeomorph.isOpenEmbedding (n := ∞))
  have h := representationAction_smooth (E := D) b (Specs.GeoEleven.D03.ComplexActions.unitaryToContinuous σ)
  have hcomp := ho.comp (h.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd)))
  convert hcomp using 1
  funext p
  exact (e.symm_apply_apply (σ p.1 p.2)).symm

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The continuous-section correspondence preserves the metric of the associated bundle
and intertwines the two left actions. -/
theorem homogeneousHermitian : homogeneousHermitianType := by
  classical
  intro E G W _ _ _ _ _ _ _ _ _ _ _ H hH _ _ _ σ
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let := unitaryAction σ
  let Q := Total H G W
  obtain ⟨hT, hS, D, B, CD, CB, hD, hB, _, hp⟩ :=
    GeoEleven.EquivariantBundles.closedCosetData (E := E) H hH
  let := CD
  let := CB
  let := hD
  let := hB
  let := hT
  let := hS
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let : ContMDiffSMul 𝓘(ℝ, D) 𝓘(ℝ, W) ∞ H W := unitaryAction_smooth σ
  let n := Module.finrank ℝ W
  let coords : W ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let : SecondCountableTopology W := coords.toHomeomorph.secondCountableTopology
  let β : Q → G ⧸ H := base (proj H) hp.2.2.2.1
  obtain ⟨C, hC, _, _, action, A, M, bundle, move, _, hlift, frames, _⟩ :=
    GeoEleven.EquivariantBundles.induce (EG := E) (EH := D) (EB := B) (𝕜 := ℂ) (V := W)
      H (fun h => ⟨(σ h).toLinearEquiv, fun _ => rfl⟩) hp
  let := C
  let := hC
  let := action
  let : ∀ b, AddCommGroup (Fiber β b) := A
  let : ∀ b, Module ℂ (Fiber β b) := M
  refine ⟨B, CB, C, hB, hC, hp.2.2.2.1, action, A, M, bundle, move, ?_⟩
  have frameAt (b : G ⧸ H) (g : G) (hg : proj H g = b) :
      ∃ L : W ≃ₗ[ℂ] Fiber β b, ∀ v, (L v).val = mk (H := H) g v := by
    subst b
    exact frames g
  let t (b : G ⧸ H) := (hp.2.1 b).choose
  have ht (b : G ⧸ H) : proj H (t b) = b := (hp.2.1 b).choose_spec
  let L (b : G ⧸ H) := (frameAt b (t b) (ht b)).choose
  have hL (b : G ⧸ H) (w : W) : (L b w).val = mk (H := H) (t b) w :=
    (frameAt b (t b) (ht b)).choose_spec w
  -- A choice of representative gives coordinates in the fiber. The next equality
  -- shows that the pairing is independent of this choice.
  let metric (b : G ⧸ H) (x y : Fiber β b) := inner ℂ ((L b).symm y) ((L b).symm x)
  have metricFrame (b : G ⧸ H) (g : G) (hg : proj H g = b)
      (x y : Fiber β b) (v w : W)
      (hx : x.val = mk (H := H) g v) (hy : y.val = mk (H := H) g w) :
      metric b x y = inner ℂ w v := by
    let h : H := ⟨(t b)⁻¹ * g, QuotientGroup.eq.mp ((ht b).trans hg.symm)⟩
    have hh (u : W) : mk (H := H) (t b) (h • u) = mk (H := H) g u :=
      mk_eq_iff.mpr ⟨h, mul_inv_cancel_left _ _, inv_smul_smul h u⟩
    have hv' : L b (h • v) = x := Subtype.ext ((hL b _).trans ((hh v).trans hx.symm))
    have hw' : L b (h • w) = y := Subtype.ext ((hL b _).trans ((hh w).trans hy.symm))
    change inner ℂ ((L b).symm y) ((L b).symm x) = _
    rw [← hv', ← hw', LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (σ h).inner_map_map w v
  let c (b : G ⧸ H) := (hp.2.2.2.2 b).choose
  have cover (b : G ⧸ H) : b ∈ (c b).baseSet := (hp.2.2.2.2 b).choose_spec
  obtain ⟨_, _, C', _, _, _, _, _, d, hd, hcoord, hinv, _, _, _, ⟨corr, hcorr⟩⟩ :=
    GeoEleven.AssociatedSections.associatedSections
      (EF := W) (F := W) (proj H) hp c (fun b => ⟨b, cover b⟩)
  let dChart (i : G ⧸ H) := (d i).chart
  have dMem (i : G ⧸ H) (q : Q) (hq : β q ∈ (c i).baseSet) :
      q ∈ (dChart i).source := by
    change q ∈ (d i).chart.source
    rw [(d i).source_eq, mem_preimage, hd]
    exact hq
  have dBase (i : G ⧸ H) (q : Q) (hq : q ∈ (dChart i).source) :
      (dChart i q).1 = β q := (d i).over_base q hq
  let := C
  refine ⟨metric, ?_, ?_, ?_⟩
  · have chartRep (i : G ⧸ H) (q : Q) (hq : β q ∈ (c i).baseSet) :
        q = mk (H := H) (unitSection (c i) (β q)) ((dChart i) q).2 := by
      have hs := dMem i q hq
      have hbase := dBase i q hs
      have hh := (dChart i).left_inv hs
      rw [show (dChart i) q = (β q, ((dChart i) q).2) from Prod.ext hbase rfl,
        hinv i _ _ hq] at hh
      exact hh.symm
    -- Compute the quotient chart coordinate after any smooth local lift.
    have coordAt (i : G ⧸ H) (q : Q) (hq : β q ∈ (c i).baseSet) :
        ContMDiffAt 𝓘(ℝ, B × W) 𝓘(ℝ, W) ∞ (fun z : Q => ((dChart i) z).2) q := by
      obtain ⟨O, hqO, l, hl, hrep⟩ := hlift q
      let x : O := ⟨q, hqO⟩
      have hproj (z : O) : proj H (l z).1 = β z.val := congrArg β (hrep z)
      have hmem : (l x).1 ∈ (c i).chart.source := by
        rw [(c i).source_eq, mem_preimage, hproj]
        exact hq
      have hs := ((c i).smooth_toFun _ hmem).contMDiffAt ((c i).chart.open_source.mem_nhds hmem)
      have hlocal := ((hs.comp x hl.fst.contMDiffAt).snd.smul hl.snd.contMDiffAt)
      apply (contMDiffAt_subtype_iff (x := x)).mp
      apply hlocal.congr_of_eventuallyEq
      have hnear : ∀ᶠ z : O in 𝓝 x, β z.val ∈ (c i).baseSet :=
        ((bundle.smooth_proj.continuous.comp continuous_subtype_val).continuousAt
          ((c i).baseSet.isOpen.mem_nhds hq))
      filter_upwards [hnear] with z hz
      exact congrArg Prod.snd ((congrArg (dChart i) (hrep z)).symm.trans
        (hcoord i (l z).1 (l z).2 ((hproj z).symm ▸ hz)))
    intro x y hy
    change β y = β x at hy
    let i := β x
    have hx := cover i
    have hy' : β y ∈ (c i).baseSet := hy.symm ▸ hx
    refine ⟨fun z => inner ℂ ((dChart i) z.2).2 ((dChart i) z.1).2, ?_, ?_⟩
    · exact (contDiff_inner (𝕜 := ℂ)).contMDiff.contMDiffAt.comp (x, y)
        (((coordAt i y hy').comp (x, y) contMDiffAt_snd).prodMk_space
          ((coordAt i x hx).comp (x, y) contMDiffAt_fst))
    · have hnear : ∀ᶠ z : Q × Q in 𝓝 (x, y), β z.1 ∈ (c i).baseSet :=
        (bundle.smooth_proj.continuous.comp continuous_fst).continuousAt
          ((c i).baseSet.isOpen.mem_nhds hx)
      filter_upwards [hnear] with z hz he
      change β z.2 = β z.1 at he
      have hzy : β z.2 ∈ (c i).baseSet := he.symm ▸ hz
      exact (metricFrame (β z.1) (unitSection (c i) (β z.1)) (base_unit (c i) hz)
        ⟨z.1, rfl⟩ ⟨z.2, he⟩ _ _ (chartRep i z.1 hz)
        (by simpa only [he] using chartRep i z.2 hzy)).symm
  · intro g
    obtain ⟨Lg, hLg⟩ := frames g
    exact ⟨Lg, hLg, fun v w => metricFrame _ g rfl _ _ v w (hLg v) (hLg w)⟩
  · let U : Submodule ℂ (G → W) :=
      { carrier := {f | Continuous f ∧ ∀ (g : G) (h : H),
            f (g * (h : G)) = σ h⁻¹ (f g)}
        zero_mem' := ⟨continuous_const, fun _ _ => (map_zero _).symm⟩
        add_mem' := by
          intro f k hf hk
          exact ⟨hf.1.add hk.1, fun g h => by
            change f (g * (h : G)) + k (g * (h : G)) = σ h⁻¹ (f g + k g)
            rw [hf.2 g h, hk.2 g h, map_add]⟩
        smul_mem' := by
          intro a f hf
          exact ⟨continuous_const.smul hf.1, fun g h => by
            change a • f (g * (h : G)) = σ h⁻¹ (a • f g)
            rw [hf.2 g h, map_smul]⟩ }
    let fwd (f : U) : (b : G ⧸ H) → Fiber β b :=
      fun b => ⟨(corr ⟨f.val, f.property⟩).val b, (corr ⟨f.val, f.property⟩).property.2 b⟩
    have fwd_mk (f : U) (g : G) : (fwd f (proj H g)).val = mk (H := H) g (f.val g) :=
      hcorr ⟨f.val, f.property⟩ g
    have fwd_frame (f : U) (b : G ⧸ H) : fwd f b = L b (f.val (t b)) := by
      apply Subtype.ext
      rw [hL, ← fwd_mk, ht]
    let T : U →ₗ[ℂ] ((b : G ⧸ H) → Fiber β b) :=
      { toFun := fwd
        map_add' := by
          intro f k
          funext b
          change fwd (f + k) b = fwd f b + fwd k b
          simp only [fwd_frame]
          exact map_add (L b) _ _
        map_smul' := by
          intro a f
          funext b
          change fwd (a • f) b = a • fwd f b
          simp only [fwd_frame]
          exact map_smul (L b) _ _ }
    have hinj : Function.Injective T := by
      intro f k heq
      apply Subtype.ext
      funext g
      obtain ⟨Lg, hLg⟩ := frames g
      apply Lg.injective
      apply Subtype.ext
      have heq' : (fwd f (proj H g)).val = (fwd k (proj H g)).val :=
        congrArg (fun s => (s (proj H g)).val) heq
      rw [fwd_mk, fwd_mk] at heq'
      simpa only [hLg] using heq'
    let e := LinearEquiv.ofInjective T hinj
    refine ⟨U, T.range, fun _ => Iff.rfl, ?_, e, fwd_mk, ?_, ?_⟩
    · intro s
      constructor
      · rintro ⟨f, rfl⟩
        exact (corr ⟨f.val, f.property⟩).property.1
      · intro hs
        let sec : {s : (G ⧸ H) → Q // Continuous s ∧ ∀ b, β (s b) = b} := ⟨fun b => (s b).val, hs, fun b => (s b).property⟩
        let f := corr.symm sec
        refine ⟨⟨f.val, f.property⟩, ?_⟩
        funext b
        apply Subtype.ext
        exact congrArg (fun w => w.val b) (corr.apply_symm_apply sec)
    · intro f g
      change Real.sqrt (metric (proj H g) (fwd f _) (fwd f _)).re = _
      rw [metricFrame _ g rfl _ _ _ _ (fwd_mk f g) (fwd_mk f g)]
      exact (congrArg Real.sqrt (inner_self_eq_norm_sq (𝕜 := ℂ) (f.val g))).trans
        (Real.sqrt_sq (norm_nonneg _))
    · intro a f
      have htrans : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun g : G => a⁻¹ * g) :=
        contMDiff_const.mul contMDiff_id
      let f' : U := ⟨fun g => f.val (a⁻¹ * g),
        f.property.1.comp htrans.continuous,
        fun g h => by
          change f.val (a⁻¹ * (g * (h : G))) = σ h⁻¹ (f.val (a⁻¹ * g))
          rw [← mul_assoc]
          exact f.property.2 _ h⟩
      refine ⟨f', fun _ => rfl, ?_⟩
      intro b
      obtain ⟨g, rfl⟩ := hp.2.1 b
      change (fwd f' (proj H g)).val = a • (fwd f (a⁻¹ • proj H g)).val
      rw [fwd_mk, ← proj_smul, fwd_mk, move]
      change mk (H := H) g (f.val (a⁻¹ * g)) =
        mk (H := H) (a * (a⁻¹ * g)) (f.val (a⁻¹ * g))
      rw [mul_inv_cancel_left]

end GeoEleven.D03
