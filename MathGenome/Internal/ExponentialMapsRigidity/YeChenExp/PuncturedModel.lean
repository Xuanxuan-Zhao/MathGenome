import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PuncturedModel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import Mathlib.Analysis.Complex.BranchLogRoot

noncomputable section

open Set Function Filter D12Complex
open scoped ContinuousMap Topology

namespace YeChenExp

open Specs.YeChenExp.PuncturedModel (halfPlane_cover_type
  universal_cover_model_type exp_preimage_universal_type punctured_preimage_connected_type
  punctured_inclusion_pi1_type)

local notation "ℍᵣ" => Set.ofPred (fun w : ℂ => 0 < Complex.re w)

private theorem isOpen_rightHalfPlane : IsOpen ℍᵣ :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem simplyConnected_rightHalfPlane : IsSimplyConnected ℍᵣ := by
  have hc : Convex ℝ ℍᵣ := convex_halfSpace_gt Complex.reCLM.isLinear 0
  have := hc.contractibleSpace ⟨1, by change 0 < (1 : ℂ).re; simp⟩
  exact (inferInstance : SimplyConnectedSpace ℍᵣ)

private theorem mem_unitDisk_iff {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  change dist z 0 < 1 ↔ ‖z‖ < 1
  rw [dist_zero_right]

private theorem exp_neg_mem_disk_iff {z : ℂ} :
    Complex.exp (-z) ∈ unitDisk ↔ z ∈ ℍᵣ := by
  rw [mem_unitDisk_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp, Complex.neg_re]
  exact neg_lt_zero

private theorem exp_restrict_cover (U : Set ℂ) (hU : IsOpen U) :
    PlaneHolomorphicCover (Complex.exp ⁻¹' U) (U \ {0}) Complex.exp := by
  have hm : MapsTo Complex.exp (Complex.exp ⁻¹' U) (U \ {0}) :=
    fun z hz => ⟨hz, fun he => Complex.exp_ne_zero z (mem_singleton_iff.mp he)⟩
  have he : Complex.exp ⁻¹' (U \ {0}) = Complex.exp ⁻¹' U := by
    ext z
    simp [Complex.exp_ne_zero]
  have hc := (Complex.isCoveringMapOn_exp.mono
    (show U \ {0} ⊆ ({0} : Set ℂ)ᶜ from fun _ hz => hz.2)).isCoveringMap_restrictPreimage
  have hp : IsCoveringMap (hm.restrict Complex.exp _ _) := by
    exact hc.comp_homeomorph (Homeomorph.setCongr he.symm)
  exact Cover.plane_cover_of_noncritical (hU.sdiff isClosed_singleton)
    ⟨⟨hU.preimage Complex.continuous_exp, fun _ _ => Complex.differentiableAt_exp⟩,
      fun z _ => by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero z⟩ hm
    (fun y => ⟨⟨Complex.log y, by
      change Complex.exp (Complex.log y) ∈ U
      rw [Complex.exp_log (fun he => y.2.2 (mem_singleton_iff.mpr he))]
      exact y.2.1⟩, Subtype.ext (Complex.exp_log (fun he => y.2.2 (mem_singleton_iff.mpr he)))⟩) hp

theorem halfPlane_cover : halfPlane_cover_type := by
  change IsSimplyConnected ℍᵣ ∧
    PlaneHolomorphicCover ℍᵣ (unitDisk \ {0}) (fun z => Complex.exp (-z))
  refine ⟨simplyConnected_rightHalfPlane, ?_⟩
  obtain ⟨_, _, ⟨m, hs, hc⟩, _⟩ := exp_restrict_cover unitDisk Metric.isOpen_ball
  let e : ℍᵣ ≃ₜ (Complex.exp ⁻¹' unitDisk) := {
    toFun z := ⟨-z, exp_neg_mem_disk_iff.mpr z.2⟩
    invFun z := ⟨-z, exp_neg_mem_disk_iff.mp (by rw [neg_neg]; exact z.2)⟩
    left_inv z := Subtype.ext (neg_neg _)
    right_inv z := Subtype.ext (neg_neg _)
    continuous_toFun := continuous_subtype_val.neg.subtype_mk _
    continuous_invFun := continuous_subtype_val.neg.subtype_mk _ }
  exact Cover.plane_cover_of_noncritical (Metric.isOpen_ball.sdiff isClosed_singleton)
    ⟨⟨isOpen_rightHalfPlane, fun _ _ => Complex.differentiableAt_exp.comp _ differentiableAt_id.neg⟩,
      fun z _ => by
        rw [show deriv (fun w : ℂ => Complex.exp (-w)) z = -(Complex.exp (-z)) from
          (Complex.hasDerivAt_exp (-z)).comp z ((hasDerivAt_id z).neg) |>.deriv.trans (by simp)]
        exact neg_ne_zero.mpr (Complex.exp_ne_zero _)⟩
    (fun z hz => m (e ⟨z, hz⟩).2) (hs.comp e.surjective) (hc.comp_homeomorph e)

private theorem centered_disk_coordinate {U : Set ℂ} (ho : IsOpen U) (hs : IsSimplyConnected U)
    (hp : U ≠ univ) (hz : 0 ∈ U) :
    ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk U ψ φ ∧ ψ 0 = 0 ∧ deriv ψ 0 ≠ 0 := by
  have hh := normalized_riemann_pair (isRiemannComponent_of_domain ho hs hp hz)
  rcases hh with ⟨_, hpair, h0, r, hr, hderiv⟩
  rw [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz] at hpair
  exact ⟨_, _, hpair, h0, hderiv ▸ Complex.ofReal_ne_zero.mpr hr.ne'⟩

private theorem holomorphic_continuousOn {U : Set ℂ} {f : ℂ → ℂ}
    (h : HolomorphicOn U f) : ContinuousOn f U :=
  fun z hz => (h.2 z hz).continuousAt.continuousWithinAt

private theorem puncture_coordinate {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (h : BiholomorphicPair unitDisk U ψ φ) (h0 : ψ 0 = 0) :
    BiholomorphicPair (unitDisk \ {0}) (U \ {0}) ψ φ := by
  have hz : (0 : ℂ) ∈ unitDisk := by simp [mem_unitDisk_iff]
  rcases h with ⟨hψ, hφ, mψ, mφ, l, r⟩
  have hφ0 : φ 0 = 0 := by simpa only [h0] using l hz
  refine ⟨⟨hψ.1.sdiff isClosed_singleton, fun z hz => hψ.2 z hz.1⟩,
    ⟨hφ.1.sdiff isClosed_singleton, fun z hz => hφ.2 z hz.1⟩, ?_, ?_,
    l.mono sdiff_subset, r.mono sdiff_subset⟩
  · intro z hz
    refine ⟨mψ hz.1, ?_⟩
    intro he
    apply hz.2
    rw [mem_singleton_iff] at he ⊢
    rw [← l hz.1, he, hφ0]
  · intro z hz
    refine ⟨mφ hz.1, ?_⟩
    intro he
    apply hz.2
    rw [mem_singleton_iff] at he ⊢
    rw [← r hz.1, he, h0]

private def homeomorphOfPair {U V : Set ℂ} {f g : ℂ → ℂ}
    (h : BiholomorphicPair U V f g) : U ≃ₜ V where
  toFun z := ⟨f z, h.2.2.1 z.2⟩
  invFun z := ⟨g z, h.2.2.2.1 z.2⟩
  left_inv z := Subtype.ext (h.2.2.2.2.1 z.2)
  right_inv z := Subtype.ext (h.2.2.2.2.2 z.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp (holomorphic_continuousOn h.1)).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp (holomorphic_continuousOn h.2.1)).subtype_mk _

private theorem noncritical_of_pair {U V : Set ℂ} {f g : ℂ → ℂ}
    (h : BiholomorphicPair U V f g) {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  have he : (g ∘ f) =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (h.1.1.mem_nhds hz) fun _ ht => h.2.2.2.2.1 ht
  have hd := he.deriv_eq
  rw [deriv_comp z (h.2.1.2 _ (h.2.2.1 hz)) (h.1.2 z hz), deriv_id] at hd
  intro hn
  simp [hn] at hd

theorem universal_cover_model : universal_cover_model_type := by
  intro U V F hU hsc hpr h0 hV hF
  obtain ⟨ψ, φ, hp, hψ0, _⟩ := centered_disk_coordinate hU hsc hpr h0
  have hp' := puncture_coordinate hp hψ0
  let q := fun z : ℂ => ψ (Complex.exp (-z))
  have hhalf : PlaneHolomorphicCover ℍᵣ (unitDisk \ {0})
      (fun z => Complex.exp (-z)) := halfPlane_cover.2
  obtain ⟨_, _, ⟨me, he, hc⟩, _⟩ := hhalf
  let E := homeomorphOfPair hp'
  have hq : PlaneHolomorphicCover ℍᵣ (U \ {0}) q := by
    apply Cover.plane_cover_of_noncritical hp'.2.1.1 _ (hp'.2.2.1.comp me)
      (E.surjective.comp he) (hc.homeomorph_comp E)
    refine ⟨⟨isOpen_rightHalfPlane, fun z hz =>
      (hp'.1.2 _ (me hz)).comp z (Complex.differentiableAt_exp.comp z differentiableAt_id.neg)⟩, ?_⟩
    intro z hz
    change deriv (ψ ∘ fun w : ℂ => Complex.exp (-w)) z ≠ 0
    have hdexp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-w)) z :=
      Complex.differentiableAt_exp.comp z differentiableAt_id.neg
    rw [deriv_comp z (hp'.1.2 _ (me hz)) hdexp]
    exact mul_ne_zero (noncritical_of_pair hp' (me hz)) (by
      have hd := ((Complex.hasDerivAt_exp (-z)).comp z ((hasDerivAt_id z).neg)).deriv
      change deriv (Complex.exp ∘ Neg.neg) z ≠ 0
      rw [hd]
      simp [Complex.exp_ne_zero])
  obtain ⟨a, ha⟩ := hV.nonempty
  obtain ⟨mf, _, _⟩ := hF.2.2.1
  obtain ⟨mq, sq, _⟩ := hq.2.2.1
  obtain ⟨b, hb⟩ := sq ⟨F a, mf ha⟩
  obtain ⟨g, k, hg, hk, mg, mk, _, _, lg, rg, eq, _, _⟩ :=
    Cover.pointed_cover_equivalence Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
      hV simplyConnected_rightHalfPlane hF hq ha b.2 (congrArg Subtype.val hb).symm
  refine ⟨ψ, φ, g, k, hp, hψ0,
    ⟨(Cover.plane_holomorphic_iff _ _).mp hg, (Cover.plane_holomorphic_iff _ _).mp hk,
      mg, mk, lg, rg⟩, ?_⟩
  intro z hz
  change φ (F z) = Complex.exp (-g z)
  rw [← eq hz]
  exact hp.2.2.2.2.1 (me (mg hz)).1


private theorem exp_preimage_simplyConnected {U : Set ℂ} (ho : IsOpen U)
    (hs : IsSimplyConnected U) (h0 : 0 ∈ U) : IsSimplyConnected (Complex.exp ⁻¹' U) := by
  by_cases hu : U = univ
  · simpa [hu] using hs
  obtain ⟨ψ, φ, hp, hψ0, hd⟩ := centered_disk_coordinate ho hs hu h0
  have hp' := puncture_coordinate hp hψ0
  have hzero : (0 : ℂ) ∈ unitDisk := by simp [mem_unitDisk_iff]
  have hmul (z : ℂ) : z * dslope ψ 0 z = ψ z := by
    simpa [smul_eq_mul, hψ0] using sub_smul_dslope ψ (a := 0) (b := z)
  have hnz : 0 ∉ dslope ψ 0 '' unitDisk := by
    rintro ⟨z, hz, he⟩
    by_cases h : z = 0
    · subst z
      exact hd (by simpa [dslope_same] using he)
    · have hh := (hp'.2.2.1 (show z ∈ unitDisk \ {0} from ⟨hz, h⟩)).2
      apply hh
      rw [mem_singleton_iff, ← hmul, he, mul_zero]
  have hoD : IsOpen unitDisk := Metric.isOpen_ball
  have hsD : IsSimplyConnected unitDisk :=
    by
      have : ContractibleSpace unitDisk := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, hzero⟩
      exact (inferInstance : SimplyConnectedSpace unitDisk)
  obtain ⟨L, hL, h_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsD hoD
    ((continuousOn_dslope (hoD.mem_nhds hzero)).2 ⟨holomorphic_continuousOn hp.1,
      hp.1.2 _ hzero⟩) hnz
  let g (w : ℂ) := -w + L (Complex.exp (-w))
  let k (z : ℂ) := L (φ (Complex.exp z)) - z
  have m0 : MapsTo (fun w : ℂ => Complex.exp (-w)) ℍᵣ (unitDisk \ {0}) :=
    fun _ hw => ⟨exp_neg_mem_disk_iff.mpr hw, Complex.exp_ne_zero _⟩
  have m1 : MapsTo Complex.exp (Complex.exp ⁻¹' U) (U \ {0}) :=
    fun z hz => ⟨hz, Complex.exp_ne_zero z⟩
  have eg (w) (hw : w ∈ ℍᵣ) :
      Complex.exp (g w) = ψ (Complex.exp (-w)) := by
    change Complex.exp (-w + L (Complex.exp (-w))) = _
    rw [Complex.exp_add, show Complex.exp (L (Complex.exp (-w))) = _ from
      h_exp (m0 hw).1, hmul]
  have ek (z) (hz : z ∈ Complex.exp ⁻¹' U) :
      Complex.exp (-k z) = φ (Complex.exp z) := by
    have hmem := hp'.2.2.2.1 (m1 hz)
    change Complex.exp (-(L (φ (Complex.exp z)) - z)) = _
    rw [neg_sub, Complex.exp_sub, show Complex.exp (L (φ (Complex.exp z))) = _ from h_exp hmem.1]
    apply (div_eq_iff (fun he => hnz ⟨_, hmem.1, he⟩)).2
    rw [hmul]
    exact (hp.2.2.2.2.2 hz).symm
  have mg : MapsTo g ℍᵣ (Complex.exp ⁻¹' U) :=
    fun w hw => show Complex.exp (g w) ∈ U from by rw [eg w hw]; exact hp.2.2.1 (m0 hw).1
  have mk : MapsTo k (Complex.exp ⁻¹' U) ℍᵣ := by
    intro z hz
    exact exp_neg_mem_disk_iff.mp (by rw [ek z hz]; exact (hp'.2.2.2.1 (m1 hz)).1)
  have cg : ContinuousOn g ℍᵣ := continuous_id.neg.continuousOn.add
    (hL.comp (Complex.continuous_exp.comp continuous_neg).continuousOn
      (fun _ hw => (m0 hw).1))
  have ck : ContinuousOn k (Complex.exp ⁻¹' U) := (hL.comp
    ((holomorphic_continuousOn hp.2.1).comp Complex.continuous_exp.continuousOn
      (fun _ hz => hz)) (fun _ hz => hp.2.2.2.1 hz)).sub continuous_id.continuousOn
  let e : ℍᵣ ≃ₜ (Complex.exp ⁻¹' U) := {
    toFun w := ⟨g w, mg w.2⟩
    invFun z := ⟨k z, mk z.2⟩
    left_inv w := Subtype.ext (show k (g w) = w by
      dsimp [k]
      rw [eg w w.2, hp.2.2.2.2.1 (m0 w.2).1]
      dsimp [g]
      abel)
    right_inv z := Subtype.ext (show g (k z) = z by
      dsimp [g]
      rw [ek z z.2]
      dsimp [k]
      abel)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp cg).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp ck).subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp simplyConnected_rightHalfPlane.simplyConnectedSpace

theorem exp_preimage_universal : exp_preimage_universal_type := by
  intro U ho hs hz
  exact ⟨exp_preimage_simplyConnected ho hs hz, exp_restrict_cover U ho⟩

theorem punctured_preimage_connected : punctured_preimage_connected_type := by
  intro U D V F hU hsU _ hD hsD h0D hDU hsV hF
  have h0U := hDU h0D
  obtain ⟨hsE, hE⟩ := exp_preimage_universal hU hsU h0U
  obtain ⟨a, ha⟩ := hsV.nonempty
  obtain ⟨mF, _, _⟩ := hF.2.2.1
  obtain ⟨_, sE, _⟩ := hE.2.2.1
  obtain ⟨b, hb⟩ := sE ⟨F a, mF ha⟩
  obtain ⟨g, k, _, hk, mg, mk, _, _, lg, _, eg, ek, _⟩ :=
    Cover.pointed_cover_equivalence Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
      hsV hsE hF hE ha b.2 (congrArg Subtype.val hb).symm
  have himage : k '' (Complex.exp ⁻¹' D) = V ∩ F ⁻¹' (D \ {0}) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwU : w ∈ Complex.exp ⁻¹' U := hDU hw
      refine ⟨mk hwU, ?_⟩
      change F (k w) ∈ D \ {0}
      rw [show F (k w) = Complex.exp w from ek hwU]
      exact ⟨hw, Complex.exp_ne_zero w⟩
    · rintro ⟨hz, hzD⟩
      have h : Complex.exp (g z) = F z := eg hz
      exact ⟨g z, show Complex.exp (g z) ∈ D by rw [h]; exact hzD.1, lg hz⟩
  rw [← himage]
  exact (exp_preimage_simplyConnected hD hsD h0D).isPathConnected.isConnected.image k
    (hk.2.1.mono (preimage_mono hDU))


set_option backward.isDefEq.respectTransparency.types false in
/-- For a simply connected covering space, the endpoint identifies loop classes
with the fiber over their basepoint. -/
private theorem monodromy_endpoint_bijective {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [SimplyConnectedSpace E]
    {p : E → B} (hp : IsCoveringMap p) {b : B} (e : p ⁻¹' {b}) :
    Bijective (fun γ : Path.Homotopic.Quotient b b => hp.monodromy γ e) := by
  constructor
  · intro γ δ h
    change hp.monodromy γ e = hp.monodromy δ e at h
    have he := congrArg Subtype.val h
    let Lγ := hp.liftPathQuotient γ e
    let Lδ := hp.liftPathQuotient δ e
    have hL : Lδ.cast rfl he = Lγ := Subsingleton.elim _ _
    have hm := congrArg (fun t => t.map (⟨p, hp.continuous⟩ : C(E, B))) hL
    change ((hp.liftPathQuotient δ e).cast rfl he).map _ =
      (hp.liftPathQuotient γ e).map _ at hm
    rw [Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient, hp.map_liftPathQuotient,
      Path.Homotopic.Quotient.cast_cast] at hm
    have hh := congrArg (fun t => t.cast e.2.symm (hp.monodromy γ e).2.symm) hm
    simpa only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] using hh.symm
  · intro y
    let P := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e.val y.val)
    let γ := (P.map (⟨p, hp.continuous⟩ : C(E, B))).cast e.2.symm y.2.symm
    refine ⟨γ, hp.monodromy_eq_of_map_eq P ?_⟩
    dsimp only [γ]
    rw [Path.Homotopic.Quotient.cast_cast]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem monodromy_natural {E B E' B' : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B']
    {p : E → B} {p' : E' → B'} (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    (i : C(B, B')) (j : C(E, E')) (comm : ∀ e, p' (j e) = i (p e))
    {b : B} (e : p ⁻¹' {b}) (γ : Path.Homotopic.Quotient b b) :
    (hp'.monodromy (γ.map i) ⟨j e, (comm e).trans (congrArg i e.2)⟩ : E') =
      j (hp.monodromy γ e) := by
  obtain ⟨γ⟩ := γ
  change (hp'.monodromy ((Path.Homotopic.Quotient.mk γ).map i)
    ⟨j e, (comm e).trans (congrArg i e.2)⟩ : E') =
      j (hp.monodromy (Path.Homotopic.Quotient.mk γ) e)
  rw [← Path.Homotopic.Quotient.mk_map]
  let he : γ 0 = p e := γ.source.trans e.2.symm
  let Γ := hp.liftPath γ e he
  have hΓ := hp.liftPath_lifts γ e he
  have hΓ₀ := hp.liftPath_zero γ e he
  have hproj : p' ∘ j.comp Γ = γ.map i.continuous := by
    funext t
    exact (comm (Γ t)).trans (congrArg i (congr_fun hΓ t))
  rw [hp'.monodromy_eq_apply_one hproj (show (j.comp Γ) 0 = j e from congrArg j hΓ₀)]
  exact congrArg j (hp.coe_monodromy_mk γ e).symm

theorem punctured_inclusion_pi1 : punctured_inclusion_pi1_type := by
  intro U D hU hsU hD hsD h0D hDU a
  let i : C(↥(D \ ({0} : Set ℂ)), ↥(U \ ({0} : Set ℂ))) :=
    ⟨Set.inclusion (sdiff_subset_sdiff_left hDU), continuous_inclusion _⟩
  let j : C(↥(Complex.exp ⁻¹' D), ↥(Complex.exp ⁻¹' U)) :=
    ⟨Set.inclusion (preimage_mono hDU), continuous_inclusion _⟩
  obtain ⟨hscD, hcovD⟩ := exp_preimage_universal hD hsD h0D
  obtain ⟨hscU, hcovU⟩ := exp_preimage_universal hU hsU (hDU h0D)
  let := hscD.simplyConnectedSpace
  let := hscU.simplyConnectedSpace
  obtain ⟨mD, sD, cD⟩ := hcovD.2.2.1
  obtain ⟨mU, _, cU⟩ := hcovU.2.2.1
  let pD := mD.restrict Complex.exp _ _
  let pU := mU.restrict Complex.exp _ _
  have comm (z) : pU (j z) = i (pD z) := rfl
  obtain ⟨z, hz⟩ := sD a
  let e : pD ⁻¹' {a} := ⟨z, hz⟩
  let e' : pU ⁻¹' {i a} := ⟨j z, (comm z).trans (congrArg i hz)⟩
  have hn (γ : Path.Homotopic.Quotient a a) :
      (cU.monodromy (γ.map i) e' : ↥(Complex.exp ⁻¹' U)) = j (cD.monodromy γ e) :=
    monodromy_natural cD cU i j comm e γ
  change Bijective (FundamentalGroup.map i a)
  have hbijD := monodromy_endpoint_bijective cD e
  have hbijU := monodromy_endpoint_bijective cU e'
  constructor
  · intro γ δ he
    have he' : γ.toPath.map i = δ.toPath.map i := congrArg FundamentalGroup.toPath he
    apply CategoryTheory.End.ext
    apply hbijD.1
    apply Subtype.ext
    apply (Set.inclusion_injective (preimage_mono hDU))
    change j (cD.monodromy γ.toPath e) = j (cD.monodromy δ.toPath e)
    rw [← hn, ← hn, he']
  · intro γ
    let y := cU.monodromy γ.toPath e'
    have hy : Complex.exp (y.val : ℂ) = a.val := congrArg Subtype.val y.2
    let w : ↥(Complex.exp ⁻¹' D) := ⟨y.val, by
      change Complex.exp (y.val : ℂ) ∈ D
      rw [hy]
      exact a.2.1⟩
    let w' : pD ⁻¹' {a} := ⟨w, Subtype.ext hy⟩
    obtain ⟨δ, hd⟩ := hbijD.2 w'
    refine ⟨FundamentalGroup.fromPath δ, CategoryTheory.End.ext ?_⟩
    change δ.map i = γ.toPath
    apply hbijU.1
    apply Subtype.ext
    change (cU.monodromy (δ.map i) e' : ↥(Complex.exp ⁻¹' U)) = y
    change cD.monodromy δ e = w' at hd
    rw [hn, hd]
    rfl

end YeChenExp
