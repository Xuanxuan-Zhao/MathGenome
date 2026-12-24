import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LoopSeparation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Jordan
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RegionalBoundaryCycles

noncomputable section

open Set Function unitInterval
open scoped ContinuousMap

namespace YeChenII

open LoopSeparationSpec

private def closedPath {X : Type*} [TopologicalSpace X] (α : C(I, X))
    (hα : α 0 = α 1) : Path (α 0) (α 0) :=
  ⟨α, rfl, hα.symm⟩

private theorem nonnull_of_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {α : C(I, X)} {β : C(I, Y)} {f : C(Y, X)}
    (h : ∀ t, f (β t) = α t) (hα : α 0 = α 1) (hβ : β 0 = β 1)
    (hn : ¬ (closedPath α hα).Homotopic (Path.refl _)) :
    ¬ (closedPath β hβ).Homotopic (Path.refl _) := by
  rintro ⟨H⟩
  apply hn
  have h₀ := (h 0).symm
  have hm : ((closedPath β hβ).map f.continuous).cast h₀ h₀ = closedPath α hα :=
    Path.ext (funext h)
  have hr : ((Path.refl (β 0)).map f.continuous).cast h₀ h₀ = Path.refl (α 0) :=
    Path.ext (funext fun _ => h 0)
  have hH : (((closedPath β hβ).map f.continuous).cast h₀ h₀).Homotopic
      (((Path.refl (β 0)).map f.continuous).cast h₀ h₀) :=
    ⟨(H.map f).pathCast h₀ h₀⟩
  simpa only [hm, hr] using hH

private theorem coincidencePairs_subset {X Y : Type*} {α : I → X} {β : I → Y}
    {p : Y → X} (h : ∀ t, p (β t) = α t) :
    coincidencePairs β ⊆ coincidencePairs α := by
  rintro ⟨s, t⟩ ⟨hst, heq⟩
  exact ⟨hst, (h s).symm.trans ((congrArg p heq).trans (h t))⟩

private theorem coincidencePairs_ssubset {X Y : Type*} {α : I → X} {β : I → Y}
    {p : Y → X} (h : ∀ t, p (β t) = α t)
    {s t : I} (hst : s < t) (hα : α s = α t) (hβ : β s ≠ β t) :
    coincidencePairs β ⊂ coincidencePairs α := by
  apply ssubset_of_subset_of_ne (coincidencePairs_subset h)
  intro heq
  exact hβ (show (s, t) ∈ coincidencePairs β from heq ▸ ⟨hst, hα⟩).2

/-- Once one step separates a coincidence of each remaining closed lift,
the strict decrease of their finite cardinalities gives a finite tower. -/
private theorem liftTower_of_reducing_steps
    (admissible : ∀ U : Set DiskSpec.S, C(I, U) → Prop)
    (reduce : ∀ (U : Set DiskSpec.S) (α : C(I, U)) (hα : α 0 = α 1),
      admissible U α → (coincidencePairs α).Finite →
      ¬ (closedPath α hα).Homotopic (Path.refl _) →
      ∃ (V : Set DiskSpec.S) (β : C(I, V)), CoverStep U α V β ∧ admissible V β ∧
        coincidencePairs β ⊂ coincidencePairs α)
    {U : Set DiskSpec.S} {α : C(I, U)} (ha : admissible U α)
    (hfin : (coincidencePairs α).Finite)
    (hn : ∀ hα : α 0 = α 1, ¬ (closedPath α hα).Homotopic (Path.refl _)) :
    ∃ (V : Set DiskSpec.S) (β : C(I, V)), LiftTower U α V β ∧ β 0 ≠ β 1 := by
  classical
  generalize hncard : (coincidencePairs α).ncard = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hα : α 0 = α 1
    · obtain ⟨V, β, hstep, hb, hlt⟩ := reduce U α hα ha hfin (hn hα)
      have hc := hstep
      obtain ⟨_, _, p, hp, hlift⟩ := hc
      obtain ⟨hm, _, hcover⟩ := hp.2.2.1
      let q : C(V, U) := ⟨fun x => ⟨p x, hm x.property⟩, hcover.continuous⟩
      have hq (t : I) : q (β t) = α t := Subtype.ext (hlift t)
      have hlower : (coincidencePairs β).ncard < n :=
        hncard ▸ Set.ncard_lt_ncard hlt hfin
      obtain ⟨W, γ, htail, hopen⟩ := ih _ hlower hb (hfin.subset hlt.le)
        (fun hβ => nonnull_of_lift hq hα hβ (hn hα)) rfl
      exact ⟨W, γ, .step hstep htail, hopen⟩
    · exact ⟨U, α, .refl U α, hα⟩

/-- A square root along a loop of winding number one up to sign has distinct
endpoints. A hypothetical closed square root would double an integer index. -/
private theorem square_root_endpoints_ne (δ : WindingSpec.Loop ℂ)
    (hδ : WindingSpec.Avoids δ 0)
    (hwind : WindingSpec.windingNumber δ 0 hδ = 1 ∨
      WindingSpec.windingNumber δ 0 hδ = -1)
    (β : C(I, ℂ)) (hβ : ∀ t, β t ^ 2 = δ.val t) :
    β 0 ≠ β 1 := by
  intro hclosed
  let γ : WindingSpec.Loop ℂ := ⟨β, hclosed.symm⟩
  have hg : WindingSpec.Avoids γ 0 := by
    intro t ht
    exact hδ t (by rw [← hβ t, show β t = 0 from ht, zero_pow (by decide)])
  have heq : WindingSpec.powLoop γ 2 = δ :=
    Subtype.ext (ContinuousMap.ext hβ)
  have hw : WindingSpec.windingNumber δ 0 hδ = 2 * WindingSpec.windingNumber γ 0 hg := by
    subst δ
    exact windingNumber_pow γ 2 hg hδ
  rcases hwind with h | h <;> rw [h] at hw <;> omega


private def squarePreimage (T : Set ℂ) : Set ℂ := (fun z : ℂ => z ^ 2) ⁻¹' T

private def squareProjection (T : Set ℂ) : squarePreimage T → T :=
  fun x => ⟨x.val ^ 2, x.property⟩

private theorem squareProjection_cover (T : Set ℂ) (hT : 0 ∉ T) :
    LiftSpec.SurjectiveCover (squareProjection T) := by
  refine ⟨?_, ?_⟩
  · intro w
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w.val zero_lt_two
    exact ⟨⟨z, by change z ^ 2 ∈ T; rw [hz]; exact w.property⟩, Subtype.ext hz⟩
  · have hc := isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)
    have hsub : T ⊆ ({0} : Set ℂ)ᶜ := by
      intro z hz hz0
      have h : z = 0 := Set.mem_singleton_iff.mp hz0
      exact hT (h ▸ hz)
    exact (hc.mono hsub).isCoveringMap_restrictPreimage

private theorem squarePreimage_isPathConnected {T : Set ℂ} (hT : 0 ∉ T)
    (hconn : IsPathConnected T)
    (δ : WindingSpec.Loop ℂ) (hδ : WindingSpec.Avoids δ 0)
    (hδT : ∀ t, δ.val t ∈ T)
    (hwind : WindingSpec.windingNumber δ 0 hδ = 1 ∨
      WindingSpec.windingNumber δ 0 hδ = -1) :
    IsPathConnected (squarePreimage T) := by
  have hc := squareProjection_cover T hT
  let δT : C(I, T) := ⟨fun t => ⟨δ.val t, hδT t⟩, δ.val.continuous.subtype_mk _⟩
  obtain ⟨b, hb⟩ := hc.1 (δT 0)
  let β := hc.2.liftPath δT b hb.symm
  have hβ₀ : β 0 = b := hc.2.liftPath_zero _ _ _
  have hproj (t : I) : squareProjection T (β t) = δT t :=
    congrFun (hc.2.liftPath_lifts δT b hb.symm) t
  have hsq (t : I) : (β t).val ^ 2 = δ.val t := congrArg Subtype.val (hproj t)
  have hab : b ≠ β 1 := by
    intro h
    apply square_root_endpoints_ne δ hδ hwind
      ⟨fun t => (β t).val, continuous_subtype_val.comp β.continuous⟩ hsq
    exact congrArg Subtype.val (hβ₀.trans h)
  let tip := β 1
  have htip : squareProjection T tip = squareProjection T b :=
    (hproj 1).trans ((Subtype.ext δ.property).trans hb.symm)
  have htwo (w : squarePreimage T) (hw : squareProjection T w = squareProjection T b) :
      w = b ∨ w = tip := by
    have hw' := sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg Subtype.val hw)
    have ht' := sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg Subtype.val htip)
    rcases hw' with hw' | hw'
    · exact Or.inl (Subtype.ext hw')
    · rcases ht' with ht' | ht'
      · exact False.elim (hab (Subtype.ext ht'.symm))
      · exact Or.inr (Subtype.ext (hw'.trans ht'.symm))
  have hjoin : Joined b tip := ⟨⟨β, hβ₀, rfl⟩⟩
  refine ⟨b, b.property, ?_⟩
  intro w hw
  let x : squarePreimage T := ⟨w, hw⟩
  have hp : Joined (squareProjection T x) (squareProjection T b) :=
    (joinedIn_iff_joined _ _).mp (hconn.joinedIn _ (squareProjection T x).property _
      (squareProjection T b).property)
  let γ := hp.somePath
  let η := hc.2.liftPath γ.toContinuousMap x γ.source
  have hη₀ : η 0 = x := hc.2.liftPath_zero _ _ _
  have hη₁ : squareProjection T (η 1) = squareProjection T b :=
    (congrFun (hc.2.liftPath_lifts γ.toContinuousMap x γ.source) 1).trans γ.target
  have hpath : Joined x (η 1) := ⟨⟨η, hη₀, rfl⟩⟩
  apply (joinedIn_iff_joined b.property hw).mpr
  rcases htwo (η 1) hη₁ with h | h
  · exact (h ▸ hpath).symm
  · exact hjoin.trans (h ▸ hpath).symm


private def closedSubpath {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t) : Path (α s) (α s) :=
  (α.subpath s t).cast rfl h

/-- A shortest non-null return exists as soon as the based path is non-null
and has finitely many coincidences. All its proper closed subintervals
are null in the original domain. -/
private theorem shortest_nonnull_return {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) (hfin : (coincidencePairs α).Finite)
    (hn : ¬ α.Homotopic (Path.refl x)) :
    ∃ (s t : I) (_hst : s < t) (h : α s = α t),
      ¬ (closedSubpath α h).Homotopic (Path.refl _) ∧
      ∀ a b : I, s ≤ a → b ≤ t → a < b → (s < a ∨ b < t) →
        ∀ hab : α a = α b, (closedSubpath α hab).Homotopic (Path.refl _) := by
  let returns : Set (I × I) := {st | st.1 < st.2 ∧
    ∃ h : α st.1 = α st.2, ¬ (closedSubpath α h).Homotopic (Path.refl _)}
  have hreturns : returns ⊆ coincidencePairs α := fun _ h => ⟨h.1, h.2.choose⟩
  have h01 : (0, 1) ∈ returns := by
    refine ⟨by norm_num, α.source.trans α.target.symm, ?_⟩
    intro h
    apply hn
    have h' := h.pathCast α.source.symm α.source.symm
    have hα : (closedSubpath α (α.source.trans α.target.symm)).cast
        α.source.symm α.source.symm = α := by
      ext u
      change α.subpath 0 1 u = α u
      rw [Path.subpath_zero_one]
      rfl
    have hr : (Path.refl (α 0)).cast α.source.symm α.source.symm = Path.refl x :=
      Path.ext (funext fun _ => α.source)
    simpa only [hα, hr] using h'
  obtain ⟨⟨s, t⟩, ⟨hst, h, hnon⟩, hmin⟩ :=
    returns.exists_min_image (fun st => (st.2 : ℝ) - (st.1 : ℝ))
      (hfin.subset hreturns) ⟨_, h01⟩
  refine ⟨s, t, hst, h, hnon, ?_⟩
  intro a b ha hb hab hstrict heq
  by_contra hbad
  have hle := hmin (a, b) ⟨hab, heq, hbad⟩
  change (t : ℝ) - s ≤ (b : ℝ) - a at hle
  change (s : ℝ) ≤ a at ha
  change (b : ℝ) ≤ t at hb
  rcases hstrict with hlt | hlt
  · change (s : ℝ) < a at hlt
    linarith
  · change (b : ℝ) < t at hlt
    linarith


open DiskSpec D12Complex in
private def sphericalSquare (p : DiskSpec.S) : DiskSpec.S :=
  DiskSpec.sphereFinite (finiteCoordinate p ^ 2)

open Topology in
private theorem finite_isOpenEmbedding :
    IsOpenEmbedding DiskSpec.sphereFinite :=
  OnePoint.isOpenEmbedding_coe

open Topology in
private theorem chart_square_cover
    (U : Set DiskSpec.S) (e : DiskSpec.S ≃ₜ DiskSpec.S)
    (hzero : e (DiskSpec.sphereFinite 0) ∉ U) (hinf : e DiskSpec.sphereInfty ∉ U) :
    CoverdefsSpec.IsSurjectiveCoveringOn
      (DiskSpec.sphereFinite '' squarePreimage ((e ∘ DiskSpec.sphereFinite) ⁻¹' U))
      U (e ∘ sphericalSquare) := by
  let f : ℂ → DiskSpec.S := e ∘ DiskSpec.sphereFinite
  let T := f ⁻¹' U
  let W := DiskSpec.sphereFinite '' squarePreimage T
  change CoverdefsSpec.IsSurjectiveCoveringOn W U (e ∘ sphericalSquare)
  have hf : IsEmbedding f := e.isEmbedding.comp finite_isOpenEmbedding.isEmbedding
  have hrange : U ⊆ range f := by
    intro p hp
    have hp' : e.symm p ≠ DiskSpec.sphereInfty := by
      intro h
      have heq := congrArg e h
      rw [e.apply_symm_apply] at heq
      exact hinf (heq ▸ hp)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hp'
    exact ⟨z, by change e (DiskSpec.sphereFinite z) = p
                 rw [show DiskSpec.sphereFinite z = e.symm p from hz, e.apply_symm_apply]⟩
  let b : T ≃ₜ U := hf.homeomorphOfSubsetRange hrange
  let a : squarePreimage T ≃ₜ W := finite_isOpenEmbedding.isEmbedding.homeomorphImage _
  have hc := squareProjection_cover T hzero
  let q : W → U := b ∘ squareProjection T ∘ a.symm
  have hq : ∀ x : W, (q x).val = (e ∘ sphericalSquare) x.val := by
    intro x
    have hx : DiskSpec.sphereFinite (a.symm x).val = x.val :=
      congrArg Subtype.val (a.apply_symm_apply x)
    rw [← hx]
    change e (DiskSpec.sphereFinite ((a.symm x).val ^ 2)) =
      e (DiskSpec.sphereFinite (D12Complex.finiteCoordinate
        (DiskSpec.sphereFinite (a.symm x).val) ^ 2))
    rfl
  refine ⟨fun x hx => hq ⟨x, hx⟩ ▸ (q ⟨x, hx⟩).property, ?_⟩
  have hqq : (fun x : W => (⟨(e ∘ sphericalSquare) x.val, (hq x) ▸ (q x).property⟩ : U)) =
      q := funext fun x => Subtype.ext (hq x).symm
  rw [hqq]
  exact ⟨b.surjective.comp (hc.1.comp a.symm.surjective),
    (hc.2.comp_homeomorph a.symm).homeomorph_comp b⟩


section HolomorphicSquare

open D12Complex.Mobius GermSpec Germs Topology

private theorem sphericalSquare_holomorphic {W : Set DiskSpec.S} (hW : IsOpen W)
    (hfinite : W ⊆ D12Complex.finiteChart.source) :
    Holomorphic (M := .sphere) (N := .sphere) W sphericalSquare := by
  refine ⟨hW, fun x hx => ?_⟩
  have hcont := (D12Complex.continuousOn_finiteCoordinate x (hfinite hx)).continuousAt
    (D12Complex.finiteChart_homeomorph.1.mem_nhds (hfinite hx))
  refine ⟨D12Complex.continuous_sphereFinite.continuousAt.comp (hcont.pow 2),
    .finite, .finite, hfinite hx, OnePoint.coe_ne_infty _, univ, trivial, isOpen_univ, ?_⟩
  intro z _
  exact ((differentiableAt_id (x := z)).pow 2)

private theorem sphericalSquare_degree (W : Set DiskSpec.S)
    (hW : Holomorphic (M := .sphere) (N := .sphere) W sphericalSquare)
    {z : ℂ} (hz : z ≠ 0) (hzW : DiskSpec.sphereFinite z ∈ W) :
    degree (M := .sphere) (N := .sphere) sphericalSquare (DiskSpec.sphereFinite z) = 1 := by
  rw [← degree_in_charts (M := .sphere) (N := .sphere) .finite .finite hW hzW
    (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)]
  change analyticOrderNatAt (fun w : ℂ => w ^ 2 - z ^ 2) z = 1
  have ha : AnalyticAt ℂ (fun w : ℂ => w ^ 2) z := analyticAt_id.pow 2
  have hd : deriv (fun w : ℂ => w ^ 2) z ≠ 0 := by
    rw [deriv_pow_field 2]
    norm_num [hz]
  unfold analyticOrderNatAt
  rw [ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd]
  rfl

private theorem chart_square_holomorphic_cover
    (U : Set DiskSpec.S) (hU : IsOpen U) (e : DiskSpec.S ≃ₜ DiskSpec.S)
    (E : Coefficients) (hE : Regular E) (he : (e : DiskSpec.S → DiskSpec.S) = mobiusMap E)
    (hzero : e (DiskSpec.sphereFinite 0) ∉ U) (hinf : e DiskSpec.sphereInfty ∉ U) :
    CoverdefsSpec.IsUnbranchedHolomorphicCover
      (DiskSpec.sphereFinite '' squarePreimage ((e ∘ DiskSpec.sphereFinite) ⁻¹' U))
      U (e ∘ sphericalSquare) := by
  let T := (e ∘ DiskSpec.sphereFinite) ⁻¹' U
  let W := DiskSpec.sphereFinite '' squarePreimage T
  have hT : IsOpen T := hU.preimage (e.continuous.comp finite_isOpenEmbedding.continuous)
  have hW : IsOpen W := finite_isOpenEmbedding.isOpenMap _ (hT.preimage (continuous_id.pow 2))
  have hfinite : W ⊆ D12Complex.finiteChart.source := by
    rintro _ ⟨z, _, rfl⟩
    exact OnePoint.coe_ne_infty z
  have hsq := sphericalSquare_holomorphic hW hfinite
  have heh : Holomorphic (M := .sphere) (N := .sphere) univ e := by
    rw [he]
    exact mobiusMap_holomorphic E hE
  have hi : (e.symm : DiskSpec.S → DiskSpec.S) = mobiusMap (inverseCoefficients E) := by
    funext p
    have h := (mobiusMap_inverse E hE).1 (e.symm p)
    rw [← congrFun he, e.apply_symm_apply] at h
    exact h.symm
  have hih : Holomorphic (M := .sphere) (N := .sphere) univ e.symm := by
    rw [hi]
    exact mobiusMap_holomorphic _ (regular_inverseCoefficients E hE)
  have hcover := chart_square_cover U e hzero hinf
  refine ⟨holomorphic_comp hsq heh (mapsTo_univ _ _), hU, hcover, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hzero (by simpa [squarePreimage, T] using hz)
  have hdeg := sphericalSquare_degree W hsq hz0 (show DiskSpec.sphereFinite z ∈ W from ⟨z, hz, rfl⟩)
  obtain ⟨A, B, g, ha, hb, haW, hha, hhb, hmap, hback, hleft, hright⟩ :=
    local_inverse hsq ⟨z, hz, rfl⟩ hdeg
  let Z := e.symm ⁻¹' B
  refine ⟨A, Z, g ∘ e.symm, hha.1, hhb.1.preimage e.symm.continuous,
    ha, ?_, haW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e.symm (e _) ∈ B
    simpa only [e.symm_apply_apply] using hb
  · intro y hy
    have hy' : e.symm y ∈ B := hy
    obtain ⟨hWU, _⟩ := hcover
    have h := hWU (haW (hback hy'))
    change e (sphericalSquare (g (e.symm y))) ∈ U at h
    rw [hright hy', e.apply_symm_apply] at h
    exact h
  · intro y hy
    change e.symm (e (sphericalSquare y)) ∈ B
    simpa only [e.symm_apply_apply] using hmap hy
  · intro y hy
    exact hback hy
  · intro y hy
    change g (e.symm (e (sphericalSquare y))) = y
    simpa only [e.symm_apply_apply] using hleft hy
  · intro y hy
    change e (sphericalSquare (g (e.symm y))) = y
    exact (congrArg e (hright (show e.symm y ∈ B from hy))).trans (e.apply_symm_apply y)
  · have hiZ : Holomorphic (M := .sphere) (N := .sphere) Z e.symm :=
      ⟨hhb.1.preimage e.symm.continuous, fun x _ => hih.2 x trivial⟩
    exact holomorphic_comp hiZ hhb (fun _ hx => hx)

end HolomorphicSquare


open DiskSpec D12Complex.Mobius Topology in
private theorem cover_step_of_odd_return {U : Set S} (hU : IsOpen U)
    (hconn : IsConnected U) (homit : OmitsThree U) (α : C(I, U))
    {s t : I} (hst : s < t) (hreturn : α s = α t)
    (e : S ≃ₜ S) (E : Coefficients) (hE : Regular E) (he : (e : S → S) = mobiusMap E)
    (hzero : e (sphereFinite 0) ∉ U) (hinf : e sphereInfty ∉ U)
    (δ : WindingSpec.Loop ℂ) (hδ : WindingSpec.Avoids δ 0)
    (hδeq : ∀ r : I, e (sphereFinite (δ.val r)) = (α (Icc.convexComb s t r)).val)
    (hwind : WindingSpec.windingNumber δ 0 hδ = 1 ∨
      WindingSpec.windingNumber δ 0 hδ = -1) :
    ∃ (V : Set S) (β : C(I, V)), CoverStep U α V β ∧ sphereInfty ∉ V ∧
      coincidencePairs β ⊂ coincidencePairs α := by
  let f : ℂ → S := e ∘ sphereFinite
  let T := f ⁻¹' U
  let V := sphereFinite '' squarePreimage T
  let p := e ∘ sphericalSquare
  have hT : IsOpen T := hU.preimage (e.continuous.comp finite_isOpenEmbedding.continuous)
  have hTeq : e '' (sphereFinite '' T) = U := by
    apply Subset.antisymm
    · rintro x ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact hz
    · intro x hx
      have hfinite : e.symm x ≠ sphereInfty := by
        intro h
        have hh := congrArg e h
        rw [e.apply_symm_apply] at hh
        exact hinf (hh ▸ hx)
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfinite
      change sphereFinite z = e.symm x at hz
      refine ⟨e.symm x, ⟨z, ?_, hz⟩, e.apply_symm_apply x⟩
      change e (sphereFinite z) ∈ U
      rwa [hz, e.apply_symm_apply]
  have hTconn : IsConnected T := by
    have h : (e ∘ sphereFinite) '' T = U := by
      rw [image_comp]
      exact hTeq
    let j : T ≃ₜ U := ((e.isEmbedding.comp finite_isOpenEmbedding.isEmbedding).homeomorphImage T).trans
      (Homeomorph.setCongr h)
    exact isConnected_iff_connectedSpace.mpr (j.connectedSpace_iff.mpr (Subtype.connectedSpace hconn))
  have hδT (r : I) : δ.val r ∈ T := by
    change e (sphereFinite (δ.val r)) ∈ U
    rw [hδeq]
    exact (α _).property
  have hVconn : IsConnected V :=
    ((squarePreimage_isPathConnected hzero (hT.isConnected_iff_isPathConnected.mp hTconn)
      δ hδ hδT hwind).image finite_isOpenEmbedding.continuous).isConnected
  have hVomit : OmitsThree V := by
    have hne : e (sphereFinite 0) ≠ e sphereInfty :=
      fun h => OnePoint.coe_ne_infty _ (e.injective h)
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := homit
    have hd : ∃ d ∉ U, d ≠ e (sphereFinite 0) ∧ d ≠ e sphereInfty := by
      by_contra h
      push Not at h
      have h' (z : S) (hz : z ∉ U) : z = e (sphereFinite 0) ∨ z = e sphereInfty :=
        or_iff_not_imp_left.mpr (h z hz)
      clear h
      rcases h' a ha with h₁ | h₁
      · rcases h' b hb with h₂ | h₂
        · exact hab (h₁.trans h₂.symm)
        · rcases h' c hc with h₃ | h₃
          · exact hac (h₁.trans h₃.symm)
          · exact hbc (h₂.trans h₃.symm)
      · rcases h' b hb with h₂ | h₂
        · rcases h' c hc with h₃ | h₃
          · exact hbc (h₂.trans h₃.symm)
          · exact hac (h₁.trans h₃.symm)
        · exact hab (h₁.trans h₂.symm)
    obtain ⟨d, hdU, hd0, hdi⟩ := hd
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp
      (show e.symm d ≠ sphereInfty by
        intro h
        exact hdi ((e.apply_symm_apply d).symm.trans (congrArg e h)))
    change sphereFinite z = e.symm d at hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hd0
      rw [← e.apply_symm_apply d, ← hz, ← hw]
      simp
    refine ⟨sphereInfty, ?_, sphereFinite 0, ?_, sphereFinite w, ?_,
      (OnePoint.coe_ne_infty _).symm, (OnePoint.coe_ne_infty _).symm,
      fun h => hw0 (finite_isOpenEmbedding.injective h.symm)⟩
    · rintro ⟨v, _, hv⟩
      exact OnePoint.coe_ne_infty v hv
    · rintro ⟨v, hv, hv0⟩
      have hv' := finite_isOpenEmbedding.injective hv0
      subst v
      exact hzero (by simpa [squarePreimage, T, f] using hv)
    · rintro ⟨v, hv, hvw⟩
      have hv' := finite_isOpenEmbedding.injective hvw
      subst v
      change e (sphereFinite (w ^ 2)) ∈ U at hv
      rw [hw, hz, e.apply_symm_apply] at hv
      exact hdU hv
  have hcover : CoverdefsSpec.IsUnbranchedHolomorphicCover V U p :=
    chart_square_holomorphic_cover U hU e E hE he hzero hinf
  obtain ⟨hmap, hsurj, htop⟩ := hcover.2.2.1
  let q : V → U := fun x => ⟨p x, hmap x.property⟩
  obtain ⟨a, ha⟩ := hsurj (α 0)
  let β := htop.liftPath α a ha.symm
  have hq (r : I) : q (β r) = α r :=
    congrFun (htop.liftPath_lifts α a ha.symm) r
  have hβ (r : I) : p (β r).val = (α r).val := congrArg Subtype.val (hq r)
  let j : squarePreimage T ≃ₜ V := finite_isOpenEmbedding.isEmbedding.homeomorphImage _
  let θ : C(I, ℂ) :=
    ⟨fun r => (j.symm (β (Icc.convexComb s t r))).val,
      continuous_subtype_val.comp (j.symm.continuous.comp
        (β.continuous.comp (Icc.continuous_convexComb s t)))⟩
  have hsq (r : I) : θ r ^ 2 = δ.val r := by
    have h := (hβ (Icc.convexComb s t r)).trans (hδeq r).symm
    have hj : sphereFinite (θ r) = (β (Icc.convexComb s t r)).val :=
      congrArg Subtype.val (j.apply_symm_apply _)
    rw [← hj] at h
    exact finite_isOpenEmbedding.injective (e.injective h)
  have hsep : β s ≠ β t := by
    intro h
    apply square_root_endpoints_ne δ hδ hwind θ hsq
    change (j.symm (β (Icc.convexComb s t 0))).val =
      (j.symm (β (Icc.convexComb s t 1))).val
    rw [Icc.convexComb_zero, Icc.convexComb_one, h]
  refine ⟨V, β, ⟨hVconn, hVomit, p, hcover, hβ⟩, ?_,
    coincidencePairs_ssubset hq hst hreturn hsep⟩
  rintro ⟨w, _, hw⟩
  exact OnePoint.coe_ne_infty w hw


open DiskSpec D12Complex.Mobius Germs GermSpec in
private def mobiusHomeomorph (M : Coefficients) (hM : Regular M) : S ≃ₜ S where
  toFun := mobiusMap M
  invFun := mobiusMap (inverseCoefficients M)
  left_inv := (mobiusMap_inverse M hM).1
  right_inv := (mobiusMap_inverse M hM).2
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    (mobiusMap_holomorphic M hM).2 x trivial |>.1
  continuous_invFun := continuous_iff_continuousAt.mpr fun x =>
    (mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)).2 x trivial |>.1

open P202Specs.PlanarRegionTopology
open DiskSpec D12Complex.Mobius in
private def domainCirclePath {U : Set S} (γ : C(ParameterCircle, U)) : Path (γ 0) (γ 0) where
  toFun t := γ ((t : ℝ) : ParameterCircle)
  continuous_toFun := γ.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  source' := by simp
  target' := by
    change γ ((1 : ℝ) : ParameterCircle) = γ 0
    rw [AddCircle.coe_period]

open DiskSpec in
private def ambientCircle {U : Set S} (γ : C(ParameterCircle, U)) : C(ParameterCircle, S) :=
  ⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩

open DiskSpec in
private theorem null_domainCirclePath_of_contracts {U : Set S}
    (γ : C(ParameterCircle, U)) (h : JordanSpec.jordanContractsIn (ambientCircle γ) U) :
    (domainCirclePath γ).Homotopic (Path.refl _) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨{ toFun := fun t => ⟨H t, hH t⟩
            continuous_toFun := H.continuous.subtype_mk _
            map_zero_left := fun t => Subtype.ext (H.apply_zero t)
            map_one_left := fun t => Subtype.ext (H.apply_one t)
            prop' := ?_ }⟩
  intro t r hr
  apply Subtype.ext
  exact H.prop t r hr

private def pathLoop {X : Type} [TopologicalSpace X] {x : X} (γ : Path x x) :
    WindingSpec.Loop X := ⟨γ.toContinuousMap, γ.target.trans γ.source.symm⟩

open DiskSpec D12Complex.Mobius in
private theorem chart_return_of_regular_representative {U : Set S} (hU : IsOpen U)
    {x : U} (α : Path x x) {s t : I} (hreturn : α s = α t)
    (hn : ¬ (closedSubpath α hreturn).Homotopic (Path.refl _))
    (γ : C(ParameterCircle, U)) (hbase : α s = γ 0)
    (hγ : ((domainCirclePath γ).cast hbase hbase).Homotopic (closedSubpath α hreturn))
    (chart : S ≃ₜ S) (M : Coefficients) (hM : Regular M)
    (hchart : (chart : S → S) = mobiusMap M)
    (c : RegularJordanCurve)
    (hc : ∀ r, (γ r).val = chart (sphereFinite
      (RegularJordanSpec.jordanComplexCoordinates (c.parametrization r)))) :
    ∃ (e : S ≃ₜ S) (E : Coefficients), Regular E ∧ (e : S → S) = mobiusMap E ∧
      e (sphereFinite 0) ∉ U ∧ e sphereInfty ∉ U ∧
      ∃ (δ : WindingSpec.Loop ℂ) (hδ : WindingSpec.Avoids δ 0),
        (∀ r : I, e (sphereFinite (δ.val r)) = (α (Icc.convexComb s t r)).val) ∧
        (WindingSpec.windingNumber δ 0 hδ = 1 ∨ WindingSpec.windingNumber δ 0 hδ = -1) := by
  have hnon : ¬ JordanSpec.jordanContractsIn (ambientCircle γ) U := by
    intro h
    apply hn
    have hh := (null_domainCirclePath_of_contracts γ h).pathCast hbase hbase
    refine hγ.symm.trans ?_
    simpa only [show (Path.refl (γ 0)).cast hbase hbase = Path.refl (α s) from
      Path.ext (funext fun _ => hbase.symm)] using hh
  have hrange : range (ambientCircle γ) ⊆ U := by
    rintro _ ⟨v, rfl⟩
    exact (γ v).property
  obtain ⟨A, B, _, _, ⟨a, ha⟩, ⟨b, hb⟩, hnrm⟩ :=
    jordanNoncontractibleWinding (ambientCircle γ) U chart M c hM hchart hc hU hrange hnon
  obtain ⟨N, δ, hδ, hN, hNa, hNb, hcoord, hwind⟩ := hnrm a ha b hb
  let k := mobiusHomeomorph N hN
  have hkzero : k a = sphereFinite 0 := hNa
  have hkinf : k b = sphereInfty := hNb
  have hfinite (y : U) : k y.val ∈ D12Complex.finiteChart.source := by
    intro hy
    exact hb.2 ((k.injective (hy.trans hkinf.symm)) ▸ y.property)
  let f : C(U, ℂ) :=
    ⟨fun y => D12Complex.finiteCoordinate (k y.val), continuous_iff_continuousAt.mpr fun y => by
      have hk : ContinuousAt (fun z : U => k z.val) y :=
        (k.continuous.comp continuous_subtype_val).continuousAt
      have hfin := (D12Complex.continuousOn_finiteCoordinate _ (hfinite y)).continuousAt
        (D12Complex.finiteChart_homeomorph.1.mem_nhds (hfinite y))
      exact ContinuousAt.comp' (f := fun z : U => k z.val) hfin hk⟩
  have hf (y : U) : sphereFinite (f y) = k y.val :=
    D12Complex.finiteChart.left_inv (hfinite y)
  have hf0 (y : U) : f y ≠ 0 := by
    intro h
    have hy : k y.val = sphereFinite 0 := by rw [← hf y, h]
    exact ha.2 ((k.injective (hy.trans hkzero.symm)) ▸ y.property)
  let q := (closedSubpath α hreturn).map f.continuous
  let η := pathLoop q
  have hη : WindingSpec.Avoids η 0 := fun r => hf0 _
  obtain ⟨K⟩ := hγ
  let H := K.map f
  have hcompare : WindingSpec.windingNumber δ 0 hδ = WindingSpec.windingNumber η 0 hη := by
    refine windingNumber_homotopy δ η 0 hδ hη H.toContinuousMap ?_ H.apply_one ?_ ?_
    · intro r
      change H (0, r) = δ.val r
      rw [H.apply_zero r]
      apply finite_isOpenEmbedding.injective
      exact (hf _).trans (hcoord r).symm
    · intro r
      exact (H.target r).trans (H.source r).symm
    · intro r
      exact hf0 (K r)
  refine ⟨k.symm, inverseCoefficients N, regular_inverseCoefficients N hN, rfl, ?_, ?_,
    η, hη, ?_, ?_⟩
  · rw [← hkzero, k.symm_apply_apply]
    exact ha.2
  · rw [← hkinf, k.symm_apply_apply]
    exact hb.2
  · intro r
    exact (congrArg k.symm (hf _)).trans (k.symm_apply_apply _)
  · rwa [← hcompare]


/-- Erasing a null excursion between two ordered parameters preserves the
relative homotopy class between the outer parameters. -/
private theorem erase_null_return {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) (a b : I) {s t : I} (h : α s = α t)
    (hn : (closedSubpath α h).Homotopic (Path.refl _)) :
    ((α.subpath a s).trans ((α.subpath t b).cast h rfl)).Homotopic (α.subpath a b) := by
  let p := α.subpath a s
  let l := closedSubpath α h
  let q := (α.subpath t b).cast h rfl
  have hm : (l.trans q).Homotopic (α.subpath s b) := by
    have hh := (Path.Homotopic.subpath_trans_subpath α s t b).pathCast rfl rfl
    exact hh
  have hskip : (l.trans q).Homotopic q :=
    (hn.hcomp (Path.Homotopic.refl q)).trans ⟨Path.Homotopy.reflTrans q⟩
  exact ((Path.Homotopic.refl p).hcomp (hskip.symm.trans hm)).trans
    (Path.Homotopic.subpath_trans_subpath α a s b)

/-- The interior of a shortest non-null return misses its basepoint. -/
private theorem no_inner_base_return {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t)
    (hn : ¬ (closedSubpath α h).Homotopic (Path.refl _))
    (hmin : ∀ a b : I, s ≤ a → b ≤ t → a < b → (s < a ∨ b < t) →
      ∀ hab : α a = α b, (closedSubpath α hab).Homotopic (Path.refl _))
    {r : I} (hsr : s < r) (hrt : r < t) : α r ≠ α s := by
  intro hr
  have hl := hmin s r le_rfl hrt.le hsr (Or.inr hrt) hr.symm
  have hm := hmin r t hsr.le le_rfl hrt (Or.inl hsr) (hr.trans h)
  have hm' := hm.pathCast hr.symm hr.symm
  have hrefl : (Path.refl (α r)).cast hr.symm hr.symm = Path.refl (α s) :=
    Path.ext (funext fun _ => hr)
  rw [hrefl] at hm'
  have hj : ((closedSubpath α hr.symm).trans
      ((closedSubpath α (hr.trans h)).cast hr.symm hr.symm)).Homotopic
      (closedSubpath α h) := by
    have hh := (Path.Homotopic.subpath_trans_subpath α s r t).pathCast rfl h
    exact hh
  exact hn (hj.symm.trans (by simpa only [Path.refl_trans_refl] using hl.hcomp hm'))


section Iteration

open DiskSpec D12Complex.Mobius

private def InGeneralPosition (U : Set S) (α : C(I, U)) : Prop :=
  ∃ (e : S ≃ₜ S) (E : Coefficients) (c : C(ParameterCircle, Plane)),
    Regular E ∧ (e : S → S) = mobiusMap E ∧ e sphereInfty ∉ U ∧
    GeneralPosition c ∧
    ∀ t : I, (α t).val = e (sphereFinite
      (RegularJordanSpec.jordanComplexCoordinates (realLift c (t : ℝ))))

private def HasRegularReturn (U : Set S) {x : U} (α : Path x x) : Prop :=
  ∃ (s t : I) (_hst : s < t) (h : α s = α t)
    (γ : C(ParameterCircle, U)) (hbase : α s = γ 0)
    (chart : S ≃ₜ S) (M : Coefficients) (c : RegularJordanCurve),
    ¬ (closedSubpath α h).Homotopic (Path.refl _) ∧
    ((domainCirclePath γ).cast hbase hbase).Homotopic (closedSubpath α h) ∧
    Regular M ∧ (chart : S → S) = mobiusMap M ∧
    ∀ r, (γ r).val = chart (sphereFinite
      (RegularJordanSpec.jordanComplexCoordinates (c.parametrization r)))

private theorem separateLoop_of_regular_returns
    (regularReturn : ∀ (U : Set S), IsOpen U →
      ∀ (x : U) (α : Path x x), ¬ α.Homotopic (Path.refl x) →
        (coincidencePairs α).Finite → InGeneralPosition U α.toContinuousMap →
        HasRegularReturn U α)
    (liftRegularity : ∀ (U V : Set S) (α : C(I, U)) (β : C(I, V)),
      CoverStep U α V β → sphereInfty ∉ V →
      InGeneralPosition U α → β 0 = β 1 → InGeneralPosition V β) :
    separateLoop_type := by
  intro U hU hconn homit x α hn hfin hgp
  let admissible (V : Set S) (β : C(I, V)) : Prop :=
    IsOpen V ∧ IsConnected V ∧ OmitsThree V ∧ (β 0 = β 1 → InGeneralPosition V β)
  have hstep : ∀ (V : Set S) (β : C(I, V)) (hb : β 0 = β 1),
      admissible V β → (coincidencePairs β).Finite →
      ¬ (closedPath β hb).Homotopic (Path.refl _) →
      ∃ (W : Set S) (γ : C(I, W)), CoverStep V β W γ ∧ admissible W γ ∧
        coincidencePairs γ ⊂ coincidencePairs β := by
    intro V β hb ⟨hV, hVc, hVo, hgp'⟩ hfin' hnon
    obtain ⟨s, t, hst, h, γ, hbase, chart, M, c, hr, hh, hM, hchart, hc⟩ :=
      regularReturn V hV _ (closedPath β hb) hnon hfin' (hgp' hb)
    obtain ⟨e, E, hE, he, hzero, hinf, δ, hδ, hδeq, hwind⟩ :=
      chart_return_of_regular_representative hV (α := closedPath β hb)
        h hr γ hbase hh chart M hM hchart c hc
    obtain ⟨W, η, hcov, hfinite, hlt⟩ :=
      cover_step_of_odd_return hV hVc hVo β hst h e E hE he hzero hinf δ hδ hδeq hwind
    have hcov' := hcov
    obtain ⟨hWc, hWo, p, hp, _⟩ := hcov'
    exact ⟨W, η, hcov, ⟨hp.1.1, hWc, hWo, liftRegularity V W β η hcov hfinite (hgp' hb)⟩, hlt⟩
  have hnon (h : α 0 = α 1) :
      ¬ (closedPath α.toContinuousMap h).Homotopic (Path.refl _) := by
    intro h'
    apply hn
    have hh := h'.pathCast α.source.symm α.source.symm
    have hp : (closedPath α.toContinuousMap h).cast α.source.symm α.source.symm = α :=
      Path.ext rfl
    have hrefl : (Path.refl (α.toContinuousMap 0)).cast α.source.symm α.source.symm = Path.refl x :=
      Path.ext (funext fun _ => α.source)
    simpa only [hp, hrefl] using hh
  exact liftTower_of_reducing_steps admissible hstep
    ⟨hU, hconn, homit, fun _ => hgp⟩ hfin hnon

end Iteration


section Regularity

open Filter Topology
open scoped ContDiff
open P202.SurfaceRegionConstruction.BoundaryCycles

private theorem regularJoin_comp {f : ℝ → Plane} {t : ℝ}
    (hf : RegularJoinAt f t) {g : Plane → Plane} {B : Set Plane}
    (hB : IsOpen B) (htB : f t ∈ B) (hsm : ContDiffOn ℝ ∞ g B)
    (hg : Injective (fderiv ℝ g (f t))) :
    RegularJoinAt (fun r => g (f r)) t := by
  obtain ⟨δ, l, r, hδ, hl, hr, hel, her, hnzl, hnzr, hne⟩ := hf
  have hlt : l t = f t := hel ⟨by linarith, le_rfl⟩
  have hrt : r t = f t := her ⟨le_rfl, by linarith⟩
  have hmem : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hld := (hl.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt (by simp)
  have hrd := (hr.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt (by simp)
  have hgd := (hsm.contDiffAt (hB.mem_nhds htB)).differentiableAt (by simp)
  have hnear : ∀ᶠ x in 𝓝 t, l x ∈ B ∧ r x ∈ B := by
    have h₁ : ∀ᶠ x in 𝓝 t, l x ∈ B := hld.continuousAt.tendsto (hB.mem_nhds (hlt ▸ htB))
    have h₂ : ∀ᶠ x in 𝓝 t, r x ∈ B := hrd.continuousAt.tendsto (hB.mem_nhds (hrt ▸ htB))
    exact h₁.and h₂
  obtain ⟨ε, hε, hnear'⟩ := Metric.eventually_nhds_iff.mp hnear
  let η := min δ (ε / 2)
  have hη : 0 < η := lt_min hδ (by linarith)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηε : η < ε := (min_le_right _ _).trans_lt (by linarith)
  have hinc : Ioo (t - η) (t + η) ⊆ Ioo (t - δ) (t + δ) :=
    fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnear'' (x : ℝ) (hx : x ∈ Ioo (t - η) (t + η)) : l x ∈ B ∧ r x ∈ B :=
    hnear' (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hd {v : ℝ → Plane} (hv : DifferentiableAt ℝ v t) (heq : v t = f t) :
      deriv (fun a => g (v a)) t = fderiv ℝ g (f t) (deriv v t) :=
    (hgd.hasFDerivAt.comp_hasDerivAt_of_eq t hv.hasDerivAt heq.symm).deriv
  refine ⟨η, fun a => g (l a), fun a => g (r a), hη,
    hsm.comp (hl.mono hinc) (fun x hx => (hnear'' x hx).1),
    hsm.comp (hr.mono hinc) (fun x hx => (hnear'' x hx).2), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact congrArg g (hel ⟨by linarith [ha.1], ha.2⟩)
  · intro a ha
    exact congrArg g (her ⟨ha.1, by linarith [ha.2]⟩)
  · rw [hd hld hlt]
    exact fun h => hnzl (hg (h.trans (map_zero _).symm))
  · rw [hd hrd hrt]
    exact fun h => hnzr (hg (h.trans (map_zero _).symm))
  · rw [hd hld hlt, hd hrd hrt]
    exact normalize_ne_neg_of_injective_linearMap (fderiv ℝ g (f t)).toLinearMap hg
      hnzl hnzr hne

/-- A common smooth local inverse at each lifted point transports the directed
tangents and preserves transverse crossings, including at the periodic seam. -/
private theorem generalPosition_of_local_transforms {c d : C(ParameterCircle, Plane)}
    (hc : GeneralPosition c)
    (hproj : ∀ s t : ℝ, realLift d s = realLift d t → realLift c s = realLift c t)
    (hlocal : ∀ y ∈ range d, ∃ (g : Plane → Plane) (B : Set Plane),
      IsOpen B ∧ ContDiffOn ℝ ∞ g B ∧
        ∀ t : ℝ, realLift d t = y →
          realLift c t ∈ B ∧ Injective (fderiv ℝ g (realLift c t)) ∧
          (fun r => g (realLift c r)) =ᶠ[𝓝 t] realLift d) :
    GeneralPosition d := by
  obtain ⟨⟨J, hsm, hcross⟩, hreg⟩ := hc
  refine ⟨⟨J, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨g, B, hB, hg, hloc⟩ := hlocal (realLift d t) ⟨(t : ParameterCircle), rfl⟩
    obtain ⟨hmem, _, heq⟩ := hloc t rfl
    exact ((hg.contDiffAt (hB.mem_nhds hmem)).comp t (hsm t ht)).congr_of_eventuallyEq heq.symm
  · intro s t hst hd
    have he := hproj s t hd
    obtain ⟨hs, ht, hind⟩ := hcross s t hst he
    obtain ⟨g, B, hB, hg, hloc⟩ := hlocal (realLift d t) ⟨(t : ParameterCircle), rfl⟩
    obtain ⟨hms, hj, hgs⟩ := hloc s hd
    obtain ⟨hmt, _, hgt⟩ := hloc t rfl
    have hder (r : ℝ) (hm : realLift c r ∈ B) (hr : (r : ParameterCircle) ∉ J)
        (hgr : (fun v => g (realLift c v)) =ᶠ[𝓝 r] realLift d) :
        deriv (realLift d) r = fderiv ℝ g (realLift c r) (deriv (realLift c) r) := by
      have hdg := (hg.contDiffAt (hB.mem_nhds hm)).differentiableAt (by simp)
      have hdv := (hsm r hr).differentiableAt (by simp)
      exact ((hdg.hasFDerivAt.comp_hasDerivAt r hdv.hasDerivAt).congr_of_eventuallyEq hgr.symm).deriv
    refine ⟨hs, ht, fun a h => hind a (hj ?_)⟩
    rw [hder s hms hs hgs, hder t hmt ht hgt, ← he, ← map_smul] at h
    exact h
  · intro t
    obtain ⟨g, B, hB, hg, hloc⟩ := hlocal (realLift d t) ⟨(t : ParameterCircle), rfl⟩
    obtain ⟨hmem, hj, heq⟩ := hloc t rfl
    exact (regularJoin_comp (hreg t) hB hmem hg hj).congr heq

end Regularity


section LiftRegularity

open DiskSpec D12Complex.Mobius Filter Topology GermSpec Germs
open scoped ContDiff
open P202.SurfaceRegionConstruction.BoundaryCycles
open RegularJordanSpec (jordanComplexCoordinates)

private def decodeFinite (z : Plane) : S := sphereFinite (jordanComplexCoordinates z)

private def encodeFinite (z : S) : Plane :=
  jordanComplexCoordinates.symm (D12Complex.finiteCoordinate z)

private theorem decode_encode_finite {x : S} (hx : x ≠ sphereInfty) :
    decodeFinite (encodeFinite x) = x := by
  unfold decodeFinite encodeFinite
  rw [jordanComplexCoordinates.apply_symm_apply]
  exact D12Complex.finiteChart.left_inv hx

private theorem encode_decode_finite (z : Plane) : encodeFinite (decodeFinite z) = z :=
  jordanComplexCoordinates.symm_apply_apply z

private def planeChartMap (f : S → S) : Plane → Plane := encodeFinite ∘ f ∘ decodeFinite

private theorem smooth_planeChartMap {Ω : Set S} {f : S → S}
    (h : Holomorphic (M := .sphere) (N := .sphere) Ω f)
    {z : Plane} (hz : decodeFinite z ∈ Ω) (hfinite : f (decodeFinite z) ≠ sphereInfty) :
    ContDiffAt ℝ ∞ (planeChartMap f) z := by
  have hh := ((holomorphic_iff (M := .sphere) (N := .sphere) Ω f).mp h).2 _ hz |>.2
    D12Complex.SphereCoordinate.finite D12Complex.SphereCoordinate.finite
    (OnePoint.coe_ne_infty _) hfinite
  have ha : AnalyticAt ℂ (fun w : ℂ => D12Complex.finiteCoordinate (f (sphereFinite w)))
       (jordanComplexCoordinates z) := by
    exact (D12Complex.holomorphicGermAt_iff_eventually _ _).mp hh |>
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hsm := ha.contDiffAt (n := ∞) |>.restrict_scalars ℝ
  exact jordanComplexCoordinates.symm.contDiff.contDiffAt.comp z
    (hsm.comp z jordanComplexCoordinates.contDiff.contDiffAt)

private theorem inGeneralPosition_of_closed_lift
    (U V : Set S) (α : C(I, U)) (β : C(I, V))
    (hstep : CoverStep U α V β) (hVfinite : sphereInfty ∉ V)
    (hg : InGeneralPosition U α) (hclosed : β 0 = β 1) :
    InGeneralPosition V β := by
  obtain ⟨_, _, p, hcov, hcomp⟩ := hstep
  obtain ⟨e, E, c, hE, he, hUfinite, hgc, hc⟩ := hg
  let b := closeInterval β hclosed
  have hfin (t : ParameterCircle) : (b t).val ≠ sphereInfty :=
    fun h => hVfinite (h ▸ (b t).property)
  have hcoord : Continuous (fun t => encodeFinite (b t).val) := by
    apply jordanComplexCoordinates.symm.continuous.comp'
    apply continuous_iff_continuousAt.mpr
    intro t
    have hval := continuous_subtype_val.comp b.continuous
    have hh := (D12Complex.continuousOn_finiteCoordinate _ (hfin t)).continuousAt
      (D12Complex.finiteChart_homeomorph.1.mem_nhds (hfin t))
    exact ContinuousAt.comp' (f := fun v => (b v).val) hh hval.continuousAt
  let d : C(ParameterCircle, Plane) := ⟨fun t => encodeFinite (b t).val, hcoord⟩
  have hb (r : ParameterCircle) : decodeFinite (d r) = (b r).val :=
    decode_encode_finite (hfin r)
  have hr (r : ParameterCircle) : p (b r).val = e (decodeFinite (c r)) := by
    let t := AddCircle.equivIco (1 : ℝ) 0 r
    let u : I := ⟨t, t.property.1, by simpa using t.property.2.le⟩
    have hu : ((u : ℝ) : ParameterCircle) = r := AddCircle.coe_equivIco
    rw [← hu, show b ((u : ℝ) : ParameterCircle) = β u from closeInterval_apply _ _ _]
    exact (hcomp u).trans (hc u)
  have heh : Holomorphic (M := .sphere) (N := .sphere) univ e := by
    rw [he]
    exact mobiusMap_holomorphic E hE
  have hi : (e.symm : S → S) = mobiusMap (inverseCoefficients E) := by
    funext q
    have h := (mobiusMap_inverse E hE).1 (e.symm q)
    rw [← congrFun he, e.apply_symm_apply] at h
    exact h.symm
  have hih : Holomorphic (M := .sphere) (N := .sphere) univ e.symm := by
    rw [hi]
    exact mobiusMap_holomorphic _ (regular_inverseCoefficients E hE)
  have hgp : GeneralPosition d := by
    apply generalPosition_of_local_transforms hgc
    · intro s t hh
      apply jordanComplexCoordinates.injective
      apply finite_isOpenEmbedding.injective
      apply e.injective
      change e (decodeFinite (c (s : ParameterCircle))) =
        e (decodeFinite (c (t : ParameterCircle)))
      rw [← hr, ← hr, ← hb, ← hb]
      exact congrArg (p ∘ decodeFinite) hh
    · rintro y ⟨r, rfl⟩
      obtain ⟨W, Z, g, hW, hZ, hrW, hrZ, hWV, hZU, hmap, hback, hleft, hright, hg⟩ :=
        hcov.2.2.2 _ (b r).property
      let B := (e ∘ decodeFinite) ⁻¹' Z
      let F := planeChartMap (g ∘ e)
      let G := planeChartMap (e.symm ∘ p)
      have hB : IsOpen B := hZ.preimage
        (e.continuous.comp (finite_isOpenEmbedding.continuous.comp jordanComplexCoordinates.continuous))
      have heZ : Holomorphic (M := .sphere) (N := .sphere) (e ⁻¹' Z) e :=
        ⟨hZ.preimage e.continuous, fun x _ => heh.2 x trivial⟩
      have hFh := holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere) heZ hg
        (show MapsTo e (e ⁻¹' Z) Z from fun _ hx => hx)
      have hGh : Holomorphic (M := .sphere) (N := .sphere) V (e.symm ∘ p) :=
        holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere) hcov.1 hih
          (mapsTo_univ _ _)
      have hFb (z : Plane) (hz : z ∈ B) : decodeFinite (F z) = g (e (decodeFinite z)) :=
        decode_encode_finite (fun h => hVfinite (h ▸ hWV (hback hz)))
      have hR (z : Plane) (hz : z ∈ B) : p (g (e (decodeFinite z))) = e (decodeFinite z) :=
        hright hz
      have hId (z : Plane) (hz : z ∈ B) : G (F z) = z := by
        change encodeFinite (e.symm (p (decodeFinite (F z)))) = z
        rw [hFb z hz, hR z hz, e.symm_apply_apply, encode_decode_finite]
      have hFs (z : Plane) (hz : z ∈ B) : ContDiffAt ℝ ∞ F z :=
        smooth_planeChartMap hFh hz (fun h => hVfinite (h ▸ hWV (hback hz)))
      have hGs (z : Plane) (hz : z ∈ B) : ContDiffAt ℝ ∞ G (F z) := by
        apply smooth_planeChartMap hGh
        · rw [hFb z hz]
          exact hWV (hback hz)
        · rw [hFb z hz, Function.comp_apply, hR z hz, e.symm_apply_apply]
          exact OnePoint.coe_ne_infty _
      refine ⟨F, B, hB, fun z hz => (hFs z hz).contDiffWithinAt, ?_⟩
      intro t ht
      have hbt : (b (t : ParameterCircle)).val = (b r).val := by
        rw [← hb, ← hb]
        exact congrArg decodeFinite ht
      have hm : realLift c t ∈ B := by
        change e (decodeFinite (c (t : ParameterCircle))) ∈ Z
        rwa [← hr, hbt]
      have hdiffF := (hFs _ hm).differentiableAt (by simp)
      have hdiffG := (hGs _ hm).differentiableAt (by simp)
      have hLin : (fderiv ℝ G (F (realLift c t))).comp (fderiv ℝ F (realLift c t)) =
          ContinuousLinearMap.id ℝ Plane := by
        have hder := hdiffG.hasFDerivAt.comp _ hdiffF.hasFDerivAt
        have heq : id =ᶠ[𝓝 (realLift c t)] G ∘ F := by
          filter_upwards [hB.mem_nhds hm] with z hz
          exact (hId z hz).symm
        rw [(hder.congr_of_eventuallyEq heq).fderiv.symm, fderiv_id]
      refine ⟨hm, ?_, ?_⟩
      · intro z w h
        have hh := DFunLike.congr_fun hLin z
        have hw := DFunLike.congr_fun hLin w
        change fderiv ℝ G (F (realLift c t)) (fderiv ℝ F (realLift c t) z) = z at hh
        change fderiv ℝ G (F (realLift c t)) (fderiv ℝ F (realLift c t) w) = w at hw
        exact hh.symm.trans ((congrArg (fderiv ℝ G (F (realLift c t))) h).trans hw)
      · have hbcont : ContinuousAt (fun s : ℝ => (b (s : ParameterCircle)).val) t :=
          (continuous_subtype_val.comp
            (b.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))).continuousAt
        have hnear : ∀ᶠ s : ℝ in 𝓝 t, (b (s : ParameterCircle)).val ∈ W :=
          hbcont.tendsto (hW.mem_nhds (hbt.symm ▸ hrW))
        filter_upwards [hnear] with s hs
        change encodeFinite (g (e (decodeFinite (c (s : ParameterCircle))))) =
          encodeFinite (b (s : ParameterCircle)).val
        rw [← hr, hleft hs]
  refine ⟨Homeomorph.refl S, 1, d, ?_, mobiusMap_one.symm, hVfinite, hgp, ?_⟩
  · norm_num [Regular]
  · intro t
    exact (congrArg Subtype.val (closeInterval_apply β hclosed t)).symm.trans (hb _).symm

end LiftRegularity


section Erasure

private def erasedParameter (s t r : I) : I :=
  if h : (r : ℝ) ≤ 1 / 2 then
    Icc.convexComb 0 s ⟨2 * (r : ℝ), by constructor <;> linarith [r.property.1]⟩
  else
    Icc.convexComb t 1 ⟨2 * (r : ℝ) - 1, by constructor <;> linarith [r.property.2]⟩

private theorem erasedParameter_left {s t r : I} (h : (r : ℝ) ≤ 1 / 2) :
    (erasedParameter s t r : ℝ) = 2 * (s : ℝ) * (r : ℝ) := by
  rw [erasedParameter, dite_eq_left h, Icc.coe_convexComb]
  change (1 - 2 * (r : ℝ)) * 0 + (2 * (r : ℝ)) * (s : ℝ) = _
  ring

private theorem erasedParameter_right {s t r : I} (h : 1 / 2 < (r : ℝ)) :
    (erasedParameter s t r : ℝ) = (t : ℝ) + (2 * (r : ℝ) - 1) * (1 - (t : ℝ)) := by
  rw [erasedParameter, dite_eq_right (not_le_of_gt h), Icc.coe_convexComb]
  change (1 - (2 * (r : ℝ) - 1)) * (t : ℝ) + (2 * (r : ℝ) - 1) * 1 = _
  ring

private theorem erasedParameter_strictMono {s t : I} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    StrictMono (erasedParameter s t) := by
  intro r u hru
  have hs' : 0 < (s : ℝ) := hs
  have ht' : (t : ℝ) < 1 := ht
  have hst' : (s : ℝ) < t := hst
  have hru' : (r : ℝ) < u := hru
  change (erasedParameter s t r : ℝ) < (erasedParameter s t u : ℝ)
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · rw [erasedParameter_left (hru'.le.trans hu), erasedParameter_left hu]
    exact mul_lt_mul_of_pos_left hru' (by positivity)
  · by_cases hr : (r : ℝ) ≤ 1 / 2
    · rw [erasedParameter_left hr, erasedParameter_right (lt_of_not_ge hu)]
      have h₁ : 2 * (s : ℝ) * (r : ℝ) ≤ s := by nlinarith
      have h₂ : (t : ℝ) ≤ (t : ℝ) + (2 * (u : ℝ) - 1) * (1 - (t : ℝ)) := by
        have hh : 0 ≤ 2 * (u : ℝ) - 1 := by linarith
        linarith [mul_nonneg hh (sub_nonneg.mpr ht'.le)]
      exact h₁.trans_lt (hst'.trans_le h₂)
    · rw [erasedParameter_right (lt_of_not_ge hr), erasedParameter_right (lt_of_not_ge hu)]
      have hprod : (2 * (r : ℝ) - 1) * (1 - (t : ℝ)) <
          (2 * (u : ℝ) - 1) * (1 - (t : ℝ)) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith

private theorem erasedParameter_ne_right {s t : I} (hst : s < t) (ht : t < 1)
    (r : I) : erasedParameter s t r ≠ t := by
  have ht' : (t : ℝ) < 1 := ht
  have hst' : (s : ℝ) < t := hst
  by_cases h : (r : ℝ) ≤ 1 / 2
  · have h₁ : 2 * (s : ℝ) * (r : ℝ) ≤ s := by nlinarith [s.property.1]
    exact ne_of_lt (show (erasedParameter s t r : ℝ) < (t : ℝ) from
      (erasedParameter_left h).symm ▸ h₁.trans_lt hst') |>.comp (congrArg Subtype.val)
  · have hn : 0 < (2 * (r : ℝ) - 1) * (1 - (t : ℝ)) := by
      exact mul_pos (by linarith) (sub_pos.mpr ht')
    intro heq
    have hh := congrArg Subtype.val heq
    rw [erasedParameter_right (lt_of_not_ge h)] at hh
    linarith

private def eraseReturn {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t) : Path (α 0) (α 1) :=
  (α.subpath 0 s).trans ((α.subpath t 1).cast h rfl)

private theorem eraseReturn_apply {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t) (u : I) :
    eraseReturn α h u = α (erasedParameter s t u) := by
  rw [eraseReturn, Path.trans_apply]
  by_cases h' : (u : ℝ) ≤ 1 / 2
  · rw [erasedParameter, dite_eq_left h']
    split_ifs with h''
    · rfl
    · exact (h'' h').elim
  · rw [erasedParameter, dite_eq_right h']
    split_ifs with h''
    · exact (h' h'').elim
    · rfl

/-- Deleting an interior return drops at least its right endpoint from the
retained parameter set, so the coincidence count strictly decreases. -/
private theorem eraseReturn_coincidence_count {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) (hfinite : (coincidencePairs α).Finite) {s t : I}
    (hs : 0 < s) (hst : s < t) (ht : t < 1) (h : α s = α t) :
    (coincidencePairs (eraseReturn α h)).Finite ∧
    (coincidencePairs (eraseReturn α h)).ncard < (coincidencePairs α).ncard := by
  let k : I × I → I × I := Prod.map (erasedParameter s t) (erasedParameter s t)
  have hm := erasedParameter_strictMono hs hst ht
  have hk : Injective k := by
    intro u v hh
    exact Prod.ext (hm.injective (congrArg Prod.fst hh)) (hm.injective (congrArg Prod.snd hh))
  have hsub : k '' coincidencePairs (eraseReturn α h) ⊆ coincidencePairs α := by
    rintro _ ⟨⟨u, v⟩, ⟨huv, heq⟩, rfl⟩
    change eraseReturn α h u = eraseReturn α h v at heq
    rw [eraseReturn_apply, eraseReturn_apply] at heq
    exact ⟨hm huv, heq⟩
  have hstrict : k '' coincidencePairs (eraseReturn α h) ⊂ coincidencePairs α := by
    apply ssubset_of_subset_of_ne hsub
    intro heq
    have hp : (s, t) ∈ coincidencePairs α := ⟨hst, h⟩
    rw [← heq] at hp
    obtain ⟨⟨u, v⟩, _, hh⟩ := hp
    exact erasedParameter_ne_right hst ht v (congrArg Prod.snd hh)
  have hcount := Set.ncard_lt_ncard hstrict hfinite
  rw [Set.ncard_image_of_injective _ hk] at hcount
  exact ⟨(hfinite.subset hsub).of_finite_image (hk.injOn), hcount⟩

end Erasure


section ErasedSubpaths

private def midpoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem erasedParameter_midpoint (s t : I) : erasedParameter s t midpoint = s := by
  apply Subtype.ext
  rw [erasedParameter_left (show (midpoint : ℝ) ≤ 1 / 2 from le_rfl)]
  change 2 * (s : ℝ) * (1 / 2) = s
  ring

private theorem erasedParameter_zero (s t : I) : erasedParameter s t 0 = 0 := by
  apply Subtype.ext
  rw [erasedParameter_left (by norm_num)]
  simp

private theorem erasedParameter_one (s t : I) : erasedParameter s t 1 = 1 := by
  apply Subtype.ext
  rw [erasedParameter_right (by norm_num)]
  simp
  ring

private theorem eraseReturn_subpath_left {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t)
    {a b : I} (ha : a ≤ midpoint) (hb : b ≤ midpoint) :
    (eraseReturn α h).subpath a b =
      (α.subpath (erasedParameter s t a) (erasedParameter s t b)).cast
        (eraseReturn_apply α h a) (eraseReturn_apply α h b) := by
  apply Path.ext
  funext r
  change eraseReturn α h (Icc.convexComb a b r) =
    α (Icc.convexComb (erasedParameter s t a) (erasedParameter s t b) r)
  rw [eraseReturn_apply]
  congr 1
  apply Subtype.ext
  have hc : Icc.convexComb a b r ≤ midpoint := by
    change (1 - (r : ℝ)) * (a : ℝ) + (r : ℝ) * (b : ℝ) ≤ 1 / 2
    change (a : ℝ) ≤ 1 / 2 at ha
    change (b : ℝ) ≤ 1 / 2 at hb
    nlinarith [mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr ha),
      mul_nonneg r.property.1 (sub_nonneg.mpr hb)]
  rw [erasedParameter_left hc, Icc.coe_convexComb, Icc.coe_convexComb,
    erasedParameter_left ha, erasedParameter_left hb]
  ring

private theorem eraseReturn_subpath_right {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t)
    {a b : I} (ha : midpoint < a) (hab : a ≤ b) :
    (eraseReturn α h).subpath a b =
      (α.subpath (erasedParameter s t a) (erasedParameter s t b)).cast
        (eraseReturn_apply α h a) (eraseReturn_apply α h b) := by
  apply Path.ext
  funext r
  change eraseReturn α h (Icc.convexComb a b r) =
    α (Icc.convexComb (erasedParameter s t a) (erasedParameter s t b) r)
  rw [eraseReturn_apply]
  congr 1
  apply Subtype.ext
  have hc : midpoint < Icc.convexComb a b r := ha.trans_le (Icc.le_convexComb hab r)
  rw [erasedParameter_right hc, Icc.coe_convexComb, Icc.coe_convexComb,
    erasedParameter_right ha, erasedParameter_right (ha.trans_le hab)]
  ring

private theorem eraseReturn_subpath_midpoint_right {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t) {b : I} (hb : midpoint < b) :
    (eraseReturn α h).subpath midpoint b =
      (α.subpath t (erasedParameter s t b)).cast
        ((eraseReturn_apply α h midpoint).trans ((congrArg α (erasedParameter_midpoint s t)).trans h))
        (eraseReturn_apply α h b) := by
  apply Path.ext
  funext r
  by_cases h0 : r = 0
  · subst r
    simp only [Path.source]
  change eraseReturn α h (Icc.convexComb midpoint b r) =
    α (Icc.convexComb t (erasedParameter s t b) r)
  rw [eraseReturn_apply]
  congr 1
  apply Subtype.ext
  have hb' : 1 / 2 < (b : ℝ) := hb
  have hr : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun h => h0 (Subtype.ext h.symm))
  have hc : midpoint < Icc.convexComb midpoint b r := by
    change 1 / 2 < (1 - (r : ℝ)) * (1 / 2) + (r : ℝ) * (b : ℝ)
    nlinarith [mul_pos hr (sub_pos.mpr hb')]
  rw [erasedParameter_right hc, Icc.coe_convexComb, Icc.coe_convexComb,
    erasedParameter_right hb]
  change (t : ℝ) + (2 * ((1 - (r : ℝ)) * (1 / 2) + (r : ℝ) * (b : ℝ)) - 1) *
    (1 - (t : ℝ)) = _
  ring

private theorem eraseReturn_subpath {X : Type*} [TopologicalSpace X] {x y : X}
    (α : Path x y) {s t : I} (h : α s = α t)
    (hn : (closedSubpath α h).Homotopic (Path.refl _)) {a b : I} (hab : a ≤ b) :
    ((eraseReturn α h).subpath a b).Homotopic
      ((α.subpath (erasedParameter s t a) (erasedParameter s t b)).cast
        (eraseReturn_apply α h a) (eraseReturn_apply α h b)) := by
  by_cases hl : b ≤ midpoint
  · rw [eraseReturn_subpath_left α h (hab.trans hl) hl]
  · have hb : midpoint < b := lt_of_not_ge hl
    by_cases hr : midpoint < a
    · rw [eraseReturn_subpath_right α h hr hab]
    · have ha : a ≤ midpoint := le_of_not_gt hr
      refine (Path.Homotopic.subpath_trans_subpath (eraseReturn α h) a midpoint b).symm.trans ?_
      rw [eraseReturn_subpath_left α h ha le_rfl, eraseReturn_subpath_midpoint_right α h hb]
      have hex := erase_null_return α (erasedParameter s t a) (erasedParameter s t b) h hn
      have hc := hex.pathCast (eraseReturn_apply α h a) (eraseReturn_apply α h b)
      rw [Path.cast_trans _ _ _ (show eraseReturn α h midpoint = α s from
        (eraseReturn_apply α h midpoint).trans (congrArg α (erasedParameter_midpoint s t)))] at hc
      convert hc using 1
      apply Path.ext
      funext r
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> first | rfl | (simp only [Path.cast_coe, Path.subpath, erasedParameter_midpoint]; rfl)

end ErasedSubpaths


section FiniteErasure

private def ProperReturnsNull {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) : Prop :=
  ∀ a b : I, a < b → (0 < a ∨ b < 1) → ∀ h : α a = α b,
    (closedSubpath α h).Homotopic (Path.refl _)

private def eraseBasedReturn {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) {s t : I} (h : α s = α t) : Path x x :=
  (eraseReturn α h).cast α.source.symm α.target.symm

private theorem eraseBasedReturn_apply {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) {s t : I} (h : α s = α t) (u : I) :
    eraseBasedReturn α h u = α (erasedParameter s t u) :=
  eraseReturn_apply α h u

private theorem eraseBasedReturn_homotopic {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) {s t : I} (h : α s = α t)
    (hn : (closedSubpath α h).Homotopic (Path.refl _)) :
    (eraseBasedReturn α h).Homotopic α := by
  have hh := (erase_null_return α 0 1 h hn).pathCast α.source.symm α.target.symm
  have he : (α.subpath 0 1).cast α.source.symm α.target.symm = α :=
    Path.ext (funext fun u => by
      change α (Icc.convexComb 0 1 u) = α u
      rw [Icc.convexComb_zero_one])
  change (eraseBasedReturn α h).Homotopic _ at hh
  rwa [he] at hh

private theorem ProperReturnsNull.afterErasure {X : Type*} [TopologicalSpace X] {x : X}
    {α : Path x x} (hα : ProperReturnsNull α) {s t : I}
    (hs : 0 < s) (hst : s < t) (ht : t < 1) (h : α s = α t) :
    ProperReturnsNull (eraseBasedReturn α h) := by
  intro a b hab hproper he
  have hn := hα s t hst (Or.inl hs) h
  have hm := erasedParameter_strictMono hs hst ht
  have hproper' : 0 < erasedParameter s t a ∨ erasedParameter s t b < 1 := by
    rcases hproper with ha | hb
    · exact Or.inl (erasedParameter_zero s t ▸ hm ha)
    · exact Or.inr (erasedParameter_one s t ▸ hm hb)
  have he' : α (erasedParameter s t a) = α (erasedParameter s t b) :=
    (eraseBasedReturn_apply α h a).symm.trans (he.trans (eraseBasedReturn_apply α h b))
  have hh₁ := (eraseReturn_subpath α h hn hab.le).pathCast rfl he
  have hh₂ := (hα _ _ (hm hab) hproper' he').pathCast (eraseBasedReturn_apply α h a)
    (eraseBasedReturn_apply α h a)
  have hrefl : (Path.refl (α (erasedParameter s t a))).cast
      (eraseBasedReturn_apply α h a) (eraseBasedReturn_apply α h a) =
      Path.refl (eraseBasedReturn α h a) :=
    Path.ext (funext fun _ => (eraseBasedReturn_apply α h a).symm)
  rw [hrefl] at hh₂
  exact hh₁.trans hh₂

private def NullErasure {X : Type*} [TopologicalSpace X] {x : X}
    (α β : Path x x) : Prop :=
  ∃ (s t : I) (_hs : 0 < s) (_hst : s < t) (_ht : t < 1) (h : α s = α t),
    (closedSubpath α h).Homotopic (Path.refl _) ∧ β = eraseBasedReturn α h

private theorem finite_null_erasures {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) (hn : ¬ α.Homotopic (Path.refl x))
    (hα : ProperReturnsNull α) (hfin : (coincidencePairs α).Finite) :
    ∃ β : Path x x, Relation.ReflTransGen NullErasure α β ∧
      β.Homotopic α ∧ InjOn β {t : I | t < 1} := by
  classical
  generalize hncard : (coincidencePairs α).ncard = n
  induction n using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases hi : InjOn α {t : I | t < 1}
    · exact ⟨α, .refl, Path.Homotopic.refl α, hi⟩
    have he : ∃ s t : I, s < t ∧ t < 1 ∧ α s = α t := by
      by_contra h
      apply hi
      intro s hs t ht hst
      rcases lt_trichotomy s t with hlt | heq | hgt
      · exact (h ⟨s, t, hlt, ht, hst⟩).elim
      · exact heq
      · exact (h ⟨t, s, hgt, hs, hst.symm⟩).elim
    obtain ⟨s, t, hst, ht, he⟩ := he
    have h01 : α 0 = α 1 := α.source.trans α.target.symm
    have hn01 : ¬ (closedSubpath α h01).Homotopic (Path.refl _) := by
      intro hh
      apply hn
      have h' := hh.pathCast α.source.symm α.source.symm
      have hq : (closedSubpath α h01).cast α.source.symm α.source.symm = α :=
        Path.ext (funext fun u => by
          change α (Icc.convexComb 0 1 u) = α u
          rw [Icc.convexComb_zero_one])
      have hr : (Path.refl (α 0)).cast α.source.symm α.source.symm = Path.refl x :=
        Path.ext (funext fun _ => α.source)
      simpa only [hq, hr] using h'
    have hs : 0 < s := by
      by_contra h
      have hs0 : s = 0 := le_antisymm (le_of_not_gt h) (by exact s.property.1)
      subst s
      exact no_inner_base_return α h01 hn01 (fun a b _ _ => hα a b) hst ht he.symm
    let β := eraseBasedReturn α he
    have hnull := hα s t hst (Or.inl hs) he
    have hhom : β.Homotopic α := eraseBasedReturn_homotopic α he hnull
    obtain ⟨hf, hnlt⟩ := eraseReturn_coincidence_count α hfin hs hst ht he
    have hn' : ¬ β.Homotopic (Path.refl x) := fun h => hn (hhom.symm.trans h)
    have hnlt' : (coincidencePairs β).ncard < n := hncard ▸ hnlt
    obtain ⟨γ, hγ, hh, hinj⟩ := ih _ hnlt' β hn' (hα.afterErasure hs hst ht he) hf rfl
    exact ⟨γ, (Relation.ReflTransGen.single (show NullErasure α β from ⟨s, t, hs, hst, ht, he, hnull, rfl⟩)).trans hγ, hh.trans hhom, hinj⟩

end FiniteErasure


/-- The selected return, with its null excursions removed, has a half-open
injective representative. Every edit is recorded for the regularity argument. -/
private theorem simple_nonnull_return {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) (hf : (coincidencePairs α).Finite)
    (hn : ¬ α.Homotopic (Path.refl x)) :
    ∃ (s t : I) (_hst : s < t) (h : α s = α t) (β : Path (α s) (α s)),
      ¬ (closedSubpath α h).Homotopic (Path.refl _) ∧
      Relation.ReflTransGen NullErasure (closedSubpath α h) β ∧
      β.Homotopic (closedSubpath α h) ∧ InjOn β {u : I | u < 1} := by
  obtain ⟨s, t, hst, h, hn', hm⟩ := shortest_nonnull_return α hf hn
  let δ := closedSubpath α h
  let ρ := Icc.convexComb s t
  have hρ : StrictMono ρ := by
    intro a b hab
    have hst' : (s : ℝ) < t := hst
    have hab' : (a : ℝ) < b := hab
    change (1 - (a : ℝ)) * (s : ℝ) + (a : ℝ) * (t : ℝ) <
      (1 - (b : ℝ)) * (s : ℝ) + (b : ℝ) * (t : ℝ)
    nlinarith [mul_pos (sub_pos.mpr hst') (sub_pos.mpr hab')]
  have hfin : (coincidencePairs δ).Finite := by
    let k := Prod.map ρ ρ
    have hk : Injective k := fun a b hh =>
      Prod.ext (hρ.injective (congrArg Prod.fst hh)) (hρ.injective (congrArg Prod.snd hh))
    have hsubset : k '' coincidencePairs δ ⊆ coincidencePairs α := by
      rintro _ ⟨⟨a, b⟩, ⟨hab, he⟩, rfl⟩
      exact ⟨hρ hab, he⟩
    exact (hf.subset hsubset).of_finite_image hk.injOn
  have hnull : ProperReturnsNull δ := by
    intro a b hab hp he
    have ha : s ≤ ρ a := by simpa [ρ] using hρ.monotone (show 0 ≤ a from a.property.1)
    have hb : ρ b ≤ t := by simpa [ρ] using hρ.monotone (show b ≤ 1 from b.property.2)
    have hproper : s < ρ a ∨ ρ b < t := hp.imp
      (fun h => by simpa [ρ] using hρ h) (fun h => by simpa [ρ] using hρ h)
    have hh := hm (ρ a) (ρ b) ha hb (hρ hab) hproper he
    have hp' : closedSubpath δ he = closedSubpath α (s := ρ a) (t := ρ b) he := by
      apply Path.ext
      funext v
      change α (ρ (Icc.convexComb a b v)) = α (Icc.convexComb (ρ a) (ρ b) v)
      congr 1
      apply Subtype.ext
      simp only [ρ, Icc.coe_convexComb]
      ring
    rwa [hp']
  obtain ⟨β, hb, hh, hi⟩ := finite_null_erasures δ hn' hnull hfin
  exact ⟨s, t, hst, h, β, hn', hb, hh, hi⟩


section AffineTrace

/-- A side is followed with positive affine speed in the original parameter. -/
private def AffineSide (f : I → Plane) (c : ℝ → Plane) (r : I) (left : Bool) : Prop :=
  ∃ a v ε : ℝ, 0 < v ∧ 0 < ε ∧
    ∀ u : I, |(u : ℝ) - r| < ε → (if left then u ≤ r else r ≤ u) →
      f u = c (a + v * ((u : ℝ) - r))

private def AffineTrace (f : I → Plane) (c : ℝ → Plane) : Prop :=
  ∀ r : I, (0 < r → AffineSide f c r true) ∧ (r < 1 → AffineSide f c r false)

private theorem AffineSide.reparam {f g : I → Plane} {c : ℝ → Plane} {r s : I} {side : Bool}
    (h : AffineSide f c s side) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hrep : ∀ u : I, |(u : ℝ) - r| < ε → (if side then u ≤ r else r ≤ u) →
      ∃ q : I, (q : ℝ) = (s : ℝ) + k * ((u : ℝ) - r) ∧ g u = f q) :
    AffineSide g c r side := by
  obtain ⟨a, v, δ, hv, hδ, hf⟩ := h
  refine ⟨a, v * k, min ε (δ / k), mul_pos hv hk, lt_min hε (div_pos hδ hk), ?_⟩
  intro u hu hs
  obtain ⟨q, hq, hg⟩ := hrep u (lt_of_lt_of_le hu (min_le_left _ _)) hs
  have hnear : |(q : ℝ) - s| < δ := by
    have hh := (lt_div_iff₀ hk).mp (lt_of_lt_of_le hu (min_le_right _ _))
    rw [hq, add_sub_cancel_left, abs_mul, abs_of_pos hk, mul_comm]
    exact hh
  have hside : if side then q ≤ s else s ≤ q := by
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · change (r : ℝ) ≤ u at hs
      change (s : ℝ) ≤ q
      rw [hq]
      linarith [mul_nonneg hk.le (sub_nonneg.mpr hs)]
    · change (u : ℝ) ≤ r at hs
      change (q : ℝ) ≤ s
      rw [hq]
      linarith [mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hs)]
  rw [hg, hf q hnear hside, hq, add_sub_cancel_left, mul_assoc]

private theorem use_erase_left {s t u : I} (hu : u ≤ midpoint) :
    (erasedParameter s t u : ℝ) = 2 * (s : ℝ) * (u : ℝ) :=
  erasedParameter_left hu

private theorem use_erase_right {X : Type*} [TopologicalSpace X] {x : X}
    (α : Path x x) {s t u : I} (h : α s = α t) (hu : midpoint ≤ u) :
    ∃ q : I, (q : ℝ) = (t : ℝ) + (2 * (u : ℝ) - 1) * (1 - (t : ℝ)) ∧
      eraseBasedReturn α h u = α q := by
  rcases hu.eq_or_lt with heq | hlt
  · subst u
    refine ⟨t, ?_, ?_⟩
    · change (t : ℝ) = (t : ℝ) + (2 * (1 / 2) - 1) * (1 - (t : ℝ))
      ring
    · rw [eraseBasedReturn_apply, erasedParameter_midpoint, h]
  · exact ⟨erasedParameter s t u, erasedParameter_right hlt, eraseBasedReturn_apply α h u⟩

private theorem affineTrace_erase {X : Type*} [TopologicalSpace X] {x : X}
    {α : Path x x} {f : X → Plane} {c : ℝ → Plane}
    (hc : AffineTrace (f ∘ α) c) {s t : I} (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (h : α s = α t) : AffineTrace (f ∘ eraseBasedReturn α h) c := by
  have hmon := erasedParameter_strictMono hs hst ht
  have hs' : (0 : ℝ) < s := hs
  have ht' : (t : ℝ) < 1 := ht
  have kL : 0 < 2 * (s : ℝ) := by positivity
  have kR : 0 < 2 * (1 - (t : ℝ)) := by linarith
  have hLeft (r : I) (hr : r ≤ midpoint) (side : Bool) (ε : ℝ) (hε : 0 < ε)
      (hside : ∀ u : I, |(u : ℝ) - r| < ε → (if side then u ≤ r else r ≤ u) →
        u ≤ midpoint)
      (hg : AffineSide (f ∘ α) c (erasedParameter s t r) side) :
      AffineSide (f ∘ eraseBasedReturn α h) c r side := by
    apply hg.reparam kL hε
    intro u hu hd
    refine ⟨erasedParameter s t u, ?_, congrArg f (eraseBasedReturn_apply α h u)⟩
    rw [use_erase_left (hside u hu hd), use_erase_left hr]
    ring
  have hRight (r : I) (hr : midpoint ≤ r) (side : Bool) (ε : ℝ) (hε : 0 < ε)
      (hside : ∀ u : I, |(u : ℝ) - r| < ε → (if side then u ≤ r else r ≤ u) →
        midpoint ≤ u)
      (q : I) (hq : (q : ℝ) = (t : ℝ) + (2 * (r : ℝ) - 1) * (1 - (t : ℝ)))
      (hg : AffineSide (f ∘ α) c q side) :
      AffineSide (f ∘ eraseBasedReturn α h) c r side := by
    apply hg.reparam kR hε
    intro u hu hd
    obtain ⟨v, hv, hv'⟩ := use_erase_right α h (hside u hu hd)
    refine ⟨v, ?_, congrArg f hv'⟩
    rw [hv, hq]
    ring
  intro r
  have h0 (h : 0 < r) : 0 < erasedParameter s t r := erasedParameter_zero s t ▸ hmon h
  have h1 (h : r < 1) : erasedParameter s t r < 1 := erasedParameter_one s t ▸ hmon h
  constructor
  · intro hr
    by_cases hl : r ≤ midpoint
    · exact hLeft r hl true 1 zero_lt_one (fun _ _ hu => hu.trans hl) ((hc _).1 (h0 hr))
    · have hlt : (1 / 2 : ℝ) < r := lt_of_not_ge hl
      refine hRight r (lt_of_not_ge hl).le true ((r : ℝ) - 1 / 2) (by linarith)
        ?_ _ (erasedParameter_right hlt) ((hc _).1 (h0 hr))
      intro u hu _
      change (1 / 2 : ℝ) ≤ u
      exact (show (1 / 2 : ℝ) < u by linarith [(abs_lt.mp hu).1]).le
  · intro hr
    rcases lt_trichotomy r midpoint with hl | he | hgt
    · have hl' : (r : ℝ) < 1 / 2 := hl
      refine hLeft r hl.le false (1 / 2 - (r : ℝ)) (by linarith) ?_ ((hc _).2 (h1 hr))
      intro u hu _
      change (u : ℝ) ≤ 1 / 2
      linarith [(abs_lt.mp hu).2]
    · subst r
      refine hRight midpoint le_rfl false 1 zero_lt_one (fun _ _ hu => hu) t ?_ ((hc t).2 ht)
      change (t : ℝ) = (t : ℝ) + (2 * (1 / 2) - 1) * (1 - (t : ℝ))
      ring
    · exact hRight r hgt.le false 1 zero_lt_one (fun _ _ hu => hgt.le.trans hu)
        _ (erasedParameter_right hgt) ((hc _).2 (h1 hr))

private theorem affineTrace_after_null_erasures {X : Type*} [TopologicalSpace X] {x : X}
    {α β : Path x x} {f : X → Plane} {c : ℝ → Plane}
    (h : Relation.ReflTransGen NullErasure α β)
    (hc : AffineTrace (f ∘ α) c) : AffineTrace (f ∘ β) c := by
  induction h with
  | refl => exact hc
  | tail _ hs ih =>
    obtain ⟨s, t, hs, hst, ht, h, _, rfl⟩ := hs
    exact affineTrace_erase ih hs hst ht h

end AffineTrace


section SplicedTangents

open Filter Topology
open scoped ContDiff
open P202.SurfaceRegionConstruction.BoundaryCycles

private def RegularPair (f : ℝ → Plane) (a b : ℝ) : Prop :=
  ∃ (δ : ℝ) (l r : ℝ → Plane), 0 < δ ∧
    ContDiffOn ℝ ∞ l (Ioo (a - δ) (a + δ)) ∧
    ContDiffOn ℝ ∞ r (Ioo (b - δ) (b + δ)) ∧
    EqOn l f (Icc (a - δ) a) ∧ EqOn r f (Icc b (b + δ)) ∧
    deriv l a ≠ 0 ∧ deriv r b ≠ 0 ∧
    NormedSpace.normalize (deriv l a) ≠ -NormedSpace.normalize (deriv r b)

private theorem regularPair_of_generalPosition {c : C(ParameterCircle, Plane)}
    (hc : GeneralPosition c) {a b : ℝ} (he : realLift c a = realLift c b) :
    RegularPair (realLift c) a b := by
  obtain ⟨⟨J, hsm, hcross⟩, hreg⟩ := hc
  by_cases h : (a : ParameterCircle) = (b : ParameterCircle)
  · obtain ⟨δ, l, r, hδ, hl, hr, hel, her, hnl, hnr, htan⟩ := hreg a
    have hper (x : ℝ) : realLift c (x + (a - b)) = realLift c x := by
      unfold realLift
      congr 1
      rw [AddCircle.coe_add, AddCircle.coe_sub, h, sub_self, add_zero]
    have hder : deriv (fun x => r (x + (a - b))) b = deriv r a := by
      rw [deriv_comp_add_const, show b + (a - b) = a by ring]
    refine ⟨δ, l, fun x => r (x + (a - b)), hδ, hl,
      hr.comp (by fun_prop) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      hel, ?_, hnl, hder.symm ▸ hnr, ?_⟩
    · intro x hx
      exact (her ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans (hper x)
    · simpa only [hder] using htan
  · obtain ⟨ha, hb, hind⟩ := hcross a b h he
    obtain ⟨δ, l, _, hδ, hl, _, hel, _, hnzl, _, _⟩ := hreg a
    obtain ⟨ε, _, r, hε, _, hr, _, her, _, hnzr, _⟩ := hreg b
    have hld := (hl.contDiffAt (isOpen_Ioo.mem_nhds
      (show a ∈ Ioo (a - δ) (a + δ) from ⟨by linarith, by linarith⟩))).differentiableAt (by simp)
    have hrd := (hr.contDiffAt (isOpen_Ioo.mem_nhds
      (show b ∈ Ioo (b - ε) (b + ε) from ⟨by linarith, by linarith⟩))).differentiableAt (by simp)
    have hle : deriv l a = deriv (realLift c) a := by
      apply deriv_eq_of_eventuallyEq_left hld ((hsm a ha).differentiableAt (by simp))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
        (show a - δ < a by linarith))] with x hxa hxδ
      exact hel ⟨hxδ.le, hxa⟩
    have hre : deriv r b = deriv (realLift c) b := by
      apply deriv_eq_of_eventuallyEq_right hrd ((hsm b hb).differentiableAt (by simp))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
        (show b < b + ε by linarith))] with x hxb hxε
      exact her ⟨hxb, hxε.le⟩
    let η := min δ ε
    have hηδ : η ≤ δ := min_le_left _ _
    have hηε : η ≤ ε := min_le_right _ _
    have htan : NormedSpace.normalize (deriv l a) ≠ -NormedSpace.normalize (deriv r b) := by
      intro hnorm
      apply hind (-‖deriv l a‖ / ‖deriv r b‖)
      rw [← hle, ← hre]
      calc
        deriv l a = ‖deriv l a‖ • NormedSpace.normalize (deriv l a) :=
          (NormedSpace.norm_smul_normalize _).symm
        _ = -‖deriv l a‖ • NormedSpace.normalize (deriv r b) := by
          rw [hnorm, smul_neg, neg_smul]
        _ = (-‖deriv l a‖ / ‖deriv r b‖) • deriv r b := by
          simp [NormedSpace.normalize, div_eq_mul_inv, smul_smul]
    exact ⟨η, l, r, lt_min hδ hε, hl.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      hr.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      (show EqOn l (realLift c) (Icc (a - η) a) from
        fun x hx => hel ⟨by linarith [hx.1], hx.2⟩),
      (show EqOn r (realLift c) (Icc b (b + η)) from
        fun x hx => her ⟨hx.1, by linarith [hx.2]⟩), hnzl, hnzr, htan⟩

private theorem regularPair_of_affineSides {γ : C(I, Plane)} {c : C(ParameterCircle, Plane)}
    (hc : GeneralPosition c) {s t : I} (hs : 0 < s) (ht : t < 1)
    (he : γ s = γ t) (hleft : AffineSide γ (realLift c) s true)
    (hright : AffineSide γ (realLift c) t false) :
    RegularPair (IccExtend zero_le_one γ) s t := by
  obtain ⟨a, v, ε, hv, hε, ha⟩ := hleft
  obtain ⟨b, w, ζ, hw, hζ, hb⟩ := hright
  have hcs : γ s = realLift c a := by simpa using ha s (by simpa using hε) le_rfl
  have hct : γ t = realLift c b := by simpa using hb t (by simpa using hζ) le_rfl
  obtain ⟨δ, l, r, hδ, hl, hr, hel, her, hnl, hnr, hnrml⟩ :=
    regularPair_of_generalPosition hc (hcs.symm.trans (he.trans hct))
  let η := min (min ((s : ℝ) / 2) ((1 - (t : ℝ)) / 2))
    (min (min (ε / 2) (ζ / 2)) (min (δ / v) (δ / w)))
  have hs' : 0 < (s : ℝ) := hs
  have ht' : (t : ℝ) < 1 := ht
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs : η ≤ (s : ℝ) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηt : η ≤ (1 - (t : ℝ)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η < ε :=
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hηζ : η < ζ :=
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (by linarith)
  have hηv : η * v ≤ δ :=
    (le_div_iff₀ hv).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηw : η * w ≤ δ :=
    (le_div_iff₀ hw).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd (f : ℝ → Plane) (m p q : ℝ) :
      deriv (fun u => f (p + m * (u - q))) q = m • deriv f p := by
    have heq : (fun u => f (p + m * (u - q))) = fun u => f (m * u + (p - m * q)) := by
      funext u
      congr 1
      ring
    rw [heq]
    calc
      _ = m • deriv (fun x => f (x + (p - m * q))) (m * q) := deriv_comp_mul_left m _ q
      _ = _ := by rw [deriv_comp_add_const, show m * q + (p - m * q) = p by ring]
  refine ⟨η, fun u => l (a + v * (u - s)), fun u => r (b + w * (u - t)), hη,
    hl.comp (by fun_prop) ?_, hr.comp (by fun_prop) ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨by nlinarith [mul_lt_mul_of_pos_left hu.1 hv], by nlinarith [mul_lt_mul_of_pos_left hu.2 hv]⟩
  · intro u hu
    exact ⟨by nlinarith [mul_lt_mul_of_pos_left hu.1 hw], by nlinarith [mul_lt_mul_of_pos_left hu.2 hw]⟩
  · intro u hu
    have hui : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans s.property.2⟩
    rw [IccExtend_of_mem _ _ hui]
    exact (hel ⟨by nlinarith [mul_le_mul_of_nonneg_left hu.1 hv.le],
      by nlinarith [mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr hu.2)]⟩).trans
      (ha ⟨u, hui⟩ (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) hu.2).symm
  · intro u hu
    have hui : u ∈ Icc (0 : ℝ) 1 := ⟨t.property.1.trans hu.1, by linarith [hu.2]⟩
    rw [IccExtend_of_mem _ _ hui]
    exact (her ⟨by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hu.1)],
      by nlinarith [mul_le_mul_of_nonneg_left hu.2 hw.le]⟩).trans
      (hb ⟨u, hui⟩ (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) hu.1).symm
  · rw [hd]
    exact smul_ne_zero hv.ne' hnl
  · rw [hd]
    exact smul_ne_zero hw.ne' hnr
  · simpa only [hd, NormedSpace.normalize_smul_of_pos hv, NormedSpace.normalize_smul_of_pos hw] using hnrml

end SplicedTangents


section ClosingJordan

open Filter Topology
open scoped ContDiff
open P202.SurfaceRegionConstruction.BoundaryCycles

private theorem finite_nonsmooth_joins (f : ℝ → Plane)
    (hjoin : ∀ r ∈ Ioo (0 : ℝ) 1, RegularJoinAt f r) (hclose : RegularClosingGerms f) :
    ∃ J : Finset ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ J → ContDiffAt ℝ ∞ f r := by
  classical
  let B := {r ∈ Ioo (0 : ℝ) 1 | ¬ ContDiffAt ℝ ∞ f r}
  have smoothOn_left {r δ : ℝ} {l : ℝ → Plane}
      (hl : ContDiffOn ℝ ∞ l (Ioo (r - δ) (r + δ)))
      (he : EqOn l f (Icc (r - δ) r)) (hδ : 0 < δ)
      {u : ℝ} (hu : u ∈ Ioo (r - δ) r) : ContDiffAt ℝ ∞ f u := by
    have hsm := hl.contDiffAt (isOpen_Ioo.mem_nhds
      (show u ∈ Ioo (r - δ) (r + δ) from ⟨hu.1, by linarith [hu.2]⟩))
    apply hsm.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with q hq
    exact (he ⟨hq.1.le, hq.2.le⟩).symm
  have smoothOn_right {r δ : ℝ} {l : ℝ → Plane}
      (hl : ContDiffOn ℝ ∞ l (Ioo (r - δ) (r + δ)))
      (he : EqOn l f (Icc r (r + δ))) (hδ : 0 < δ)
      {u : ℝ} (hu : u ∈ Ioo r (r + δ)) : ContDiffAt ℝ ∞ f u := by
    have hsm := hl.contDiffAt (isOpen_Ioo.mem_nhds
      (show u ∈ Ioo (r - δ) (r + δ) from ⟨by linarith [hu.1], hu.2⟩))
    apply hsm.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with q hq
    exact (he ⟨hq.1.le, hq.2.le⟩).symm
  have hnear (r : Icc (0 : ℝ) 1) :
      ∃ O : Set ℝ, IsOpen O ∧ r.val ∈ O ∧ B ∩ O ⊆ {r.val} := by
    by_cases h0 : r.val = 0
    · obtain ⟨δ, l, q, hδ, hl, hq, hel, heq, _, _, _⟩ := hclose
      refine ⟨Iio δ, isOpen_Iio, (show r.val < δ by rw [h0]; exact hδ), ?_⟩
      rintro u ⟨⟨hu, hns⟩, huδ⟩
      have h := smoothOn_right (r := 0) (by simpa using hq) (by simpa using heq)
        hδ (by simpa using And.intro hu.1 huδ : u ∈ Ioo 0 (0 + δ))
      exact (hns h).elim
    · by_cases h1 : r.val = 1
      · obtain ⟨δ, l, q, hδ, hl, hq, hel, heq, _, _, _⟩ := hclose
        refine ⟨Ioi (1 - δ), isOpen_Ioi, ?_, ?_⟩
        · change 1 - δ < r.val
          rw [h1]
          linarith
        · rintro u ⟨⟨hu, hns⟩, huδ⟩
          exact (hns (smoothOn_left hl hel hδ ⟨huδ, hu.2⟩)).elim
      · have hmem : r.val ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne r.property.1 (Ne.symm h0), lt_of_le_of_ne r.property.2 h1⟩
        obtain ⟨δ, l, q, hδ, hl, hq, hel, heq, _, _, _⟩ := hjoin r.val hmem
        refine ⟨Ioo (r.val - δ) (r.val + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
        rintro u ⟨⟨_, hns⟩, hu⟩
        rcases lt_trichotomy u r.val with hlt | he | hgt
        · exact (hns (smoothOn_left hl hel hδ ⟨hu.1, hlt⟩)).elim
        · exact he
        · exact (hns (smoothOn_right hq heq hδ ⟨hgt, hu.2⟩)).elim
  choose O hOopen hOm hOf using hnear
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover O hOopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hOm ⟨x, hx⟩⟩)
  refine ⟨F.image Subtype.val, ?_⟩
  intro r hr hnot
  by_contra hbad
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hF (Ioo_subset_Icc_self hr))
  obtain ⟨hxF, hxO⟩ := mem_iUnion.mp hx
  have he := hOf x ⟨⟨hr, hbad⟩, hxO⟩
  exact hnot (Finset.mem_image.mpr ⟨x, hxF, he.symm⟩)

private theorem regularJordan_of_affineTrace {γ : C(I, Plane)}
    (hclosed : γ 0 = γ 1) (hinj : InjOn γ {u : I | u < 1})
    {c : C(ParameterCircle, Plane)} (hc : GeneralPosition c)
    (hγ : AffineTrace γ (realLift c)) :
    ∃ j : RegularJordanCurve, j.parametrization = closeInterval γ hclosed := by
  have hjoin (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      RegularJoinAt (IccExtend zero_le_one γ) r := by
    let s : I := ⟨r, hr.1.le, hr.2.le⟩
    exact regularPair_of_affineSides hc (s := s) (t := s) hr.1 hr.2 rfl
      ((hγ s).1 hr.1) ((hγ s).2 hr.2)
  have hclose : RegularClosingGerms (IccExtend zero_le_one γ) := by
    have h := regularPair_of_affineSides hc (s := 1) (t := 0) (by norm_num) (by norm_num) hclosed.symm
      ((hγ 1).1 (by norm_num)) ((hγ 0).2 (by norm_num))
    simpa only [RegularPair, RegularClosingGerms, Icc.coe_one, Icc.coe_zero, zero_sub, zero_add] using h
  obtain ⟨J, hJ⟩ := finite_nonsmooth_joins _ hjoin hclose
  have hi : InjOn γ {r : I | (r : ℝ) < 1} := hinj
  exact ⟨regularJordanCurveOfInterval γ hclosed hi J hJ hjoin hclose, rfl⟩

end ClosingJordan


open DiskSpec Topology RegularJordanSpec
open P202.SurfaceRegionConstruction.BoundaryCycles

private theorem regular_return_in_general_position
    (U : Set S) (_hU : IsOpen U) (x : U) (α : Path x x)
    (hn : ¬ α.Homotopic (Path.refl x))
    (hfin : (coincidencePairs α).Finite) (hg : InGeneralPosition U α.toContinuousMap) :
    HasRegularReturn U α := by
  obtain ⟨s, t, hst, h, β, hnon, herase, hhom, hinj⟩ := simple_nonnull_return α hfin hn
  obtain ⟨e, E, c, hE, he, hpole, hc, hα⟩ := hg
  have hfin' (y : U) : e.symm y.val ≠ sphereInfty := by
    intro h
    exact hpole (((e.apply_symm_apply y.val).symm.trans (congrArg e h)) ▸ y.property)
  let f : C(U, Plane) := ⟨fun y => encodeFinite (e.symm y.val), by
    apply jordanComplexCoordinates.symm.continuous.comp'
    apply continuous_iff_continuousAt.mpr
    intro y
    have hcont := (e.symm.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : U → S)))
    have hh := (D12Complex.continuousOn_finiteCoordinate _ (hfin' y)).continuousAt
      (D12Complex.finiteChart_homeomorph.1.mem_nhds (hfin' y))
    exact ContinuousAt.comp' (f := fun z : U => e.symm z.val) hh hcont.continuousAt⟩
  have hdecode (y : U) : e (decodeFinite (f y)) = y.val := by
    change e (decodeFinite (encodeFinite (e.symm y.val))) = y.val
    rw [decode_encode_finite (hfin' y), e.apply_symm_apply]
  have hf : Injective f := fun y z h => Subtype.ext (by rw [← hdecode y, ← hdecode z, h])
  have hcoord (r : I) : f (α r) = realLift c (r : ℝ) := by
    apply jordanComplexCoordinates.injective
    apply finite_isOpenEmbedding.injective
    apply e.injective
    exact (hdecode (α r)).trans (hα r)
  have htrace : AffineTrace (f ∘ closedSubpath α h) (realLift c) := by
    intro r
    have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hst
    have hrep (u : I) :
        f (closedSubpath α h u) = realLift c ((Icc.convexComb s t r : ℝ) +
          ((t : ℝ) - s) * ((u : ℝ) - r)) := by
      change f (α (Icc.convexComb s t u)) = _
      rw [hcoord]
      congr 1
      simp only [Icc.coe_convexComb]
      ring
    exact ⟨fun _ => ⟨_, _, 1, hpos, one_pos, fun u _ _ => hrep u⟩,
      fun _ => ⟨_, _, 1, hpos, one_pos, fun u _ _ => hrep u⟩⟩
  have htr := affineTrace_after_null_erasures herase htrace
  have hbclosed : β 0 = β 1 := β.source.trans β.target.symm
  let d := f.comp β.toContinuousMap
  have hdclosed : d 0 = d 1 := congrArg f hbclosed
  have hinjd : InjOn d {u : I | u < 1} := fun _ ha _ hb h => hinj ha hb (hf h)
  obtain ⟨j, hj⟩ := regularJordan_of_affineTrace hdclosed hinjd hc htr
  let γ := closeInterval β.toContinuousMap hbclosed
  have hbase : α s = γ 0 := by
    have hγ := closeInterval_apply β.toContinuousMap hbclosed 0
    rw [show ((↑(0 : I) : ℝ) : ParameterCircle) = 0 by simp] at hγ
    exact β.source.symm.trans hγ.symm
  have hβγ : (domainCirclePath γ).cast hbase hbase = β := by
    apply Path.ext
    funext u
    exact closeInterval_apply β.toContinuousMap hbclosed u
  refine ⟨s, t, hst, h, γ, hbase, e, E, j, hnon, ?_, hE, he, ?_⟩
  · rwa [hβγ]
  · intro r
    let z := AddCircle.equivIco (1 : ℝ) 0 r
    let u : I := ⟨z, z.property.1, by simpa using z.property.2.le⟩
    have hu : ((u : ℝ) : ParameterCircle) = r := AddCircle.coe_equivIco
    rw [← hu, hj, closeInterval_apply, closeInterval_apply]
    exact (hdecode (β u)).symm

/-- A non-null general-position based loop in a spherical domain with at
least three omissions opens in a finite tower of connected unbranched
holomorphic covers by spherical domains with at least three omissions. -/
theorem separateLoop : separateLoop_type :=
  separateLoop_of_regular_returns regular_return_in_general_position
    inGeneralPosition_of_closed_lift

section PolygonalSeparation

open Filter
open scoped ContDiff

private def polygonDirection {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) : Plane :=
  (n : ℝ) • jordanComplexCoordinates.symm (v i.succ - v i.castSucc)

private def polygonAffine {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n)
    (w t x : ℝ) : Plane :=
  (x - t) • polygonDirection v i +
    jordanComplexCoordinates.symm (AffineMap.lineMap (v i.castSucc) (v i.succ) w)

private theorem polygonAffine_eq {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n)
    (w t x : ℝ) :
    polygonAffine v i w t x = jordanComplexCoordinates.symm
      (AffineMap.lineMap (v i.castSucc) (v i.succ) (w + (n : ℝ) * (x - t))) := by
  simp only [polygonAffine, polygonDirection, AffineMap.lineMap_apply_module', map_add,
    map_smul, add_smul, smul_smul]
  rw [mul_comm (x - t)]
  abel

private theorem polygonAffine_smooth {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) (w t : ℝ) :
    ContDiff ℝ ∞ (polygonAffine v i w t) := by
  unfold polygonAffine
  fun_prop

private theorem polygonAffine_deriv {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) (w t x : ℝ) :
    deriv (polygonAffine v i w t) x = polygonDirection v i := by
  exact ((((hasDerivAt_id' x).sub_const t).smul_const (polygonDirection v i)).add_const
    _).deriv.trans (one_smul ℝ _)

private theorem polygonal_nontrivial_edges {U : Set ℂ} {u : U} {q : Path u u} {n : ℕ}
    {v : Fin (n + 1) → ℂ} (hp : LoopModelsSpec.Polygonal q v)
    (hg : LoopModelsSpec.GeneralPosition v) (hf : (coincidencePairs q).Finite) :
    ∀ i : Fin n, v i.castSucc ≠ v i.succ := by
  -- A one-edge closed polygon is constant and has infinitely many coincidences.
  have hn : 1 < n := by
    by_contra! h
    have hn : n = 1 := by have := hp.1; omega
    subst n
    have hq (t : I) : q t = u := by
      apply Subtype.ext
      have h := hp.2.2.2 (0 : Fin 1) t (by simpa using t.property.1)
        (by simpa using t.property.2)
      simpa [show (0 : Fin 1).castSucc = (0 : Fin 2) by decide,
        show (0 : Fin 1).succ = Fin.last 1 by decide, hp.2.1,
        show v (1 : Fin 2) = (u : ℂ) from hp.2.2.1,
        AffineMap.lineMap_same] using h
    let f : Set.Iio (1 : I) → I × I := fun t => (t.val, 1)
    have hfi : Injective f := fun a b h => Subtype.ext (congrArg Prod.fst h)
    have hsub : range f ⊆ coincidencePairs q := by
      rintro _ ⟨t, rfl⟩
      exact ⟨t.property, (hq _).trans (hq _).symm⟩
    have hInf : (Set.Iio (1 : I)).Infinite := by
      have hI : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
      apply Set.Infinite.of_image Subtype.val
      apply hI.mono
      intro t ht
      exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht.2, rfl⟩
    have : Finite (range f) := (hf.subset hsub).to_subtype
    exact hInf (Set.finite_coe_iff.mp (Finite.of_injective (fun t =>
      (⟨f t, Set.mem_range_self t⟩ : range f)) (fun _ _ h => hfi (congrArg Subtype.val h))))
  intro i he
  by_cases hi : i.val + 1 < n
  · let j : Fin n := ⟨i.val + 1, hi⟩
    have hj : j.castSucc = i.succ := Fin.ext rfl
    have hij := hg.1 (show v i.castSucc = v j.castSucc by rw [hj]; exact he)
    have hh := congrArg Fin.val hij
    dsimp [j] at hh
    omega
  · have hs : i.succ = Fin.last n := Fin.ext (by change i.val + 1 = n; omega)
    let j : Fin n := ⟨0, hp.1⟩
    have hj : j.castSucc = 0 := Fin.ext rfl
    have hij := hg.1 (show v i.castSucc = v j.castSucc by
      rw [he, hs, hj, hp.2.1, hp.2.2.1])
    have hh := congrArg Fin.val hij
    dsimp [j] at hh
    omega

private theorem polygonal_cell {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∃ i : Fin n, (i : ℝ) ≤ (n : ℝ) * r ∧ (n : ℝ) * r < (i : ℝ) + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let a := (n : ℝ) * r
  have ha : 0 ≤ a := mul_nonneg hn'.le hr.1
  have hb : a < n := by simpa [a] using mul_lt_mul_of_pos_left hr.2 hn'
  have hk : ((⌊a⌋₊ : ℕ) : ℝ) < n := (Nat.floor_le ha).trans_lt hb
  exact ⟨⟨⌊a⌋₊, by exact_mod_cast hk⟩, Nat.floor_le ha, Nat.lt_floor_add_one a⟩

private theorem polygonal_regularJoin {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hn : (0 : ℝ) < n) (hg : LoopModelsSpec.GeneralPosition v)
    (hd : ∀ i, polygonDirection v i ≠ 0) {f : ℝ → Plane} {t b w : ℝ} {j i : Fin n}
    (hb : b ∈ Ioc (0 : ℝ) 1) (hw : w ∈ Ico (0 : ℝ) 1)
    (hl : ∀ x : ℝ, b + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1 →
      polygonAffine v j b t x = f x)
    (hr : ∀ x : ℝ, w + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1 →
      polygonAffine v i w t x = f x) : RegularJoinAt f t := by
  let δ := min b (1 - w) / (n : ℝ)
  have hδ : 0 < δ := div_pos (lt_min hb.1 (sub_pos.mpr hw.2)) hn
  have hδl : (n : ℝ) * δ ≤ b := by
    dsimp [δ]
    rw [mul_div_cancel₀ _ hn.ne']
    exact min_le_left _ _
  have hδr : (n : ℝ) * δ ≤ 1 - w := by
    dsimp [δ]
    rw [mul_div_cancel₀ _ hn.ne']
    exact min_le_right _ _
  let l := polygonAffine v j b t
  let a := polygonAffine v i w t
  have hL (x : ℝ) (hx : x ∈ Icc (t - δ) t) :
      b + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2, hb.2]
  have hR (x : ℝ) (hx : x ∈ Icc t (t + δ)) :
      w + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [hx.1, hw.1]
    · nlinarith [hx.2]
  have hdL : deriv l t = polygonDirection v j := polygonAffine_deriv _ _ _ _ _
  have hdR : deriv a t = polygonDirection v i := polygonAffine_deriv _ _ _ _ _
  refine ⟨δ, l, a, hδ, (polygonAffine_smooth _ _ _ _).contDiffOn,
    (polygonAffine_smooth _ _ _ _).contDiffOn, fun x hx => hl x (hL x hx),
    fun x hx => hr x (hR x hx), hdL.symm ▸ hd j, hdR.symm ▸ hd i, ?_⟩
  rw [hdL, hdR]
  intro htan
  let dl := polygonDirection v j
  let dr := polygonDirection v i
  have hne : j ≠ i := by
    intro heq
    rw [heq] at htan
    apply hd i
    apply (NormedSpace.normalize_eq_zero_iff _).mp
    let z := NormedSpace.normalize (polygonDirection v i)
    have hz : z + z = 0 := calc
      z + z = -z + z := congrArg (· + z) htan
      _ = 0 := neg_add_cancel z
    rw [← two_smul ℝ z] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  let k := ‖dl‖ / ‖dr‖
  have hk : 0 < k := div_pos (norm_pos_iff.mpr (hd j)) (norm_pos_iff.mpr (hd i))
  have hdir : dl = (-k) • dr := calc
    dl = ‖dl‖ • NormedSpace.normalize dl := (NormedSpace.norm_smul_normalize _).symm
    _ = (-k) • dr := by
      rw [show NormedSpace.normalize dl = -NormedSpace.normalize dr from htan]
      simp [NormedSpace.normalize, k, div_eq_mul_inv, smul_smul, neg_smul]
  -- Opposite tangents make a second point common to the two incident segments.
  let ε := min δ (δ / k)
  have hε : 0 < ε := lt_min hδ (div_pos hδ hk)
  have hεl : t - ε ∈ Icc (t - δ) t := ⟨by linarith [min_le_left δ (δ / k)], by linarith⟩
  have hεk : ε * k ≤ δ := (le_div_iff₀ hk).mp (min_le_right _ _)
  have hεr : t + ε * k ∈ Icc t (t + δ) := ⟨by linarith [mul_pos hε hk], by linarith⟩
  have hlt : t ∈ Icc (t - δ) t := ⟨by linarith, le_rfl⟩
  have hrt' : t ∈ Icc t (t + δ) := ⟨le_rfl, by linarith⟩
  have hbase : l t = a t := (hl t (hL t hlt)).trans (hr t (hR t hrt')).symm
  have hL' (x : ℝ) : l x = (x - t) • dl + l t := by simp [l, dl, polygonAffine]
  have hR' (x : ℝ) : a x = (x - t) • dr + a t := by simp [a, dr, polygonAffine]
  have hpoint : l (t - ε) = a (t + ε * k) := by
    rw [hL', hR', hbase, hdir, smul_smul]
    congr 2
    ring
  have mem (e : Fin n) (w x : ℝ) (hx : w + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1) :
      jordanComplexCoordinates (polygonAffine v e w t x) ∈ LoopModelsSpec.edge v e := by
    rw [polygonAffine_eq, ContinuousLinearEquiv.apply_symm_apply]
    exact lineMap_mem_segment ℝ _ _ hx
  have hh := hg.2.1 j i hne
    (show jordanComplexCoordinates (l (t - ε)) ∈ _ ∩ _ from
      ⟨mem j b _ (hL _ hεl), hpoint.symm ▸ mem i w _ (hR _ hεr)⟩)
    (show jordanComplexCoordinates (l t) ∈ _ ∩ _ from
      ⟨mem j b _ (hL _ hlt), hbase.symm ▸ mem i w _ (hR _ hrt')⟩)
  have hh' := jordanComplexCoordinates.injective hh
  rw [hL'] at hh'
  have hz : (t - ε - t) • dl = 0 := add_right_cancel (hh'.trans (zero_add _).symm)
  exact hd j ((smul_eq_zero.mp hz).resolve_left (by linarith))

private theorem realLift_polygonal {U : Set ℂ} {u : U} {q : Path u u} {n : ℕ}
    {v : Fin (n + 1) → ℂ} (hp : LoopModelsSpec.Polygonal q v)
    (hg : LoopModelsSpec.GeneralPosition v) (hf : (coincidencePairs q).Finite) :
    ∃ c : C(ParameterCircle, Plane), GeneralPosition c ∧
      ∀ t : I, jordanComplexCoordinates (realLift c (t : ℝ)) = (q t : ℂ) := by
  classical
  let γ : C(I, Plane) := ⟨fun t => jordanComplexCoordinates.symm (q t : ℂ),
    jordanComplexCoordinates.symm.continuous.comp (continuous_subtype_val.comp q.continuous)⟩
  have hγ : γ 0 = γ 1 := congrArg (fun y : U => jordanComplexCoordinates.symm (y : ℂ))
    (q.source.trans q.target.symm)
  let c := closeInterval γ hγ
  have hq (t : I) : realLift c (t : ℝ) = jordanComplexCoordinates.symm (q t : ℂ) :=
    closeInterval_apply γ hγ t
  refine ⟨c, ?_, fun t => by rw [hq, ContinuousLinearEquiv.apply_symm_apply]⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast hp.1
  have he (i : Fin n) := polygonal_nontrivial_edges hp hg hf i
  have hd (i : Fin n) : polygonDirection v i ≠ 0 := by
    simp [polygonDirection, hn.ne', sub_eq_zero, Ne.symm (he i)]
  have hcell (i : Fin n) (t r : ℝ) (hr : (r : ParameterCircle) = (t : ParameterCircle))
      (x : ℝ) (hx : (n : ℝ) * (r + (x - t)) - (i : ℝ) ∈ Icc (0 : ℝ) 1) :
      polygonAffine v i ((n : ℝ) * r - (i : ℝ)) t x = realLift c x := by
    have hi₀ : (0 : ℝ) ≤ i := by positivity
    have hi₁ : (i : ℝ) + 1 ≤ n := by
      exact_mod_cast (show i.val + 1 ≤ n by omega)
    have hy : r + (x - t) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · apply nonneg_of_mul_nonneg_left _ hn
        linarith [hx.1]
      · apply (mul_le_mul_iff_right₀ hn).mp
        linarith [hx.2]
    have hperiod : ((r + (x - t) : ℝ) : ParameterCircle) = (x : ParameterCircle) := by
      rw [AddCircle.coe_add, AddCircle.coe_sub, hr]
      abel
    let y : I := ⟨r + (x - t), hy⟩
    have hyq := hq y
    change c ((r + (x - t) : ℝ) : ParameterCircle) = _ at hyq
    rw [hperiod] at hyq
    rw [polygonAffine_eq, realLift, hyq, hp.2.2.2 i y]
    · congr 2
      change _ = (n : ℝ) * (r + (x - t)) - (i : ℝ)
      ring
    · change (i : ℝ) ≤ (n : ℝ) * (r + (x - t))
      linarith [hx.1]
    · change (n : ℝ) * (r + (x - t)) ≤ (i : ℝ) + 1
      linarith [hx.2]
  -- Use the half-open representative so each parameter has a right-hand edge.
  let r (t : ℝ) : ℝ := AddCircle.equivIco (1 : ℝ) 0 (t : ParameterCircle)
  have hr (t : ℝ) : r t ∈ Ico (0 : ℝ) 1 := by
    simpa [r] using (AddCircle.equivIco (1 : ℝ) 0 (t : ParameterCircle)).property
  have hrt (t : ℝ) : (r t : ParameterCircle) = (t : ParameterCircle) := AddCircle.coe_equivIco
  choose i hi hj using fun t => polygonal_cell hp.1 (hr t)
  let w (t : ℝ) := (n : ℝ) * r t - (i t : ℝ)
  have hw (t : ℝ) : w t ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hi t), by dsimp [w]; linarith [hj t]⟩
  have hre (t x : ℝ) (hx : w t + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1) :
      polygonAffine v (i t) (w t) t x = realLift c x := by
    apply hcell (i t) t (r t) (hrt t)
    convert hx using 1
    dsimp [w]
    ring
  have hval (t : ℝ) : jordanComplexCoordinates (realLift c t) =
      AffineMap.lineMap (v (i t).castSucc) (v (i t).succ) (w t) := by
    rw [← hre t t (by simpa using Ico_subset_Icc_self (hw t))]
    simp [polygonAffine]
  have hleft (t : ℝ) : ∃ (j : Fin n) (b : ℝ), b ∈ Ioc (0 : ℝ) 1 ∧
      ∀ x : ℝ, b + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1 →
        polygonAffine v j b t x = realLift c x := by
    by_cases h : 0 < w t
    · exact ⟨i t, w t, ⟨h, (hw t).2.le⟩, hre t⟩
    have hzero : w t = 0 := le_antisymm (le_of_not_gt h) (hw t).1
    have hir : (n : ℝ) * r t = (i t : ℝ) := sub_eq_zero.mp hzero
    have aux (j : Fin n) (s : ℝ) (hs : (s : ParameterCircle) = (t : ParameterCircle))
        (he : (n : ℝ) * s - (j : ℝ) = 1) :
        ∀ x : ℝ, 1 + (n : ℝ) * (x - t) ∈ Icc (0 : ℝ) 1 →
          polygonAffine v j 1 t x = realLift c x := by
      intro x hx
      have hEq : (n : ℝ) * (s + (x - t)) - (j : ℝ) = 1 + (n : ℝ) * (x - t) := by
        rw [mul_add, add_sub_right_comm, he]
      have hh := hcell j t s hs x (hEq ▸ hx)
      rwa [he] at hh
    -- At the seam the left germ comes from the last edge, represented at 1.
    by_cases hz : (i t).val = 0
    · let j : Fin n := ⟨n - 1, by omega⟩
      have hrz : r t = 0 := by
        have hz' : (i t : ℝ) = 0 := by exact_mod_cast hz
        exact (mul_eq_zero.mp (hir.trans hz')).resolve_left hn.ne'
      have hj' : (j : ℝ) + 1 = n := by
        exact_mod_cast (show j.val + 1 = n by dsimp [j]; omega)
      refine ⟨j, 1, by norm_num, aux j 1 ?_ (by linarith)⟩
      rw [AddCircle.coe_period, ← hrt t, hrz, AddCircle.coe_zero]
    · let j : Fin n := ⟨(i t).val - 1, by have := (i t).isLt; omega⟩
      have hj' : (j : ℝ) + 1 = (i t : ℝ) := by
        exact_mod_cast (show j.val + 1 = (i t).val by dsimp [j]; omega)
      exact ⟨j, 1, by norm_num, aux j (r t) (hrt t) (by linarith)⟩
  let J : Finset ParameterCircle :=
    Finset.univ.image fun j : Fin n => (((j : ℝ) / (n : ℝ) : ℝ) : ParameterCircle)
  have hJ (t : ℝ) : (t : ParameterCircle) ∉ J ↔ 0 < w t := by
    have hk (j : Fin n) : (j : ℝ) / (n : ℝ) ∈ Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_lt_iff₀ hn).2 ?_⟩
      simp only [one_mul]
      exact_mod_cast j.isLt
    constructor
    · intro h
      apply lt_of_le_of_ne (hw t).1
      intro hz
      apply h
      refine Finset.mem_image.mpr ⟨i t, Finset.mem_univ _, ?_⟩
      have hEq : r t = (i t : ℝ) / (n : ℝ) :=
        (eq_div_iff hn.ne').mpr (by dsimp [w] at hz; linarith [mul_comm (r t) (n : ℝ)])
      rw [← hEq, hrt]
    · intro h ht
      obtain ⟨j, _, hjt⟩ := Finset.mem_image.mp ht
      have hrj : r t = (j : ℝ) / (n : ℝ) := by
        apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
          (by simpa using hr t) (by simpa using hk j)).mp
        exact (hrt t).trans hjt.symm
      have hnj : (n : ℝ) * r t = (j : ℝ) := by rw [hrj]; field_simp
      have h₁ : (i t).val ≤ j.val := by exact_mod_cast ((hi t).trans_eq hnj)
      have h₂ : j.val < (i t).val + 1 := by
        exact_mod_cast (hnj.symm.trans_lt (hj t))
      have hej : j = i t := Fin.ext (by omega)
      exact h.ne' (by dsimp [w]; rw [hnj, hej, sub_self])
  have hgerm (t : ℝ) (ht : 0 < w t) :
      polygonAffine v (i t) (w t) t =ᶠ[𝓝 t] realLift c := by
    have H : Continuous (fun x : ℝ => w t + (n : ℝ) * (x - t)) := by fun_prop
    filter_upwards [H.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds
      (show w t + (n : ℝ) * (t - t) ∈ Ioo (0 : ℝ) 1 by
        simpa using And.intro ht (hw t).2))] with x hx
    exact hre t x (Ioo_subset_Icc_self hx)
  have hedge (t : ℝ) (ht : 0 < w t) :
      jordanComplexCoordinates (realLift c t) ∈ LoopModelsSpec.edgeInterior v (i t) := by
    rw [hval, LoopModelsSpec.edgeInterior, openSegment_eq_image_lineMap]
    exact ⟨w t, ⟨ht, (hw t).2⟩, rfl⟩
  refine ⟨⟨J, fun t ht => (polygonAffine_smooth v (i t) (w t) t).contDiffAt.congr_of_eventuallyEq
    (hgerm t ((hJ t).mp ht)).symm, ?_⟩, ?_⟩
  · intro s t hst h
    have hv : jordanComplexCoordinates (realLift c s) =
        jordanComplexCoordinates (realLift c t) := congrArg jordanComplexCoordinates h
    have vertex (p : ℝ) (hz : ¬ 0 < w p) :
        jordanComplexCoordinates (realLift c p) = v (i p).castSucc := by
      rw [hval, le_antisymm (le_of_not_gt hz) (hw p).1, AffineMap.lineMap_apply_zero]
    have off (p q : ℝ) (hne : (p : ParameterCircle) ≠ (q : ParameterCircle))
        (heq : jordanComplexCoordinates (realLift c p) =
          jordanComplexCoordinates (realLift c q)) : 0 < w p := by
      by_contra hz
      by_cases hq' : 0 < w q
      · exact hg.2.2.1 (i q) (i p).castSucc (vertex p hz ▸ heq ▸ hedge q hq')
      · have hij := hg.1 ((vertex p hz).symm.trans (heq.trans (vertex q hq')))
        have he' : r p = r q := by
          have h₁ := le_antisymm (le_of_not_gt hz) (hw p).1
          have h₂ := le_antisymm (le_of_not_gt hq') (hw q).1
          dsimp [w] at h₁ h₂
          rw [hij] at h₁
          exact mul_left_cancel₀ hn.ne' (by linarith)
        exact hne (by rw [← hrt p, ← hrt q, he'])
    have hs := off s t hst hv
    have ht := off t s hst.symm hv.symm
    have hij : i s ≠ i t := by
      intro heq
      have hh := (hval s).symm.trans (hv.trans (hval t))
      rw [← heq] at hh
      have hh' := AffineMap.lineMap_injective ℝ (he (i s)) hh
      have he' : r s = r t := by
        dsimp [w] at hh'
        rw [heq] at hh'
        exact mul_left_cancel₀ hn.ne' (by linarith)
      exact hst (by rw [← hrt s, ← hrt t, he'])
    refine ⟨(hJ s).mpr hs, (hJ t).mpr ht, ?_⟩
    intro a ha
    rw [← (hgerm s hs).deriv_eq, ← (hgerm t ht).deriv_eq,
      polygonAffine_deriv, polygonAffine_deriv] at ha
    have hvec := congrArg jordanComplexCoordinates ha
    simp only [polygonDirection, map_smul, ContinuousLinearEquiv.apply_symm_apply] at hvec
    have hdir : v (i s).succ - v (i s).castSucc =
        a • (v (i t).succ - v (i t).castSucc) := by
      rw [smul_comm a (n : ℝ)] at hvec
      exact smul_right_injective ℂ hn.ne' hvec
    apply hg.2.2.2.1 (i s) (i t) _ hij (hedge s hs) (hv.symm ▸ hedge t ht)
    rw [hdir]
    simp [LoopModelsSpec.determinant, Complex.real_smul]
    ring
  · intro t
    obtain ⟨j, b, hb, hl⟩ := hleft t
    exact polygonal_regularJoin hn hg hd hb (hw t) hl (hre t)

/-- A general-position polygon in an omitted-point chart opens in a finite
tower, with the lift taken along the original parametrized loop. -/
theorem separatePolygonalLoop : separatePolygonalLoop_type := by
  intro U hU hc hthree u α hnon e E hE he hinfty x q n v hp hg hf hpath
  obtain ⟨c, hgen, hq⟩ := realLift_polygonal hp hg hf
  refine separateLoop U hU hc hthree u α hnon (hf.subset ?_)
    ⟨e, E, c, hE, he, hinfty, hgen, fun t => by rw [hq, hpath]⟩
  rintro ⟨s, t⟩ ⟨hst, heq⟩
  refine ⟨hst, Subtype.ext ?_⟩
  have h := congrArg Subtype.val heq
  rw [hpath s, hpath t] at h
  exact finite_isOpenEmbedding.injective (e.injective h)

end PolygonalSeparation

end YeChenII
