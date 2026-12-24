import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Annulus
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClAnnulusdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
import Mathlib.Topology.Algebra.Module.Cardinality
import Batteries.Tactic.OpenPrivate

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
open D12Complex (SphereCoordinate sphereCoordinate HolomorphicGermAt)

noncomputable section

namespace YeChenII

open AnnulusSpec GermSpec
open ClRotationSpec (roundAnnulus)
open private analytic_germ holomorphic_restrict holomorphic_id chart_open
  chart_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private fatouComponent_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents

private theorem holomorphic_congr_on {M N : Model} {A : Set M.Point} {f g : M.Point → N.Point}
    (hf : Holomorphic (M := M) (N := N) A f) (he : EqOn f g A) :
    Holomorphic (M := M) (N := N) A g := by
  obtain ⟨ho, hf⟩ := (Germs.holomorphic_iff A f).mp hf
  refine (Germs.holomorphic_iff A g).mpr ⟨ho, fun x hx => ?_⟩
  have he' : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (ho.mem_nhds hx) he
  refine ⟨(hf x hx).1.congr he', fun c d hc hd => ?_⟩
  have hc' := (chart c).left_inv hc
  have he'' : coordinateMap c d f =ᶠ[𝓝 (chart c x)] coordinateMap c d g := by
    have hct := (chart c).map_source hc
    have h := (chart_inverse_continuous (M := M) c hct).eventually
      (show ∀ᶠ y in 𝓝 ((chart c).symm (chart c x)), f y = g y from hc'.symm ▸ he')
    exact h.mono fun _ hy => congrArg (chart d) hy
  exact analytic_germ.mpr ((analytic_germ.mp ((hf x hx).2 c d hc
    (by rwa [he hx]))).congr he'')

private theorem rat_iterate_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f n) := by
  change Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[n])
  induction n with
  | zero => exact holomorphic_id
  | succ n ih =>
    rw [iterate_succ']
    exact Germs.holomorphic_comp ih (rat_holomorphic f) (fun _ _ => mem_univ _)

private theorem rat_iterate_apply_add {d : ℕ} (f : Rat d) (j k : ℕ) (x : S) :
    RatdefsSpec.ratIterate f (j + k) x = RatdefsSpec.ratIterate f j (RatdefsSpec.ratIterate f k x) :=
  iterate_add_apply _ j k x

private theorem rat_iterate_image_add {d : ℕ} (f : Rat d) (j k : ℕ) (U : Set S) :
    RatdefsSpec.ratIterate f (j + k) '' U = RatdefsSpec.ratIterate f j '' (RatdefsSpec.ratIterate f k '' U) := by
  rw [image_image]
  exact congrArg (fun F : S → S => F '' U) (funext (rat_iterate_apply_add f j k))

private theorem rat_iterate_fatou {d : ℕ} (f : Rat d) {x : S} (hx : x ∈ DynSpec.fatouSet f) (n : ℕ) :
    RatdefsSpec.ratIterate f n x ∈ DynSpec.fatouSet f := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h : RatdefsSpec.ratIterate f n x ∈ f.val ⁻¹' DynSpec.fatouSet f := by rwa [fatouSet_preimage]
    change (f.val^[n+1]) x ∈ DynSpec.fatouSet f
    rw [iterate_succ_apply']
    exact h

private theorem rat_iterate_fatou_image {d : ℕ} (f : Rat d) {x : S} (hx : x ∈ DynSpec.fatouSet f)
    (n : ℕ) :
    RatdefsSpec.ratIterate f n '' DynSpec.fatouComponent f x = DynSpec.fatouComponent f (RatdefsSpec.ratIterate f n x) := by
  induction n with
  | zero => exact image_id _
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, rat_iterate_image_add, ih, rat_iterate_apply_add]
    exact ((fatouComponent_proper f (rat_iterate_fatou f hx n)).1.choose.image_subset).antisymm
      (fatouComponent_proper f (rat_iterate_fatou f hx n)).2

private theorem annulus_mul_mem {r R : ℝ} {a z : ℂ} (ha : ‖a‖ = 1)
    (hz : z ∈ roundAnnulus r R) : a * z ∈ roundAnnulus r R := by
  change r < ‖a * z‖ ∧ ‖a * z‖ < R
  rw [norm_mul, ha, one_mul]
  exact hz

private theorem annulus_mul_holomorphic {r R : ℝ} (a : ℂ) :
    Holomorphic (M := .plane) (N := .plane) (roundAnnulus r R) (fun z => a * z) := by
  change DiskSpec.HolomorphicOn _ _
  exact ⟨(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const),
    fun z _ => (differentiableAt_const _).mul differentiableAt_id⟩

private def cyclePhase {m : ℕ} (j : Fin m) (lambda : ℂ) : ℂ :=
  if j.val + 1 = m then lambda else 1

private theorem cyclePhase_norm {m : ℕ} (j : Fin m) {lambda : ℂ} (hl : ‖lambda‖ = 1) :
    ‖cyclePhase j lambda‖ = 1 := by
  unfold cyclePhase
  split <;> simp_all

private theorem cycle_forward {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : ClAnnulusdefsSpec.IsRotationAnnulusChart f U m r R φ ψ lambda) (j : Fin m)
    {z : ℂ} (hz : z ∈ roundAnnulus r R) :
    f.val (ClAnnulusdefsSpec.annulusCycleChart f φ j z) =
      ClAnnulusdefsSpec.annulusCycleChart f φ (ClAnnulusdefsSpec.annulusCycleNext j) (cyclePhase j lambda * z) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hrot⟩
  change f.val (RatdefsSpec.ratIterate f j.val (φ z)) =
    RatdefsSpec.ratIterate f ((j.val + 1) % m) (φ (cyclePhase j lambda * z))
  have he : f.val (RatdefsSpec.ratIterate f j.val (φ z)) =
      RatdefsSpec.ratIterate f (j.val + 1) (φ z) := (iterate_succ_apply' f.val j.val (φ z)).symm
  rw [he]
  change RatdefsSpec.ratIterate f (j.val + 1) (φ z) = _
  unfold cyclePhase
  split
  · rename_i hj
    rw [hj, Nat.mod_self]
    exact hrot z hz
  · rename_i hj
    rw [Nat.mod_eq_of_lt (show j.val + 1 < m by have := j.isLt; omega), one_mul]

private theorem cycle_chart_image {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : ClAnnulusdefsSpec.IsRotationAnnulusChart f U m r R φ ψ lambda) (j : Fin m) :
    ClAnnulusdefsSpec.annulusCycleDomain f φ r R j = RatdefsSpec.ratIterate f j.val '' U := by
  have hφ : φ '' roundAnnulus r R = U := h.2.2.2.2.2.1.image_subset.antisymm
    (fun y hy => ⟨ψ y, h.2.2.2.2.2.2.1 hy, h.2.2.2.2.2.2.2.1.2 hy⟩)
  change (RatdefsSpec.ratIterate f j.val ∘ φ) '' roundAnnulus r R = _
  exact (image_image (f := φ) (g := RatdefsSpec.ratIterate f j.val) (roundAnnulus r R)).symm.trans (congrArg _ hφ)

private theorem cycle_fatou {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : ClAnnulusdefsSpec.IsRotationAnnulusChart f U m r R φ ψ lambda) {a : S} (ha : a ∈ U) (j : Fin m) :
    a ∈ DynSpec.fatouSet f ∧ ClAnnulusdefsSpec.annulusCycleDomain f φ r R j =
      DynSpec.fatouComponent f (RatdefsSpec.ratIterate f j.val a) := by
  obtain ⟨b, _, hb⟩ := h.1.1
  have ha' : a ∈ DynSpec.fatouComponent f b := hb ▸ ha
  have hF : a ∈ DynSpec.fatouSet f := connectedComponentIn_subset _ _ ha'
  exact ⟨hF, by
    have he : DynSpec.fatouComponent f b = DynSpec.fatouComponent f a :=
      connectedComponentIn_eq ha'
    rw [cycle_chart_image h, hb, he, rat_iterate_fatou_image f hF]⟩

theorem annulusCycle_conformal : annulusCycle_conformal_type := by
  classical
  intro d m f U r R φ ψ lambda h
  obtain ⟨a, ha, hU⟩ := h.1.1
  have haU : a ∈ U := hU.symm ▸ mem_connectedComponentIn ha
  let A := roundAnnulus r R
  let V := ClAnnulusdefsSpec.annulusCycleDomain (m := m) f φ r R
  let F := ClAnnulusdefsSpec.annulusCycleChart (m := m) f φ
  let H := ClAnnulusdefsSpec.annulusCycleInverse (m := m) f φ r R
  have hVo (j : Fin m) : IsOpen (V j) := by
    change IsOpen (ClAnnulusdefsSpec.annulusCycleDomain f φ r R j)
    rw [(cycle_fatou h haU j).2]
    exact fatouComponent_open f _
  have hF (j : Fin m) : Holomorphic (M := .plane) (N := .sphere) A (F j) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) h.2.2.2.1 (rat_iterate_holomorphic f j.val) (fun _ _ => mem_univ _)
  have hmap (j : Fin m) : MapsTo (F j) A (V j) := mapsTo_image _ _
  have hl : ‖lambda‖ = 1 := h.2.2.2.2.2.2.2.2.1
  have hl0 : lambda ≠ 0 := by
    intro he
    simp [he] at hl
  have hlinv : ‖lambda⁻¹‖ = 1 := by rw [norm_inv, hl, inv_one]
  have hcharts (j : Fin m) : Holomorphic (M := .sphere) (N := .plane) (V j) (H j) ∧
      MapsTo (H j) (V j) A ∧ InvOn (H j) (F j) A (V j) := by
    let K : S → ℂ := fun w => lambda⁻¹ * ψ (RatdefsSpec.ratIterate f (m - j.val) w)
    have hKleft : LeftInvOn K (F j) A := by
      intro z hz
      have hz' := annulus_mul_mem hl hz
      have he : RatdefsSpec.ratIterate f (m - j.val) (F j z) = φ (lambda * z) := by
        change RatdefsSpec.ratIterate f (m - j.val) (RatdefsSpec.ratIterate f j.val (φ z)) = _
        rw [← rat_iterate_apply_add, Nat.sub_add_cancel j.isLt.le]
        exact h.2.2.2.2.2.2.2.2.2.2 z hz
      change lambda⁻¹ * ψ (RatdefsSpec.ratIterate f (m - j.val) (F j z)) = z
      rw [he, h.2.2.2.2.2.2.2.1.1 hz']
      field_simp
    have hinj := hKleft.injOn
    have hhleft : LeftInvOn (H j) (F j) A := hinj.leftInvOn_invFunOn
    have hhe : EqOn K (H j) (V j) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hKleft hz).trans (hhleft hz).symm
    have hu : MapsTo (RatdefsSpec.ratIterate f (m - j.val)) (V j) U := by
      change MapsTo _ (ClAnnulusdefsSpec.annulusCycleDomain f φ r R j) U
      rw [mapsTo_iff_image_subset, cycle_chart_image h, ← rat_iterate_image_add,
        Nat.sub_add_cancel j.isLt.le, h.1.2.2.1]
    have hK : Holomorphic (M := .sphere) (N := .plane) (V j) K := by
      have hi := holomorphic_restrict (rat_iterate_holomorphic f (m - j.val)) (hVo j)
        (subset_univ _)
      have hcomp := Germs.holomorphic_comp (P := .plane) hi h.2.2.2.2.1 hu
      exact Germs.holomorphic_comp hcomp (annulus_mul_holomorphic lambda⁻¹)
        (h.2.2.2.2.2.2.1.comp hu)
    exact ⟨holomorphic_congr_on hK hhe, by
      rintro _ ⟨z, hz, rfl⟩
      change H j (F j z) ∈ A
      rwa [hhleft hz],
      hhleft, by rintro _ ⟨z, hz, rfl⟩; change F j (H j (F j z)) = F j z; rw [hhleft hz]⟩
  refine ⟨?_, fun j => ?_⟩
  · suffices hdis : ∀ j k : Fin m, j < k → Disjoint (V j) (V k) by
      intro j k hjk
      rcases lt_or_gt_of_ne hjk with hk | hk
      · exact hdis j k hk
      · exact (hdis k j hk).symm
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    have he : V j = V k := by
      have h1 : V j = DynSpec.fatouComponent f (RatdefsSpec.ratIterate f j.val a) :=
        (cycle_fatou h haU j).2
      have h2 : V k = DynSpec.fatouComponent f (RatdefsSpec.ratIterate f k.val a) :=
        (cycle_fatou h haU k).2
      have hxj' : x ∈ DynSpec.fatouComponent f (RatdefsSpec.ratIterate f j.val a) := h1 ▸ hxj
      have hxk' : x ∈ DynSpec.fatouComponent f (RatdefsSpec.ratIterate f k.val a) := h2 ▸ hxk
      exact h1.trans ((connectedComponentIn_eq hxj').trans
        ((connectedComponentIn_eq hxk').symm.trans h2.symm))
    have hVi (i : Fin m) : V i = RatdefsSpec.ratIterate f i.val '' U := cycle_chart_image h i
    have hei := congrArg (fun W : Set S => RatdefsSpec.ratIterate f (m - j.val) '' W) he
    rw [hVi j, hVi k, ← rat_iterate_image_add,
      ← rat_iterate_image_add, Nat.sub_add_cancel j.isLt.le, h.1.2.2.1] at hei
    have hnk : m - j.val + k.val = (k.val - j.val) + m := by
      have := j.isLt
      have : j.val < k.val := hjk
      omega
    rw [hnk, rat_iterate_image_add, h.1.2.2.1] at hei
    exact h.1.2.2.2 _ (Nat.sub_pos_of_lt hjk) (lt_of_le_of_lt (Nat.sub_le ..) k.isLt) hei.symm
  · refine ⟨fun b hb => (cycle_fatou h hb j).2, hF j, (hcharts j).1, hmap j,
      (hcharts j).2.1, (hcharts j).2.2,
      holomorphic_restrict (M := .sphere) (N := .sphere) (rat_holomorphic f) (hVo j) (subset_univ _), ?_⟩
    let k := ClAnnulusdefsSpec.annulusCycleNext j
    let a := cyclePhase j lambda
    have han : ‖a‖ = 1 := cyclePhase_norm j hl
    have hai : ‖a⁻¹‖ = 1 := by rw [norm_inv, han, inv_one]
    have ha0 : a ≠ 0 := by intro he; simp [he] at han
    have haH : ∀ {z : ℂ}, z ∈ A → a⁻¹ * z ∈ A := fun {_} hz => annulus_mul_mem hai hz
    let g : S → S := fun w => F j (a⁻¹ * H k w)
    have hgo : Holomorphic (M := .sphere) (N := .sphere) (V k) g :=
      Germs.holomorphic_comp
        (Germs.holomorphic_comp (hcharts k).1 (annulus_mul_holomorphic a⁻¹) (hcharts k).2.1)
        (hF j) (fun _ hw => haH ((hcharts k).2.1 hw))
    refine ⟨g, hgo, ?_, fun _ hw => hmap j (haH ((hcharts k).2.1 hw)), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [cycle_forward h j hz]
      exact hmap k (annulus_mul_mem han hz)
    · rintro _ ⟨z, hz, rfl⟩
      change F j (a⁻¹ * H k (f.val (F j z))) = _
      rw [cycle_forward h j hz, (hcharts k).2.2.1 (annulus_mul_mem han hz)]
      congr 1
      field_simp
    · rintro _ ⟨z, hz, rfl⟩
      change f.val (F j (a⁻¹ * H k (F k z))) = _
      rw [(hcharts k).2.2.1 hz, cycle_forward h j (haH hz)]
      apply congrArg (F k)
      change a * (a⁻¹ * z) = z
      field_simp

private theorem rat_nonconstant_on_sphere {d : ℕ} (f : Rat d) :
    ComponentwiseNonconstant (univ : Set S) f.val := by
  apply Proper.sphere_componentwiseNonconstant
  by_contra! h
  exact rat_nonconstant f ⟨f.val sphereInfty, funext fun x => h x sphereInfty⟩

private theorem sphere_subset_annulus {r R s : ℝ} (hrs : r < s) (hsR : s < R) :
    Metric.sphere (0 : ℂ) s ⊆ roundAnnulus r R := by
  intro z hz
  have he : ‖z‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  change r < ‖z‖ ∧ ‖z‖ < R
  rw [he]
  exact ⟨hrs, hsR⟩

theorem annulusContourRadius_exists : annulusContourRadius_exists_type := by
  intro d m f U r R φ ψ lambda h
  let B := f.val '' criticalSet univ f.val
  have hB : B.Countable :=
    ((Germs.discrete_critical (M := .sphere) (N := .sphere) (rat_holomorphic f) (rat_nonconstant_on_sphere f)).2 :
      (criticalSet univ f.val).Countable).image _
  let bad : Set ℝ := ⋃ j : Fin m, (fun w => ‖ClAnnulusdefsSpec.annulusCycleInverse f φ r R j w‖) '' B
  have hbad : bad.Countable := countable_iUnion fun _ => hB.image _
  obtain ⟨s, hs, hsbad⟩ := (hbad.dense_compl (𝕜 := ℝ)).inter_open_nonempty (Ioo r R) isOpen_Ioo
    (nonempty_Ioo.mpr h.2.2.1)
  refine ⟨s, hs.1, hs.2, fun j => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hv
  have he : ‖z‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hinv := (annulusCycle_conformal h).2 j |>.2.2.2.2.2.1.1
  apply hsbad
  refine mem_iUnion.mpr ⟨j, _, hv, ?_⟩

  exact (congrArg norm (hinv (sphere_subset_annulus hs.1 hs.2 hz))).trans he

open private coordinate_deriv_comp from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem plane_chart_analytic {A : Set ℂ} {F : ℂ → S}
    (hF : Holomorphic (M := .plane) (N := .sphere) A F) {z : ℂ} (hz : z ∈ A)
    {c : SphereCoordinate} (hc : F z ∈ (sphereCoordinate c).source) :
    AnalyticAt ℂ (sphereCoordinate c ∘ F) z :=
  analytic_germ.mp (((Germs.holomorphic_iff (M := .plane) (N := .sphere) A F).mp hF).2 z hz |>.2 () c trivial hc)

private theorem biholomorphic_deriv_product {M N : Model} {A : Set M.Point} {B : Set N.Point}
    {F : M.Point → N.Point} {G : N.Point → M.Point}
    (hF : Holomorphic A F) (hG : Holomorphic B G) (hm : MapsTo F A B)
    (hleft : LeftInvOn G F A) {z : M.Point} (hz : z ∈ A)
    {c : M.Chart} {e : N.Chart} (hc : z ∈ (chart c).source) (he : F z ∈ (chart e).source) :
    deriv (coordinateMap e c G) (chart e (F z)) *
      deriv (coordinateMap c e F) (chart c z) = 1 := by
  have hF' := ((Germs.holomorphic_iff (M := M) (N := N) A F).mp hF).2 z hz
  have hG' := ((Germs.holomorphic_iff B G).mp hG).2 (F z) (hm hz)
  have hchain := coordinate_deriv_comp hF'.1 hc he (hF'.2 c e hc he)
    (hG'.2 e c he (by rwa [hleft hz]))
  rw [← hchain]
  have heq : coordinateMap c c (G ∘ F) =ᶠ[𝓝 (chart c z)] id := by
    have ht := (chart c).map_source hc
    have ho := ((Germs.holomorphic_iff (M := M) (N := N) A F).mp hF).1
    have hin : ∀ᶠ w in 𝓝 (chart c z), (chart c).symm w ∈ A :=
      (chart_inverse_continuous (M := M) c ht) (by
        rw [(chart c).left_inv hc]
        exact ho.mem_nhds hz)
    have htar : ∀ᶠ w in 𝓝 (chart c z), w ∈ (chart c).target := by
      cases M
      · exact Eventually.of_forall fun _ => trivial
      · exact Eventually.of_forall fun w => by cases c <;> exact mem_univ w
    filter_upwards [hin, htar] with w hw hwt
    change chart c (G (F ((chart c).symm w))) = w
    rw [hleft hw, (chart c).right_inv hwt]
  rw [heq.deriv_eq, deriv_id]

private theorem plane_chart_deriv_ne_zero {A : Set ℂ} {B : Set S} {F : ℂ → S} {G : S → ℂ}
    (hF : Holomorphic (M := .plane) (N := .sphere) A F)
    (hG : Holomorphic (M := .sphere) (N := .plane) B G) (hm : MapsTo F A B)
    (hleft : LeftInvOn G F A) {z : ℂ} (hz : z ∈ A)
    {c : SphereCoordinate} (hc : F z ∈ (sphereCoordinate c).source) :
    deriv (sphereCoordinate c ∘ F) z ≠ 0 := by
  have h := biholomorphic_deriv_product hF hG hm hleft hz (c := ()) (e := c) trivial hc
  exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)

private theorem analytic_circle_area {A : Set ℂ} {F : ℂ → S} {s : ℝ}
    (hF : Holomorphic (M := .plane) (N := .sphere) A F)
    (hA : Metric.sphere 0 s ⊆ A) :
    sphericalArea (F '' Metric.sphere 0 s) = 0 := by
  let D := Metric.sphere (0 : ℂ) s
  let E := D ∩ F ⁻¹' (sphereCoordinate .finite).source
  have hc : ContinuousOn F D := fun z hz =>
    (((Germs.holomorphic_iff (M := .plane) (N := .sphere) A F).mp hF).2 z (hA hz)).1.continuousWithinAt
  have hmeas : MeasurableSet (F '' D) := ((isCompact_sphere (0 : ℂ) s).image_of_continuousOn hc).isClosed.measurableSet
  have hpre : sphereFinite ⁻¹' (F '' D) = (sphereCoordinate .finite ∘ F) '' E := by
    ext w
    constructor
    · rintro ⟨z, hz, he⟩
      have hc' : F z ∈ (sphereCoordinate .finite).source := by
        rw [show F z = sphereFinite w from he]
        exact OnePoint.coe_ne_infty w
      exact ⟨z, ⟨hz, hc'⟩, congrArg (sphereCoordinate .finite) he⟩
    · rintro ⟨z, ⟨hz, hc'⟩, rfl⟩
      exact ⟨z, hz, ((sphereCoordinate .finite).left_inv hc').symm⟩
  have hn : volume E = 0 :=
    measure_mono_null inter_subset_left (MeasureTheory.Measure.addHaar_sphere volume _ _)
  have hd : DifferentiableOn ℝ (sphereCoordinate .finite ∘ F) E := fun z hz =>
    ((plane_chart_analytic hF (hA hz.1) (c := .finite) hz.2).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have hnull := MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd hn
  rw [show sphericalArea = Measure.map sphereFinite
      (volume.withDensity fun z => ENNReal.ofReal ((DiskSpec.sphericalDensity z) ^ 2)) from rfl,
    Measure.map_apply D12Complex.continuous_sphereFinite.measurable hmeas,
    withDensity_apply _ (D12Complex.continuous_sphereFinite.measurable hmeas)]
  exact setLIntegral_measure_zero _ _ (hpre.symm ▸ hnull)

theorem annulusContours_geometry : annulusContours_geometry_type := by
  intro d m f U r R s φ ψ lambda h hs
  let A := roundAnnulus r R
  let F := ClAnnulusdefsSpec.annulusCycleChart (m := m) f φ
  let V := ClAnnulusdefsSpec.annulusCycleDomain (m := m) f φ r R
  let C := fun j => ClAnnulusdefsSpec.annulusCircle (F j) s
  have hsub := sphere_subset_annulus hs.1 hs.2.1
  have hs0 := lt_of_le_of_lt h.2.1 hs.1
  have hC (j : Fin m) : C j ⊆ V j := image_mono hsub
  obtain ⟨hdis, hconf⟩ := annulusCycle_conformal h
  refine ⟨fun j k hjk => (hdis hjk).mono (hC j) (hC k), fun j => ?_⟩
  obtain ⟨_, hf, hg, hm, _, hi, hrat, g, hgo, hfm, _, hgi⟩ := hconf j
  let k := ClAnnulusdefsSpec.annulusCycleNext j
  let a := cyclePhase j lambda
  have han : ‖a‖ = 1 := cyclePhase_norm j h.2.2.2.2.2.2.2.2.1
  have ha0 : a ≠ 0 := by intro he; simp [he] at han
  have hmul (b : ℂ) (hb : ‖b‖ = 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) s) :
      b * z ∈ Metric.sphere (0 : ℂ) s := by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_mul, hb, one_mul] using hz
  refine ⟨fun z hz => (hf.2 z (hsub hz)).1.continuousWithinAt, hi.1.injOn.mono hsub, ?_,
    analytic_circle_area hf hsub, ?_, hs.2.2 j, ?_, ?_⟩
  · intro t c hc
    have hz := hsub (circleMap_mem_sphere 0 hs0.le t)
    have hA := plane_chart_analytic hf hz hc
    have hne := plane_chart_deriv_ne_zero hf hg hm hi.1 hz hc
    refine ⟨(hA.restrictScalars (𝕜 := ℝ)).comp (analyticOnNhd_circleMap 0 s (u := univ) t (mem_univ t)), ?_⟩
    have hd := hA.differentiableAt.hasDerivAt.scomp t (hasDerivAt_circleMap 0 s t)
    exact hd.deriv.trans_ne (mul_ne_zero (by
      exact (deriv_circleMap (0 : ℂ) s t) ▸ deriv_circleMap_ne_zero (c := 0) (θ := t) hs0.ne') hne)
  · refine disjoint_left.mpr fun x hx hxc => ?_
    have hmem := hC j hx
    have hc := Germs.chart_valid .sphere x
    have he := Germs.chart_valid .sphere (f.val x)
    have hprod := biholomorphic_deriv_product (M := .sphere) (N := .sphere) hrat hgo hfm hgi.1 hmem hc he
    have hder := (Germs.derivative_order (M := .sphere) (N := .sphere) _ _ (rat_holomorphic f)
      (rat_nonconstant_on_sphere f) (mem_univ x) hc he).2.mp hxc
    rw [hder, mul_zero] at hprod
    exact zero_ne_one hprod
  · refine ⟨?_, hgi.1.injOn.mono (hC j), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨a * z, hmul a han hz, (cycle_forward h j (hsub hz)).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := hmul a⁻¹ (by rw [norm_inv, han, inv_one]) hz
      refine ⟨F j (a⁻¹ * z), ⟨a⁻¹ * z, hz', rfl⟩, ?_⟩
      rw [cycle_forward h j (hsub hz')]
      apply congrArg (F k)
      change a * (a⁻¹ * z) = z
      field_simp
  · refine ⟨a.arg, fun t => ?_⟩
    have he : Complex.exp ((a.arg : ℂ) * Complex.I) = a := by
      simpa [han] using Complex.norm_mul_exp_arg_mul_I a
    have ht : a * circleMap 0 s t = circleMap 0 s (t + a.arg) := by
      conv_lhs => rw [← he]
      simp only [circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    change f.val (F j (circleMap 0 s t)) = F k (circleMap 0 s (t + a.arg))
    rw [cycle_forward h j (hsub (circleMap_mem_sphere 0 hs0.le t)), ht]

open private finiteCoordinate_inv_reciprocal stored_coefficient from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

theorem annulusContour_integrand_chart : annulusContour_integrand_chart_type := by
  classical
  intro A V F hF hV q X z hz c hc
  dsimp only
  let ω := ClQuadSpec.sphereQuadraticContract q X
  have hd := plane_chart_analytic hF hz hc
  have hstore (p : V) := stored_coefficient ω p
  have hs : ∀ p : S, DegreeDefsSpec.degreeCoordinate p = sphereDifferentialChart p := fun _ => rfl
  cases c
  · have hne : F z ≠ sphereInfty := hc
    have hchart : DegreeDefsSpec.degreeCoordinate (F z) = .finite := by
      simp [DegreeDefsSpec.degreeCoordinate, hne]
    have he := hstore ⟨F z, hV hz⟩
    rw [← hs, hchart] at he
    rw [hchart]
    exact congrArg (fun x => x * _) he.symm
  · rcases D12Complex.sphere_eq_infty_or_finite (F z) with h | ⟨w, h⟩
    · have hchart : DegreeDefsSpec.degreeCoordinate (F z) = .reciprocal := by
        simp [DegreeDefsSpec.degreeCoordinate, h]
      have he := hstore ⟨F z, hV hz⟩
      rw [← hs, hchart] at he
      rw [hchart]
      exact congrArg (fun x => x * _) he.symm
    · let P := sphereCoordinate .reciprocal ∘ F
      have hw : w ≠ 0 := fun he => hc (mem_singleton_iff.mpr (h.trans (congrArg sphereFinite he)))
      have hP : P z ≠ 0 := by change sphereCoordinate .reciprocal (F z) ≠ 0; rw [h]; exact inv_ne_zero hw
      have hchart : DegreeDefsSpec.degreeCoordinate (F z) = .finite := by
        have hn : F z ≠ DiskSpec.sphereInfty := by rw [h]; exact OnePoint.coe_ne_infty w
        simp [DegreeDefsSpec.degreeCoordinate, hn]
      have hcomp : (sphereCoordinate .finite ∘ F) = Inv.inv ∘ P :=
        funext fun u => finiteCoordinate_inv_reciprocal (F u)
      have hsymm := (sphereCoordinate .reciprocal).left_inv hc
      change ω.coefficient ⟨F z, hV hz⟩ * _ = ClQuadSpec.sphereDifferentialIn .reciprocal ω (P z) * _
      have hmem : (sphereCoordinate .reciprocal).symm (P z) ∈ V := hsymm.symm ▸ hV hz
      rw [hchart, hcomp, deriv_comp z (show DifferentiableAt ℂ (Inv.inv : ℂ → ℂ) (P z) from
          differentiableAt_id.inv hP) hd.differentiableAt,
        (hasDerivAt_inv hP).deriv]
      simp only [ClQuadSpec.sphereDifferentialIn, dite_eq_left hmem,
        ite_eq_right hP, pow_one]
      have he : (⟨(sphereCoordinate .reciprocal).symm (P z), hmem⟩ : V) = ⟨F z, hV hz⟩ :=
        Subtype.ext hsymm
      rw [he]
      ring

private theorem sphere_plane_chart_analytic {V : Set S} {H : S → ℂ}
    (hH : Holomorphic (M := .sphere) (N := .plane) V H) {p : S} (hp : p ∈ V)
    {c : SphereCoordinate} (hc : p ∈ (sphereCoordinate c).source) :
    AnalyticAt ℂ (H ∘ (sphereCoordinate c).symm) (sphereCoordinate c p) :=
  analytic_germ.mp (((Germs.holomorphic_iff (M := .sphere) (N := .plane) V H).mp hH).2 p hp |>.2 c () hc trivial)

private theorem sphere_coordinate_target (c : SphereCoordinate) (z : ℂ) :
    z ∈ (sphereCoordinate c).target := by cases c <;> exact mem_univ z

private theorem logarithmic_square_in_chart {V : Set S} {H : S → ℂ}
    (hH : Holomorphic (M := .sphere) (N := .plane) V H) (c : SphereCoordinate)
    {z : ℂ} (hz : (sphereCoordinate c).symm z ∈ V) :
    let Q : SphereQuadraticDifferential V := ⟨fun p =>
      (deriv (H ∘ (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p.val)).symm)
        (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p.val) p.val) / H p.val) ^ 2⟩
    ClQuadSpec.sphereDifferentialIn c Q z =
      (deriv (H ∘ (sphereCoordinate c).symm) z / H ((sphereCoordinate c).symm z)) ^ 2 := by
  classical
  dsimp only
  let p := (sphereCoordinate c).symm z
  have hcp := (sphereCoordinate c).map_target (sphere_coordinate_target c z)
  have hcoord := (sphereCoordinate c).right_inv (sphere_coordinate_target c z)
  change p ∈ (sphereCoordinate c).source at hcp
  change sphereCoordinate c p = z at hcoord
  simp only [ClQuadSpec.sphereDifferentialIn, dite_eq_left hz]
  cases c
  · have hne : p ≠ sphereInfty := hcp
    change (deriv (H ∘ (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p)).symm)
      (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) / H p) ^ 2 * 1 ^ 2 = _
    rw [show DegreeDefsSpec.degreeCoordinate p = .finite by simp [DegreeDefsSpec.degreeCoordinate, hne],
      hcoord, one_pow, mul_one]
  · by_cases hz0 : z = 0
    · have hp : p = DiskSpec.sphereInfty := by
        dsimp [p]
        rw [hz0]
        exact D12Complex.infinityParametrization_zero
      change (deriv (H ∘ (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p)).symm)
        (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) / H p) ^ 2 *
        (if z = 0 then 1 else -(z ^ 2)⁻¹) ^ 2 = _
      rw [show DegreeDefsSpec.degreeCoordinate p = .reciprocal by simp [DegreeDefsSpec.degreeCoordinate, hp],
        hcoord, ite_eq_left hz0, one_pow, mul_one]
    · have hp : p = sphereFinite z⁻¹ := D12Complex.infinityParametrization_ne_zero z hz0
      have hne : p ≠ sphereInfty := by rw [hp]; exact OnePoint.coe_ne_infty _
      have hf : p ∈ (sphereCoordinate .finite).source := hne
      have hK := (sphere_plane_chart_analytic hH hz hf).differentiableAt
      have he : H ∘ (sphereCoordinate .reciprocal).symm =ᶠ[𝓝 z]
          (H ∘ (sphereCoordinate .finite).symm) ∘ Inv.inv := by
        filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hz0] with w hw
        exact congrArg H (D12Complex.infinityParametrization_ne_zero w hw)
      have hac : sphereCoordinate .finite p = z⁻¹ := by rw [hp]; rfl
      rw [hac] at hK
      change (deriv (H ∘ (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p)).symm)
        (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) / H p) ^ 2 *
        (if z = 0 then 1 else -(z ^ 2)⁻¹) ^ 2 = _
      rw [show DegreeDefsSpec.degreeCoordinate p = .finite by
          simp [DegreeDefsSpec.degreeCoordinate, hne],
        hac, ite_eq_right hz0, he.deriv_eq,
        deriv_comp z hK (differentiableAt_id.inv hz0), (hasDerivAt_inv hz0).deriv]
      change _ = (deriv (H ∘ (sphereCoordinate .finite).symm) z⁻¹ *
        (-(z ^ 2)⁻¹) / H p) ^ 2
      ring

theorem annulusQuadratic_invariant : annulusQuadratic_invariant_type := by
  classical
  intro d m f U r R φ ψ lambda h j
  let A := roundAnnulus r R
  let V := ClAnnulusdefsSpec.annulusCycleDomain (m := m) f φ r R
  let F := ClAnnulusdefsSpec.annulusCycleChart (m := m) f φ
  let H := ClAnnulusdefsSpec.annulusCycleInverse (m := m) f φ r R
  let Q := ClAnnulusdefsSpec.annulusCycleQuadratic (m := m) f φ r R
  let k := ClAnnulusdefsSpec.annulusCycleNext j
  let a := cyclePhase j lambda
  have han : ‖a‖ = 1 := cyclePhase_norm j h.2.2.2.2.2.2.2.2.1
  have ha0 : a ≠ 0 := by intro he; simp [he] at han
  obtain ⟨_, hc⟩ := annulusCycle_conformal h
  have hH (i : Fin m) : Holomorphic (M := .sphere) (N := .plane) (V i) (H i) :=
    (hc i).2.2.1
  have hmem (i : Fin m) {p : S} (hp : p ∈ V i) : H i p ∈ A := (hc i).2.2.2.2.1 hp
  have hne (i : Fin m) {p : S} (hp : p ∈ V i) : H i p ≠ 0 := by
    have hpos : 0 < ‖H i p‖ := h.2.1.trans_lt (hmem i hp).1
    exact norm_pos_iff.mp hpos
  have hform (i : Fin m) (c : SphereCoordinate) {z : ℂ}
      (hz : (sphereCoordinate c).symm z ∈ V i) :
      ClQuadSpec.sphereDifferentialIn c (Q i) z =
        (deriv (H i ∘ (sphereCoordinate c).symm) z / H i ((sphereCoordinate c).symm z)) ^ 2 :=
    logarithmic_square_in_chart (hH i) c hz
  refine ⟨?_, ?_, ?_⟩
  · intro c
    have ho := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) (V j) (H j)).mp (hH j)).1
    have hopen : IsOpen ((sphereCoordinate c).symm ⁻¹' V j) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact (chart_inverse_continuous (M := .sphere) c (sphere_coordinate_target c z)) (ho.mem_nhds hz)
    refine ⟨hopen, fun z hz => ?_⟩
    have ha := sphere_plane_chart_analytic (hH j) hz
      ((sphereCoordinate c).map_target (sphere_coordinate_target c z))
    rw [(sphereCoordinate c).right_inv (sphere_coordinate_target c z)] at ha
    exact (((ha.deriv.div ha (hne j hz)).pow 2).congr <|
      Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw => (hform j c hw).symm).differentiableAt
  · intro p
    let c := DegreeDefsSpec.degreeCoordinate p.val
    have hd : p.val ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere p.val
    have hprod := biholomorphic_deriv_product (hH j) (hc j).2.1
      (hc j).2.2.2.2.1 (hc j).2.2.2.2.2.1.2 p.property (e := ()) hd trivial
    exact pow_ne_zero 2 (div_ne_zero (right_ne_zero_of_mul (hprod.trans_ne one_ne_zero))
      (hne j p.property))
  · have heq : EqOn (H k ∘ f.val) (fun p => a * H j p) (V j) := by
      rintro _ ⟨z, hz, rfl⟩
      change H k (f.val (F j z)) = a * H j (F j z)
      have h1 : H k (F k (a * z)) = a * z := (hc k).2.2.2.2.2.1.1 (annulus_mul_mem han hz)
      have h2 : H j (F j z) = z := (hc j).2.2.2.2.2.1.1 hz
      rw [show f.val (F j z) = F k (a * z) from cycle_forward h j hz, h1, h2]
    change ClQuadSpec.sphereQuadraticPull (U := V j) f.val (Q k) = Q j
    suffices hcoeff : (ClQuadSpec.sphereQuadraticPull (U := V j) f.val (Q k)).coefficient =
        (Q j).coefficient by
      generalize ClQuadSpec.sphereQuadraticPull (U := V j) f.val (Q k) = q₁ at *
      generalize Q j = q₂ at *
      cases q₁; cases q₂
      congr
    funext p
    let c := DegreeDefsSpec.degreeCoordinate p.val
    let e := DegreeDefsSpec.degreeCoordinate (f.val p.val)
    have hp := p.property
    have hpf : f.val p.val ∈ V k := by
      obtain ⟨g, _, hmap, _, _⟩ := (hc j).2.2.2.2.2.2.2
      exact hmap hp
    have hcs : p.val ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere _
    have hes : f.val p.val ∈ (sphereCoordinate e).source := Germs.chart_valid .sphere _
    have hc' := (sphereCoordinate c).left_inv hcs
    have he' := (sphereCoordinate e).left_inv hes
    have hF := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp (rat_holomorphic f)).2 p.val (mem_univ _)
    have hHp := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) (V k) (H k)).mp (hH k)).2 _ hpf
    have hd := coordinate_deriv_comp hF.1 hcs hes (hF.2 c e hcs hes) (hHp.2 e () hes trivial)
    have ho := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) (V j) (H j)).mp (hH j)).1
    have hger : (H k ∘ f.val ∘ (sphereCoordinate c).symm) =ᶠ[𝓝 (sphereCoordinate c p.val)]
        (fun z => a * H j ((sphereCoordinate c).symm z)) := by
      have hin : ∀ᶠ z in 𝓝 (sphereCoordinate c p.val), (sphereCoordinate c).symm z ∈ V j :=
        (chart_inverse_continuous (M := .sphere) c ((sphereCoordinate c).map_source hcs))
          (by change V j ∈ 𝓝 ((sphereCoordinate c).symm (sphereCoordinate c p.val))
              rw [hc']
              exact ho.mem_nhds hp)
      exact hin.mono fun _ hz => heq hz
    change deriv (H k ∘ f.val ∘ (sphereCoordinate c).symm) (sphereCoordinate c p.val) = _ at hd
    rw [hger.deriv_eq] at hd
    have hdC := deriv_const_mul a (sphere_plane_chart_analytic (hH j) hp hcs).differentiableAt
    change deriv (fun z => a * H j ((sphereCoordinate c).symm z)) (sphereCoordinate c p.val) = _ at hdC
    rw [hdC] at hd
    change a * _ = deriv (H k ∘ (sphereCoordinate e).symm) (sphereCoordinate e (f.val p.val)) *
      deriv (coordinateMap (M := .sphere) (N := .sphere) c e f.val) (sphereCoordinate c p.val) at hd
    have hcoef := hform k e (show (sphereCoordinate e).symm (sphereCoordinate e (f.val p.val)) ∈ V k by rwa [he'])
    rw [he'] at hcoef
    change ClQuadSpec.planeSphereQuadraticPull (f.val ∘ (sphereCoordinate c).symm)
      (Q k) (sphereCoordinate c p.val) = _
    unfold ClQuadSpec.planeSphereQuadraticPull
    simp only [Function.comp_apply, hc']
    rw [show ClQuadSpec.sphereDifferentialChart (f.val p.val) = e from rfl]
    unfold ClQuadSpec.quadraticPull
    simp only [Function.comp_apply, hc']
    change ClQuadSpec.sphereDifferentialIn e (Q k) (sphereCoordinate e (f.val p.val)) *
      deriv (coordinateMap (M := .sphere) (N := .sphere) c e f.val) (sphereCoordinate c p.val) ^ 2 =
      (deriv (H j ∘ (sphereCoordinate c).symm) (sphereCoordinate c p.val) / H j p.val) ^ 2
    rw [hcoef, show H k (f.val p.val) = a * H j p.val from heq hp]
    rw [← mul_pow, div_mul_eq_mul_div, ← hd]
    field_simp

open private differential_change from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

private theorem rat_chart_deriv_ne_zero {d : ℕ} (f : Rat d) {p : S}
    (hp : p ∉ criticalSet univ f.val) {c e : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) (he : f.val p ∈ (sphereCoordinate e).source) :
    deriv (ClSectionSpec.sphereMapIn f.val c e) (sphereCoordinate c p) ≠ 0 :=
  fun h => hp ((Germs.derivative_order (M := .sphere) (N := .sphere) c e
    (rat_holomorphic f) (rat_nonconstant_on_sphere f) (mem_univ p) hc he).2.mpr h)

private theorem tangentQuotient_in {d : ℕ} (f : Rat d) (Y : ClSectionSpec.SectionAlong f.val)
    {p : S} (hp : p ∉ criticalSet univ f.val) {c e : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) (he : f.val p ∈ (sphereCoordinate e).source) :
    CoefficientSpec.sphereVectorIn c (ClAnnulusdefsSpec.annulusTangentQuotient f Y)
      (sphereCoordinate c p) =
      ClSectionSpec.sectionIn f.val c e Y (sphereCoordinate c p) /
        deriv (ClSectionSpec.sphereMapIn f.val c e) (sphereCoordinate c p) := by
  let X := ClAnnulusdefsSpec.annulusTangentQuotient f Y
  let a := DegreeDefsSpec.degreeCoordinate p
  let b := DegreeDefsSpec.degreeCoordinate (f.val p)
  have h := vectorFieldSection_in X c (sphereCoordinate c p)
  have hv : ClSectionSpec.vectorFieldSection X = fun q => Y q / ClSectionSpec.sphereDifferential f.val q :=
    ClSectionSpec.sphereVectorFieldEquiv.right_inv _
  change ClSectionSpec.sectionIn id c c (ClSectionSpec.vectorFieldSection X) _ =
    CoefficientSpec.sphereVectorIn c X _ at h
  rw [← h, hv]
  have hd := differential_change ((rat_holomorphic f).2 p (mem_univ p)) hc he
  change ClSectionSpec.tangentChange b e (f.val p) * ClSectionSpec.sphereDifferential f.val p =
    _ * ClSectionSpec.tangentChange a c p at hd
  have h₁ := rat_chart_deriv_ne_zero f hp (Germs.chart_valid .sphere p)
    (Germs.chart_valid .sphere (f.val p))
  have h₂ := rat_chart_deriv_ne_zero f hp hc he
  change ClSectionSpec.sphereDifferential f.val p ≠ 0 at h₁
  simp only [ClSectionSpec.sectionIn, ClSectionSpec.sectionValueIn, (sphereCoordinate c).left_inv hc,
    id_eq]
  have hy : Y ((sphereCoordinate c).symm (sphereCoordinate c p)) = Y p :=
    congrArg Y ((sphereCoordinate c).left_inv hc)
  rw [hy, ← mul_div_assoc]
  apply (div_eq_div_iff h₁ h₂).mpr
  linear_combination -Y p * hd

private noncomputable def contourIntegrand {V : Set S} (F : ℂ → S)
    (ω : SphereOneForm V) (z : ℂ) : ℂ := by
  classical
  exact if hz : F z ∈ V then ω.coefficient ⟨F z, hz⟩ *
    deriv (sphereCoordinate (DegreeDefsSpec.degreeCoordinate (F z)) ∘ F) z else 0

private theorem contourIntegrand_analytic {d : ℕ} (f : Rat d)
    {A : Set ℂ} {V : Set S} {F : ℂ → S} (hF : PlaneSphereHolomorphicOn A F)
    (hm : MapsTo F A V) {q : SphereQuadraticDifferential V}
    (hq : sphereQuadraticHolomorphic q) (Y : ClSectionSpec.holomorphicSections f.val)
    {z : ℂ} (hz : z ∈ A) (hReg : ∀ᶠ w in 𝓝 z, F w ∉ criticalSet univ f.val) :
    AnalyticAt ℂ (contourIntegrand F (ClQuadSpec.sphereQuadraticContract q
      (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val))) z := by
  let c := DegreeDefsSpec.degreeCoordinate (F z)
  let e := DegreeDefsSpec.degreeCoordinate (f.val (F z))
  let P := sphereCoordinate c ∘ F
  let D := ClSectionSpec.sphereMapIn f.val c e
  let T := ClSectionSpec.sectionIn f.val c e Y.val
  let Q := ClQuadSpec.sphereDifferentialIn c q
  have hc : F z ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere _
  have he : f.val (F z) ∈ (sphereCoordinate e).source := Germs.chart_valid .sphere _
  have hp := plane_chart_analytic hF hz hc
  have hff : ContinuousAt f.val (F z) := ((rat_holomorphic f).2 _ (mem_univ _)).1
  have hcF : ContinuousAt F z := (hF.2 z hz).1
  have hd : AnalyticAt ℂ D (P z) := analytic_germ.mp
    (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp
      (rat_holomorphic f)).2 _ (mem_univ _) |>.2 c e hc he)
  have ht : AnalyticAt ℂ T (P z) := Y.property _ c e hc he
  have hqn : AnalyticAt ℂ Q (P z) :=
    analytic_germ.mp ⟨_, by change (sphereCoordinate c).symm (sphereCoordinate c (F z)) ∈ V
                            rw [(sphereCoordinate c).left_inv hc]
                            exact hm hz, hq c⟩
  have hd0 : deriv D (P z) ≠ 0 := rat_chart_deriv_ne_zero f hReg.self_of_nhds hc he
  refine (((hqn.mul (ht.div hd.deriv hd0)).comp hp).mul hp.deriv).congr ?_
  have hcE : ∀ᶠ w in 𝓝 z, F w ∈ (sphereCoordinate c).source :=
    hcF ((chart_open (M := .sphere) c).mem_nhds hc)
  have heE : ∀ᶠ w in 𝓝 z, f.val (F w) ∈ (sphereCoordinate e).source :=
    (hff.comp hcF) ((chart_open (M := .sphere) e).mem_nhds he)
  filter_upwards [hF.1.mem_nhds hz, hcE, heE, hReg] with w hw hwc hwe hwr
  have hchart := annulusContour_integrand_chart hF hm q
    (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val) hw c hwc
  change (Q (P w) * (T (P w) / deriv D (P w))) * deriv P w = _
  rw [contourIntegrand, dite_eq_left (hm hw), hchart]
  have heq := sphereQuadraticContract_in_chart q (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val) c (P w)
  change ClQuadSpec.sphereDifferentialIn c (ClQuadSpec.sphereQuadraticContract q
    (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val)) (P w) = Q (P w) * _ at heq
  change _ = ClQuadSpec.sphereDifferentialIn c (ClQuadSpec.sphereQuadraticContract q
    (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val)) (P w) * deriv P w
  rw [heq]
  have htq := tangentQuotient_in f Y.val hwr hwc hwe
  change CoefficientSpec.sphereVectorIn c (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val)
    (P w) = T (P w) / deriv D (P w) at htq
  rw [htq]

theorem annulusRotationFunctional_linear : annulusRotationFunctional_linear_type := by
  classical
  intro d m f U r R s φ ψ lambda h hs
  let F := ClAnnulusdefsSpec.annulusCycleChart (m := m) f φ
  let V := ClAnnulusdefsSpec.annulusCycleDomain (m := m) f φ r R
  let Q := ClAnnulusdefsSpec.annulusCycleQuadratic (m := m) f φ r R
  let X := fun Y : ClSectionSpec.holomorphicSections f.val =>
    ClAnnulusdefsSpec.annulusTangentQuotient f Y.val
  let W := fun j Y => contourIntegrand (F j) (ClQuadSpec.sphereQuadraticContract (Q j) (X Y))
  have hsub := sphere_subset_annulus hs.1 hs.2.1
  have hint (j : Fin m) (Y : ClSectionSpec.holomorphicSections f.val) :
      CircleIntegrable (W j Y) 0 s := by
    apply ContinuousOn.circleIntegrable (lt_of_le_of_lt h.2.1 hs.1).le
    intro z hz
    -- Regularity is open in the annular cycle, where f has a holomorphic inverse.
    obtain ⟨g, hg, hfm, _, hi⟩ := (annulusCycle_conformal h).2 j |>.2.2.2.2.2.2.2
    have hf := (annulusCycle_conformal h).2 j |>.2.1
    have hf' := (annulusCycle_conformal h).2 j |>.2.2.2.2.2.2.1
    have hregular : ∀ᶠ w in 𝓝 z, F j w ∉ criticalSet univ f.val := by
      filter_upwards [hf.1.mem_nhds (hsub hz)] with w hw hcrit
      have hp : F j w ∈ V j := ⟨w, hw, rfl⟩
      have hc := Germs.chart_valid .sphere (F j w)
      have he := Germs.chart_valid .sphere (f.val (F j w))
      have hprod := biholomorphic_deriv_product (M := .sphere) (N := .sphere) hf' hg hfm hi.1 hp hc he
      have hd := (Germs.derivative_order (M := .sphere) (N := .sphere) _ _
        (rat_holomorphic f) (rat_nonconstant_on_sphere f) (mem_univ _) hc he).2.mp hcrit
      rw [hd, mul_zero] at hprod
      exact zero_ne_one hprod
    exact (contourIntegrand_analytic f hf (mapsTo_image _ _)
      (annulusQuadratic_invariant h j).1 Y (hsub hz) hregular).continuousAt.continuousWithinAt
  have hAdd (j : Fin m) (Y Z : ClSectionSpec.holomorphicSections f.val) :
      W j (Y + Z) = W j Y + W j Z := by
    funext z
    dsimp [W, contourIntegrand, X]
    split_ifs with hm
    · let p : V j := ⟨F j z, hm⟩
      let A := (Q j).coefficient p
      let D := deriv (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p.val) ∘ F j) z
      have hquot (T : ClSectionSpec.holomorphicSections f.val) :
          ClSectionSpec.vectorFieldSection (X T) p.val =
          T.val p.val / ClSectionSpec.sphereDifferential f.val p.val :=
        congrFun (ClSectionSpec.sphereVectorFieldEquiv.right_inv _) p.val
      change A * ClSectionSpec.vectorFieldSection (X (Y + Z)) p.val * D =
        A * ClSectionSpec.vectorFieldSection (X Y) p.val * D +
          A * ClSectionSpec.vectorFieldSection (X Z) p.val * D
      rw [hquot, hquot, hquot]
      change A * ((Y.val p.val + Z.val p.val) / _) * D = _
      rw [add_div, mul_add, add_mul]
    · exact (zero_add _).symm
  have hSmul (j : Fin m) (a : ℂ) (Y : ClSectionSpec.holomorphicSections f.val) :
      W j (a • Y) = a • W j Y := by
    funext z
    dsimp [W, contourIntegrand, X]
    split_ifs with hm
    · let p : V j := ⟨F j z, hm⟩
      let A := (Q j).coefficient p
      let D := deriv (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p.val) ∘ F j) z
      have hquot (T : ClSectionSpec.holomorphicSections f.val) :
          ClSectionSpec.vectorFieldSection (X T) p.val =
          T.val p.val / ClSectionSpec.sphereDifferential f.val p.val :=
        congrFun (ClSectionSpec.sphereVectorFieldEquiv.right_inv _) p.val
      change A * ClSectionSpec.vectorFieldSection (X (a • Y)) p.val * D =
        a * (A * ClSectionSpec.vectorFieldSection (X Y) p.val * D)
      rw [hquot, hquot]
      change A * ((a * Y.val p.val) / _) * D = _
      rw [mul_div_assoc]
      ring
    · simp
  let a₀ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  let I := fun Y => a₀ * ∑ j : Fin m, circleIntegral (W j Y) 0 s
  change (∀ Y Z, I (Y + Z) = I Y + I Z) ∧ (∀ (a : ℂ) Y, I (a • Y) = a • I Y)
  constructor
  · intro Y Z
    have he (j : Fin m) : circleIntegral (W j Y + W j Z) 0 s =
        circleIntegral (W j Y) 0 s + circleIntegral (W j Z) 0 s :=
      circleIntegral.integral_add (hint j Y) (hint j Z)
    simp only [I, hAdd, he, Finset.sum_add_distrib, mul_add]
  · intro a Y
    have he (j : Fin m) : circleIntegral (a • W j Y) 0 s = a • circleIntegral (W j Y) 0 s :=
      circleIntegral.integral_smul a (W j Y) 0 s
    simp only [I, hSmul, he, smul_eq_mul, ← Finset.mul_sum]
    ring

end YeChenII
