import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RPInfinite
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringExamples
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskFillingCorrection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.CompactOpen

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open CategoryTheory Topology Set
open scoped DirectSum unitInterval

namespace JointGeometry.RPInfinite

open JointGeometry.RPInfinite.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open P202Specs.SpheresDisks (sphere)
open P202Specs.RealProjectiveHomology (projective quotientMap)
open P202Specs.RealProjectiveRing (standardCoordinateInclusion standardSphereInclusion
  standardInclusion)

variable {Y : Type*} [TopologicalSpace Y]

theorem continuous_fromSphere {f : Sphere → Y} :
    Continuous f ↔ ∀ n, Continuous (f ∘ sphereStage n) := by
  change @Continuous _ _ (⨆ n : ℕ, TopologicalSpace.coinduced (sphereStage n) inferInstance)
    _ f ↔ _
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

theorem continuous_fromProjective {f : Projective → Y} :
    Continuous f ↔ ∀ n, Continuous (f ∘ stage n) := by
  rw [(show IsQuotientMap projection from isQuotientMap_quotient_mk').continuous_iff,
    continuous_fromSphere]
  apply forall_congr'
  intro n
  exact (show IsQuotientMap (quotientMap n) from
    isQuotientMap_quotient_mk').continuous_iff (g := f ∘ stage n) |>.symm

theorem coordinate_continuous (i : ℕ) : Continuous fun x : Sphere => x.val i := by
  refine continuous_fromSphere.mpr fun n => ?_
  change Continuous (fun x : sphere n => coordinates n x i)
  by_cases h : i < n + 1
  · simpa [Function.comp_def, coordinates, h] using (PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin (n+1) => ℝ) (⟨i, h⟩ : Fin (n+1))).comp continuous_subtype_val
  · simpa [coordinates, h] using (continuous_const : Continuous fun _ : sphere n => (0 : ℝ))

instance : T2Space Sphere :=
  T2Space.of_injective_continuous Subtype.val_injective (continuous_pi coordinate_continuous)

theorem antipode_stage (n : ℕ) (x : sphere n) :
    antipode (sphereStage n x) =
      sphereStage n (P202Specs.RealProjectiveHomology.antipodal n x) := by
  apply Subtype.ext
  funext i
  by_cases h : i < n + 1 <;>
    simp [antipode, sphereStage, coordinates, h, P202Specs.RealProjectiveHomology.antipodal]

theorem antipode_continuous : Continuous antipode := by
  refine continuous_fromSphere.mpr fun n => ?_
  have h := (continuous_sphereStage n).comp
    (P202Specs.RealProjectiveHomology.antipodal n).hom.continuous
  convert h using 1
  exact funext (antipode_stage n)

@[simp] theorem antipode_antipode (x : Sphere) : antipode (antipode x) = x :=
  Subtype.ext (neg_neg x.val)

theorem exists_nonzero_coordinate (x : Sphere) : ∃ i, x.val i ≠ 0 := by
  obtain ⟨n, a, ha⟩ := x.property
  by_contra! h
  have hz : a.val = 0 := by
    ext i
    simpa [coordinates, i.isLt] using (congrFun ha i.val).trans (h i.val)
  have hs := a.property
  rw [Metric.mem_sphere, dist_zero_right, hz, norm_zero] at hs
  exact zero_ne_one hs

theorem antipode_ne_self (x : Sphere) : antipode x ≠ x := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate x
  intro e
  have h : -x.val i = x.val i := congrArg (fun a : Sphere => a.val i) e
  exact hi (by linarith)

local notation "G" => Multiplicative F₂

private theorem two_cases (g : G) : g = 1 ∨ g = Multiplicative.ofAdd (1 : F₂) := by
  have h : ∀ a : G, a = 1 ∨ a = Multiplicative.ofAdd (1 : F₂) := by decide
  exact h g

private theorem nonidentity : (Multiplicative.ofAdd (1 : F₂) : G) ≠ 1 := by decide

instance : MulAction G Sphere where
  smul g x := if g = 1 then x else antipode x
  one_smul x := by
    change (if (1 : G) = 1 then x else antipode x) = x
    rfl
  mul_smul g h x := by
    change (if g * h = 1 then x else antipode x) =
      (if g = 1 then (if h = 1 then x else antipode x)
       else antipode (if h = 1 then x else antipode x))
    rcases two_cases g with rfl | rfl <;> rcases two_cases h with rfl | rfl <;>
      simp [show Multiplicative.ofAdd (1 : F₂) *
        Multiplicative.ofAdd (1 : F₂) = (1 : G) from by decide]

private theorem smul_formula (g : G) (x : Sphere) :
    g • x = if g = 1 then x else antipode x := rfl

theorem projection_eq_iff (x y : Sphere) :
    projection x = projection y ↔ x = y ∨ x = antipode y := by
  change Quotient.mk _ x = Quotient.mk _ y ↔ _
  rw [Quotient.eq]
  change (x.val = y.val ∨ x.val = (antipode y).val) ↔ _
  exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

theorem quotientCover : IsQuotientCoveringMap projection G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := by
    by_cases h : g = 1
    · simpa only [smul_formula, h, ite_true] using (continuous_id' : Continuous (fun x : Sphere => x))
    · simpa only [smul_formula, ite_eq_right h] using antipode_continuous
  apply_eq_iff_mem_orbit {x y} := by
    rw [projection_eq_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨Multiplicative.ofAdd (1 : F₂), by simp [smul_formula]⟩
    · rintro ⟨g, hg⟩
      by_cases h : g = 1
      · exact Or.inl (by simpa [h] using hg.symm)
      · exact Or.inr (by simpa [smul_formula, h] using hg.symm)
  disjoint x := by
    obtain ⟨i, hi⟩ := exists_nonzero_coordinate x
    let U : Set Sphere := {y | 0 < x.val i * y.val i}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul (coordinate_continuous i))
    have hx : x ∈ U := mul_self_pos.mpr hi
    refine ⟨U, hU.mem_nhds hx, ?_⟩
    intro g hg
    by_contra h
    obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := hg
    change 0 < x.val i * y.val i at hy
    change 0 < x.val i * (g • y).val i at hz
    rw [smul_formula, ite_eq_right h] at hz
    change 0 < x.val i * -y.val i at hz
    rw [mul_neg] at hz
    linarith

theorem coveringMap : IsCoveringMap projection := quotientCover.isCoveringMap

instance : T2Space Projective := by
  rw [t2Space_iff_of_isOpenQuotientMap quotientCover.isOpenQuotientMap]
  convert (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (antipode_continuous.comp continuous_snd)) using 1
  ext z
  exact projection_eq_iff z.1 z.2

theorem finitePresentation : Specs.Expected.finitePresentation :=
  P202.Cohomology.RealProjectiveRing.ringPresentation Specs.μ

private theorem coordinates_injective (n : ℕ) : Function.Injective (coordinates n) := by
  intro x y h
  apply Subtype.ext
  ext i
  simpa [coordinates, i.isLt] using congrFun h i.val

theorem stage_injective (n : ℕ) : Function.Injective (stage n) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro h
      change projection (sphereStage n x) = projection (sphereStage n y) at h
      apply Quotient.sound
      rcases (projection_eq_iff _ _).mp h with h | h
      · exact Or.inl (congrArg Subtype.val (coordinates_injective n (congrArg Subtype.val h)))
      · rw [antipode_stage] at h
        exact Or.inr (congrArg Subtype.val (coordinates_injective n (congrArg Subtype.val h)))

theorem stage_embedding (n : ℕ) : IsEmbedding (stage n) := by
  have : CompactSpace (sphere n) := Metric.sphere.compactSpace (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  have : CompactSpace (projective n) := (show IsQuotientMap (quotientMap n) from
    isQuotientMap_quotient_mk').surjective.compactSpace (quotientMap n).hom.continuous
  exact ((stage n).hom.continuous.isClosedEmbedding (stage_injective n)).isEmbedding

theorem sphereStage_compatible (n m : ℕ) (h : n ≤ m) (x : sphere n) :
    sphereStage m (standardSphereInclusion n m h x) = sphereStage n x := by
  apply Subtype.ext
  funext i
  change coordinates m _ i = coordinates n _ i
  by_cases hn : i < n + 1
  · have hm : i < m + 1 := by omega
    simp only [coordinates, dite_eq_left hn, dite_eq_left hm]
    let e := Fin.castLEEmb (Nat.succ_le_succ h)
    change (standardCoordinateInclusion n m h x.val) (e ⟨i, hn⟩) = x.val ⟨i, hn⟩
    exact e.injective.extend_apply _ _ _
  · by_cases hm : i < m + 1
    · simp only [coordinates, dite_eq_left hm, dite_eq_right hn]
      apply LinearIsometry.piLpExtendByZero_apply_eq_zero
      rintro ⟨j, hj⟩
      have he : j.val = i := congrArg Fin.val hj
      exact hn (he ▸ j.isLt)
    · simp [coordinates, hn, hm]

theorem stage_compatible (n m : ℕ) (h : n ≤ m) :
    standardInclusion n m h ≫ stage m = stage n := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro a
  induction a using Quotient.inductionOn with
  | _ x =>
    exact congrArg projection (sphereStage_compatible n m h x)

private def antipodeHomeomorph : Sphere ≃ₜ Sphere where
  toFun := antipode
  invFun := antipode
  left_inv := antipode_antipode
  right_inv := antipode_antipode
  continuous_toFun := antipode_continuous
  continuous_invFun := antipode_continuous

private def antipodalDeck : deck projection :=
  ⟨antipodeHomeomorph, funext fun x => (projection_eq_iff (antipode x) x).mpr (Or.inr rfl)⟩

/-- A deck transformation is determined by the image of one point
of the connected double cover. -/
theorem deckGroup [PreconnectedSpace Sphere] :
    Nonempty (deck projection ≃* G) := by
  let f : G →* deck projection :=
    { toFun := fun g => if g = 1 then 1 else antipodalDeck
      map_one' := by simp
      map_mul' := by
        intro g h
        rcases two_cases g with rfl | rfl <;> rcases two_cases h with rfl | rfl
        all_goals simp
        change 1 = antipodalDeck * antipodalDeck
        apply Subtype.ext
        ext x
        exact (antipode_antipode x).symm }
  have apply_f (g : G) (x : Sphere) : (f g).val x = g • x := by
    change (if g = 1 then (1 : deck projection) else antipodalDeck).val x = _
    rw [smul_formula]
    split <;> rfl
  refine ⟨(MulEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro g h he
    have e := congrArg (fun d : deck projection => d.val spherePoint) he
    change (f g).val spherePoint = (f h).val spherePoint at e
    rw [apply_f, apply_f] at e
    have := quotientCover.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ _ e
  · intro d
    obtain ⟨g, hg⟩ := quotientCover.apply_eq_iff_mem_orbit.mp
      (congrFun d.property spherePoint)
    refine ⟨g, Subtype.ext (Homeomorph.ext (congrFun ?_))⟩
    exact coveringMap.eq_of_comp_eq (f g).val.continuous d.val.continuous
      ((f g).property.trans d.property.symm) spherePoint ((apply_f _ _).trans hg)


private def finiteVector (n : ℕ) (w : ℕ → ℝ) : EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (fun i => w i.val)

private def BoundedAt (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ i, n + 1 ≤ i → w i = 0

private theorem stage_bounded (n : ℕ) (x : sphere n) :
    BoundedAt n (sphereStage n x).val := by
  intro i hi
  simp [sphereStage, coordinates, Nat.not_lt.mpr hi]

private theorem sphere_bounded (x : Sphere) : ∃ n, BoundedAt n x.val := by
  obtain ⟨n, a, ha⟩ := x.property
  exact ⟨n, ha ▸ stage_bounded n a⟩

private theorem finiteVector_nonzero {n : ℕ} {w : ℕ → ℝ}
    (h : BoundedAt n w) (hne : w ≠ 0) : finiteVector n w ≠ 0 := by
  intro e
  apply hne
  funext i
  by_cases hi : i < n + 1
  · exact congrArg (fun a : EuclideanSpace ℝ (Fin (n+1)) => a ⟨i, hi⟩) e
  · exact h i (Nat.le_of_not_gt hi)

private def normalizedStage (n : ℕ) (w : ℕ → ℝ) (h : BoundedAt n w) (hne : w ≠ 0) :
    sphere n :=
  ⟨(‖finiteVector n w‖⁻¹ : ℝ) • finiteVector n w, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (finiteVector_nonzero h hne)⟩

private theorem finiteVector_inclusion {n m : ℕ} (h : n ≤ m) {w : ℕ → ℝ}
    (hw : BoundedAt n w) :
    standardCoordinateInclusion n m h (finiteVector n w) = finiteVector m w := by
  ext i
  by_cases hi : i.val < n + 1
  · let e := Fin.castLEEmb (Nat.succ_le_succ h)
    have he : i = e ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [he]
    exact e.injective.extend_apply _ _ _
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero]
    · exact (hw i.val (Nat.le_of_not_gt hi)).symm
    · rintro ⟨j, hj⟩
      have he : j.val = i.val := congrArg Fin.val hj
      exact hi (he ▸ j.isLt)

private theorem normalizedStage_inclusion {n m : ℕ} (h : n ≤ m) {w : ℕ → ℝ}
    (hn : BoundedAt n w) (hm : BoundedAt m w) (hne : w ≠ 0) :
    standardSphereInclusion n m h (normalizedStage n w hn hne) = normalizedStage m w hm hne := by
  apply Subtype.ext
  change standardCoordinateInclusion n m h ((‖finiteVector n w‖⁻¹ : ℝ) • finiteVector n w) = _
  have hnrm : ‖finiteVector n w‖ = ‖finiteVector m w‖ := by
    rw [← finiteVector_inclusion h hn, LinearIsometry.norm_map]
  change _ = (‖finiteVector m w‖⁻¹ : ℝ) • finiteVector m w
  rw [map_smul, finiteVector_inclusion h hn, hnrm]

private def normalize (w : ℕ → ℝ) (h : ∃ n, BoundedAt n w) (hne : w ≠ 0) : Sphere :=
  sphereStage h.choose (normalizedStage h.choose w h.choose_spec hne)

private theorem normalize_eq_stage (w : ℕ → ℝ) (h : ∃ n, BoundedAt n w) (hne : w ≠ 0)
    (n : ℕ) (hn : BoundedAt n w) :
    normalize w h hne = sphereStage n (normalizedStage n w hn hne) := by
  let m := max h.choose n
  have hm : BoundedAt m w := fun i hi => hn i (by dsimp [m] at hi; omega)
  unfold normalize
  rw [← sphereStage_compatible h.choose m (le_max_left _ _) (normalizedStage _ _ _ _),
    ← sphereStage_compatible n m (le_max_right _ _) (normalizedStage _ _ _ _),
    normalizedStage_inclusion (le_max_left _ _) h.choose_spec hm,
    normalizedStage_inclusion (le_max_right _ _) hn hm]

private theorem normalize_val_unit (x : Sphere) :
    normalize x.val (sphere_bounded x) (by
      obtain ⟨i, hi⟩ := exists_nonzero_coordinate x
      exact fun e => hi (congrFun e i)) = x := by
  obtain ⟨n, a, ha⟩ := x.property
  have e : sphereStage n a = x := Subtype.ext ha
  subst x
  rw [normalize_eq_stage _ _ _ n (stage_bounded n a)]
  congr 1
  apply Subtype.ext
  have hv : finiteVector n (sphereStage n a).val = a.val := by
    ext i
    change coordinates n a i.val = _
    rw [coordinates, dite_eq_left i.isLt]
  change (‖finiteVector n (sphereStage n a).val‖⁻¹ : ℝ) •
    finiteVector n (sphereStage n a).val = a.val
  have ha := a.property
  rw [Metric.mem_sphere, dist_zero_right] at ha
  rw [hv, ha, inv_one, one_smul]

private def sphereSum (a : Σ n : ℕ, sphere n) : Sphere := sphereStage a.1 a.2

private theorem sphereSum_quotient : IsQuotientMap sphereSum := by
  refine ⟨⟨?_⟩, ?_⟩
  · change (⨆ n : ℕ, TopologicalSpace.coinduced (sphereStage n) inferInstance) =
      TopologicalSpace.coinduced sphereSum inferInstance
    rw [show (inferInstance : TopologicalSpace (Σ n : ℕ, sphere n)) =
      ⨆ n : ℕ, TopologicalSpace.coinduced (Sigma.mk n) inferInstance from rfl,
      coinduced_iSup]
    congr 1
  · intro x
    obtain ⟨n, a, ha⟩ := x.property
    exact ⟨⟨n, a⟩, Subtype.ext ha⟩

private theorem continuous_normalizedFamily (w : I × Sphere → ℕ → ℝ)
    (hb : ∀ p, ∃ n, BoundedAt n (w p)) (hn : ∀ p, w p ≠ 0)
    (bound : ∀ n, ∃ m, ∀ p : I × sphere n, BoundedAt m (w (p.1, sphereStage n p.2)))
    (hc : ∀ i, Continuous (fun p => w p i)) :
    Continuous (fun p => normalize (w p) (hb p) (hn p)) := by
  apply sphereSum_quotient.continuous_lift_prod_right
  let g (n : ℕ) (p : I × sphere n) :=
    normalize (w (p.1, sphereStage n p.2)) (hb _) (hn _)
  have hg (n : ℕ) : Continuous (g n) := by
    obtain ⟨m, hm⟩ := bound n
    have he (p : I × sphere n) : g n p =
        sphereStage m (normalizedStage m (w (p.1, sphereStage n p.2)) (hm p) (hn _)) :=
      normalize_eq_stage _ _ _ m (hm p)
    simp only [funext he]
    apply (continuous_sphereStage m).comp
    apply Continuous.subtype_mk
    have hv : Continuous fun p : I × sphere n => finiteVector m (w (p.1, sphereStage n p.2)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin (m+1) => ℝ)).comp
      apply continuous_pi
      intro i
      exact (hc i.val).comp (continuous_fst.prodMk ((continuous_sphereStage n).comp continuous_snd))
    exact (hv.norm.inv₀ fun p => norm_ne_zero_iff.mpr (finiteVector_nonzero (hm p) (hn _))).smul hv
  let curried (a : Σ n : ℕ, sphere n) : C(I, Sphere) :=
    ⟨fun t => g a.1 (t, a.2), (hg a.1).comp (continuous_id.prodMk continuous_const)⟩
  have hG : Continuous curried := by
    apply continuous_sigma_iff.mpr
    intro n
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hg n).comp continuous_swap
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨curried, hG⟩).comp continuous_swap

private def shift (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => w i

private theorem shift_nonzero {w : ℕ → ℝ} (hw : w ≠ 0) : shift w ≠ 0 := by
  intro h
  apply hw
  funext i
  exact congrFun h (i+1)

private theorem shift_bounded {n : ℕ} {w : ℕ → ℝ} (hw : BoundedAt n w) :
    BoundedAt (n+1) (shift w) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact hw i (by omega)

private def blend (a b : Sphere → ℕ → ℝ) (p : I × Sphere) (i : ℕ) : ℝ :=
  (1 - p.1.val) * a p.2 i + p.1.val * b p.2 i

private theorem blend_bounded {a b : Sphere → ℕ → ℝ} (p : I × Sphere) {n : ℕ}
    (ha : BoundedAt n (a p.2)) (hb : BoundedAt n (b p.2)) :
    BoundedAt n (blend a b p) := by
  intro i hi
  simp [blend, ha i hi, hb i hi]

private theorem blend_continuous {a b : Sphere → ℕ → ℝ}
    (ha : ∀ i, Continuous fun x => a x i) (hb : ∀ i, Continuous fun x => b x i) (i : ℕ) :
    Continuous (fun p => blend a b p i) := by
  have ht := (continuous_subtype_val : Continuous (Subtype.val : I → ℝ)).comp
    (continuous_fst : Continuous (Prod.fst : I × Sphere → I))
  exact (((continuous_const.sub ht).mul ((ha i).comp continuous_snd)).add
    (ht.mul ((hb i).comp continuous_snd)))

private theorem val_nonzero (x : Sphere) : x.val ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate x
  exact fun e => hi (congrFun e i)

private theorem firstBlend_nonzero (p : I × Sphere) :
    blend Subtype.val (fun x => shift x.val) p ≠ 0 := by
  intro e
  by_cases ht : p.1.val = 1
  · apply shift_nonzero (val_nonzero p.2)
    funext i
    simpa [blend, ht] using congrFun e i
  · have h (i : ℕ) : p.2.val i = 0 := by
      induction i with
      | zero =>
        have hz := congrFun e 0
        simp [blend, shift, mul_eq_zero, sub_ne_zero.mpr (Ne.symm ht)] at hz
        exact hz
      | succ i ih =>
        have hz := congrFun e (i+1)
        simp [blend, shift, ih, mul_eq_zero, sub_ne_zero.mpr (Ne.symm ht)] at hz
        exact hz
    exact val_nonzero p.2 (funext h)

private theorem point_coordinate_zero : spherePoint.val 0 = 1 := by
  simp [spherePoint, sphereStage, coordinates]

private theorem secondBlend_nonzero (p : I × Sphere) :
    blend (fun x => shift x.val) (fun _ => spherePoint.val) p ≠ 0 := by
  intro e
  have ht : p.1.val = 0 := by
    have hz := congrFun e 0
    simpa [blend, shift, point_coordinate_zero] using hz
  apply shift_nonzero (val_nonzero p.2)
  funext i
  simpa [blend, ht] using congrFun e i

private theorem firstBlend_bounded (n : ℕ) (p : I × sphere n) :
    BoundedAt (n+1) (blend Subtype.val (fun x => shift x.val) (p.1, sphereStage n p.2)) :=
  blend_bounded _
    (fun i hi => stage_bounded n p.2 i (by omega)) (shift_bounded (stage_bounded n p.2))

private theorem secondBlend_bounded (n : ℕ) (p : I × sphere n) :
    BoundedAt (n+1) (blend (fun x => shift x.val) (fun _ => spherePoint.val)
      (p.1, sphereStage n p.2)) := by
  refine blend_bounded _ (shift_bounded (stage_bounded n p.2)) ?_
  exact fun i hi => stage_bounded 0 _ i (by omega)

private theorem firstBlend_hasBound (p : I × Sphere) :
    ∃ n, BoundedAt n (blend Subtype.val (fun x => shift x.val) p) := by
  obtain ⟨⟨n, x⟩, hx⟩ := sphereSum_quotient.surjective p.2
  rcases p with ⟨t, y⟩
  change sphereStage n x = y at hx
  exact ⟨n+1, hx ▸ firstBlend_bounded n (t, x)⟩

private theorem secondBlend_hasBound (p : I × Sphere) :
    ∃ n, BoundedAt n (blend (fun x => shift x.val) (fun _ => spherePoint.val) p) := by
  obtain ⟨⟨n, x⟩, hx⟩ := sphereSum_quotient.surjective p.2
  rcases p with ⟨t, y⟩
  change sphereStage n x = y at hx
  exact ⟨n+1, hx ▸ secondBlend_bounded n (t, x)⟩

private def firstContraction : C(I × Sphere, Sphere) :=
  ⟨fun p => normalize _ (firstBlend_hasBound p) (firstBlend_nonzero p),
    continuous_normalizedFamily _ _ _ (fun n => ⟨n+1, firstBlend_bounded n⟩)
      (blend_continuous coordinate_continuous (by
        intro i
        cases i with
        | zero => exact continuous_const
        | succ i => exact coordinate_continuous i))⟩

private def secondContraction : C(I × Sphere, Sphere) :=
  ⟨fun p => normalize _ (secondBlend_hasBound p) (secondBlend_nonzero p),
    continuous_normalizedFamily _ _ _ (fun n => ⟨n+1, secondBlend_bounded n⟩)
      (blend_continuous (by
        intro i
        cases i with
        | zero => exact continuous_const
        | succ i => exact coordinate_continuous i) (fun _ => continuous_const))⟩

theorem sphereContractible : ContractibleSpace Sphere := by
  let mid : C(Sphere, Sphere) :=
    ⟨fun x => firstContraction (1, x), firstContraction.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  refine (contractible_iff_id_nullhomotopic Sphere).mpr ⟨spherePoint, ?_⟩
  have e₀ (x : Sphere) : blend Subtype.val (fun x => shift x.val) (0, x) = x.val := by
    funext i
    simp [blend]
  have e₁ (x : Sphere) : blend (fun x => shift x.val) (fun _ => spherePoint.val) (1, x)
      = spherePoint.val := by
    funext i
    simp [blend]
  have em (x : Sphere) : blend (fun x => shift x.val) (fun _ => spherePoint.val) (0, x)
      = blend Subtype.val (fun x => shift x.val) (1, x) := by
    funext i
    simp [blend]
  have h₀ : (ContinuousMap.id Sphere).Homotopic mid := ⟨{
    toContinuousMap := firstContraction
    map_zero_left := fun x => by
      change normalize _ _ _ = x
      generalize_proofs h hn
      revert h hn
      rw [e₀]
      intros
      exact normalize_val_unit x
    map_one_left := fun _ => rfl }⟩
  have h₁ : mid.Homotopic (ContinuousMap.const _ spherePoint) := ⟨{
    toContinuousMap := secondContraction
    map_zero_left := fun x => by
      change normalize (blend _ _ (0, x)) _ _ = _
      generalize_proofs h hn
      revert h hn
      rw [em]
      intros
      rfl
    map_one_left := fun x => by
      change normalize _ _ _ = spherePoint
      generalize_proofs h hn
      revert h hn
      rw [e₁]
      intros
      exact normalize_val_unit spherePoint }⟩
  exact h₀.trans h₁

theorem universalDoubleCover : Specs.Expected.universalDoubleCover := by
  have : ContractibleSpace Sphere := sphereContractible
  exact ⟨coveringMap, sphereContractible, deckGroup⟩


theorem exists_stage (x : Projective) : ∃ n, x ∈ range (stage n) := by
  induction x using Quotient.inductionOn with
  | _ y =>
    obtain ⟨n, a, ha⟩ := y.property
    exact ⟨n, quotientMap n a, congrArg projection (Subtype.ext ha)⟩

theorem stage_range_mono : Monotone (fun n => range (stage n)) := by
  intro n m h x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨standardInclusion n m h a, DFunLike.congr_fun
    (congrArg TopCat.Hom.hom (stage_compatible n m h)) a⟩

theorem isClosed_iff_stage_preimage (s : Set Projective) :
    IsClosed s ↔ ∀ n, IsClosed (stage n ⁻¹' s) := by
  rw [← quotientCover.toIsQuotientMap.isClosed_preimage]
  change IsClosed[⨆ n : ℕ, TopologicalSpace.coinduced (sphereStage n) inferInstance]
    (projection ⁻¹' s) ↔ _
  rw [isClosed_iSup_iff]
  apply forall_congr'
  intro n
  rw [isClosed_coinduced, ← (show IsQuotientMap (quotientMap n) from
    isQuotientMap_quotient_mk').isClosed_preimage]
  rfl

private theorem finite_subset_stage {s : Set Projective} (hs : s.Finite) :
    ∃ n, s ⊆ range (stage n) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := exists_stage x
    refine ⟨max n m, insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact stage_range_mono (le_max_right n m) hm
    · exact hn.trans (stage_range_mono (le_max_left n m))

/-- Every compact subset is contained in one finite projective subspace. -/
theorem compact_subset_stage {s : Set Projective} (hs : IsCompact s) :
    ∃ n, s ⊆ range (stage n) := by
  classical
  by_contra! h
  have he (n : ℕ) : ∃ x ∈ s, x ∉ range (stage n) := by
    simpa only [subset_def, not_forall, Classical.not_imp, exists_prop] using h n
  choose x hx hstage using he
  have hclosed (t : Set Projective) (ht : t ⊆ range x) : IsClosed t := by
    apply (isClosed_iff_stage_preimage t).mpr
    intro n
    have hsubset : stage n ⁻¹' t ⊆ stage n ⁻¹' (x '' Set.Iio n) := by
      intro y hy
      obtain ⟨k, hk⟩ := ht hy
      have hkn : k < n := by
        by_contra! hkn
        exact hstage k (stage_range_mono hkn ⟨y, hk.symm⟩)
      exact ⟨k, hkn, hk⟩
    exact ((((Set.finite_Iio n).image x).preimage (stage_injective n).injOn).subset
      hsubset).isClosed
  have hc : IsCompact (range x) := hs.of_isClosed_subset (hclosed _ Subset.rfl)
    (range_subset_iff.mpr hx)
  have hd : IsDiscrete (range x) := by
    rw [isDiscrete_iff_discreteTopology]
    apply discreteTopology_iff_forall_isClosed.mpr
    intro t
    rw [← Set.preimage_image_eq t Subtype.val_injective]
    exact (hclosed (Subtype.val '' t) (by
      rintro _ ⟨y, _, rfl⟩
      exact y.property)).preimage continuous_subtype_val
  obtain ⟨n, hn⟩ := finite_subset_stage (hc.finite hd)
  exact hstage n (hn (mem_range_self n))


open HomologicalComplex P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair inclusion)
open P202Specs.CupProduct (hPullback)
open P202.Cohomology.RealProjectiveRing.StandardRestriction (homology_isIso evaluation_natural)

private abbrev stagePair (m : ℕ) : Pair := ⟨space, range (stage m)⟩

private def stageHomeomorph (m : ℕ) : projective m ≃ₜ (stagePair m).sub :=
  (stage_embedding m).toHomeomorph

private def stageIso (m : ℕ) : projective m ≅ (stagePair m).sub :=
  TopCat.isoOfHomeo (stageHomeomorph m)

private theorem stageIso_comp (m : ℕ) : (stageIso m).hom ≫ (stagePair m).inclusion = stage m := rfl

private abbrev ordinary := ordinaryFunctor F₂ F₂

private theorem stageChains_injective (m : ℕ) (q : ℤ) :
    Function.Injective ((ordinary.map (stage m)).f q) := by
  rw [← stageIso_comp, ordinary.map_comp, HomologicalComplex.comp_f]
  exact ((ModuleCat.mono_iff_injective
    ((inclusion ordinary (stagePair m)).f q)).mp inferInstance).comp
      ((asIso ((ordinary.map (stageIso m).hom).f q)).toLinearEquiv.injective)

private theorem chain_in_stage (q : ℤ) (b : (ordinary.obj space).X q) :
    ∃ (m : ℕ) (c : (ordinary.obj (projective m)).X q), (ordinary.map (stage m)).f q c = b := by
  obtain ⟨K, hK⟩ := P202.PoincareDuality.ordinary_chain_compact F₂ Projective q b
  obtain ⟨m, hm⟩ := compact_subset_stage K.2
  obtain ⟨c, hc⟩ := hK (range (stage m)) hm
  refine ⟨m, (ordinary.map (stageIso m).inv).f q c, ?_⟩
  rw [← stageIso_comp, ordinary.map_comp, HomologicalComplex.comp_f]
  change (inclusion ordinary (stagePair m)).f q
    ((ordinary.map (stageIso m).hom).f q ((ordinary.map (stageIso m).inv).f q c)) = b
  let e := ordinary.mapIso (stageIso m)
  have he := (HomologicalComplex.Hom.isoApp e q).inv_hom_id_apply c
  exact (congrArg ((inclusion ordinary (stagePair m)).f q) he).trans hc

private theorem cycles_from_stage (q : ℤ) (z : (ordinary.obj space).cycles q) :
    ∃ (m : ℕ) (w : (ordinary.obj (projective m)).cycles q),
      cyclesMap (ordinary.map (stage m)) q w = z := by
  let B := ordinary.obj space
  obtain ⟨m, c, hc⟩ := chain_in_stage q (B.iCycles q z)
  let C := ordinary.obj (projective m)
  let f := ordinary.map (stage m)
  have hc₀ : C.d q (q-1) c = 0 := by
    apply stageChains_injective m (q-1)
    change f.f (q-1) (C.d q (q-1) c) = f.f (q-1) 0
    rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hc, map_zero,
      ← ModuleCat.comp_apply, B.iCycles_d]
    rfl
  have hnext : (ComplexShape.down ℤ).next q = q-1 :=
    (ComplexShape.down ℤ).next_eq' (by simp [ComplexShape.down_Rel])
  let w := C.cyclesMk c (q-1) hnext hc₀
  refine ⟨m, w, ?_⟩
  apply (ModuleCat.mono_iff_injective (B.iCycles q)).mp inferInstance
  have he := congrArg (fun a => a w) (cyclesMap_i f q)
  change B.iCycles q (cyclesMap f q w) = f.f q (C.iCycles q w) at he
  exact he.trans ((congrArg (f.f q) (C.i_cyclesMk c (q-1) hnext hc₀)).trans hc)

private abbrev homologyF (q : ℤ) := homologyFunctor F₂ F₂ q

private theorem stageHomology_surjective (m n : ℕ) (hn : n ≤ m) :
    Function.Surjective ((homologyF n).map (stage m)) := by
  let B := ordinary.obj space
  intro a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (B.homologyπ n)).mp inferInstance a
  obtain ⟨j, w, hw⟩ := cycles_from_stage n z
  have hval := congrArg (fun f => f w) (homologyπ_naturality (ordinary.map (stage j)) (n : ℤ))
  change (homologyF n).map (stage j) ((ordinary.obj (projective j)).homologyπ n w) =
    B.homologyπ n (cyclesMap (ordinary.map (stage j)) n w) at hval
  rw [hw] at hval
  let k := max m j
  have hmk : m ≤ k := le_max_left _ _
  have hjk : j ≤ k := le_max_right _ _
  haveI := homology_isIso m k n hmk hn
  obtain ⟨a, ha⟩ := (asIso ((homologyF n).map (standardInclusion m k hmk))).toLinearEquiv.surjective
    (((homologyF n).map (standardInclusion j k hjk))
      ((ordinary.obj (projective j)).homologyπ n w))
  refine ⟨a, ?_⟩
  change (homologyF n).map (standardInclusion m k hmk) a = _ at ha
  let D := homologyF (n : ℤ)
  have comp (l : ℕ) (hl : l ≤ k) (v : D.obj (projective l)) :
      D.map (stage k) (D.map (standardInclusion l k hl) v) = D.map (stage l) v := by
    have he := D.map_comp (standardInclusion l k hl) (stage k)
    rw [stage_compatible] at he
    exact (congrArg (fun a => a v) he).symm
  exact (comp m hmk a).symm.trans
    ((congrArg (D.map (stage k)) ha).trans ((comp j hjk _).trans hval))

private theorem stageHomology_injective (m n : ℕ) (hn : n ≤ m) :
    Function.Injective ((homologyF n).map (stage m)) := by
  apply (injective_iff_map_eq_zero ((homologyF n).map (stage m)).hom).mpr
  intro a ha
  let B := ordinary.obj space
  let C := ordinary.obj (projective m)
  let fm := ordinary.map (stage m)
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance a
  have hz : B.homologyπ n (cyclesMap fm n z) = 0 := by
    have he := congrArg (fun a => a z) (homologyπ_naturality fm (n : ℤ))
    change homologyMap fm n (C.homologyπ n z) = B.homologyπ n (cyclesMap fm n z) at he
    exact he.symm.trans ha
  obtain ⟨c, hc⟩ := (P202.PoincareDuality.homologyπ_eq_zero_iff_boundary F₂ B n _).mp hz
  obtain ⟨j, cj, hcj⟩ := chain_in_stage ((n : ℤ) + 1) c
  let k := max m j
  have hmk : m ≤ k := le_max_left _ _
  have hjk : j ≤ k := le_max_right _ _
  let D := ordinary.obj (projective k)
  let fk := ordinary.map (stage k)
  let em := ordinary.map (standardInclusion m k hmk)
  let ej := ordinary.map (standardInclusion j k hjk)
  have hm : em ≫ fk = fm := by
    dsimp [em, fk, fm]
    rw [← ordinary.map_comp, stage_compatible]
  have hj : ej ≫ fk = ordinary.map (stage j) := by
    dsimp [ej, fk]
    rw [← ordinary.map_comp, stage_compatible]
  let ck := ej.f ((n : ℤ) + 1) cj
  let zk := cyclesMap em n z
  have hb : D.d ((n : ℤ) + 1) n ck = D.iCycles n zk := by
    apply stageChains_injective k n
    change fk.f _ (D.d _ _ ck) = fk.f _ (D.iCycles _ zk)
    have hkc : fk.f ((n : ℤ) + 1) ck = c :=
      (congrArg (fun a => a.f ((n : ℤ) + 1) cj) hj).trans hcj
    calc
      _ = B.d ((n : ℤ) + 1) n c := by
        rw [← ModuleCat.comp_apply, ← fk.comm, ModuleCat.comp_apply, hkc]
      _ = B.iCycles n (cyclesMap fm n z) := hc
      _ = (em ≫ fk).f (n : ℤ) (C.iCycles n z) := by
        rw [hm, ← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]
      _ = _ := by
        rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
        congr 1
        exact (congrArg (fun a => a z) (cyclesMap_i em (n : ℤ))).symm
  have hz' := (P202.PoincareDuality.homologyπ_eq_zero_iff_boundary F₂ D n zk).mpr ⟨ck, hb⟩
  haveI := homology_isIso m k n hmk hn
  apply (asIso ((homologyF n).map (standardInclusion m k hmk))).toLinearEquiv.injective
  change homologyMap em n (C.homologyπ n z) = homologyMap em n 0
  have he := congrArg (fun a => a z) (homologyπ_naturality em (n : ℤ))
  change homologyMap em n (C.homologyπ n z) = D.homologyπ n zk at he
  exact he.trans (hz'.trans (map_zero _).symm)

theorem stage_pullback_bijective (m n : ℕ) (hn : n ≤ m) :
    Function.Bijective (hPullback F₂ (stage m) n) := by
  let eH := LinearEquiv.ofBijective (((homologyF n).map (stage m)).hom)
    ⟨stageHomology_injective m n hn, stageHomology_surjective m n hn⟩
  let eval (X : TopCat.{0}) := P202Specs.UniversalCoefficients.evaluation F₂ F₂
    (ordinaryComplex F₂ F₂ X) (n : ℤ)
  let e (X : TopCat.{0}) := LinearEquiv.ofBijective (eval X)
    ((P202.UniversalCoefficients.field_duality F₂).1 X n)
  let f := (e space).trans ((LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl F₂ F₂)).trans
    (e (projective m)).symm)
  have hf (a : P202Specs.CupProduct.H F₂ space n) :
      hPullback F₂ (stage m) n a = f a := by
    apply (e (projective m)).injective
    apply LinearMap.ext
    intro z
    have he := (e (projective m)).apply_symm_apply
      ((LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl F₂ F₂)) (e space a))
    change eval (projective m) (hPullback F₂ (stage m) n a) z = _
    refine Eq.trans ?_ (congrArg (fun b => b z) he).symm
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      (ordinary.map (stage m)) (LinearMap.id : F₂ →ₗ[F₂] F₂) (n : ℤ) a z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    exact h
  rw [show (hPullback F₂ (stage m) n : _ → _) = f from funext hf]
  exact f.bijective

theorem skeletalComparison : Specs.Expected.skeletalComparison :=
  ⟨stage_embedding, stage_compatible, stage_pullback_bijective⟩


open P202Specs.CupProduct (H HStar)
open P202Specs.RealProjectiveRing (cupPower)
open P202.Cohomology.RealProjectiveRing (cupPower_one cupPower_natural cupPower_homogeneous
  completeRing degreeZeroUnitGenerator modTwoCommutative modTwoGeneratorUnique)

private theorem stage_generator_powers :
    ∃ u : H F₂ space 1, ∀ m n : ℕ, n ≤ m →
      Function.Bijective (fun r : F₂ =>
        r • hPullback F₂ (stage m) n (cupPower (μ.ring space) u n)) := by
  obtain ⟨_, hf⟩ := completeRing μ
  obtain ⟨P⟩ := hf 0
  obtain ⟨u, hu⟩ := (stage_pullback_bijective 1 1 le_rfl).2 P.geometry.ordinaryClass
  have hP : Function.Bijective (fun r : F₂ => r • P.geometry.ordinaryClass) := by
    simpa only [P.powers_eq, cupPower_one] using P.presentation.generators 1 le_rfl
  have hune : u ≠ 0 := by
    intro h
    have hz : P.geometry.ordinaryClass = 0 := by rw [← hu, h, map_zero]
    exact zero_ne_one (hP.1 (by simp [hz]))
  refine ⟨u, fun m n hn => ?_⟩
  rw [cupPower_natural μ (stage m) u n]
  cases m with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact degreeZeroUnitGenerator 0 (μ.ring (projective 0))
  | succ m =>
    obtain ⟨Q⟩ := hf m
    have hQ : Function.Bijective (fun r : F₂ => r • Q.geometry.ordinaryClass) := by
      simpa only [Q.powers_eq, cupPower_one] using Q.presentation.generators 1 (by omega)
    let pull := hPullback F₂ (stage (m+1)) 1
    have hpull := stage_pullback_bijective (m+1) 1 (by omega)
    have hneq : pull u ≠ 0 := fun h => hune (hpull.1 (h.trans (map_zero pull).symm))
    have hgen : Function.Bijective (fun r : F₂ => r • pull u) := by
      obtain ⟨r, hr⟩ := hQ.2 (pull u)
      have hr1 : r = 1 := by
        have h' : ∀ r : F₂, r = 0 ∨ r = 1 := by decide
        rcases h' r with hz | hz
        · exact (hneq (by simpa only [hz, zero_smul] using hr.symm)).elim
        · exact hz
      have he : Q.geometry.ordinaryClass = pull u := by simpa [hr1] using hr
      rw [← he]
      exact hQ
    change Function.Bijective (fun r : F₂ => r • cupPower (μ.ring (projective (m+1))) (pull u) n)
    rw [modTwoGeneratorUnique _ _ _ hgen hQ, ← Q.powers_eq]
    exact Q.presentation.generators n hn

private theorem assemble_polynomial {X : TopCat.{0}} (u : H F₂ X 1)
    (hg : ∀ n, Function.Bijective (fun r : F₂ => r • cupPower (μ.ring X) u n)) :
    letI := (μ.ring X).gradedRing
    letI := (μ.ring X).algebra
    ∃ e : Polynomial F₂ ≃ₐ[F₂] HStar F₂ X,
      ∀ n : ℕ, e (Polynomial.X ^ n) =
        DirectSum.of (H F₂ X) n (cupPower (μ.ring X) u n) := by
  letI := (μ.ring X).gradedRing
  letI := (μ.ring X).algebra
  letI : CommRing (HStar F₂ X) :=
    { (inferInstance : Ring (HStar F₂ X)) with mul_comm := modTwoCommutative X (μ.ring X) }
  let a : HStar F₂ X := DirectSum.of _ 1 u
  let f : Polynomial F₂ →ₐ[F₂] HStar F₂ X := Polynomial.aeval a
  have hf (n : ℕ) : f (Polynomial.X ^ n) =
      DirectSum.of (H F₂ X) n (cupPower (μ.ring X) u n) := by
    rw [map_pow, Polynomial.aeval_X]
    exact cupPower_homogeneous X (μ.ring X) u n
  have hm (n : ℕ) (r : F₂) :
      f (Polynomial.monomial n r) =
        DirectSum.of (H F₂ X) n (r • cupPower (μ.ring X) u n) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, hf]
    exact ((DirectSum.lof F₂ ℕ (H F₂ X) n).map_smul r _).symm
  have hc (p : Polynomial F₂) (n : ℕ) :
      DirectSum.component F₂ ℕ (H F₂ X) n (f p) = p.coeff n • cupPower (μ.ring X) u n := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add, add_smul]
    | monomial m r =>
      rw [hm, Polynomial.coeff_monomial]
      by_cases h : m = n
      · subst m
        change DirectSum.component F₂ ℕ (H F₂ X) n
          (DirectSum.lof F₂ ℕ (H F₂ X) n (r • cupPower (μ.ring X) u n)) = _
        simp
      · change DirectSum.component F₂ ℕ (H F₂ X) n
          (DirectSum.lof F₂ ℕ (H F₂ X) m (r • cupPower (μ.ring X) u m)) = _
        rw [DirectSum.component.of]
        simp [h]
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hpq
      apply Polynomial.ext
      intro n
      apply (hg n).1
      change p.coeff n • cupPower (μ.ring X) u n = q.coeff n • cupPower (μ.ring X) u n
      rw [← hc, ← hc, hpq]
    · intro p
      induction p using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | of n b =>
        obtain ⟨r, hr⟩ := (hg n).2 b
        exact ⟨Polynomial.monomial n r, (hm n r).trans (congrArg (DirectSum.of _ n) hr)⟩
      | add p q hp hq =>
        obtain ⟨a, rfl⟩ := hp
        obtain ⟨b, rfl⟩ := hq
        exact ⟨a+b, map_add f a b⟩
  exact ⟨AlgEquiv.ofBijective f hbij, hf⟩

theorem polynomialPresentation : Specs.Expected.polynomialPresentation := by
  obtain ⟨u, hu⟩ := stage_generator_powers
  have hg (n : ℕ) : Function.Bijective (fun r : F₂ => r • cupPower (μ.ring space) u n) := by
    let f := hPullback F₂ (stage n) n
    have hb := stage_pullback_bijective n n le_rfl
    have hcomp : Function.Bijective (f ∘ (fun r : F₂ => r • cupPower (μ.ring space) u n)) := by
      simpa only [Function.comp_def, map_smul] using hu n n le_rfl
    exact ⟨hcomp.1.of_comp, fun y => by
      obtain ⟨x, hx⟩ := hcomp.2 (f y)
      exact ⟨x, hb.1 hx⟩⟩
  obtain ⟨e, he⟩ := assemble_polynomial u hg
  exact ⟨u, e, he, hu⟩


open scoped Topology.Homotopy

instance : PathConnectedSpace Projective := by
  have : ContractibleSpace Sphere := sphereContractible
  exact quotientCover.surjective.pathConnectedSpace quotientCover.continuous

/-- The monodromy of the universal double cover gives the actual fundamental group. -/
def projectivePiOne : π_ 1 Projective (projection spherePoint) ≃* G := by
  have : ContractibleSpace Sphere := sphereContractible
  have : SimplyConnectedSpace Sphere := inferInstance
  exact HomotopyGroup.pi1MulEquivFundamentalGroup.trans
    ((quotientCover.fundamentalGroupEquiv ⟨spherePoint, rfl⟩).trans
      { toEquiv := MulOpposite.opEquiv.symm
        map_mul' := fun _ _ => mul_comm _ _ })

open Metric
open P202.Cellular (Disk OpenDisk interiorInclusion boundaryInclusion)
open P202.Homology.RealProjectiveHomology
  (standardCharacteristic standardCharacteristic_top_surjective characteristic_interior_embedding
    characteristic_distinct_dimensions projectiveInclusion_characteristic
    standardCharacteristic_boundary_inclusion)
open JointGeometry.Spectra.Specs (BasedCW)

private theorem cellCoordinates_exists (n : ℕ) :
    ∃ e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n),
      e '' ball 0 1 = ball 0 1 ∧ e '' closedBall 0 1 = closedBall 0 1 ∧
      e '' Metric.sphere 0 1 = Metric.sphere 0 1 := by
  let l := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let s := l '' closedBall 0 1
  have hc : Convex ℝ s := (convex_closedBall (0 : Fin n → ℝ) 1).linear_image l.toLinearMap
  have hk : IsCompact s := (isCompact_closedBall (0 : Fin n → ℝ) 1).image l.continuous
  have hi : interior s = l '' ball 0 1 := by
    change interior (l.toHomeomorph '' closedBall 0 1) = _
    rw [← l.toHomeomorph.image_interior, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    rfl
  have hne : (interior s).Nonempty := by
    rw [hi]
    exact (nonempty_ball.mpr zero_lt_one).image l
  obtain ⟨h, h₁, h₂, h₃⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hk.isBounded
  refine ⟨l.toHomeomorph.trans h, ?_, ?_, ?_⟩
  · change (h ∘ l) '' ball 0 1 = _
    rw [image_comp, ← hi, h₁]
  · change (h ∘ l) '' closedBall 0 1 = _
    rw [image_comp]
    change h '' s = _
    simpa only [hk.isClosed.closure_eq] using h₂
  · have ht : frontier s = l '' Metric.sphere 0 1 := by
      change frontier (l.toHomeomorph '' closedBall 0 1) = _
      rw [← l.toHomeomorph.image_frontier, frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
      rfl
    change (h ∘ l) '' Metric.sphere 0 1 = _
    rw [image_comp, ← ht, h₃]

private def cellCoordinates (n : ℕ) := (cellCoordinates_exists n).choose
private theorem cellCoordinates_open (n : ℕ) : cellCoordinates n '' ball 0 1 = ball 0 1 :=
  (cellCoordinates_exists n).choose_spec.1
private theorem cellCoordinates_closed (n : ℕ) :
    cellCoordinates n '' closedBall 0 1 = closedBall 0 1 :=
  (cellCoordinates_exists n).choose_spec.2.1
private theorem cellCoordinates_boundary (n : ℕ) :
    cellCoordinates n '' Metric.sphere 0 1 = Metric.sphere 0 1 :=
  (cellCoordinates_exists n).choose_spec.2.2

private def characteristic (n : ℕ) (x : Fin n → ℝ) : Projective := by
  classical
  exact if hx : x ∈ closedBall 0 1 then stage n (standardCharacteristic n n le_rfl
    ⟨cellCoordinates n x, by
      change _ ∈ closedBall 0 1
      rw [← cellCoordinates_closed n]
      exact mem_image_of_mem _ hx⟩)
    else projection spherePoint

private theorem characteristic_closed_range (n : ℕ) :
    characteristic n '' closedBall 0 1 = range (stage n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [characteristic, dite_eq_left hx]
    exact mem_range_self _
  · rintro ⟨y, rfl⟩
    obtain ⟨q, rfl⟩ := standardCharacteristic_top_surjective n y
    obtain ⟨x, hx, he⟩ := show q.val ∈ cellCoordinates n '' closedBall 0 1 from
      cellCoordinates_closed n ▸ q.property
    refine ⟨x, hx, ?_⟩
    rw [characteristic, dite_eq_left hx]
    exact congrArg (fun a => stage n (standardCharacteristic n n le_rfl a)) (Subtype.ext he)

private def openDiskCoordinates (n : ℕ) :
    (ball (0 : Fin n → ℝ) 1) ≃ₜ OpenDisk n :=
  ((cellCoordinates n).image _).trans (Homeomorph.setCongr (cellCoordinates_open n))

private theorem characteristic_open (n : ℕ) (x : ball (0 : Fin n → ℝ) 1) :
    characteristic n x.val =
      stage n (standardCharacteristic n n le_rfl (interiorInclusion n (openDiskCoordinates n x))) := by
  rw [characteristic, dite_eq_left (ball_subset_closedBall x.property)]
  rfl

private theorem characteristic_open_embedding (n : ℕ) :
    IsEmbedding (fun x : ball (0 : Fin n → ℝ) 1 => characteristic n x.val) := by
  simp only [characteristic_open]
  exact (stage_embedding n).comp ((characteristic_interior_embedding n n le_rfl).comp
    (openDiskCoordinates n).isEmbedding)

private def cellChart (n : ℕ) : PartialEquiv (Fin n → ℝ) Projective :=
  Set.InjOn.toPartialEquiv (characteristic n) (ball 0 1)
    (Set.injOn_iff_injective.mpr (characteristic_open_embedding n).injective)

private theorem characteristic_different (n m : ℕ) (h : n < m)
    (x : ball (0 : Fin n → ℝ) 1) (y : ball (0 : Fin m → ℝ) 1) :
    characteristic n x.val ≠ characteristic m y.val := by
  rw [characteristic_open, characteristic_open]
  intro e
  have e' := DFunLike.congr_fun
    (congrArg TopCat.Hom.hom (stage_compatible n m h.le))
      (standardCharacteristic n n le_rfl (interiorInclusion n (openDiskCoordinates n x)))
  change stage m (standardInclusion n m h.le
    (standardCharacteristic n n le_rfl (interiorInclusion n (openDiskCoordinates n x)))) = _ at e' 
  rw [← e'] at e
  apply characteristic_distinct_dimensions m n m h.le le_rfl h
    (openDiskCoordinates n x) (openDiskCoordinates m y)
  have eq := P202.Cohomology.RealProjectiveRing.standardInclusion_eq n m h.le
  rw [eq] at e
  exact (projectiveInclusion_characteristic n m n h.le le_rfl _).symm.trans
    (stage_injective m e)

private theorem characteristic_boundary (n : ℕ)
    (x : Fin (n+1) → ℝ) (hx : x ∈ Metric.sphere 0 1) :
    characteristic (n+1) x ∈ range (stage n) := by
  let y : sphere n :=
    ⟨cellCoordinates (n+1) x, by
      change _ ∈ Metric.sphere 0 1
      rw [← cellCoordinates_boundary (n+1)]
      exact mem_image_of_mem _ hx⟩
  let z := quotientMap n y
  refine ⟨z, ?_⟩
  have eq := DFunLike.congr_fun
    (congrArg TopCat.Hom.hom (stage_compatible n (n+1) (by omega))) z
  change stage (n+1) (standardInclusion n (n+1) _ z) = stage n z at eq
  rw [← eq, characteristic, dite_eq_left (sphere_subset_closedBall hx),
    P202.Cohomology.RealProjectiveRing.standardInclusion_eq]
  exact congrArg (stage (n+1)) (standardCharacteristic_boundary_inclusion n (n+1) le_rfl y).symm

@[instance_reducible] def projectiveCW : Topology.CWComplex (univ : Set Projective) where
  cell _ := Unit
  map n _ := cellChart n
  source_eq _ _ := rfl
  continuousOn n _ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let h : (closedBall (0 : Fin n → ℝ) 1) ≃ₜ Disk n :=
      ((cellCoordinates n).image (closedBall 0 1)).trans
      (Homeomorph.setCongr (cellCoordinates_closed n))
    have hc := (stage n).hom.continuous.comp
      ((standardCharacteristic n n le_rfl).continuous.comp h.continuous)
    convert hc using 1
    funext x
    change characteristic n x.val = _
    rw [characteristic, dite_eq_left x.property]
    rfl
  continuousOn_symm n _ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let h := (characteristic_open_embedding n).toHomeomorph
    let e : (cellChart n).target ≃ₜ range (fun x : ball (0 : Fin n → ℝ) 1 =>
        characteristic n x.val) :=
      Homeomorph.setCongr (by
        ext y
        change y ∈ characteristic n '' ball 0 1 ↔ _
        simp only [mem_image, mem_range, Subtype.exists, exists_prop])
    have hh := continuous_subtype_val.comp (h.symm.continuous.comp e.continuous)
    convert hh using 1
    funext y
    have hy := (cellChart n).map_target y.property
    let x : ball (0 : Fin n → ℝ) 1 := ⟨(cellChart n).symm y.val, hy⟩
    have he : h x = e y := Subtype.ext ((cellChart n).right_inv y.property)
    exact congrArg Subtype.val (h.symm_apply_eq.mpr he.symm).symm
  pairwiseDisjoint' := by
    rintro ⟨n, ⟨⟩⟩ _ ⟨m, ⟨⟩⟩ _ h
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hne : n ≠ m := fun e => h (by cases e; rfl)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact characteristic_different n m hlt ⟨x, hx⟩ ⟨y, hy⟩ he.symm
    · exact characteristic_different m n hlt ⟨y, hy⟩ ⟨x, hx⟩ he
  mapsTo' n _ := by
    classical
    refine ⟨fun _ => {()}, ?_⟩
    intro x hx
    cases n with
    | zero =>
      have hz : x = 0 := Subsingleton.elim _ _
      rw [hz, mem_sphere_iff_norm, sub_self, norm_zero] at hx
      norm_num at hx
    | succ n =>
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Nat.lt_succ_self n, mem_iUnion.mpr
        ⟨(), mem_iUnion.mpr ⟨by simp, (characteristic_closed_range n).symm ▸
          characteristic_boundary n x hx⟩⟩⟩⟩
  closed' A _ h := by
    apply (isClosed_iff_stage_preimage A).mpr
    intro n
    have he := ((stage n).hom.continuous.isClosedEmbedding (stage_injective n))
    have hi := (he.isClosed_iff_preimage_isClosed
      (show A ∩ range (stage n) ⊆ range (stage n) from inter_subset_right)).mp
    have hc := h n ()
    change IsClosed (A ∩ characteristic n '' closedBall 0 1) at hc
    rw [characteristic_closed_range] at hc
    simpa [preimage_inter, show stage n ⁻¹' range (stage n) = univ from
      eq_univ_of_forall fun x => mem_range_self x] using hi hc
  union' := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_stage x
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨(), (characteristic_closed_range n).symm ▸ hn⟩⟩

def basedProjectiveCW : BasedCW where
  toBasedSpace := basedProjective
  hausdorff := inferInstanceAs (T2Space Projective)
  cells := projectiveCW
  pointCell := by
    letI := projectiveCW
    refine ⟨(), 0, mem_ball_self zero_lt_one, ?_⟩
    have h := characteristic_closed_range 0
    have hp : basedProjective.point ∈ range (stage 0) :=
      ⟨quotientMap 0 _, rfl⟩
    obtain ⟨x, _, he⟩ := h.symm ▸ hp
    change characteristic 0 0 = basedProjective.point
    simpa [show x = 0 from Subsingleton.elim _ _] using he


open P202Specs.Topology (UnitCube CubeBoundary CubeMap DiskBoundary ClosedDisk
  MovingCubeHomotopy cubeClass)
open P202.Topology.DiskCube (exists_pair_homeomorph)

private theorem cubeBoundary_pathConnected (n : ℕ) (hn : 1 < n) :
    PathConnectedSpace (CubeBoundary n) := by
  obtain ⟨e, he⟩ := exists_pair_homeomorph n
  let f : CubeBoundary n ≃ₜ DiskBoundary n :=
    e.sets (Set.ext fun z => he z)
  let g : DiskBoundary n ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    { toFun := fun x => ⟨x.val.val, mem_sphere_zero_iff_norm.mpr x.property⟩
      invFun := fun x => ⟨⟨x.val, (mem_sphere_zero_iff_norm.mp x.property).le⟩,
        mem_sphere_zero_iff_norm.mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hp : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn) _ (by norm_num)
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp hp
  exact (f.trans g).symm.pathConnectedSpace

private theorem unitCube_contractible (n : ℕ) : ContractibleSpace (UnitCube n) := by
  obtain ⟨e, _⟩ := exists_pair_homeomorph n
  have : ContractibleSpace (ClosedDisk n) := by
    let e' : ClosedDisk n ≃ₜ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Homeomorph.setCongr (by ext x; exact mem_closedBall_zero_iff.symm)
    have hc := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
      (nonempty_closedBall.mpr zero_le_one)
    exact e'.contractibleSpace
  exact e.contractibleSpace

theorem projectiveHigherPi (n : ℕ) (hn : 1 < n+1) :
    Subsingleton (π_ (n+1) Projective (projection spherePoint)) := by
  have : ContractibleSpace (UnitCube (n+1)) := unitCube_contractible _
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : PathConnectedSpace (CubeBoundary (n+1)) := cubeBoundary_pathConnected _ hn
  apply _root_.subsingleton_of_forall_eq (1 : π_ (n+1) Projective (projection spherePoint))
  intro v
  induction v using Quotient.inductionOn with
  | _ a =>
    let z : UnitCube (n+1) := fun _ => 0
    have hz : z ∈ CubeBoundary (n+1) := ⟨0, Or.inl rfl⟩
    obtain ⟨F, ⟨hFz, hF⟩, _⟩ := coveringMap.existsUnique_continuousMap_lifts
      a.val z spherePoint (a.property z hz).symm
    have hbound (x : UnitCube (n+1)) (hx : x ∈ CubeBoundary (n+1)) : F x = spherePoint := by
      refine (coveringMap.const_of_comp (F.continuous.comp
        (continuous_subtype_val : Continuous (Subtype.val : CubeBoundary (n+1) → _))) ?_
        ⟨x, hx⟩ ⟨z, hz⟩).trans hFz
      intro t s
      exact (congrFun hF t.val).trans ((a.property t t.property).trans
        ((a.property s s.property).symm.trans (congrFun hF s.val).symm))
    obtain ⟨p, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Sphere).mp sphereContractible
    let liftH (tx : I × UnitCube (n+1)) := projection (H (tx.1, F tx.2))
    have hc : Continuous liftH := quotientCover.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd)))
    let d : Path (projection spherePoint) (projection p) :=
      ⟨⟨fun t => projection (H (t, spherePoint)), quotientCover.continuous.comp
          (H.continuous.comp (continuous_id.prodMk continuous_const))⟩,
        congrArg projection (H.apply_zero spherePoint), congrArg projection (H.apply_one spherePoint)⟩
    let M : MovingCubeHomotopy d a GenLoop.const :=
      { toContinuousMap := ⟨liftH, hc⟩
        map_zero_left := fun x => (congrArg projection (H.apply_zero (F x))).trans (congrFun hF x)
        map_one_left := fun x => congrArg projection (H.apply_one (F x))
        boundary := fun t x hx => by
          change projection (H (t, F x)) = projection (H (t, spherePoint))
          rw [hbound x hx] }
    have hv := P202.Topology.DiskBoundaryFilling.cubeClass_eq_one_of_moving d a M
    exact MulOpposite.op_injective hv

theorem projectiveHomotopyGroups :
    JointGeometry.EMSpaces.Specs.HasHomotopyGroups 1 basedProjectiveCW := by
  refine ⟨?_, ?_, fun _ => inferInstanceAs (PathConnectedSpace Projective), by omega⟩
  · intro m hm
    exact projectiveHigherPi m (by omega)
  · intro m hm
    have e : m = 0 := by omega
    subst m
    exact ⟨projectivePiOne⟩


open Opposite
open P202.Homology.CellularDegrees.PositiveComparison
  (reducedToOrdinary reducedToOrdinary_natural reducedToOrdinary_homology_isIso)
open JointGeometry.Homology.Specs (HC reducedHC reducedCohomologyFunctor)
open JointGeometry.Spectra.Specs (BasedMap)
open JointGeometry.SpaceCofibers.Specs (pullback HasBasedInverse)
open JointGeometry.EMSpaces.Specs (HasHomotopyGroups Represents)

private abbrev coh (n : ℤ) := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ n

private theorem toReduced_bijective (X : TopCat.{0}) : Function.Bijective (toReduced X) := by
  let φ := reducedToOrdinary F₂ F₂ X
  haveI := reducedToOrdinary_homology_isIso F₂ F₂ X 0
  let eH := (asIso (homologyMap φ (1 : ℤ))).toLinearEquiv
  let ev₁ := P202Specs.UniversalCoefficients.evaluation F₂ F₂ (ordinaryComplex F₂ F₂ X) 1
  let ev₂ := P202Specs.UniversalCoefficients.evaluation F₂ F₂ (reducedComplex F₂ F₂ X) 1
  let e₁ := LinearEquiv.ofBijective ev₁
    (P202.UniversalCoefficients.evaluation_bijective F₂ (ordinaryComplex F₂ F₂ X) 1)
  let e₂ := LinearEquiv.ofBijective ev₂
    (P202.UniversalCoefficients.evaluation_bijective F₂ (reducedComplex F₂ F₂ X) 1)
  let e := e₁.trans ((LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl F₂ F₂)).trans e₂.symm)
  have he (a : HC F₂ X 1) : toReduced X a = e a := by
    apply e₂.injective
    apply LinearMap.ext
    intro z
    have he := e₂.apply_symm_apply
      ((LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl F₂ F₂)) (e₁ a))
    change ev₂ (toReduced X a) z = _
    refine Eq.trans ?_ (congrArg (fun b => b z) he).symm
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      φ (LinearMap.id : F₂ →ₗ[F₂] F₂) (1 : ℤ) a z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    exact h
  rw [show (toReduced X : _ → _) = e from funext he]
  exact e.bijective

private theorem toReduced_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (coh 1).map f.op ≫ toReduced X = toReduced Y ≫ (reducedCohomologyFunctor F₂ 1).map f.op := by
  let D := P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  have h := congrArg (fun x => homologyMap (D.map x.op) (1 : ℤ))
    (reducedToOrdinary_natural F₂ F₂ f)
  have he := h.symm
  simp only [op_comp, Functor.map_comp, homologyMap_comp] at he
  exact he

private theorem constant_pullback_zero {X Y : TopCat.{0}} (p : Y) (a : H F₂ Y 1) :
    hPullback F₂ (TopCat.ofHom (ContinuousMap.const X p)) 1 a = 0 := by
  let point := P202Specs.SingularDegreeZero.point.{0}
  let f : X ⟶ point := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : point ⟶ Y := TopCat.ofHom (ContinuousMap.const point p)
  have h : f ≫ g = TopCat.ofHom (ContinuousMap.const X p) := rfl
  have hz := P202.SingularDegreeZero.pointOrdinaryOther F₂ F₂ (1 : ℤ) (by norm_num)
  haveI := ModuleCat.subsingleton_of_isZero hz
  let ev := P202Specs.UniversalCoefficients.evaluation F₂ F₂ (ordinaryComplex F₂ F₂ point) 1
  have hre : (coh 1).map g.op a = 0 := by
    apply (P202.UniversalCoefficients.evaluation_bijective F₂
      (ordinaryComplex F₂ F₂ point) 1).1
    ext z
    rw [show z = 0 from Subsingleton.elim _ _]
    simp
  change (coh 1).map (TopCat.ofHom (ContinuousMap.const X p)).op a = 0
  rw [← h, op_comp, (coh 1).map_comp, ModuleCat.comp_apply, hre, map_zero]

private def diskOne : UnitCube 1 ≃ₜ Disk 1 :=
  (exists_pair_homeomorph 1).choose.trans (Homeomorph.setCongr
    (by ext x; exact mem_closedBall_zero_iff.symm))

private def loopQuotient : C(UnitCube 1, projective 1) :=
  (standardCharacteristic 1 1 le_rfl).comp ⟨diskOne, diskOne.continuous⟩

private theorem loopQuotient_surj : Function.Surjective loopQuotient :=
  (standardCharacteristic_top_surjective 1).comp diskOne.surjective

private theorem loopQuotient_isQuotient : IsQuotientMap loopQuotient := by
  exact (P202.Homology.RealProjectiveHomology.standardCharacteristic_top_quotient 1).comp
    diskOne.isQuotientMap

private abbrev firstPoint : projective 1 :=
  standardInclusion 0 1 (by omega) (quotientMap 0 (by
    exact ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by simp⟩))

private theorem loopQuotient_boundary (z : UnitCube 1) (hz : z ∈ CubeBoundary 1) :
    loopQuotient z = firstPoint := by
  have hz' : ‖(diskOne z).val‖ = 1 := ((exists_pair_homeomorph 1).choose_spec z).mp hz
  let y : sphere 0 := ⟨(diskOne z).val, mem_sphere_zero_iff_norm.mpr hz'⟩
  change standardCharacteristic 1 1 le_rfl (P202.Cellular.boundaryInclusion 1 y) = _
  rw [standardCharacteristic_boundary_inclusion 0 1 le_rfl y, firstPoint,
    P202.Cohomology.RealProjectiveRing.standardInclusion_eq]
  congr 1
  exact Subsingleton.elim _ _

private theorem loopQuotient_fiber {z w : UnitCube 1} (h : loopQuotient z = loopQuotient w) :
    z = w ∨ (z ∈ CubeBoundary 1 ∧ w ∈ CubeBoundary 1) := by
  let a := diskOne z
  let b := diskOne w
  change standardCharacteristic 1 1 le_rfl a = standardCharacteristic 1 1 le_rfl b at h
  have ha : ‖a.val‖ ≤ 1 := mem_closedBall_zero_iff.mp a.property
  have hb : ‖b.val‖ ≤ 1 := mem_closedBall_zero_iff.mp b.property
  rcases lt_or_eq_of_le ha with ha | ha <;> rcases lt_or_eq_of_le hb with hb | hb
  · let a' : OpenDisk 1 := ⟨a.val, mem_ball_zero_iff.mpr ha⟩
    let b' : OpenDisk 1 := ⟨b.val, mem_ball_zero_iff.mpr hb⟩
    have hi := (characteristic_interior_embedding 1 1 le_rfl).injective
    have e : a' = b' := hi h
    exact Or.inl (diskOne.injective (Subtype.ext (congrArg (fun x : OpenDisk 1 => x.val) e)))
  · exfalso
    let a' : OpenDisk 1 := ⟨a.val, mem_ball_zero_iff.mpr ha⟩
    have hp := P202.Homology.RealProjectiveHomology.hemisphere_last_pos 1 1 le_rfl a'
    let y : sphere 0 := ⟨b.val, mem_sphere_zero_iff_norm.mpr hb⟩
    have hzero := P202.Homology.RealProjectiveHomology.hemisphere_boundary_coordinate 1 1 le_rfl y
    rcases Quotient.exact h with h | h
    · have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v ⟨1, by omega⟩) h
      change _ = _ at hh
      exact (ne_of_gt hp) (hh.trans hzero)
    · have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v ⟨1, by omega⟩) h
      exact (ne_of_gt hp) (hh.trans (by
        change -(P202.Homology.RealProjectiveHomology.hemisphere 1 1 le_rfl
          (boundaryInclusion 1 y)).val ⟨1, by omega⟩ = 0
        rw [hzero, neg_zero]))
  · exfalso
    let b' : OpenDisk 1 := ⟨b.val, mem_ball_zero_iff.mpr hb⟩
    have hp := P202.Homology.RealProjectiveHomology.hemisphere_last_pos 1 1 le_rfl b'
    let y : sphere 0 := ⟨a.val, mem_sphere_zero_iff_norm.mpr ha⟩
    have hzero := P202.Homology.RealProjectiveHomology.hemisphere_boundary_coordinate 1 1 le_rfl y
    rcases Quotient.exact h.symm with h | h
    · have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v ⟨1, by omega⟩) h
      exact (ne_of_gt hp) (hh.trans hzero)
    · have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v ⟨1, by omega⟩) h
      exact (ne_of_gt hp) (hh.trans (by
        change -(P202.Homology.RealProjectiveHomology.hemisphere 1 1 le_rfl
          (boundaryInclusion 1 y)).val ⟨1, by omega⟩ = 0
        rw [hzero, neg_zero]))
  · exact Or.inr ⟨((exists_pair_homeomorph 1).choose_spec z).mpr ha,
      ((exists_pair_homeomorph 1).choose_spec w).mpr hb⟩

private theorem loopQuotient_descend {Y : Type*} [TopologicalSpace Y]
    (f : C(projective 1, Y)) (y : Y)
    (h : (f.comp loopQuotient).HomotopicRel (ContinuousMap.const _ y) (CubeBoundary 1)) :
    f.Homotopic (ContinuousMap.const _ y) := by
  obtain ⟨H⟩ := h
  let s := Function.surjInv loopQuotient_surj
  have hs := Function.rightInverse_surjInv loopQuotient_surj
  let descended (p : I × projective 1) := H (p.1, s p.2)
  have hval (t : I) (z : UnitCube 1) : descended (t, loopQuotient z) = H (t, z) := by
    rcases loopQuotient_fiber (hs (loopQuotient z)) with he | ⟨h₁, h₂⟩
    · exact congrArg (fun x => H (t, x)) he
    · exact (H.eq_snd t h₁).trans (H.eq_snd t h₂).symm
  have hc : Continuous descended := by
    apply loopQuotient_isQuotient.continuous_lift_prod_right
    convert H.continuous using 1
    exact funext fun p => hval p.1 p.2
  exact ⟨⟨⟨descended, hc⟩, fun x => (H.apply_zero (s x)).trans (congrArg f (hs x)),
    fun x => H.apply_one (s x)⟩⟩


open private basedHomotopyInverse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
open private higherInduced_bijective_along_path from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open P202Specs.Topology (PointedMap higherInduced HigherPi rawHigherMap componentMap)

private theorem firstPoint_stage : stage 1 firstPoint = basedProjectiveCW.point := by
  exact DFunLike.congr_fun
    (congrArg TopCat.Hom.hom (stage_compatible 0 1 (by omega))) (quotientMap 0 _)

private def generatorCube : CubeMap 1 basedProjectiveCW.point :=
  ⟨(stage 1).hom.comp loopQuotient,
    fun z hz => (congrArg (stage 1) (loopQuotient_boundary z hz)).trans firstPoint_stage⟩

private theorem two_group_bijective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (eA : A ≃* G) (eB : B ≃* G) (hn : ∃ a, f a ≠ 1) :
    Function.Bijective f := by
  obtain ⟨a, ha⟩ := hn
  have ha' : a ≠ 1 := fun h => ha (h ▸ map_one f)
  have hA (x : A) : x = 1 ∨ x = a := by
    rcases two_cases (eA x) with h | h
    · exact Or.inl (eA.injective (h.trans (map_one eA).symm))
    · refine Or.inr (eA.injective (h.trans ?_))
      rcases two_cases (eA a) with k | k
      · exact (ha' (eA.injective (k.trans (map_one eA).symm))).elim
      · exact k.symm
  have hB (x : B) : x = 1 ∨ x = f a := by
    rcases two_cases (eB x) with h | h
    · exact Or.inl (eB.injective (h.trans (map_one eB).symm))
    · refine Or.inr (eB.injective (h.trans ?_))
      rcases two_cases (eB (f a)) with k | k
      · exact (ha (eB.injective (k.trans (map_one eB).symm))).elim
      · exact k.symm
  refine ⟨?_, fun b => ?_⟩
  · intro x y h
    rcases hA x with rfl | rfl <;> rcases hA y with rfl | rfl
    · rfl
    · exact (ha ((map_one f).symm.trans h).symm).elim
    · exact (ha (h.trans (map_one f))).elim
    · rfl
  · rcases hB b with rfl | rfl
    · exact ⟨1, map_one f⟩
    · exact ⟨a, rfl⟩

private theorem map_detected_by_degreeOne (K : BasedCW.{0})
    (f : BasedMap basedProjectiveCW.toBasedSpace K.toBasedSpace)
    (v : H F₂ K.space 1) (hv : hPullback F₂ (TopCat.ofHom f.hom) 1 v ≠ 0) :
    ∃ a, rawHigherMap 0 (⟨f.hom, f.point_eq⟩ :
      PointedMap Projective (↥K.space) basedProjectiveCW.point K.point) a ≠ 1 := by
  by_contra! h
  let F : PointedMap Projective (↥K.space) basedProjectiveCW.point K.point := ⟨f.hom, f.point_eq⟩
  have he := h (Quotient.mk _ generatorCube)
  change Quotient.mk _ (P202Specs.Topology.cubeMap F generatorCube) =
    Quotient.mk _ GenLoop.const at he
  have hloop := Quotient.exact he
  let g : C(projective 1, ↥K.space) := f.hom.comp (stage 1).hom
  have hg : g.Homotopic (ContinuousMap.const _ K.point) :=
    loopQuotient_descend g K.point hloop
  obtain ⟨Hg⟩ := hg
  have hp := congrArg (fun a => a v)
    ((P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
      (f := TopCat.ofHom g) (g := TopCat.ofHom (ContinuousMap.const (projective 1) K.point)) Hg (1 : ℤ))
  change hPullback F₂ (TopCat.ofHom g) 1 v =
    hPullback F₂ (TopCat.ofHom (ContinuousMap.const (projective 1) K.point)) 1 v at hp
  rw [constant_pullback_zero] at hp
  apply hv
  apply (stage_pullback_bijective 1 1 le_rfl).1
  let f' : space ⟶ K.space := TopCat.ofHom f.hom
  let g' : projective 1 ⟶ K.space := TopCat.ofHom g
  have hcomp : stage 1 ≫ f' = g' := rfl
  change (coh 1).map (stage 1).op ((coh 1).map f'.op v) = (coh 1).map (stage 1).op 0
  rw [map_zero, ← ModuleCat.comp_apply, ← (coh 1).map_comp, ← op_comp, hcomp]
  exact hp

private theorem basedComparison (K : BasedCW.{0}) (ι : reducedHC F₂ K.space 1)
    (hK : HasHomotopyGroups 1 K) (hr : Represents 1 K ι)
    (u : H F₂ space 1) (hu : u ≠ 0) :
    ∃ (f : BasedMap basedProjectiveCW.toBasedSpace K.toBasedSpace) (v : H F₂ K.space 1),
      toReduced K.space v = ι ∧ hPullback F₂ (TopCat.ofHom f.hom) 1 v = u ∧ HasBasedInverse f := by
  obtain ⟨e, he⟩ := hr basedProjectiveCW
  obtain ⟨c, hc⟩ := e.surjective (toReduced space u)
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨v, hv⟩ := (toReduced_bijective K.space).2 ι
  let f' : space ⟶ K.space := TopCat.ofHom f.hom
  have hfv : hPullback F₂ f' 1 v = u := by
    apply (toReduced_bijective space).1
    have h := congrArg (fun a => a v) (toReduced_natural f')
    change toReduced space ((coh 1).map f'.op v) =
      (reducedCohomologyFunctor F₂ 1).map f'.op (toReduced K.space v) at h
    rw [hv] at h
    exact h.trans ((he f).symm.trans hc)
  have hweak : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom := by
    have : PathConnectedSpace (↥K.space) := hK.2.2.1 (by omega)
    have : PathConnectedSpace (↥basedProjectiveCW.space) := inferInstanceAs (PathConnectedSpace Projective)
    refine ⟨?_, ?_⟩
    · exact ⟨Function.injective_of_subsingleton _, fun y => ⟨
        Quotient.mk _ basedProjectiveCW.point, Subsingleton.elim _ _⟩⟩
    · intro n x
      apply higherInduced_bijective_along_path f.hom n
        (PathConnectedSpace.somePath basedProjectiveCW.point x)
      let F : PointedMap Projective (↥K.space) basedProjectiveCW.point (f basedProjectiveCW.point) :=
        ⟨f.hom, rfl⟩
      change Function.Bijective (higherInduced n F)
      have heq : f basedProjectiveCW.point = K.point := f.point_eq
      have ht : Function.Bijective (rawHigherMap n F) := by
        rcases n with _ | n
        · obtain ⟨eB⟩ := hK.2.1 0 rfl
          have hB : Nonempty (π_ 1 (↥K.space) (f basedProjectiveCW.point) ≃* G) := heq.symm ▸ ⟨eB⟩
          obtain ⟨E⟩ := hB
          refine two_group_bijective _ projectivePiOne E ?_
          have hn := map_detected_by_degreeOne K f v (by
            change hPullback F₂ f' 1 v ≠ 0
            rw [hfv]
            exact hu)
          have hnAt (y : ↥K.space) (hy : y = K.point) (hp : f basedProjectiveCW.point = y) :
              ∃ a, rawHigherMap 0 (⟨f.hom, hp⟩ :
                PointedMap Projective (↥K.space) basedProjectiveCW.point y) a ≠ 1 := by
            subst y
            exact hn
          exact hnAt _ heq rfl
        · have hsrc := projectiveHigherPi (n+1) (by omega)
          have ht' := hK.1 (n+1) (by omega)
          have htgt : Subsingleton (π_ (n+1+1) (↥K.space) (f basedProjectiveCW.point)) :=
            heq.symm ▸ ht'
          exact ⟨fun a b _ => @Subsingleton.elim _ hsrc a b,
            fun y => ⟨1, @Subsingleton.elim _ htgt _ _⟩⟩
      exact MulOpposite.opEquiv.bijective.comp (ht.comp MulOpposite.opEquiv.symm.bijective)
  letI := JointGeometry.SpaceCofibers.cwStructure basedProjectiveCW
  letI := JointGeometry.SpaceCofibers.cwStructure K
  have hX : basedProjectiveCW.point ∈ P202.Cellular.skeleton basedProjectiveCW.toBasedSpace 0 :=
    (JointGeometry.SpaceCofibers.basedCellular basedProjectiveCW).vertex
  have hY : K.point ∈ P202.Cellular.skeleton K.toBasedSpace 0 :=
    (JointGeometry.SpaceCofibers.basedCellular K).vertex
  refine ⟨f, v, hv, hfv, basedHomotopyInverse hX hY f ?_⟩
  exact P202.Topology.whitehead f.hom hweak

theorem identifiesKOne : Specs.Expected.identifiesKOne := by
  refine ⟨basedProjectiveCW, rfl, projectiveHomotopyGroups, ?_⟩
  intro K ι hK hR
  obtain ⟨u, hu⟩ := stage_generator_powers
  have hune : u ≠ 0 := by
    intro hz
    have h := hu 1 1 le_rfl
    rw [cupPower_one, hz, map_zero] at h
    exact zero_ne_one (h.1 (by simp))
  obtain ⟨f, _, _, _, hf⟩ := basedComparison K ι hK hR u hune
  exact ⟨f, hf⟩

private theorem homotopyEquiv_pullback {X Y : JointGeometry.Spectra.Specs.BasedSpace.{0}}
    (f : BasedMap X Y) (hf : HasBasedInverse f) (n : ℕ) :
    Function.Bijective (hPullback F₂ (TopCat.ofHom f.hom) n) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  let F := coh (n : ℤ)
  let f' : X.space ⟶ Y.space := TopCat.ofHom f.hom
  let g' : Y.space ⟶ X.space := TopCat.ofHom g.hom
  have h₁ : F.map g'.op ≫ F.map f'.op = 𝟙 _ := by
    rw [← F.map_comp, ← op_comp]
    have h := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
      (f := f' ≫ g') (g := 𝟙 X.space) H.toHomotopy (n : ℤ)
    simp only [op_id] at h
    exact h.trans (F.map_id _)
  have h₂ : F.map f'.op ≫ F.map g'.op = 𝟙 _ := by
    rw [← F.map_comp, ← op_comp]
    have h := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
      (f := g' ≫ f') (g := 𝟙 Y.space) K.toHomotopy (n : ℤ)
    simp only [op_id] at h
    exact h.trans (F.map_id _)
  have hL : Function.LeftInverse (F.map g'.op) (F.map f'.op) :=
    fun x => congrArg (fun a => a x) h₂
  have hR : Function.RightInverse (F.map g'.op) (F.map f'.op) :=
    fun x => congrArg (fun a => a x) h₁
  exact ⟨hL.injective, hR.surjective⟩

theorem fundamentalPresentation : Specs.Expected.fundamentalPresentation := by
  intro K ι hK hr
  obtain ⟨u, e, he, hu⟩ := polynomialPresentation
  have hune : u ≠ 0 := by
    intro hz
    have h := hu 1 1 le_rfl
    rw [cupPower_one, hz, map_zero] at h
    exact zero_ne_one (h.1 (by simp))
  obtain ⟨f, v, hv, hvu, hf⟩ := basedComparison K ι hK hr u hune
  let f' : space ⟶ K.space := TopCat.ofHom f.hom
  have hgen (n : ℕ) : Function.Bijective (fun r : F₂ => r • cupPower (μ.ring K.space) v n) := by
    let p := hPullback F₂ f' n
    let q := hPullback F₂ (stage n) n
    have hb := (stage_pullback_bijective n n le_rfl).comp (homotopyEquiv_pullback f hf n)
    have hcomp : Function.Bijective ((q ∘ p) ∘ (fun r : F₂ => r • cupPower (μ.ring K.space) v n)) := by
      simp only [Function.comp_def, map_smul]
      dsimp only [q, p]
      rw [cupPower_natural μ f' v n, show hPullback F₂ f' 1 v = u from hvu]
      exact hu n n le_rfl
    exact ⟨hcomp.1.of_comp, fun y => by
      obtain ⟨x, hx⟩ := hcomp.2 ((q ∘ p) y)
      exact ⟨x, hb.1 hx⟩⟩
  obtain ⟨e', he'⟩ := assemble_polynomial v hgen
  exact ⟨v, e', hv, he'⟩

end JointGeometry.RPInfinite
