import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPolygon
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Jordan
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LoopModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PlaneInscribedPolygons
import Mathlib.Topology.Subpath

noncomputable section

open Set Filter Topology
open scoped unitInterval
open YeChenII.DiskSpec (S sphereFinite sphereInfty)
open YeChenII.RegularJordanSpec (JordanSides jordanComplexCoordinates)
open YeChenII.HiPolygonSpec (IsPiecewiseAffine)
open P202Specs.PlanarRegionTopology (Plane ParameterCircle)

namespace YeChenII

private theorem affine_coefficients (a b r : ℝ) (m c : ℂ) :
    (a * r + b) • m + c = r • (a • m) + (b • m + c) := by
  rw [add_smul, mul_comm a r, mul_smul, add_assoc]

private theorem polygonal_piecewiseAffine {U : Set ℂ} {u : U} {p : Path u u}
    {n : ℕ} {v : Fin (n + 1) → ℂ} (hp : LoopModelsSpec.Polygonal p v) :
    IsPiecewiseAffine p := by
  let E : Set I := (fun t : I => (n : ℝ) * (t : ℝ)) ⁻¹'
    range (fun k : Fin (n + 1) => (k : ℝ))
  have hn : 0 < (n : ℝ) := by exact_mod_cast hp.1
  refine ⟨E, (finite_range _).preimage ?_, ?_⟩
  · intro s _ t _ h
    exact Subtype.ext (mul_left_cancel₀ hn.ne' h)
  · intro t ht
    let x : ℝ := (n : ℝ) * (t : ℝ)
    have hx0 : 0 ≤ x := mul_nonneg hn.le t.property.1
    have hxn : x ≤ n := by dsimp [x]; nlinarith [t.property.2]
    let k := ⌊x⌋₊
    have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
    have hxk : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hkn : k ≤ n := by exact_mod_cast hkx.trans hxn
    have hkx' : (k : ℝ) < x := by
      refine lt_of_le_of_ne hkx (fun h => ht ?_)
      exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, h⟩
    have hkn' : k < n := by exact_mod_cast hkx'.trans_le hxn
    let i : Fin n := ⟨k, hkn'⟩
    let a := v i.castSucc
    let m := v i.succ - a
    refine ⟨(n : ℝ) • m, (-(i : ℝ)) • m + a, ?_⟩
    have hc : Continuous (fun s : I => (n : ℝ) * (s : ℝ)) := by fun_prop
    have he := hc.continuousAt.eventually
      (Ioo_mem_nhds (show (i : ℝ) < x from hkx') (show x < (i : ℝ) + 1 from hxk))
    filter_upwards [he] with s hs
    rw [hp.2.2.2 i s hs.1.le hs.2.le, AffineMap.lineMap_apply_module']
    change ((n : ℝ) * (s : ℝ) - (i : ℝ)) • m + a = _
    rw [sub_eq_add_neg, affine_coefficients]

private theorem strictlyMono_convexComb {a b : I} (hab : a < b) :
    StrictMono (Icc.convexComb a b) := by
  intro x y hxy
  change (Icc.convexComb a b x : ℝ) < (Icc.convexComb a b y : ℝ)
  simp only [Icc.coe_convexComb]
  have h := mul_pos (sub_pos.mpr (show (a : ℝ) < b from hab))
    (sub_pos.mpr (show (x : ℝ) < y from hxy))
  nlinarith

private theorem piecewiseAffine_subpath {U : Set ℂ} {a b : U} {p : Path a b}
    (hp : IsPiecewiseAffine p) {s t : I} (hst : s < t) :
    IsPiecewiseAffine (p.subpath s t) := by
  obtain ⟨E, hE, ha⟩ := hp
  let f := Icc.convexComb s t
  have hf : Continuous f := Icc.continuous_convexComb s t
  refine ⟨f ⁻¹' E, hE.preimage (strictlyMono_convexComb hst).injective.injOn, ?_⟩
  intro x hx
  obtain ⟨m, c, hm⟩ := ha (f x) hx
  refine ⟨((t : ℝ) - s) • m, (s : ℝ) • m + c, ?_⟩
  filter_upwards [hf.continuousAt.eventually hm] with y hy
  change (p (f y) : ℂ) = _
  rw [hy, show (f y : ℝ) = ((t : ℝ) - s) * (y : ℝ) + s by
    simp only [f, Icc.coe_convexComb]; ring, affine_coefficients]

private theorem piecewiseAffine_cast {U : Set ℂ} {a b a' b' : U} {p : Path a b}
    (hp : IsPiecewiseAffine p) (ha : a' = a) (hb : b' = b) :
    IsPiecewiseAffine (p.cast ha hb) := by
  subst a'; subst b'
  exact hp

private def leftHalf (x : I) : I := projIcc 0 1 zero_le_one (2 * (x : ℝ))

private def rightHalf (x : I) : I := projIcc 0 1 zero_le_one (2 * (x : ℝ) - 1)

private theorem leftHalf_val {x : I} (h : (x : ℝ) ≤ 1 / 2) :
    (leftHalf x : ℝ) = 2 * (x : ℝ) :=
  congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [x.property.1], by linarith⟩)

private theorem rightHalf_val {x : I} (h : 1 / 2 ≤ (x : ℝ)) :
    (rightHalf x : ℝ) = 2 * (x : ℝ) - 1 :=
  congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith, by linarith [x.property.2]⟩)

private theorem piecewiseAffine_trans {U : Set ℂ} {a b c : U}
    {p : Path a b} {q : Path b c} (hp : IsPiecewiseAffine p) (hq : IsPiecewiseAffine q) :
    IsPiecewiseAffine (p.trans q) := by
  obtain ⟨E, hE, hpa⟩ := hp
  obtain ⟨F, hF, hqa⟩ := hq
  let L : Set I := {x | (x : ℝ) < 1 / 2}
  let R : Set I := {x | 1 / 2 < (x : ℝ)}
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hL : IsOpen L := isOpen_lt continuous_subtype_val continuous_const
  have hR : IsOpen R := isOpen_lt continuous_const continuous_subtype_val
  have hcl : Continuous leftHalf := by unfold leftHalf; fun_prop
  have hcr : Continuous rightHalf := by unfold rightHalf; fun_prop
  have hl : (L ∩ leftHalf ⁻¹' E).Finite := by
    have hi : (leftHalf '' (L ∩ leftHalf ⁻¹' E)).Finite :=
      hE.subset (by rintro _ ⟨_, hx, rfl⟩; exact hx.2)
    apply hi.of_finite_image
    intro x hx y hy h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    rw [leftHalf_val (le_of_lt hx.1), leftHalf_val (le_of_lt hy.1)] at hh
    linarith
  have hr : (R ∩ rightHalf ⁻¹' F).Finite := by
    have hi : (rightHalf '' (R ∩ rightHalf ⁻¹' F)).Finite :=
      hF.subset (by rintro _ ⟨_, hx, rfl⟩; exact hx.2)
    apply hi.of_finite_image
    intro x hx y hy h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    rw [rightHalf_val (le_of_lt hx.1), rightHalf_val (le_of_lt hy.1)] at hh
    linarith
  refine ⟨insert mid ((L ∩ leftHalf ⁻¹' E) ∪ (R ∩ rightHalf ⁻¹' F)),
    (hl.union hr).insert mid, ?_⟩
  intro x hx
  rcases lt_trichotomy (x : ℝ) (1 / 2) with hxL | heq | hxR
  · obtain ⟨m, d, hd⟩ := hpa (leftHalf x) (fun h => hx (mem_insert_of_mem _ (Or.inl ⟨hxL, h⟩)))
    refine ⟨(2 : ℝ) • m, d, ?_⟩
    filter_upwards [hL.mem_nhds hxL, hcl.continuousAt.eventually hd] with y hy hdy
    rw [Path.trans_apply, dite_eq_left (le_of_lt hy)]
    rw [show (⟨2 * (y : ℝ), _⟩ : I) = leftHalf y from
      Subtype.ext (leftHalf_val (le_of_lt hy)).symm]
    rw [hdy, leftHalf_val (le_of_lt hy), smul_smul, mul_comm]
  · exact False.elim (hx (show x ∈ _ from (show x = mid from Subtype.ext heq) ▸ mem_insert _ _))
  · obtain ⟨m, d, hd⟩ := hqa (rightHalf x) (fun h => hx (mem_insert_of_mem _ (Or.inr ⟨hxR, h⟩)))
    refine ⟨(2 : ℝ) • m, (-1 : ℝ) • m + d, ?_⟩
    filter_upwards [hR.mem_nhds hxR, hcr.continuousAt.eventually hd] with y hy hdy
    rw [Path.trans_apply, dite_eq_right (not_le_of_gt hy)]
    rw [show (⟨2 * (y : ℝ) - 1, _⟩ : I) = rightHalf y from
      Subtype.ext (rightHalf_val (le_of_lt hy)).symm]
    rw [hdy, rightHalf_val (le_of_lt hy), sub_eq_add_neg, affine_coefficients]

private def returns {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    Set (I × I) := {ab | ab.1 < ab.2 ∧ ab.2 < 1 ∧ p ab.1 = p ab.2}

private theorem returns_decrease {X : Type*} [TopologicalSpace X] {x y z w : X}
    {p : Path x y} {q : Path z w} (hp : (returns p).Finite)
    (f : I → I) (hf : StrictMonoOn f (Iio 1)) (hf1 : MapsTo f (Iio 1) (Iio 1))
    (hq : ∀ a < 1, q a = p (f a)) {s t : I} (hst : (s,t) ∈ returns p)
    (homit : (∀ a < 1, f a ≠ s) ∨ (∀ a < 1, f a ≠ t)) :
    (returns q).Finite ∧ (returns q).ncard < (returns p).ncard := by
  let F : I × I → I × I := fun ab => (f ab.1, f ab.2)
  have hmaps : F '' returns q ⊆ returns p := by
    rintro _ ⟨⟨a,b⟩, hab, rfl⟩
    rcases hab with ⟨hab, hb, he⟩
    have ha := hab.trans hb
    exact ⟨hf ha hb hab, hf1 hb, (hq a ha).symm.trans (he.trans (hq b hb))⟩
  have hfin := hp.subset hmaps
  have hinj : InjOn F (returns q) := by
    intro a ha b hb he
    exact Prod.ext
      (hf.injOn (ha.1.trans ha.2.1) (hb.1.trans hb.2.1) (congrArg Prod.fst he))
      (hf.injOn ha.2.1 hb.2.1 (congrArg Prod.snd he))
  refine ⟨hfin.of_finite_image hinj, ?_⟩
  rw [← hinj.ncard_image]
  apply ncard_lt_ncard (ssubset_of_subset_not_subset hmaps ?_) hp
  intro h
  obtain ⟨ab, hab, he⟩ := h hst
  rcases homit with ho | ho
  · exact ho _ (hab.1.trans hab.2.1) (congrArg Prod.fst he)
  · exact ho _ hab.2.1 (congrArg Prod.snd he)

/-- The two retained intervals of the loop after removing a return.
At the joining parameter use the right-hand image, since both values agree. -/
private def skipInterval (s t : I) (x : I) : I :=
  if (x : ℝ) < 1 / 2 then Icc.convexComb 0 s (leftHalf x)
  else Icc.convexComb t 1 (rightHalf x)

private theorem skip_strictMono {s t : I} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    StrictMono (skipInterval s t) := by
  intro x y hxy
  have hxy' : (x : ℝ) < y := hxy
  by_cases hy : (y : ℝ) < 1 / 2
  · have hx := hxy'.trans hy
    rw [skipInterval, ite_eq_left hx, skipInterval, ite_eq_left hy]
    apply strictlyMono_convexComb hs
    change (leftHalf x : ℝ) < leftHalf y
    rw [leftHalf_val hx.le, leftHalf_val hy.le]
    linarith
  · by_cases hx : (x : ℝ) < 1 / 2
    · rw [skipInterval, ite_eq_left hx, skipInterval, ite_eq_right hy]
      exact (Icc.convexComb_le hs.le _).trans_lt
        (hst.trans_le (Icc.le_convexComb ht.le _))
    · rw [skipInterval, ite_eq_right hx, skipInterval, ite_eq_right hy]
      apply strictlyMono_convexComb ht
      change (rightHalf x : ℝ) < rightHalf y
      rw [rightHalf_val (le_of_not_gt hx), rightHalf_val (le_of_not_gt hy)]
      linarith

private theorem skip_one {s t : I} : skipInterval s t 1 = 1 := by
  have h : rightHalf 1 = 1 := by apply Subtype.ext; norm_num [rightHalf_val]
  norm_num [skipInterval, h]

private theorem skip_ne_left {s t : I} (hs : 0 < s) (hst : s < t) (ht : t < 1) (x : I) :
    skipInterval s t x ≠ s := by
  by_cases hx : (x : ℝ) < 1 / 2
  · rw [skipInterval, ite_eq_left hx]
    have hx' : leftHalf x < 1 := by
      change (leftHalf x : ℝ) < 1
      rw [leftHalf_val hx.le]
      linarith
    exact ne_of_lt (by simpa using strictlyMono_convexComb hs hx')
  · rw [skipInterval, ite_eq_right hx]
    exact ne_of_gt (hst.trans_le (Icc.le_convexComb ht.le _))

private theorem skip_apply {X : Type*} [TopologicalSpace X] {a : X} (p : Path a a)
    {s t : I} (he : p s = p t) (x : I) :
    (((p.subpath 0 s).cast p.source.symm rfl).trans
      ((p.subpath t 1).cast he p.target.symm)) x = p (skipInterval s t x) := by
  rcases lt_trichotomy (x : ℝ) (1 / 2) with hx | hx | hx
  · simp only [skipInterval, ite_eq_left hx, Path.trans_apply, dite_eq_left hx.le, Path.cast_coe]
    change p (Icc.convexComb 0 s _) = p (Icc.convexComb 0 s (leftHalf x))
    rw [show (⟨2 * (x : ℝ), _⟩ : I) = leftHalf x from Subtype.ext (leftHalf_val hx.le).symm]
  · simp only [skipInterval, ite_eq_right (not_lt_of_ge hx.ge), Path.trans_apply,
      dite_eq_left hx.le, Path.cast_coe]
    change p (Icc.convexComb 0 s _) = p (Icc.convexComb t 1 (rightHalf x))
    have hl : (⟨2 * (x : ℝ), by constructor <;> linarith⟩ : I) = 1 := by
      apply Subtype.ext
      change 2 * (x : ℝ) = 1
      linarith
    have hr : rightHalf x = 0 := by
      apply Subtype.ext
      rw [rightHalf_val hx.ge]
      change 2 * (x : ℝ) - 1 = 0
      linarith
    simpa only [hl, hr, Icc.convexComb_one, Icc.convexComb_zero] using he
  · simp only [skipInterval, ite_eq_right (not_lt_of_gt hx), Path.trans_apply,
      dite_eq_right (not_le_of_gt hx), Path.cast_coe]
    change p (Icc.convexComb t 1 _) = p (Icc.convexComb t 1 (rightHalf x))
    rw [show (⟨2 * (x : ℝ) - 1, _⟩ : I) = rightHalf x from Subtype.ext (rightHalf_val hx.le).symm]

private theorem erase_return {X : Type*} [TopologicalSpace X] {a : X}
    (p : Path a a) {s t : I} (he : p s = p t)
    (hn : ((p.subpath s t).cast rfl he).Homotopic (Path.refl (p s))) :
    p.Homotopic (((p.subpath 0 s).cast p.source.symm rfl).trans
      ((p.subpath t 1).cast he p.target.symm)) := by
  let l := (p.subpath 0 s).cast p.source.symm rfl
  let m := (p.subpath s t).cast rfl he
  let r := (p.subpath t 1).cast he p.target.symm
  have hc : ((l.trans m).trans r).Homotopic p := by
    have h := (Path.Homotopic.subpath_trans_subpath p 0 s t).hcomp
      (Path.Homotopic.refl (p.subpath t 1))
    have h' := h.trans (Path.Homotopic.subpath_trans_subpath p 0 t 1)
    have hh := h'.pathCast p.source.symm p.target.symm
    rw [Path.cast_trans _ _ _ he _, Path.cast_trans _ _ _ rfl _] at hh
    have hend : (p.subpath 0 1).cast p.source.symm p.target.symm = p := by
      ext x
      simp [Path.subpath]
    rw [hend] at hh
    exact hh
  exact hc.symm.trans ((((Path.Homotopic.refl l).hcomp hn).trans
    (Path.Homotopic.trans_refl l)).hcomp (Path.Homotopic.refl r))

private theorem circle_of_simple_path {U : Set ℂ} {u : U} (p : Path u u)
    (hp : InjOn p (Iio 1)) :
    ∃ γ : C(ParameterCircle, ℂ), Function.Injective γ ∧
      ∀ t : I, γ ((t : ℝ) : ParameterCircle) = (p t : ℂ) := by
  let F : ℝ → ℂ := fun t => p (projIcc 0 1 zero_le_one t)
  have hF : Continuous F := continuous_subtype_val.comp (p.continuous.comp continuous_projIcc)
  have hF01 : F 0 = F 1 := by simp [F]
  let γ : C(ParameterCircle, ℂ) :=
    ⟨AddCircle.liftIco 1 0 F, AddCircle.liftIco_zero_continuous hF01 hF.continuousOn⟩
  have hγ (t : I) : γ ((t : ℝ) : ParameterCircle) = (p t : ℂ) := by
    by_cases ht : (t : ℝ) < 1
    · change AddCircle.liftIco 1 0 F _ = _
      rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, ht⟩]
      simp [F, projIcc_of_mem zero_le_one t.property]
    · have ht' : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
      subst t
      change AddCircle.liftIco 1 0 F ((1 : ℝ) : ParameterCircle) = _
      rw [AddCircle.coe_period, ← AddCircle.coe_zero,
        AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 1)]
      simp [F]
  refine ⟨γ, ?_, hγ⟩
  intro x y hxy
  obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨b, hb, rfl⟩ := AddCircle.eq_coe_Ico y
  let i : I := ⟨a, ha.1, ha.2.le⟩
  let j : I := ⟨b, hb.1, hb.2.le⟩
  have heq : p i = p j := Subtype.ext ((hγ i).symm.trans (hxy.trans (hγ j)))
  exact congrArg (fun t : I => ((t : ℝ) : ParameterCircle)) (hp ha.2 hb.2 heq)

open private sides_image from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RegularJordan

private theorem simple_path_sides {U : Set ℂ} {u : U} (p : Path u u)
    (hp : InjOn p (Iio 1)) :
    ∃ γ : C(ParameterCircle, S), (∀ t : I, γ ((t : ℝ) : ParameterCircle) = sphereFinite (p t : ℂ)) ∧
      ∃ A B : Set S, JordanSides (range γ) A B ∧ sphereInfty ∈ B := by
  obtain ⟨δ, hδ, hδp⟩ := circle_of_simple_path p hp
  let L := jordanComplexCoordinates
  let δ₀ : C(ParameterCircle, Plane) := ⟨L.symm ∘ δ, L.symm.continuous.comp δ.continuous⟩
  let γ : C(ParameterCircle, S) := ⟨sphereFinite ∘ δ, OnePoint.continuous_coe.comp δ.continuous⟩
  let F : OnePoint Plane ≃ₜ S := L.toHomeomorph.onePointCongr
  obtain ⟨A, B, hAo, hBo, hAc, hBc, hd, hu, hAf, hBf⟩ :=
    P202.PlaneInscribedPolygons.JordanPolygon.continuous_spherical_jordan_separation
      δ₀ (L.symm.injective.comp hδ)
  have hs : JordanSides ((fun x : Plane => (x : OnePoint Plane)) '' range δ₀) A B :=
    ⟨hAo, hBo, hAc, hBc, hd, hu, hAf, hBf⟩
  have hr : F '' ((fun x : Plane => (x : OnePoint Plane)) '' range δ₀) = range γ := by
    rw [image_image, ← range_comp]
    exact congrArg range (funext fun t => by
      change sphereFinite (L (L.symm (δ t))) = sphereFinite (δ t)
      rw [L.apply_symm_apply])
  have hs' : JordanSides (range γ) (F '' A) (F '' B) := hr ▸ sides_image F hs
  have hinf : sphereInfty ∈ F '' A ∪ F '' B := by
    rw [hs'.2.2.2.2.2.1]
    rintro ⟨x, hx⟩
    exact OnePoint.coe_ne_infty (δ x) hx
  refine ⟨γ, fun t => congrArg sphereFinite (hδp t), ?_⟩
  rcases hinf with ha | hb
  · obtain ⟨hoA, hoB, hcA, hcB, hdisj, hh, hfA, hfB⟩ := hs'
    exact ⟨_, _, ⟨hoB, hoA, hcB, hcA, hdisj.symm, (union_comm _ _).trans hh, hfB, hfA⟩, ha⟩
  · exact ⟨_, _, hs', hb⟩

private theorem simple_polygon_contracts {U : Set ℂ} (hu : IsOpen U)
    (hfill : ∀ (u : U) (p : Path u u), IsPiecewiseAffine p → InjOn p (Iio 1) →
      ∀ A B : Set S, JordanSides (range (fun t => sphereFinite (p t : ℂ))) A B →
        sphereInfty ∈ B → sphereFinite ⁻¹' A ⊆ U)
    {u : U} (p : Path u u) (hp : IsPiecewiseAffine p) (hs : InjOn p (Iio 1)) :
    p.Homotopic (Path.refl u) := by
  obtain ⟨γ, hγ, A, B, hAB, hi⟩ := simple_path_sides p hs
  have htrace : range γ = range (fun t => sphereFinite (p t : ℂ)) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico x
      exact ⟨⟨a, ha.1, ha.2.le⟩, (hγ _).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, hγ t⟩
  have hclosed : closure A ⊆ sphereFinite '' U := by
    rw [closure_eq_self_union_frontier, hAB.2.2.2.2.2.2.1, htrace]
    rintro z (hz | ⟨t, rfl⟩)
    · have hz' : z ≠ (OnePoint.infty : S) := by
        intro h
        subst z
        exact disjoint_left.mp hAB.2.2.2.2.1 hz hi
      obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hz'
      exact ⟨a, hfill u p hp hs A B (htrace ▸ hAB) hi hz, rfl⟩
    · exact ⟨_, (p t).property, rfl⟩
  have hemb : IsOpenEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe
  obtain ⟨H, hH⟩ := jordanFilledSideContracts γ A B (sphereFinite '' U) hAB
    (hemb.isOpenMap U hu) (Or.inl hclosed)
  let e := hemb.isEmbedding.homeomorphImage U
  let G : C(I × I, U) := ⟨fun x => e.symm ⟨H x, hH x⟩,
    e.symm.continuous.comp (H.continuous.subtype_mk hH)⟩
  have eval_eq {x : I × I} {v : U} (hv : H x = sphereFinite (v : ℂ)) : G x = v := by
    apply e.injective
    apply Subtype.ext
    change ((e (e.symm ⟨H x, hH x⟩)).val) = _
    rw [e.apply_symm_apply]
    exact hv
  refine ⟨{ toContinuousMap := G
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact eval_eq ((H.apply_zero t).trans (hγ t))
  · intro t
    apply eval_eq
    rw [H.apply_one]
    change γ 0 = _
    simpa using hγ (0 : I)
  · intro t x hx
    exact eval_eq ((H.eq_fst t hx).trans (hγ x))

private theorem polygon_contracts {U : Set ℂ}
    (hsimple : ∀ (u : U) (p : Path u u), IsPiecewiseAffine p → InjOn p (Iio 1) →
      p.Homotopic (Path.refl u))
    {u : U} (p : Path u u) (hp : IsPiecewiseAffine p) (hf : (returns p).Finite) :
    p.Homotopic (Path.refl u) := by
  classical
  generalize hn : (returns p).ncard = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases h : InjOn p (Iio 1)
    · exact hsimple u p hp h
    have hpair : (returns p).Nonempty := by
      by_contra hnone
      apply h
      intro a ha b hb he
      rcases lt_trichotomy a b with hab | hab | hba
      · exact False.elim (hnone ⟨(a,b), hab, hb, he⟩)
      · exact hab
      · exact False.elim (hnone ⟨(b,a), hba, ha, he.symm⟩)
    obtain ⟨⟨s,t⟩, hst⟩ := hpair
    have hlt : s < t := hst.1
    have ht : t < 1 := hst.2.1
    have he : p s = p t := hst.2.2
    let m := (p.subpath s t).cast rfl he
    have hmp := piecewiseAffine_cast (piecewiseAffine_subpath hp hlt) rfl he
    have hmmono := strictlyMono_convexComb hlt
    obtain ⟨hmf, hmcard⟩ := returns_decrease (q := m) hf (Icc.convexComb s t)
      (hmmono.strictMonoOn _) (fun _ _ => (Icc.convexComb_le hlt.le _).trans_lt ht)
      (fun _ _ => rfl) hst (Or.inr (fun a ha => ne_of_lt (by
        simpa using hmmono ha)))
    rw [hn] at hmcard
    have hmnull := ih _ hmcard m hmp hmf rfl
    have herase := erase_return p he hmnull
    let l := (p.subpath 0 s).cast p.source.symm rfl
    let r := (p.subpath t 1).cast he p.target.symm
    have hrp := piecewiseAffine_cast (piecewiseAffine_subpath hp ht) he p.target.symm
    by_cases hs : s = 0
    · subst s
      let r₀ := r.cast p.source.symm rfl
      have hr₀p := piecewiseAffine_cast hrp p.source.symm rfl
      have htrans : l.trans r = (Path.refl u).trans r₀ := by
        ext x
        simp only [Path.trans_apply]
        split_ifs <;> simp [l, r₀, Path.subpath]
      have hright := strictlyMono_convexComb ht
      obtain ⟨hrf, hrcard⟩ := returns_decrease (q := r₀) hf (Icc.convexComb t 1)
        (hright.strictMonoOn _) (fun a ha => by simpa using hright ha)
        (fun _ _ => rfl) hst (Or.inl (fun a _ =>
          ne_of_gt (hlt.trans_le (Icc.le_convexComb ht.le a))))
      rw [hn] at hrcard
      change p.Homotopic (l.trans r) at herase
      rw [htrans] at herase
      exact herase.trans ((Path.Homotopic.refl_trans r₀).trans (ih _ hrcard r₀ hr₀p hrf rfl))
    · have hs' : 0 < s := lt_of_le_of_ne (show 0 ≤ s from s.property.1) (Ne.symm hs)
      have hfmono := skip_strictMono hs' hlt ht
      have hlp := piecewiseAffine_cast (piecewiseAffine_subpath hp hs') p.source.symm rfl
      obtain ⟨hof, hocard⟩ := returns_decrease (q := l.trans r) hf (skipInterval s t)
        (hfmono.strictMonoOn _) (fun a ha => skip_one ▸ hfmono ha)
        (fun a _ => skip_apply p he a) hst (Or.inl (fun a _ => skip_ne_left hs' hlt ht a))
      rw [hn] at hocard
      exact herase.trans (ih _ hocard (l.trans r) (piecewiseAffine_trans hlp hrp) hof rfl)

theorem simplyConnected_of_polygonalFill : HiPolygonSpec.simplyConnected_of_polygonalFill_type := by
  intro U hU hfill
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨?_, ?_⟩
  · exact isPathConnected_iff_pathConnectedSpace.mp
      (hU.2.1.isConnected_iff_isPathConnected.mp ⟨hU.1, hU.2.2⟩)
  · intro u p
    obtain ⟨q, n, v, hpq, hq, _, _, hf⟩ := polygonalRepresentative U hU u p
    exact hpq.trans (polygon_contracts (fun _ r hp hs => simple_polygon_contracts hU.2.1 hfill r hp hs)
      q (polygonal_piecewiseAffine hq) (hf.subset (fun _ h => ⟨h.1, h.2.2⟩)))

end YeChenII
