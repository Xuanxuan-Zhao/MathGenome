import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BoxBM
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BoxQuantiles
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set Filter Topology
open scoped Pointwise
noncomputable section
namespace A056.BoxBM
open BoxQuantiles
variable {n : ℕ}

theorem IsBoxUnion.compact {K : Set (E n)} (h : IsBoxUnion K) : IsCompact K := by
  obtain ⟨B,rfl⟩ := h
  exact B.finite_toSet.isCompact_biUnion fun b _ => compact_base b

private def tail (x : E (n+1)) : E n := WithLp.toLp 2 (fun i : Fin n => x i.succ)
private def split (x : E (n+1)) := (x 0, tail x)

private theorem preserving : MeasurePreserving (@split n) volume volume := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin n))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (n+1))))
  convert h using 1
  funext x
  apply Prod.ext
  · rfl
  ext i
  change x i.succ = x ((0 : Fin (n+1)).succAbove i)
  rw [Fin.succAbove_zero]

private theorem split_inj : Function.Injective (@split n) := by
  intro x y e
  ext i
  cases i using Fin.cases with
  | zero => exact congrArg Prod.fst e
  | succ j => exact congrArg (fun p : ℝ × E n => p.2 j) e

private theorem split_cont : Continuous (@split n) := by
  unfold split tail
  fun_prop

private def cut (b : Box (n+1)) : Box n :=
  ⟨b.left 0, b.right 0, tail b.left, tail b.right⟩

private theorem toRegion {K : Set (E (n+1))} (h : IsBoxUnion K) :
    ∃ B : Finset (Box n), split '' K = region B := by
  classical
  obtain ⟨B,rfl⟩ := h
  refine ⟨B.image cut, ?_⟩
  have e (b : Box (n+1)) :
      split '' b.base = Icc (cut b).lo (cut b).hi ×ˢ (cut b).base := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨z,hz,eq⟩
      rw [← eq]
      exact ⟨hz 0, fun i => hz i.succ⟩
    · rintro ⟨hx,hy⟩
      refine ⟨WithLp.toLp 2 (Fin.cons x (WithLp.ofLp y)), ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hx
        | succ j =>
          change (Fin.cons (α := fun _ : Fin (n+1) => ℝ) x y.ofLp) j.succ ∈ _
          rw [Fin.cons_succ]
          exact hy j
      · apply Prod.ext
        · rfl
        ext i
        exact Fin.cons_succ (α := fun _ : Fin (n+1) => ℝ) x y.ofLp i
  simp only [region, image_iUnion, Finset.set_biUnion_finset_image, e]

private theorem sections (B : Finset (Box n)) (x : ℝ) :
    IsBoxUnion (Prod.mk x ⁻¹' region B) := by
  classical
  refine ⟨B.filter fun b => x ∈ Icc b.lo b.hi, ?_⟩
  ext y
  simp [region, and_assoc]
  grind

private theorem split_vol {K : Set (E (n+1))} (h : IsCompact K) :
    volume (split '' K) = volume K := by
  simpa only [preimage_image_eq _ split_inj] using
    (preserving.measure_preimage (h.image split_cont).measurableSet.nullMeasurableSet).symm

private theorem scale {K : Set (E n)} (h : IsBoxUnion K) {r : ℝ} (hr : 0 < r) :
    IsBoxUnion (r • K) := by
  classical
  obtain ⟨B,rfl⟩ := h
  let f := fun b : Box n => Box.mk 0 0 (r • b.left) (r • b.right)
  refine ⟨B.image f, ?_⟩
  have e (b : Box n) : (fun x => r • x) '' b.base = (f b).base := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      exact ⟨mul_le_mul_of_nonneg_left (hy i).1 hr.le, mul_le_mul_of_nonneg_left (hy i).2 hr.le⟩
    intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    intro i
    change b.left i ≤ r⁻¹ * x i ∧ r⁻¹ * x i ≤ b.right i
    rw [le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr]
    exact hx i
  change (fun x => r • x) '' _ = _
  simp only [image_iUnion, Finset.set_biUnion_finset_image, e]

private theorem numerical {f g v t : ℝ} (hn : 1 ≤ n) (hf : 0 < f) (hg : 0 < g)
    (hv : 0 ≤ v) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : (1-t)*f^(1/(n:ℝ)) + t*g^(1/(n:ℝ)) ≤ v^(1/(n:ℝ))) :
    1 ≤ |(1-t)/f + t/g| * v := by
  rw [one_div] at h
  let x := f ^ (n:ℝ)⁻¹
  let y := g ^ (n:ℝ)⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos hf _
  have hy : 0 < y := Real.rpow_pos_of_pos hg _
  have ht₀ := ht.1
  have ht₁ := sub_pos.mpr ht.2
  have hsum : 1-t+t = 1 := sub_add_cancel _ _
  have ha : 1 ≤ ((1-t)*x⁻¹ + t*y⁻¹) * ((1-t)*x + t*y) := by
    have e : ((1-t)*x⁻¹ + t*y⁻¹) * ((1-t)*x + t*y) =
        1 + (1-t)*t*(x-y)^2/(x*y) := by field_simp; ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have hb := (convexOn_pow (𝕜 := ℝ) n).2 (show x⁻¹ ∈ Ici 0 from (inv_pos.mpr hx).le)
    (show y⁻¹ ∈ Ici 0 from (inv_pos.mpr hy).le) ht₁.le ht₀.le hsum
  have hn' : n ≠ 0 := by omega
  simp only [smul_eq_mul, inv_pow, x, y, Real.rpow_inv_natCast_pow hf.le hn',
    Real.rpow_inv_natCast_pow hg.le hn'] at hb
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (1-t)*x + t*y) h n
  rw [Real.rpow_inv_natCast_pow hv hn'] at hc
  have hd := pow_le_pow_left₀ zero_le_one ha n
  rw [one_pow, mul_pow] at hd
  rw [abs_of_pos (by positivity), div_eq_mul_inv, div_eq_mul_inv]
  exact hd.trans (mul_le_mul hb hc (by positivity) (by positivity))

private theorem fubini (M : Set (ℝ × E n)) (hm : IsCompact M) :
    Integrable (fun x => volume.real (Prod.mk x ⁻¹' M)) ∧
    (∫ x, volume.real (Prod.mk x ⁻¹' M)) = volume.real M := by
  let f := M.indicator (1 : ℝ × E n → ℝ)
  have hf : Integrable f (volume.prod volume) :=
    (integrable_indicator_iff hm.measurableSet).mpr
      (integrableOn_const hm.measure_lt_top.ne)
  have e : (fun x => volume.real (Prod.mk x ⁻¹' M)) = fun x => ∫ y, f (x,y) := by
    funext x
    rw [← integral_indicator_one (measurable_prodMk_left hm.measurableSet)]
    rfl
  rw [e]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [← integral_prod f hf]
  exact integral_indicator_one hm.measurableSet

private theorem derivQ {B : Finset (Box n)} {D : Set ℝ} {a : ℝ → ℝ}
    (ha : Quantile B D a) {u : ℝ} (hu : u ∈ good D) :
    HasDerivAt a (1 / area B (a u)) u := by
  have ho : IsOpen (good D) := isOpen_Ioo.sdiff ha.finite.isClosed
  obtain ⟨l,r,hlu,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hu)
  apply (((hasDerivAt_id' u).sub_const u).div_const (area B (a u)) |>.const_add (a u)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hlu] with v hv
  exact (ha.affine l r H u hlu v hv).2

private theorem integrate {B C : Finset (Box n)} {D F : Set ℝ} {a b : ℝ → ℝ}
    (ha : Quantile B D a) (hb : Quantile C F b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (g : ℝ → ℝ) (hi : Integrable g) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ u ∈ good (D ∪ F),
      1 ≤ |(1-t)/area B (a u) + t/area C (b u)| * g (height a b t u)) :
    1 ≤ ∫ x, g x := by
  let s := good (D ∪ F)
  let m := fun u => (1-t)/area B (a u) + t/area C (b u)
  have hf := ha.finite.union hb.finite
  have hs : MeasurableSet s := measurableSet_Ioo.diff hf.measurableSet
  have hj : InjOn (height a b t) s :=
    (interpolation ha hb t ht).1.injOn.mono sdiff_subset
  have hd : ∀ u ∈ s, HasDerivWithinAt (height a b t) (m u) s u := by
    intro u hu
    have da := derivQ ha (u := u) ⟨hu.1, fun e => hu.2 (.inl e)⟩
    have db := derivQ hb (u := u) ⟨hu.1, fun e => hu.2 (.inr e)⟩
    simpa only [m, mul_one_div] using!
      (((da.const_mul (1-t)).add (db.const_mul t)).hasDerivWithinAt (s := s))
  have he : volume.real s = 1 := by
    have hz := hf.countable.measure_zero (μ := volume)
    unfold s good
    rw [measureReal_sdiff_null (by simp [Measure.real, hz]) (by simp [hz]),
      Real.volume_real_Ioo]
    norm_num
  calc
    1 = ∫ _ in s, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, he, one_mul]
    _ ≤ ∫ x in s, |m x| • g (height a b t x) := by
      apply setIntegral_mono_on _ ((integrableOn_image_iff_integrableOn_abs_deriv_smul
        hs hd hj g).mp hi.integrableOn) hs h
      exact integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
    _ = ∫ x in height a b t '' s, g x :=
      (integral_image_eq_integral_abs_deriv_smul hs hd hj g).symm
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hg) hi

private def BM (d : ℕ) : Prop :=
  ∀ K L : Set (E d), IsBoxUnion K → IsBoxUnion L →
    K.Nonempty → L.Nonempty → ∀ t ∈ Icc (0 : ℝ) 1,
    (1-t) * volume.real K ^ (1 / (d : ℝ)) + t * volume.real L ^ (1 / (d : ℝ)) ≤
      volume.real ((1-t) • K + t • L) ^ (1 / (d : ℝ))

private theorem normalized (hn : 1 ≤ n) (ih : BM n) {K L : Set (E (n+1))}
    (hk : IsBoxUnion K) (hl : IsBoxUnion L) (ek : volume K = 1) (el : volume L = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 ≤ volume.real ((1-t) • K + t • L) := by
  obtain ⟨B,hB⟩ := toRegion hk
  obtain ⟨C,hC⟩ := toRegion hl
  obtain ⟨D,a,ha⟩ := existence hn B (by rw [← hB, split_vol hk.compact, ek])
  obtain ⟨F,b,hb⟩ := existence hn C (by rw [← hC, split_vol hl.compact, el])
  let M := split '' ((1-t) • K + t • L)
  have hc := (hk.compact.smul (1-t)).add (hl.compact.smul t)
  have hm : IsCompact M := hc.image split_cont
  obtain ⟨hi,he⟩ := fubini M hm
  rw [Measure.real, ← split_vol hc]
  change 1 ≤ volume.real M
  rw [← he]
  apply integrate ha hb ht _ hi (fun _ => measureReal_nonneg)
  intro u hu
  have hf := ha.positive u ⟨hu.1,fun e => hu.2 (.inl e)⟩
  have hg := hb.positive u ⟨hu.1,fun e => hu.2 (.inr e)⟩
  apply numerical hn hf hg measureReal_nonneg ht
  let X := Prod.mk (a u) ⁻¹' region B
  let Y := Prod.mk (b u) ⁻¹' region C
  let Z := Prod.mk (height a b t u) ⁻¹' M
  have hz : IsCompact Z := (hm.image continuous_snd).of_isClosed_subset
    (hm.isClosed.preimage (continuous_const.prodMk continuous_id))
    (fun y hy => ⟨(_, y), hy, rfl⟩)
  have sub : (1-t) • X + t • Y ⊆ Z := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    change (a u,x) ∈ region B at hx
    change (b u,y) ∈ region C at hy
    rw [← hB] at hx
    rw [← hC] at hy
    obtain ⟨p,hp,ep⟩ := hx
    obtain ⟨q,hq,eq⟩ := hy
    refine ⟨(1-t) • p + t • q, ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩, ?_⟩
    change split ((1-t) • p + t • q) = (1-t) • (a u,x) + t • (b u,y)
    rw [← ep, ← eq]
    rfl
  have hx : X.Nonempty := by
    by_contra! h
    change 0 < volume.real X at hf
    simp [h] at hf
  have hy : Y.Nonempty := by
    by_contra! h
    change 0 < volume.real Y at hg
    simp [h] at hg
  exact (ih X Y (sections _ _) (sections _ _) hx hy t (Ioo_subset_Icc_self ht)).trans
    (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono sub hz.measure_lt_top.ne) (by positivity))

private theorem translate_le {K L : Set (E n)} (hk : IsCompact K) (hl : IsCompact L)
    (hne : K.Nonempty) : volume.real L ≤ volume.real (K + L) := by
  obtain ⟨x,hx⟩ := hne
  rw [Measure.real, ← measure_vadd volume x L]
  exact measureReal_mono (fun _ ⟨y,hy,e⟩ => ⟨x,hx,y,hy,e⟩) (hk.add hl).measure_ne_top

private theorem line {K L : Set (E 1)} (hk : IsCompact K) (hl : IsCompact L)
    (hne : K.Nonempty) (hne' : L.Nonempty) :
    volume.real K + volume.real L ≤ volume.real (K+L) := by
  have hc : Continuous (fun x : E 1 => x 0) := by fun_prop
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hne hc.continuousOn
  obtain ⟨y,hy,hmin⟩ := hl.exists_isMinOn hne' hc.continuousOn
  have hd : AEDisjoint volume (y +ᵥ K) (x +ᵥ L) := by
    apply measure_mono_null _ (measure_singleton (x+y))
    rintro z ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    change y + a = z at ea
    change x + b = z at eb
    have ha' : a 0 ≤ x 0 := hmax ha
    have hb' : y 0 ≤ b 0 := hmin hb
    have e₁ : y 0 + a 0 = z 0 := congrArg (fun p : E 1 => p 0) ea
    have e₂ : x 0 + b 0 = z 0 := congrArg (fun p : E 1 => p 0) eb
    show z = x+y
    ext i
    rw [Subsingleton.elim i 0]
    change z 0 = x 0 + y 0
    linarith
  have hs : (y +ᵥ K) ∪ (x +ᵥ L) ⊆ K + L := by
    rintro _ (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
    · exact ⟨a,ha,y,hy,add_comm _ _⟩
    · exact ⟨x,hx,b,hb,rfl⟩
  have h := measureReal_mono hs (hk.add hl).measure_ne_top (μ := volume)
  rw [measureReal_union₀ (hl.vadd x).measurableSet.nullMeasurableSet hd
    (hk.vadd y).measure_ne_top (hl.vadd x).measure_ne_top] at h
  simpa only [Measure.real, measure_vadd] using h

private theorem vol_scale (K : Set (E n)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • K) = r^n * volume.real K := by
  rw [Measure.real, volume.addHaar_smul_of_nonneg hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [E, Measure.real]

private theorem root_scale (hn : 1 ≤ n) (K : Set (E n)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • K) ^ (1/(n:ℝ)) = r * volume.real K ^ (1/(n:ℝ)) := by
  rw [vol_scale K hr, one_div, Real.mul_rpow (by positivity) measureReal_nonneg,
    Real.pow_rpow_inv_natCast hr (by omega)]

private theorem unit_volume (hn : 1 ≤ n) {K : Set (E n)} (h : 0 < volume.real K) :
    volume ((volume.real K ^ (1/(n:ℝ)))⁻¹ • K) = 1 := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  change volume.real _ = _
  rw [vol_scale _ (by positivity), one_div, inv_pow,
    Real.rpow_inv_natCast_pow h.le (by omega), inv_mul_cancel₀ h.ne']

private theorem positive (hn : 1 ≤ n) (ih : BM n) {K L : Set (E (n+1))}
    (hk : IsBoxUnion K) (hl : IsBoxUnion L) (hK : 0 < volume.real K)
    (hL : 0 < volume.real L) :
    volume.real K ^ (1/((n+1:ℕ):ℝ)) + volume.real L ^ (1/((n+1:ℕ):ℝ)) ≤
    volume.real (K+L) ^ (1/((n+1:ℕ):ℝ)) := by
  let p := 1/((n+1:ℕ):ℝ)
  let x := volume.real K ^ p
  let y := volume.real L ^ p
  have hx : 0 < x := Real.rpow_pos_of_pos hK _
  have hy : 0 < y := Real.rpow_pos_of_pos hL _
  have hs := add_pos hx hy
  have ht : y/(x+y) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hy hs, (div_lt_one hs).mpr (by linarith)⟩
  have h := normalized hn ih (scale hk (inv_pos.mpr hx)) (scale hl (inv_pos.mpr hy))
    (unit_volume (by omega) hK) (unit_volume (by omega) hL) ht
  have e₁ : (1-y/(x+y))*x⁻¹ = (x+y)⁻¹ := by field_simp; ring
  have e₂ : y/(x+y)*y⁻¹ = (x+y)⁻¹ := by field_simp
  have ed : (x+y)⁻¹ • (K+L) = (x+y)⁻¹ • K + (x+y)⁻¹ • L :=
    Set.image_add (DistribSMul.toAddMonoidHom (E (n+1)) (x+y)⁻¹)
  rw [smul_smul, smul_smul, e₁, e₂, ← ed] at h
  have he := Real.rpow_le_rpow zero_le_one h (show 0 ≤ p by unfold p; positivity)
  unfold p at he
  rw [Real.one_rpow, root_scale (by omega) _ (inv_pos.mpr hs).le,
    le_inv_mul_iff₀ hs, mul_one] at he
  exact he

private theorem additive (hn : 1 ≤ n) (ih : ∀ m, 1 ≤ m → m < n → BM m)
    {K L : Set (E n)} (hk : IsBoxUnion K) (hl : IsBoxUnion L)
    (hne : K.Nonempty) (hne' : L.Nonempty) :
    volume.real K ^ (1/(n:ℝ)) + volume.real L ^ (1/(n:ℝ)) ≤
    volume.real (K+L) ^ (1/(n:ℝ)) := by
  have hp : 0 < 1/(n:ℝ) := by positivity
  rcases (measureReal_nonneg (μ := volume) (s := K)).eq_or_lt with h|h
  · rw [← h, Real.zero_rpow hp.ne', zero_add]
    exact Real.rpow_le_rpow measureReal_nonneg (translate_le hk.compact hl.compact hne) hp.le
  rcases (measureReal_nonneg (μ := volume) (s := L)).eq_or_lt with g|g
  · rw [← g, Real.zero_rpow hp.ne', add_zero, add_comm K]
    exact Real.rpow_le_rpow measureReal_nonneg (translate_le hl.compact hk.compact hne') hp.le
  cases n with
  | zero => omega
  | succ m =>
    by_cases hm : m = 0
    · subst m
      simpa using line hk.compact hl.compact hne hne'
    exact positive (by omega) (ih m (by omega) (by omega)) hk hl h g

theorem inequality : inequalitySpec := by
  intro d hd
  change BM d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K L hk hl hK hL t ht
    rcases ht.1.eq_or_lt with e|ht₀
    · subst t
      simp [Set.zero_smul_set hL]
    rcases ht.2.eq_or_lt with e|ht₁
    · subst t
      simp [Set.zero_smul_set hK]
    have hs := sub_pos.mpr ht₁
    rw [← root_scale hd K hs.le, ← root_scale hd L ht₀.le]
    exact additive hd (fun m hm lt => ih m lt hm) (scale hk hs) (scale hl ht₀)
      (smul_set_nonempty.mpr hK) (smul_set_nonempty.mpr hL)

end A056.BoxBM
