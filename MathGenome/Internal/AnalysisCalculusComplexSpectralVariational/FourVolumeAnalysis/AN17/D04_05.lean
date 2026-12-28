import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.RegularConvex

open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17.D04_05
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

theorem minimum : Specs.minimum := by
  intro n U hU f x hb ht hx hm
  refine ⟨hx,hb,ht,le_liminf_of_le (h := ?_)⟩
  have ha : Tendsto (fun h => x + h) (𝓝[{h | h ≠ 0 ∧ x + h ∈ U}] 0) (𝓝[U] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun h hh => hh.2⟩
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : V n)) (s := {h | h ≠ 0 ∧ x + h ∈ U})))
  filter_upwards [ha.eventually (show ∀ᶠ y in 𝓝[U] x, f x ≤ f y from hm)] with h hh
  simp only [inner_zero_left, EReal.coe_zero, sub_zero]
  exact EReal.div_nonneg ((EReal.sub_nonneg (.inr ht) (.inr hb)).2 hh)
    (EReal.coe_nonneg.mpr (norm_nonneg _))

theorem inclusion : Specs.inclusion := by
  intro n U hU f x p hp
  exact ⟨hp.1,hp.2.1,hp.2.2.1,fun _ => x,fun _ => p,fun _ => hp,
    tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩

variable {n : ℕ} {U : Set (V n)} {hU : IsOpen U} {f : V n → EReal}
  {g : V n → ℝ} {x p v : V n}

private lemma expand (a : EReal) (b c d e r t : ℝ) (ht : 0 < t) :
    (a + ↑c - (↑b + ↑d) - ↑(e+r)) / (↑t : EReal) =
      (a - ↑b - ↑e) / (↑t : EReal) + ↑((c-d-r)/t) := by
  have h := EReal.coe_pos.mpr ht
  induction a with
  | bot => simp [EReal.bot_div_of_pos_ne_top h (EReal.coe_ne_top t)]
  | top => simp only [← EReal.coe_add, EReal.top_add_coe, EReal.top_sub_coe,
      EReal.top_div_of_pos_ne_top h (EReal.coe_ne_top t)]
  | coe a =>
    simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_div]
    congr 1
    ring

private lemma regAdd (hp : p ∈ regularSubdiff U hU f x) (hg : HasGradientAt g v x) :
    p + v ∈ regularSubdiff U hU (fun y => f y + ↑(g y)) x := by
  obtain ⟨hx,hb,ht,hl⟩ := hp
  refine ⟨hx,by simp [hb],by simp [ht],?_⟩
  let L := 𝓝[{h | h ≠ 0 ∧ x + h ∈ U}] (0 : V n)
  let u := fun h => (f (x+h) - f x - ↑⟪p,h⟫) / (↑‖h‖ : EReal)
  let w := fun h => (↑((g (x+h) - g x - ⟪v,h⟫)/‖h‖) : EReal)
  have hw : Tendsto w L (𝓝 0) := by
    have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt
    simpa [w, InnerProductSpace.toDual_apply_apply] using
      (EReal.tendsto_coe.mpr (ho.norm_right.tendsto_div_nhds_zero.mono_left
        (show L ≤ 𝓝 0 from nhdsWithin_le_nhds)))
  have hw' : 0 ≤ liminf w L := by
    rcases L.eq_or_neBot with h|h
    · simp [h]
    exact hw.liminf_eq.ge
  refine (show (0 : EReal) ≤ liminf (u+w) L from
    (add_nonneg hl hw').trans EReal.le_liminf_add).trans (le_of_eq (liminf_congr ?_))
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Pi.add_apply, u, w, inner_add_left]
  simpa only [EReal.coe_toReal ht hb] using
    (expand (f (x+h)) (f x).toReal (g (x+h)) (g x) ⟪p,h⟫ ⟪v,h⟫ ‖h‖
      (norm_pos_iff.mpr hh.1)).symm

private lemma limAdd {d : V n → V n}
    (hp : p ∈ limitingSubdiff U hU f x) (hg : ∀ y ∈ U, HasGradientAt g (d y) y)
    (hd : ContinuousOn d U) :
    p + d x ∈ limitingSubdiff U hU (fun y => f y + ↑(g y)) x := by
  obtain ⟨hx,hb,ht,a,q,hr,ha,hf,hq⟩ := hp
  refine ⟨hx,by simp [hb],by simp [ht],a,fun j => q j + d (a j),
    fun j => regAdd (hr j) (hg _ (hr j).1),ha,?_,?_⟩
  · have h := EReal.tendsto_coe.mpr ((hg x hx).hasFDerivAt.continuousAt.tendsto.comp ha)
    exact (EReal.continuousAt_add (p := (f x, ↑(g x))) (.inl ht) (.inl hb)).tendsto.comp
      (hf.prodMk_nhds h)
  · exact hq.add (((hd x hx).continuousAt (hU.mem_nhds hx)).tendsto.comp ha)

theorem smooth_add : Specs.smooth_add := by
  intro n U hU f x g hg
  have hd : ∀ y ∈ U, HasGradientAt g (gradient g y) y :=
    fun y hy => ((hg.differentiableOn one_ne_zero y hy).differentiableAt
      (hU.mem_nhds hy)).hasGradientAt
  have hn : ∀ y ∈ U, HasGradientAt (fun z => -g z) (-gradient g y) y := by
    intro y hy
    change HasFDerivAt _ (InnerProductSpace.toDual ℝ _ (-gradient g y)) y
    rw [map_neg]
    exact (hd y hy).hasFDerivAt.neg
  have hc : ContinuousOn (gradient g) U :=
    (InnerProductSpace.toDual ℝ (V n)).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl)
  have he : (fun y => f y + ↑(g y) + ↑(-g y)) = f := by
    funext y
    rw [EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]
  constructor
  · ext p
    constructor
    · intro hp
      have h := regAdd hp (hn x hp.1)
      rw [he] at h
      exact ⟨_,h,by simp⟩
    · rintro ⟨q,hq,rfl⟩
      exact regAdd hq (hd x hq.1)
  · ext p
    constructor
    · intro hp
      have h := limAdd (d := fun y => -gradient g y) hp hn hc.neg
      rw [he] at h
      exact ⟨_,h,by simp⟩
    · rintro ⟨q,hq,rfl⟩
      exact limAdd hq hd hc

private lemma indZero {K : Set (V n)} (hx : x ∈ K) :
    (toEReal ∘ indicator K) x = 0 := by
  simp only [Function.comp_apply, indicator, ite_eq_left hx]
  rfl

theorem normal : Specs.normal := by
  intro n K x _ hx
  ext p
  let F := toEReal ∘ indicator K
  let Q := fun h : V n => (F (x+h) - F x - ↑⟪p,h⟫) / (↑‖h‖ : EReal)
  let R := fun y : V n => (↑(⟪p,y-x⟫ / ‖y-x‖) : EReal)
  let L := 𝓝[{h | h ≠ 0 ∧ x+h ∈ (Set.univ : Set (V n))}] (0 : V n)
  have he (h : V n) (hh : x+h ∈ K) : Q h = -R (x+h) := by
    simp only [Q, F, indZero hh, indZero hx, R, add_sub_cancel_left,
      sub_zero, zero_sub, ← EReal.coe_neg, ← EReal.coe_div, neg_div]
  have ha : Tendsto (fun h => x+h) (𝓝 (0 : V n)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (show Tendsto (fun h => h) (𝓝 (0 : V n)) (𝓝 0) from tendsto_id)
  constructor
  · intro hp
    have hl : 0 ≤ liminf Q L := hp.2.2.2
    change limsup R (𝓝[K \ {x}] x) ≤ 0
    refine (limsup_le_iff).2 fun b hb => ?_
    have hs : Tendsto (fun y => y-x) (𝓝[K \ {x}] x) L := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (show Tendsto (fun y => y) (𝓝[K \ {x}] x) (𝓝 x) from
          tendsto_id.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := x))
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨sub_ne_zero.mpr hy.2,Set.mem_univ _⟩
    filter_upwards [hs.eventually ((le_liminf_iff).1 hl (-b) (by simpa using hb)),
      self_mem_nhdsWithin] with y hy hk
    rw [he _ (by simpa using hk.1), add_sub_cancel] at hy
    exact EReal.neg_lt_neg_iff.mp hy
  · intro hp
    change limsup R (𝓝[K \ {x}] x) ≤ 0 at hp
    refine ⟨Set.mem_univ _,by rw [indZero hx]; simp,by rw [indZero hx]; simp,?_⟩
    change 0 ≤ liminf Q L
    refine (le_liminf_iff).2 fun b hb => ?_
    have hh := eventually_nhdsWithin_iff.mp ((limsup_le_iff).1 hp (-b) (by simpa using hb))
    filter_upwards [(ha.mono_left (show L ≤ 𝓝 0 from nhdsWithin_le_nhds)).eventually hh,
      self_mem_nhdsWithin] with h hy hL
    by_cases hk : x+h ∈ K
    · rw [he _ hk]
      apply EReal.neg_lt_neg_iff.mp
      rw [neg_neg]
      exact hy ⟨hk,by simpa using hL.1⟩
    · have hv : F (x+h) = ⊤ := by
        simp only [F, Function.comp_apply, indicator, ite_eq_right hk]
        rfl
      have hz : F x = 0 := indZero hx
      unfold Q
      rw [hv, hz, sub_zero, EReal.top_sub_coe,
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (norm_pos_iff.mpr hL.1))
          (EReal.coe_ne_top _)]
      exact hb.trans_le le_top

theorem isolated : Specs.isolated := by
  intro n K x hc hx hi
  rw [normal K x hc hx, hi]
  simp

theorem convex_normal : Specs.convex_normal := by
  intro n K x _ hx hc
  have he (y : V n) (r : ℝ) : indicator K y ≤ (r : WithTop ℝ) ↔ y ∈ K ∧ 0 ≤ r := by
    by_cases hy : y ∈ K <;> simp [indicator,hy]
  have hi : IsConvex (indicator K) := by
    intro y hy z hz a b ha hb hab
    obtain ⟨hyK, hyr⟩ := (he y.1 y.2).mp hy
    obtain ⟨hzK, hzr⟩ := (he z.1 z.2).mp hz
    exact (he _ _).mpr ⟨hc hyK hzK ha hb hab,
      add_nonneg (mul_nonneg ha hyr) (mul_nonneg hb hzr)⟩
  have h0 : indicator K x = ↑(0 : ℝ) := by simp [indicator,hx]
  have hf : indicator K x < ⊤ := by rw [h0]; simp
  rw [(regular_limiting_eq_convex (indicator K) ⟨x,hf⟩ hi x hf Set.univ isOpen_univ
    (Set.mem_univ x)).1]
  ext p
  change (∃ r : ℝ, indicator K x = ↑r ∧
    ∀ z, (↑(r + ⟪p,z-x⟫) : WithTop ℝ) ≤ indicator K z) ↔ ∀ y ∈ K, ⟪p,y-x⟫ ≤ 0
  constructor
  · rintro ⟨r,hr,hs⟩ y hy
    have hr0 : r = 0 := WithTop.coe_injective (hr.symm.trans h0)
    simpa [indicator,hy,hr0] using hs y
  · intro hp
    refine ⟨0,h0,fun y => ?_⟩
    by_cases hy : y ∈ K
    · simpa [indicator,hy] using hp y hy
    simp [indicator,hy]

end FourVolumeAnalysis.AN17.D04_05
