import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicComplexConnection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicRoughSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_01
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSchauder
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
open Set
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Parabolic.C06_04
open Sobolev hiding Holder holderNorm
open Systems IndexGeometry.GEO12.Localization Flat
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
variable {G : Background E} {I J : Set ℝ} {α l L H T T₀ r s : ℝ} {k : ℕ}
  {v f : Path E} {A : LinearData E}

lemma restrict_holder (hi : UniqueDiffOn ℝ I) (hj : UniqueDiffOn ℝ J) (h : J ⊆ I)
    (hv : v ∈ Holder G.atlas I k α) :
    v ∈ Holder G.atlas J k α ∧ holderNorm G.atlas J k α v ≤ holderNorm G.atlas I k α v := by
  have aux (j i) := restrict_jets (Charts.domain_open (E := E) G.closed
    (G.atlas.center j)).uniqueDiffOn (Charts.domain_open (E := E) G.closed
    (G.atlas.center j)).uniqueDiffOn hi hj (Subset.refl _) h (hv.2.2.2.2 j i) (show EqOn (fun p : X M × ℝ => component G.atlas (v p.2) j i p.1) _ _ from fun _ _ => rfl)
  have hn : holderNorm G.atlas J k α v ≤ holderNorm G.atlas I k α v :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      restrict_norm (Subset.refl _) h (aux j i).2
  exact ⟨⟨G.closed,hv.2.1,hv.2.2.1,hn.trans_lt hv.2.2.2.1,fun j i => (aux j i).1⟩,hn⟩

lemma restrict_linear (h : J ⊆ I) (ha : LinearSystem G I α l L A) :
    LinearSystem G J α l L A ∧ coefficientNorm G.atlas J α A ≤ coefficientNorm G.atlas I α A := by
  have sup {V : Type} [NormedAddCommGroup V] (D : Set (X M)) (g : Fn M V) :
      supCost (M := M) (D ×ˢ J) g ≤ supCost (M := M) (D ×ˢ I) g :=
    iSup_le fun p => iSup_le fun hp => le_iSup_of_le p
      (le_iSup_of_le (prod_mono (Subset.refl D) h hp) le_rfl)
  have semi {V : Type} [NormedAddCommGroup V] (D : Set (X M)) (g : Fn M V) :
      seminorm (M := M) (D ×ˢ J) α g ≤ seminorm (M := M) (D ×ˢ I) α g :=
    iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
      le_iSup_of_le p (le_iSup_of_le (prod_mono (Subset.refl D) h hp)
        (le_iSup_of_le q (le_iSup_of_le (prod_mono (Subset.refl D) h hq) le_rfl)))
  have hn : coefficientNorm G.atlas J α A ≤ coefficientNorm G.atlas I α A := by
    apply Finset.sum_le_sum
    intro j _
    dsimp only
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sup _ _) (semi _ _))
      (sup _ _)) (semi _ _)) (sup _ _)) (semi _ _)
  obtain ⟨a,b,c,d,e,g,u⟩ := ha
  exact ⟨⟨a,b,c,d,hn.trans_lt e,fun j p hp => g j p ⟨hp.1,h hp.2⟩,
    fun y x hx t ht => u y x hx t (h ht)⟩,hn⟩

lemma restrict_time (hi : UniqueDiffOn ℝ I) (hj : UniqueDiffOn ℝ J) (h : J ⊆ I)
    (hv : v ∈ Holder G.atlas I 2 α) {t : ℝ} (ht : t ∈ J) :
    timeDerivative J v t = timeDerivative I v t := by
  funext x
  obtain ⟨j,hj'⟩ : ∃ j, 0 < G.atlas.cut j x := by
    by_contra! hn
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    rw [G.atlas.unity x trivial] at hh
    exact one_pos.not_ge hh
  let a := G.atlas.center j
  have hx : x ∈ patch E a := G.atlas.subordinate _ (subset_tsupport _ hj'.ne')
  have hy : chart a x ∈ domain E a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  have hd (i) : DifferentiableWithinAt ℝ (fun u => E.coord a x (v u x) i) I t := by
    have hc := ((hv.2.2.2.2 j i 1 (by decide)).1 _ hy).differentiableOn
      (by simp) t (h ht)
    have eq (u : ℝ) : component G.atlas (v u) j i (chart a x) =
        (G.atlas.cut j x : K) * E.coord a x (v u x) i :=
      congrArg (fun y => (G.atlas.cut j y : K) * E.coord a y (v u y) i) ((chart a).left_inv hx.1)
    simp only [eq] at hc
    have hn : (G.atlas.cut j x : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hj'.ne'
    simpa only [inv_mul_cancel_left₀ hn] using hc.const_mul (G.atlas.cut j x : K)⁻¹
  apply (E.coord a x).injective
  funext i
  rw [← Bundle.time_chart a x v (hj t ht) (fun i => (hd i).mono h),
      ← Bundle.time_chart a x v (hi t (h ht)) hd]
  exact ((hd i).hasDerivWithinAt.mono h).derivWithin (hj t ht)

lemma sup_le_norm (G : Background E) (I : Set ℝ) (v : Path E) (α : ℝ) :
    uniformCost G I v ≤ holderNorm G.atlas I 2 α v := by
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (jet_summand (i := 0) (j := 0) (by decide))
  refine le_trans ?_ (le_self_add.trans le_self_add)
  apply iSup_le fun p => iSup_le fun hp => le_iSup_of_le p (le_iSup_of_le hp ?_)
  simp only [mixed,norm_iteratedFDerivWithin_zero,le_refl]

lemma increment (hs : 0 < s) (hr : r ∈ Icc 0 s)
    (hv : v ∈ Holder G.atlas (Icc 0 s) 2 α) :
    uniformCost G (Icc 0 s) v ≤ uniformCost G (Icc 0 r) v +
      holderNorm G.atlas (Icc 0 s) 2 α v * ENNReal.ofReal (s-r) := by
  unfold uniformCost holderNorm
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let D := domain E (G.atlas.center j) univ
  let g : Fn M K := fun p => component G.atlas (v p.2) j i p.1
  let B := localNorm (M := M) D (Icc 0 s) 2 α g
  have hb : B < ⊤ := by
    refine lt_of_le_of_lt ?_ hv.2.2.2.1
    unfold holderNorm
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    exact le_rfl
  have hc : controlled (M := M) D (Icc 0 s) 2 α B.toReal g :=
    ⟨hv.2.2.2.2 j i,(ENNReal.ofReal_toReal hb.ne).symm.le⟩
  refine iSup_le fun p => iSup_le fun hp => ?_
  let u := min r p.2
  have hu : u ∈ Icc 0 r := ⟨le_min hr.1 hp.2.1,min_le_left _ _⟩
  have hu' : u ∈ Icc 0 s := ⟨hu.1,hu.2.trans hr.2⟩
  have hd : |p.2-u| ≤ s-r := by
    unfold u
    rcases le_total r p.2 with h|h
    · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_le_sub hp.2.2 le_rfl
    · simp [min_eq_right h,hr.2]
  have ht := time_increment hs ENNReal.toReal_nonneg hc hp.2 hu' hp.1
  have he : ‖g p‖ ≤ ‖g (p.1,u)‖ + B.toReal * (s-r) := by
    have := norm_sub_norm_le (g p) (g (p.1,u))
    exact sub_le_iff_le_add'.mp (this.trans (ht.trans
      (mul_le_mul_of_nonneg_left hd ENNReal.toReal_nonneg)))
  refine (ENNReal.ofReal_le_ofReal he).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · exact le_iSup_of_le (p.1,u) (le_iSup_of_le ⟨hp.1,hu⟩ le_rfl)
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb.ne]

/-- A uniform estimate on prefixes absorbs the supremum term in finitely
many time steps. No maximum principle or sign of the lower terms is needed. -/
lemma absorb {C : ℝ} (hc : 0 < C) (_hT₀ : 0 < T₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ T ∈ Ioc 0 T₀, ∀ (U X : ℝ → ℝ≥0∞) (D : ℝ≥0∞),
    D ≠ ⊤ → U 0 ≤ D →
    (∀ s ∈ Ioc 0 T, X s ≠ ⊤ ∧ U s ≤ X s ∧ X s ≤ ENNReal.ofReal C * (D + U s)) →
    (∀ s ∈ Ioc 0 T, ∀ r ∈ Icc 0 s, U s ≤ U r + X s * ENNReal.ofReal (s-r)) →
    X T ≤ ENNReal.ofReal B * D := by
  let δ := (2*C)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (T₀ / δ)
  refine ⟨C * (1 + 3^n),by positivity,?_⟩
  intro T ht U X D hD h0 he hi
  have hu (s) (hs : s ∈ Icc 0 T) : U s ≠ ⊤ := by
    rcases hs.1.eq_or_lt with h|h
    · rw [← h]
      exact ne_top_of_le_ne_top hD h0
    exact ne_top_of_le_ne_top (he s ⟨h,hs.2⟩).1 (he s ⟨h,hs.2⟩).2.1
  have hx (s) (hs : s ∈ Ioc 0 T) :
      (X s).toReal ≤ C * (D.toReal + (U s).toReal) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hD,hu s ⟨hs.1.le,hs.2⟩⟩)) (he s hs).2.2
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_add hD (hu s ⟨hs.1.le,hs.2⟩)] at h
  have step (m : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (hm : s ≤ m * δ) :
      (U s).toReal ≤ 3^m * D.toReal := by
    induction m generalizing s with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hm
      rw [le_antisymm hm hs.1,pow_zero,one_mul]
      exact ENNReal.toReal_mono hD h0
    | succ m ih =>
      have h3 : D.toReal ≤ 3^m * D.toReal :=
        le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ (by norm_num))
      rw [pow_succ]
      rcases hs.1.eq_or_lt with h|h
      · rw [← h]
        linarith [ENNReal.toReal_mono hD h0,ENNReal.toReal_nonneg (a := D)]
      let r := max 0 (s-δ)
      have hr : r ∈ Icc 0 s := ⟨le_max_left _ _,max_le hs.1 (by linarith)⟩
      have hs' : s ∈ Ioc 0 T := ⟨h,hs.2⟩
      have hrec := ih r ⟨hr.1,hr.2.trans hs.2⟩ (max_le (by positivity)
        (by push_cast at hm; linarith))
      have hinc := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨hu r ⟨hr.1,hr.2.trans hs.2⟩,ENNReal.mul_ne_top (he s hs').1
          ENNReal.ofReal_ne_top⟩) (hi s hs' r hr)
      rw [ENNReal.toReal_add (hu r ⟨hr.1,hr.2.trans hs.2⟩)
        (ENNReal.mul_ne_top (he s hs').1 ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2)] at hinc
      have hl : (X s).toReal * (s-r) ≤ (D.toReal + (U s).toReal)/2 := by
        calc
          _ ≤ C * (D.toReal + (U s).toReal) * δ :=
            mul_le_mul (hx s hs') (by linarith [show s-δ ≤ r from le_max_right _ _])
              (sub_nonneg.mpr hr.2) (by positivity)
          _ = _ := by unfold δ; field_simp
      linarith
  have hf := step n T ⟨ht.1.le,le_rfl⟩ (ht.2.trans ((div_lt_iff₀ hd).mp hn).le)
  apply (ENNReal.toReal_le_toReal (he T ⟨ht.1,le_rfl⟩).1
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact (hx T ⟨ht.1,le_rfl⟩).trans (by nlinarith [mul_le_mul_of_nonneg_left hf hc.le])

theorem a_priori (G : Background E) (α l L H T₀ : ℝ) (hH : 0 ≤ H) (hT₀ : 0 < T₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ T ∈ Ioc 0 T₀,
    let I := Icc 0 T
    ∀ A : LinearData E, LinearSystem G I α l L A →
    coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H →
    ∀ f ∈ Holder G.atlas I 0 α, ∀ z : Field E,
    (fun _ => z) ∈ Holder G.atlas I 2 α →
    ∀ v, Solution G I α A f z v →
      holderNorm G.atlas I 2 α v ≤ ENNReal.ofReal B *
        (holderNorm G.atlas I 0 α f + holderNorm G.atlas I 2 α (fun _ => z)) := by
  obtain ⟨C,hc,est⟩ := closed_schauder G α l L H T₀ hT₀ hH
  obtain ⟨B,hb,bound⟩ := absorb hc hT₀
  refine ⟨B,hb,?_⟩
  intro T ht I A ha hn f hf z hz v hv
  obtain ⟨hv,hz',he⟩ := hv
  subst z
  apply bound T ht (fun s => uniformCost G (Icc 0 s) v)
    (fun s => holderNorm G.atlas (Icc 0 s) 2 α v)
  · exact ENNReal.add_ne_top.mpr ⟨hf.2.2.2.1.ne,hz.2.2.2.1.ne⟩
  · refine le_trans ?_ (le_add_self.trans le_rfl : holderNorm G.atlas I 2 α
      (fun _ => v 0) ≤ _ + holderNorm G.atlas I 2 α (fun _ => v 0))
    refine le_trans ?_ (sup_le_norm G I (fun _ => v 0) α)
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    refine iSup_le fun p => iSup_le fun hp => ?_
    have ep : p.2 = 0 := le_antisymm hp.2.2 hp.2.1
    apply le_iSup_of_le p
    apply le_iSup_of_le (show p ∈ domain E (G.atlas.center j) univ ×ˢ I from
      ⟨hp.1,ep ▸ left_mem_Icc.mpr ht.1.le⟩)
    simp only [ep,le_refl]
  · intro s hs
    have h := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
    have hi := uniqueDiffOn_Icc ht.1
    have hj := uniqueDiffOn_Icc hs.1
    have vs := (restrict_holder hi hj h hv).1
    have fs := restrict_holder hi hj h hf
    have zs := restrict_holder hi hj h hz
    have as' := restrict_linear h ha
    refine ⟨vs.2.2.2.1.ne,sup_le_norm _ _ _ _,?_⟩
    have eq (t) (ht' : t ∈ Icc 0 s) :
        timeDerivative (Icc 0 s) v t - linearOperator G A v t = f t := by
      rw [restrict_time hi hj h hv ht']
      exact he t (h ht')
    exact (est 0 s hs.1 (by simpa using hs.2.trans ht.2) A as'.1 (as'.2.trans hn)
      v vs f fs.1 eq).trans (mul_le_mul_right (add_le_add_left
        (add_le_add fs.2 zs.2) _) _)
  · intro s hs r hr
    exact increment hs.1 hr (restrict_holder (uniqueDiffOn_Icc ht.1)
      (uniqueDiffOn_Icc hs.1) (Icc_subset_Icc le_rfl hs.2) hv).1

section Subtraction
variable {D : Set (X M)} {u w : Fn M K}

lemma mixed_sub (hd : UniqueDiffOn ℝ D) (hi : UniqueDiffOn ℝ I)
    (hu : Regular (M := M) D I k u) (hw : Regular (M := M) D I k w) :
    Regular (M := M) D I k (u-w) ∧
    ∀ r s : ℕ, r + 2*s ≤ k → EqOn (mixed (M := M) D I r s (u-w))
      (mixed (M := M) D I r s u - mixed (M := M) D I r s w) (D ×ˢ I) := by
  let F := fun (s : ℕ) (t : ℝ) (g : Fn M K) (x : X M) =>
    iteratedFDerivWithin ℝ s (fun a => g (x,a)) I t
  have he (s) (hs : 2*s ≤ k) (t) (ht : t ∈ I) :
      EqOn (F s t (u-w)) (F s t u - F s t w) D := by
    intro x hx
    exact iteratedFDerivWithin_sub_apply ((hu s hs).1 x hx t ht) ((hw s hs).1 x hx t ht) hi ht
  have hm (r s : ℕ) (h : r + 2*s ≤ k) :
      EqOn (mixed (M := M) D I r s (u-w))
        (mixed (M := M) D I r s u - mixed (M := M) D I r s w) (D ×ˢ I) := by
    intro p hp
    have hs : 2*s ≤ k := by omega
    have hr : (r : ℕ∞ω) ≤ ↑(k-2*s : ℕ) := by exact_mod_cast (show r ≤ k-2*s by omega)
    exact (iteratedFDerivWithin_congr (he s hs p.2 hp.2) hp.1 r).trans
      (iteratedFDerivWithin_sub_apply (((hu s hs).2.1 _ hp.2 _ hp.1).of_le hr)
        (((hw s hs).2.1 _ hp.2 _ hp.1).of_le hr) hd hp.1)
  refine ⟨?_,hm⟩
  intro s hs
  exact ⟨fun x hx => ((hu s hs).1 x hx).sub ((hw s hs).1 x hx),
    fun t ht => (((hu s hs).2.1 t ht).sub ((hw s hs).2.1 t ht)).congr (he s hs t ht),
    fun r hr => (((hu s hs).2.2 r hr).sub ((hw s hs).2.2 r hr)).congr (hm r s hr)⟩

lemma local_sub (hd : UniqueDiffOn ℝ D) (hi : UniqueDiffOn ℝ I)
    (hu : Regular (M := M) D I k u) (hw : Regular (M := M) D I k w) :
    localNorm (M := M) D I k α (u-w) ≤
      localNorm (M := M) D I k α u + localNorm (M := M) D I k α w := by
  have diff {V : Type} [NormedAddCommGroup V] (a b c d : V) {z : ℝ} (hz : 0 ≤ z) :
      ENNReal.ofReal (‖a-b-(c-d)‖/z) ≤
      ENNReal.ofReal (‖a-c‖/z) + ENNReal.ofReal (‖b-d‖/z) := by
    rw [sub_sub_sub_comm]
    refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (norm_sub_le _ _) hz)).trans ?_
    rw [add_div]
    exact ENNReal.ofReal_add_le
  unfold localNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_range] at hs hr
  have he := (mixed_sub hd hi hu hw).2 r s (by omega)
  dsimp only
  conv_rhs => rw [add_add_add_comm]
  apply add_le_add
  · rw [add_add_add_comm]
    apply add_le_add
    · refine iSup_le fun p => iSup_le fun hp => ?_
      rw [he hp,Pi.sub_apply]
      exact (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans
        (ENNReal.ofReal_add_le.trans (add_le_add
          (le_iSup_of_le p (le_iSup_of_le hp le_rfl))
          (le_iSup_of_le p (le_iSup_of_le hp le_rfl))))
    · split
      · refine iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
          iSup_le fun hn => ?_
        rw [he hp,he hq,Pi.sub_apply,Pi.sub_apply]
        have h : 0 ≤ distance (M := M) p q := add_nonneg dist_nonneg (Real.sqrt_nonneg _)
        exact (diff _ _ _ _ (Real.rpow_nonneg h α)).trans (add_le_add
          (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q
            (le_iSup_of_le hq (le_iSup_of_le hn le_rfl)))))
          (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q
            (le_iSup_of_le hq (le_iSup_of_le hn le_rfl))))))
      exact zero_le
  split
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun y => iSup_le fun hy => iSup_le fun hn => ?_
    rw [he (show (x,t) ∈ D ×ˢ I from ⟨hx,ht⟩),he (show (x,y) ∈ D ×ˢ I from ⟨hx,hy⟩),
      Pi.sub_apply,Pi.sub_apply]
    refine (diff _ _ _ _ (by positivity)).trans (add_le_add ?_ ?_)
    all_goals exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le t (le_iSup_of_le ht
      (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hn le_rfl))))))
  exact zero_le

end Subtraction

variable {w : Path E}

lemma holder_sub (hi : UniqueDiffOn ℝ I) (hv : v ∈ Holder G.atlas I k α)
    (hw : w ∈ Holder G.atlas I k α) : v-w ∈ Holder G.atlas I k α := by
  have eq (j i) :
      (fun p : X M × ℝ => component G.atlas ((v-w) p.2) j i p.1) =
      (fun p : X M × ℝ => component G.atlas (v p.2) j i p.1) -
      (fun p : X M × ℝ => component G.atlas (w p.2) j i p.1) := by
    funext p
    simp only [component,Pi.sub_apply,map_sub,mul_sub]
  refine ⟨G.closed,hv.2.1,hv.2.2.1,?_,?_⟩
  · refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hv.2.2.2.1,hw.2.2.2.1⟩)
    unfold holderNorm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [eq]
    exact local_sub (Charts.domain_open G.closed _).uniqueDiffOn hi
      (hv.2.2.2.2 j i) (hw.2.2.2.2 j i)
  · intro j i
    rw [eq]
    exact (mixed_sub (Charts.domain_open G.closed _).uniqueDiffOn hi
      (hv.2.2.2.2 j i) (hw.2.2.2.2 j i)).1

lemma zero_holder (G : Background E) (I : Set ℝ) (k : ℕ) (ha : 0 < α) (ha' : α < 1) :
    (0 : Path E) ∈ Holder G.atlas I k α ∧ holderNorm G.atlas I k α 0 = 0 := by
  have hz {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) (S : Set V) (x : V) :
      iteratedFDerivWithin ℝ n (fun _ => (0 : W)) S x = 0 := by
    cases n with
    | zero => simp
    | succ n => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _)]; rfl
  have hn : holderNorm G.atlas I k α 0 = 0 := by
    simp [holderNorm,localNorm,component,supCost,seminorm,mixed,hz]
  refine ⟨⟨G.closed,ha,ha',by rw [hn]; exact ENNReal.zero_lt_top,?_⟩,hn⟩
  intro j i s hs
  simp only [component,Pi.zero_apply,map_zero,mul_zero,hz]
  refine ⟨fun _ _ => contDiffOn_const,fun _ _ => contDiffOn_const,?_⟩
  intro r _
  unfold mixed
  simp only [hz]
  exact continuousOn_const

open Bundle Filter Topology

lemma d2_sub {g h : X M → K} {y : X M} (hg : ContDiffAt ℝ 2 g y)
    (hh : ContDiffAt ℝ 2 h y) (i j : Ix M) :
    d2 (M := M) (g-h) y i j = d2 (M := M) g y i j - d2 (M := M) h y i j := by
  let e : X M := Pi.single j (1 : ℝ)
  have he : (fun z => fderiv ℝ (g-h) z e) =ᶠ[𝓝 y]
      fun z => fderiv ℝ g z e - fderiv ℝ h z e := by
    filter_upwards [nearby hg,nearby hh] with z hz hw
    rw [fderiv_sub hz hw]
    rfl
  unfold d2
  rw [he.fderiv_eq,fderiv_fun_sub ((diff₂ hg).clm_apply (differentiableAt_const _))
    ((diff₂ hh).clm_apply (differentiableAt_const _))]
  rfl

lemma expression_sub {a : M} {y : X M} {u z : Field E}
    (hu : ∀ i, ContDiffAt ℝ 2 (localField a u i) y)
    (hz : ∀ i, ContDiffAt ℝ 2 (localField a z i) y)
    (Q : Coeff M K E.rank) (t : ℝ) (i : Fin E.rank) :
    expression Q a (u-z) y t i = expression Q a u y t i - expression Q a z y t i := by
  have eq (j) : localField a (u-z) j = localField a u j - localField a z j := by
    funext x
    simp only [localField,Pi.sub_apply,map_sub]
  have e1 (j) := fderiv_sub ((hu j).differentiableAt (by simp))
    ((hz j).differentiableAt (by simp))
  unfold expression
  simp only [eq,d2_sub (hu i) (hz i),e1,_root_.sub_apply,
    Pi.sub_apply,smul_sub,mul_sub,Finset.sum_sub_distrib]
  abel

lemma operators_sub (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hv : v ∈ Holder G.atlas (Icc 0 T) 2 α) (hw : w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :
    linearOperator G A (v-w) t x = linearOperator G A v t x - linearOperator G A w t x ∧
    timeDerivative (Icc 0 T) (v-w) t x =
      timeDerivative (Icc 0 T) v t x - timeDerivative (Icc 0 T) w t x := by
  let I := Icc 0 T
  have hi := uniqueDiffOn_Icc hT
  have hd := holder_sub hi hv hw
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨U,hU,hu⟩ := chart_control P α T ha.1 ha.2.1 hT
  have reg (u : Path E) (hu' : u ∈ Holder G.atlas I 2 α) (j i) :
      Regular (M := M) (outer P j) I 2 (rawComponents P u j i) :=
    (hu 0 T hT (by simp) 2 (.inr rfl) u hu' _ ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hu'.2.2.2.1.ne).ge j i).1
  have form (a : M) : ∃ W, ChartFormula G a W := by
    obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G a
    exact ⟨_,formula_of_laws (frame_law G a) hΓ⟩
  obtain ⟨j,hx,hy⟩ := P.covers x
  let a := frame P j
  let y := chart a x
  have hy' : y ∈ outer P j := Metric.ball_subset_ball (P.margin j).le hy
  have ex : (chart a).symm y = x := (chart a).left_inv hx.1
  obtain ⟨W,_,hr⟩ := represents_of_formula P form j
  have space (u : Path E) (hu' : u ∈ Holder G.atlas I 2 α) (i) :
      ContDiffOn ℝ 2 (localField a (u t) i) (outer P j) :=
    raw_space P j (reg u hu' j) t ht i
  have op (u : Path E) (hu' : u ∈ Holder G.atlas I 2 α) (i) :
      E.coord a x (linearOperator G A u t x) i =
        expression (corrected P j W A) a (u t) y t i := by
    have h := hr ha t ht (u t) (space u hu') y hy' i
    change E.coord a ((chart a).symm y) (linearOperator G A u t ((chart a).symm y)) i = _ at h
    rw [ex] at h
    exact h
  have dt (u : Path E) (hu' : u ∈ Holder G.atlas I 2 α) (i) :
      DifferentiableWithinAt ℝ (fun r => E.coord a x (u r x) i) I t := by
    have h := ((reg u hu' j i 1 (by decide)).1 y hy').differentiableOn (by simp) t ht
    change DifferentiableWithinAt ℝ
      (fun r => E.coord a ((chart a).symm y) (u r ((chart a).symm y)) i) I t at h
    rwa [ex] at h
  have e₁ : linearOperator G A (v-w) t x =
      linearOperator G A v t x - linearOperator G A w t x := by
    apply (E.coord a x).injective
    funext i
    rw [map_sub,Pi.sub_apply,op _ hd,op _ hv,op _ hw]
    exact expression_sub (fun i => (space v hv i).contDiffAt (Metric.isOpen_ball.mem_nhds hy'))
      (fun i => (space w hw i).contDiffAt (Metric.isOpen_ball.mem_nhds hy')) _ _ _
  have e₂ : timeDerivative I (v-w) t x = timeDerivative I v t x - timeDerivative I w t x := by
    apply (E.coord a x).injective
    funext i
    rw [map_sub,Pi.sub_apply,← time_chart a x _ (hi t ht) (dt _ hd),
      ← time_chart a x _ (hi t ht) (dt _ hv),← time_chart a x _ (hi t ht) (dt _ hw)]
    simp only [Pi.sub_apply,map_sub]
    exact (((dt v hv i).hasDerivWithinAt.sub
      (dt w hw i).hasDerivWithinAt).derivWithin (hi t ht))
  exact ⟨e₁,e₂⟩

lemma solution_difference {g : Path E} {z : Field E} (hT : 0 < T)
    (ha : LinearSystem G (Icc 0 T) α l L A)
    (hv : Solution G (Icc 0 T) α A f z v) (hw : Solution G (Icc 0 T) α A g z w) :
    Solution G (Icc 0 T) α A (f-g) 0 (v-w) := by
  let I := Icc 0 T
  refine ⟨holder_sub (uniqueDiffOn_Icc hT) hv.1 hw.1,by simp [hv.2.1,hw.2.1],?_⟩
  intro t ht
  funext x
  obtain ⟨e₁,e₂⟩ := operators_sub hT ha hv.1 hw.1 t ht x
  change timeDerivative I (v-w) t x - linearOperator G A (v-w) t x = f t x - g t x
  rw [e₁,e₂,sub_sub_sub_comm]
  exact congrArg₂ (· - ·) (congrFun (hv.2.2 t ht) x) (congrFun (hw.2.2 t ht) x)

lemma homogeneous_difference {z : Field E} (hT : 0 < T)
    (ha : LinearSystem G (Icc 0 T) α l L A)
    (hv : Solution G (Icc 0 T) α A f z v) (hw : Solution G (Icc 0 T) α A f z w) :
    Solution G (Icc 0 T) α A 0 0 (v-w) := by
  simpa only [sub_self] using solution_difference hT ha hv hw

theorem uniqueness {z : Field E} (hT : 0 < T)
    (ha : LinearSystem G (Icc 0 T) α l L A)
    (hv : Solution G (Icc 0 T) α A f z v) (hw : Solution G (Icc 0 T) α A f z w) :
    EqOn v w (Icc 0 T) := by
  let I := Icc 0 T
  have hd := homogeneous_difference hT ha hv hw
  have hn := ha.2.2.2.2.1.ne
  obtain ⟨B,_,hb⟩ := a_priori G α l L (coefficientNorm G.atlas I α A).toReal T ENNReal.toReal_nonneg hT
  obtain ⟨hf,ef⟩ := zero_holder G I 0 ha.1 ha.2.1
  obtain ⟨hz,ez⟩ := zero_holder G I 2 ha.1 ha.2.1
  have he := hb T ⟨hT,le_rfl⟩ A ha (ENNReal.ofReal_toReal hn).ge 0 hf 0 hz _ hd
  have hs : uniformCost G I (v-w) ≤ 0 := by
    refine (sup_le_norm G I (v-w) α).trans (he.trans ?_)
    change ENNReal.ofReal B * (holderNorm G.atlas I 0 α 0 + holderNorm G.atlas I 2 α 0) ≤ 0
    rw [ef,ez,zero_add,mul_zero]
  intro t ht
  funext x
  obtain ⟨j,hj⟩ : ∃ j, 0 < G.atlas.cut j x := by
    by_contra! hh
    have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hh i)
    rw [G.atlas.unity x trivial] at h
    exact one_pos.not_ge h
  let a := G.atlas.center j
  have hx : x ∈ patch E a := G.atlas.subordinate _ (subset_tsupport _ hj.ne')
  have hy : chart a x ∈ domain E a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  apply (E.coord a x).injective
  funext i
  have h : ENNReal.ofReal ‖component G.atlas ((v-w) t) j i (chart a x)‖ ≤ 0 := by
    refine le_trans ?_ hs
    unfold uniformCost
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    exact le_iSup_of_le (chart a x,t) (le_iSup_of_le ⟨hy,ht⟩ le_rfl)
  have e := norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp (le_antisymm h zero_le))
  have eq : component G.atlas ((v-w) t) j i (chart a x) =
      (G.atlas.cut j x : K) * E.coord a x ((v-w) t x) i :=
    congrArg (fun y => (G.atlas.cut j y : K) * E.coord a y ((v-w) t y) i) ((chart a).left_inv hx.1)
  rw [eq] at e
  have h' := (mul_eq_zero.mp e).resolve_left (RCLike.ofReal_ne_zero.mpr hj.ne')
  simpa only [Pi.sub_apply,map_sub,sub_eq_zero] using h'

/-- The degenerate case includes the empty manifold and bundles of rank zero. -/
theorem subsingleton_solution (G : Background E) [Subsingleton (Field E)]
    (ha : 0 < α) (ha' : α < 1) (I : Set ℝ) (A : LinearData E) (f : Path E)
    (z : Field E) : Solution G I α A f z 0 :=
  ⟨(zero_holder G I 2 ha ha').1,Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩

lemma rank_zero (h : E.rank = 0) : Subsingleton (Field E) := by
  constructor
  intro u v
  funext x
  apply (E.coord x x).injective
  funext i
  exact False.elim (by have := i.isLt; omega)

lemma empty_base [IsEmpty M] : Subsingleton (Field E) :=
  ⟨fun _ _ => funext fun x => isEmptyElim x⟩

/-- Remaining existence problem, with no constant to choose. -/
def Solvability : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    (G : Background F) (α l L T : ℝ), 0 < T →
    let I := Icc 0 T
    ∀ A : LinearData F, LinearSystem G I α l L A →
    ∀ f ∈ Holder G.atlas I 0 α, ∀ z : Field F,
    (fun _ => z) ∈ Holder G.atlas I 2 α →
    ∃ v, Solution G I α A f z v

theorem result_of_solvability (solve : Solvability) : result := by
  intro N V inst F B α l L H T₀ _ _ _ _ hH hT₀
  obtain ⟨C,hc,est⟩ := a_priori B α l L H T₀ hH hT₀
  refine ⟨C,hc,?_⟩
  intro T ht I A ha hn f hf z hz
  obtain ⟨v,hv⟩ := solve B α l L T ht.1 A ha f hf z hz
  exact ⟨v,hv,fun _ hw => uniqueness ht.1 ha hw hv,est T ht A ha hn f hf z hz v hv⟩

namespace ODE
open scoped NNReal
open Metric Charts Higher

/-- A uniform spatial Lipschitz constant gives a step length independent of the
initial value. Only the radius of the Picard ball depends on that value. -/
theorem global_solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (hT : 0 < T) (F : ℝ → V → V) (C : ℝ≥0)
    (hl : ∀ t ∈ Icc 0 T, LipschitzWith C (F t))
    (hc : ∀ x, ContinuousOn (fun t => F t x) (Icc 0 T)) (z : V) :
    ∃ u : ℝ → V, u 0 = z ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F t (u t)) (Icc 0 T) t := by
  let δ := ((C : ℝ)+1)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have short (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b) (hs : b-a ≤ δ) (x : V) :
      ∃ u : ℝ → V, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (F t (u t)) (Icc a b) t := by
    obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc x)
    let r := R.toNNReal
    have sub := Icc_subset_Icc ha hb
    have pl : IsPicardLindelof F (⟨a,left_mem_Icc.mpr hab⟩ : Icc a b) x r 0 ((C+1)*r) C := by
      refine ⟨fun t ht => (hl t (sub ht)).lipschitzOnWith,
        fun y _ => (hc y).mono sub,?_,?_⟩
      · intro t ht y hy
        have h := (hl t (sub ht)).dist_le_mul y x
        rw [dist_eq_norm] at h
        push_cast
        rw [add_mul,one_mul]
        exact (norm_le_norm_sub_add (F t y) (F t x)).trans (add_le_add
          (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) C.coe_nonneg))
          ((hR t (sub ht)).trans (Real.le_coe_toNNReal _)))
      · push_cast
        rw [sub_self,sub_zero,max_eq_left (sub_nonneg.mpr hab)]
        calc
          _ ≤ ((C:ℝ)+1)*r*δ := mul_le_mul_of_nonneg_left hs (by positivity)
          _ = _ := by unfold δ; field_simp
    exact pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have step (n : ℕ) (b : ℝ) (hb : b ∈ Icc 0 T) (hn : b ≤ (n+1 : ℝ)*δ) :
      ∃ u : ℝ → V, u 0 = z ∧ ∀ t ∈ Icc 0 b, HasDerivWithinAt u (F t (u t)) (Icc 0 b) t := by
    induction n generalizing b with
    | zero => exact short 0 b le_rfl hb.2 hb.1 (by simpa using hn) z
    | succ n ih =>
      let a := max 0 (b-δ)
      have ha : a ∈ Icc 0 b := ⟨le_max_left _ _,max_le hb.1 (by linarith)⟩
      obtain ⟨u,hu,du⟩ := ih a ⟨ha.1,ha.2.trans hb.2⟩
        (max_le (by positivity) (by push_cast at hn; linarith))
      obtain ⟨w,hw,dw⟩ := short a b ha.1 hb.2 ha.2 (by
        linarith [show b-δ ≤ a from le_max_right _ _]) (u a)
      let v := fun t => if t ≤ a then u t else w t
      have el : EqOn v u (Icc 0 a) := fun t ht => ite_eq_left ht.2
      have er : EqOn v w (Icc a b) := by
        intro t ht
        rcases ht.1.eq_or_lt with e|e
        · subst t; simp [v,hw]
        exact ite_eq_right e.not_ge
      have dl (t) (ht : t ∈ Icc 0 a) : HasDerivWithinAt v (F t (v t)) (Icc 0 a) t := by
        rw [el ht]
        exact (du t ht).congr_of_mem el ht
      have dr (t) (ht : t ∈ Icc a b) : HasDerivWithinAt v (F t (v t)) (Icc a b) t := by
        rw [er ht]
        exact (dw t ht).congr_of_mem er ht
      refine ⟨v,(el (left_mem_Icc.mpr ha.1)).trans hu,?_⟩
      intro t ht
      rcases lt_trichotomy t a with h|h|h
      · apply (dl t ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
          with s hs hs' using ⟨hs.1,le_of_lt hs'⟩
      · subst t
        rw [← Icc_union_Icc_eq_Icc ha.1 ha.2]
        exact (dl a (right_mem_Icc.mpr ha.1)).union (dr a (left_mem_Icc.mpr ha.2))
      · apply (dr t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
          with s hs hs' using ⟨le_of_lt hs',hs.2⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact step n T ⟨hT.le,le_rfl⟩ (by linarith [(div_lt_iff₀ hd).mp hn])

variable {V : Type} [NormedAddCommGroup V] {B : ℝ}

/-- Express the one-variable Hölder condition on a cylinder by ignoring space. -/
abbrev TimeHB (M : Manifold) (I : Set ℝ) (α B : ℝ) (g : ℝ → V) :=
  HB M univ I α B (fun p => g p.2)

lemma slice {D : Set (X M)} {g : Fn M V} {y : X M} (hy : y ∈ D)
    (ha : 0 < α) (hg : HB M D I α B g) : TimeHB M I α B (fun t => g (y,t)) := by
  refine ⟨hg.pos,fun p hp => hg.size (y,p.2) ⟨hy,hp.2⟩,fun p hp q hq => ?_⟩
  refine (hg.diff (y,p.2) ⟨hy,hp.2⟩ (y,q.2) ⟨hy,hq.2⟩).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (distance_nonneg _ _) ?_ ha.le) hg.pos)
  simp [distance,dist_nonneg]

lemma time_cont {g : ℝ → V} (hg : TimeHB M I α B g) (ha : 0 < α) :
    ContinuousOn g I :=
  (hg.cont ha).comp (f := fun t => ((0 : X M),t))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨trivial,ht⟩)

lemma map_bound [NormedSpace ℝ V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → V} (hg : TimeHB M I α B g) (L : V →L[ℝ] W) :
    TimeHB M I α (‖L‖*B) (fun t => L (g t)) := by
  refine ⟨mul_nonneg (norm_nonneg _) hg.pos,fun p hp =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg.size p hp) (norm_nonneg _)),?_⟩
  intro p hp q hq
  rw [← map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg.diff p hp q hq) (norm_nonneg _))

lemma time_bound (M : Manifold) [NormedSpace ℝ V] {g d : ℝ → V}
    (hT : 0 < T) (ha : 0 < α) (ha' : α < 1)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (d t) (Icc 0 T) t)
    (hd : ContinuousOn d (Icc 0 T)) :
    ∃ B, TimeHB M (Icc 0 T) α B g := by
  have hc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have hr := (norm_nonneg _).trans (hR 0 (left_mem_Icc.mpr hT.le))
  have hs := (norm_nonneg _).trans (hS 0 (left_mem_Icc.mpr hT.le))
  refine ⟨2*R+S,by positivity,fun p hp => (hR _ hp.2).trans (by linarith),?_⟩
  intro p hp q hq
  by_cases h : distance (M := M) p q ≤ 1
  · have hh : Real.sqrt |p.2-q.2| ≤ distance (M := M) p q := le_add_of_nonneg_left dist_nonneg
    have h1 : |p.2-q.2| ≤ distance (M := M) p q := by
      rw [← Real.sq_sqrt (abs_nonneg (p.2-q.2))]
      nlinarith [Real.sqrt_nonneg |p.2-q.2|]
    have h2 : distance (M := M) p q ≤ distance (M := M) p q ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (distance_nonneg (M := M) p q)
        h ha.le ha'.le
    exact ((convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hg hS hq.2 hp.2).trans
      (mul_le_mul (by linarith) (h1.trans h2) (abs_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add (hR _ hp.2) (hR _ hq.2)).trans
    ((show R+R ≤ 2*R+S by linarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge h) ha.le))))

lemma vector_bound {n : ℕ} {f : ℝ → Fin n → K}
    (h : ∀ i, TimeHB M I α B (fun t => f t i)) (hb : 0 ≤ B) : TimeHB M I α B f := by
  refine ⟨hb,fun p hp => (pi_norm_le_iff_of_nonneg hb).mpr fun i => (h i).size p hp,?_⟩
  intro p hp q hq
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hb (Real.rpow_nonneg (distance_nonneg _ _) _))).mpr
    fun i => (h i).diff p hp q hq

lemma matrix_solution {C : ℝ → EndMat E} {g : ℝ → Vec E}
    (hT : 0 < T) (ha : 0 < α) (ha' : α < 1)
    (hc : TimeHB M (Icc 0 T) α H C)
    (hg : TimeHB M (Icc 0 T) α B g) (z : Vec E) :
    ∃ u d : ℝ → Vec E, u 0 = z ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u (d t) (Icc 0 T) t ∧
        d t = act (E := E) (C t) (u t) + g t) ∧
      (∃ R, TimeHB M (Icc 0 T) α R u) ∧ ∃ S, TimeHB M (Icc 0 T) α S d := by
  let F := fun t x => act (E := E) (C t) x + g t
  have hH := hc.pos
  have hl (t) (ht : t ∈ Icc 0 T) : LipschitzWith ((E.rank:ℝ)*H).toNNReal (F t) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
    unfold F
    rw [add_sub_add_right_eq_sub]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simp only [act,Pi.sub_apply,← Finset.sum_sub_distrib,← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    have hm (j) : ‖C t i j * (x j - y j)‖ ≤ H * ‖x-y‖ := by
      rw [norm_mul]
      exact mul_le_mul ((hb_apply (hb_apply hc i) j).size (0,t) ⟨trivial,ht⟩)
        (norm_le_pi_norm (x-y) j) (norm_nonneg _) hH
    exact (Finset.sum_le_sum fun j _ => hm j).trans_eq (by simp [mul_assoc])
  have hcont (u : ℝ → Vec E) (hu : ContinuousOn u (Icc 0 T)) :
      ContinuousOn (fun t => F t (u t)) (Icc 0 T) := by
    have h1 := time_cont hc ha
    have h2 := time_cont hg ha
    unfold F act
    fun_prop
  obtain ⟨u,hu,du⟩ := global_solution hT F _ hl (fun x => hcont _ continuousOn_const) z
  obtain ⟨R,hr⟩ := time_bound M hT ha ha' du
    (hcont u (fun t ht => (du t ht).continuousWithinAt))
  refine ⟨u,fun t => F t (u t),hu,fun t ht => ⟨du t ht,rfl⟩,⟨R,hr⟩,
    Fintype.card (Fin E.rank) * (2*H*R) + B,?_⟩
  have hR := hr.pos
  have hB := hg.pos
  apply vector_bound _ (by positivity)
  intro i
  exact hb_add (hb_sum (show 0 ≤ 2*H*R by positivity)
    (fun j => hb_mul (hb_apply (hb_apply hc i) j) (hb_apply hr j))) (hb_apply hg i)

lemma no_axes (hm : M.dim = 0) : IsEmpty (Ix M) :=
  ⟨fun i => by have := i.isLt; unfold Ix at i; omega⟩

lemma zero_expression (hm : M.dim = 0) (G : Background E) (A : LinearData E)
    (a x : M) (t : ℝ) (u : Field E) :
    linearAt G A a t u x =
      (E.coord a x).symm (act (E := E) (A.C a (chart a x,t)) (E.coord a x (u x))) := by
  let : IsEmpty (Fin M.dim) := no_axes hm
  simp [linearAt,Systems.principal]

lemma coordinate_operator (hm : M.dim = 0) (ha : LinearSystem G I α l L A)
    {a x : M} (hx : x ∈ patch E a) {t : ℝ} (ht : t ∈ I) (v : Path E) :
    E.coord a x (linearOperator G A v t x) =
      act (E := E) (A.C a (chart a x,t)) (E.coord a x (v t x)) := by
  let u : Field E := fun y => (E.coord a y).symm (E.coord a x (v t x))
  have hu : E.SectionOn (patch E a) u :=
    section_from_components a (fun i _ => E.coord a x (v t x) i) (fun _ => contDiff_const)
  have he := ha.2.2.2.2.2.2 a x hx t ht u _ (patch_open E a) hx hu
  have hux : u x = v t x := (E.coord a x).symm_apply_apply _
  rw [zero_expression hm,zero_expression hm,hux] at he
  unfold linearOperator
  rw [zero_expression hm,← he,LinearEquiv.apply_symm_apply]

lemma regular_of_curve (hm : M.dim = 0) (hT : 0 < T) (ha : 0 < α)
    {D : Set (X M)} (ho : IsOpen D) {u d : ℝ → K}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (d t) (Icc 0 T) t)
    (hv : TimeHB M (Icc 0 T) α H u) (hd : TimeHB M (Icc 0 T) α B d) :
    Regular (M := M) D (Icc 0 T) 2 (fun p => u p.2) ∧
      localNorm (M := M) D (Icc 0 T) 2 α (fun p => u p.2) < ⊤ := by
  let : IsEmpty (Ix M) := no_axes hm
  have hi := uniqueDiffOn_Icc hT
  have hc : ContDiffOn ℝ 1 u (Icc 0 T) := by
    rw [contDiffOn_one_iff_derivWithin hi]
    exact ⟨fun t ht => (hu t ht).differentiableWithinAt,
      (time_cont hd ha).congr fun t ht => (hu t ht).derivWithin (hi t ht)⟩
  have hdata : Charts.Data M D (Icc 0 T) α (max H B) (fun p => u p.2) := by
    refine ⟨fun t _ => (show ContDiffOn ℝ 2 (fun _ => u t) D from contDiffOn_const),fun _ _ => hc,?_,fun i => isEmptyElim i,
      fun i => isEmptyElim i,?_,fun i => isEmptyElim i⟩
    · exact (hv.mono (le_max_left H B)).restrict_eq (subset_univ _) (fun _ _ => rfl)
    · apply (hd.mono (le_max_right H B)).restrict_eq (subset_univ _)
      exact fun p hp => (hu p.2 hp.2).derivWithin (hi _ hp.2)
  have h := hdata.control ho hi ha
  exact ⟨h.1,h.2.trans_lt ENNReal.ofReal_lt_top⟩

/-- At a fixed base point choose a frame in which both coefficients and
forcing have bounds. Transporting the resulting curve to any other frame
is a fixed linear operation. -/
lemma point_solution (hm : M.dim = 0) (hT : 0 < T)
    (ha : LinearSystem G (Icc 0 T) α l L A) (hf : f ∈ Holder G.atlas (Icc 0 T) 0 α)
    (z : Field E) (x : M) :
    ∃ u : ℝ → E.fiber x, u 0 = z x ∧
      ∀ a : M, ∃ d : ℝ → Vec E,
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => E.coord a x (u s)) (d t) (Icc 0 T) t ∧
          ∀ v : Path E, v t x = u t →
            d t = E.coord a x (linearOperator G A v t x + f t x)) ∧
        (∃ R, TimeHB M (Icc 0 T) α R (fun s => E.coord a x (u s))) ∧
          ∃ S, TimeHB M (Icc 0 T) α S d := by
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨j,hx,hy⟩ := P.covers x
  let c := frame P j
  let y := chart c x
  have hy' : y ∈ outer P j := ball_subset_ball (P.margin j).le hy
  have ex : (chart c).symm y = x := (chart c).left_inv hx.1
  have hc := (original_bounds P j ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal ha.2.2.2.2.1.ne).ge).2.2
  obtain ⟨U,hU,hu⟩ := chart_control P α T ha.1 ha.2.1 hT
  let B := (holderNorm G.atlas (Icc 0 T) 0 α f).toReal
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  have hg : TimeHB M (Icc 0 T) α (U*B) (fun t => E.coord c x (f t x)) := by
    apply vector_bound _ (by positivity)
    intro i
    have h := (hu 0 T hT (by simp) 0 (.inl rfl) f hf B hb
      (ENNReal.ofReal_toReal hf.2.2.2.1.ne).ge j i).2
    rw [norm_zero_eq] at h
    have h' := slice hy' ha.1 (hb_cost (mul_nonneg hU.le hb) h)
    change TimeHB M (Icc 0 T) α (U*B)
      (fun t => E.coord c ((chart c).symm y) (f t ((chart c).symm y)) i) at h'
    rwa [ex] at h'
  obtain ⟨w,d,hw,hd,⟨R,hr⟩,⟨S,hs⟩⟩ := matrix_solution (E := E) hT ha.1 ha.2.1
    (slice hy' ha.1 hc) hg (E.coord c x (z x))
  let u := fun t => (E.coord c x).symm (w t)
  refine ⟨u,by simp [u,hw],?_⟩
  intro a
  let e := ((E.coord c x).symm.trans (E.coord a x)).toContinuousLinearEquiv
  let m := e.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨fun t => m (d t),?_,⟨_,map_bound hr m⟩,⟨_,map_bound hs m⟩⟩
  intro t ht
  refine ⟨m.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht).1,?_⟩
  intro v hv
  have eq : d t = E.coord c x (linearOperator G A v t x + f t x) := by
    rw [map_add,coordinate_operator hm ha hx ht,hv]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    exact (hd t ht).2
  change m (d t) = _
  rw [eq]
  change E.coord a x ((E.coord c x).symm (E.coord c x _)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem dim_zero_solution (hm : M.dim = 0) (hT : 0 < T)
    (ha : LinearSystem G (Icc 0 T) α l L A) (hf : f ∈ Holder G.atlas (Icc 0 T) 0 α)
    (z : Field E) :
    ∃ v, Solution G (Icc 0 T) α A f z v := by
  choose u hu hd using point_solution hm hT ha hf z
  let v : Path E := fun t x => u x t
  have comp (j : Fin G.atlas.count) (i : Fin E.rank) :
      let D := domain E (G.atlas.center j) univ
      let g := fun p : X M × ℝ => component G.atlas (v p.2) j i p.1
      Regular (M := M) D (Icc 0 T) 2 g ∧ localNorm (M := M) D (Icc 0 T) 2 α g < ⊤ := by
    intro D g
    let a := G.atlas.center j
    let x := (chart a).symm 0
    obtain ⟨d,du,⟨R,hr⟩,⟨S,hs⟩⟩ := hd x a
    let m : Vec E →L[ℝ] K := (G.atlas.cut j x) • (ContinuousLinearMap.proj i : Vec E →L[ℝ] K)
    have eq : g = fun p => m (E.coord a x (u x p.2)) := by
      funext p
      let : IsEmpty (Fin M.dim) := no_axes hm
      have hp : p.1 = 0 := Subsingleton.elim _ _
      dsimp only [g,component]
      rw [hp]
      change (G.atlas.cut j x : K) * E.coord a x (u x p.2) i =
        (G.atlas.cut j x) • E.coord a x (u x p.2) i
      rw [RCLike.real_smul_eq_coe_mul]
    rw [eq]
    exact regular_of_curve hm hT ha.1 (domain_open G.closed a)
      (fun t ht => m.hasFDerivAt.comp_hasDerivWithinAt t (du t ht).1)
      (map_bound hr m) (map_bound hs m)
  refine ⟨v,⟨G.closed,ha.1,ha.2.1,?_,fun j i => (comp j i).1⟩,funext hu,?_⟩
  · exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun i _ => (comp j i).2
  intro t ht
  apply sub_eq_iff_eq_add'.mpr
  funext x
  obtain ⟨d,du,_⟩ := hd x x
  have h := (du t ht).1.derivWithin (uniqueDiffOn_Icc hT t ht)
  change (E.coord x x).symm (derivWithin (fun s => E.coord x x (u x s)) (Icc 0 T) t) =
    linearOperator G A v t x + f t x
  rw [h,(du t ht).2 v rfl,LinearEquiv.symm_apply_apply]

end ODE

/-- Only positive-dimensional solvability for positive rank remains. -/
def PositiveSolvability : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V},
    0 < N.dim → 0 < F.rank →
    ∀ (G : Background F) (α l L T : ℝ), 0 < T →
    let I := Icc 0 T
    ∀ A : LinearData F, LinearSystem G I α l L A →
    ∀ f ∈ Holder G.atlas I 0 α, ∀ z : Field F,
    (fun _ => z) ∈ Holder G.atlas I 2 α →
    ∃ v, Solution G I α A f z v

theorem solvability_of_positive (solve : PositiveSolvability) : Solvability := by
  intro N V inst F G α l L T hT I A ha f hf z hz
  rcases Nat.eq_zero_or_pos N.dim with hm|hm
  · exact ODE.dim_zero_solution hm hT ha hf z
  rcases Nat.eq_zero_or_pos F.rank with hr|hr
  · let := rank_zero (E := F) hr
    exact ⟨_,subsingleton_solution G ha.1 ha.2.1 I A f z⟩
  exact solve hm hr G α l L T hT A ha f hf z hz

namespace Continuation
open Charts hiding zero_mul

abbrev chartDomain (G : Background E) (j : Fin G.atlas.count) :=
  domain E (G.atlas.center j) univ

def entry (G : Background E) (f : Path E) (j : Fin G.atlas.count) (i : Fin E.rank) :
    Fn M K := fun p => component G.atlas (f p.2) j i p.1

lemma entry_sub (G : Background E) (f g : Path E) (j i p) :
    entry G (f-g) j i p = entry G f j i p - entry G g j i p := by
  simp only [entry,component,Pi.sub_apply,map_sub,mul_sub]

def ForcingBound (G : Background E) (I : Set ℝ) (α B : ℝ) (f : Path E) :=
  ∀ j i, HB M (chartDomain G j) I α B (entry G f j i)

variable {B : ℝ} {g : Path E}

lemma bound_of_holder (hf : f ∈ Holder G.atlas I 0 α) :
    ForcingBound G I α (scaleNorm G.atlas I 0 α f) f := by
  intro j i
  have h := (component_control (G := G) hf (ENNReal.ofReal_toReal hf.2.2.2.1.ne).ge j i).2
  rw [norm_zero_eq] at h
  exact hb_cost ENNReal.toReal_nonneg h

lemma ForcingBound.holder (h : ForcingBound G I α B f) (ha : 0 < α) (ha' : α < 1) :
    f ∈ Holder G.atlas I 0 α := by
  refine ⟨G.closed,ha,ha',?_,fun j i => regular_zero_iff.mpr ((h j i).cont ha)⟩
  exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun i _ =>
    (hb_control ha (h j i) le_rfl).2.trans_lt ENNReal.ofReal_lt_top

def costFactor (G : Background E) : ℝ := G.atlas.count * (E.rank * (2:ℝ))

lemma ForcingBound.norm_le (h : ForcingBound G I α B f) (ha : 0 < α) :
    holderNorm G.atlas I 0 α f ≤ ENNReal.ofReal (costFactor G * B) := by
  have c (j i) := (hb_control ha (h j i) le_rfl).2
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => c j i))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [costFactor,mul_assoc,mul_assoc,two_mul,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]

lemma active (G : Background E) (x : M) :
    ∃ j, 0 < G.atlas.cut j x ∧ x ∈ patch E (G.atlas.center j) := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < G.atlas.cut j x := by
    by_contra! hh
    have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hh i)
    rw [G.atlas.unity x trivial] at h
    exact one_pos.not_ge h
  exact ⟨j,hj,G.atlas.subordinate _ (subset_tsupport _ hj.ne')⟩

lemma entry_at (G : Background E) (f : Path E) (j i) {x : M}
    (hx : x ∈ patch E (G.atlas.center j)) (t : ℝ) :
    entry G f j i (chart (G.atlas.center j) x,t) =
      (G.atlas.cut j x : K) * E.coord (G.atlas.center j) x (f t x) i :=
  congrArg (fun y => (G.atlas.cut j y : K) * E.coord (G.atlas.center j) y (f t y) i)
    ((chart (G.atlas.center j)).left_inv hx.1)

lemma point_limit {u : ℕ → Path E} (hu : ∀ n : ℕ,
    ForcingBound G I α (B * (1/2)^n) (u n - u (n+1))) (t : ℝ) (ht : t ∈ I) (x : M) :
    ∃ z : E.fiber x, ∀ a, Tendsto (fun n => E.coord a x (u n t x)) atTop (𝓝 (E.coord a x z)) := by
  obtain ⟨j,hj,hx⟩ := active G x
  let a := G.atlas.center j
  let c := (G.atlas.cut j x : K)
  let y := chart a x
  have hy : (y,t) ∈ chartDomain G j ×ˢ I := ⟨⟨x,⟨hx,trivial⟩,rfl⟩,ht⟩
  have lim (i : Fin E.rank) :
      ∃ z : K, Tendsto (fun n => E.coord a x (u n t x) i) atTop (𝓝 z) := by
    have h : CauchySeq (fun n => entry G (u n) j i (y,t)) := by
      apply cauchySeq_of_le_geometric (1/2) B (by norm_num)
      intro n
      rw [dist_eq_norm,← entry_sub]
      exact (hu n j i).size _ hy
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete h
    refine ⟨c⁻¹*z,?_⟩
    have hn : c ≠ 0 := RCLike.ofReal_ne_zero.mpr hj.ne'
    have he (n) : c⁻¹ * entry G (u n) j i (y,t) = E.coord a x (u n t x) i := by
      dsimp only [y,a]
      rw [entry_at _ _ _ _ hx]
      exact inv_mul_cancel_left₀ hn _
    exact (hz.const_mul c⁻¹).congr he
  choose z hz using lim
  have h : Tendsto (fun n => E.coord a x (u n t x)) atTop (𝓝 z) := tendsto_pi_nhds.mpr hz
  refine ⟨(E.coord a x).symm z,fun b => ?_⟩
  let e := ((E.coord a x).symm.trans (E.coord b x)).toContinuousLinearEquiv
  apply ((e.continuous.tendsto z).comp h).congr
  intro n
  change E.coord b x ((E.coord a x).symm (E.coord a x _)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma geometric_limit {u : ℕ → Path E} (hB : 0 ≤ B)
    (hu : ∀ n : ℕ, ForcingBound G I α (B * (1/2)^n) (u n - u (n+1))) :
    ∃ g : Path E, (∀ j i, ∀ p ∈ chartDomain G j ×ˢ I,
      Tendsto (fun n => entry G (u n) j i p) atTop (𝓝 (entry G g j i p))) ∧
      ∀ n : ℕ, ForcingBound G I α (2*B*(1/2)^n) (u n-g) := by
  classical
  choose z hz using point_limit hu
  let g : Path E := fun t x => if h : t ∈ I then z t h x else 0
  have lim (j i) (p) (hp : p ∈ chartDomain G j ×ˢ I) :
      Tendsto (fun n => entry G (u n) j i p) atTop (𝓝 (entry G g j i p)) := by
    let a := G.atlas.center j
    let x := (chart a).symm p.1
    simp only [entry,component,g,dite_eq_left hp.2]
    exact ((tendsto_pi_nhds.mp (hz p.2 hp.2 x a)) i).const_mul _
  refine ⟨g,lim,fun n j i => ⟨by positivity,?_,?_⟩⟩
  · intro p hp
    rw [entry_sub,← dist_eq_norm]
    have h (m : ℕ) : dist (entry G (u m) j i p) (entry G (u (m+1)) j i p) ≤ B*(1/2)^m := by
      rw [dist_eq_norm,← entry_sub]
      exact (hu m j i).size p hp
    exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) h (lim j i p hp) n).trans_eq
      (by ring)
  intro p hp q hq
  let d := distance (M := M) p q ^ α
  have h (m : ℕ) : dist (entry G (u m) j i p - entry G (u m) j i q)
      (entry G (u (m+1)) j i p - entry G (u (m+1)) j i q) ≤ B*d*(1/2)^m := by
    rw [dist_eq_norm,sub_sub_sub_comm,← entry_sub,← entry_sub,mul_right_comm]
    exact (hu m j i).diff p hp q hq
  rw [entry_sub,entry_sub,sub_sub_sub_comm,← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) h
    ((lim j i p hp).sub (lim j i q hq)) n).trans_eq (by unfold d; ring)

/-- Fixed points only have to agree on the cylinder. Weighted components
give a complete system of seminorms without imposing any values off it. -/
theorem forcing_fixed_point (hi : UniqueDiffOn ℝ I) (ha : 0 < α) (ha' : α < 1)
    (Φ : ↥(Holder G.atlas I 0 α) → ↥(Holder G.atlas I 0 α))
    (hΦ : ∀ u v, ∀ R : ℝ, 0 ≤ R → ForcingBound G I α R (u.val-v.val) →
      ForcingBound G I α (R*(1/2)) ((Φ u).val-(Φ v).val)) :
    ∃ g, EqOn (Φ g).val g.val I := by
  let z : ↥(Holder G.atlas I 0 α) := ⟨0,(zero_holder G I 0 ha ha').1⟩
  let u := fun n : ℕ => Φ^[n] z
  have eu (n : ℕ) : u (n+1) = Φ (u n) := Function.iterate_succ_apply' Φ n z
  let R := scaleNorm G.atlas I 0 α ((u 0).val-(u 1).val)
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hu (n : ℕ) : ForcingBound G I α (R*(1/2)^n) ((u n).val-(u (n+1)).val) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact bound_of_holder (holder_sub hi (u 0).property (u 1).property)
    | succ n ih =>
      rw [pow_succ,← mul_assoc,eu (n+1),eu n]
      simpa only [eu n] using hΦ (u n) (u (n+1)) _ (by positivity) ih
  obtain ⟨g,hl,hg⟩ := geometric_limit (u := fun n => (u n).val) hR hu
  have hmem : g ∈ Holder G.atlas I 0 α := by
    have h := holder_sub hi (u 0).property ((hg 0).holder ha ha')
    rwa [sub_sub_cancel] at h
  let w : ↥(Holder G.atlas I 0 α) := ⟨g,hmem⟩
  have lim (j i) (p) (hp : p ∈ chartDomain G j ×ˢ I) :
      entry G (Φ w).val j i p = entry G g j i p := by
    have h : Tendsto (fun n => entry G (u (n+1)).val j i p) atTop
        (𝓝 (entry G (Φ w).val j i p)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hpw : Tendsto (fun n : ℕ => 2*R*(1/2)^n*(1/2)) atTop (𝓝 0) := by
        simpa only [mul_zero,zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
          (by norm_num) (by norm_num)).const_mul (2*R)).mul_const (1/2)
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hpw
      rw [eu,← entry_sub]
      exact (hΦ (u n) w _ (by positivity) (hg n) j i).size p hp
    exact tendsto_nhds_unique h ((hl j i p hp).comp (tendsto_add_atTop_nat 1))
  refine ⟨w,?_⟩
  intro t ht
  funext x
  obtain ⟨j,hj,hx⟩ := active G x
  apply (E.coord (G.atlas.center j) x).injective
  funext i
  have e := lim j i (chart (G.atlas.center j) x,t) ⟨⟨x,⟨hx,trivial⟩,rfl⟩,ht⟩
  rw [entry_at _ _ _ _ hx,entry_at _ _ _ _ hx] at e
  exact mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr hj.ne') e

def Onto (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E) :=
  ∀ f ∈ Holder G.atlas I 0 α, ∀ z : Field E,
    (fun _ => z) ∈ Holder G.atlas I 2 α →
    ∃ v, Solution G I α A f z v

def shift (G : Background E) (A D : LinearData E) (v : Path E) :=
  linearOperator G D v - linearOperator G A v

lemma operator_zero (G : Background E) (A : LinearData E) : linearOperator G A 0 = 0 := by
  funext t x
  have first_zero (y : M) (w : Tangent M y) : first G.conn (0 : Field E) y w = 0 := by
    simp [first]
    have he : (fun p => E.coord y p 0) = (fun _ => (0 : Vec E)) := funext fun p => map_zero _
    rw [he,mfderiv_const]
    exact (E.coord y y).symm.map_zero
  have second_zero (i j : Ix M) : second G.metric G.conn x (0 : Field E) x i j = 0 := by
    unfold second
    rw [show (fun y => first G.conn (0 : Field E) y (axis x y j)) = 0 by
      funext y; exact first_zero _ _,first_zero,first_zero,sub_zero]
  have act_zero (Q : EndMat E) : Systems.act (E := E) Q 0 = 0 := by
    funext i; simp [Systems.act]
  change linearAt G A x t (0 : Field E) x = 0
  simp only [linearAt,Systems.principal,second_zero,smul_zero,Finset.sum_const_zero,first_zero,
    Pi.zero_apply,map_zero,act_zero,zero_add]

/-- A Lipschitz path of operators in the order-two to order-zero norm
can be traversed in finitely many steps, all using one a priori constant. -/
theorem method_of_continuity (G : Background E) (hT : 0 < T)
    (P : ℝ → LinearData E) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hp : ∀ s ∈ Icc (0:ℝ) 1, LinearSystem G (Icc 0 T) α l L (P s) ∧
      coefficientNorm G.atlas (Icc 0 T) α (P s) ≤ ENNReal.ofReal H)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc s 1,
      ∀ v ∈ Holder G.atlas (Icc 0 T) 2 α, ∀ w ∈ Holder G.atlas (Icc 0 T) 2 α,
      ∀ R : ℝ, 0 ≤ R → holderNorm G.atlas (Icc 0 T) 2 α (v-w) ≤ ENNReal.ofReal R →
      ForcingBound G (Icc 0 T) α (B*(t-s)*R)
        (shift G (P s) (P t) v - shift G (P s) (P t) w))
    (h0 : Onto G (Icc 0 T) α (P 0)) : Onto G (Icc 0 T) α (P 1) := by
  let I := Icc 0 T
  have hi := uniqueDiffOn_Icc hT
  obtain ⟨C,hc,est⟩ := a_priori G α l L H T hH hT
  have hf : 0 ≤ costFactor G := by unfold costFactor; positivity
  let δ := (2*(B*C*costFactor G + 1))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have small (a : ℝ) (h : a ≤ δ) (R : ℝ) (hR : 0 ≤ R) :
      B*a*(C*(costFactor G * R)) ≤ R*(1/2) := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2*(B*C*costFactor G + 1))).mp
      (show a ≤ 1 / (2*(B*C*costFactor G + 1)) by simpa only [one_div] using h)
    by_cases ha : 0 ≤ a
    · have h2 : B*a*C*costFactor G ≤ 1/2 := by linarith
      linarith [mul_le_mul_of_nonneg_right h2 hR]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hB (le_of_not_ge ha)) (by positivity)) (by positivity)
  have step (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc s 1) (hst : t-s ≤ δ)
      (solve : Onto G I α (P s)) : Onto G I α (P t) := by
    intro f hfo z hz
    obtain ⟨ha,hn⟩ := hp s hs
    obtain ⟨hz0,ez0⟩ := zero_holder G I 2 ha.1 ha.2.1
    choose u hu using fun g : ↥(Holder G.atlas I 0 α) => solve g.val g.property z hz
    let D := shift G (P s) (P t)
    have hd0 : D 0 = 0 := by simp [D,shift,operator_zero]
    have mem (g : ↥(Holder G.atlas I 0 α)) : D (u g) ∈ Holder G.atlas I 0 α := by
      have hn' : holderNorm G.atlas I 2 α (u g - 0) < ⊤ := by
        rw [sub_zero]; exact (hu g).1.2.2.2.1
      have he := (hd s hs t ht _ (hu g).1 _ hz0 _ ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal hn'.ne).ge).holder ha.1 ha.2.1
      change D (u g) - D 0 ∈ _ at he
      rwa [hd0,sub_zero] at he
    let Φ : ↥(Holder G.atlas I 0 α) → ↥(Holder G.atlas I 0 α) :=
      fun g => ⟨f - (0 - D (u g)),holder_sub hi hfo
        (holder_sub hi (zero_holder G I 0 ha.1 ha.2.1).1 (mem g))⟩
    have contraction (g k : ↥(Holder G.atlas I 0 α)) (R : ℝ) (hR : 0 ≤ R)
        (hr : ForcingBound G I α R (g.val-k.val)) :
        ForcingBound G I α (R*(1/2)) ((Φ g).val-(Φ k).val) := by
      have e := solution_difference hT ha (hu g) (hu k)
      have h := est T ⟨hT,le_rfl⟩ (P s) ha hn _ (hr.holder ha.1 ha.2.1) 0 hz0 _ e
      have hu' : holderNorm G.atlas I 2 α (u g-u k) ≤
          ENNReal.ofReal (C*(costFactor G * R)) := by
        rw [ENNReal.ofReal_mul hc.le]
        refine h.trans (mul_le_mul_right ?_ _)
        change holderNorm G.atlas I 0 α (g.val-k.val) + holderNorm G.atlas I 2 α 0 ≤ _
        rw [ez0,add_zero]
        exact hr.norm_le ha.1
      have he : (Φ g).val-(Φ k).val = D (u g)-D (u k) := by dsimp [Φ]; abel
      rw [he]
      exact fun j i => (hd s hs t ht _ (hu g).1 _ (hu k).1 _ (by positivity) hu' j i).mono
        (small _ hst R hR)
    obtain ⟨g,hg⟩ := forcing_fixed_point hi ha.1 ha.2.1 Φ contraction
    refine ⟨u g,(hu g).1,(hu g).2.1,?_⟩
    intro r hr
    have e := (hu g).2.2 r hr
    rw [← hg hr] at e
    dsimp only [Φ,D,shift,Pi.sub_apply,Pi.zero_apply] at e
    change timeDerivative I (u g) r - linearOperator G (P t) (u g) r = f r
    rw [sub_eq_iff_eq_add.mp e]
    abel
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have go (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : t ≤ m*δ) :
      Onto G I α (P t) := by
    induction m generalizing t with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at h
      rw [le_antisymm h ht.1]
      exact h0
    | succ m ih =>
      let s := max 0 (t-δ)
      have hs : s ∈ Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (by linarith [ht.2])⟩
      exact step s t hs ⟨max_le ht.1 (by linarith),ht.2⟩
        (by linarith [show t-δ ≤ s from le_max_right _ _])
        (ih s hs (max_le (by positivity) (by push_cast at h; linarith)))
  exact go n 1 ⟨zero_le_one,le_rfl⟩ ((div_lt_iff₀ hδ).mp hn).le

section Segment
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : LinearData E}

def mix (s : ℝ) (x y : V) := (1-s) • x + s • y

def segment (A D : LinearData E) (s : ℝ) : LinearData E where
  A a p := mix s (A.A a p) (D.A a p)
  B a p := mix s (A.B a p) (D.B a p)
  C a p := mix s (A.C a p) (D.C a p)

lemma mix_bound (hs : s ∈ Icc (0:ℝ) 1) (x y : V) : ‖mix s x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2),Real.norm_of_nonneg hs.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1]))
    (mul_le_of_le_one_left (norm_nonneg _) hs.2)

lemma mix_sup (hs : s ∈ Icc (0:ℝ) 1) (S : Set (X M × ℝ)) (u w : Fn M V) :
    supCost (M := M) S (fun p => mix s (u p) (w p)) ≤
      supCost (M := M) S u + supCost (M := M) S w := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  exact (ENNReal.ofReal_le_ofReal (mix_bound hs _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (le_iSup₂_of_le p hp le_rfl)
      (le_iSup₂_of_le p hp le_rfl)))

lemma mix_semi (hs : s ∈ Icc (0:ℝ) 1) (S : Set (X M × ℝ)) (u w : Fn M V) :
    seminorm (M := M) S α (fun p => mix s (u p) (w p)) ≤
      seminorm (M := M) S α u + seminorm (M := M) S α w := by
  refine iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
    iSup_le fun hn => ?_
  have he : mix s (u p) (w p) - mix s (u q) (w q) = mix s (u p-u q) (w p-w q) := by
    unfold mix; rw [add_sub_add_comm,smul_sub,smul_sub]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mix_bound hs _ _)
    (Real.rpow_nonneg (distance_nonneg _ _) _))).trans ?_
  rw [add_div]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  all_goals exact le_iSup₂_of_le p hp (le_iSup₂_of_le q hq (le_iSup_of_le hn le_rfl))

lemma segment_norm (hs : s ∈ Icc (0:ℝ) 1) :
    coefficientNorm G.atlas I α (segment A D s) ≤
      coefficientNorm G.atlas I α A + coefficientNorm G.atlas I α D := by
  unfold coefficientNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  dsimp only [segment]
  have join {a b c x y z : ℝ≥0∞} (h : a ≤ b+c) (k : x ≤ y+z) :
      a+x ≤ b+y+(c+z) := by rw [add_add_add_comm b]; exact add_le_add h k
  exact join (join (join (join (join (mix_sup hs _ _ _) (mix_semi hs _ _ _))
    (mix_sup hs _ _ _)) (mix_semi hs _ _ _)) (mix_sup hs _ _ _)) (mix_semi hs _ _ _)

lemma segment_formula (G : Background E) (A D : LinearData E) (s : ℝ)
    (a : M) (t : ℝ) (v : Field E) (x : M) :
    linearAt G (segment A D s) a t v x =
      ((1-s : ℝ) : K) • linearAt G A a t v x + (s : K) • linearAt G D a t v x := by
  have e (U V : EndMat E) (w : Vec E) : Systems.act (E := E) (mix s U V) w =
      ((1-s : ℝ) : K) • Systems.act (E := E) U w + (s : K) • Systems.act (E := E) V w := by
    funext i
    simp only [Systems.act,mix,Pi.add_apply,Pi.smul_apply,RCLike.real_smul_eq_coe_mul,
      smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  have ep (U V : Mat M) : Systems.principal G.metric G.conn a (mix s U V) v x =
      ((1-s : ℝ) : K) • Systems.principal G.metric G.conn a U v x +
        (s : K) • Systems.principal G.metric G.conn a V v x := by
    simp only [Systems.principal,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,RCLike.ofReal_add,
      RCLike.ofReal_mul,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  have eb (U V : Ix M → EndMat E) (i : Ix M) : mix s U V i = mix s (U i) (V i) := rfl
  simp only [linearAt,segment,ep,eb]
  simp only [e,Finset.sum_add_distrib,← Finset.smul_sum,map_add,map_smul,smul_add]
  abel

lemma segment_system (hs : s ∈ Icc (0:ℝ) 1)
    (ha : LinearSystem G I α l L A) (hd : LinearSystem G I α l L D) :
    LinearSystem G I α l L (segment A D s) := by
  obtain ⟨ha,ha',hl,hL,hA,hp,he⟩ := ha
  obtain ⟨_,_,_,_,hD,hq,hf⟩ := hd
  refine ⟨ha,ha',hl,hL,(segment_norm hs).trans_lt (ENNReal.add_lt_top.mpr ⟨hA,hD⟩),?_,?_⟩
  · intro j p h
    obtain ⟨⟨ua,va⟩,wa⟩ := hp j p h
    obtain ⟨⟨ud,vd⟩,wd⟩ := hq j p h
    let U := A.A (G.atlas.center j) p
    let V := D.A (G.atlas.center j) p
    have e (ξ : X M) : quad (M := M) (mix s U V) ξ =
        (1-s) * quad (M := M) U ξ + s * quad (M := M) V ξ := by
      simp only [quad,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
        Finset.sum_add_distrib,Finset.mul_sum]
    have h1 := sub_nonneg.mpr hs.2
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i k
      change (1-s)*U i k+s*V i k = (1-s)*U k i+s*V k i
      exact congrArg₂ (· + ·) (congrArg ((1-s)*·) (ua i k)) (congrArg (s*·) (ud i k))
    · intro ξ hξ
      rw [show (segment A D s).A _ p = mix s U V from rfl,e]
      rcases hs.1.eq_or_lt with h|h
      · rw [← h]; simpa using va ξ hξ
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (va ξ hξ).le) (mul_pos h (vd ξ hξ))
    intro ξ
    rw [show (segment A D s).A _ p = mix s U V from rfl,e]
    constructor
    · exact (show l * ∑ i, ξ i ^ 2 = (1-s)*(l * ∑ i, ξ i ^ 2)+s*(l * ∑ i, ξ i ^ 2)
        by ring).le.trans (add_le_add (mul_le_mul_of_nonneg_left (wa ξ).1 h1)
          (mul_le_mul_of_nonneg_left (wd ξ).1 hs.1))
    exact (add_le_add (mul_le_mul_of_nonneg_left (wa ξ).2 h1)
      (mul_le_mul_of_nonneg_left (wd ξ).2 hs.1)).trans_eq (by ring)
  intro a x hx t ht u U ho hu hv
  rw [segment_formula,segment_formula,he a x hx t ht u U ho hu hv,hf a x hx t ht u U ho hu hv]

lemma endpoint_bound (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (P : SchauderCover G) (j : Fin P.count) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Holder G.atlas (Icc 0 T) 2 α, ∀ R : ℝ, 0 ≤ R →
      holderNorm G.atlas (Icc 0 T) 2 α v ≤ ENNReal.ofReal R →
      ∀ i, HB M (outer P j) (Icc 0 T) α (C*R) (rawComponents P (linearOperator G A v) j i) := by
  let I := Icc 0 T
  have form (a : M) : ∃ W, ChartFormula G a W := by
    obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G a
    exact ⟨_,formula_of_laws (frame_law G a) hΓ⟩
  obtain ⟨W,hs,hr⟩ := represents_of_formula P form j
  let Q := corrected P j W A
  obtain ⟨B,hB,hb⟩ := corrected_bounds P j W hs ha.1 ha.2.1
    (ENNReal.toReal_nonneg (a := coefficientNorm G.atlas I α A)) l L
  have hq : bounds (outer P j) I 0 α l L B Q := hb I A ha
    (ENNReal.ofReal_toReal ha.2.2.2.2.1.ne).ge
  have jets0 {V : Type} [RCLike V] {g : Fn M V}
      (h : controlled (M := M) (outer P j) I 0 α B g) :
      Higher.Jets M (outer P j) I 0 α B g := by
    rw [Higher.Jets]
    exact ⟨zero_bound hB.le h.2,by omega,by omega⟩
  have good : Higher.Good M (outer P j) I 0 α B Q :=
    ⟨fun i k => jets0 (hq.2.1 i k),fun i a b => jets0 (hq.2.2.1 i a b),
      fun a b => jets0 (hq.2.2.2 a b)⟩
  obtain ⟨U,hU,hu⟩ := chart_control P α T ha.1 ha.2.1 hT
  obtain ⟨Z,hZ,hz⟩ := Higher.controlled_to_jets M K 2 α T ha.1 ha.2.1 hT
  let C := Higher.factor M E.rank 0 B * (Z*U)
  have hC : 0 ≤ C := by unfold C Higher.factor; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro v hv R hR hn i
  have hraw := hu 0 T hT (by simp) 2 (.inr rfl) v hv R hR hn j
  have hj (a) := hz (P.center j) (P.R j) 0 T (U*R) hT (by simp) (by positivity)
    _ (hraw a)
  have ho := (Higher.op_bound Metric.isOpen_ball (uniqueDiffOn_Icc hT) good
    (w := rawComponents P v j) (fun a => (hj a).lower (by decide : 0 ≤ 2) le_rfl)
    (fun a e he => ((hj a).space (by decide)).2.2 e he) i).val
  have h : HB M (outer P j) I α (Higher.factor M E.rank 0 B * (Z * (U * R)))
      (Higher.op Q (rawComponents P v j) i) := ⟨ho.pos,ho.norm,ho.diff⟩
  apply (h.mono (show Higher.factor M E.rank 0 B * (Z * (U * R)) ≤ (C+1)*R by
    unfold C; rw [add_mul,one_mul]; simp only [mul_assoc]; exact le_add_of_nonneg_right hR
    )).restrict_eq (Subset.refl _)
  intro p hp
  exact hr ha p.2 hp.2 (v p.2) (raw_space P j (fun a => (hraw a).1) p.2 hp.2) p.1 hp.1 i

lemma pull_bound {U : Set (X M)} {z : X M} {r : ℝ} {φ : X M → X M}
    (h : Change M U z r φ) (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ H, ∀ f : Fn M K, HB M U I α H f →
      HB M (Metric.ball z r) I α (C*H) (fun p => f (φ p.1,p.2)) := by
  obtain ⟨L,hL,_,hl⟩ := h.bound
  have h0 := zero_lt_one.trans_le hL
  refine ⟨L^α,by positivity,?_⟩
  intro H f hf
  have hm (p : X M × ℝ) (hp : p ∈ Metric.ball z r ×ˢ I) :
      (φ p.1,p.2) ∈ U ×ˢ I := ⟨h.mem hp.1,hp.2⟩
  refine ⟨mul_nonneg (by positivity) hf.pos,fun p hp => (hf.size _ (hm p hp)).trans
    (le_mul_of_one_le_left hf.pos (Real.one_le_rpow hL ha.le)),fun p hp q hq => ?_⟩
  have hd : distance (M := M) (φ p.1,p.2) (φ q.1,q.2) ≤ L * distance (M := M) p q := by
    unfold distance
    rw [mul_add]
    exact add_le_add (hl _ hp.1 _ hq.1) (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL)
  refine ((hf.diff _ (hm p hp) _ (hm q hq)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (distance_nonneg _ _) hd ha.le) hf.pos)).trans_eq ?_
  rw [Real.mul_rpow h0.le (distance_nonneg _ _)]
  ring

lemma overlap_bound (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (P : SchauderCover G) (j : Fin P.count) (u : Fin G.atlas.count) (i : Fin E.rank)
    {z : X M} {r : ℝ} (hr : 0 < r) (hs : Metric.closedBall z r ⊆ overlap P u j) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Holder G.atlas (Icc 0 T) 2 α, ∀ R : ℝ, 0 ≤ R →
      holderNorm G.atlas (Icc 0 T) 2 α v ≤ ENNReal.ofReal R →
      HB M (Metric.ball z r) (Icc 0 T) α (C*R) (entry G (linearOperator G A v) u i) := by
  have ch : Change M (outer P j) z r (changeChart P u j) :=
    ⟨hr,Metric.isOpen_ball,fun _ hy => Metric.ball_subset_ball (P.margin j).le (hs hy).2.2,
      ((transition_smooth P u j).1.mono hs)⟩
  obtain ⟨B,hB,hb⟩ := endpoint_bound hT ha P j
  obtain ⟨C,hC,hc⟩ := pull_bound (K := K) (I := Icc 0 T) ch ha.1
  obtain ⟨W,hW,hw⟩ := uniform_smooth ha.1 ha.2.1 (Charts.factor P u j i)
    (fun k => ((transition_smooth P u j).2 i k).mono hs)
  let L := (Fintype.card (Fin E.rank) : ℝ) * (2*W*(C*B))
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L+1,by positivity,?_⟩
  intro v hv R hR hn
  have h := hb_sum (show 0 ≤ 2*W*(C*(B*R)) by positivity) fun k =>
    hb_mul (hw k (Icc 0 T)) (hc _ _ (hb v hv R hR hn k))
  apply (h.mono (show (Fintype.card (Fin E.rank) : ℝ) * (2*W*(C*(B*R))) ≤ (L+1)*R by
    unfold L; rw [add_mul,one_mul]; simp only [mul_assoc]; exact le_add_of_nonneg_right hR)
    ).restrict_eq (Subset.refl _)
  intro p hp
  exact transition_formula P u j (hs (Metric.ball_subset_closedBall hp.1)) _ p.2 i

lemma component_operator_bound (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (u : Fin G.atlas.count) (i : Fin E.rank) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Holder G.atlas (Icc 0 T) 2 α, ∀ R : ℝ, 0 ≤ R →
      holderNorm G.atlas (Icc 0 T) 2 α v ≤ ENNReal.ofReal R →
      HB M (chartDomain G u) (Icc 0 T) α (C*R) (entry G (linearOperator G A v) u i) := by
  obtain ⟨P⟩ := exists_schauderCover G
  have hs : core G.atlas u ⊆ ⋃ j, overlap P u j := by
    obtain ⟨δ,hd,hc⟩ := overlap_number P u
    intro x hx
    obtain ⟨j,hj⟩ := hc x hx
    exact mem_iUnion.mpr ⟨j,hj (Metric.mem_ball_self hd)⟩
  obtain ⟨n,j,z,r,hr,hsub,δ,hd,hc⟩ := finite_balls (M := M)
    (core_compact G u) (overlap P u) (overlap_open P u) hs
  obtain ⟨B,hB,hb⟩ := uniform_finite fun k =>
    overlap_bound hT ha P (j k) u i (hr k) (hsub k)
  refine ⟨(1+2/δ^α)*B,by positivity,?_⟩
  intro v hv R hR hn
  let g := entry G (linearOperator G A v) u i
  let S := chartDomain G u ×ˢ Icc 0 T
  have hz (p) (hp : p ∈ S) (hy : p.1 ∉ core G.atlas u) : g p = 0 :=
    component_off_core G u hp.1 hy _ i
  have localHB (x) (hx : x ∈ core G.atlas u) : HB M (Metric.ball x δ) (Icc 0 T) α (B*R) g := by
    obtain ⟨k,hk⟩ := hc x hx
    obtain ⟨b,hb',hb''⟩ := hb k
    exact ((hb'' v hv R hR hn).mono (mul_le_mul_of_nonneg_right hb' hR)).restrict_eq hk
      (fun _ _ => rfl)
  have hsup (p) (hp : p ∈ S) : ‖g p‖ ≤ B*R := by
    by_cases h : p.1 ∈ core G.atlas u
    · exact (localHB p.1 h).size p ⟨Metric.mem_ball_self hd,hp.2⟩
    rw [hz p hp h,norm_zero]
    positivity
  rw [mul_assoc]
  refine ⟨by positivity,fun p hp => (hsup p hp).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))),?_⟩
  apply glue_diff hd ha.1 (mul_nonneg hB.le hR) hz hsup
  intro p hp h q hq hdist
  exact (localHB p.1 h).diff p ⟨Metric.mem_ball_self hd,hp.2⟩ q ⟨hdist,hq.2⟩

theorem operator_bound (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Holder G.atlas (Icc 0 T) 2 α, ∀ R : ℝ, 0 ≤ R →
      holderNorm G.atlas (Icc 0 T) 2 α v ≤ ENNReal.ofReal R →
      ForcingBound G (Icc 0 T) α (C*R) (linearOperator G A v) := by
  obtain ⟨C,hC,hc⟩ := uniform_finite fun p : Fin G.atlas.count × Fin E.rank =>
    component_operator_bound hT ha p.1 p.2
  refine ⟨C,hC,?_⟩
  intro v hv R hR hn j i
  obtain ⟨b,hb,h⟩ := hc (j,i)
  exact (h v hv R hR hn).mono (mul_le_mul_of_nonneg_right hb hR)

lemma segment_shift (G : Background E) (A D : LinearData E) (s t : ℝ) (v : Path E) :
    shift G (segment A D s) (segment A D t) v = ((t-s : ℝ) : K) •
      (linearOperator G D v - linearOperator G A v) := by
  funext r x
  simp only [shift,Pi.sub_apply,Pi.smul_apply,linearOperator,segment_formula]
  rw [add_sub_add_comm,← sub_smul,← sub_smul,← RCLike.ofReal_sub,← RCLike.ofReal_sub,
    show 1-t-(1-s) = -(t-s) by ring,RCLike.ofReal_neg,neg_smul,smul_sub]
  abel

lemma bound_sub {V : Type} [NormedAddCommGroup V] {U : Set (X M)} {a b : Fn M V}
    (h : HB M U I α B a) (k : HB M U I α H b) : HB M U I α (B+H) (a-b) := by
  refine ⟨add_nonneg h.pos k.pos,fun p hp =>
    (norm_sub_le _ _).trans (add_le_add (h.size p hp) (k.size p hp)),?_⟩
  intro p hp q hq
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.diff p hp q hq) (k.diff p hp q hq))

lemma bound_smul {U : Set (X M)} {a : Fn M K} (h : HB M U I α B a) (c : K) :
    HB M U I α (‖c‖*B) (c • a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,?_,?_⟩
  · intro p hp
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (h.size p hp) (norm_nonneg _)
  intro p hp q hq
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.diff p hp q hq) (norm_nonneg _)

lemma entry_smul (G : Background E) (c : K) (v : Path E) (j i p) :
    entry G (c • v) j i p = c • entry G v j i p := by
  simp only [entry,component,Pi.smul_apply,map_smul,smul_eq_mul,mul_left_comm]

theorem onto_of_model (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hd : LinearSystem G (Icc 0 T) α l L D) (solve : Onto G (Icc 0 T) α A) :
    Onto G (Icc 0 T) α D := by
  let I := Icc 0 T
  let H := (coefficientNorm G.atlas I α A + coefficientNorm G.atlas I α D).toReal
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      LinearSystem G I α l L (segment A D s) ∧
      coefficientNorm G.atlas I α (segment A D s) ≤ ENNReal.ofReal H :=
    ⟨segment_system hs ha hd,(segment_norm hs).trans (ENNReal.ofReal_toReal
      (ENNReal.add_ne_top.mpr ⟨ha.2.2.2.2.1.ne,hd.2.2.2.2.1.ne⟩)).ge⟩
  obtain ⟨C,hC,hc⟩ := operator_bound hT ha
  obtain ⟨B,hB,hb⟩ := operator_bound hT hd
  have e₀ : segment A D 0 = A := by simp [segment,mix]
  have e₁ : segment A D 1 = D := by simp [segment,mix]
  rw [← e₁]
  apply method_of_continuity G hT (segment A D) ENNReal.toReal_nonneg
    (add_nonneg hB.le hC.le) hp _ (e₀.symm ▸ solve)
  intro s hs t ht v hv w hw R hR hn
  have h := holder_sub (uniqueDiffOn_Icc hT) hv hw
  rw [segment_shift,segment_shift,← smul_sub,sub_sub_sub_comm]
  intro j i
  have b := bound_sub (hb _ h R hR hn j i) (hc _ h R hR hn j i)
  have b' := bound_smul b ((t-s : ℝ) : K)
  rw [RCLike.norm_ofReal,abs_of_nonneg (sub_nonneg.mpr ht.1),
    show (t-s)*(B*R+C*R) = (B+C)*(t-s)*R by ring] at b'
  apply b'.restrict_eq (Subset.refl _)
  intro p hp'
  have op {Q : LinearData E} (hq : LinearSystem G I α l L Q) :
      (linearOperator G Q v - linearOperator G Q w) p.2 = linearOperator G Q (v-w) p.2 :=
    funext fun x => (operators_sub hT hq hv hw p.2 hp'.2 x).1.symm
  rw [entry_smul,entry_sub,Pi.smul_apply,Pi.sub_apply]
  simp only [entry,op hd,op ha]

end Segment

def ZeroInitial (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E) :=
  ∀ f ∈ Holder G.atlas I 0 α, ∃ v, Solution G I α A f 0 v

lemma extend_initial (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (solve : ZeroInitial G (Icc 0 T) α A) : Onto G (Icc 0 T) α A := by
  intro f hf z hz
  let I := Icc 0 T
  let u : Path E := fun _ => z
  have hi := uniqueDiffOn_Icc hT
  obtain ⟨C,_,hc⟩ := operator_bound hT ha
  have hL : linearOperator G A u ∈ Holder G.atlas I 0 α :=
    (hc u hz _ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hz.2.2.2.1.ne).ge).holder
      ha.1 ha.2.1
  have h0 := (zero_holder G I 0 ha.1 ha.2.1).1
  obtain ⟨w,hw⟩ := solve _ (holder_sub hi (holder_sub hi h0 hL) hf)
  refine ⟨u-w,holder_sub hi hz hw.1,?_,?_⟩
  · simp [hw.2.1,u]
  intro t ht
  funext x
  have e := congrFun (hw.2.2 t ht) x
  obtain ⟨e₁,e₂⟩ := operators_sub hT ha hz hw.1 t ht x
  have he : timeDerivative I u t x = 0 := by simp [timeDerivative,u]
  change timeDerivative I (u-w) t x - linearOperator G A (u-w) t x = f t x
  change timeDerivative I w t x - linearOperator G A w t x =
    0 - linearOperator G A u t x - f t x at e
  change timeDerivative I (u-w) t x = timeDerivative I u t x - _ at e₂
  change linearOperator G A (u-w) t x = linearOperator G A u t x - _ at e₁
  rw [e₁,e₂,he,sub_sub_sub_comm,e]
  abel

lemma relax_ellipticity {a b : ℝ} (h : LinearSystem G I α l L A)
    (ha : 0 < a) (hl : a ≤ l) (hb : L ≤ b) : LinearSystem G I α a b A := by
  obtain ⟨h1,h2,_,h4,h5,h6,h7⟩ := h
  refine ⟨h1,h2,ha,hl.trans (h4.trans hb),h5,?_,h7⟩
  intro j p hp
  obtain ⟨hu,hv⟩ := h6 j p hp
  exact ⟨hu,fun ξ => ⟨(mul_le_mul_of_nonneg_right hl (by positivity)).trans (hv ξ).1,
    (hv ξ).2.trans (mul_le_mul_of_nonneg_right hb (by positivity))⟩⟩

/-- It suffices to solve a single reference equation per background,
time interval and exponent, with zero initial value. -/
def ModelExistence : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V},
    0 < N.dim → 0 < F.rank →
    ∀ (G : Background F) (α T : ℝ), 0 < α → α < 1 → 0 < T →
    ∃ (A : LinearData F) (l L : ℝ), LinearSystem G (Icc 0 T) α l L A ∧
      ZeroInitial G (Icc 0 T) α A

theorem result_of_model (model : ModelExistence) : result := by
  apply result_of_solvability
  apply solvability_of_positive
  intro N V inst F hn hr G α l L T ht I D hd
  obtain ⟨A,a,b,ha,hs⟩ := model hn hr G α T hd.1 hd.2.1 ht
  have hp := lt_min ha.2.2.1 hd.2.2.1
  exact onto_of_model ht
    (relax_ellipticity ha hp (min_le_left _ _) (le_max_left b L))
    (relax_ellipticity hd hp (min_le_right _ _) (le_max_right b L))
    (extend_initial ht ha hs)


section Closure
variable {U : Ultrafilter ℕ} {u : ℕ → Path E}

def Converges (U : Ultrafilter ℕ) (I : Set ℝ) (u : ℕ → Path E) (v : Path E) :=
  ∀ t ∈ I, ∀ x a : M,
    Tendsto (fun n => E.coord a x (u n t x)) (U : Filter ℕ) (𝓝 (E.coord a x (v t x)))

lemma compactness (U : Ultrafilter ℕ) (hT : 0 < T) (hB : 0 ≤ B)
    (hu : ∀ n, u n ∈ Holder G.atlas (Icc 0 T) 2 α)
    (hb : ∀ n, holderNorm G.atlas (Icc 0 T) 2 α (u n) ≤ ENNReal.ofReal B) :
    ∃ v, Converges U (Icc 0 T) u v := by
  classical
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨C,hC,hc⟩ := chart_control P α T (hu 0).2.1 (hu 0).2.2.1 hT
  have point (t) (ht : t ∈ Icc 0 T) (x : M) :
      ∃ z : E.fiber x, ∀ a : M,
        Tendsto (fun n => E.coord a x (u n t x)) (U : Filter ℕ) (𝓝 (E.coord a x z)) := by
    obtain ⟨j,hx,hy⟩ := P.covers x
    let a := frame P j
    let y := chart a x
    have hy' : y ∈ outer P j := Metric.ball_subset_ball (P.margin j).le hy
    have ex : (chart a).symm y = x := (chart a).left_inv hx.1
    have hnorm (n : ℕ) : ‖E.coord a x (u n t x)‖ ≤ C*B := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      have h := hc 0 T hT (by simp) 2 (.inr rfl) _ (hu n) B hB (hb n) j i
      have e := jet_sup (i := 0) (j := 0) (by decide) (mul_nonneg hC.le hB)
        h.2 (p := (y,t)) ⟨hy',ht⟩
      simp only [mixed,norm_iteratedFDerivWithin_zero] at e
      change ‖E.coord a ((chart a).symm y) (u n t ((chart a).symm y)) i‖ ≤ C*B at e
      rwa [ex] at e
    obtain ⟨z,hz⟩ := Higher.compact_limit (l := U) (g := fun n => E.coord a x (u n t x))
      (Eventually.of_forall hnorm)
    refine ⟨(E.coord a x).symm z,fun b => ?_⟩
    let e := ((E.coord a x).symm.trans (E.coord b x)).toContinuousLinearEquiv
    apply ((e.continuous.tendsto z).comp hz).congr
    intro n
    change E.coord b x ((E.coord a x).symm (E.coord a x _)) = _
    rw [LinearEquiv.symm_apply_apply]
  choose z hz using point
  refine ⟨fun t x => if ht : t ∈ Icc 0 T then z t ht x else 0,?_⟩
  intro t ht x a
  simp only [dite_eq_left ht]
  exact hz t ht x a

lemma regular_local {D : Set (X M)} (ho : IsOpen D) {g : Fn M K}
    (h : ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ Regular (M := M) (Metric.ball x r) I 2 g) :
    Regular (M := M) D I 2 g := by
  intro s hs
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,hh⟩ := h x hx
    exact (hh s hs).1 x (Metric.mem_ball_self hr)
  · intro t ht x hx
    obtain ⟨r,hr,hh⟩ := h x hx
    exact (((hh s hs).2.1 t ht).contDiffAt (Metric.ball_mem_nhds x hr)).contDiffWithinAt
  intro k hk p hp
  obtain ⟨r,hr,hh⟩ := h p.1 hp.1
  let S := Metric.ball p.1 r ×ˢ I
  have hm : S ∈ 𝓝[D ×ˢ I] p := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds p.1 hr))]
      with q hq hy using ⟨hy,hq.2⟩
  have H := ((hh s hs).2.2 k hk p ⟨Metric.mem_ball_self hr,hp.2⟩).mono_of_mem_nhdsWithin hm
  apply H.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [hm,self_mem_nhdsWithin] with q hq hq'
  exact jet_eq (p := q) ho Metric.isOpen_ball hq'.1 hq.1 k s

lemma holder_limit (hT : 0 < T) (hB : 0 ≤ B)
    (hu : ∀ n, u n ∈ Holder G.atlas (Icc 0 T) 2 α)
    (hb : ∀ n, holderNorm G.atlas (Icc 0 T) 2 α (u n) ≤ ENNReal.ofReal B)
    (hl : Converges U (Icc 0 T) u v) : v ∈ Holder G.atlas (Icc 0 T) 2 α := by
  let I := Icc 0 T
  have hi := uniqueDiffOn_Icc hT
  have ha := (hu 0).2.1
  have ha' := (hu 0).2.2.1
  obtain ⟨C,hC,hc⟩ := Higher.controlled_to_jets M K 2 α T ha ha' hT
  obtain ⟨Z,hZ,hz⟩ := Higher.jets_to_controlled M K 2 α T ha ha' hT
  have ball (j i) (x : X M) (r : ℝ) (hs : Metric.ball x r ⊆ chartDomain G j) :
      controlled (M := M) (Metric.ball x r) I 2 α (Z*(C*B)) (entry G v j i) := by
    apply hz x r 0 T (C*B) hT (by simp) (by positivity)
    have h (n) := component_control (G := G) (hu n) (hb n) j i
    have hj (n) : Higher.Jets M (Metric.ball x r) I 2 α (C*B) (entry G (u n) j i) :=
      hc x r 0 T B hT (by simp) hB _ (controlled_restrict
        (domain_open G.closed _).uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hi hi hs
        (Subset.refl _) (h n) (fun _ _ => rfl))
    apply Higher.Jets.limit_ball (L := (U : Filter ℕ)) (u := fun n => entry G (u n) j i)
      hT ha (Eventually.of_forall hj)
    intro p hp
    let a := G.atlas.center j
    let y := (chart a).symm p.1
    exact ((tendsto_pi_nhds.mp (hl p.2 hp.2 y a)) i).const_mul (G.atlas.cut j y : K)
  refine ⟨G.closed,ha,ha',?_,?_⟩
  · apply ENNReal.sum_lt_top.mpr
    intro j _
    apply ENNReal.sum_lt_top.mpr
    intro i _
    obtain ⟨P⟩ := exists_schauderCover G
    obtain ⟨δ,hd,hδ⟩ := overlap_number P j
    refine (glue_component G j i v hd ha (show 0 ≤ Z*(C*B) by positivity) ?_).trans_lt
      ENNReal.ofReal_lt_top
    intro x hx
    obtain ⟨k,hk⟩ := hδ x hx
    exact (ball j i x δ (fun _ hy => (hk hy).1)).2
  intro j i
  apply regular_local (domain_open G.closed _)
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (domain_open (E := E) G.closed _) x hx
  exact ⟨r,hr,(ball j i x r hs).1⟩

open Higher

lemma dx_limit {k : ℕ} {D : Set (X M)} {g : ℕ → Fn M K} {w : Fn M K}
    (ho : IsOpen D) (hc : Convex ℝ D) (ha : 0 < α) (hk : 1 ≤ k)
    (hg : ∀ n, Jets M D I k α B (g n))
    (hl : ∀ p ∈ D ×ˢ I, Tendsto (fun n => g n p) (U : Filter ℕ) (𝓝 (w p)))
    (e : X M) (p) (hp : p ∈ D ×ˢ I) :
    Tendsto (fun n => Higher.dx M e (g n) p) (U : Filter ℕ) (𝓝 (Higher.dx M e w p)) := by
  have hB := (hg 0).val.pos
  refine (space_limit (l := U) (B := B) (f := fun n y => g n (y,p.2))
    (g := fun y => w (y,p.2)) hc ha hp.1 (Eventually.of_forall ?_)
    (fun y hy => hl (y,p.2) ⟨hy,hp.2⟩) ho).2 e
  intro n
  obtain ⟨_,hd,he⟩ := (hg n).space hk
  refine ⟨fun y hy => hd (y,p.2) ⟨hy,hp.2⟩,?_,?_⟩
  · exact ContinuousLinearMap.opNorm_le_of_unit_norm hB
      (fun a h => (he a h.le).val.norm p hp)
  intro y hy
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro a h
  have hdiff := (he a h.le).val.diff (y,p.2) ⟨hy,hp.2⟩ p hp
  simpa only [_root_.sub_apply,Higher.dx,distance,sub_self,abs_zero,Real.sqrt_zero,add_zero]
    using hdiff

lemma dt_limit {D : Set (X M)} {g : ℕ → Fn M K} {w : Fn M K}
    (hT : 0 < T) (ha : 0 < α)
    (hg : ∀ n, Jets M D (Icc 0 T) 2 α B (g n))
    (hl : ∀ p ∈ D ×ˢ Icc 0 T, Tendsto (fun n => g n p) (U : Filter ℕ) (𝓝 (w p)))
    (p) (hp : p ∈ D ×ˢ Icc 0 T) :
    Tendsto (fun n => Higher.dt M (Icc 0 T) (g n) p) (U : Filter ℕ)
      (𝓝 (Higher.dt M (Icc 0 T) w p)) := by
  refine (time_limit (l := U) (B := B) (f := fun n t => g n (p.1,t))
    (g := fun t => w (p.1,t)) (convex_Icc 0 T) (uniqueDiffOn_Icc hT) ha hp.2
    (Eventually.of_forall ?_) (fun t ht => hl (p.1,t) ⟨hp.1,ht⟩)).2
  intro n
  obtain ⟨hd,hv⟩ := (hg n).time le_rfl
  refine ⟨fun t ht => hd (p.1,t) ⟨hp.1,ht⟩,hv.val.norm p hp,?_⟩
  intro t ht
  simpa only [Higher.dt,distance,dist_self,zero_add] using
    hv.val.diff (p.1,t) ⟨hp.1,ht⟩ p hp

lemma op_limit {D : Set (X M)} {m : ℕ} {g : ℕ → Unknown M K m} {w : Unknown M K m}
    (ho : IsOpen D) (hc : Convex ℝ D) (ha : 0 < α)
    (hg : ∀ n i, Jets M D I 2 α B (g n i))
    (hl : ∀ i, ∀ p ∈ D ×ˢ I, Tendsto (fun n => g n i p) (U : Filter ℕ) (𝓝 (w i p)))
    (Q : Coeff M K m) (i) (p) (hp : p ∈ D ×ˢ I) :
    Tendsto (fun n => op Q (g n) i p) (U : Filter ℕ) (𝓝 (op Q w i p)) := by
  have h1 (a) (j : Ix M) := dx_limit ho hc ha (by decide : 1 ≤ 2)
    (fun n => hg n a) (hl a) (Pi.single j 1)
  have h2 (j k : Ix M) := dx_limit ho hc ha (by decide : 1 ≤ 2-1)
    (fun n => ((hg n i).space (by decide)).2.2 _ (unit_le k)) (h1 i k) (Pi.single j 1)
  unfold op
  exact ((tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
      (h2 j k p hp).const_smul _).add
    (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ =>
      (h1 a j p hp).const_mul _)).add
    (tendsto_finsetSum _ fun a _ => (hl a p hp).const_mul _)

lemma equation_limit (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hB : 0 ≤ B) (hu : ∀ n, u n ∈ Holder G.atlas (Icc 0 T) 2 α)
    (hb : ∀ n, holderNorm G.atlas (Icc 0 T) 2 α (u n) ≤ ENNReal.ofReal B)
    (hl : Converges U (Icc 0 T) u v) {g : ℕ → Path E} (hf : Converges U (Icc 0 T) g f)
    (he : ∀ n, ∀ t ∈ Icc 0 T, timeDerivative (Icc 0 T) (u n) t -
      linearOperator G A (u n) t = g n t) :
    ∀ t ∈ Icc 0 T, timeDerivative (Icc 0 T) v t - linearOperator G A v t = f t := by
  let I := Icc 0 T
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨C,hC,hc⟩ := chart_control P α T ha.1 ha.2.1 hT
  obtain ⟨Z,hZ,hz⟩ := controlled_to_jets M K 2 α T ha.1 ha.2.1 hT
  have form (a : M) : ∃ W, ChartFormula G a W := by
    obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G a
    exact ⟨_,formula_of_laws (frame_law G a) hΓ⟩
  have hraw (n) := hc 0 T hT (by simp) 2 (.inr rfl) _ (hu n) B hB (hb n)
  have hv := holder_limit hT hB hu hb hl
  have hreg (j i) := (hc 0 T hT (by simp) 2 (.inr rfl) _ hv _ ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hv.2.2.2.1.ne).ge j i).1
  intro t ht
  apply sub_eq_iff_eq_add'.mpr
  funext x
  obtain ⟨j,hx,hy⟩ := P.covers x
  let a := frame P j
  let y := chart a x
  have hy' : y ∈ outer P j := Metric.ball_subset_ball (P.margin j).le hy
  have ex : (chart a).symm y = x := (chart a).left_inv hx.1
  obtain ⟨W,_,hw⟩ := represents_of_formula P form j
  let Q := corrected P j W A
  have eq (n) := raw_solves P hT ha (he n) j hw (fun i => (hraw n j i).1)
  have hj (n i) : Jets M (outer P j) I 2 α (Z*(C*B)) (rawComponents P (u n) j i) :=
    hz (P.center j) (P.R j) 0 T (C*B) hT (by simp) (by positivity) _ (hraw n j i)
  have lim (i) (p) (hp : p ∈ outer P j ×ˢ I) :
      Tendsto (fun n => rawComponents P (u n) j i p) (U : Filter ℕ)
        (𝓝 (rawComponents P v j i p)) :=
    tendsto_pi_nhds.mp (hl p.2 hp.2 ((chart a).symm p.1) a) i
  apply (E.coord a x).injective
  funext i
  have hd := dt_limit hT ha.1 (fun n => hj n i) (lim i) (y,t) ⟨hy',ht⟩
  have hop := op_limit Metric.isOpen_ball (convex_ball _ _) ha.1 hj lim Q i (y,t) ⟨hy',ht⟩
  have hforce : Tendsto (fun n => rawComponents P (g n) j i (y,t)) (U : Filter ℕ)
      (𝓝 (rawComponents P f j i (y,t))) :=
    tendsto_pi_nhds.mp (hf t ht ((chart a).symm y) a) i
  have hlim := tendsto_nhds_unique hd ((hop.add hforce).congr
    (fun n => (eq n y hy' t ht i).symm))
  have hspace := hw ha t ht (v t) (raw_space P j (hreg j) t ht) y hy' i
  change E.coord a ((chart a).symm y) (linearOperator G A v t ((chart a).symm y)) i =
    expression Q a (v t) y t i at hspace
  rw [ex] at hspace
  change derivWithin (fun s => E.coord a ((chart a).symm y) (v s ((chart a).symm y)) i)
    I t = expression Q a (v t) y t i + E.coord a ((chart a).symm y) (f t ((chart a).symm y)) i at hlim
  have diff (k) : DifferentiableWithinAt ℝ (fun s => E.coord a x (v s x) k) I t := by
    have h := ((hreg j k 1 (by decide)).1 y hy').differentiableOn (by simp) t ht
    change DifferentiableWithinAt ℝ
      (fun s => E.coord a ((chart a).symm y) (v s ((chart a).symm y)) k) I t at h
    rwa [ex] at h
  rw [ex,time_chart a x v (uniqueDiffOn_Icc hT t ht) diff,← hspace] at hlim
  rw [Pi.add_apply,map_add,Pi.add_apply]
  exact hlim

/-- Pointwise convergence of the forcing suffices when the solutions stay
bounded in the full Hölder norm. No norm density in the top exponent is needed. -/
theorem solution_limit (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hB : 0 ≤ B) {g : ℕ → Path E}
    (hu : ∀ n, Solution G (Icc 0 T) α A (g n) 0 (u n))
    (hb : ∀ n, holderNorm G.atlas (Icc 0 T) 2 α (u n) ≤ ENNReal.ofReal B)
    (hf : ∀ t ∈ Icc 0 T, ∀ x a : M,
      Tendsto (fun n => E.coord a x (g n t x)) atTop (𝓝 (E.coord a x (f t x)))) :
    ∃ v, Solution G (Icc 0 T) α A f 0 v := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨v,hl⟩ := compactness U hT hB (fun n => (hu n).1) hb
  have hg : Converges U (Icc 0 T) g f :=
    fun t ht x a => (hf t ht x a).mono_left (Ultrafilter.of_le _)
  refine ⟨v,holder_limit hT hB (fun n => (hu n).1) hb hl,?_,
    equation_limit hT ha hB (fun n => (hu n).1) hb hl hg (fun n => (hu n).2.2)⟩
  funext x
  apply (E.coord x x).injective
  exact tendsto_nhds_unique (hl 0 (left_mem_Icc.mpr hT.le) x x)
    (tendsto_const_nhds.congr fun n => by rw [(hu n).2.1])

end Closure

/-- A dense family for the reference problem can be tested with uniformly
bounded Hölder norms and pointwise convergence in every fiber. -/
def Approximable (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E) :=
  ∀ f ∈ Holder G.atlas I 0 α,
    ∃ (g : ℕ → Path E) (R : ℝ), 0 ≤ R ∧
      (∀ n, g n ∈ Holder G.atlas I 0 α ∧
        holderNorm G.atlas I 0 α (g n) ≤ ENNReal.ofReal R ∧
        ∃ v, Solution G I α A (g n) 0 v) ∧
      ∀ t ∈ I, ∀ x a : M,
        Tendsto (fun n => E.coord a x (g n t x)) atTop (𝓝 (E.coord a x (f t x)))

theorem zero_initial_of_approximation (hT : 0 < T)
    (ha : LinearSystem G (Icc 0 T) α l L A)
    (h : Approximable G (Icc 0 T) α A) : ZeroInitial G (Icc 0 T) α A := by
  intro f hf
  obtain ⟨g,R,hR,hg,hl⟩ := h f hf
  choose u hu using fun n => (hg n).2.2
  let I := Icc 0 T
  let H := (coefficientNorm G.atlas I α A).toReal
  obtain ⟨C,hC,est⟩ := a_priori G α l L H T ENNReal.toReal_nonneg hT
  obtain ⟨hz,ez⟩ := zero_holder G I 2 ha.1 ha.2.1
  apply solution_limit hT ha (show 0 ≤ C*R by positivity) hu _ hl
  intro n
  have hn := est T ⟨hT,le_rfl⟩ A ha (ENNReal.ofReal_toReal ha.2.2.2.2.1.ne).ge
    _ (hg n).1 0 hz _ (hu n)
  rw [ENNReal.ofReal_mul hC.le]
  refine hn.trans (mul_le_mul_right ?_ _)
  change holderNorm G.atlas I 0 α (g n) + holderNorm G.atlas I 2 α 0 ≤ _
  rw [ez,add_zero]
  exact (hg n).2.1

theorem result_of_approximation
    (model : ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V},
      0 < N.dim → 0 < F.rank →
      ∀ (G : Background F) (α T : ℝ), 0 < α → α < 1 → 0 < T →
      ∃ (A : LinearData F) (l L : ℝ), LinearSystem G (Icc 0 T) α l L A ∧
        Approximable G (Icc 0 T) α A) : result := by
  apply result_of_model
  intro N V inst F hn hr G α T ha ha' ht
  obtain ⟨A,l,L,hA,h⟩ := model hn hr G α T ha ha' ht
  exact ⟨A,l,L,hA,zero_initial_of_approximation ht hA h⟩

end Continuation

namespace Sampling
open Continuation
open Charts hiding zero_mul
open scoped NNReal
variable {n : ℕ} {h B : ℝ}

def node (h : ℝ) (i : ℕ) : ℝ := i*h

def ramp (h : ℝ) (i : ℕ) (t : ℝ) := min 1 (max 0 ((t-node h i)/h))

lemma ramp_mono (hh : 0 < h) (i : ℕ) : Monotone (ramp h i) :=
  fun _ _ ht => min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub ht le_rfl) hh.le))

lemma ramp_lipschitz (hh : 0 < h) (i : ℕ) :
    LipschitzWith (h⁻¹).toNNReal (ramp h i) := by
  suffices LipschitzWith (h⁻¹).toNNReal (fun t => (t-node h i)/h) from
    (this.const_max 0).const_min 1
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh,
    Real.coe_toNNReal _ (by positivity),div_eq_inv_mul]

lemma cell (_hh : 0 < h) (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 (node h n)) :
    ∃ i < n, t ∈ Icc (node h i) (node h (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : node h n ≤ t
    · exact ⟨n,by omega,he,ht.2⟩
    have hpos : 0 < n := Nat.pos_of_ne_zero (by
      intro e; subst n; simp [node,ht.1] at he)
    obtain ⟨i,hi,hmem⟩ := ih hpos ⟨ht.1,le_of_not_ge he⟩
    exact ⟨i,by omega,hmem⟩

lemma ramp_cell (hh : 0 < h) {i : ℕ} {t : ℝ}
    (ht : t ∈ Icc (node h i) (node h (i+1))) :
    ramp h i t = (t-node h i)/h ∧ ramp h i t ∈ Icc 0 1 := by
  have h1 := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  have h2 : (t-node h i)/h ≤ 1 := by
    rw [div_le_iff₀ hh]
    have h3 := ht.2
    unfold node at *
    push_cast at h3
    linarith
  simp only [ramp,max_eq_right h1,min_eq_right h2]
  exact ⟨trivial,h1,h2⟩

lemma ramp_sum {V : Type} [AddCommGroup V] (hh : 0 < h) {i : ℕ} (hi : i < n)
    {t : ℝ} (ht : t ∈ Icc (node h i) (node h (i+1)))
    (v : ℕ → V) (F : ℝ → V → V) (h0 : ∀ a, F 0 a = 0) (h1 : ∀ a, F 1 a = a) :
    v 0 + ∑ k ∈ Finset.range n, F (ramp h k t) (v (k+1)-v k) =
      v i + F (ramp h i t) (v (i+1)-v i) := by
  have hm : Monotone (node h) :=
    fun _ _ e => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hh.le
  have hz (k : ℕ) (hk : i+1 ≤ k) : ramp h k t = 0 := by
    have he := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.2.trans (hm hk))) hh.le
    simp [ramp,max_eq_left he]
  have ho (k : ℕ) (hk : k < i) : ramp h k t = 1 := by
    have he : 1 ≤ (t-node h k)/h := by
      rw [le_div_iff₀ hh]
      have hle := (hm (show k+1 ≤ i from hk)).trans ht.1
      unfold node at *
      push_cast at hle
      linarith
    exact min_eq_left (he.trans (le_max_right _ _))
  rw [← Finset.sum_subset (Finset.range_mono (show i+1 ≤ n from hi))
    (fun k _ hk => by rw [hz k (le_of_not_gt (mt Finset.mem_range.mpr hk)),h0]),
    Finset.sum_range_succ]
  have e : ∑ k ∈ Finset.range i, F (ramp h k t) (v (k+1)-v k) =
      ∑ k ∈ Finset.range i, (v (k+1)-v k) :=
    Finset.sum_congr rfl fun k hk => by rw [ho k (Finset.mem_range.mp hk),h1]
  rw [e,Finset.sum_range_sub]
  abel

lemma ramp_mass (hh : 0 < h) (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 (node h n)) :
    ∑ i ∈ Finset.range n, ramp h i t = t/h := by
  obtain ⟨i,hi,h⟩ := cell hh hn ht
  have e := ramp_sum hh hi h (fun k => (k:ℝ)) (· * ·) zero_mul one_mul
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one,zero_add] at e
  rw [e,(ramp_cell hh h).1,node]
  field_simp
  ring

/-- Time interpolation using a finite sum of translates of a clipped affine function. -/
def sample (n : ℕ) (h : ℝ) (v : ℝ → K) (t : ℝ) :=
  v 0 + ∑ i ∈ Finset.range n, (ramp h i t : K) * (v (node h (i+1))-v (node h i))

lemma sample_cell (v : ℝ → K) (hh : 0 < h) {i : ℕ} (hi : i < n)
    {t : ℝ} (ht : t ∈ Icc (node h i) (node h (i+1))) :
    sample n h v t = ((1-ramp h i t : ℝ) : K) * v (node h i) +
      (ramp h i t : K) * v (node h (i+1)) := by
  have e := ramp_sum hh hi ht (fun k => v (node h k)) (fun a z => (a:K)*z)
    (by simp) (by simp)
  rw [show node h 0 = 0 by simp [node]] at e
  unfold sample
  rw [e,RCLike.ofReal_sub,RCLike.ofReal_one]
  ring

lemma blend_le {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {x y : K} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖((1-a : ℝ) : K)*x + (a:K)*y‖ ≤ B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg ha.1,
    abs_of_nonneg (sub_nonneg.mpr ha.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left hy ha.1)).trans_eq (by ring)

lemma node_mem (hh : 0 < h) {i : ℕ} (hi : i ≤ n) :
    node h i ∈ Icc 0 (node h n) :=
  ⟨by unfold node; positivity,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le⟩

lemma sample_error (hh : 0 < h) (hn : 0 < n) (ha : 0 < α) (hB : 0 ≤ B)
    {v : ℝ → K} (hv : ∀ s ∈ Icc 0 (node h n), ∀ t ∈ Icc 0 (node h n),
      ‖v s-v t‖ ≤ B*Real.sqrt |s-t|^α)
    {t : ℝ} (ht : t ∈ Icc 0 (node h n)) :
    ‖sample n h v t - v t‖ ≤ B*Real.sqrt h^α := by
  obtain ⟨i,hi,he⟩ := cell hh hn ht
  have hstep : node h (i+1) = node h i+h := by simp [node,add_mul]
  have e (s : ℝ) (hs : s ∈ Icc 0 (node h n)) (hd : |s-t| ≤ h) :=
    (hv s hs t ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hd) ha.le) hB)
  rw [sample_cell v hh hi he]
  convert blend_le (ramp_cell hh he).2
    (e _ (node_mem hh hi.le) (by rw [abs_le]; constructor <;> linarith [he.1,he.2]))
    (e _ (node_mem hh hi) (by rw [abs_le]; constructor <;> linarith [he.1,he.2])) using 2
  rw [RCLike.ofReal_sub,RCLike.ofReal_one]
  ring

lemma scale_le (hh : 0 < h) (ha : 0 < α) (ha' : α < 1)
    {x : ℝ} (hx : 0 ≤ x) (he : x ≤ h) :
    x/h * Real.sqrt h^α ≤ Real.sqrt x^α := by
  have e := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hx hh.le)
    ((div_le_one hh).mpr he) (show 0 ≤ 1/2*α by positivity) (show 1/2*α ≤ 1 by linarith)
  rw [Real.rpow_one,Real.div_rpow hx hh.le] at e
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hh.le,← Real.rpow_mul hx]
  exact (le_div_iff₀ (by positivity : 0 < h^(1/2*α))).mp e

lemma sample_diff (hh : 0 < h) (hn : 0 < n) (ha : 0 < α) (ha' : α < 1) (hB : 0 ≤ B)
    {v : ℝ → K} (hv : ∀ s ∈ Icc 0 (node h n), ∀ t ∈ Icc 0 (node h n),
      ‖v s-v t‖ ≤ B*Real.sqrt |s-t|^α)
    {s t : ℝ} (hs : s ∈ Icc 0 (node h n)) (ht : t ∈ Icc 0 (node h n)) :
    ‖sample n h v s - sample n h v t‖ ≤ 3*B*Real.sqrt |s-t|^α := by
  rcases le_total h |s-t| with e|e
  · have he := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt e) ha.le) hB
    have h1 := (sample_error hh hn ha hB hv hs).trans he
    have h2 := (sample_error hh hn ha hB hv ht).trans he
    rw [norm_sub_rev] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v s) _).trans
      ((add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _ (v t) _).trans
        (add_le_add (hv _ hs _ ht) h2))).trans_eq (by ring))
  have mass : ∑ i ∈ Finset.range n, |ramp h i s - ramp h i t| = |s-t|/h := by
    rcases le_total t s with hts|hts
    · simp only [abs_of_nonneg (sub_nonneg.mpr hts),
        abs_of_nonneg (sub_nonneg.mpr (ramp_mono hh _ hts)),
        Finset.sum_sub_distrib,ramp_mass hh hn hs,ramp_mass hh hn ht,sub_div]
    · simp only [abs_of_nonpos (sub_nonpos.mpr hts),
        abs_of_nonpos (sub_nonpos.mpr (ramp_mono hh _ hts)),
        Finset.sum_neg_distrib,Finset.sum_sub_distrib,ramp_mass hh hn hs,ramp_mass hh hn ht,
        neg_div,sub_div]
  unfold sample
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i =>
    |ramp h i s - ramp h i t| * (B * Real.sqrt h^α)) ?_).trans ?_)
  · intro i hi
    rw [← sub_mul,← RCLike.ofReal_sub,norm_mul,RCLike.norm_ofReal]
    have hi := Finset.mem_range.mp hi
    have h1 := hv _ (node_mem hh hi) _ (node_mem hh hi.le)
    rw [show node h (i+1) - node h i = h by simp [node,add_mul],abs_of_pos hh] at h1
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  rw [← Finset.sum_mul,mass,mul_left_comm]
  exact mul_le_mul (by linarith) (scale_le hh ha ha' (abs_nonneg _) e) (by positivity)
    (by positivity)

variable {D : Set (X M)} {u : Fn M K}

lemma time_diff (hu : HB M D I α B u) {x : X M} (hx : x ∈ D) :
    ∀ s ∈ I, ∀ t ∈ I, ‖u (x,s) - u (x,t)‖ ≤ B*Real.sqrt |s-t|^α :=
  fun s hs t ht => by simpa [Systems.distance] using hu.diff (x,s) ⟨hx,hs⟩ (x,t) ⟨hx,ht⟩

lemma sample_bound (hh : 0 < h) (hn : 0 < n) (ha : 0 < α) (ha' : α < 1)
    (hu : HB M D (Icc 0 (node h n)) α B u) :
    HB M D (Icc 0 (node h n)) α (4*B) (fun p => sample n h (fun t => u (p.1,t)) p.2) := by
  have hb := hu.pos
  refine ⟨by positivity,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,he⟩ := cell hh hn hp.2
    rw [sample_cell _ hh hi he]
    exact (blend_le (ramp_cell hh he).2 (hu.size (p.1,node h i) ⟨hp.1,node_mem hh hi.le⟩)
      (hu.size (p.1,node h (i+1)) ⟨hp.1,node_mem hh hi⟩)).trans (by linarith)
  intro p hp q hq
  obtain ⟨i,hi,he⟩ := cell hh hn hp.2
  have sp (t) (ht : t ∈ Icc 0 (node h n)) :
      ‖u (p.1,t) - u (q.1,t)‖ ≤ B*Systems.distance (M:=M) p q^α := by
    refine (hu.diff (p.1,t) ⟨hp.1,ht⟩ (q.1,t) ⟨hq.1,ht⟩).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ?_ ?_ ha.le) hb)
    · unfold Systems.distance; positivity
    simp [Systems.distance]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sample n h (fun t => u (q.1,t)) p.2) _).trans
    ((add_le_add (b := B*Systems.distance (M:=M) p q^α)
      (d := 3*B*Systems.distance (M:=M) p q^α) ?_ ?_).trans_eq (by ring))
  · rw [sample_cell _ hh hi he,sample_cell _ hh hi he]
    convert blend_le (ramp_cell hh he).2 (sp _ (node_mem hh hi.le))
      (sp _ (node_mem hh hi)) using 2
    ring
  exact (sample_diff hh hn ha ha' hb (time_diff hu hq.1) hp.2 hq.2).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _)
      (le_add_of_nonneg_left dist_nonneg) ha.le) (by positivity))

def interpolate (n : ℕ) (h : ℝ) (f : Path E) : Path E :=
  (fun _ => f 0) + ∑ i ∈ Finset.range n,
    fun t => (ramp h i t : K) • (f (node h (i+1)) - f (node h i))

lemma entry_interpolate (G : Background E) (j i) (f : Path E) (n h) :
    entry G (interpolate n h f) j i =
      fun p => sample n h (fun t => entry G f j i (p.1,t)) p.2 := by
  funext p
  simp only [entry,component,interpolate,sample,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,map_add,map_sum,map_smul,map_sub,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

lemma freeze (hf : f ∈ Holder G.atlas I 0 α) {s : ℝ} (hs : s ∈ I) :
    (fun _ => f s) ∈ Holder G.atlas I 0 α := by
  apply ForcingBound.holder (B := scaleNorm G.atlas I 0 α f) _ hf.2.1 hf.2.2.1
  intro j i
  have hu := bound_of_holder hf j i
  refine ⟨hu.pos,fun p hp => hu.size (p.1,s) ⟨hp.1,hs⟩,?_⟩
  intro p hp q hq
  refine (hu.diff (p.1,s) ⟨hp.1,hs⟩ (q.1,s) ⟨hq.1,hs⟩).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hf.2.1.le) hu.pos)
  · unfold Systems.distance; positivity
  simp [Systems.distance]

def Solves (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E) (f : Path E) :=
  ∃ v, Solution G I α A f 0 v

lemma Solves.sub (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    {g : Path E} (hf : Solves G (Icc 0 T) α A f) (hg : Solves G (Icc 0 T) α A g) :
    Solves G (Icc 0 T) α A (f-g) := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨w,hw⟩ := hg
  exact ⟨_,solution_difference hT ha hv hw⟩

def Separated (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E) :=
  ∀ z : Field E, (fun _ => z) ∈ Holder G.atlas I 0 α →
  ∀ (φ : ℝ → ℝ) (C : ℝ≥0), LipschitzWith C φ →
    Solves G I α A (fun t => (φ t : K) • z)

lemma solve_interpolate (hh : 0 < h) (hn : 0 < n)
    (ha : LinearSystem G (Icc 0 (node h n)) α l L A)
    (H : Separated G (Icc 0 (node h n)) α A)
    (hf : f ∈ Holder G.atlas (Icc 0 (node h n)) 0 α) :
    Solves G (Icc 0 (node h n)) α A (interpolate n h f) := by
  have ht : 0 < node h n := by unfold node; positivity
  let I := Icc 0 (node h n)
  have h0 : Solves G I α A (fun _ => f 0) := by
    simpa using H _ (freeze hf (left_mem_Icc.mpr ht.le)) (fun _ => 1) 0 (LipschitzWith.const _)
  have hz := h0.sub ht ha h0
  rw [sub_self] at hz
  have add {u v : Path E} (hu : Solves G I α A u) (hv : Solves G I α A v) :
      Solves G I α A (u+v) := by simpa using hu.sub ht ha (hz.sub ht ha hv)
  unfold interpolate
  apply add h0
  suffices ∀ S : Finset ℕ, S ⊆ Finset.range n → Solves G I α A (∑ i ∈ S,
      fun t => (ramp h i t : K) • (f (node h (i+1)) - f (node h i))) from this _ le_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | @insert i S hi ih =>
    intro hs
    rw [Finset.sum_insert hi]
    apply add _ (ih ((Finset.subset_insert _ _).trans hs))
    have he := Finset.mem_range.mp (hs (Finset.mem_insert_self _ _))
    have hm : (fun _ => f (node h (i+1)) - f (node h i)) ∈ Holder G.atlas I 0 α :=
      holder_sub (v := fun _ => f (node h (i+1))) (w := fun _ => f (node h i))
        (uniqueDiffOn_Icc ht) (freeze hf (node_mem hh he)) (freeze hf (node_mem hh he.le))
    exact H _ hm _ _ (ramp_lipschitz hh i)

lemma frames_of_entries {g : ℕ → Path E} {t : ℝ}
    (hl : ∀ j i, ∀ y ∈ Continuation.chartDomain G j,
      Tendsto (fun n => entry G (g n) j i (y,t)) atTop (𝓝 (entry G f j i (y,t)))) (x b : M) :
    Tendsto (fun n => E.coord b x (g n t x)) atTop (𝓝 (E.coord b x (f t x))) := by
  obtain ⟨j,hj,hx⟩ := active G x
  let a := G.atlas.center j
  have ha : Tendsto (fun n => E.coord a x (g n t x)) atTop (𝓝 (E.coord a x (f t x))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have e := hl j i (chart a x) ⟨x,⟨hx,trivial⟩,rfl⟩
    have hn : (G.atlas.cut j x : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hj.ne'
    simpa only [a,entry_at _ _ _ _ hx,inv_mul_cancel_left₀ hn] using
      e.const_mul (G.atlas.cut j x : K)⁻¹
  let e := ((E.coord a x).symm.trans (E.coord b x)).toContinuousLinearEquiv
  have he (z : E.fiber x) : e (E.coord a x z) = E.coord b x z := by
    change E.coord b x ((E.coord a x).symm (E.coord a x z)) = _
    rw [LinearEquiv.symm_apply_apply]
  simpa only [Function.comp_def,he] using (e.continuous.tendsto _).comp ha

theorem approximable_of_separated (ht : 0 < T)
    (ha : LinearSystem G (Icc 0 T) α l L A) (H : Separated G (Icc 0 T) α A) :
    Approximable G (Icc 0 T) α A := by
  intro f hf
  let B := scaleNorm G.atlas (Icc 0 T) 0 α f
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  let h (n : ℕ) := T / ((n+1 : ℕ) : ℝ)
  have hh (n) : 0 < h n := by unfold h; positivity
  have he (n) : node (h n) (n+1) = T := by unfold node h; field_simp
  let g (n : ℕ) := interpolate (n+1) (h n) f
  refine ⟨g,costFactor G * (4*B),by unfold costFactor; positivity,?_,?_⟩
  · intro n
    have h1 : ForcingBound G (Icc 0 T) α (4*B) (g n) := by
      intro j i
      have h2 := bound_of_holder hf j i
      unfold g
      rw [entry_interpolate,← he n]
      apply sample_bound (hh n) (Nat.succ_pos _) ha.1 ha.2.1
      rw [he]
      exact h2
    refine ⟨h1.holder ha.1 ha.2.1,h1.norm_le ha.1,?_⟩
    change Solves G (Icc 0 T) α A (interpolate (n+1) (h n) f)
    rw [← he n]
    apply solve_interpolate (hh n) (Nat.succ_pos _) (l:=l) (L:=L) <;> rwa [he]
  intro t ht'
  apply frames_of_entries (G:=G)
  intro j i y hy
  have hlim : Tendsto h atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have lim : Tendsto (fun n => B * Real.sqrt (h n)^α) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Real.zero_rpow ha.1.ne',mul_zero] using
      ((hlim.sqrt).rpow_const (Or.inr ha.1.le)).const_mul B
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  unfold g
  rw [entry_interpolate]
  exact sample_error (hh n) (Nat.succ_pos _) ha.1 hb
    (v:=fun s => entry G f j i (y,s))
    (by rw [he]; exact time_diff (bound_of_holder hf j i) hy) (by rwa [he])

end Sampling

namespace Smoothing
open Charts hiding zero_mul
open Continuation MeasureTheory ContinuousLinearMap Metric
open scoped Convolution

variable {B : ℝ} {u : X M → K} {D : Set (X M)}

def Spatial (M : Manifold) (α B : ℝ) (u : X M → K) :=
  HB M univ univ α B (fun p => u p.1)

lemma Spatial.continuous (h : Spatial M α B u) (ha : 0 < α) : Continuous u := by
  have hc := HB.cont ha h
  rw [univ_prod_univ,continuousOn_univ] at hc
  exact hc.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))

lemma Spatial.size (h : Spatial M α B u) (x : X M) : ‖u x‖ ≤ B :=
  HB.size h (x,0) ⟨trivial,trivial⟩

lemma Spatial.diff (h : Spatial M α B u) (x y : X M) :
    ‖u x - u y‖ ≤ B*dist x y^α := by
  simpa [Systems.distance] using HB.diff h (x,0) ⟨trivial,trivial⟩ (y,0) ⟨trivial,trivial⟩

lemma average_bound (φ : ContDiffBump (0 : X M)) (g : X M → K)
    (hg : ∀ x, ‖g x‖ ≤ B) : ‖∫ x, φ.normed volume x • g x‖ ≤ B := by
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B) ?_).trans_eq ?_
  · filter_upwards with x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (hg x) (φ.nonneg_normed _)
  rw [integral_mul_const,φ.integral_normed,one_mul]

def smooth (φ : ContDiffBump (0 : X M)) (u : X M → K) : X M → K :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

lemma smooth_bound (φ : ContDiffBump (0 : X M)) (ha : 0 < α)
    (hu : Spatial M α B u) : Spatial M α B (smooth φ u) := by
  have hi := (φ.hasCompactSupport_normed (μ:=volume)).convolutionExists_left (lsmul ℝ ℝ)
    φ.continuous_normed ((hu.continuous ha).locallyIntegrable (μ:=volume))
  refine ⟨HB.pos hu,fun p _ => average_bound φ (fun x => u (p.1-x)) (fun x => hu.size _),?_⟩
  intro p _ q _
  unfold smooth
  rw [convolution_def,convolution_def,← integral_sub (hi p.1) (hi q.1)]
  simp only [lsmul_apply,← smul_sub]
  apply average_bound
  intro x
  have e := hu.diff (p.1-x) (q.1-x)
  rw [dist_sub_right] at e
  exact e.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ha.le) (HB.pos hu))

lemma smooth_approx (ha : 0 < α) (hu : Spatial M α B u) 
    (hz : ∀ x ∉ D, u x = 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ g : ℕ → X M → K, (∀ n, ContDiff ℝ ∞ (g n) ∧ Spatial M α B (g n) ∧
      ∀ x ∉ cthickening δ D, g n x = 0) ∧ ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (u x)) := by
  let r (n : ℕ) := δ / ((n+1 : ℕ) : ℝ)
  have hr (n) : 0 < r n := by unfold r; positivity
  let φ (n : ℕ) : ContDiffBump (0 : X M) :=
    ⟨_,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have hlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
  have h := hu.continuous ha
  refine ⟨fun n => smooth (φ n) u,fun n => ⟨?_,smooth_bound _ ha hu,?_⟩,
    ContDiffBump.convolution_tendsto_right_of_continuous hlim h⟩
  · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left _
      (φ n).contDiff_normed h.locallyIntegrable
  intro x hx
  have he (y) (hy : y ∈ ball x (φ n).rOut) : u y = 0 := by
    apply hz
    intro hmem
    apply hx
    apply mem_cthickening_of_dist_le _ _ _ _ hmem
    rw [dist_comm]
    exact (mem_ball.mp hy).le.trans
      (div_le_self hd.le (by simp : (1:ℝ) ≤ ((n+1 : ℕ) : ℝ)))
  have ex := he x (mem_ball_self (hr n))
  exact ((φ n).normed_convolution_eq_right (fun y hy => (he y hy).trans ex.symm)).trans ex

def extend (G : Background E) (z : Field E) (j : Fin G.atlas.count) (i : Fin E.rank) :=
  (Continuation.chartDomain G j).indicator (component G.atlas z j i)

lemma extend_zero (G : Background E) (z : Field E) (j i) (x : X M)
    (hx : x ∉ core G.atlas j) : extend G z j i x = 0 := by
  by_cases h : x ∈ Continuation.chartDomain G j
  · rw [extend,indicator_of_mem h]
    exact component_off_core G j h hx _ _
  exact indicator_of_notMem h _

lemma approx_chart {z : Field E} (hf : (fun _ => z) ∈ Holder G.atlas (Icc 0 T) 0 α)
    (ht : 0 < T) (j : Fin G.atlas.count) :
    ∃ (D : Set (X M)) (B : ℝ) (g : Fin E.rank → ℕ → X M → K),
      IsCompact D ∧ D ⊆ Continuation.chartDomain G j ∧ 0 ≤ B ∧
      (∀ i n, ContDiff ℝ ∞ (g i n) ∧ Spatial M α B (g i n) ∧ ∀ x ∉ D, g i n x = 0) ∧
      ∀ i x, Tendsto (fun n => g i n x) atTop (𝓝 (extend G z j i x)) := by
  have sub : core G.atlas j ⊆ Continuation.chartDomain G j := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨G.atlas.subordinate j hx,trivial⟩,rfl⟩
  obtain ⟨δ,hd,hsub⟩ := (core_compact G j).exists_cthickening_subset_open
    (domain_open G.closed _) sub
  let B := scaleNorm G.atlas (Icc 0 T) 0 α (fun _ => z)
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  have bound (i : Fin E.rank) : Spatial M α ((1+2/δ^α)*B) (extend G z j i) := by
    have h := bound_of_holder hf j i
    have h0 := left_mem_Icc.mpr ht.le
    have size (x) : ‖extend G z j i x‖ ≤ B := by
      by_cases he : x ∈ Continuation.chartDomain G j
      · rw [extend,indicator_of_mem he]
        exact h.size (x,0) ⟨he,h0⟩
      rw [extend,indicator_of_notMem he,norm_zero]
      exact hb
    refine ⟨by positivity,fun p _ => (size p.1).trans (le_mul_of_one_le_left hb
      (le_add_of_nonneg_right (by positivity))),?_⟩
    apply glue_diff hd hf.2.1 hb (fun p _ => extend_zero G z j i p.1) (fun p _ => size p.1)
    intro p _ hp q _ hq
    have hy := hsub (mem_cthickening_of_dist_le _ _ _ _ hp hq.le)
    rw [extend,indicator_of_mem (sub hp),indicator_of_mem hy]
    exact (h.diff (p.1,0) ⟨sub hp,h0⟩ (q.1,0) ⟨hy,h0⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (distance_nonneg _ _)
        (by simp [Systems.distance]) hf.2.1.le) hb)
  choose g hg hl using fun i => smooth_approx hf.2.1 (bound i) (extend_zero G z j i) hd
  exact ⟨_,_,g,(core_compact G j).cthickening,hsub,by positivity,hg,hl⟩

open scoped Classical

def liftSection (a : M) (g : Fin E.rank → X M → K) : Field E :=
  fun x => if x ∈ patch E a then (E.coord a x).symm (fun k => g k (chart a x)) else 0

lemma lift_zero {a : M} {g : Fin E.rank → X M → K}
    (hg : ∀ i x, x ∉ D → g i x = 0) {x : M} (hx : x ∉ (chart a).symm '' D) :
    liftSection (E:=E) a g x = 0 := by
  unfold liftSection
  split
  · next h =>
      have he : chart a x ∉ D := fun h' => hx ⟨_,h',(chart a).left_inv h.1⟩
      rw [show (fun k => g k (chart a x)) = 0 from funext fun k => hg k _ he,map_zero]
  · rfl

lemma lift_support {a : M} (hc : IsCompact D) (hd : D ⊆ domain E a univ) :
    IsCompact ((chart a).symm '' D) ∧ (chart a).symm '' D ⊆ patch E a := by
  refine ⟨hc.image_of_continuousOn ((continuousOn_extChartAt_symm (I:=M.model) a).mono
    (fun y hy => (domain_target (hd hy)).1)),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (domain_target (hd hy)).2

lemma lift_smooth {a : M} (hc : IsCompact D) (hd : D ⊆ domain E a univ)
    {g : Fin E.rank → X M → K} (hs : ∀ i, ContDiff ℝ ∞ (g i))
    (hg : ∀ i x, x ∉ D → g i x = 0) :
    E.SectionOn univ (liftSection (E:=E) a g) := by
  intro b i x hx
  by_cases he : x ∈ (chart a).symm '' D
  · have hp := (lift_support hc hd).2 he
    have hn : patch E a ∈ 𝓝 x :=
      inter_mem (extChartAt_source_mem_nhds' hp.1) ((E.opened _).mem_nhds hp.2)
    have h := (section_from_components (E:=E) a g hs b i).contMDiffAt
      (inter_mem hn ((E.opened b).mem_nhds hx.2))
    apply ContMDiffAt.contMDiffWithinAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    simp only [liftSection,ite_eq_left hy]
  have hn := (lift_support hc hd).1.isClosed.isOpen_compl.mem_nhds he
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_const (c:=(0:K))).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  simp only [lift_zero hg hy,map_zero,Pi.zero_apply]

def region (G : Background E) (j : Fin G.atlas.count) (a : M) :=
  Continuation.chartDomain G j ∩ (chart (G.atlas.center j)).symm ⁻¹' patch E a

lemma region_open (G : Background E) (j : Fin G.atlas.count) (a : M) :
    IsOpen (region G j a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hc := (continuousOn_extChartAt_symm (I := M.model) (G.atlas.center j)).mono
    (fun y (h : y ∈ Continuation.chartDomain G j) => (domain_target h).1)
  have hd := (domain_open G.closed _).mem_nhds hy.1
  have hx : (chart (G.atlas.center j)).symm y ∈ patch E a := hy.2
  exact inter_mem hd ((hc.continuousAt hd).preimage_mem_nhds
    (inter_mem (extChartAt_source_mem_nhds' hx.1) ((E.opened _).mem_nhds hx.2)))

def weight (G : Background E) (j : Fin G.atlas.count) (a : M)
    (i k : Fin E.rank) (y : X M) : K :=
  let x := (chart (G.atlas.center j)).symm y
  (G.atlas.cut j x : K) * E.coord (G.atlas.center j) x
    ((E.coord a x).symm (Pi.single k 1)) i

lemma local_lift_bound (G : Background E) (j : Fin G.atlas.count) (a : M) (i : Fin E.rank)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 ≤ B) {y : X M} {r : ℝ} (hr : 0 < r)
    (hs : closedBall y r ⊆ region G j a) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Fin E.rank → X M → K, (∀ k, Spatial M α B (g k)) →
      HB M (ball y r) univ α C (entry G (fun _ => liftSection a g) j i) := by
  let b := G.atlas.center j
  let φ := chart a ∘ (chart b).symm
  have h := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) b).mono
    (fun x (hx : x ∈ closedBall y r) => (domain_target (hs hx).1).1)
  have ch : Change M univ y r φ := by
    have hc : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart a)
        (chart a).source := by
      rw [show (chart a).source = _ from extChartAt_source (I := M.model) a]
      exact contMDiffOn_extChartAt
    exact ⟨hr,isOpen_univ,mapsTo_univ _ _,(hc.comp h (fun _ hx => (hs hx).2.1)).contDiffOn⟩
  obtain ⟨C,hC,hc⟩ := pull_bound (K := K) (I := univ) ch ha
  have hw (k) : ContDiffOn ℝ ∞ (weight G j a i k) (closedBall y r) := by
    have ht := ((E.transition b a (Pi.single k 1) i).comp h
      (fun _ hx => ⟨(domain_target (hs hx).1).2.2,(hs hx).2.2⟩)).contDiffOn
    have hu := ((G.atlas.smooth j).comp h (mapsTo_univ _ _)).contDiffOn
    exact ((RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn hu).mul ht
  obtain ⟨W,hW,hws⟩ := uniform_smooth ha ha' _ hw
  refine ⟨(Fintype.card (Fin E.rank) : ℝ) * (2*W*(C*B))+1,by positivity,?_⟩
  intro g hg
  have hv := hb_sum (show 0 ≤ 2*W*(C*B) by positivity) fun k =>
    hb_mul (hws k univ) (hc _ _ (hg k))
  apply (hv.mono (le_add_of_nonneg_right zero_le_one)).restrict_eq (Subset.refl _)
  intro p hp
  have he : (chart (G.atlas.center j)).symm p.1 ∈ patch E a := (hs (ball_subset_closedBall hp.1)).2
  dsimp only [entry,component]
  rw [frame_expansion (E:=E) b a,Finset.mul_sum]
  simp only [liftSection,ite_eq_left he,LinearEquiv.apply_symm_apply,weight,φ,Function.comp_apply,
    b,mul_assoc]

lemma lift_bound (G : Background E) (j : Fin G.atlas.count) (a : M) (i : Fin E.rank)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 ≤ B)
    (hc : IsCompact D) (hd : D ⊆ domain E a univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Fin E.rank → X M → K, (∀ k, Spatial M α B (g k)) →
      (∀ k x, x ∉ D → g k x = 0) →
      HB M (Continuation.chartDomain G j) univ α C (entry G (fun _ => liftSection a g) j i) := by
  let b := G.atlas.center j
  let S := tsupport (G.atlas.cut j) ∩ (chart a).symm '' D
  let L := chart b '' S
  have hcomp : IsCompact L :=
    ((lift_support hc hd).1.inter_left (isClosed_tsupport _)).image_of_continuousOn
      ((continuousOn_extChartAt _).mono (fun _ hx => (G.atlas.subordinate j hx.1).1))
  have hs : L ⊆ region G j a := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x,⟨G.atlas.subordinate j hx.1,trivial⟩,rfl⟩,?_⟩
    change (chart b).symm (chart b x) ∈ patch E a
    rw [(chart b).left_inv (G.atlas.subordinate j hx.1).1]
    exact (lift_support hc hd).2 hx.2
  obtain ⟨n,_,z,r,hr,hsub,δ,hδ,hcov⟩ := finite_balls (M:=M) hcomp
    (fun _ : Unit => region G j a) (fun _ => region_open G j a)
    (fun _ hx => mem_iUnion.mpr ⟨(),hs hx⟩)
  obtain ⟨C,hC,hb'⟩ := uniform_finite fun k =>
    local_lift_bound G j a i ha ha' hb (hr k) (hsub k)
  refine ⟨(1+2/δ^α)*C,by positivity,?_⟩
  intro g hg hz
  let v := entry G (fun _ => liftSection a g) j i
  have zero (p) (hp : p ∈ Continuation.chartDomain G j ×ˢ (univ : Set ℝ)) (he : p.1 ∉ L) : v p = 0 := by
    let x := (chart b).symm p.1
    by_cases h : x ∈ tsupport (G.atlas.cut j)
    · have hx : x ∉ (chart a).symm '' D := fun h' =>
        he ⟨x,⟨h,h'⟩,(chart b).right_inv (domain_target hp.1).1⟩
      have e := lift_zero (E:=E) hz hx
      dsimp only [x,b] at e
      simp [v,entry,component,e]
    have e : G.atlas.cut j x = 0 := Classical.byContradiction fun ne => h (subset_tsupport _ ne)
    dsimp only [x,b] at e
    simp only [v,entry,component,e,RCLike.ofReal_zero,zero_mul]
  have loc (x) (hx : x ∈ L) : HB M (ball x δ) univ α C v := by
    obtain ⟨k,hk⟩ := hcov x hx
    obtain ⟨c,he,hf⟩ := hb' k
    exact ((hf g hg).mono he).restrict_eq hk (fun _ _ => rfl)
  have size (p) (hp : p ∈ Continuation.chartDomain G j ×ˢ (univ : Set ℝ)) : ‖v p‖ ≤ C := by
    by_cases he : p.1 ∈ L
    · exact (loc _ he).size p ⟨mem_ball_self hδ,trivial⟩
    rw [zero p hp he,norm_zero]
    exact hC.le
  refine ⟨by positivity,fun p hp => (size p hp).trans
    (le_mul_of_one_le_left hC.le (le_add_of_nonneg_right (by positivity))),?_⟩
  apply glue_diff hδ ha hC.le zero size
  intro p hp he q hq e
  exact (loc _ he).diff p ⟨mem_ball_self hδ,trivial⟩ q ⟨e,trivial⟩

open scoped NNReal

lemma time_factor (M : Manifold) (K : Type) [RCLike K] {φ : ℝ → ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (ht : 0 < T) (ha : 0 < α) (ha' : α < 1) :
    ∃ R, ODE.TimeHB M (Icc 0 T) α R (fun t => (φ t : K)) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous.continuousOn (s:=Icc 0 T))
  have hr := (norm_nonneg _).trans (hR 0 (left_mem_Icc.mpr ht.le))
  refine ⟨2*R+C,by positivity,?_,?_⟩
  · intro p hp
    rw [RCLike.norm_ofReal,← Real.norm_eq_abs]
    exact (hR _ hp.2).trans (by linarith [C.coe_nonneg])
  intro p hp q hq
  rw [← RCLike.ofReal_sub,RCLike.norm_ofReal,← Real.norm_eq_abs]
  by_cases h : Systems.distance (M:=M) p q ≤ 1
  · have hh : Real.sqrt |p.2-q.2| ≤ Systems.distance (M:=M) p q :=
      le_add_of_nonneg_left dist_nonneg
    have h1 : |p.2-q.2| ≤ Systems.distance (M:=M) p q := by
      rw [← Real.sq_sqrt (abs_nonneg (p.2-q.2))]
      nlinarith [Real.sqrt_nonneg |p.2-q.2|]
    have h2 : Systems.distance (M:=M) p q ≤ Systems.distance (M:=M) p q ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (distance_nonneg (M := M) p q)
        h ha.le ha'.le
    exact (hφ.norm_sub_le _ _).trans
      (mul_le_mul (by linarith) (h1.trans h2) (abs_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add (hR _ hp.2) (hR _ hq.2)).trans
    ((show R+R ≤ 2*R+C by linarith [C.coe_nonneg]).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge h) ha.le))))

open Sampling

lemma solve_limit (hT : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    {g : ℕ → Path E} {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ n, ForcingBound G (Icc 0 T) α R (g n))
    (hs : ∀ n, Solves G (Icc 0 T) α A (g n))
    (hl : ∀ t ∈ Icc 0 T, ∀ x a : M,
      Tendsto (fun n => E.coord a x (g n t x)) atTop (𝓝 (E.coord a x (f t x)))) :
    Solves G (Icc 0 T) α A f := by
  choose u hu using hs
  let I := Icc 0 T
  let H := (coefficientNorm G.atlas I α A).toReal
  obtain ⟨C,hC,est⟩ := a_priori G α l L H T ENNReal.toReal_nonneg hT
  obtain ⟨hz,ez⟩ := zero_holder G I 2 ha.1 ha.2.1
  apply solution_limit hT ha (show 0 ≤ C*(costFactor G*R) by unfold costFactor; positivity) hu _ hl
  intro n
  have hn := est T ⟨hT,le_rfl⟩ A ha (ENNReal.ofReal_toReal ha.2.2.2.2.1.ne).ge
    _ ((hg n).holder ha.1 ha.2.1) 0 hz _ (hu n)
  rw [ENNReal.ofReal_mul hC.le]
  refine hn.trans (mul_le_mul_right ?_ _)
  change holderNorm G.atlas I 0 α (g n) + holderNorm G.atlas I 2 α 0 ≤ _
  rw [ez,add_zero]
  exact (hg n).norm_le ha.1

def piece (G : Background E) (z : Field E) (j : Fin G.atlas.count) : Field E :=
  fun x => (G.atlas.cut j x : K) • z x

lemma piece_limit (G : Background E) (z : Field E) (j : Fin G.atlas.count)
    {g : Fin E.rank → ℕ → X M → K}
    (hl : ∀ i x, Tendsto (fun n => g i n x) atTop (𝓝 (extend G z j i x))) (x b : M) :
    Tendsto (fun n => E.coord b x (liftSection (G.atlas.center j) (fun i => g i n) x))
      atTop (𝓝 (E.coord b x (piece G z j x))) := by
  let a := G.atlas.center j
  by_cases hx : x ∈ patch E a
  · have hd : chart a x ∈ Continuation.chartDomain G j := ⟨x,⟨hx,trivial⟩,rfl⟩
    have h : Tendsto (fun n i => g i n (chart a x)) atTop (𝓝 (E.coord a x (piece G z j x))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have e := hl i (chart a x)
      rw [extend,indicator_of_mem hd] at e
      change Tendsto _ _ (𝓝 ((G.atlas.cut j ((chart a).symm (chart a x)) : K) *
        E.coord a _ (z ((chart a).symm (chart a x))) i)) at e
      rw [(chart a).left_inv hx.1] at e
      simpa only [piece,map_smul,Pi.smul_apply,smul_eq_mul] using e
    let e := ((E.coord a x).symm.trans (E.coord b x)).toContinuousLinearEquiv
    have h' := (e.continuous.tendsto _).comp h
    change Tendsto (fun n => E.coord b x ((E.coord a x).symm (fun i => g i n (chart a x))))
      atTop (𝓝 (E.coord b x ((E.coord a x).symm (E.coord a x _)))) at h'
    rw [LinearEquiv.symm_apply_apply] at h'
    unfold a at hx
    simpa only [liftSection,ite_eq_left hx] using h'
  have hz : G.atlas.cut j x = 0 :=
    Classical.byContradiction fun e => hx (G.atlas.subordinate j (subset_tsupport _ e))
  unfold a at hx
  simp only [liftSection,ite_eq_right hx,piece,hz,RCLike.ofReal_zero,zero_smul]
  exact tendsto_const_nhds

def SmoothSeparated (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E) :=
  ∀ z : Field E, E.SectionOn univ z →
  ∀ (φ : ℝ → ℝ) (C : ℝ≥0), LipschitzWith C φ →
    Solves G I α A (fun t => (φ t : K) • z)

lemma solve_piece (ht : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (H : SmoothSeparated G (Icc 0 T) α A) {z : Field E}
    (hf : (fun _ => z) ∈ Holder G.atlas (Icc 0 T) 0 α) (j : Fin G.atlas.count)
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) :
    Solves G (Icc 0 T) α A (fun t => (φ t : K) • piece G z j) := by
  obtain ⟨D,B,g,hc,hd,hb,hg,hl⟩ := approx_chart hf ht j
  let a := G.atlas.center j
  let w (n : ℕ) : Field E := liftSection a (fun i => g i n)
  obtain ⟨R,hR,hb'⟩ := uniform_finite fun k : Fin G.atlas.count × Fin E.rank =>
    lift_bound G k.1 a k.2 ha.1 ha.2.1 hb hc hd
  obtain ⟨S,hs⟩ := time_factor M K hφ ht ha.1 ha.2.1
  have hs' := hs.pos
  apply solve_limit ht ha (g:=fun n t => (φ t : K) • w n)
    (show 0 ≤ 2*S*R by positivity)
  · intro n u i
    obtain ⟨r,hr,he⟩ := hb' (u,i)
    have hv : HB M (Continuation.chartDomain G u) univ α R (entry G (fun _ => w n) u i) :=
      (he (fun i => g i n) (fun i => (hg i n).2.1) (fun i => (hg i n).2.2)).mono hr
    have h1 : HB M (Continuation.chartDomain G u) (Icc 0 T) α R (entry G (fun _ => w n) u i) :=
      ⟨hv.pos,fun p hp => hv.size p ⟨hp.1,trivial⟩,fun p hp q hq =>
        hv.diff p ⟨hp.1,trivial⟩ q ⟨hq.1,trivial⟩⟩
    apply (hb_mul (hs.restrict_eq (subset_univ (Continuation.chartDomain G u))
      (v:=fun p => (φ p.2 : K)) (fun _ _ => rfl)) h1).restrict_eq (Subset.refl _)
    intro p _
    simp only [entry,component,Pi.smul_apply,map_smul,smul_eq_mul]
    ring
  · intro n
    exact H (w n) (lift_smooth hc hd (fun i => (hg i n).1) (fun i => (hg i n).2.2)) _ _ hφ
  intro t _ x b
  simp only [Pi.smul_apply,map_smul]
  exact (piece_limit G z j hl x b).const_smul (φ t : K)

theorem separated_of_smooth (ht : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (H : SmoothSeparated G (Icc 0 T) α A) : Separated G (Icc 0 T) α A := by
  intro z hf φ C hφ
  let v (j : Fin G.atlas.count) : Path E := fun t => (φ t : K) • piece G z j
  have he : (fun t => (φ t : K) • z) = ∑ j, v j := by
    funext t x
    simp only [v,piece,Finset.sum_apply,Pi.smul_apply,← Finset.smul_sum,← Finset.sum_smul,
      ← RCLike.ofReal_sum,G.atlas.unity x trivial,RCLike.ofReal_one,one_smul]
  rw [he]
  have hz : Solves G (Icc 0 T) α A 0 := by
    have h := H 0 (by intro a i; simp only [Pi.zero_apply,map_zero]; exact contMDiffOn_const)
      φ C hφ
    change Solves G (Icc 0 T) α A (fun _ => 0)
    simpa using h
  suffices ∀ S : Finset (Fin G.atlas.count), Solves G (Icc 0 T) α A (∑ j ∈ S, v j) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    have h : Solves G (Icc 0 T) α A (v j) := solve_piece ht ha H hf j hφ
    simpa using h.sub ht ha (hz.sub ht ha ih)

/-- It suffices to solve one system on smooth spatial sections times scalar
Lipschitz functions. Both limiting arguments retain the original exponent. -/
theorem result_of_smooth_separated
    (model : ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V},
      0 < N.dim → 0 < F.rank →
      ∀ (G : Background F) (α T : ℝ), 0 < α → α < 1 → 0 < T →
      ∃ (A : LinearData F) (l L : ℝ), LinearSystem G (Icc 0 T) α l L A ∧
        SmoothSeparated G (Icc 0 T) α A) : result := by
  apply result_of_approximation
  intro N V inst F hn hr G α T ha ha' ht
  obtain ⟨A,l,L,hA,h⟩ := model hn hr G α T ha ha' ht
  exact ⟨A,l,L,hA,approximable_of_separated ht hA (separated_of_smooth ht hA h)⟩

end Smoothing

namespace Modes
open Charts hiding zero_mul
open Continuation Sampling Smoothing C06_04.ODE Metric
open scoped NNReal

variable {u d : ℝ → K} {B : ℝ}

lemma curve_bound (ht : 0 < T) (ha : 0 < α)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (d t) (Icc 0 T) t)
    (hv : TimeHB M (Icc 0 T) α H u) (hd : TimeHB M (Icc 0 T) α B d) :
    controlled (M:=M) univ (Icc 0 T) 2 α (dataCost M * max H B) (fun p => u p.2) := by
  have hi := uniqueDiffOn_Icc ht
  have hc : ContDiffOn ℝ 1 u (Icc 0 T) := by
    rw [contDiffOn_one_iff_derivWithin hi]
    exact ⟨fun t ht => (hu t ht).differentiableWithinAt,
      (time_cont hd ha).congr fun t ht => (hu t ht).derivWithin (hi t ht)⟩
  have h0 : 0 ≤ max H B := hv.pos.trans (le_max_left _ _)
  have hz : HB M univ (Icc 0 T) α (max H B) (fun _ => (0:K)) := by
    refine ⟨h0,by intro p _; simpa using h0,?_⟩
    intro p hp q hq
    rw [sub_zero,norm_zero]
    exact mul_nonneg h0 (Real.rpow_nonneg (distance_nonneg _ _) _)
  have he (i : Ix M) (g : ℝ → K) : Charts.dx M i (fun p => g p.2) = fun _ => 0 := by
    funext p
    simp [Charts.dx,fderiv_fun_const]
  have hdata : Charts.Data M univ (Icc 0 T) α (max H B) (fun p => u p.2) := by
    refine ⟨fun t _ => (show ContDiffOn ℝ 2 (fun _ => u t) univ from contDiffOn_const),
      fun _ _ => hc,hv.mono (le_max_left _ _),?_,?_,?_,?_⟩
    · intro i; rw [he]; exact hz
    · intro i j; rw [he,he i (fun _ => (0:K))]; exact hz
    · apply (hd.mono (le_max_right H B)).restrict_eq (Subset.refl _)
      exact fun p hp => (hu p.2 hp.2).derivWithin (hi _ hp.2)
    intro i x hx s hs t ht
    simp only [he i u,sub_zero,norm_zero]
    positivity
  exact hdata.control isOpen_univ hi ha

lemma product_holder (G : Background E) (ht : 0 < T) (ha : 0 < α) (ha' : α < 1)
    {z : Field E} (hz : E.SectionOn univ z)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (d t) (Icc 0 T) t)
    (hv : TimeHB M (Icc 0 T) α H u) (hd : TimeHB M (Icc 0 T) α B d) :
    (fun t => u t • z) ∈ Holder G.atlas (Icc 0 T) 2 α := by
  let v : Path E := fun t => u t • z
  let R := dataCost M * max H B
  have hr : 0 ≤ R := mul_nonneg (by unfold dataCost; positivity) (hv.pos.trans (le_max_left _ _))
  have aux (j i) (x : X M) (r : ℝ) (hr' : 0 < r)
      (hs : closedBall x r ⊆ Continuation.chartDomain G j) :
      ∃ C : ℝ, 0 < C ∧ ∀ y ρ, 0 < ρ → ball y ρ ⊆ ball x r →
        controlled (M:=M) (ball y ρ) (Icc 0 T) 2 α (C*R) (entry G v j i) := by
    let a := G.atlas.center j
    have he := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
      (fun y (hx : y ∈ closedBall x r) => (domain_target (hs hx)).1)
    have hw : ContDiffOn ℝ ∞ (component G.atlas z j i) (closedBall x r) :=
      ((RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn
        ((G.atlas.smooth j).comp he (mapsTo_univ _ _)).contDiffOn).mul
        (((hz a i).comp he (fun _ hx => ⟨trivial,(domain_target (hs hx)).2.2⟩)).contDiffOn)
    obtain ⟨C,hC,h⟩ := pullback M K α T ha ha' ht 1 univ isOpen_univ x r hr' id
      (fun _ => component G.atlas z j i) (mapsTo_univ _ _) contDiffOn_id (fun _ => hw)
    refine ⟨C,hC,fun y ρ hp hsub => h y ρ hp hsub 0 T ht (by simp) R hr
      (fun _ p => u p.2) (fun _ => curve_bound ht ha hu hv hd) _ ?_⟩
    intro p _
    simp [entry,v,component,mul_comm,mul_left_comm]
  refine ⟨G.closed,ha,ha',?_,?_⟩
  · apply ENNReal.sum_lt_top.mpr
    intro j _
    apply ENNReal.sum_lt_top.mpr
    intro i _
    obtain ⟨n,_,x,r,hp,hs,δ,hδ,hcov⟩ := finite_balls (M:=M) (core_compact G j)
      (fun _ : Unit => Continuation.chartDomain G j) (fun _ => domain_open G.closed _) (by
        rintro _ ⟨x,hx,rfl⟩
        exact mem_iUnion.mpr ⟨(),x,⟨G.atlas.subordinate j hx,trivial⟩,rfl⟩)
    obtain ⟨C,hC,h⟩ := uniform_finite fun k => aux j i (x k) (r k) (hp k) (hs k)
    refine (glue_component G j i v hδ ha (mul_nonneg hC.le hr) ?_).trans_lt ENNReal.ofReal_lt_top
    intro y hy
    obtain ⟨k,hk⟩ := hcov y hy
    obtain ⟨c,hc,h'⟩ := h k
    exact (increase (h' y δ hδ hk) hc hr).2
  intro j i
  apply regular_local (domain_open G.closed _)
  intro x hx
  obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((domain_open G.closed _).mem_nhds hx)
  obtain ⟨_,_,h⟩ := aux j i x r hr' hs
  exact ⟨r,hr',(h x r hr' (Subset.refl _)).1⟩

/-- A spatial mode for a time-independent reference operator, stated on
its entire scalar line so the coefficient ODE applies directly. -/
def Mode (G : Background E) (I : Set ℝ) (A : LinearData E) (z : Field E) :=
  E.SectionOn univ z ∧ ∃ μ : K, ∀ t ∈ I, ∀ c : K,
    linearOperator G A (fun _ => c • z) t = (μ*c) • z

lemma solve_mode (ht : 0 < T) (ha : 0 < α) (ha' : α < 1)
    {z : Field E} (hz : Mode G (Icc 0 T) A z)
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) :
    Solves G (Icc 0 T) α A (fun t => (φ t : K) • z) := by
  obtain ⟨hs,μ,hμ⟩ := hz
  obtain ⟨S,hS⟩ := time_factor M K hφ ht ha ha'
  let F := fun t x => μ*x + (φ t : K)
  have hl (t : ℝ) (_ : t ∈ Icc 0 T) : LipschitzWith ‖μ‖₊ (F t) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    simp only [F,add_sub_add_right_eq_sub,← mul_sub,norm_mul,coe_nnnorm]
    exact le_rfl
  have hc (x : K) : ContinuousOn (fun t => F t x) (Icc 0 T) :=
    continuousOn_const.add (time_cont hS ha)
  obtain ⟨u,hu,du⟩ := global_solution ht F _ hl hc 0
  have hd : ContinuousOn (fun t => F t (u t)) (Icc 0 T) :=
    (continuousOn_const.mul (show ContinuousOn u _ from fun t h => (du t h).continuousWithinAt)).add
      (time_cont hS ha)
  obtain ⟨R,hR⟩ := time_bound M ht ha ha' du hd
  have hm : TimeHB M (Icc 0 T) α ‖μ‖ (fun _ => μ) := by
    refine ⟨norm_nonneg _,fun _ _ => le_rfl,?_⟩
    intro p _ q _
    rw [sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (distance_nonneg _ _) _)
  refine ⟨fun t => u t • z,product_holder G ht ha ha' hs du hR (hb_add (hb_mul hm hR) hS),
    by simp [hu],?_⟩
  intro t h
  have e : timeDerivative (Icc 0 T) (fun t => u t • z) t = F t (u t) • z := by
    funext x
    simp only [timeDerivative,Pi.smul_apply,map_smul]
    rw [((du t h).smul_const (E.coord x x (z x))).derivWithin (uniqueDiffOn_Icc ht _ h),
      map_smul,LinearEquiv.symm_apply_apply]
  rw [e,show linearOperator G A (fun t => u t • z) t = (μ*u t) • z from hμ t h (u t)]
  simp [F,add_smul]

def SpectralApproximation (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E) :=
  ∀ z : Field E, E.SectionOn univ z →
    ∃ (m : ℕ → ℕ) (w : ∀ n, Fin (m n) → Field E) (B : ℝ), 0 ≤ B ∧
      (∀ n i, Mode G I A (w n i)) ∧
      (∀ n, ForcingBound G I α B (fun _ => ∑ i, w n i)) ∧
      ∀ x a : M, Tendsto (fun n => E.coord a x ((∑ i, w n i) x)) atTop (𝓝 (E.coord a x (z x)))

lemma smooth_separated_of_modes (ht : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hm : SpectralApproximation G (Icc 0 T) α A) : SmoothSeparated G (Icc 0 T) α A := by
  intro z hz φ C hφ
  obtain ⟨m,w,B,hB,hw,hb,hl⟩ := hm z hz
  obtain ⟨R,hr⟩ := time_factor M K hφ ht ha.1 ha.2.1
  have hR := hr.pos
  apply solve_limit ht ha (g:=fun n t => (φ t : K) • ∑ i, w n i) (show 0 ≤ 2*R*B by positivity)
  · intro n j i
    apply (hb_mul (hr.restrict_eq (subset_univ (Continuation.chartDomain G j))
      (v:=fun p => (φ p.2 : K)) (fun _ _ => rfl)) (hb n j i)).restrict_eq (Subset.refl _)
    intro p _
    simp only [entry,component,Pi.smul_apply,map_smul,smul_eq_mul]
    ring
  · intro n
    have zero : Solves G (Icc 0 T) α A 0 := by
      refine ⟨0,(zero_holder G _ _ ha.1 ha.2.1).1,rfl,?_⟩
      intro t _
      funext x
      simp [timeDerivative,operator_zero]
    suffices ∀ S : Finset (Fin (m n)), Solves G (Icc 0 T) α A
        (fun t => (φ t : K) • ∑ i ∈ S, w n i) from this _
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,smul_zero]
      exact zero
    | @insert i S hi ih =>
      have h := solve_mode ht ha.1 ha.2.1 (hw n i) hφ
      simp only [Finset.sum_insert hi,smul_add]
      have e := h.sub ht ha (zero.sub ht ha ih)
      rw [zero_sub,sub_neg_eq_add] at e
      exact e
  intro t _ x a
  simp only [Pi.smul_apply,map_smul]
  exact (hl x a).const_smul (φ t : K)

theorem result_of_modes
    (model : ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V},
      0 < N.dim → 0 < F.rank →
      ∀ (G : Background F) (α T : ℝ), 0 < α → α < 1 → 0 < T →
      ∃ (A : LinearData F) (l L : ℝ), LinearSystem G (Icc 0 T) α l L A ∧
        SpectralApproximation G (Icc 0 T) α A) : result := by
  apply result_of_smooth_separated
  intro N V inst F hn hr G α T ha ha' ht
  obtain ⟨A,l,L,hA,h⟩ := model hn hr G α T ha ha' ht
  exact ⟨A,l,L,hA,smooth_separated_of_modes ht hA h⟩

end Modes

namespace ComplexFrames
open Sobolev.Scale
open scoped _root_.Manifold

lemma matrix_unit (E : SmoothBundle M K) (a x : M) :
    matrixAt E a a x = 1 := by
  have he : changeFrame E a a x = LinearMap.id := by
    ext v
    simp [changeFrame]
  rw [matrixAt,he,LinearMap.toMatrix'_id,map_one]

def frame (E : SmoothBundle M K) (a x : M) :
    (Fin E.rank → ℂ) ≃ₗ[ℂ] (Fin E.rank → ℂ) where
  toLinearMap := Matrix.toLin' (matrixAt E a x x)
  invFun := (matrixAt E x a x).mulVec
  left_inv v := by
    change (matrixAt E x a x).mulVec ((matrixAt E a x x).mulVec v) = v
    rw [Matrix.mulVec_mulVec,matrixAt_mul,matrix_unit,Matrix.one_mulVec]
  right_inv v := by
    change (matrixAt E a x x).mulVec ((matrixAt E x a x).mulVec v) = v
    rw [Matrix.mulVec_mulVec,matrixAt_mul,matrix_unit,Matrix.one_mulVec]

lemma frame_change (E : SmoothBundle M K) (a b x : M) (v : Fin E.rank → ℂ) :
    frame E a x ((frame E b x).symm v) = (matrixAt E a b x).mulVec v := by
  change (matrixAt E a x x).mulVec ((matrixAt E x b x).mulVec v) = _
  rw [Matrix.mulVec_mulVec,matrixAt_mul]

def bundle (E : SmoothBundle M K) : SmoothBundle M ℂ where
  rank := E.rank
  fiber _ := Fin E.rank → ℂ
  patch := E.patch
  opened := E.opened
  covers := E.covers
  coord := frame E
  transition a b v i := by
    have h (j : Fin E.rank) : ScalarOn M (E.patch a ∩ E.patch b)
        (fun x => matrixAt E a b x i j * v j) := by
      have hc : ScalarOn M (E.patch a ∩ E.patch b) (fun x => matrixAt E a b x i j) :=
        smoothComplexify.contMDiff.comp_contMDiffOn (E.transition a b (Pi.single j 1) i)
      exact (show ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) by fun_prop).contMDiff.comp_contMDiffOn
        ((show ContMDiffOn _ _ _ _ _ from hc).prodMk_space (contMDiffOn_const (c:=v j)))
    unfold ScalarOn
    refine (contMDiffOn_finsetSum (t := Finset.univ) (fun j _ => h j)).congr ?_
    intro x _
    rw [frame_change]
    rfl

def partition (G : Background E) : Sobolev.Partition (bundle E) univ :=
  ⟨G.atlas.count,G.atlas.center,G.atlas.cut,G.atlas.smooth,G.atlas.nonneg,
    G.atlas.subordinate,G.atlas.unity⟩

def embed (E : SmoothBundle M K) (z : Field E) : Field (bundle E) :=
  fun x i => complexify (E.coord x x (z x) i)

lemma embed_coord (E : SmoothBundle M K) (z : Field E) (a x : M) :
    (bundle E).coord a x (embed E z x) = fun i => complexify (E.coord a x (z x) i) :=
  matrixAt_apply E a x x (z x)

lemma embed_smooth {I' : Set M} {z : Field E} (hz : E.SectionOn I' z) :
    (bundle E).SectionOn I' (embed E z) := by
  intro a i
  simp only [embed_coord]
  exact smoothComplexify.contMDiff.comp_contMDiffOn (hz a i)

def project (E : SmoothBundle M K) : Field (bundle E) →+ Field E where
  toFun z x := (E.coord x x).symm (fun i => scalarProjection K (z x i))
  map_zero' := by
    funext x
    change (E.coord x x).symm (fun i => scalarProjection K 0) = 0
    simp; rfl
  map_add' u v := by
    funext x
    apply (E.coord x x).injective
    rw [Pi.add_apply,Pi.add_apply,map_add]
    simp only [LinearEquiv.apply_symm_apply]
    funext i
    exact map_add (scalarProjection K) _ _

lemma project_coord (E : SmoothBundle M K) (z : Field (bundle E)) (a x : M) (i : Fin E.rank) :
    E.coord a x (project E z x) i =
      scalarProjection K ((bundle E).coord a x (z x) i) := by
  let L := LinearMap.toMatrix' (changeFrame E a x x)
  have he : E.coord a x (project E z x) =
      L.mulVec (fun j => scalarProjection K (z x j)) := by
    unfold L
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [he]
  change _ = scalarProjection K (((scalarHom K).mapMatrix L).mulVec (z x) i)
  unfold Matrix.mulVec dotProduct
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (project_mul (L i j) (z x j)).symm

lemma project_smooth {U : Set M} {z : Field (bundle E)} (hz : (bundle E).SectionOn U z) :
    E.SectionOn U (project E z) := by
  intro a i
  simp only [project_coord]
  exact (scalarProjection K).contDiff.contMDiff.comp_contMDiffOn (hz a i)

lemma project_embed (E : SmoothBundle M K) (z : Field E) : project E (embed E z) = z := by
  funext x
  apply (E.coord x x).injective
  funext i
  rw [project_coord,embed_coord]
  exact RCLike.re_add_im _

end ComplexFrames

namespace SpatialSpectrum
open Heat Heat.Spectrum Sobolev.Scale Filter Topology Metric
variable {F : SmoothBundle M ℂ}

/-- Uniform chart bounds for the partial sums on any compact ball inside a patch. -/
def BoundedC1 (w : ℕ → F.sections) :=
  ∀ (p : M) (i : Fin F.rank) (D : Set (X M)), IsCompact D → D ⊆ domain F p univ →
    ∃ B : ℝ, 0 < B ∧ ∀ n x, x ∈ D →
      ‖localEntry (w n) p i x‖ ≤ B ∧ ‖fderiv ℝ (localEntry (w n) p i) x‖ ≤ B

lemma approximation_of_lift (D : Heat.Data F) (μ : Heat.Volume D.g)
    (P : Sobolev.Partition F univ) {s : ℝ} (hs : 1 + M.dim/2 < s)
    (Y : Sobolev.Scale.Model μ.d P s) (f : F.sections) (w : ℕ → F.sections)
    (v : ℕ → Y.V) (y : Y.V) (hv : Tendsto v atTop (𝓝 y))
    (hw : ∀ n, Sobolev.Scale.Regular μ.ν (w n).val (Y.e.symm (v n)).val)
    (hd : ∀ n, Sobolev.Scale.Regular μ.ν (f - w n).val (Y.e.symm (y-v n)).val) :
    BoundedC1 w ∧ ∀ x p : M,
      Tendsto (fun n => F.coord p x ((w n).val x)) atTop (𝓝 (F.coord p x (f.val x))) := by
  constructor
  · obtain ⟨B,hB,hb⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_pos_norm_le
    intro p i U hc hu
    obtain ⟨C,hC,hc'⟩ := localBounds D μ P _ Y 0 (by push_cast; linarith) p i U hc hu
    obtain ⟨L,hL,hl⟩ := localBounds D μ P _ Y 1 (by simpa) p i U hc hu
    refine ⟨(C+L)*B,by positivity,?_⟩
    intro n x hx
    have h0 := hc' _ _ (hw n) x hx
    have h1 := hl _ _ (hw n) x hx
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_one] at h1
    exact ⟨h0.trans (mul_le_mul (le_add_of_nonneg_right hL.le) (hb _ (mem_range_self n))
      (norm_nonneg _) (by positivity)),h1.trans (mul_le_mul (le_add_of_nonneg_left hC.le)
      (hb _ (mem_range_self n)) (norm_nonneg _) (by positivity))⟩
  intro x p
  have h : Tendsto (fun n => F.coord x x ((w n).val x)) atTop (𝓝 (F.coord x x (f.val x))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hx : chart x x ∈ domain F x univ :=
      ⟨x,⟨⟨mem_extChartAt_source x,F.covers x⟩,trivial⟩,rfl⟩
    obtain ⟨C,hC,hc⟩ := localBounds D μ P _ Y 0 (by push_cast; linarith)
      x i _ isCompact_singleton (singleton_subset_iff.mpr hx)
    have lim : Tendsto (fun n => C * ‖y-v n‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using (tendsto_const_nhds (x:=y) |>.sub hv).norm.const_mul C
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
    have e := hc _ _ (hd n) _ (mem_singleton _)
    rw [norm_iteratedFDeriv_zero] at e
    unfold localEntry at e
    rw [(chart x).left_inv (mem_extChartAt_source x)] at e
    rw [norm_sub_rev]
    simpa only [Submodule.coe_sub,Pi.sub_apply,map_sub] using e
  let e := ((F.coord x x).symm.trans (F.coord p x)).toContinuousLinearEquiv
  have he (z : F.fiber x) : e (F.coord x x z) = F.coord p x z := by
    change F.coord p x ((F.coord x x).symm (F.coord x x z)) = _
    rw [LinearEquiv.symm_apply_apply]
  simpa only [Function.comp_def,he] using (e.continuous.tendsto _).comp h

/-- Approximate the preimage of a smooth field in L² and lift the partial sums
through a large inverse power. The lift controls both values and first derivatives. -/
theorem finite_expansion (D : Heat.Data F) (μ : Heat.Volume D.g)
    (P : Sobolev.Partition F univ) (f : F.sections) :
    ∃ (ι : Type) (w : ι → F.sections) (s : ℕ → Finset ι),
      (∀ i, ∃ r : ℝ, Heat.L D (w i).val = (r : ℂ) • (w i).val) ∧
      BoundedC1 (fun n => ∑ i ∈ s n, w i) ∧
      ∀ x p : M, Tendsto (fun n => F.coord p x ((∑ i ∈ s n, w i).val x))
        atTop (𝓝 (F.coord p x (f.val x))) := by
  classical
  obtain ⟨V,hv,hi,hc,⟨Q⟩⟩ := Heat.C03_01.existsPresentation D μ
  obtain ⟨W⟩ := exists_resolution Q P
  obtain ⟨a,ha⟩ := exists_shift D
  obtain ⟨R,hR,hsa,hin,hg⟩ := W.inverse a ha
  obtain ⟨ι,hι,b,e,_,he,hpos,_⟩ :=
    diagonalizeInverse a R hR hsa hin hg W.domain (W.lower a ha)
  choose φ hφ using fun i => W.smoothEigen (he i)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 + (M.dim:ℝ)/2)
  obtain ⟨Y⟩ := model_exists (d:=μ.d) D.closed P (2 * (m:ℝ))
  obtain ⟨S,hs⟩ := W.liftBounded (by positivity) Y (R^m) (W.inversePowerMem hg m)
  obtain ⟨y,hy⟩ := Heat.C03_01.inverseRange W hg m f
  let c := fun i => b.repr y i * (((e i+a : ℝ) : ℂ)^m)⁻¹
  let w := fun i => c i • φ i
  obtain ⟨s,ht⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  let u := fun n => ∑ i ∈ s n, b.repr y i • b i
  have hu : Tendsto u atTop (𝓝 y) := (b.hasSum_repr y).comp ht
  have hj (n) : W.j (∑ i ∈ s n, w i) = (R^m) (u n) := by
    unfold u
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show w i = c i • φ i from rfl,map_smul,map_smul,
      (W.regular _ _).mp (hφ i).1.2.2,Resolution.powerOnEigen hg (he i) (hpos i),smul_smul]
  refine ⟨ι,w,s,?_,approximation_of_lift D μ P (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    Y f _ (fun n => S (u n)) (S y) ((S.continuous.tendsto y).comp hu) ?_ ?_⟩
  · intro i
    have hD : W.B.D (φ i) = (e i : ℂ) • φ i := Subtype.ext ((W.B.value _).trans (hφ i).2)
    refine ⟨e i,?_⟩
    rw [← W.B.value,show w i = c i • φ i from rfl,map_smul,hD,smul_comm]
    rfl
  · intro n
    rw [hs,W.regular,hj]
  intro n
  rw [← map_sub,hs,W.regular,map_sub,map_sub,hy,hj]

end SpatialSpectrum

namespace SpatialSpectrum
open ComplexFrames Continuation Modes Sobolev.Scale Metric
open Charts hiding zero_mul
open Heat.Spectrum (localEntry)

/-- A bounded derivative gives the small-distance estimate. At large distances
the two pointwise bounds suffice. The same estimates work in any time slab. -/
lemma projected_local_bound {z : X M} {r B : ℝ} {g : X M → ℂ}
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < B)
    (hg : ∀ x ∈ ball z r, DifferentiableAt ℝ g x)
    (h : ∀ x ∈ ball z r, ‖g x‖ ≤ B ∧ ‖fderiv ℝ g x‖ ≤ B) :
    HB M (ball z r) I α (‖scalarProjection K‖ * (2*B))
      (fun p => scalarProjection K (g p.1)) := by
  let P := scalarProjection K
  refine ⟨by positivity,fun p hp => (P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((h _ hp.1).1.trans (by linarith)) (norm_nonneg _)),?_⟩
  intro p hp q hq
  rw [← map_sub,mul_assoc]
  refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rcases le_total (Systems.distance (M:=M) p q) 1 with hd|hd
  · have e := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le hg
      (fun x hx => (h x hx).2) hq.1 hp.1
    rw [← dist_eq_norm p.1 q.1] at e
    have hpow : Systems.distance (M:=M) p q ≤ Systems.distance (M:=M) p q ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (distance_nonneg (M:=M) p q)
        hd ha.le ha'.le
    exact e.trans (mul_le_mul (show B ≤ 2*B by linarith)
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hpow) dist_nonneg (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add (h _ hp.1).1 (h _ hq.1).1).trans
    ((two_mul B).ge.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd ha.le))))

variable {w : ℕ → (bundle E).sections}

lemma weighted_ball_bound (G : Background E) (I : Set ℝ) (ha : 0 < α) (ha' : α < 1)
    (hw : BoundedC1 w) (j : Fin G.atlas.count) (i : Fin E.rank) {z : X M} {r : ℝ}
    (hs : closedBall z r ⊆ Continuation.chartDomain G j) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, HB M (ball z r) I α C
      (entry G (fun _ => project E (w n).val) j i) := by
  let a := G.atlas.center j
  have hs' : closedBall z r ⊆ domain (bundle E) a univ := hs
  obtain ⟨B,hB,hb⟩ := hw a i _ (isCompact_closedBall _ _) hs'
  let weight := fun x => (G.atlas.cut j ((chart a).symm x) : K)
  have hc : ContDiffOn ℝ ∞ weight (closedBall z r) := by
    have h := (contMDiffOn_extChartAt_symm (I:=M.model) (n:=∞) a).mono
      (fun x (hx : x ∈ closedBall z r) => (domain_target (hs hx)).1)
    exact (RCLike.ofRealCLM (K:=K)).contDiff.comp_contDiffOn
      ((G.atlas.smooth j).comp h (mapsTo_univ _ _)).contDiffOn
  obtain ⟨C,hC,hc'⟩ := Charts.smooth_bound ha ha' hc
  refine ⟨2*C*(‖scalarProjection K‖*(2*B))+1,by positivity,?_⟩
  intro n
  have hd (x) (hx : x ∈ ball z r) : DifferentiableAt ℝ (localEntry (w n) a i) x :=
    (Heat.C03_01.localSmooth G.closed (w n) a i
      (hs' (ball_subset_closedBall hx))).differentiableAt (by simp)
  have hf := projected_local_bound (M:=M) (K:=K) (I:=I) ha ha' hB hd
    (fun x hx => hb n x (ball_subset_closedBall hx))
  apply ((hb_mul (hc' I) hf).mono (le_add_of_nonneg_right zero_le_one)).restrict_eq
    (Subset.refl _)
  intro p _
  simp only [entry,component,project_coord,weight,a,localEntry]

/-- The support of each partition weight has a fixed finite cover, independent
of the partial sum. This makes the weighted bounds uniform in the truncation. -/
lemma weighted_component_bound (G : Background E) (I : Set ℝ) (ha : 0 < α) (ha' : α < 1)
    (hw : BoundedC1 w) (j : Fin G.atlas.count) (i : Fin E.rank) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, HB M (Continuation.chartDomain G j) I α C
      (entry G (fun _ => project E (w n).val) j i) := by
  obtain ⟨m,_,z,r,_,hs,δ,hδ,hcov⟩ := finite_balls (M:=M) (core_compact G j)
    (fun _ : Unit => Continuation.chartDomain G j) (fun _ => domain_open G.closed _)
    (fun x hx => mem_iUnion.mpr ⟨(),Reference.core_sub G j hx⟩)
  obtain ⟨B,hB,hb⟩ := uniform_finite fun k => weighted_ball_bound G I ha ha' hw j i (hs k)
  refine ⟨(1+2/δ^α)*B,by positivity,?_⟩
  intro n
  let v := entry G (fun _ => project E (w n).val) j i
  have hl (x) (hx : x ∈ core G.atlas j) : HB M (ball x δ) I α B v := by
    obtain ⟨k,hk⟩ := hcov x hx
    obtain ⟨_,he,h⟩ := hb k
    exact ((h n).mono he).restrict_eq hk (fun _ _ => rfl)
  have hz (p) (hp : p ∈ Continuation.chartDomain G j ×ˢ I) (hx : p.1 ∉ core G.atlas j) :
      v p = 0 := component_off_core G j hp.1 hx _ i
  have size (p) (hp : p ∈ Continuation.chartDomain G j ×ˢ I) : ‖v p‖ ≤ B := by
    by_cases hx : p.1 ∈ core G.atlas j
    · exact (hl _ hx).size p ⟨mem_ball_self hδ,hp.2⟩
    rw [hz p hp hx,norm_zero]
    exact hB.le
  refine ⟨by positivity,fun p hp => (size p hp).trans
    (le_mul_of_one_le_left hB.le (le_add_of_nonneg_right (by positivity))),?_⟩
  apply glue_diff hδ ha hB.le hz size
  intro p hp he q hq hdist
  exact (hl _ he).diff p ⟨mem_ball_self hδ,hp.2⟩ q ⟨hdist,hq.2⟩

lemma projected_bounds (G : Background E) (I : Set ℝ) (ha : 0 < α) (ha' : α < 1)
    (hw : BoundedC1 w) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ForcingBound G I α B (fun _ => project E (w n).val) := by
  obtain ⟨B,hB,h⟩ := uniform_finite fun k : Fin G.atlas.count × Fin E.rank =>
    weighted_component_bound G I ha ha' hw k.1 k.2
  refine ⟨B,hB,?_⟩
  intro n j i
  obtain ⟨_,he,hc⟩ := h (j,i)
  exact (hc n).mono he

lemma project_real_smul (E : SmoothBundle M K) (r : ℝ) (z : Field (bundle E)) :
    project E ((r : ℂ) • z) = (r : K) • project E z := by
  funext x
  apply (E.coord x x).injective
  funext i
  rw [project_coord]
  simp only [Pi.smul_apply,map_smul,smul_eq_mul,project_coord]
  rw [← scalar_real K r]
  exact project_mul _ _

lemma project_mode {D : E.Connection} {B : Heat.Data (bundle E)}
    (hop : ∀ z : Field E, E.SectionOn univ z → ∀ t ∈ I, ∀ c : K,
      linearOperator G A (fun _ => c • z) t = c • (-Geometry.roughLaplacian G.metric D z))
    (hpr : ∀ w : Field (bundle E), (bundle E).SectionOn univ w →
      project E (Heat.L B w) = Geometry.roughLaplacian G.metric D (project E w))
    (z : (bundle E).sections) {r : ℝ} (he : Heat.L B z.val = (r : ℂ) • z.val) :
    Mode G I A (project E z.val) := by
  have hs : E.SectionOn univ (project E z.val) := project_smooth z.property
  refine ⟨hs,-(r:K),?_⟩
  intro t ht c
  rw [hop _ hs t ht,← hpr _ z.property,he,project_real_smul,smul_neg,smul_smul,
    neg_mul,neg_smul,mul_comm]

lemma project_limit {z : Field E}
    (h : ∀ x a : M, Tendsto (fun n => (bundle E).coord a x ((w n).val x))
      atTop (𝓝 ((bundle E).coord a x (embed E z x)))) (x a : M) :
    Tendsto (fun n => E.coord a x (project E (w n).val x)) atTop (𝓝 (E.coord a x (z x))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have e := ((scalarProjection K).continuous.tendsto _).comp (tendsto_pi_nhds.mp (h x a) i)
  simpa only [Function.comp_def,← project_coord,project_embed] using e

lemma reindex_sum {ι : Type} (s : Finset ι) (f : ι → Field E) :
    (∑ i, f ((Fintype.equivFin s).symm i)) = ∑ i ∈ s, f i := by
  exact ((Fintype.equivFin s).symm.sum_comp (fun i : s => f i)).trans (Finset.sum_attach s f)

/-- A heat eigenfield of eigenvalue r projects to a mode of eigenvalue -r.
The pointwise limit and the uniform weighted bounds survive this projection. -/
theorem projected_expansion (G : Background E) (I : Set ℝ) (ha : 0 < α) (ha' : α < 1)
    (D : E.Connection) (B : Heat.Data (bundle E)) (μ : Heat.Volume B.g) (A : LinearData E)
    (hop : ∀ z : Field E, E.SectionOn univ z → ∀ t ∈ I, ∀ c : K,
      linearOperator G A (fun _ => c • z) t = c • (-Geometry.roughLaplacian G.metric D z))
    (hpr : ∀ w : Field (bundle E), (bundle E).SectionOn univ w →
      project E (Heat.L B w) = Geometry.roughLaplacian G.metric D (project E w)) :
    SpectralApproximation G I α A := by
  intro z hz
  let f : (bundle E).sections := ⟨embed E z,embed_smooth hz⟩
  obtain ⟨ι,u,s,he,hb,hl⟩ := finite_expansion B μ (ComplexFrames.partition G) f
  let w (n : ℕ) : (bundle E).sections := ∑ i ∈ s n, u i
  let v (n : ℕ) (i : Fin (Fintype.card (s n))) :=
    project E (u ((Fintype.equivFin (s n)).symm i)).val
  have hv (n) : ∑ i, v n i = project E (w n).val := by
    unfold w
    rw [Submodule.coe_sum,map_sum]
    exact reindex_sum (s n) (fun i => project E (u i).val)
  obtain ⟨R,hR,hr⟩ := projected_bounds G I ha ha' (w:=w) hb
  refine ⟨_,v,R,hR.le,?_,?_,?_⟩
  · intro n i
    obtain ⟨r,h⟩ := he ((Fintype.equivFin (s n)).symm i)
    exact project_mode hop hpr _ h
  · intro n
    rw [hv]
    exact hr n
  intro x a
  simp only [hv]
  exact project_limit (w:=w) (z:=z) hl x a

theorem reference_system (hd : 0 < M.dim) (hr : 0 < E.rank)
    (G : Background E) (α T : ℝ) (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ (A : LinearData E) (l L : ℝ), LinearSystem G (Icc 0 T) α l L A ∧
      SpectralApproximation G (Icc 0 T) α A := by
  obtain ⟨D,B,_,hpr⟩ := Reference.complex_heat_exists hd hr G (bundle E) rfl
    (Equiv.refl (Fin E.rank)) (embed E) (project E)
    (fun u a x i => congrFun (embed_coord E u a x) i) (project_coord E)
  obtain ⟨μ⟩ := Reference.volume_exists G.closed hd B.g
  obtain ⟨A,l,L,hA,hop⟩ := Reference.rough_system hd hr G D α T ha ha' ht
  exact ⟨A,l,L,hA,projected_expansion G _ ha ha' D B μ A hop hpr⟩

end SpatialSpectrum

/-- The parabolic Schauder estimate and Cauchy problem, uniformly for the
prescribed coefficient and ellipticity bounds and all slab lengths up to T₀. -/
theorem parabolic_estimate : result := by
  apply Modes.result_of_modes
  intro N V inst F
  exact SpatialSpectrum.reference_system

end IndexGeometry.GEO12.Parabolic.C06_04
