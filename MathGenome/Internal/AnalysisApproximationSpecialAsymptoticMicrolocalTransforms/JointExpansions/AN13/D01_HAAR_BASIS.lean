import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_HAAR_BASIS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.HaarCube
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridDensity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_PROJECTION

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace JointExpansions.AN13.Grid
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
local notation "H" => Lp 𝕜 2 (domainMeasure d)

open private nonempty_box from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts

private lemma grid_mem (q : Cube d) {J : ℕ} : q ∈ fullGrid d J ↔ q.level = J := by
  classical
  constructor
  · intro h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · rintro rfl
    exact Finset.mem_image.mpr ⟨q.index, Finset.mem_univ _, rfl⟩

private lemma separate {q r : Cube d} (h : q.level = r.level) (hne : q ≠ r) :
    Disjoint (box q) (box r) :=
  (gridPartition d r.level).2.2 (grid_mem q |>.mpr h) ((grid_mem r).mpr rfl) hne

private lemma predecessor (q : Cube d) (h : 0 < q.level) :
    ∃ p b, q = child p b := by
  obtain ⟨x,hx⟩ := nonempty_box q
  obtain ⟨p,hp,hxp⟩ := ((gridPartition d (q.level-1)).2.1 x).mp (box_subset_omega q hx)
  obtain ⟨b,hb⟩ := ((childrenPartition p).2.1 x).mp hxp
  refine ⟨p,b,?_⟩
  by_contra hn
  have := (grid_mem p).mp hp
  exact Set.disjoint_left.mp (separate (by change q.level = p.level + 1; omega) hn) hx hb

private lemma root_eq (q : Cube d) (h : q.level = 0) : q = root d := by
  obtain ⟨x,hx⟩ := nonempty_box q
  by_contra hn
  apply Set.disjoint_left.mp (separate (r := root d) h hn) hx
  simpa [box, root, omega] using box_subset_omega q hx

private lemma constant_on (q r : Cube d) (e : Bits d) (h : q.level < r.level) :
    ∃ c, ∀ x ∈ box r, haar q e x = c := by
  obtain ⟨p,b,rfl⟩ := predecessor r (by omega)
  change q.level < p.level + 1 at h
  by_cases he : q.level = p.level
  · by_cases hn : q = p
    · subst p
      exact (haarLocal q e).2.1 b
    exact ⟨0, fun x hx => (haarLocal q e).1 x fun hq =>
      Set.disjoint_left.mp (separate he hn) hq (((childrenPartition p).2.1 x).mpr ⟨b,hx⟩)⟩
  obtain ⟨c,hc⟩ := constant_on q p e (by omega)
  exact ⟨c, fun x hx => hc x (((childrenPartition p).2.1 x).mpr ⟨b,hx⟩)⟩
termination_by r.level
decreasing_by subst_vars; exact Nat.lt_succ_self _

private def wave (𝕜 : Type) [RCLike 𝕜] (q : Cube d) (e : Bits d) :
    Lp 𝕜 2 (domainMeasure d) :=
  (((haarLocal q e).2.2.1.mono_measure (Measure.restrict_le_self (s := omega d))).ofReal).toLp _

private lemma wave_ae (q : Cube d) (e : Bits d) :
    ⇑(wave 𝕜 q e) =ᵐ[domainMeasure d] fun x => (haar q e x : 𝕜) :=
  MemLp.coeFn_toLp _

private lemma gram (q r : Cube d) (e f : Bits d) :
    ⟪wave 𝕜 q e, wave 𝕜 r f⟫_𝕜 = ((∫ x, haar q e x * haar r f x) : ℝ) := by
  rw [L2.inner_def, ← integral_ofReal, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := omega d) (f := fun x => ((haar q e x * haar r f x : ℝ) : 𝕜)) (by
      intro x hx
      simp [(haarLocal q e).1 x (fun h => hx (box_subset_omega q h))])]
  apply integral_congr_ae
  filter_upwards [wave_ae (𝕜 := 𝕜) q e, wave_ae (𝕜 := 𝕜) r f] with x hx hy
  simp [hx,hy,RCLike.inner_apply,mul_comm]

private lemma cross (q r : Cube d) (e f : Bits d) (hne : q ≠ r)
    (h : q.level ≤ r.level) (hf : f ≠ 0) :
    ⟪wave 𝕜 q e, wave 𝕜 r f⟫_𝕜 = 0 := by
  obtain ⟨c,hc⟩ : ∃ c, ∀ x ∈ box r, haar q e x = c := by
    rcases h.eq_or_lt with he|hl
    · exact ⟨0, fun x hx => (haarLocal q e).1 x fun hq =>
        Set.disjoint_left.mp (separate he hne) hq hx⟩
    exact constant_on q r e hl
  have eq : (fun x => haar q e x * haar r f x) = fun x => c * haar r f x := by
    funext x
    by_cases hx : x ∈ box r
    · rw [hc x hx]
    simp [(haarLocal r f).1 x hx]
  rw [gram,eq,integral_const_mul,(haarLocal r f).2.2.2 hf,mul_zero,RCLike.ofReal_zero]

private def dict (𝕜 : Type) [RCLike 𝕜] : HaarIndex d → Lp 𝕜 2 (domainMeasure d)
  | none => wave 𝕜 (root d) 0
  | some (q,e) => wave 𝕜 q e.val

private lemma orth (d : ℕ) (𝕜 : Type) [RCLike 𝕜] :
    Orthonormal 𝕜 (dict (d := d) 𝕜) := by
  classical
  have aux (q : Cube d) (e : {e : Bits d // e ≠ 0}) :
      ⟪wave 𝕜 (root d) 0, wave 𝕜 q e.val⟫_𝕜 = 0 := by
    by_cases h : root d = q
    · subst q
      simp [gram, haarGram, Ne.symm e.property]
    exact cross _ _ _ _ h (Nat.zero_le _) e.property
  rw [orthonormal_iff_ite]
  rintro (_|⟨q,e⟩) (_|⟨r,f⟩)
  · simp only [dict,gram]; simp [haarGram]
  · simpa [dict] using aux r f
  · simp only [dict, reduceCtorEq, ite_false]
    rw [inner_eq_zero_symm]
    exact aux q e
  · by_cases h : q = r
    · subst r
      by_cases he : e = f
      · subst f
        simp only [dict,gram]; simp [haarGram]
      simp [dict,gram,haarGram,he,mt Subtype.ext he]
    simp only [dict, Option.some.injEq, Prod.mk.injEq, h, false_and, ite_false]
    rcases le_total q.level r.level with hl|hl
    · exact cross _ _ _ _ h hl f.property
    rw [inner_eq_zero_symm]
    exact cross _ _ _ _ (Ne.symm h) hl e.property

private lemma sum_ae {ι : Type} (s : Finset ι) (a : ι → 𝕜) (v : ι → H)
    (g : ι → Point d → 𝕜) (hg : ∀ i, ⇑(v i) =ᵐ[domainMeasure d] g i) :
    ⇑(∑ i ∈ s, a i • v i) =ᵐ[domainMeasure d] fun x => ∑ i ∈ s, a i * g i x := by
  have h (i : ι) : ⇑(a i • v i) =ᵐ[domainMeasure d] fun x => a i * g i x := by
    filter_upwards [Lp.coeFn_smul (a i) (v i), hg i] with x hx he
    simp [hx,he]
  filter_upwards [Lp.coeFn_finsetSum s (fun i => a i • v i),
    (ae_ball_iff s.countable_toSet).mpr (fun i _ => h i)] with x hx he
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => he i hi

private lemma box_fin (q : Cube d) : domainMeasure d (box q) ≠ ⊤ := by
  rw [domainMeasure,Measure.restrict_apply (boxGeometry q).1,
    Set.inter_eq_self_of_subset_left (box_subset_omega q), (boxGeometry q).2.1]
  exact ENNReal.ofReal_ne_top

private def ind (𝕜 : Type) [RCLike 𝕜] (q : Cube d) : Lp 𝕜 2 (domainMeasure d) :=
  indicatorConstLp 2 (boxGeometry q).1 (box_fin q) 1

private lemma ind_ae (q : Cube d) :
    ⇑(ind 𝕜 q) =ᵐ[domainMeasure d] (box q).indicator (fun _ => (1 : 𝕜)) :=
  indicatorConstLp_coeFn

private lemma wave_zero (q : Cube d) :
    wave 𝕜 q 0 = (↑(Real.sqrt (2 ^ (q.level * d))) : 𝕜) • ind 𝕜 q := by
  apply Lp.ext
  filter_upwards [wave_ae (𝕜 := 𝕜) q 0, Lp.coeFn_smul
    (↑(Real.sqrt (2 ^ (q.level * d))) : 𝕜) (ind 𝕜 q), ind_ae (𝕜 := 𝕜) q] with x hx hy hz
  rw [hy,Pi.smul_apply]
  by_cases h : x ∈ box q <;> simp [hx,hz,haarParent,h]

private lemma ind_mem (V : Submodule 𝕜 H) (J : ℕ)
    (hv : ∀ i, haarBefore J i → dict 𝕜 i ∈ V) (q : Cube d) (hq : q.level ≤ J) :
    ind 𝕜 q ∈ V := by
  by_cases h : q.level = 0
  · rw [root_eq q h]
    have ht : wave 𝕜 (root d) 0 ∈ V := hv none trivial
    simpa [wave_zero,root] using ht
  obtain ⟨p,b,rfl⟩ := predecessor q (by omega)
  change p.level + 1 ≤ J at hq
  have hp := ind_mem V J hv p (by omega)
  have hw (e : Bits d) : wave 𝕜 p e ∈ V := by
    by_cases he : e = 0
    · rw [he,wave_zero]
      exact V.smul_mem _ hp
    exact hv (some (p,⟨e,he⟩)) hq
  obtain ⟨a,ha⟩ := haarExpansion p ((box (child p b)).indicator (fun _ => (1 : ℝ)))
    (fun x hx => Set.indicator_of_notMem (fun hx' =>
      hx (((childrenPartition p).2.1 x).mpr ⟨b,hx'⟩)) _) (by
      intro c
      by_cases hc : c = b
      · subst c
        exact ⟨1,fun x hx => Set.indicator_of_mem hx _⟩
      exact ⟨0, fun x hx => Set.indicator_of_notMem
        (Set.disjoint_left.mp ((childrenPartition p).2.2 hc) hx) _⟩)
  have eq : ind 𝕜 (child p b) = ∑ e, (a e : 𝕜) • wave 𝕜 p e := by
    apply Lp.ext
    filter_upwards [ind_ae (𝕜 := 𝕜) (child p b), sum_ae Finset.univ
      (fun e => (a e : 𝕜)) (wave 𝕜 p) _ (wave_ae p)] with x hx hy
    rw [hx, hy]
    have he := congrArg (RCLike.ofReal (K := 𝕜)) (ha x)
    by_cases hm : x ∈ box (child p b) <;>
      simpa [hm, RCLike.ofReal_sum, mul_comm] using he
  rw [eq]
  exact V.sum_mem fun e _ => V.smul_mem _ (hw e)
termination_by q.level
decreasing_by subst_vars; exact Nat.lt_succ_self _

private lemma in_omega (d : ℕ) : ∀ᵐ x ∂domainMeasure d, x ∈ omega d := by
  have hr : box (root d) = omega d := by ext; simp [box, root, omega]
  exact ae_restrict_mem (hr ▸ (boxGeometry (root d)).1)

private lemma dict_ae (i : HaarIndex d) :
    ⇑(dict 𝕜 i) =ᵐ[domainMeasure d] haarValue 𝕜 i := by
  rcases i with _|⟨q,e⟩
  · filter_upwards [in_omega d, wave_ae (𝕜 := 𝕜) (root d) 0] with x hx he
    have hr : x ∈ box (root d) := by simpa [box,root,omega] using hx
    simp only [dict,haarValue,he,haarParent,Set.indicator_of_mem hr]
    simp [root]
  exact wave_ae _ _

private lemma complete_dict (d : ℕ) (𝕜 : Type) [RCLike 𝕜] :
    ⊤ ≤ (Submodule.span 𝕜 (Set.range (dict (d := d) 𝕜))).topologicalClosure := by
  classical
  let V := Submodule.span 𝕜 (Set.range (dict (d := d) 𝕜))
  have hs : (⋃ J, levelSteps d J 𝕜) ⊆ (V : Set (Lp 𝕜 2 (domainMeasure d))) := by
    intro f hf
    obtain ⟨J,c,hc⟩ := Set.mem_iUnion.mp hf
    have he : f = ∑ q ∈ fullGrid d J, c q • ind 𝕜 q := by
      apply Lp.ext
      filter_upwards [hc,in_omega d,sum_ae (fullGrid d J) c (ind 𝕜) _ ind_ae] with x hx ho he
      obtain ⟨q,hq,h⟩ := ((gridPartition d J).2.1 x).mp ho
      rw [he,Finset.sum_eq_single_of_mem q hq,hx q hq h,Set.indicator_of_mem h,mul_one]
      intro r hr hn
      rw [Set.indicator_of_notMem (fun hxr =>
        Set.disjoint_left.mp ((gridPartition d J).2.2 hr hq hn) hxr h),mul_zero]
    rw [he]
    exact V.sum_mem fun q hq => V.smul_mem _
      (ind_mem V J (fun i _ => Submodule.subset_span ⟨i,rfl⟩) q ((grid_mem q).mp hq).le)
  exact fun f _ => closure_mono hs (gridDensity d 𝕜 f)

private lemma cutoff (d J : ℕ) : ∃ s : Finset (HaarIndex d),
    ∀ i, i ∈ s ↔ haarBefore J i := by
  classical
  let t := (Finset.range J).biUnion (fullGrid d)
  let u := t ×ˢ (Finset.univ : Finset {e : Bits d // e ≠ 0})
  refine ⟨insert none (u.image some), ?_⟩
  rintro (_|⟨q,e⟩)
  · simp [haarBefore]
  simp [u,t,haarBefore,grid_mem]

private lemma test_cell (q : Cube d) (f : H) :
    ⟪ind 𝕜 q, f⟫_𝕜 = ∫ x in box q, f x := by
  have hm : (domainMeasure d).restrict (box q) = volume.restrict (box q) :=
    Measure.restrict_restrict_of_subset (box_subset_omega q)
  rw [ind,L2.inner_indicatorConstLp_one,hm]

private lemma average_projection (J : ℕ) (s : Finset (HaarIndex d))
    (hs : ∀ i, i ∈ s ↔ haarBefore J i) (f : H) :
    ⇑(∑ i ∈ s, ⟪dict 𝕜 i, f⟫_𝕜 • dict 𝕜 i) =ᵐ[domainMeasure d] gridAverage J f := by
  classical
  let a := fun i => ⟪dict 𝕜 i, f⟫_𝕜
  let p := ∑ i ∈ s, a i • dict 𝕜 i
  let g := fun x => ∑ i ∈ s, a i * haarValue 𝕜 i x
  have hp : ⇑p =ᵐ[domainMeasure d] g := sum_ae s a (dict 𝕜) _ dict_ae
  filter_upwards [hp,in_omega d] with x hx ho
  obtain ⟨q,hq,h⟩ := ((gridPartition d J).2.1 x).mp ho
  have hl := (grid_mem q).mp hq
  have hker : ind 𝕜 q ∈ LinearMap.ker (innerSL 𝕜 (f-p)).toLinearMap := by
    apply ind_mem _ J _ q hl.le
    intro i hi
    change ⟪f-p,dict 𝕜 i⟫_𝕜 = 0
    rw [inner_eq_zero_symm,inner_sub_right]
    exact sub_eq_zero.mpr ((orth d 𝕜).inner_right_sum a ((hs i).mpr hi)).symm
  change ⟪f-p,ind 𝕜 q⟫_𝕜 = 0 at hker
  rw [inner_eq_zero_symm,inner_sub_right,sub_eq_zero,test_cell,test_cell] at hker
  have hc : ⇑p =ᵐ[volume.restrict (box q)] fun _ => g x := by
    have ht : volume.restrict (box q) ≤ domainMeasure d :=
      Measure.restrict_mono (box_subset_omega q) le_rfl
    filter_upwards [hp.filter_mono (ae_mono ht),ae_restrict_mem (boxGeometry q).1] with y hy hym
    rw [hy]
    apply Finset.sum_congr rfl
    rintro (_|⟨r,e⟩) hi
    · rfl
    have hr : r.level < J := (hs _).mp hi
    obtain ⟨c,hc⟩ := constant_on r q e.val (hl.symm ▸ hr)
    simp [haarValue,hc y hym,hc x h]
  change p x = cellAverages (fullGrid d J) f x
  rw [hx, cellAverages,Finset.sum_eq_single_of_mem q hq,Set.indicator_of_mem h,
    cubeAverage,hker,integral_congr_ae hc,setIntegral_const]
  · have hn : volume.real (box q) ≠ 0 := by
      rw [measureReal_def,(boxGeometry q).2.1,ENNReal.toReal_ofReal (by positivity)]
      positivity
    rw [inv_smul_smul₀ hn]
  intro r hr hn
  exact Set.indicator_of_notMem
    (fun hxr => Set.disjoint_left.mp ((gridPartition d J).2.2 hr hq hn) hxr h) _

private lemma tail_identity (B : HilbertBasis (HaarIndex d) 𝕜 H)
    (J : ℕ) (s : Finset (HaarIndex d)) (hs : ∀ i, i ∈ s ↔ haarBefore J i) (f : H) :
    ‖f - ∑ i ∈ s, ⟪B i, f⟫_𝕜 • B i‖ = Real.sqrt
      (∑' i : {i : HaarIndex d // ¬ haarBefore J i}, ‖⟪B i.val, f⟫_𝕜‖ ^ 2) := by
  have ht : ‖f‖ ^ 2 = ∑' i, ‖⟪B i, f⟫_𝕜‖ ^ 2 := by
    simpa [HilbertBasis.repr_apply_apply] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (B.repr f)
  have he : {i : HaarIndex d | ¬ haarBefore J i} = (s : Set (HaarIndex d))ᶜ := by
    ext i
    simp [hs]
  have hf := (finiteProjection 𝕜 H B B.orthonormal s f).2.2
  rw [ht, ← (B.orthonormal.inner_products_summable f).sum_add_tsum_compl (s := s),
    add_sub_cancel_left] at hf
  change _ = Real.sqrt (∑' i : ↥{i : HaarIndex d | ¬ haarBefore J i}, ‖⟪B i.val, f⟫_𝕜‖ ^ 2)
  rw [he,← hf,Real.sqrt_sq (norm_nonneg _)]

theorem haarBasis : Expected.haarBasis := by
  intro d 𝕜 _
  let B := HilbertBasis.mk (orth d 𝕜) (complete_dict d 𝕜)
  have hb : ⇑B = dict 𝕜 := HilbertBasis.coe_mk _ _
  refine ⟨B, ?_, ?_⟩
  · rw [hb]
    exact dict_ae
  intro J
  obtain ⟨s,hs⟩ := cutoff d J
  refine ⟨s,hs,fun f => ⟨?_,tail_identity B J s hs f⟩⟩
  rw [hb]
  exact average_projection J s hs f

end JointExpansions.AN13.Grid
