import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FormCalculus
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Boundary
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RealStokes
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open MeasureTheory Set
namespace FourVolumes.AN05.RealStokes
variable {n : ℕ} {G : Set (Cn n)} {A : BoundaryAtlas n}

theorem derivativeExtension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cn n → E} (hf : C1UpToClosure G f) (v : Cn n) :
    ∃ g : Cn n → E, ContinuousOn g (closure G) ∧ EqOn g (fun x => fderiv ℝ f x v) G := by
  obtain ⟨B,hB,e⟩ := hf.2.2 1 (by simp)
  let L := continuousMultilinearCurryFin1 ℝ (Cn n) E
  refine ⟨fun x => L (B x) v, (L.continuous.comp_continuousOn hB).clm_apply
    continuousOn_const, ?_⟩
  intro x hx
  simp only [e hx, L, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rfl

theorem divergenceIntegrable (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {X : Cn n → Cn n} (hX : C1UpToClosure G X) :
    IntegrableOn (fun z => ∑ j : Fin n,
      ((fderiv ℝ X z (Pi.single j 1) j).re +
       (fderiv ℝ X z (Pi.single j Complex.I) j).im)) G (lebesgueVolume n) := by
  unfold lebesgueVolume IntegrableOn
  apply integrable_finsetSum
  intro j _
  obtain ⟨a,ha,ea⟩ := derivativeExtension hX (Pi.single j 1)
  obtain ⟨b,hb',eb⟩ := derivativeExtension hX (Pi.single j Complex.I)
  have hc := (Complex.continuous_re.comp_continuousOn
    ((continuous_apply j).comp_continuousOn ha)).add
    (Complex.continuous_im.comp_continuousOn ((continuous_apply j).comp_continuousOn hb'))
  refine ((hc.integrableOn_compact hb.isCompact_closure).mono_set subset_closure).congr_fun
    ?_ ho.measurableSet
  intro x hx
  simp only [Pi.add_apply, Function.comp_apply, ea hx, eb hx]

theorem partialIntegrable (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {f : Cn n → ℂ} (hf : C1UpToClosure G f) (v : Cn n) :
    IntegrableOn (fun x => lineDeriv ℝ f x v) G := by
  obtain ⟨a,ha,ea⟩ := derivativeExtension hf v
  refine ((ha.integrableOn_compact hb.isCompact_closure).mono_set subset_closure).congr_fun
    ?_ ho.measurableSet
  intro x hx
  exact (ea hx).trans ((hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt
    (ho.mem_nhds hx)).lineDeriv_eq_fderiv.symm

theorem formDerivativeIntegrable {α : FunctionForm n}
    (θ : Fin n → CoordForm n ℂ) (D : Fin n → (Cn n → ℂ) → Cn n → ℂ)
    (hD : ∀ j I J, IntegrableOn (D j (α I J)) G) (I J : Finset (Fin n)) :
    IntegrableOn (formDerivative θ D α I J) G := by
  simp only [formDerivative, leftWedge, wedgeWith, Finset.sum_apply,
    IntegrableOn]
  apply integrable_finsetSum'
  intro j _
  apply integrable_finsetSum'
  intro K _
  apply integrable_finsetSum'
  intro L _
  exact ((hD j _ _).smul (_ : ℂ)).smul (_ : ℂ)

theorem stokesIntegrable (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {α : FunctionForm n} (hα : FormUpToClosure 1 G α) :
    IntegrableOn (fun z => topEvaluation (fun I J => formD α I J z)) G (lebesgueVolume n) := by
  unfold lebesgueVolume IntegrableOn topEvaluation evalForm
  apply integrable_finsetSum
  intro I _
  apply integrable_finsetSum
  intro J _
  split
  · have hx := formDerivativeIntegrable (α := α) dx partialX
      (fun j K L => partialIntegrable ho hb (hα K L) (Pi.single j 1)) I J
    have hy := formDerivativeIntegrable (α := α) dy partialY
      (fun j K L => partialIntegrable ho hb (hα K L) (Pi.single j Complex.I)) I J
    exact (hx.add hy).smul (_ : ℂ)
  · exact integrable_zero _ _ _

/-- The exceptional lines consist of lines meeting seams or a critical
point of a projected parametrization. No properness of the face is required. -/
theorem regularSlices (hA : IsOutwardAtlas G A) (P : Cn n →L[ℝ] FaceSpace n) :
    ∀ᵐ y ∂(volume : Measure (FaceSpace n)), ∀ x ∈ frontier G, P x = y →
      ∃ i, ∃ t ∈ (A.face i).source, (A.face i).param t = x ∧
        (P.comp (fderiv ℝ (A.face i).param t)).det ≠ 0 := by
  have hs : volume (P '' boundarySeams G A) = 0 := by
    have h := P.differentiable.differentiableOn.hausdorffMeasure_image_eq_zero
      (Nat.cast_nonneg _) (Boundary.atlasToNullSeam hA).2.2
    have he := hausdorffMeasure_pi_real (ι := Fin (n * 2 - 1))
    rw [Fintype.card_fin] at he
    rwa [he] at h
  let bad := fun i => {t ∈ (A.face i).source |
    (P.comp (fderiv ℝ (A.face i).param t)).det = 0}
  have hc : volume (⋃ i, (P ∘ (A.face i).param) '' bad i) = 0 := by
    apply measure_iUnion_null
    intro i
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun t => P.comp (fderiv ℝ (A.face i).param t)) volume ?_ (fun _ ht => ht.2)
    intro t ht
    have hf := hA.1 i
    exact (P.hasFDerivAt.comp t (((hf.2.1.differentiableOn one_ne_zero) t ht.1).differentiableAt
      (hf.1.mem_nhds ht.1)).hasFDerivAt).hasFDerivWithinAt
  have h1 : ∀ᵐ y ∂volume, y ∉ P '' boundarySeams G A := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hs)
  have h2 : ∀ᵐ y ∂volume, y ∉ ⋃ i, (P ∘ (A.face i).param) '' bad i := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hc)
  filter_upwards [h1,h2] with y hy hz
  intro x hx hxy
  have hmem : x ∈ ⋃ i, (A.face i).param '' (A.face i).source := by
    by_contra h
    exact hy ⟨x, ⟨hx,h⟩, hxy⟩
  obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hmem
  exact ⟨i,t,ht,rfl,fun h => hz (mem_iUnion.mpr ⟨i,t,⟨ht,h⟩,hxy⟩)⟩

theorem faceTangent (ho : IsOpen G) {F : BoundaryFace n} (hf : OutwardFace G F)
    {t : FaceSpace n} (ht : t ∈ F.source) {r : Cn n → ℝ}
    (hr : DefinesBoundaryAt 1 G r (F.param t)) (w : FaceSpace n) :
    fderiv ℝ r (F.param t) (fderiv ℝ F.param t w) = 0 := by
  obtain ⟨h0,_,U,hu,htU,hd,he⟩ := hr
  have hp := (hf.2.1.differentiableOn one_ne_zero t ht).differentiableAt (hf.1.mem_nhds ht)
  have hq := (hd.differentiableOn one_ne_zero _ htU).differentiableAt (hu.mem_nhds htU)
  have hm : IsLocalMin (r ∘ F.param) t := by
    filter_upwards [hf.1.mem_nhds ht, hp.continuousAt (hu.mem_nhds htU)] with s hs hsU
    change r (F.param t) ≤ r (F.param s)
    rw [h0, ← not_lt, ← he _ hsU]
    exact fun h => (hf.2.2.2.1 (mem_image_of_mem _ hs)).2 (ho.interior_eq.symm ▸ h)
  have eq := hm.fderiv_eq_zero
  rw [fderiv_comp t hq hp] at eq
  exact DFunLike.congr_fun eq w

theorem transverse (ho : IsOpen G) {F : BoundaryFace n} (hf : OutwardFace G F)
    {t : FaceSpace n} (ht : t ∈ F.source) {r : Cn n → ℝ}
    (hr : DefinesBoundaryAt 1 G r (F.param t))
    (P : Cn n →L[ℝ] FaceSpace n) (v : Cn n)
    (hk : ∀ x, P x = 0 → ∃ c : ℝ, x = c • v)
    (hd : (P.comp (fderiv ℝ F.param t)).det ≠ 0) :
    fderiv ℝ r (F.param t) v ≠ 0 := by
  intro hv
  apply hr.2.1
  ext x
  obtain ⟨w,hw⟩ := (LinearMap.equivOfDetNeZero
    (P.comp (fderiv ℝ F.param t)).toLinearMap hd).surjective (P x)
  change P (fderiv ℝ F.param t w) = P x at hw
  obtain ⟨c,hc⟩ := hk (x - fderiv ℝ F.param t w) (by rw [map_sub, hw, sub_self])
  rw [sub_eq_iff_eq_add.mp hc, map_add, map_smul, hv, smul_zero, zero_add]
  exact faceTangent ho hf ht hr w

open Filter Topology

theorem finiteSlices (ho : IsOpen G) (hb : Bornology.IsBounded G) (hA : IsOutwardAtlas G A)
    (P : Cn n →L[ℝ] FaceSpace n) (v : Cn n)
    (hk : ∀ x, P x = 0 → ∃ c : ℝ, x = c • v) :
    ∀ᵐ y ∂(volume : Measure (FaceSpace n)), (frontier G ∩ P ⁻¹' {y}).Finite := by
  filter_upwards [regularSlices hA P] with y hy
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply (hc.inter_right (isClosed_singleton.preimage P.continuous)).finite
  apply isDiscrete_iff_nhdsNE.mpr
  rintro x ⟨hx,hxy⟩
  obtain ⟨i,t,ht,rfl,hd⟩ := hy x hx hxy
  obtain ⟨r,_,hr,_⟩ := (hA.1 i).2.2.2.2.2 t ht
  have hv := transverse ho (hA.1 i) ht hr P v hk hd
  let z := (A.face i).param t
  let D := P.prod (fderiv ℝ r z)
  have hi : Function.Injective D.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x he
    obtain ⟨c,rfl⟩ := hk x (congrArg Prod.fst he)
    have h : fderiv ℝ r z (c • v) = 0 := congrArg Prod.snd he
    rw [map_smul, smul_eq_mul] at h
    rw [(mul_eq_zero.mp h).resolve_right hv, zero_smul]
  obtain ⟨C,_,hC⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hi
  obtain ⟨_,_,U,hu,hz,hr',he⟩ := hr
  have hdiff := (hr'.differentiableOn one_ne_zero z hz).differentiableAt (hu.mem_nhds hz)
  have hne : ∀ᶠ x in 𝓝[≠] z, (P x,r x) ≠ (y,0) :=
    (P.hasFDerivAt.prodMk hdiff.hasFDerivAt).eventually_ne ⟨C,hC⟩
  apply inf_principal_eq_bot.mpr
  filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz)] with x hn hU
  rintro ⟨hfr,hp⟩
  apply hn
  refine Prod.ext hp (le_antisymm ?_ ?_)
  · by_contra! h
    have hpos := (hr'.continuousOn x hU).continuousAt (hu.mem_nhds hU)
    obtain ⟨w,⟨hw,hposw⟩,hwG⟩ := mem_closure_iff_nhds.mp hfr.1 _
      (inter_mem (hu.mem_nhds hU) (hpos (lt_mem_nhds h)))
    exact (not_lt_of_ge (le_of_lt hposw)) ((he w hw).mp hwG)
  · exact le_of_not_gt fun h => hfr.2 (by rw [ho.interior_eq]; exact (he _ hU).mpr h)

/-- A positive directional derivative is an exit and a negative one an
entrance, regardless of which component of the complement lies outside. -/
theorem crossing {x v : Cn n} {r : Cn n → ℝ}
    (hr : DefinesBoundaryAt 1 G r x) (hv : fderiv ℝ r x v ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • v ∈ G ↔ t * fderiv ℝ r x v < 0 := by
  obtain ⟨h0,_,U,hu,hx,hd,he⟩ := hr
  have hf := (hd.differentiableOn one_ne_zero x hx).differentiableAt (hu.mem_nhds hx)
  have h := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  simp only [h0, sub_zero, smul_eq_mul] at h
  have hp := mul_self_pos.mpr hv
  have hU : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • v ∈ U := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt (hu.mem_nhds (by simpa using hx)))
  filter_upwards [hU, (h.mul tendsto_const_nhds).eventually (lt_mem_nhds hp),
    self_mem_nhdsWithin] with t ht hpos ht0
  change t ≠ 0 at ht0
  change 0 < t⁻¹ * r (x + t • v) * fderiv ℝ r x v at hpos
  rw [he _ ht]
  refine (mul_lt_mul_iff_left₀ hp).symm.trans (Iff.trans ?_ (mul_lt_mul_iff_left₀ hpos))
  rw [zero_mul, zero_mul]
  field_simp

section Slicing
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Interior jumps are recorded as left limit minus right limit. -/
theorem intervalJumps {u d J : ℝ → E} (s : Finset ℝ) (hi : Integrable d)
    {a b : ℝ} {l r : E} (hab : a < b) (hs : ∀ t ∈ s, t ∈ Ioo a b)
    (ha : Tendsto u (𝓝[>] a) (𝓝 l)) (hb : Tendsto u (𝓝[<] b) (𝓝 r))
    (hd : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt u (d t) t)
    (hj : ∀ t ∈ s, ∃ L R, Tendsto u (𝓝[<] t) (𝓝 L) ∧
      Tendsto u (𝓝[>] t) (𝓝 R) ∧ L - R = J t) :
    (∫ t in a..b, d t) = r - l + ∑ t ∈ s, J t := by
  induction s using Finset.induction_on_max generalizing b r with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
      (fun t ht => hd t ht (by simp)) hi.intervalIntegrable ha hb
  | insert c s hmax ih =>
    have hc := hs c (Finset.mem_insert_self _ _)
    obtain ⟨L,R,hL,hR,hj'⟩ := hj c (Finset.mem_insert_self _ _)
    have hsub : ∀ t ∈ s, t ∈ insert c s := fun t ht => Finset.mem_insert_of_mem ht
    have hleft := ih hc.1 (fun t ht => ⟨(hs _ (hsub t ht)).1,hmax t ht⟩) hL
      (fun t ht h => hd t ⟨ht.1,ht.2.trans hc.2⟩ (by simp [ht.2.ne,h]))
      (fun t ht => hj t (hsub t ht))
    have hright : (∫ t in c..b, d t) = r - R := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hc.2 _ hi.intervalIntegrable hR hb
      intro t ht
      apply hd t ⟨hc.1.trans ht.1,ht.2⟩
      exact fun h => (Finset.mem_insert.mp h).elim ht.1.ne' (fun h' => ht.1.not_gt (hmax t h'))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := a) (b := c)) hi.intervalIntegrable,
      hleft, hright, Finset.sum_insert (fun h => lt_irrefl _ (hmax c h)), ← hj']
    abel

theorem compactJumps {u d J : ℝ → E} (s : Finset ℝ) (hi : Integrable d)
    {K : Set ℝ} (hK : IsCompact K) (hs : ∀ t ∈ s, t ∈ K)
    (hz : ∀ t ∉ K, u t = 0 ∧ d t = 0)
    (hd : ∀ t ∉ s, HasDerivAt u (d t) t)
    (hj : ∀ t ∈ s, ∃ L R, Tendsto u (𝓝[<] t) (𝓝 L) ∧
      Tendsto u (𝓝[>] t) (𝓝 R) ∧ L - R = J t) :
    (∫ t, d t) = ∑ t ∈ s, J t := by
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  let l := a - 1
  let r := max a b + 1
  have hlr : l < r := (sub_one_lt _).trans_le
    ((le_max_left a b).trans (le_add_of_nonneg_right zero_le_one))
  have hsub : K ⊆ Ioo l r := fun t ht =>
    ⟨(sub_one_lt _).trans_le (ha ht), ((hb ht).trans (le_max_right _ _)).trans_lt
      (lt_add_one _)⟩
  have hlim (x : ℝ) (hx : x ∉ K) (S : Set ℝ) : Tendsto u (𝓝[S] x) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hx)] with t ht
    exact (hz t ht).1.symm
  have h := intervalJumps s hi hlr (fun t ht => hsub (hs t ht))
    (hlim l (fun h => lt_irrefl _ (hsub h).1) _) (hlim r (fun h => lt_irrefl _ (hsub h).2) _)
    (fun t _ => hd t) hj
  rw [intervalIntegral.integral_of_le hlr.le, sub_zero, zero_add,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
      (hz t (fun h => ht (Ioo_subset_Ioc_self (hsub h)))).2)] at h
  exact h

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem lineJump {p v : Cn n} {t : ℝ} {r : Cn n → ℝ} {f : Cn n → E}
    (hf : ContinuousOn f (closure G)) (hx : p + t • v ∈ frontier G)
    (hr : DefinesBoundaryAt 1 G r (p + t • v))
    (hv : fderiv ℝ r (p + t • v) v ≠ 0) :
    let u := fun s : ℝ => G.indicator f (p + s • v)
    ∃ L R, Tendsto u (𝓝[<] t) (𝓝 L) ∧ Tendsto u (𝓝[>] t) (𝓝 R) ∧
      L - R = if 0 < fderiv ℝ r (p + t • v) v then f (p + t • v) else -f (p + t • v) := by
  let g := fun s : ℝ => p + s • v
  let a := fderiv ℝ r (g t) v
  have hcont : Continuous g := by unfold g; fun_prop
  have ht : Tendsto (fun s => s - t) (𝓝[≠] t) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 t)).sub_const t).mono_left
        (nhdsWithin_le_nhds (s := {t}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_ne_zero.mpr hs
  have he : ∀ᶠ s in 𝓝[≠] t, g s ∈ G ↔ (s-t)*a < 0 := by
    filter_upwards [ht.eventually (crossing hr hv)] with s hs
    rwa [sub_smul, add_assoc, add_sub_cancel] at hs
  have inside (S : Set ℝ) (hin : ∀ᶠ s in 𝓝[S] t, g s ∈ G) :
      Tendsto (fun s => G.indicator f (g s)) (𝓝[S] t) (𝓝 (f (g t))) := by
    have h := (hf (g t) hx.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.continuousWithinAt.tendsto,
        hin.mono fun s hs => subset_closure hs⟩)
    exact h.congr' (hin.mono fun s hs => (indicator_of_mem hs f).symm)
  have outside (S : Set ℝ) (hout : ∀ᶠ s in 𝓝[S] t, g s ∉ G) :
      Tendsto (fun s => G.indicator f (g s)) (𝓝[S] t) (𝓝 0) :=
    tendsto_const_nhds.congr' (hout.mono fun s hs => (indicator_of_notMem hs f).symm)
  have hl := he.filter_mono (nhdsLT_le_nhdsNE t)
  have hu := he.filter_mono (nhdsGT_le_nhdsNE t)
  rcases lt_or_gt_of_ne hv with h | h
  · refine ⟨0, f (g t), outside _ ?_, inside _ ?_, by rw [ite_eq_right h.not_gt,zero_sub]⟩
    · filter_upwards [hl, self_mem_nhdsWithin] with s hs hst
      exact fun m => (mul_pos_of_neg_of_neg (sub_neg.mpr hst) h).not_gt (hs.mp m)
    · filter_upwards [hu, self_mem_nhdsWithin] with s hs hst
      exact hs.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hst) h)
  · refine ⟨f (g t), 0, inside _ ?_, outside _ ?_, by rw [ite_eq_left h,sub_zero]⟩
    · filter_upwards [hl, self_mem_nhdsWithin] with s hs hst
      exact hs.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hst) h)
    · filter_upwards [hu, self_mem_nhdsWithin] with s hs hst
      exact fun m => (mul_pos (sub_pos.mpr hst) h).not_gt (hs.mp m)

/-- The line integral for one regular base point. The function J records
the signed boundary trace using the defining function at each crossing. -/
theorem sliceFTC (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {p v : Cn n} (q : Cn n →L[ℝ] ℝ) {S : Set (Cn n)} (hs : S.Finite)
    (hq : ∀ t : ℝ, q (p + t • v) = t)
    (hinv : ∀ x ∈ S, p + q x • v = x)
    (hfr : ∀ t : ℝ, p + t • v ∈ S ↔ p + t • v ∈ frontier G)
    {f d J : Cn n → E} (hf : ContinuousOn f (closure G))
    (hd : ∀ x ∈ G, ∃ D : Cn n →L[ℝ] E, HasFDerivAt f D x ∧ D v = d x)
    (hi : Integrable (fun t : ℝ => G.indicator d (p + t • v)))
    (hj : ∀ x ∈ S, ∃ r, DefinesBoundaryAt 1 G r x ∧ fderiv ℝ r x v ≠ 0 ∧
      (if 0 < fderiv ℝ r x v then f x else -f x) = J x) :
    (∫ t : ℝ, G.indicator d (p + t • v)) = ∑ᶠ x ∈ S, J x := by
  classical
  let g := fun t : ℝ => p + t • v
  have hg : Continuous g := by unfold g; fun_prop
  let s := hs.toFinset.image q
  have he (t : ℝ) : t ∈ s ↔ g t ∈ frontier G := by
    rw [← hfr]
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      have hx' := hs.mem_toFinset.mp hx
      rwa [hinv x hx']
    · exact fun h => Finset.mem_image.mpr ⟨g t,hs.mem_toFinset.mpr h,hq t⟩
  have hsum : ∑ t ∈ s, J (g t) = ∑ᶠ x ∈ S, J x := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hs, show s = hs.toFinset.image q from rfl, Finset.sum_image]
    · exact Finset.sum_congr rfl (fun x hx => congrArg J (hinv _ (hs.mem_toFinset.mp hx)))
    · intro x hx y hy h
      exact (hinv _ (hs.mem_toFinset.mp hx)).symm.trans
        ((congrArg g h).trans (hinv _ (hs.mem_toFinset.mp hy)))
  rw [← hsum]
  refine compactJumps (u := fun t => G.indicator f (g t)) s hi
    (hb.isCompact_closure.image q.continuous) ?_ ?_ ?_ ?_
  · exact fun t ht => ⟨g t, ((he t).mp ht).1, hq t⟩
  · intro t ht
    have h : g t ∉ G := fun m => ht ⟨g t,subset_closure m,hq t⟩
    exact ⟨indicator_of_notMem h _,indicator_of_notMem h _⟩
  · intro t ht
    by_cases h : g t ∈ G
    · obtain ⟨D,hD,hdv⟩ := hd _ h
      have hline : HasDerivAt g v t := by
        have h₁ := (hasDerivAt_const t p).add ((hasDerivAt_id' t).smul_const v)
        rw [one_smul,zero_add] at h₁
        exact h₁
      have hder := hD.comp_hasDerivAt t hline
      rw [hdv] at hder
      rw [indicator_of_mem h]
      apply hder.congr_of_eventuallyEq
      filter_upwards [hg.continuousAt (ho.mem_nhds h)] with b hb'
      exact indicator_of_mem (show g b ∈ G from hb') f
    · have h' : g t ∉ closure G :=
        fun m => ht ((he t).mpr ⟨m,fun m' => h (interior_subset m')⟩)
      rw [indicator_of_notMem h]
      apply (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
      filter_upwards [hg.continuousAt (isClosed_closure.isOpen_compl.mem_nhds h')] with b hb'
      exact indicator_of_notMem (fun m => hb' (subset_closure m)) _
  · intro t ht
    have h := (he t).mp ht
    obtain ⟨r,hr,hv,hJ⟩ := hj (g t) ((hfr t).mpr h)
    rw [← hJ]
    exact lineJump hf h hr hv

/-- Coordinate-free slicing for any volume preserving linear splitting.
Only transverse points need a prescribed value of the signed trace. -/
theorem slicingFormula (ho : IsOpen G) (hb : Bornology.IsBounded G) (hA : IsOutwardAtlas G A)
    (e : Cn n ≃L[ℝ] FaceSpace n × ℝ) (hm : MeasurePreserving e.symm volume volume)
    {f d J : Cn n → E} (hf : ContinuousOn f (closure G))
    (hi : IntegrableOn d G)
    (hd : ∀ x ∈ G, ∃ D : Cn n →L[ℝ] E, HasFDerivAt f D x ∧ D (e.symm (0,1)) = d x)
    (hj : ∀ i, ∀ t ∈ (A.face i).source, ∀ r w,
      DefinesBoundaryAt 1 G r ((A.face i).param t) →
      0 < fderiv ℝ r ((A.face i).param t) w →
      0 < (evalForm (volumeForm n) (Fin.cons w (faceFrame (A.face i) t))).re →
      fderiv ℝ r ((A.face i).param t) (e.symm (0,1)) ≠ 0 →
      (if 0 < fderiv ℝ r ((A.face i).param t) (e.symm (0,1)) then f ((A.face i).param t)
        else -f ((A.face i).param t)) = J ((A.face i).param t)) :
    (∫ x in G, d x) = ∫ y : FaceSpace n, ∑ᶠ x ∈ frontier G ∩ {z | (e z).1 = y}, J x := by
  let P := (ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp e.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℝ (FaceSpace n) ℝ).comp e.toContinuousLinearMap
  let v := e.symm (0,1)
  have hk : ∀ x, P x = 0 → ∃ c : ℝ, x = c • v := by
    intro x hx
    refine ⟨q x, e.injective ?_⟩
    change (e x).1 = 0 at hx
    simp [v,q,map_smul,Prod.ext_iff,hx]
  have hgi := hi.integrable_indicator ho.measurableSet
  have hcomp : Integrable (fun z => G.indicator d (e.symm z)) (volume.prod volume) :=
    (hm.integrable_comp hgi.aestronglyMeasurable).mpr hgi
  rw [← integral_indicator ho.measurableSet,
      ← hm.integral_comp e.symm.toHomeomorph.measurableEmbedding,
      Measure.volume_eq_prod, integral_prod _ hcomp]
  apply integral_congr_ae
  filter_upwards [regularSlices hA P, finiteSlices ho hb hA P v hk, hcomp.prod_right_ae]
    with y hreg hfin hint
  let p := e.symm (y,0)
  have hline (t : ℝ) : p + t • v = e.symm (y,t) := by
    simp [p,v,← map_smul,← map_add]
  have hq (t : ℝ) : q (p + t • v) = t := by
    rw [hline]; simp [q]
  have hinv : ∀ x ∈ frontier G ∩ P ⁻¹' {y}, p + q x • v = x := by
    rintro x ⟨_,hx⟩
    change (e x).1 = y at hx
    rw [hline, ← hx]
    exact e.symm_apply_apply x
  have hfr (t : ℝ) : p + t • v ∈ frontier G ∩ P ⁻¹' {y} ↔ p + t • v ∈ frontier G := by
    rw [hline]; simp [P]
  have hsig : ∀ x ∈ frontier G ∩ P ⁻¹' {y}, ∃ r,
      DefinesBoundaryAt 1 G r x ∧ fderiv ℝ r x v ≠ 0 ∧
        (if 0 < fderiv ℝ r x v then f x else -f x) = J x := by
    rintro x ⟨hx,hxy⟩
    obtain ⟨i,t,ht,rfl,hdet⟩ := hreg x hx hxy
    obtain ⟨r,w,hr,hw,hw'⟩ := (hA.1 i).2.2.2.2.2 t ht
    have hv := transverse ho (hA.1 i) ht hr P v hk hdet
    exact ⟨r,hr,hv,hj i t ht r w hr hw hw' hv⟩
  have h := sliceFTC ho hb q hfin hq hinv hfr hf hd
    (by simp only [hline]; exact hint) hsig
  simp only [hline] at h
  exact h

end Slicing
open scoped Function
open TopologicalSpace

/-- Disjoint measurable charts for a regular projection. -/
theorem partitionRegular {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {U : Set V} (hu : IsOpen U) {g : V → V} (hg : ContDiffOn ℝ 1 g U) :
    ∃ s : ℕ → Set V, Pairwise (Disjoint on s) ∧ (∀ k, MeasurableSet (s k)) ∧
      (∀ k, InjOn g (s k)) ∧ ⋃ k, s k = {x ∈ U | (fderiv ℝ g x).det ≠ 0} := by
  classical
  let R := {x ∈ U | (fderiv ℝ g x).det ≠ 0}
  have hR : IsOpen R := by
    have hc := (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hu le_rfl))
    exact hc.isOpen_inter_preimage hu isClosed_singleton.isOpen_compl
  have hloc (x : V) : ∃ W : Set V, IsOpen W ∧ W ⊆ R ∧ InjOn g W ∧ (x ∈ R → x ∈ W) := by
    by_cases hx : x ∈ R
    · let L := (LinearMap.equivOfDetNeZero (fderiv ℝ g x).toLinearMap hx.2).toContinuousLinearEquiv
      have h : HasStrictFDerivAt g (L : V →L[ℝ] V) x :=
        (hg.contDiffAt (hu.mem_nhds hx.1)).hasStrictFDerivAt one_ne_zero
      let φ := h.toOpenPartialHomeomorph g
      exact ⟨φ.source ∩ R, φ.open_source.inter hR,inter_subset_right,
        φ.injOn.mono inter_subset_left,fun hx' => ⟨h.mem_toOpenPartialHomeomorph_source,hx'⟩⟩
    · exact ⟨∅,isOpen_empty,empty_subset _,injOn_empty _,fun h => (hx h).elim⟩
  choose W hW hsub hinj hmem using hloc
  obtain ⟨T,_,hct,hcover⟩ := countable_cover_nhdsWithin (s := R) (f := W)
    (fun x hx => mem_nhdsWithin_of_mem_nhds ((hW x).mem_nhds (hmem x hx)))
  obtain ⟨a,ha⟩ := (hct.insert (0 : V)).exists_eq_range (insert_nonempty _ _)
  refine ⟨disjointed (W ∘ a),disjoint_disjointed _,fun k =>
    MeasurableSet.disjointed (f := W ∘ a) (fun j => (hW (a j)).measurableSet) k,
    fun k => (hinj _).mono (disjointed_subset _ k), ?_⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun k => hsub (a k)) ?_
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨k,rfl⟩ := ha ▸ (show z ∈ insert (0 : V) T from Or.inr hz)
  exact mem_iUnion.mpr ⟨k,hxz⟩

section Projection
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a single piece the change of variables works for the trace and its norm. -/
theorem projectPiece (μ : Measure V) [μ.IsAddHaarMeasure] {s : Set V} (hs : MeasurableSet s)
    {g : V → V} (hg : ∀ x ∈ s, DifferentiableAt ℝ g x) (hinj : InjOn g s)
    (w : V → E) (hi : IntegrableOn (fun x => |(fderiv ℝ g x).det| • w x) s μ) :
    let B := (g '' s).indicator (w ∘ Function.invFunOn g s)
    Integrable B μ ∧
      (∫ y, B y ∂μ) = (∫ x in s, |(fderiv ℝ g x).det| • w x ∂μ) ∧
      (∫ y, ‖B y‖ ∂μ) = ∫ x in s, ‖|(fderiv ℝ g x).det| • w x‖ ∂μ := by
  let b := w ∘ Function.invFunOn g s
  have hd : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x :=
    fun x hx => (hg x hx).hasFDerivAt.hasFDerivWithinAt
  have hm := measurable_image_of_fderivWithin hs hd hinj
  have he (x : V) (hx : x ∈ s) : b (g x) = w x := congrArg w (hinj.leftInvOn_invFunOn hx)
  refine ⟨?_,?_,?_⟩
  · apply IntegrableOn.integrable_indicator _ hm
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hd hinj b).mpr
    exact hi.congr_fun (fun x hx => congrArg (fun z : E => |(fderiv ℝ g x).det| • z)
      (he x hx).symm) hs
  · rw [integral_indicator hm,integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hinj b]
    exact setIntegral_congr_fun hs (fun x hx => by rw [he x hx])
  · simp only [norm_indicator_eq_indicator_norm]
    rw [integral_indicator hm,integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hinj]
    apply setIntegral_congr_fun hs
    intro x hx
    change |(fderiv ℝ g x).det| • ‖b (g x)‖ = _
    simp only [he x hx,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ V] [NormedSpace ℝ V] [BorelSpace V] [MeasurableSpace V] in
theorem sumProjectedFiber (s : ℕ → Set V) (hdis : Pairwise (Disjoint on s))
    (g : V → V) (hinj : ∀ k, InjOn g (s k)) (w : V → E) (y : V)
    {T : Set V} (ht : T.Finite) (he : ∀ x, x ∈ T ↔ x ∈ ⋃ k, s k ∧ g x = y) :
    HasSum (fun k => (g '' s k).indicator (w ∘ Function.invFunOn g (s k)) y)
      (∑ᶠ x ∈ T, w x) := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ ht]
  have hsingle (x : V) (hx : x ∈ ht.toFinset) :
      HasSum (fun k => (s k).indicator w x) (w x) := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp ((he x).mp (ht.mem_toFinset.mp hx)).1
    have h := hasSum_single (f := fun k => (s k).indicator w x) k
      (fun j hj => indicator_of_notMem (fun h => disjoint_left.mp (hdis hj) h hk) _)
    rwa [indicator_of_mem hk] at h
  apply (hasSum_sum (f := fun x k => (s k).indicator w x) hsingle).congr_fun
  intro k
  by_cases hy : y ∈ g '' s k
  · rw [indicator_of_mem hy]
    obtain ⟨x,hx,rfl⟩ := hy
    have hxt := ht.mem_toFinset.mpr ((he x).mpr ⟨mem_iUnion.mpr ⟨k,hx⟩,rfl⟩)
    rw [Finset.sum_eq_single_of_mem x hxt, indicator_of_mem hx, Function.comp_apply,
      (hinj k).leftInvOn_invFunOn hx]
    intro z hz hzx
    exact indicator_of_notMem (fun m => hzx (hinj k m hx
      ((he z).mp (ht.mem_toFinset.mp hz)).2)) _
  · rw [indicator_of_notMem hy]
    exact (Finset.sum_eq_zero (fun z hz => indicator_of_notMem
      (fun m => hy ⟨z,m,((he z).mp (ht.mem_toFinset.mp hz)).2⟩) _)).symm

theorem projectionSeries (μ : Measure V) [μ.IsAddHaarMeasure] {U : Set V} (hu : IsOpen U)
    {g : V → V} (hg : ContDiffOn ℝ 1 g U) (w : V → E)
    (hi : IntegrableOn (fun x => |(fderiv ℝ g x).det| • w x) U μ) :
    ∃ B : ℕ → V → E, (∀ k, Integrable (B k) μ) ∧
      Summable (fun k => ∫ y, ‖B k y‖ ∂μ) ∧
      HasSum (fun k => ∫ y, B k y ∂μ) (∫ x in U, |(fderiv ℝ g x).det| • w x ∂μ) ∧
      ∀ y, let T := {x ∈ U | (fderiv ℝ g x).det ≠ 0 ∧ g x = y}
           T.Finite → HasSum (fun k => B k y) (∑ᶠ x ∈ T, w x) := by
  obtain ⟨s,hdis,hm,hinj,he⟩ := partitionRegular hu hg
  let B := fun k => (g '' s k).indicator (w ∘ Function.invFunOn g (s k))
  have hsub : ⋃ k, s k ⊆ U := by rw [he]; exact fun _ h => h.1
  have hk (k : ℕ) : s k ⊆ U := (subset_iUnion s k).trans hsub
  have hpiece := fun k => projectPiece μ (hm k) (g := g)
    (fun x hx => (hg.differentiableOn one_ne_zero x (hk k hx)).differentiableAt
      (hu.mem_nhds (hk k hx))) (hinj k) w (hi.mono_set (hk k))
  refine ⟨B,fun k => (hpiece k).1,?_,?_,?_⟩
  · exact ((hasSum_integral_iUnion hm hdis (IntegrableOn.mono_set hi.norm hsub)).congr_fun
      (fun k => (hpiece k).2.2)).summable
  · have heq : (∫ x in ⋃ k, s k, |(fderiv ℝ g x).det| • w x ∂μ) =
        ∫ x in U, |(fderiv ℝ g x).det| • w x ∂μ := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hu.measurableSet hsub
      rintro x ⟨hx,hnot⟩
      rw [he] at hnot
      have hz : (fderiv ℝ g x).det = 0 := Classical.byContradiction fun h => hnot ⟨hx,h⟩
      simp [hz]
    rw [← heq]
    exact (hasSum_integral_iUnion hm hdis (hi.mono_set hsub)).congr_fun
      (fun k => (hpiece k).2.1)
  · intro y T ht
    apply sumProjectedFiber s hdis g hinj w y ht
    intro x
    rw [he]
    exact (and_assoc).symm

end Projection

section Assembly
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrateSeries {ι V : Type} [Fintype ι] [MeasurableSpace V] {μ : Measure V}
    {B : ι → ℕ → V → E} {a : ι → E} {F : V → E}
    (hi : ∀ i k, Integrable (B i k) μ)
    (hn : ∀ i, Summable (fun k => ∫ y, ‖B i k y‖ ∂μ))
    (ha : ∀ i, HasSum (fun k => ∫ y, B i k y ∂μ) (a i))
    (hf : ∀ᵐ y ∂μ, HasSum (fun k => ∑ i, B i k y) (F y)) :
    (∫ y, F y ∂μ) = ∑ i, a i := by
  let b := fun k y => ∑ i, B i k y
  have hb (k) : Integrable (b k) μ := integrable_finsetSum _ (fun i _ => hi i k)
  have hnorm : Summable (fun k => ∫ y, ‖b k y‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (summable_sum (s := Finset.univ) (fun i _ => hn i))
    intro k
    rw [← integral_finsetSum _ (fun i _ => (hi i k).norm)]
    exact integral_mono (hb k).norm (integrable_finsetSum _ (fun i _ => (hi i k).norm))
      (fun y => norm_sum_le _ _)
  have hsum := hasSum_integral_of_summable_integral_norm hb hnorm
  have hF : F =ᵐ[μ] fun y => ∑' k, b k y := hf.mono fun y hy => hy.tsum_eq.symm
  rw [integral_congr_ae hF]
  apply hsum.unique
  exact (hasSum_sum (s := Finset.univ) (fun i _ => ha i)).congr_fun
    (fun k => integral_finsetSum _ (fun i _ => hi i k))

omit [NormedSpace ℝ E] in
theorem sumFaceFibers (hA : IsOutwardAtlas G A) {S : Set (Cn n)} (hs : S.Finite)
    (T : Fin A.count → Set (FaceSpace n))
    (hsub : ∀ i, T i ⊆ (A.face i).source)
    (he : ∀ x, x ∈ S ↔ ∃ i, ∃ t ∈ T i, (A.face i).param t = x)
    (J : Cn n → E) :
    (∀ i, (T i).Finite) ∧
      (∑ᶠ x ∈ S, J x) = ∑ i, ∑ᶠ t ∈ T i, J ((A.face i).param t) := by
  classical
  have hfin (i) : (T i).Finite := by
    apply Set.Finite.of_finite_image _ ((hA.1 i).2.2.1.mono (hsub i))
    exact hs.subset (fun x hx => (he x).mpr ⟨i,hx⟩)
  refine ⟨hfin,?_⟩
  let a := fun i => (hfin i).toFinset.image (A.face i).param
  have ha (i x) : x ∈ a i ↔ ∃ t ∈ T i, (A.face i).param t = x := by
    simp [a]
  have hdis : (↑(Finset.univ : Finset (Fin A.count)) : Set _).PairwiseDisjoint a := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨t,ht,et⟩ := (ha i x).mp hxi
    obtain ⟨u,hu,eu⟩ := (ha j x).mp hxj
    exact disjoint_left.mp (hA.2.1 hij) ⟨t,hsub i ht,et⟩ ⟨u,hsub j hu,eu⟩
  have heq : hs.toFinset = Finset.univ.biUnion a := by
    ext x
    simp only [hs.mem_toFinset, Finset.mem_biUnion,Finset.mem_univ,true_and,ha,he x]
  rw [finsum_mem_eq_finite_toFinset_sum J hs,heq,Finset.sum_biUnion hdis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
  exact Finset.sum_image ((hA.1 i).2.2.1.mono
    (fun _ h => hsub i ((hfin i).mem_toFinset.mp h)))
/-- The total boundary trace is obtained by projecting each face with
absolute Jacobian. The sign is already included in J. -/
theorem projectBoundary (ho : IsOpen G) (hb : Bornology.IsBounded G) (hA : IsOutwardAtlas G A)
    (P : Cn n →L[ℝ] FaceSpace n) (v : Cn n)
    (hk : ∀ x, P x = 0 → ∃ c : ℝ, x = c • v)
    (J : Cn n → E)
    (hi : ∀ i, IntegrableOn (fun t => |(P.comp (fderiv ℝ (A.face i).param t)).det| •
      J ((A.face i).param t)) (A.face i).source) :
    (∫ y : FaceSpace n, ∑ᶠ x ∈ frontier G ∩ {z | P z = y}, J x) =
      ∑ i, ∫ t in (A.face i).source, |(P.comp (fderiv ℝ (A.face i).param t)).det| •
        J ((A.face i).param t) := by
  let g := fun i => P ∘ (A.face i).param
  let a := fun i t => |(P.comp (fderiv ℝ (A.face i).param t)).det| • J ((A.face i).param t)
  have hd (i) (t) (ht : t ∈ (A.face i).source) :
      fderiv ℝ (g i) t = P.comp (fderiv ℝ (A.face i).param t) :=
    (P.hasFDerivAt.comp t (((hA.1 i).2.1.differentiableOn one_ne_zero t ht).differentiableAt
      ((hA.1 i).1.mem_nhds ht)).hasFDerivAt).fderiv
  have hg (i) : ContDiffOn ℝ 1 (g i) (A.face i).source :=
    P.contDiff.comp_contDiffOn (hA.1 i).2.1
  have he (i) : EqOn (a i) (fun t => |(fderiv ℝ (g i) t).det| • J ((A.face i).param t))
      (A.face i).source := by
    intro t ht
    simp only [hd i t ht,a]
  choose B hB hnorm hsum hfiber using fun i => projectionSeries volume (hA.1 i).1 (hg i)
    (fun t => J ((A.face i).param t)) ((hi i).congr_fun (he i) (hA.1 i).1.measurableSet)
  refine integrateSeries hB hnorm ?_ ?_
  · intro i
    rw [setIntegral_congr_fun (hA.1 i).1.measurableSet (he i)]
    exact hsum i
  filter_upwards [regularSlices hA P,finiteSlices ho hb hA P v hk] with y hy hfin
  let T := fun i => {t ∈ (A.face i).source | (fderiv ℝ (g i) t).det ≠ 0 ∧ g i t = y}
  have heq (x) : x ∈ frontier G ∩ {z | P z = y} ↔ ∃ i, ∃ t ∈ T i, (A.face i).param t = x := by
    constructor
    · rintro ⟨hx,hxy⟩
      obtain ⟨i,t,ht,rfl,hdet⟩ := hy x hx hxy
      exact ⟨i,t,⟨ht,by rwa [hd i t ht],hxy⟩,rfl⟩
    · rintro ⟨i,t,ht,rfl⟩
      exact ⟨(hA.1 i).2.2.2.1 (mem_image_of_mem _ ht.1),ht.2.2⟩
  change (frontier G ∩ {z | P z = y}).Finite at hfin
  obtain ⟨ht,hJ⟩ := sumFaceFibers hA hfin T (fun _ _ h => h.1) heq J
  rw [hJ]
  exact hasSum_sum (fun i _ => hfiber i y (ht i))
theorem traceIntegrable (hb : Bornology.IsBounded G) {F : BoundaryFace n}
    (hF : OutwardFace G F) {f : Cn n → E} (hf : ContinuousOn f (closure G))
    {Q : FaceSpace n → ℝ} (hc : ContinuousOn Q F.source)
    (hq : ∀ t ∈ F.source, |Q t| ≤ faceArea F t) :
    IntegrableOn (fun t => Q t • f (F.param t)) F.source := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  have hmem : MapsTo F.param F.source (closure G) := fun t ht =>
    (hF.2.2.2.1 (mem_image_of_mem _ ht)).1
  have h := hc.smul (hf.comp hF.2.1.continuousOn hmem)
  refine (hF.2.2.2.2.1.mul_const C).mono' (h.aestronglyMeasurable hF.1.measurableSet) ?_
  filter_upwards [ae_restrict_mem hF.1.measurableSet] with t ht
  change ‖Q t • f (F.param t)‖ ≤ faceArea F t * C
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hq t ht) (hC _ (hmem ht)) (norm_nonneg _) (Real.sqrt_nonneg _)

omit [NormedSpace ℝ E] in
theorem exitTrace (v : Cn n) (f : Cn n → E) :
    ∃ J : Cn n → E, ∀ x r, DefinesBoundaryAt 1 G r x → fderiv ℝ r x v ≠ 0 →
      (if 0 < fderiv ℝ r x v then f x else -f x) = J x := by
  classical
  refine ⟨fun x => if ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • v ∉ G then f x else -f x, ?_⟩
  intro x r hr hv
  have hc := (crossing hr hv).filter_mono (nhdsGT_le_nhdsNE 0)
  rcases lt_or_gt_of_ne hv with h | h
  · have hn : ¬ (∀ᶠ s : ℝ in 𝓝[>] 0, x + s • v ∉ G) := by
      intro he
      obtain ⟨s,hs,hs',hs0⟩ := (he.and (hc.and self_mem_nhdsWithin)).exists
      exact hs (hs'.mpr (mul_neg_of_pos_of_neg hs0 h))
    simp only [ite_eq_right h.not_gt,ite_eq_right hn]
  · have he : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • v ∉ G := by
      filter_upwards [hc,self_mem_nhdsWithin] with s hs hs0
      exact fun hm => (mul_pos hs0 h).not_gt (hs.mp hm)
    simp only [ite_eq_left h,ite_eq_left he]

/-- Directional integration by parts reduced to the linear algebra of an
oriented minor Q. Its size and sign are tested on individual frames. -/
theorem directionalIntegral [CompleteSpace E]
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hA : IsOutwardAtlas G A)
    (e : Cn n ≃L[ℝ] FaceSpace n × ℝ) (hm : MeasurePreserving e.symm volume volume)
    {f d : Cn n → E} (hf : ContinuousOn f (closure G))
    (hi : IntegrableOn d G)
    (hd : ∀ x ∈ G, ∃ D : Cn n →L[ℝ] E, HasFDerivAt f D x ∧ D (e.symm (0,1)) = d x)
    (Q : BoundaryFace n → FaceSpace n → ℝ)
    (hc : ∀ i, ContinuousOn (Q (A.face i)) (A.face i).source)
    (hsize : ∀ i, ∀ t ∈ (A.face i).source, |Q (A.face i) t| ≤ faceArea (A.face i) t)
    (habs : ∀ i, ∀ t ∈ (A.face i).source, |Q (A.face i) t| =
      |(((ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp e.toContinuousLinearMap).comp
        (fderiv ℝ (A.face i).param t)).det|)
    (hsign : ∀ i, ∀ t ∈ (A.face i).source, ∀ r w,
      DefinesBoundaryAt 1 G r ((A.face i).param t) →
      0 < fderiv ℝ r ((A.face i).param t) w →
      0 < (evalForm (volumeForm n) (Fin.cons w (faceFrame (A.face i) t))).re →
      Q (A.face i) t ≠ 0 →
      (0 < Q (A.face i) t ↔ 0 < fderiv ℝ r ((A.face i).param t) (e.symm (0,1)))) :
    (∀ i, IntegrableOn (fun t => Q (A.face i) t • f ((A.face i).param t)) (A.face i).source) ∧
    (∫ x in G, d x) = ∑ i, ∫ t in (A.face i).source, Q (A.face i) t • f ((A.face i).param t) := by
  let P := (ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp e.toContinuousLinearMap
  let v := e.symm (0,1)
  have hk : ∀ x, P x = 0 → ∃ c : ℝ, x = c • v := by
    intro x hx
    refine ⟨(e x).2, e.injective ?_⟩
    change (e x).1 = 0 at hx
    simp [v,map_smul,Prod.ext_iff,hx]
  obtain ⟨J,hJ⟩ := exitTrace (G := G) v f
  have htr := fun i => traceIntegrable hb (hA.1 i) hf (hc i) (hsize i)
  have he (i) : EqOn (fun t => Q (A.face i) t • f ((A.face i).param t))
      (fun t => |(P.comp (fderiv ℝ (A.face i).param t)).det| • J ((A.face i).param t))
      (A.face i).source := by
    intro t ht
    obtain ⟨r,w,hr,hw,hpos⟩ := (hA.1 i).2.2.2.2.2 t ht
    have ha : |Q (A.face i) t| = |(P.comp (fderiv ℝ (A.face i).param t)).det| := habs i t ht
    simp only [← ha]
    by_cases hz : Q (A.face i) t = 0
    · simp [hz]
    have hdet : (P.comp (fderiv ℝ (A.face i).param t)).det ≠ 0 :=
      abs_ne_zero.mp (ha ▸ abs_ne_zero.mpr hz)
    have hv := transverse ho (hA.1 i) ht hr P v hk hdet
    rw [← hJ _ r hr hv]
    have hs := hsign i t ht r w hr hw hpos hz
    rcases lt_or_gt_of_ne hz with h | h
    · rw [ite_eq_right (mt hs.mpr h.not_gt), abs_of_neg h, neg_smul, smul_neg, neg_neg]
    · rw [ite_eq_left (hs.mp h),abs_of_pos h]
  refine ⟨htr,?_⟩
  refine (slicingFormula ho hb hA e hm hf hi hd (J := J)
    (fun _ _ _ r _ hr _ _ hv => hJ _ r hr hv)).trans ?_
  refine (projectBoundary ho hb hA P v hk J
    (fun i => (htr i).congr_fun (he i) (hA.1 i).1.measurableSet)).trans ?_
  exact Finset.sum_congr rfl fun i _ => (setIntegral_congr_fun (hA.1 i).1.measurableSet (he i)).symm

end Assembly
open Matrix

/-- Adding the omitted row to a square matrix can only increase the
Gram volume. The singular case needs no nonsingular inverse. -/
theorem gramMinorBound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : ι → ℝ) :
    |M.det| ≤ Real.sqrt (Mᵀ * M + replicateCol Unit b * replicateRow Unit b).det := by
  by_cases h : M.det = 0
  · rw [h,abs_zero]
    exact Real.sqrt_nonneg _
  have hu : IsUnit (Mᵀ * M).det := by
    rw [det_mul,det_transpose]
    exact (isUnit_iff_ne_zero.mpr h).mul (isUnit_iff_ne_zero.mpr h)
  let B := replicateRow Unit b * M⁻¹
  have he : replicateRow Unit b * (Mᵀ * M)⁻¹ * replicateCol Unit b = B * Bᵀ := by
    unfold B
    rw [Matrix.mul_inv_rev,transpose_mul,transpose_replicateRow,transpose_nonsing_inv,
        Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,det_add_mul _ _ hu,he,det_unique (1 + B * Bᵀ),Matrix.add_apply,one_apply_eq,
    det_mul,det_transpose,← pow_two]
  apply le_mul_of_one_le_right (sq_nonneg _)
  apply le_add_of_nonneg_right
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

open scoped ComplexConjugate

theorem projectedAreaBound (P : Cn n →L[ℝ] FaceSpace n) (q : Cn n →L[ℝ] ℝ)
    (h : ∀ x y : Cn n, (∑ a, ((conj (x a)) * y a).re) =
      (∑ i, P x i * P y i) + q x * q y)
    (F : BoundaryFace n) (t : FaceSpace n) :
    |(P.comp (fderiv ℝ F.param t)).det| ≤ faceArea F t := by
  let M := LinearMap.toMatrix' (P.comp (fderiv ℝ F.param t)).toLinearMap
  let b := fun j => q (faceFrame F t j)
  have he : (Matrix.of fun i j =>
      ∑ a, ((conj (faceFrame F t i a)) * faceFrame F t j a).re) =
      Mᵀ * M + replicateCol Unit b * replicateRow Unit b := by
    ext i j
    rw [Matrix.of_apply,h]
    simp only [Matrix.add_apply,Matrix.mul_apply,transpose_apply,replicateCol_apply,
      replicateRow_apply,Fintype.sum_unique]
    rfl
  unfold faceArea
  rw [he]
  have hm := gramMinorBound M b
  unfold M at hm
  rw [LinearMap.det_toMatrix'] at hm
  exact hm

theorem projectedContinuous (P : Cn n →L[ℝ] FaceSpace n) {F : BoundaryFace n}
    (hF : OutwardFace G F) :
    ContinuousOn (fun t => (P.comp (fderiv ℝ F.param t)).det) F.source :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (continuousOn_const.clm_comp (hF.2.1.continuousOn_fderiv_of_isOpen hF.1 le_rfl))

abbrev Axis (n : ℕ) := Fin n ⊕ Fin n
abbrev SplitIndex (n : ℕ) := Fin (n * 2 - 1) ⊕ Unit

def component (x : Cn n) : Axis n → ℝ := Sum.elim (fun j => (x j).re) (fun j => (x j).im)

def axisVector : Axis n → Cn n :=
  Sum.elim (fun j => Pi.single j 1) (fun j => Pi.single j Complex.I)

theorem component_axisVector (j i : Axis n) :
    component (axisVector j) i = if i = j then 1 else 0 := by
  cases j <;> cases i <;> simp [component,axisVector,Pi.single_apply] <;> split <;> simp_all

def coordinatesMeasurable (n : ℕ) : Cn n ≃ᵐ (Axis n → ℝ) :=
  ((realify n).trans (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis n => ℝ)).symm

theorem coordinates_preserve (n : ℕ) : MeasurePreserving (coordinatesMeasurable n) := by
  have h : MeasurePreserving (realify n) :=
    volume_preserving_pi (f := fun _ : Fin n => Complex.measurableEquivRealProd)
      (fun _ => Complex.volume_preserving_equiv_real_prod)
  exact (h.trans (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n))).trans
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Axis n => ℝ))

def splitMeasurable (σ : SplitIndex n ≃ Axis n) : Cn n ≃ᵐ FaceSpace n × ℝ :=
  (((coordinatesMeasurable n).trans (MeasurableEquiv.arrowCongr' σ.symm
    (MeasurableEquiv.refl ℝ))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : SplitIndex n => ℝ))).trans
      ((MeasurableEquiv.refl (FaceSpace n)).prodCongr (MeasurableEquiv.funUnique Unit ℝ))

theorem split_apply (σ : SplitIndex n ≃ Axis n) (x : Cn n) :
    splitMeasurable σ x =
      (fun i => component x (σ (.inl i)), component x (σ (.inr ()))) := by
  have h : coordinatesMeasurable n x = component x := by
    funext i; cases i <;> rfl
  change (fun i => coordinatesMeasurable n x (σ (.inl i)),
    coordinatesMeasurable n x (σ (.inr ()))) = _
  rw [h]

def splitCoordinates (σ : SplitIndex n ≃ Axis n) : Cn n ≃L[ℝ] FaceSpace n × ℝ :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (splitMeasurable σ).toEquiv
    map_add' := by
      intro x y
      have h (i : Axis n) : component (x + y) i = component x i + component y i := by
        cases i <;> rfl
      change splitMeasurable σ (x + y) = splitMeasurable σ x + splitMeasurable σ y
      simp only [split_apply,Prod.mk_add_mk,h]
      rfl
    map_smul' := by
      intro c x
      have h (i : Axis n) : component (c • x) i = c * component x i := by
        cases i <;> simp [component]
      change splitMeasurable σ (c • x) = c • splitMeasurable σ x
      simp only [split_apply,Prod.smul_mk,h]
      rfl }

theorem split_preserve (σ : SplitIndex n ≃ Axis n) :
    MeasurePreserving (splitCoordinates σ).symm volume volume := by
  have h : MeasurePreserving (splitMeasurable σ) := by
    have h₁ := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
    have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : SplitIndex n => ℝ)
    exact (((coordinates_preserve n).trans h₁).trans h₂).trans
      (e' := (MeasurableEquiv.refl (FaceSpace n)).prodCongr (MeasurableEquiv.funUnique Unit ℝ))
      ((MeasurePreserving.id volume).prod (volume_preserving_funUnique Unit ℝ))
  exact h.symm _

theorem split_inner (σ : SplitIndex n ≃ Axis n) (x y : Cn n) :
    (∑ a, ((conj (x a)) * y a).re) =
      (∑ i, (splitCoordinates σ x).1 i * (splitCoordinates σ y).1 i) +
      (splitCoordinates σ x).2 * (splitCoordinates σ y).2 := by
  have h := σ.sum_comp (fun i => component x i * component y i)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simp only [Fintype.sum_unique] at h
  change _ = (∑ i, (splitMeasurable σ x).1 i * (splitMeasurable σ y).1 i) +
    (splitMeasurable σ x).2 * (splitMeasurable σ y).2
  rw [split_apply,split_apply]
  refine Eq.trans ?_ h.symm
  simp [component,Complex.mul_re,Finset.sum_add_distrib]

theorem split_axis (σ : SplitIndex n ≃ Axis n) :
    (splitCoordinates σ).symm (0,1) = axisVector (σ (.inr ())) := by
  apply (splitCoordinates σ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change _ = splitMeasurable σ _
  simp [split_apply,component_axisVector,funext_iff]

def axisOrder (hn : 0 < n) (j : Axis n) : SplitIndex n ≃ Axis n :=
  let σ : SplitIndex n ≃ Axis n := Fintype.equivOfCardEq (by
    simp only [SplitIndex,Axis,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega)
  σ.trans (Equiv.swap (σ (.inr ())) j)

theorem axisOrder_last (hn : 0 < n) (j : Axis n) : axisOrder hn j (.inr ()) = j :=
  Equiv.swap_apply_left _ _

def dropAxis (σ : SplitIndex n ≃ Axis n) : Cn n →L[ℝ] FaceSpace n :=
  (ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp (splitCoordinates σ).toContinuousLinearMap

def projectedDet (σ : SplitIndex n ≃ Axis n) (F : BoundaryFace n) (t : FaceSpace n) : ℝ :=
  ((dropAxis σ).comp (fderiv ℝ F.param t)).det

theorem projectedDet_bound (σ : SplitIndex n ≃ Axis n) (F : BoundaryFace n) (t : FaceSpace n) :
    |projectedDet σ F t| ≤ faceArea F t :=
  projectedAreaBound (dropAxis σ)
    ((ContinuousLinearMap.snd ℝ (FaceSpace n) ℝ).comp (splitCoordinates σ).toContinuousLinearMap)
    (split_inner σ) F t

theorem projectedDet_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : SplitIndex n ≃ Axis n) (hb : Bornology.IsBounded G) {F : BoundaryFace n}
    (hF : OutwardFace G F) {f : Cn n → E} (hf : ContinuousOn f (closure G)) :
    IntegrableOn (fun t => projectedDet σ F t • f (F.param t)) F.source :=
  traceIntegrable hb hF hf (projectedContinuous (dropAxis σ) hF)
    (fun t _ => projectedDet_bound σ F t)

/-- Evaluation under an arbitrary real change of columns, including a
singular one. The two blocks of covectors both commute with real sums. -/
theorem evalForm_change {k : ℕ} (α : CoordForm n ℂ) (v : Fin k → Cn n)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    evalForm α (fun c => ∑ i, M i c • v i) = (M.det : ℂ) * evalForm α v := by
  unfold evalForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  split
  case isFalse => rw [mul_zero]
  case isTrue h =>
    let b := fun (r : Fin (I.card + J.card)) (x : Cn n) =>
      Fin.append (fun i => x (I.orderEmbOfFin rfl i))
        (fun j => conj (x (J.orderEmbOfFin rfl j))) r
    let B := fun (u : Fin k → Cn n) =>
      Matrix.of (fun (r c : Fin k) => b (Fin.cast h.symm r) (u c))
    have hrow (r : Fin (I.card + J.card)) (c : Fin k) :
        b r (∑ i, M i c • v i) = ∑ i, b r (v i) * (M i c : ℂ) := by
      induction r using Fin.addCases <;>
        simp [b,Finset.sum_apply,Complex.real_smul,mul_comm]
    have he : B (fun c => ∑ i, M i c • v i) = B v * Complex.ofRealHom.mapMatrix M := by
      ext r c : 1
      rw [Matrix.mul_apply]
      exact hrow _ _
    change (B (fun c => ∑ i, M i c • v i)).det * α I J =
      Complex.ofRealHom M.det * ((B v).det * α I J)
    rw [he,Matrix.det_mul,RingHom.map_det]
    ring

theorem changeFirst {k : ℕ} (α : CoordForm n ℂ) (v : Cn n)
    (u : Fin k → Cn n) (c : ℝ) (b : Fin k → ℝ) :
    evalForm α (Fin.cons (c • v + ∑ j, b j • u j) u) =
      (c : ℂ) * evalForm α (Fin.cons v u) := by
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
    Matrix.of fun i j => Fin.cases (Fin.cons (α := fun _ => ℝ) c b i) (fun l => if i = l.succ then 1 else 0) j
  have hM : M.det = c := by
    have hid : M.submatrix Fin.succ Fin.succ = 1 := by
      ext i j; simp [M,Matrix.one_apply]
    rw [det_succ_row_zero,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,hid,det_one,mul_one]
    simp [M,Ne.symm (Fin.succ_ne_zero _)]
  have hcol : (fun j => ∑ i, M i j • (Fin.cons (α := fun _ => Cn n) v u i : Cn n)) =
      Fin.cons (c • v + ∑ j, b j • u j) u := by
    funext j
    induction j using Fin.cases with
    | zero => simp [M,Fin.sum_univ_succ]
    | succ l => simp [M,ite_smul]
  have h := evalForm_change α (Fin.cons v u) M
  rwa [hcol,hM] at h

theorem transverseSign (ho : IsOpen G) {F : BoundaryFace n} (hf : OutwardFace G F)
    {t : FaceSpace n} (ht : t ∈ F.source) {r : Cn n → ℝ}
    (hr : DefinesBoundaryAt 1 G r (F.param t)) (w : Cn n)
    (hw : 0 < fderiv ℝ r (F.param t) w)
    (hpos : 0 < (evalForm (volumeForm n) (Fin.cons w (faceFrame F t))).re)
    (P : Cn n →L[ℝ] FaceSpace n) (v : Cn n)
    (hk : ∀ x, P x = 0 → ∃ c : ℝ, x = c • v)
    (hd : (P.comp (fderiv ℝ F.param t)).det ≠ 0) :
    (0 < (evalForm (volumeForm n) (Fin.cons v (faceFrame F t))).re ↔
      0 < fderiv ℝ r (F.param t) v) := by
  obtain ⟨b,hb⟩ := (LinearMap.equivOfDetNeZero
    (P.comp (fderiv ℝ F.param t)).toLinearMap hd).surjective (P w)
  change P (fderiv ℝ F.param t b) = P w at hb
  obtain ⟨c,hc⟩ := hk (w - fderiv ℝ F.param t b) (by rw [map_sub,hb,sub_self])
  have he : fderiv ℝ F.param t b = ∑ j, b j • faceFrame F t j := by
    unfold faceFrame
    simp only [← map_smul,← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [sub_eq_iff_eq_add.mp hc,map_add,map_smul,faceTangent ho hf ht hr,add_zero,
    smul_eq_mul] at hw
  rw [sub_eq_iff_eq_add.mp hc,he,changeFirst,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hpos
  rcases mul_pos_iff.mp hpos with h | h
  · exact iff_of_true h.2 (pos_of_mul_pos_right hw h.1.le)
  · exact iff_of_false h.2.not_gt (fun hp => (mul_neg_of_neg_of_pos h.1 hp).not_gt hw)

def splitFrame (e : Cn n ≃L[ℝ] FaceSpace n × ℝ) :
    Fin ((n * 2 - 1)+1) → Cn n :=
  Fin.cons (e.symm (0,1)) (fun j => e.symm (Pi.single j 1,0))

theorem evalOnSplit (e : Cn n ≃L[ℝ] FaceSpace n × ℝ) (F : BoundaryFace n) (t : FaceSpace n)
    (α : CoordForm n ℂ) :
    evalForm α (Fin.cons (e.symm (0,1)) (faceFrame F t)) =
    ((((ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp e.toContinuousLinearMap).comp
      (fderiv ℝ F.param t)).det : ℂ) * evalForm α (splitFrame e) := by
  let k := n * 2 - 1
  let u : Fin (k+1) → Cn n := Fin.cons (e.symm (0,1)) (faceFrame F t)
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Matrix.of fun i j =>
    Fin.cons (α := fun _ => ℝ) (e (u j)).2 (e (u j)).1 i
  have he : (fun c => ∑ i, M i c • splitFrame e i) = u := by
    funext c
    apply e.injective
    rw [Fin.sum_univ_succ,map_add,map_sum]
    simp only [M,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,splitFrame,map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    · simp [Prod.snd_sum]
  have hM : M.det = (((ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp
      e.toContinuousLinearMap).comp (fderiv ℝ F.param t)).det := by
    rw [det_succ_column_zero,Fin.sum_univ_succ]
    have hz (i : Fin k) : M i.succ 0 = 0 := by simp [M,u]
    have h0 : M 0 0 = 1 := by simp [M,u]
    simp only [hz,h0,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
      Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
    let L := ((ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp
      e.toContinuousLinearMap).comp (fderiv ℝ F.param t)
    have hsub : M.submatrix Fin.succ Fin.succ = LinearMap.toMatrix' L.toLinearMap := by
      ext i j
      simp only [Matrix.submatrix_apply,M,Matrix.of_apply,Fin.cons_succ,
        u,LinearMap.toMatrix'_apply]
      rfl
    rw [hsub,LinearMap.det_toMatrix']
  have h := evalForm_change α (splitFrame e) M
  rwa [he,hM] at h

private abbrev sz (n : ℕ) := (Finset.univ : Finset (Fin n)).card

private def idx (n : ℕ) : Fin (sz n) ≃ Fin n :=
  Equiv.ofBijective (Finset.univ.orderEmbOfFin rfl)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(Finset.univ.orderEmbOfFin rfl).injective,by simp [sz]⟩)

private def volMatrix {k : ℕ} (h : sz n + sz n = k) (u : Fin k → Cn n) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun r c => Fin.append (fun i => u c (idx n i))
    (fun j => conj (u c (idx n j))) (Fin.cast h.symm r)

private theorem evalVolume {k : ℕ} (h : sz n + sz n = k) (u : Fin k → Cn n) :
    evalForm (volumeForm n) u =
      (volMatrix h u).det * ((Complex.I / 2)^n * (-1 : ℂ)^(n.choose 2)) := by
  unfold evalForm
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
    · rw [dite_eq_left h]
      simp only [volumeForm,Pi.smul_apply,basisForm,and_self,ite_true,smul_eq_mul,mul_one]
      rfl
    · intro j _ hj
      simp [volumeForm,basisForm,hj]
  · intro i _ hi
    simp [volumeForm,basisForm,hi]

private def blockOrder {k : ℕ} (h : sz n + sz n = k) : Fin k ≃ Axis n :=
  ((finCongr h.symm).trans finSumFinEquiv.symm).trans (Equiv.sumCongr (idx n) (idx n))

private theorem blockDet {k : ℕ} (h : sz n + sz n = k) :
    (volMatrix h (axisVector ∘ blockOrder h)).det = (-2 * Complex.I)^n := by
  let e := finSumFinEquiv.trans (finCongr h)
  let M := volMatrix h (axisVector ∘ blockOrder h)
  have hv (i : Axis (sz n)) :
      blockOrder h (e i) = Equiv.sumCongr (idx n) (idx n) i := by
    change Equiv.sumCongr (idx n) (idx n) (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  have hcast (i : Axis (sz n)) : Fin.cast h.symm (e i) = finSumFinEquiv i := by
    change Fin.cast h.symm (Fin.cast h (finSumFinEquiv i)) = _
    exact Fin.ext rfl
  have he : M.submatrix e e = Matrix.fromBlocks 1
      (Complex.I • (1 : Matrix (Fin (sz n)) (Fin (sz n)) ℂ)) 1
      ((-Complex.I) • (1 : Matrix (Fin (sz n)) (Fin (sz n)) ℂ)) := by
    ext i j : 1
    cases i <;> cases j <;>
      simp only [Matrix.submatrix_apply,M,volMatrix,Matrix.of_apply,Function.comp_apply,hv,hcast] <;>
      first | rw [finSumFinEquiv_apply_left,Fin.append_left,Matrix.fromBlocks_apply₁₁] | rw [finSumFinEquiv_apply_left,Fin.append_left,Matrix.fromBlocks_apply₁₂] | rw [finSumFinEquiv_apply_right,Fin.append_right,Matrix.fromBlocks_apply₂₁] | rw [finSumFinEquiv_apply_right,Fin.append_right,Matrix.fromBlocks_apply₂₂]
    · rename_i i j
      change (Pi.single (idx n j) (1 : ℂ) : Cn n) (idx n i) = _
      by_cases hij : i = j
      · subst j; simp
      · rw [Pi.single_eq_of_ne ((idx n).injective.ne hij),Matrix.one_apply,ite_eq_right hij]
    · rename_i i j
      change (Pi.single (idx n j) Complex.I : Cn n) (idx n i) = _
      rw [Matrix.smul_apply]
      by_cases hij : i = j
      · subst j; simp
      · rw [Pi.single_eq_of_ne ((idx n).injective.ne hij),Matrix.one_apply,ite_eq_right hij]; simp
    · rename_i i j
      change conj ((Pi.single (idx n j) (1 : ℂ) : Cn n) (idx n i)) = _
      by_cases hij : i = j
      · subst j; simp
      · rw [Pi.single_eq_of_ne ((idx n).injective.ne hij),Matrix.one_apply,ite_eq_right hij]; simp
    · rename_i i j
      change conj ((Pi.single (idx n j) Complex.I : Cn n) (idx n i)) = _
      rw [Matrix.smul_apply]
      by_cases hij : i = j
      · subst j; simp
      · rw [Pi.single_eq_of_ne ((idx n).injective.ne hij),Matrix.one_apply,ite_eq_right hij]; simp
  rw [← det_submatrix_equiv_self e,show _ = _ from he,det_fromBlocks_one₁₁,Matrix.one_mul,
    ← sub_smul,Matrix.det_smul,det_one,mul_one]
  simp only [Fintype.card_fin,sz,Finset.card_univ]
  congr 1
  ring

private theorem volume_axis {k : ℕ} (τ : Fin k ≃ Axis n) (h : sz n + sz n = k) :
    evalForm (volumeForm n) (axisVector ∘ τ) =
      ((Equiv.Perm.sign (τ.trans (blockOrder h).symm) : ℤ) : ℂ) * (-1 : ℂ)^(n.choose 2) := by
  let π := τ.trans (blockOrder h).symm
  have he : volMatrix h (axisVector ∘ τ) =
      (volMatrix h (axisVector ∘ blockOrder h)).submatrix id π := by
    ext i j : 1
    simp [volMatrix,π]
  rw [evalVolume h,he,det_permute',blockDet]
  have hmul : (-2 * Complex.I)^n * (Complex.I / 2)^n = 1 := by
    rw [← mul_pow,show (-2 * Complex.I) * (Complex.I / 2) = 1 by
      linear_combination -Complex.I_sq,one_pow]
  rw [← mul_assoc, mul_assoc _ ((-2 * Complex.I)^n),hmul,mul_one]

theorem volume_axis_abs {k : ℕ} (τ : Fin k ≃ Axis n) :
    |(evalForm (volumeForm n) (axisVector ∘ τ)).re| = 1 := by
  have hk := Fintype.card_congr τ
  simp only [Axis,Fintype.card_sum,Fintype.card_fin] at hk
  have h : sz n + sz n = k := by simpa [sz] using hk.symm
  rw [volume_axis τ h]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (τ.trans (blockOrder h).symm)) with hs | hs <;>
    simp [hs,← Complex.ofReal_neg,← Complex.ofReal_one,← Complex.ofReal_pow]

def orderedIndex (k : ℕ) : Fin (k+1) ≃ Fin k ⊕ Unit where
  toFun := Fin.cases (.inr ()) Sum.inl
  invFun := Sum.elim Fin.succ (fun _ => 0)
  left_inv j := by induction j using Fin.cases <;> simp
  right_inv i := by cases i <;> simp

theorem split_volume_abs (σ : SplitIndex n ≃ Axis n) :
    |(evalForm (volumeForm n) (splitFrame (splitCoordinates σ))).re| = 1 := by
  have he : splitFrame (splitCoordinates σ) =
      axisVector ∘ ((orderedIndex (n*2-1)).trans σ) := by
    funext j
    induction j using Fin.cases with
    | zero =>
      rw [splitFrame,Fin.cons_zero,split_axis]
      rfl
    | succ i =>
      rw [splitFrame,Fin.cons_succ]
      apply (splitCoordinates σ).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change _ = splitMeasurable σ (axisVector (σ (.inl i)))
      rw [split_apply]
      apply Prod.ext
      · ext l
        simp [component_axisVector, Pi.single_apply]
      · simp [component_axisVector]
  rw [he]
  exact volume_axis_abs _

def normalComponent (v : Cn n) (F : BoundaryFace n) (t : FaceSpace n) : ℝ :=
  (evalForm (volumeForm n) (Fin.cons v (faceFrame F t))).re

theorem normalComponent_split (σ : SplitIndex n ≃ Axis n) (F : BoundaryFace n) (t : FaceSpace n) :
    normalComponent ((splitCoordinates σ).symm (0,1)) F t =
      projectedDet σ F t * (evalForm (volumeForm n) (splitFrame (splitCoordinates σ))).re := by
  unfold normalComponent
  rw [evalOnSplit,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem coordinateIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hn : 0 < n) (ho : IsOpen G) (hb : Bornology.IsBounded G) (hA : IsOutwardAtlas G A)
    (j : Axis n) {f d : Cn n → E} (hf : ContinuousOn f (closure G)) (hi : IntegrableOn d G)
    (hd : ∀ x ∈ G, ∃ D : Cn n →L[ℝ] E, HasFDerivAt f D x ∧ D (axisVector j) = d x) :
    (∀ i, IntegrableOn (fun t => normalComponent (axisVector j) (A.face i) t •
      f ((A.face i).param t)) (A.face i).source) ∧
    (∫ x in G, d x) = ∑ i, ∫ t in (A.face i).source,
      normalComponent (axisVector j) (A.face i) t • f ((A.face i).param t) := by
  let σ := axisOrder hn j
  let e := splitCoordinates σ
  have hev : e.symm (0,1) = axisVector j := by rw [split_axis,axisOrder_last]
  have habs (F : BoundaryFace n) (t : FaceSpace n) :
      |normalComponent (axisVector j) F t| = |projectedDet σ F t| := by
    rw [← hev,normalComponent_split,abs_mul,split_volume_abs,mul_one]
  refine directionalIntegral ho hb hA e (split_preserve σ) hf hi
    (by rw [hev]; exact hd) (normalComponent (axisVector j)) ?_
    (fun i t _ => (habs _ _).trans_le (projectedDet_bound σ _ _)) (fun i t _ => habs _ _) ?_
  · intro i
    rw [← hev]
    rw [funext (normalComponent_split σ (A.face i))]
    exact (projectedContinuous (dropAxis σ) (hA.1 i)).mul continuousOn_const
  intro i t ht r w hr hw hpos hne
  have hdet : (projectedDet σ (A.face i) t) ≠ 0 := by
    apply abs_ne_zero.mp
    rw [← habs]
    exact abs_ne_zero.mpr hne
  have hk : ∀ x, dropAxis σ x = 0 → ∃ c : ℝ, x = c • e.symm (0,1) := by
    intro x hx
    refine ⟨(e x).2, e.injective ?_⟩
    change (e x).1 = 0 at hx
    simp [map_smul,Prod.ext_iff,hx]
  rw [← hev]
  exact transverseSign ho (hA.1 i) ht hr w hw hpos (dropAxis σ) _ hk hdet

theorem normalComponent_sum {ι : Type} [Fintype ι] (hn : 0 < n)
    (a : ι → ℝ) (v : ι → Cn n) (F : BoundaryFace n) (t : FaceSpace n) :
    normalComponent (∑ j, a j • v j) F t =
      ∑ j, normalComponent (v j) F t * a j := by
  let k := n * 2 - 1
  have h : sz n + sz n = k+1 := by simp [sz,k]; omega
  let B := fun w : Cn n => volMatrix h (Fin.cons w (faceFrame F t))
  let z := ∑ j, a j • v j
  have hcol (r : Fin (k+1)) : B z r 0 = ∑ j, B (v j) r 0 * (a j : ℂ) := by
    simp only [B,volMatrix,Matrix.of_apply,Fin.cons_zero]
    generalize Fin.cast h.symm r = s
    induction s using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      simp only [z,Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.append_left,mul_comm]
    | right i =>
      rw [Fin.append_right]
      simp only [z,Finset.sum_apply,Pi.smul_apply,Complex.real_smul,map_sum,map_mul,Complex.conj_ofReal]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.append_right,mul_comm]
  have hd : (B z).det = ∑ j, (B (v j)).det * (a j : ℂ) := by
    simp only [det_succ_column_zero,Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    apply Finset.sum_congr rfl
    intro r _
    rw [hcol,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have he : (B z).submatrix r.succAbove Fin.succ =
        (B (v j)).submatrix r.succAbove Fin.succ := by
      ext l m : 1
      simp only [B,volMatrix,Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ]
    rw [he]
    ring
  simp only [normalComponent,evalVolume h]
  rw [hd,Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem expandAxes (v : Cn n) : ∑ j, component v j • axisVector j = v := by
  rw [Fintype.sum_sum_type]
  ext i
  all_goals simp [component,axisVector,Finset.sum_apply,Pi.single_apply,smul_ite]

def componentCLM (j : Axis n) : Cn n →L[ℝ] ℝ :=
  Sum.elim (fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i))
    (fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)) j

theorem componentCLM_apply (j : Axis n) (v : Cn n) : componentCLM j v = component v j := by
  cases j <;> rfl

theorem sumIntegrals {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ι → Cn n → E} {b : ι → Fin A.count → FaceSpace n → E}
    (hi : ∀ j, IntegrableOn (d j) G)
    (hb : ∀ j i, IntegrableOn (b j i) (A.face i).source)
    (he : ∀ j, (∫ x in G, d j x) = ∑ i, ∫ t in (A.face i).source, b j i t) :
    (∀ i, IntegrableOn (fun t => ∑ j, b j i t) (A.face i).source) ∧
    (∫ x in G, ∑ j, d j x) = ∑ i, ∫ t in (A.face i).source, ∑ j, b j i t := by
  refine ⟨fun i => integrable_finsetSum _ (fun j _ => hb j i),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.sum_congr rfl (fun j _ => he j),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hb j i)).symm

theorem divergence : Expected.divergence := by
  intro n hn G A ho hb hA X hx
  let d := fun (j : Axis n) x => component (fderiv ℝ X x (axisVector j)) j
  let b := fun (j : Axis n) (i : Fin A.count) t =>
    normalComponent (axisVector j) (A.face i) t • component (X ((A.face i).param t)) j
  have hi (j : Axis n) : IntegrableOn (d j) G := by
    obtain ⟨g,hg,he⟩ := derivativeExtension hx (axisVector j)
    have hc := (componentCLM j).continuous.comp_continuousOn hg
    refine ((hc.integrableOn_compact hb.isCompact_closure).mono_set subset_closure).congr_fun
      ?_ ho.measurableSet
    intro x hx'
    simp only [Function.comp_apply,he hx',componentCLM_apply,d]
  have hdir (j : Axis n) :
      (∀ i, IntegrableOn (b j i) (A.face i).source) ∧
      (∫ x in G, d j x) = ∑ i, ∫ t in (A.face i).source, b j i t := by
    apply coordinateIntegral hn ho hb hA j (f := fun x => component (X x) j) _ (hi j)
    · intro x h
      have hd := (hx.2.1.differentiableOn one_ne_zero x h).differentiableAt (ho.mem_nhds h)
      refine ⟨(componentCLM j).comp (fderiv ℝ X x),?_,componentCLM_apply j _⟩
      simp_rw [← componentCLM_apply]
      exact (componentCLM j).hasFDerivAt.comp x hd.hasFDerivAt
    · simp_rw [← componentCLM_apply]
      exact (componentCLM j).continuous.comp_continuousOn hx.1
  have hs := sumIntegrals (A := A) (b := b) hi (fun j => (hdir j).1) (fun j => (hdir j).2)
  have he (i : Fin A.count) (t : FaceSpace n) :
      (∑ j, b j i t) = normalComponent (X ((A.face i).param t)) (A.face i) t := by
    exact (normalComponent_sum hn (component (X ((A.face i).param t))) axisVector
      (A.face i) t).symm.trans (by rw [expandAxes])
  have hd (x : Cn n) : (∑ j, d j x) = ∑ j : Fin n,
      ((fderiv ℝ X x (Pi.single j 1) j).re +
       (fderiv ℝ X x (Pi.single j Complex.I) j).im) := by
    rw [Fintype.sum_sum_type,Finset.sum_add_distrib]
    rfl
  simp_rw [he,hd] at hs
  exact ⟨divergenceIntegrable ho hb hx,hs⟩
private def pairs (n : ℕ) : Fin n × Fin 2 ≃ Axis n where
  toFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv p := by rcases p with ⟨i,j⟩; fin_cases j <;> rfl
  right_inv j := by cases j <;> rfl

private theorem idx_val (j : Fin (sz n)) : (idx n j).val = j.val := by
  have e : sz n = n := by simp [sz]
  have h := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) rfl
    (f := Fin.cast e) (fun i => Finset.mem_univ _) (Fin.cast_strictMono e)
  exact congrArg Fin.val (congrFun h.symm j)

private theorem shuffleSign (π : Equiv.Perm (Fin (n*2)))
    (h0 : ∀ i : Fin n, (π (finProdFinEquiv (i,0))).val = i.val)
    (h1 : ∀ i : Fin n, (π (finProdFinEquiv (i,1))).val = n+i.val) :
    π.sign = (-1 : ℤˣ)^(n.choose 2) := by
  let f := fun j i => if i < j then (if π i < π j then (1 : ℤˣ) else -1) else 1
  have h (j : Fin (n*2)) : (∏ i ∈ Finset.Iio j, if π i < π j then (1 : ℤˣ) else -1) =
      ∏ i, f j i := by
    rw [← show Finset.univ.filter (· < j) = Finset.Iio j by ext; simp,Finset.prod_filter]
  have hp (j) : (∏ i, f j i) = ∏ i : Fin n, f j (finProdFinEquiv (i,0)) *
      f j (finProdFinEquiv (i,1)) := by
    rw [← (finProdFinEquiv (m := n) (n := 2)).prod_comp (f j),Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_two _
  have hval (i j : Fin n) :
      (finProdFinEquiv (i,(0 : Fin 2))).val = 2*i.val ∧
      (finProdFinEquiv (j,(1 : Fin 2))).val = 1+2*j.val := ⟨Nat.zero_add _,rfl⟩
  have hpair (j i : Fin n) :
      f (finProdFinEquiv (j,0)) (finProdFinEquiv (i,0)) *
      f (finProdFinEquiv (j,0)) (finProdFinEquiv (i,1)) =
        if i < j then (-1 : ℤˣ) else 1 := by
    simp only [f,Fin.lt_def,h0,h1,(hval i i).1,(hval i i).2,(hval j j).1]
    split_ifs <;> first | omega | simp
  have hodd (j i : Fin n) :
      f (finProdFinEquiv (j,1)) (finProdFinEquiv (i,0)) *
      f (finProdFinEquiv (j,1)) (finProdFinEquiv (i,1)) = 1 := by
    simp only [f,Fin.lt_def,h0,h1,(hval i i).1,(hval i i).2,(hval j j).2]
    split_ifs <;> first | omega | simp
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  simp_rw [h]
  rw [← (finProdFinEquiv (m := n) (n := 2)).prod_comp (fun j => ∏ i, f j i),
    Fintype.prod_prod_type]
  have hcard (j : Fin n) : (Finset.univ.filter (· < j)).card = j.val := by
    rw [show Finset.univ.filter (· < j) = Finset.Iio j by ext; simp,Fin.card_Iio]
  simp_rw [Fin.prod_univ_two,hp,hpair,hodd,Finset.prod_const_one,mul_one,
    ← Finset.prod_filter,Finset.prod_const,hcard]
  rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => i),
    Finset.sum_range_id,Nat.choose_two_right]

theorem topVolume (n : ℕ) : topEvaluation (volumeForm n) = 1 := by
  have h : sz n + sz n = n*2 := by simp [sz,mul_two]
  let τ := (finProdFinEquiv (m := n) (n := 2)).symm.trans (pairs n)
  have he : euclideanFrame n = axisVector ∘ τ := by
    funext j
    obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp only [euclideanFrame,τ,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    fin_cases l <;> rfl
  let π := τ.trans (blockOrder h).symm
  have hval (i : Fin n) : ((idx n).symm i).val = i.val := by
    rw [← idx_val ((idx n).symm i),Equiv.apply_symm_apply]
  have h0 (i : Fin n) : (π (finProdFinEquiv (i,0))).val = i.val := by
    change ((blockOrder h).symm (pairs n (finProdFinEquiv.symm (finProdFinEquiv (i,0))))).val = _
    rw [Equiv.symm_apply_apply]
    exact hval i
  have h1 (i : Fin n) : (π (finProdFinEquiv (i,1))).val = n+i.val := by
    change ((blockOrder h).symm (pairs n (finProdFinEquiv.symm (finProdFinEquiv (i,1))))).val = _
    rw [Equiv.symm_apply_apply]
    change sz n + ((idx n).symm i).val = _
    rw [hval]; simp [sz]
  unfold topEvaluation
  rw [he,volume_axis τ h,shuffleSign _ h0 h1]
  rw [Units.val_pow_eq_pow_val,Int.cast_pow,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

open Finset
private abbrev coeffV (n : ℕ) := (Complex.I / 2)^n * (-1 : ℂ)^(n.choose 2)

private theorem topCoeff (a : CoordForm n ℂ) :
    topEvaluation a = (coeffV n)⁻¹ * a Finset.univ Finset.univ := by
  have h : sz n + sz n = n*2 := by simp [sz,mul_two]
  have hd := evalVolume h (euclideanFrame n)
  rw [show evalForm (volumeForm n) (euclideanFrame n) = 1 from topVolume n] at hd
  have he : (volMatrix h (euclideanFrame n)).det = (coeffV n)⁻¹ :=
    eq_inv_of_mul_eq_one_left hd.symm
  unfold topEvaluation evalForm
  rw [sum_eq_single_of_mem Finset.univ (mem_univ _)]
  · rw [sum_eq_single_of_mem Finset.univ (mem_univ _)]
    · rw [dite_eq_left h,← he]; rfl
    · intro J _ hJ
      have hlt := Finset.card_lt_card (ssubset_univ_iff.mpr hJ)
      rw [dite_eq_right (by simp only [card_univ,Fintype.card_fin] at *; omega)]
  · intro I _ hI
    apply sum_eq_zero
    intro J _
    have hlt := Finset.card_lt_card (ssubset_univ_iff.mpr hI)
    have hle := card_le_univ J
    rw [dite_eq_right (by simp only [card_univ,Fintype.card_fin] at *; omega)]

private def missing (i : Axis n) : Finset (Fin n) × Finset (Fin n) :=
  Sum.elim (fun j => ({j}ᶜ,Finset.univ)) (fun j => (Finset.univ,{j}ᶜ)) i

private theorem missing_card (i : Axis n) :
    (missing i).1.card + (missing i).2.card = n*2-1 := by
  cases i <;> simp [missing,card_compl] <;> omega

private theorem missing_sum (hn : 0 < n) (f : Finset (Fin n) → Finset (Fin n) → ℂ)
    (hf : ∀ I J, I.card + J.card ≠ n*2-1 → f I J = 0) :
    (∑ I, ∑ J, f I J) = ∑ i : Axis n, f (missing i).1 (missing i).2 := by
  let p := fun x : Finset (Fin n) × Finset (Fin n) => x.1.card+x.2.card = n*2-1
  let F := fun x : Finset (Fin n) × Finset (Fin n) => f x.1 x.2
  have he : (∑ I, ∑ J, f I J) = ∑ x ∈ Finset.univ.filter p, F x := by
    rw [← Fintype.sum_prod_type' f]
    exact (sum_subset (filter_subset p Finset.univ) (fun x hx h =>
      hf _ _ (fun m => h (mem_filter.mpr ⟨hx,m⟩)))).symm
  rw [he,eq_comm]
  refine sum_bij (fun i _ => missing i) (fun i _ => mem_filter.mpr ⟨mem_univ _,missing_card i⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ e
    cases i <;> cases j <;> simp [missing] at e ⊢ <;> aesop
  · rintro ⟨I,J⟩ h
    have hcard : I.card+J.card = n*2-1 := (mem_filter.mp h).2
    have hi := card_le_univ I
    have hj := card_le_univ J
    simp only [Fintype.card_fin] at hi hj
    by_cases hI : I.card = n
    · obtain ⟨j,he⟩ := card_eq_one.mp (show Jᶜ.card = 1 by
        rw [card_compl,Fintype.card_fin];omega)
      refine ⟨.inr j,mem_univ _,?_⟩
      change (Finset.univ,({j} : Finset (Fin n))ᶜ) = _
      rw [← he,compl_compl,eq_univ_of_card I (by simpa using hI)]
    · obtain ⟨i,he⟩ := card_eq_one.mp (show Iᶜ.card = 1 by
        rw [card_compl,Fintype.card_fin];omega)
      refine ⟨.inl i,mem_univ _,?_⟩
      change (({i} : Finset (Fin n))ᶜ,Finset.univ) = _
      rw [← he,compl_compl,eq_univ_of_card J (by rw [Fintype.card_fin];omega)]

private abbrev dimF (n : ℕ) := n * 2 - 1
private theorem totalDim (hn : 0 < n) : sz n + sz n = dimF n + 1 := by
  simp [dimF,sz]; omega

private def rowIndex (hn : 0 < n) := (blockOrder (totalDim hn)).symm

private theorem rowIndex_l (hn : 0 < n) (i : Fin n) :
    (rowIndex hn (.inl i)).val = i.val := by
  change ((idx n).symm i).val = _
  rw [← idx_val ((idx n).symm i),Equiv.apply_symm_apply]

private theorem rowIndex_r (hn : 0 < n) (i : Fin n) :
    (rowIndex hn (.inr i)).val = n + i.val := by
  change sz n + ((idx n).symm i).val = _
  rw [← idx_val ((idx n).symm i),Equiv.apply_symm_apply]
  simp [sz]

private def covector (x : Cn n) : Axis n → ℂ := Sum.elim x (fun i => conj (x i))

private theorem volEntry (hn : 0 < n) (u : Fin (dimF n + 1) → Cn n) (j : Axis n) (c) :
    volMatrix (totalDim hn) u (rowIndex hn j) c = covector (u c) j := by
  cases j with
  | inl i =>
    have he : Fin.cast (totalDim hn).symm (rowIndex hn (.inl i)) =
        Fin.castAdd (sz n) ((idx n).symm i) := Fin.ext rfl
    unfold volMatrix
    rw [Matrix.of_apply,he,Fin.append_left,Equiv.apply_symm_apply]
    rfl
  | inr i =>
    have he : Fin.cast (totalDim hn).symm (rowIndex hn (.inr i)) =
        Fin.natAdd (sz n) ((idx n).symm i) := Fin.ext rfl
    unfold volMatrix
    rw [Matrix.of_apply,he,Fin.append_right,Equiv.apply_symm_apply]
    rfl

private theorem missingIndex {i : Fin n}
    (a : Fin (({i}ᶜ : Finset (Fin n)).card)) :
    ((({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl) a).val =
      if a.val < i.val then a.val else a.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Finset.orderEmbOfFin_compl_singleton_apply]
    split
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by assumption)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt (by assumption))]
      rfl

private theorem skip_val {m : ℕ} (i : Fin (m+1)) (a : Fin m) :
    (i.succAbove a).val = if a.val < i.val then a.val else a.val + 1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by assumption)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt (by assumption))]; rfl

private theorem skipLeft (hn : 0 < n) (i : Axis n) (a : Fin (missing i).1.card) :
    (rowIndex hn i).succAbove
        (Fin.cast (missing_card i) (Fin.castAdd (missing i).2.card a)) =
      rowIndex hn (.inl ((missing i).1.orderEmbOfFin rfl a)) := by
  apply Fin.ext
  rw [skip_val,rowIndex_l]
  cases i with
  | inl j =>
    rw [rowIndex_l]
    exact (missingIndex (i := j) a).symm
  | inr j =>
    rw [rowIndex_r]
    change Fin (sz n) at a
    change (if a.val < n + j.val then a.val else a.val + 1) = (idx n a).val
    rw [idx_val,ite_eq_left]
    have ha : a.val < n := by simpa [missing] using a.isLt
    omega

private theorem skipRight (hn : 0 < n) (i : Axis n) (a : Fin (missing i).2.card) :
    (rowIndex hn i).succAbove
        (Fin.cast (missing_card i) (Fin.natAdd (missing i).1.card a)) =
      rowIndex hn (.inr ((missing i).2.orderEmbOfFin rfl a)) := by
  apply Fin.ext
  rw [skip_val,rowIndex_r]
  cases i with
  | inl j =>
    rw [rowIndex_l]
    change Fin (sz n) at a
    change (if ({j}ᶜ : Finset (Fin n)).card + a.val < j.val then
      ({j}ᶜ : Finset (Fin n)).card + a.val else ({j}ᶜ : Finset (Fin n)).card + a.val + 1)
        = n + (idx n a).val
    rw [idx_val,card_compl,Finset.card_singleton,Fintype.card_fin]
    split <;> omega
  | inr j =>
    rw [rowIndex_r]
    change Fin (({j}ᶜ : Finset (Fin n)).card) at a
    change (if sz n + a.val < n + j.val then sz n + a.val else sz n + a.val + 1) =
      n + ((({j}ᶜ : Finset (Fin n)).orderEmbOfFin rfl) a).val
    rw [missingIndex,show sz n = n by simp [sz]]
    split_ifs <;> omega

private def minorMatrix (hn : 0 < n) (u : Fin (dimF n) → Cn n) (j : Axis n) :=
  (volMatrix (totalDim hn) (Fin.cons 0 u)).submatrix (rowIndex hn j).succAbove Fin.succ

private theorem minorEntry (hn : 0 < n) (u : Fin (dimF n) → Cn n) (i : Axis n)
    (r c : Fin (dimF n)) :
    minorMatrix hn u i r c =
      Fin.append (fun a => u c ((missing i).1.orderEmbOfFin rfl a))
        (fun b => conj (u c ((missing i).2.orderEmbOfFin rfl b)))
          (Fin.cast (missing_card i).symm r) := by
  let e := finCongr (missing_card i)
  obtain ⟨k,rfl⟩ := e.surjective r
  have h : Fin.cast (missing_card i).symm (e k) = k := Fin.ext rfl
  rw [h,minorMatrix,Matrix.submatrix_apply]
  induction k using Fin.addCases with
  | left a =>
    rw [Fin.append_left]
    unfold e
    rw [finCongr_apply,skipLeft,volEntry]
    simp [covector]
  | right b =>
    rw [Fin.append_right]
    unfold e
    rw [finCongr_apply,skipRight,volEntry]
    simp [covector]

private theorem evalMinor (hn : 0 < n) (a : CoordForm n ℂ) (u : Fin (dimF n) → Cn n) :
    evalForm a u = ∑ i : Axis n, (minorMatrix hn u i).det *
      a (missing i).1 (missing i).2 := by
  unfold evalForm
  rw [missing_sum hn]
  · apply Finset.sum_congr rfl
    intro i _
    rw [dite_eq_left (missing_card i),smul_eq_mul]
    congr 2
    ext r c : 1
    exact (minorEntry hn u i r c).symm
  · intro I J h
    rw [dite_eq_right h]

private theorem normalComplex (hn : 0 < n) (j : Axis n) (F : BoundaryFace n) (t : FaceSpace n) :
    (normalComponent (axisVector j) F t : ℂ) =
      evalForm (volumeForm n) (Fin.cons (axisVector j) (faceFrame F t)) := by
  let σ := axisOrder hn j
  have hev : (splitCoordinates σ).symm (0,1) = axisVector j := by rw [split_axis,axisOrder_last]
  have he : splitFrame (splitCoordinates σ) =
      axisVector ∘ ((orderedIndex (n*2-1)).trans σ) := by
    funext l
    induction l using Fin.cases with
    | zero =>
      rw [splitFrame,Fin.cons_zero,split_axis]
      rfl
    | succ i =>
      rw [splitFrame,Fin.cons_succ]
      apply (splitCoordinates σ).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change _ = splitMeasurable σ (axisVector (σ (.inl i)))
      rw [split_apply]
      apply Prod.ext
      · ext l
        simp [component_axisVector, Pi.single_apply]
      · simp [component_axisVector]
  unfold normalComponent
  rw [← hev,evalOnSplit,he,volume_axis _ (totalDim hn)]
  simp [← Complex.ofReal_neg,← Complex.ofReal_one,← Complex.ofReal_pow,
    ← Complex.ofReal_intCast,← Complex.ofReal_mul]

private theorem volumeExpansion (hn : 0 < n) (v : Cn n) (u : Fin (dimF n) → Cn n) :
    evalForm (volumeForm n) (Fin.cons v u) =
      (∑ i : Axis n, (-1 : ℂ) ^ (rowIndex hn i).val * covector v i *
        (minorMatrix hn u i).det) * coeffV n := by
  rw [evalVolume (totalDim hn),det_succ_column_zero,← (rowIndex hn).sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [volEntry,Fin.cons_zero]
  have he : (volMatrix (totalDim hn) (Fin.cons v u)).submatrix (rowIndex hn i).succAbove
      Fin.succ = minorMatrix hn u i := by
    ext a b : 1
    simp only [Matrix.submatrix_apply,minorMatrix,volMatrix,Matrix.of_apply,Fin.cons_succ]
  rw [he]

private def signAt (hn : 0 < n) (i : Axis n) := (-1 : ℂ) ^ (rowIndex hn i).val

private theorem normalPair (hn : 0 < n) (j : Fin n) (c : ℂ) (hc : c = 1 ∨ c = Complex.I) (F : BoundaryFace n)
    (t : FaceSpace n) :
    (normalComponent (Pi.single j c) F t : ℂ) =
      (signAt hn (.inl j) * c * (minorMatrix hn (faceFrame F t) (.inl j)).det +
       signAt hn (.inr j) * conj c * (minorMatrix hn (faceFrame F t) (.inr j)).det)
        * coeffV n := by
  have h : evalForm (volumeForm n) (Fin.cons (Pi.single j c) (faceFrame F t)) =
      (signAt hn (.inl j) * c * (minorMatrix hn (faceFrame F t) (.inl j)).det +
       signAt hn (.inr j) * conj c * (minorMatrix hn (faceFrame F t) (.inr j)).det)
        * coeffV n := by
    rw [volumeExpansion hn,Fintype.sum_sum_type]
    congr 2
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [covector,signAt]
      · intro i _ hij; simp [covector,Pi.single_eq_of_ne hij]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [covector,signAt]
      · intro i _ hij; simp [covector,Pi.single_eq_of_ne hij]
  rw [← h]
  rcases hc with rfl | rfl
  · exact normalComplex hn (.inl j) F t
  · exact normalComplex hn (.inr j) F t

private def rot (i : Axis n) : ℂ := Sum.elim (fun _ => -Complex.I) (fun _ => Complex.I) i
private def base (i : Axis n) : Fin n := Sum.elim id id i

private theorem minorFormula (hn : 0 < n) (i : Axis n) (F : BoundaryFace n) (t : FaceSpace n) :
    (minorMatrix hn (faceFrame F t) i).det =
      ((coeffV n)⁻¹ * signAt hn i / 2) *
      ((normalComponent (axisVector (.inl (base i))) F t : ℂ) +
       rot i * (normalComponent (axisVector (.inr (base i))) F t : ℂ)) := by
  have hc : coeffV n ≠ 0 := mul_ne_zero (pow_ne_zero _ (div_ne_zero Complex.I_ne_zero (by norm_num)))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hs : signAt hn i * signAt hn i = 1 := by
    unfold signAt
    rw [← mul_pow, neg_mul_neg,one_mul,one_pow]
  have hpair :
      (normalComponent (axisVector (.inl (base i))) F t : ℂ) +
       rot i * (normalComponent (axisVector (.inr (base i))) F t : ℂ) =
       2 * signAt hn i * (minorMatrix hn (faceFrame F t) i).det * coeffV n := by
    rw [show axisVector (.inl (base i)) = Pi.single (base i) 1 from rfl,
        show axisVector (.inr (base i)) = Pi.single (base i) Complex.I from rfl,
        normalPair hn _ _ (.inl rfl),normalPair hn _ _ (.inr rfl),map_one,Complex.conj_I]
    cases i with
    | inl j =>
      simp only [base,rot,id_eq,Sum.elim_inl]
      generalize signAt hn (.inl j) = A' 
      generalize signAt hn (.inr j) = B'
      generalize (minorMatrix hn (faceFrame F t) (.inl j)).det = X
      generalize (minorMatrix hn (faceFrame F t) (.inr j)).det = Y
      linear_combination (B' * Y - A' * X) * coeffV n * Complex.I_sq
    | inr j =>
      simp only [base,rot,id_eq,Sum.elim_inr]
      generalize signAt hn (.inl j) = A'
      generalize signAt hn (.inr j) = B'
      generalize (minorMatrix hn (faceFrame F t) (.inl j)).det = X
      generalize (minorMatrix hn (faceFrame F t) (.inr j)).det = Y
      linear_combination (A' * X - B' * Y) * coeffV n * Complex.I_sq
  rw [hpair]
  field_simp
  linear_combination -(minorMatrix hn (faceFrame F t) i).det * hs

private def coefficient (α : FunctionForm n) (i : Axis n) :=
  α (missing i).1 (missing i).2

private def bulkTerm (hn : 0 < n) (α : FunctionForm n) (i : Axis n) (z : Cn n) :=
  ((coeffV n)⁻¹ * signAt hn i / 2) *
    (partialX (base i) (coefficient α i) z + rot i * partialY (base i) (coefficient α i) z)

private theorem derivativeFormula (hn : 0 < n) (α : FunctionForm n) (z : Cn n) :
    topEvaluation (fun I J => formD α I J z) = ∑ i, bulkTerm hn α i z := by
  have hsign (j : Fin n) : FormCalculus.rankSign j Finset.univ = (-1 : ℂ)^j.val := by
    unfold FormCalculus.rankSign
    rw [show Finset.univ.filter (· < j) = Finset.Iio j by ext; simp,Fin.card_Iio]
  rw [topCoeff,FormCalculus.formD_split,Fintype.sum_sum_type]
  simp only [formDel,formDelBar,formDerivative,Pi.add_apply,Finset.sum_apply,
    FormCalculus.createZ, FormCalculus.createBar,Finset.mem_univ,ite_true,hsign,
    Pi.smul_apply,smul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [bulkTerm,signAt,rowIndex_l,base,rot,id_eq,coefficient,missing,Sum.elim_inl,
      Finset.erase_eq,Finset.compl_eq_univ_sdiff,partialZ]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    simp only [bulkTerm,signAt,rowIndex_r,base,rot,id_eq,coefficient,missing,Sum.elim_inr,
      Finset.erase_eq,Finset.compl_eq_univ_sdiff,partialZBar,pow_add]
    ring

private def boundaryTerm (hn : 0 < n) (α : FunctionForm n) (i : Axis n)
    (F : BoundaryFace n) (t : FaceSpace n) :=
  (minorMatrix hn (faceFrame F t) i).det * coefficient α i (F.param t)

private theorem combineDirections {a b : Cn n → ℂ}
    {u v : Fin A.count → FaceSpace n → ℂ} (c r : ℂ)
    (ha : IntegrableOn a G) (hb : IntegrableOn b G)
    (hu : ∀ i, IntegrableOn (u i) (A.face i).source)
    (hv : ∀ i, IntegrableOn (v i) (A.face i).source)
    (he : (∫ x in G, a x) = ∑ i, ∫ t in (A.face i).source, u i t)
    (hf : (∫ x in G, b x) = ∑ i, ∫ t in (A.face i).source, v i t) :
    IntegrableOn (fun x => c * (a x + r * b x)) G ∧
    (∀ i, IntegrableOn (fun t => c * (u i t + r * v i t)) (A.face i).source) ∧
    (∫ x in G, c * (a x + r * b x)) =
      ∑ i, ∫ t in (A.face i).source, c * (u i t + r * v i t) := by
  refine ⟨(ha.add (hb.const_mul r)).const_mul c,
    fun i => ((hu i).add ((hv i).const_mul r)).const_mul c,?_⟩
  rw [integral_const_mul,integral_add ha (hb.const_mul r),integral_const_mul,he,hf,
    Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_add (hu i) ((hv i).const_mul r),integral_const_mul]

private theorem termIntegral (hn : 0 < n) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hA : IsOutwardAtlas G A) (α : FunctionForm n) (hα : FormUpToClosure 1 G α)
    (i : Axis n) :
    IntegrableOn (bulkTerm hn α i) G ∧
    (∀ l, IntegrableOn (boundaryTerm hn α i (A.face l)) (A.face l).source) ∧
    (∫ x in G, bulkTerm hn α i x) =
      ∑ l, ∫ t in (A.face l).source, boundaryTerm hn α i (A.face l) t := by
  let f := coefficient α i
  have hf : C1UpToClosure G f := hα _ _
  let u := fun (j : Axis n) (l : Fin A.count) t =>
    normalComponent (axisVector j) (A.face l) t • f ((A.face l).param t)
  let d := fun j x => lineDeriv ℝ f x (axisVector j)
  have hi := fun j => partialIntegrable ho hb hf (axisVector j)
  have hdir (j : Axis n) :
      (∀ l, IntegrableOn (u j l) (A.face l).source) ∧
      (∫ x in G, d j x) = ∑ l, ∫ t in (A.face l).source, u j l t := by
    refine coordinateIntegral hn ho hb hA j hf.1 (hi j) ?_
    intro x hx
    have h := (hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt (ho.mem_nhds hx)
    exact ⟨_,h.hasFDerivAt,h.lineDeriv_eq_fderiv.symm⟩
  let j := base i
  let c := (coeffV n)⁻¹ * signAt hn i / 2
  have he (l : Fin A.count) : boundaryTerm hn α i (A.face l) =
      fun t => c * (u (.inl j) l t + rot i * u (.inr j) l t) := by
    funext t
    unfold boundaryTerm
    rw [minorFormula]
    simp only [u,Complex.real_smul,f,j,c]
    ring
  simp_rw [he]
  exact combineDirections (A := A) (u := u (.inl j)) (v := u (.inr j)) c (rot i)
    (hi (.inl j)) (hi (.inr j)) (hdir (.inl j)).1 (hdir (.inr j)).1
    (hdir (.inl j)).2 (hdir (.inr j)).2

theorem stokes : Expected.stokes := by
  intro n hn G A ho hb hA α hα
  have h := termIntegral hn ho hb hA α hα
  have hs := sumIntegrals (A := A) (d := bulkTerm hn α)
    (b := fun i l => boundaryTerm hn α i (A.face l))
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2)
  have he (F : BoundaryFace n) : facePullback F α = fun t => ∑ i, boundaryTerm hn α i F t := by
    funext t
    exact evalMinor hn (fun I J => α I J (F.param t)) (faceFrame F t)
  refine ⟨stokesIntegrable ho hb hα,?_,?_⟩
  · intro i
    rw [he]
    exact hs.1 i
  · unfold boundaryIntegral
    simp only [he,derivativeFormula hn,lebesgueVolume]
    exact hs.2

end FourVolumes.AN05.RealStokes
