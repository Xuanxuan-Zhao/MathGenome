import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompositionEdges
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompositionBlocks
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Composition.Dyadic
open Matching FioLimits Shells
open private boundedJets delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
variable {x y w n k : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}

private lemma sp (i) : 0 < scale i := by unfold scale; positivity

private structure Reg (f : E x × E y → ℂ) : Prop where
  sm : ContDiff ℝ ∞ f
  cp : HasCompactSupport f

private def dir (v : E x) (f : E x × E y → ℂ) (z : E x × E y) :=
  fderiv ℝ f z (v,0)

private lemma dirSupp {f : E x × E y → ℂ} (v : E x) :
    tsupport (dir v f) ⊆ tsupport f := by
  refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ)
  apply closure_mono
  intro z hz e
  exact hz (by simp [dir,show fderiv ℝ f z = 0 from e])

private lemma Reg.der {f : E x × E y → ℂ} (h : Reg f) (v : E x) : Reg (dir v f) :=
  ⟨(h.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    h.cp.of_isClosed_subset (isClosed_tsupport _) (dirSupp v)⟩

private def pairFn (f : E x × E y → ℂ) (g : E w × E y → ℂ)
    (p : (E x × E w) × E y) := f (p.1.1,p.2) * g (p.1.2,p.2)

private def conv (f : E x × E y → ℂ) (g : E w × E y → ℂ) :=
  integrate volume (pairFn f g)

variable {f : E x × E y → ℂ} {g : E w × E y → ℂ}

private lemma pairSm (hf : Reg f) (hg : Reg g) : ContDiff ℝ ∞ (pairFn f g) :=
  (hf.sm.comp (contDiff_fst.fst.prodMk contDiff_snd)).mul
    (hg.sm.comp (contDiff_fst.snd.prodMk contDiff_snd))

private lemma pairCp (hf : Reg f) (hg : Reg g) : HasCompactSupport (pairFn f g) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((hf.cp.isCompact.prod hg.cp.isCompact).image
      (show Continuous (fun p : (E x × E y) × E w × E y => ((p.1.1,p.2.1),p.1.2)) by fun_prop))
  intro p hp
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (show f (_,_) * g (_,_) ≠ 0 from hp)
  exact ⟨((p.1.1,p.2),(p.1.2,p.2)),⟨subset_tsupport _ a,subset_tsupport _ b⟩,rfl⟩

private lemma convSm (hf : Reg f) (hg : Reg g) : ContDiff ℝ ∞ (conv f g) :=
  integrateSmooth volume (pairSm hf hg) (pairCp hf hg)

private lemma convDer (hf : Reg f) (hg : Reg g) (v : E x × E w) :
    (fun z => fderiv ℝ (conv f g) z v) = conv (dir v.1 f) g + conv f (dir v.2 g) := by
  have h := pairSm hf hg
  have c := pairCp hf hg
  have hc : HasCompactSupport (dx (pairFn f g)) :=
    c.of_isClosed_subset (isClosed_tsupport _) dxSupp
  funext z
  unfold conv
  rw [(integrateDeriv volume h c z).fderiv,Pi.add_apply,integrate,integrate,integrate,
    ContinuousLinearMap.integral_apply (sliceInt volume (dxSmooth h).continuous hc z),
    ← integral_add (sliceInt volume (pairSm (hf.der _) hg).continuous (pairCp (hf.der _) hg) z)
      (sliceInt volume (pairSm hf (hg.der _)).continuous (pairCp hf (hg.der _)) z)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  let A : (E x × E w) × E y →L[ℝ] E x × E y :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  let B : (E x × E w) × E y →L[ℝ] E w × E y :=
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have e := (((hf.sm.differentiable (by simp) (A (z,t))).hasFDerivAt.comp (z,t)
    A.hasFDerivAt).mul (((hg.sm.differentiable (by simp) (B (z,t))).hasFDerivAt.comp
      (z,t) B.hasFDerivAt))).fderiv
  change fderiv ℝ (f ∘ ⇑A * g ∘ ⇑B) (z,t) (v,0) = _
  rw [e]
  simp [A,B,pairFn,dir,mul_comm,add_comm]

private def Inside (V : Opens (E y)) (g : E w × E y → ℂ) :=
  ∀ p ∈ tsupport g, p.2 ∈ V

private def Slice (V : Opens (E y)) (w : ℕ) (K : ℕ → E x × E y → ℂ) :=
  ∀ g : E w × E y → ℂ, Reg g → Inside V g → ∀ j : ℕ, ∃ C : ℝ, ∀ i a b,
    ‖iteratedFDeriv ℝ j (fun t => conv (K i) g (t,b)) a‖ ≤ C * scale i

private lemma sliceDer {K : ℕ → E x × E y → ℂ} (hk : ∀ i, Reg (K i))
    (h : Slice V w K) (v : E x) : Slice V w (fun i => dir v (K i)) := by
  intro g hg hs j
  obtain ⟨C,hC⟩ := h g hg hs (j+1)
  refine ⟨‖v‖ * C, fun i a b => ?_⟩
  let F := fun t => conv (K i) g (t,b)
  have sm : ContDiff ℝ ∞ F := (convSm (hk i) hg).comp (contDiff_id.prodMk contDiff_const)
  have e : (fun t => conv (dir v (K i)) g (t,b)) = fun t => fderiv ℝ F t v := by
    funext t
    have h₁ := ((convSm (hk i) hg).differentiable (by simp) ((fun e => (e,b)) t)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t b)
    change _ = fderiv ℝ (conv (K i) g ∘ fun t => (t,b)) t v
    rw [h₁.fderiv]
    change _ = fderiv ℝ (conv (K i) g) (t,b) (v,0)
    have he := congrFun (convDer (hk i) hg (v,0)) (t,b)
    have hz (p) : fderiv ℝ g p (0,0) = 0 := map_zero _
    simpa [conv,integrate,pairFn,dir,hz] using he.symm
  rw [e,mul_assoc]
  apply (norm_iteratedFDeriv_clm_apply_const
    (sm.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hC i a b) (norm_nonneg _)

private lemma joint {K : ℕ → E x × E y → ℂ} (hk : ∀ i, Reg (K i))
    (h : Slice V w K) (hg : Reg g) (hs : Inside V g) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖iteratedFDeriv ℝ d (conv (K i) g) z‖ ≤ C * scale i := by
  induction d generalizing K g with
  | zero =>
    obtain ⟨C,hC⟩ := h g hg hs 0
    refine ⟨max C 0,le_max_right _ _,fun i z => ?_⟩
    simpa using (hC i z.1 z.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (sp i).le)
  | succ d ih =>
    obtain ⟨C,hC⟩ := boundedJets (fun p : ℕ × E x × E w =>
      (scale p.1)⁻¹ • iteratedFDeriv ℝ (d+1) (conv (K p.1) g) p.2) (by
      intro v
      let u := v (Fin.last d)
      obtain ⟨A,_,ha⟩ := ih (fun i => (hk i).der u.1) (sliceDer hk h u.1) hg hs
      obtain ⟨B,_,hb⟩ := ih hk h (hg.der u.2) (fun p hp => hs p (dirSupp _ hp))
      refine ⟨(A+B) * ∏ a, ‖Fin.init v a‖,?_⟩
      rintro ⟨i,z⟩
      let L := ContinuousLinearMap.apply ℝ ℂ u
      have e : L ∘ fderiv ℝ (conv (K i) g) =
          conv (dir u.1 (K i)) g + conv (K i) (dir u.2 g) := convDer (hk i) hg u
      have he := L.iteratedFDeriv_comp_left
        (((convSm (hk i) hg).fderiv_right (m := ∞) (by simp)).contDiffAt (x := z))
        (i := d) (by simp)
      rw [e,iteratedFDeriv_add_apply ((convSm ((hk i).der _) hg).contDiffAt.of_le (by simp))
        ((convSm (hk i) (hg.der _)).contDiffAt.of_le (by simp))] at he
      have he' := DFunLike.congr_fun he (Fin.init v)
      change ‖((scale i)⁻¹ • iteratedFDeriv ℝ (d+1) (conv (K i) g) z) v‖ ≤ _
      have eq : iteratedFDeriv ℝ (d+1) (conv (K i) g) z v =
          (iteratedFDeriv ℝ d (conv (dir u.1 (K i)) g) z + iteratedFDeriv ℝ d (conv (K i) (dir u.2 g)) z) (Fin.init v) := by
        rw [iteratedFDeriv_succ_apply_right]
        exact he'.symm
      rw [smul_apply,eq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (sp i)).le,
        inv_mul_le_iff₀ (sp i)]
      apply (ContinuousMultilinearMap.le_opNorm _ _).trans
      apply (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (ha i z) (hb i z))) (by positivity)).trans
      exact le_of_eq (by ring))
    refine ⟨max C 0,le_max_right _ _,fun i z => ?_⟩
    have h' : ‖(scale i)⁻¹ • iteratedFDeriv ℝ (d+1) (conv (K i) g) z‖ ≤ max C 0 :=
      (hC (i,z)).trans (le_max_left _ _)
    rwa [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (sp i)).le,
      inv_mul_le_iff₀ (sp i),mul_comm] at h'

private lemma sliceBand {K : ℕ → E x × E y → ℂ} {b : ℝ → E x × E y → ℂ}
    (h : BandBound U V b) (he : ∀ i z, K i z = b (scale i)⁻¹ z) : Slice V w K := by
  intro g hg hs d
  obtain ⟨l,C,_,hc⟩ := h d
  have bd (j : ℕ) := (hg.sm.continuous_iteratedFDeriv (m := j) (by simp)
    ).bounded_above_of_compact_support (hg.cp.iteratedFDeriv j)
  choose D hd using bd
  let A := ∑ j ∈ Finset.range (l+1), D j
  have hn (j) : 0 ≤ D j := (norm_nonneg _).trans (hd j 0)
  have ha : 0 ≤ A := Finset.sum_nonneg (fun j _ => hn j)
  refine ⟨C*A,fun i a t => ?_⟩
  have sub : tsupport (fun y => g (t,y)) ⊆ V := by
    apply Set.Subset.trans _ (show {y | (t,y) ∈ tsupport g} ⊆ V from fun _ h => hs _ h)
    exact closure_minimal (fun y hy => subset_tsupport _ hy)
      ((isClosed_tsupport g).preimage (continuous_const.prodMk continuous_id))
  let u : TestSpace V := ⟨fun y => g (t,y),hg.sm.comp (contDiff_const.prodMk contDiff_id),
    sliceSupport hg.cp.isCompact Set.Subset.rfl t,sub⟩
  have hu : Jets l A u := fun j hj y => (sliceJet hg.sm t j y).trans
    ((hd j _).trans (Finset.single_le_sum (f := D) (fun k _ => hn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
  have hi : 1 ≤ (scale i)⁻¹ :=
    (one_le_inv₀ (sp i)).mpr (pow_le_one₀ (by norm_num) (by norm_num))
  simp only [conv,integrate,pairFn,he]
  have hh := hc u A ha hu _ hi d le_rfl a
  rw [inv_inv] at hh
  exact hh

private lemma sliceZero : Slice V w (fun _ : ℕ => (0 : E x × E y → ℂ)) := by
  intro g hg hs d
  exact ⟨0,by simp [conv,integrate,pairFn]⟩

variable (P : Patch U V n) (Q : Patch V W k) {α : E n → ℂ} {β : E k → ℂ}

private def diffCut (α : E n → ℂ) (i : ℕ) :=
  cut P α (scale (i+1)) - cut P α (scale i)

private lemma cutReg (ha : FrequencyCutoff α) (i) : Reg (cut P α (scale i)) := by
  obtain ⟨X,Y,hx,_,hy,_,hs⟩ := P.properSupport
  exact ⟨cut_smooth P ha (sp i),
    (hx.prod hy).of_isClosed_subset (isClosed_tsupport _) (cut_support P hx hy hs α _)⟩

private lemma Reg.flip (h : Reg f) : Reg (f ∘ Prod.swap) :=
  ⟨h.sm.comp (contDiff_snd.prodMk contDiff_fst),h.cp.comp_homeomorph (Homeomorph.prodComm _ _)⟩

private lemma diffReg (ha : FrequencyCutoff α) (i) : Reg (diffCut P α i) :=
  ⟨(cutReg P ha (i+1)).sm.sub (cutReg P ha i).sm,
    (cutReg P ha (i+1)).cp.sub (cutReg P ha i).cp⟩

private lemma diffSlice (ha : FrequencyCutoff α) (m : ℕ) :
    Slice V m (diffCut P α) ∧ Slice U m (fun i => diffCut P α i ∘ Prod.swap) := by
  by_cases hn : n = 0
  · subst n
    have he : diffCut P α = fun _ => 0 := by
      funext i z
      have e (t : E 0) : scale (i+1) • t = scale i • t := Subsingleton.elim _ _
      simp [diffCut,cut,phaseCutoffKernel,e]
    rw [he]
    exact ⟨sliceZero,sliceZero⟩
  have he (i z) : diffCut P α i z = band P (delta α) (scale i)⁻¹ z := by
    rw [← band_eq P hn ha (sp i),diffCut,Pi.sub_apply,
      show scale (i+1) = scale i / 2 by unfold scale; rw [pow_succ]; ring]
  obtain ⟨hl,hr⟩ := bandEstimate P hn _ (delta_annular ha)
  exact ⟨sliceBand hl he,sliceBand hr (fun i z => he i z.swap)⟩

private lemma regConv (hf : Reg f) (hg : Reg g) : Reg (conv f g) := by
  refine ⟨convSm hf hg,HasCompactSupport.of_support_subset_isCompact
    ((pairCp hf hg).isCompact.image continuous_fst) ?_⟩
  intro z hz
  by_contra hn
  have h (t : E y) : pairFn f g (z,t) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hn ⟨(z,t),h,rfl⟩
  exact hz (by simp [conv,integrate,h])

private lemma convSub {f' : E x × E y → ℂ} (hf : Reg f) (hf' : Reg f') (hg : Reg g) :
    conv (f-f') g = conv f g - conv f' g := by
  funext z
  unfold conv integrate
  rw [Pi.sub_apply,← integral_sub (sliceInt volume (pairSm hf hg).continuous (pairCp hf hg) z)
    (sliceInt volume (pairSm hf' hg).continuous (pairCp hf' hg) z)]
  simp [pairFn,sub_mul]

private lemma convFlip : conv f g = conv g f ∘ Prod.swap := by
  funext z
  simp [conv,integrate,pairFn,mul_comm]

private lemma cutInside (α : E n → ℂ) : Inside V (cut P α (scale 0)) := by
  obtain ⟨X,Y,hx,_,hy,hv,hs⟩ := P.properSupport
  exact fun p hp => hv (cut_support P hx hy hs α _ hp).2

private lemma flipInside (β : E k → ℂ) : Inside V (cut Q β (scale 0) ∘ Prod.swap) := by
  obtain ⟨X,Y,hx,hv,hy,_,hs⟩ := Q.properSupport
  intro p hp
  apply hv
  apply (show tsupport (cut Q β (scale 0) ∘ Prod.swap) ⊆ Y ×ˢ X from ?_) hp |>.2
  exact closure_minimal (fun z hz =>
    let h := cut_support Q hx hy hs β (scale 0) (show z.swap ∈ tsupport (cut Q β (scale 0)) from subset_tsupport _ hz)
    ⟨h.2,h.1⟩) (hy.prod hx).isClosed

private lemma integReg {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Z × E y → ℂ} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (integrate volume F) ∧ HasCompactSupport (integrate volume F) := by
  refine ⟨integrateSmooth volume hf hc,HasCompactSupport.of_support_subset_isCompact
    (hc.isCompact.image continuous_fst) ?_⟩
  intro z hz
  by_contra hn
  have h (t : E y) : F (z,t) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hn ⟨(z,t),h,rfl⟩
  exact hz (by simp [integrate,h])

private lemma legSm {z : Leg x y n} (hz : z ∈ tsupport P.a) (hn : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ P.φ z ∧ ContDiffAt ℝ ∞ P.a z := by
  obtain ⟨K,_,hs,hk⟩ := P.rep.2.2.1
  have he := (P.rep.2.1.1.1.2 _ (hs (hk z hz hn))).2 ‖z.2‖ (norm_pos_iff.mpr hn)
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] at he
  exact ⟨P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds he),
    P.rep.2.2.2.1.1.1.contDiffAt (((rectangle U V).isOpen.prod isOpen_univ).mem_nhds (P.rep.1 he))⟩

variable (L : Coordinates n k y) (b : E y) {l : ℕ}
  {S : Set (Point x w n k y)} {e : ℕ} {Λ : Set (Mixed.Cot (E x × E w))}
  {χ : E (n+k+y) → ℂ} {ψ : Fin l → Point x w n k y → ℂ}

private lemma legNZ (h : Data P Q L b S e Λ) (p) (hp : p ∈ S) :
    (L p.2).1 ≠ 0 ∧ (L p.2).2.1 ≠ 0 :=
  ⟨(P.rep.2.1.1.1.2 _ (h.legs p hp).1).1,(Q.rep.2.1.1.1.2 _ (h.legs p hp).2).1⟩

private abbrev Full (x w n k y : ℕ) := (((E x × E w) × E n) × E k) × E y

private def chart (p : Full x w n k y) : Point x w n k y :=
  (p.1.1.1,L.symm (Matching.encode b (p.1.1.2,p.1.2,p.2)))

private def first (p : Full x w n k y) : Leg x y n :=
  ((p.1.1.1.1,p.2),p.1.1.2)
private def second (p : Full x w n k y) : Leg y w k :=
  ((p.2,p.1.1.1.2),p.1.2)

private def wave (χ : E (n+k+y) → ℂ) (u : Point x w n k y → ℂ)
    (α : E n → ℂ) (β : E k → ℂ) (i j : ℕ) (p : Full x w n k y) :=
  Complex.exp (Complex.I * ↑(P.φ (first p) + Q.φ (second p))) *
    (χ (chart L b p).2 * u (chart L b p) * P.a (first p) * Q.a (second p) *
      (zoom α i p.1.1.2 * zoom β j p.1.2))

open private radSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase

private lemma chartCont : Continuous (chart (x := x) (w := w) L b) := by
  unfold chart Matching.encode radius
  fun_prop

private lemma chartSm {p : Full x w n k y} (hn : p.1.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ (chart L b) p := by
  let F := fun z : Full x w n k y => (z.1.1.2,z.1.2,z.2)
  have hr := (radSmooth (u := F p) hn).comp p (show ContDiffAt ℝ ∞ F p by unfold F; fun_prop)
  exact contDiffAt_fst.fst.fst.prodMk (L.symm.contDiff.contDiffAt.comp p
    (contDiffAt_fst.fst.snd.prodMk (contDiffAt_fst.snd.prodMk
      (hr.smul (contDiffAt_snd.sub contDiffAt_const)))))

private lemma onSupport {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {F : A → ℂ} {G : B → ℂ} {T : A → B} (ht : Continuous T)
    (h : ∀ z, G (T z) = 0 → F z = 0) {p} (hp : p ∈ tsupport F) : T p ∈ tsupport G :=
  (show tsupport F ⊆ T ⁻¹' tsupport G from closure_minimal
    (fun z hz => subset_tsupport G (mt (h z) hz)) ((isClosed_tsupport G).preimage ht)) hp

private lemma waveSm (h : Data P Q L b S e Λ) {u : Point x w n k y → ℂ}
    (hu : Window S u) (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    (hc : SymbolCutoff χ) (i j) : ContDiff ℝ ∞ (wave P Q L b χ u α β i j) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ tsupport (wave P Q L b χ u α β i j)
  case neg =>
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  have hpχ : (chart L b p).2 ∈ tsupport χ :=
    onSupport (chartCont L b).snd (fun z hz => by simp [wave,hz]) hp
  have hn : (chart L b p).2 ≠ 0 := fun he =>
    (notMem_tsupport_iff_eventuallyEq.mpr hc.2.1) (he ▸ hpχ)
  have hpψ : chart L b p ∈ tsupport u :=
    onSupport (chartCont L b) (fun z hz => by simp [wave,hz]) hp
  obtain ⟨K,_,hs,hk⟩ := hu.1
  have hm := (h.cone.2 _ (hs (hk _ hpψ hn))).2 _ (norm_pos_iff.mpr hn)
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] at hm
  have nz := legNZ P Q L b h (chart L b p) hm
  simp only [chart,ContinuousLinearEquiv.apply_symm_apply,Matching.encode] at nz
  have hf : ContDiff ℝ ∞ (first (x := x) (w := w) (n := n) (k := k) (y := y)) := by
    unfold first; fun_prop
  have hg : ContDiff ℝ ∞ (second (x := x) (w := w) (n := n) (k := k) (y := y)) := by
    unfold second; fun_prop
  obtain ⟨hφ,hA⟩ := legSm P (z := first p) (onSupport hf.continuous
    (fun z hz => by simp [wave,hz]) hp) nz.1
  obtain ⟨hθ,hB⟩ := legSm Q (z := second p) (onSupport hg.continuous
    (fun z hz => by simp [wave,hz]) hp) nz.2
  have ht := chartSm L b (p := p) nz.1
  have hv := hu.2.1.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
    (show chart L b p ∈ {q : Point x w n k y | q.2 ≠ 0} from hn))
  have hz : ContDiffAt ℝ ∞ (fun p : Full x w n k y =>
      zoom α i p.1.1.2 * zoom β j p.1.2) p := by
    unfold zoom
    exact (ha.1.contDiffAt.comp p ((contDiffAt_const (c := scale i)).smul contDiffAt_fst.fst.snd)).mul
      (hb.1.contDiffAt.comp p ((contDiffAt_const (c := scale j)).smul contDiffAt_fst.snd))
  apply ContDiffAt.mul _ (((((hc.1.contDiffAt.comp p ht.snd).mul
    (hv.comp p ht)).mul (hA.comp p hf.contDiffAt)).mul (hB.comp p hg.contDiffAt)).mul hz)
  have hh := (hφ.comp p hf.contDiffAt).add (hθ.comp p hg.contDiffAt)
  exact ((contDiffAt_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p hh)).cexp

private lemma zoomCp (ha : FrequencyCutoff α) (i) : HasCompactSupport (zoom α i) :=
  ha.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 _ (sp i).ne'))

private lemma waveCp (u : Point x w n k y → ℂ) (ha : FrequencyCutoff α)
    (hb : FrequencyCutoff β) (i j) : HasCompactSupport (wave P Q L b χ u α β i j) := by
  obtain ⟨X,Y,hx,_,hy,_,hs⟩ := P.properSupport
  obtain ⟨_,Z,_,_,hz,_,ht⟩ := Q.properSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((((hx.prod hz).prod (zoomCp ha i).isCompact).prod (zoomCp hb j).isCompact).prod hy)
  intro p hp
  have h1 : first p ∈ tsupport P.a := subset_tsupport _ (fun e => hp (by simp [wave,e]))
  have h2 : second p ∈ tsupport Q.a := subset_tsupport _ (fun e => hp (by simp [wave,e]))
  exact ⟨⟨⟨⟨(hs h1).1.1,(ht h2).1.2⟩,subset_tsupport _ (fun e => hp (by simp [wave,e]))⟩,
    subset_tsupport _ (fun e => hp (by simp [wave,e]))⟩,(hs h1).1.2⟩

private def angular (χ : E (n+k+y) → ℂ) (ψ : Fin l → Point x w n k y → ℂ)
    (α : E n → ℂ) (β : E k → ℂ) (i j : ℕ) (z : E x × E w) :=
  ∑ a, phaseFactor (x+w) (n+k+y) *
    integrate volume (integrate volume (integrate volume (wave P Q L b χ (ψ a) α β i j))) z

private lemma cpSum {ι Z : Type} [TopologicalSpace Z] [T2Space Z] {s : Finset ι}
    {F : ι → Z → ℂ} (h : ∀ a ∈ s, HasCompactSupport (F a)) :
    HasCompactSupport (fun z => ∑ a ∈ s, F a z) := by
  rw [show (fun z => ∑ a ∈ s, F a z) = ∑ a ∈ s, F a by funext z; rw [Finset.sum_apply]]
  exact HasCompactSupport.finset_sum h

private lemma angularReg (h : Data P Q L b S e Λ) (hu : ∀ a, Window S (ψ a))
    (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (hc : SymbolCutoff χ) (i j) :
    Reg (angular P Q L b χ ψ α β i j) := by
  have H (a) := integReg (waveSm P Q L b h (hu a) ha hb hc i j)
    (waveCp P Q L b (ψ a) ha hb i j)
  have G (a) := integReg (H a).1 (H a).2
  have F (a) := integReg (G a).1 (G a).2
  exact ⟨ContDiff.sum fun a _ => contDiff_const.mul (F a).1,
    cpSum fun a _ => (F a).2.mul_left⟩

private lemma zoomOne {m : ℕ} {c : E m → ℂ} (hc : FrequencyCutoff c) (B : ℝ) :
    ∀ᶠ i in atTop, ∀ t : E m, ‖t‖ ≤ B → zoom c i t = 1 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hc.2.2
  have ht : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have ht' : Tendsto (fun i => scale i * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const B
  filter_upwards [ht'.eventually (gt_mem_nhds hδ)] with i hi
  intro t h
  refine hd (y := scale i • t) ?_
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (sp i).le]
  exact (mul_le_mul_of_nonneg_left h (sp i).le).trans_lt hi

private lemma cutoffBound {d : ℕ} {χ : E d → ℂ} (hc : FrequencyCutoff χ) :
    ∃ C : ℝ, ∀ u, χ u ≠ 0 → ‖u‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.2.1.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨C,fun u hu => hC u (subset_tsupport χ hu)⟩


private lemma lowerProjection {Z : Type} [NormedAddCommGroup Z] {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (π : X →L[ℝ] Y) {K : Set (Z × X)} (hk : IsCompact K)
    (hn : ∀ p ∈ K, π p.2 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ s : ℝ, 0 < s → s * c ≤ ‖π (s • p.2)‖ := by
  obtain ⟨c,hc,hl⟩ := hk.exists_forall_le'
    (f := fun p => ‖π p.2‖) (π.continuous.comp continuous_snd).norm.continuousOn
    (fun p hp => norm_pos_iff.mpr (hn p hp))
  refine ⟨c,hc,?_⟩
  intro p hp s hr
  rw [map_smul,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (hl p hp) hr.le


private lemma projBound {d N : ℕ} {A : Set ((E x × E w) × E N)}
    {u : (E x × E w) × E N → ℂ} (hu : angularLocalization A u)
    (π : E N →L[ℝ] E d) (hn : ∀ p ∈ A, π p.2 ≠ 0)
    {a : E d → ℂ} (ha : FrequencyCutoff a) :
    ∃ B : ℝ, ∀ p ∈ tsupport u, p.2 ≠ 0 → zoom a 0 (π p.2) ≠ 0 → ‖p.2‖ ≤ B := by
  obtain ⟨K,hK,hS,hk⟩ := hu
  obtain ⟨r,hr,hR⟩ := lowerProjection π hK (fun p hp => hn p (hS hp))
  obtain ⟨B,hB⟩ := cutoffBound ha
  refine ⟨B/r,?_⟩
  intro p hp hne he
  have ha' : a (π p.2) ≠ 0 := by simpa only [zoom,scale,pow_zero,one_smul] using he
  have hl := hR _ (hk p hp hne) ‖p.2‖ (norm_pos_iff.mpr hne)
  dsimp only at hl
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)] at hl
  exact (le_div_iff₀ hr).mpr (hl.trans (hB _ ha'))

private lemma stabilize {d m N : ℕ} {A : Set ((E x × E w) × E N)}
    {u : (E x × E w) × E N → ℂ} (hu : angularLocalization A u)
    (π : E N →L[ℝ] E d) (σ : E N →L[ℝ] E m)
    (hn : ∀ p ∈ A, π p.2 ≠ 0)
    {a : E d → ℂ} {c : E m → ℂ} (ha : FrequencyCutoff a) (hc : FrequencyCutoff c) :
    ∀ᶠ i in atTop, ∀ p ∈ tsupport u, p.2 ≠ 0 → zoom a 0 (π p.2) ≠ 0 →
      zoom c (i+1) (σ p.2) = zoom c i (σ p.2) := by
  obtain ⟨B,hB⟩ := projBound hu π hn ha
  have H := zoomOne hc (‖σ‖ * B)
  filter_upwards [H,(tendsto_add_atTop_nat 1).eventually H] with i hi hi'
  intro p hp hne he
  have le := (σ.le_opNorm p.2).trans
    (mul_le_mul_of_nonneg_left (hB p hp hne he) (norm_nonneg _))
  exact (hi' _ le).trans (hi _ le).symm

private lemma angularStable (h : Data P Q L b S e Λ) (hu : ∀ a, Window S (ψ a))
    (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (hc : SymbolCutoff χ) :
    let A := angular P Q L b χ ψ α β
    ∀ᶠ i in atTop, A (i+1) 0 = A i 0 ∧ A 0 (i+1) = A 0 i := by
  let π := (ContinuousLinearMap.fst ℝ (E n) (E k × E y)).comp L.toContinuousLinearMap
  let σ := (ContinuousLinearMap.fst ℝ (E k) (E y)).comp
    ((ContinuousLinearMap.snd ℝ (E n) (E k × E y)).comp L.toContinuousLinearMap)
  have H (a) := (stabilize (hu a).1 σ π (fun p hp => (legNZ P Q L b h p hp).2) hb ha).and
    (stabilize (hu a).1 π σ (fun p hp => (legNZ P Q L b h p hp).1) ha hb)
  filter_upwards [eventually_all.mpr H] with i hi
  have eq (a) :
      wave P Q L b χ (ψ a) α β (i+1) 0 = wave P Q L b χ (ψ a) α β i 0 ∧
      wave P Q L b χ (ψ a) α β 0 (i+1) = wave P Q L b χ (ψ a) α β 0 i := by
    have aux (p : Full x w n k y) :
        wave P Q L b χ (ψ a) α β (i+1) 0 p = wave P Q L b χ (ψ a) α β i 0 p ∧
        wave P Q L b χ (ψ a) α β 0 (i+1) p = wave P Q L b χ (ψ a) α β 0 i p := by
      by_cases hn : (chart L b p).2 = 0
      · simp [wave,hn,hc.2.1.self_of_nhds]
      by_cases hz : ψ a (chart L b p) = 0
      · simp [wave,hz]
      have hh := hi a
      have h1 := hh.1 _ (subset_tsupport _ hz) hn
      have h2 := hh.2 _ (subset_tsupport _ hz) hn
      simp only [π,σ,chart,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply,Matching.encode] at h1 h2
      change zoom β 0 p.1.2 ≠ 0 → zoom α (i+1) p.1.1.2 = zoom α i p.1.1.2 at h1
      change zoom α 0 p.1.1.2 ≠ 0 → zoom β (i+1) p.1.2 = zoom β i p.1.2 at h2
      constructor
      · by_cases e : zoom β 0 p.1.2 = 0
        · simp [wave,e]
        simp [wave,h1 e]
      · by_cases e : zoom α 0 p.1.1.2 = 0
        · simp [wave,e]
        simp [wave,h2 e]
    exact ⟨funext fun p => (aux p).1,funext fun p => (aux p).2⟩
  constructor
  · funext z
    unfold angular
    exact Finset.sum_congr rfl fun a _ => by rw [(eq a).1]
  · funext z
    unfold angular
    exact Finset.sum_congr rfl fun a _ => by rw [(eq a).2]

private lemma Reg.sub {f' : E x × E y → ℂ} (hf : Reg f) (hf' : Reg f') :
    Reg (f - f') := ⟨hf.sm.sub hf'.sm,hf.cp.sub hf'.cp⟩

private lemma extendTail {F : ℕ → E x × E w → ℂ} (hf : ∀ i, Reg (F i))
    (d : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in atTop, ∀ z, ‖iteratedFDeriv ℝ d (F (i+1)) z‖ ≤ C * scale i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i z, ‖iteratedFDeriv ℝ d (F i) z‖ ≤ B * scale i := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have bound (i) := ((hf i).sm.continuous_iteratedFDeriv (m := d) (by simp)
    ).bounded_above_of_compact_support ((hf i).cp.iteratedFDeriv d)
  choose D hd using bound
  obtain ⟨M,hM⟩ := ((Set.finite_Iic N).image (fun i => D i / scale i)).bddAbove
  refine ⟨max M (C*2),le_max_of_le_right (by positivity),fun i z => ?_⟩
  by_cases hi : i ≤ N
  · exact (hd i z).trans ((div_le_iff₀ (sp i)).mp
      ((hM (Set.mem_image_of_mem _ hi)).trans (le_max_left _ _)))
  cases i with
  | zero => omega
  | succ i =>
    apply (hN i (by omega) z).trans
    rw [show scale (i+1) = scale i / 2 by unfold scale; rw [pow_succ]; ring]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right M (C*2)) (half_pos (sp i)).le)
    exact le_of_eq (by ring)

private lemma complementEq (α : E n → ℂ) (β : E k → ℂ) (i j) :
    complement P Q L b χ ψ α β i j =
      conv (cut P α (scale i)) (cut Q β (scale j) ∘ Prod.swap) -
        angular P Q L b χ ψ α β i j := rfl

private lemma edgeBounds (h : Data P Q L b S e Λ) (hu : ∀ a, Window S (ψ a))
    (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (hc : SymbolCutoff χ) (d : ℕ) :
    let F := block (complement P Q L b χ ψ α β)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖iteratedFDeriv ℝ d (F (i,0)) z‖ ≤ C * scale i) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖iteratedFDeriv ℝ d (F (0,i)) z‖ ≤ C * scale i) := by
  let D := complement P Q L b χ ψ α β
  have H (i j) : Reg (D i j) := (regConv (cutReg P ha i) (cutReg Q hb j).flip).sub
    (angularReg P Q L b h hu ha hb hc i j)
  have ht := angularStable P Q L b h hu ha hb hc
  constructor
  · obtain ⟨C,hC,hbnd⟩ := joint (diffReg P ha) (diffSlice P ha w).1
      (cutReg Q hb 0).flip (flipInside Q β) d
    apply extendTail (F := fun i => block D (i,0)) _ d hC
    · filter_upwards [ht] with i hi
      change ∀ z, ‖iteratedFDeriv ℝ d (D (i+1) 0 - D i 0) z‖ ≤ _
      unfold D
      rw [complementEq,complementEq,hi.1,sub_sub_sub_cancel_right,
        ← convSub (cutReg P ha _) (cutReg P ha _) (cutReg Q hb _).flip]
      exact hbnd i
    · rintro (_|i)
      · exact H 0 0
      · exact (H (i+1) 0).sub (H i 0)
  · obtain ⟨C,hC,hbnd⟩ := joint (fun i => (diffReg Q hb i).flip) (diffSlice Q hb x).2
      (cutReg P ha 0) (cutInside P α) d
    let R := (ContinuousLinearEquiv.prodComm ℝ (E x) (E w)).toContinuousLinearMap
    apply extendTail (F := fun i => block D (0,i)) _ d
      (show 0 ≤ C * ‖R‖ ^ d by positivity)
    · filter_upwards [ht] with i hi
      change ∀ z, ‖iteratedFDeriv ℝ d (D 0 (i+1) - D 0 i) z‖ ≤ _
      unfold D
      rw [complementEq,complementEq,hi.2,sub_sub_sub_cancel_right,convFlip,
        convFlip (g := cut Q β (scale i) ∘ Prod.swap)]
      let G := conv (diffCut Q β i ∘ Prod.swap) (cut P α (scale 0))
      have eq : G = conv (cut Q β (scale (i+1)) ∘ Prod.swap) (cut P α (scale 0)) -
          conv (cut Q β (scale i) ∘ Prod.swap) (cut P α (scale 0)) :=
        convSub (cutReg Q hb _).flip (cutReg Q hb _).flip (cutReg P ha _)
      intro z
      have he := pullLinear (g := G) (convSm (diffReg Q hb i).flip (cutReg P ha 0)) R d z
      have hl := he.trans (mul_le_mul_of_nonneg_right (hbnd i (R z)) (by positivity))
      rw [eq,mul_right_comm C] at hl
      exact hl
    · rintro (_|i)
      · exact H 0 0
      · exact (H 0 (i+1)).sub (H 0 i)

theorem edgeEstimate_conditional (hid : Expected.identity) : Expected.edges := by
  intro x y w n k U V W P Q L b S e Λ h l ψ hu hsum α β χ ha hb hc d
  obtain ⟨⟨A,hA,h1⟩,⟨B,hB,h2⟩⟩ := edgeBounds P Q L b h hu ha hb hc d
  have hs : Summable scale := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hn : 0 ≤ scale := fun i => (sp i).le
  refine ⟨fun p => max A B * (scale p.1 * scale p.2),
    (hs.mul_of_nonneg hs hn hn).mul_left _,fun p =>
      mul_nonneg (le_max_of_le_left hA) (mul_nonneg (sp _).le (sp _).le),?_⟩
  intro p hp z
  rw [← hid P Q L b S e Λ h ψ hu hsum α β χ ha hb hc p]
  rcases p with ⟨i,j⟩
  change i = 0 ∨ j = 0 at hp
  rcases hp with rfl | rfl
  · simpa [scale] using (h2 j z).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (sp j).le)
  · simpa [scale] using (h1 i z).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (sp i).le)

end JointExpansions.AN19.Composition.Dyadic

theorem _root_.«JointExpansions».«AN19».«Composition».«Dyadic».«edgeEstimate» : _root_.«JointExpansions».«AN19».«Composition».«Dyadic».«Expected».«edges» :=
  @_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«edgeEstimate_conditional» (@_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«block_eq_bandIntegral»)
