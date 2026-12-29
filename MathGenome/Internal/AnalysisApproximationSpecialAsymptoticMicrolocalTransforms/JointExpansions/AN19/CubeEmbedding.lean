import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CubeEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TorusEmbedding
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
open MeasureTheory Filter
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.Spectral.CubeEmbedding
open TorusEmbedding
variable {n : ℕ} {p : FormData n}

theorem compactTest_inner (p : FormData n) {φ : E n → ℂ} (hf : Continuous φ)
    (hs : HasCompactSupport φ) :
    ∃ v : Space p, ∀ u : Space p, inner ℂ v u = ∫ x, u x * φ x ∂cellMeasure p := by
  have h : MemLp (fun x => conj (φ x)) 2 (cellMeasure p) :=
    ((show Continuous (fun x => conj (φ x)) by fun_prop).memLp_of_hasCompactSupport (μ := volume)
      (hs.comp_left (g := conj) (map_zero _))).restrict _
  refine ⟨h.toLp _, fun u => ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx, RCLike.inner_apply]

def interiorGraph (p : FormData n) : Set (Jet p) :=
  {z | ∀ φ, interiorTest p φ → ∀ j, (∫ x, z.2 j x * φ x ∂cellMeasure p) =
    -(∫ x, z.1 x * partialDeriv j φ x ∂cellMeasure p)}

theorem interior_closed (p : FormData n) : IsClosed (interiorGraph p) := by
  unfold interiorGraph
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun φ => isClosed_iInter fun hf => isClosed_iInter fun j => ?_
  obtain ⟨v,hv⟩ := compactTest_inner p hf.1.continuous hf.2.1
  obtain ⟨w,hw⟩ := compactTest_inner p (partial_cont hf.1 j)
    (hf.2.1.fderiv_apply ℝ _)
  simp_rw [← hv, ← hw]
  exact isClosed_eq (continuous_const.inner ((continuous_apply j).comp continuous_snd))
    (continuous_const.inner continuous_fst).neg

theorem complete : Expected.complete := by
  intro n hn L h hL hh M hM k d v
  apply IsClosed.isComplete
  cases d
  · let Q := cube hn L h hL hh M hM k false v
    have he : graph Q = interiorGraph Q := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun e => by cases e⟩⟩
    exact he.symm ▸ interior_closed Q
  · let Q := cube hn L h hL hh M hM k true v
    have he : graph Q = interiorGraph Q ∩ {z : Jet Q | zeroBoundary Q z.1 z.2} := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2 rfl⟩, fun hz => ⟨hz.1, fun _ => hz.2⟩⟩
    change IsClosed (graph Q)
    rw [he]
    exact (interior_closed Q).inter isClosed_closure

section Split
variable {ι : Type} [Fintype ι] (Q : ι → FormData n)
    (hm : ∀ k, MeasurableSet (Q k).region)
    (hd : Pairwise (fun i j => Disjoint (Q i).region (Q j).region))
    (he : cellMeasure p = ∑ k, cellMeasure (Q k))

include hm hd he in
theorem splitSpace :
    ∃ R : Space p ≃ₗ[ℂ] (∀ k, Space (Q k)),
      (∀ u k, ∀ᵐ x ∂cellMeasure (Q k), R u k x = u x) ∧
      (∀ u, ‖u‖^2 = ∑ k, ‖R u k‖^2) := by
  classical
  have le (k : ι) : cellMeasure (Q k) ≤ cellMeasure p := by
    rw [he]
    exact Finset.single_le_sum (f := fun i => cellMeasure (Q i)) (fun _ _ => bot_le)
      (Finset.mem_univ k)
  let r (u : Space p) (k : ι) : Space (Q k) :=
    ((Lp.memLp u).mono_measure (le k)).toLp _
  have hr (u : Space p) (k : ι) : ⇑(r u k) =ᵐ[cellMeasure (Q k)] u :=
    MemLp.coeFn_toLp _
  let T : Space p →ₗ[ℂ] (∀ k, Space (Q k)) :=
    { toFun := r
      map_add' := by
        intro u v
        funext k
        apply Lp.ext
        exact (hr _ k).trans (((Lp.coeFn_add u v).filter_mono (ae_mono (le k))).trans
          (((hr u k).add (hr v k)).symm.trans (Lp.coeFn_add _ _).symm))
      map_smul' := by
        intro c u
        funext k
        apply Lp.ext
        exact (hr _ k).trans (((Lp.coeFn_smul c u).filter_mono (ae_mono (le k))).trans
          (((hr u k).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)) }
  have inj : Function.Injective T := by
    intro u v huv
    apply Lp.ext
    change ∀ᵐ x ∂cellMeasure p, u x = v x
    apply (congrArg (fun μ => ∀ᵐ x ∂μ, u x = v x) he).mpr
    rw [ae_finsetSum_measure_iff]
    intro k _
    have e : r u k = r v k := congrFun huv k
    exact (hr u k).symm.trans (e.symm ▸ hr v k)
  have surj : Function.Surjective T := by
    intro u
    let f (x : E n) := ∑ i, (Q i).region.indicator (⇑(u i)) x
    have hf (k : ι) : f =ᵐ[cellMeasure (Q k)] u k := by
      filter_upwards [ae_restrict_mem (μ := euclideanVolume n) (hm k)] with x hx
      unfold f
      rw [Finset.sum_eq_single k, Set.indicator_of_mem hx]
      · intro i _ hik
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hd hik.symm) hx) _
      · simp
    have mem : MemLp f 2 (cellMeasure p) := by
      rw [he]
      generalize (Finset.univ : Finset ι) = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact ((Lp.memLp (u i)).ae_eq (hf i).symm).add_measure ih
    refine ⟨mem.toLp f, ?_⟩
    funext k
    apply Lp.ext
    exact (hr _ k).trans ((mem.coeFn_toLp.filter_mono (ae_mono (le k))).trans (hf k))
  refine ⟨LinearEquiv.ofBijective T ⟨inj,surj⟩, hr, fun u => ?_⟩
  change ‖u‖^2 = ∑ k, ‖r u k‖^2
  simp_rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℝ) u u
  nth_rw 1 [he]
  rw [integral_finsetSum_measure (fun k _ => hi.mono_measure (le k))]
  exact Finset.sum_congr rfl fun k _ => integral_congr_ae
    ((hr u k).symm.mono fun x h => congrArg (fun z : ℂ => inner ℝ z z) h)
end Split

def halfBox (a b : Fin n → ℝ) := {x : E n | ∀ i, a i ≤ x i ∧ x i < b i}

theorem halfBox_eq (a b : Fin n → ℝ) :
    volume.restrict {x : E n | ∀ i, a i < x i ∧ x i < b i} =
      volume.restrict (halfBox a b) := by
  have he : Set.univ.pi (fun i => Set.Ioo (a i) (b i)) =ᵐ[volume]
      Set.univ.pi (fun i => Set.Ico (a i) (b i)) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  apply Measure.restrict_congr_set
  filter_upwards [(PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae_eq_comp he]
    with x hx
  simpa [halfBox, Function.comp, Set.mem_pi, Set.pi, propext_iff] using hx

theorem grid {M : ℕ} {L : ℝ} (hL : 0 < L) (hM : 0 < M) :
    volume.restrict (cell L n) =
      ∑ k : Fin n → Fin M, volume.restrict {x : E n |
        ∀ i, (k i).val * (L / M) < x i ∧ x i < ((k i).val + 1 : ℝ) * (L / M)} := by
  let t := L / (M : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hmt : (M : ℝ) * t = L := mul_div_cancel₀ _ (by positivity)
  let S (k : Fin n → Fin M) := halfBox (fun i => (k i).val * t)
    (fun i => ((k i).val + 1 : ℝ) * t)
  have hm (k) : MeasurableSet (S k) := by
    unfold S halfBox
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
      (show Measurable (fun x : E n => x i) by fun_prop)
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun x hx hy => hkl ?_
    funext i
    apply Fin.ext
    have aux (a : ℕ) (ha : a * t ≤ x i ∧ x i < (a + 1 : ℝ) * t) :
        ⌊x i / t⌋₊ = a :=
      Nat.floor_eq_iff (by exact div_nonneg (le_trans (by positivity) ha.1) ht.le) |>.mpr
        ⟨(le_div_iff₀ ht).mpr ha.1, (div_lt_iff₀ ht).mpr ha.2⟩
    exact (aux _ (hx i)).symm.trans (aux _ (hy i))
  have hu : halfBox (fun _ : Fin n => 0) (fun _ => L) = ⋃ k, S k := by
    ext x
    constructor
    · intro hx
      have hn (i) := div_nonneg (hx i).1 ht.le
      let k (i : Fin n) : Fin M := ⟨⌊x i / t⌋₊, (Nat.floor_lt (hn i)).mpr
        ((div_lt_iff₀ ht).mpr (hmt.symm ▸ (hx i).2))⟩
      exact Set.mem_iUnion.mpr ⟨k, fun i => ⟨(le_div_iff₀ ht).mp (Nat.floor_le (hn i)),
        (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)⟩⟩
    · intro hx
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
      intro i
      have h : ((k i).val : ℝ) + 1 ≤ M := by exact_mod_cast (k i).isLt
      exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) ht.le) (hk i).1,
        (hk i).2.trans_le ((mul_le_mul_of_nonneg_right h ht.le).trans_eq hmt)⟩
  unfold cell
  rw [halfBox_eq (fun _ => 0) (fun _ => L), hu, Measure.restrict_iUnion hd hm,
    Measure.sum_fintype]
  exact Finset.sum_congr rfl fun k _ =>
    (halfBox_eq (fun i => (k i).val * t) (fun i => ((k i).val + 1 : ℝ) * t)).symm

theorem parts {f g : E n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : interiorTest p f ∨ interiorTest p g) (j : Fin n) :
    (∫ x, partialDeriv j f x * g x ∂cellMeasure p) =
      -(∫ x, f x * partialDeriv j g x ∂cellMeasure p) := by
  have aux {a b : E n → ℂ} (ha : Continuous a) (hb : Continuous b)
      (hs : (HasCompactSupport a ∧ tsupport a ⊆ p.region) ∨
        (HasCompactSupport b ∧ tsupport b ⊆ p.region)) :
      Integrable (fun x => a x * b x) (euclideanVolume n) ∧
      (∫ x, a x * b x ∂cellMeasure p) = ∫ x, a x * b x ∂euclideanVolume n := by
    have h : HasCompactSupport (a * b) ∧ tsupport (a * b) ⊆ p.region := by
      rcases hs with h|h
      · exact ⟨h.1.mul_right, tsupport_mul_subset_left.trans h.2⟩
      · exact ⟨h.1.mul_left, tsupport_mul_subset_right.trans h.2⟩
    exact ⟨(ha.mul hb).integrable_of_hasCompactSupport (μ := volume) h.1,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        by_contra fun hn => hx (h.2 (subset_tsupport (a * b) hn))⟩
  have deriv {a : E n → ℂ} (h : interiorTest p a) :
      HasCompactSupport (partialDeriv j a) ∧ tsupport (partialDeriv j a) ⊆ p.region :=
    ⟨h.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩
  have A := aux (partial_cont hf j) hg.continuous (hs.imp deriv fun h => h.2)
  have B := aux hf.continuous (partial_cont hg j) (hs.imp (fun h => h.2) deriv)
  have C := aux hf.continuous hg.continuous (hs.imp (fun h => h.2) fun h => h.2)
  rw [A.2, B.2]
  symm
  apply neg_eq_iff_eq_neg.mpr
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := g)
    (v := EuclideanSpace.single j (1 : ℝ)) A.1 B.1 C.1
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

theorem smooth_interior {L : ℝ} : closure (smooth p L) ⊆ interiorGraph p := by
  apply closure_minimal _ (interior_closed p)
  rintro z ⟨f,hf,_,hu,hg⟩ φ hφ j
  refine Eq.trans (integral_congr_ae ?_) ((parts hf hφ.1 (.inr hφ) j).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · exact (hg j).mono fun x hx => congrArg (· * φ x) hx
  · exact hu.mono fun x hx => congrArg (· * partialDeriv j φ x) hx.symm

theorem restrict_interior {q : FormData n} (hs : q.region ⊆ p.region)
    {z : Jet p} {w : Jet q} (hz : z ∈ interiorGraph p)
    (hu : ∀ᵐ x ∂cellMeasure q, w.1 x = z.1 x)
    (hg : ∀ j, ∀ᵐ x ∂cellMeasure q, w.2 j x = z.2 j x) :
    w ∈ interiorGraph q := by
  have aux (u : Space p) (v : Space q) (h : ∀ᵐ x ∂cellMeasure q, v x = u x)
      (f : E n → ℂ) (hf : tsupport f ⊆ q.region) :
      (∫ x, v x * f x ∂cellMeasure q) = ∫ x, u x * f x ∂cellMeasure p := by
    have e (s : Set (E n)) (hsub : q.region ⊆ s) :
        (∫ x in s, u x * f x ∂euclideanVolume n) = ∫ x, u x * f x ∂euclideanVolume n :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        mul_eq_zero_of_right _ (Classical.byContradiction fun hn =>
          hx (hsub (hf (subset_tsupport f hn))))
    exact (integral_congr_ae (h.mono fun x hx => congrArg (· * f x) hx)).trans
      ((e _ Set.Subset.rfl).trans (e _ hs).symm)
  intro φ hφ j
  rw [aux _ _ (hg j) φ hφ.2.2, aux _ _ hu (partialDeriv j φ) ((tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2)]
  exact hz φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩ j

theorem cell_mem {L : ℝ} (hp : p.region = cell L n) {φ : E n → ℂ} (hf : Continuous φ) :
    MemLp φ 2 (cellMeasure p) :=
  by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    apply ((box_map hp).integrable_comp (by fun_prop)).mp
    exact (show Continuous ((fun x => ‖φ x‖^2) ∘ (@WithLp.toLp 2 (Fin n → ℝ))) by
      fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem zero_parts {q : FormData n} {L : ℝ} (hp : p.region = cell L n)
    (hle : cellMeasure q ≤ cellMeasure p)
    (u : Space q) (g : Grad q) (h : zeroBoundary q u g)
    {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ) (j : Fin n) :
    (∫ x, g j x * φ x ∂cellMeasure q) =
      -(∫ x, u x * partialDeriv j φ x ∂cellMeasure q) := by
  have aux (f : E n → ℂ) (hc : Continuous f) :
      Continuous (fun v : Space q => ∫ x, v x * f x ∂cellMeasure q) := by
    have hm := (cell_mem hp (show Continuous (fun x => conj (f x)) by fun_prop)).mono_measure hle
    have eq : (fun v : Space q => ∫ x, v x * f x ∂cellMeasure q) =
        fun v => inner ℂ (hm.toLp _) v := by
      funext v
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      simp [hx,RCLike.inner_apply]
    rw [eq]
    exact continuous_const.inner continuous_id
  have cl : IsClosed {z : Jet q | (∫ x, z.2 j x * φ x ∂cellMeasure q) =
      -(∫ x, z.1 x * partialDeriv j φ x ∂cellMeasure q)} :=
    isClosed_eq ((aux φ hf.continuous).comp ((continuous_apply j).comp continuous_snd))
      ((aux _ (partial_cont hf j)).comp continuous_fst).neg
  refine closure_minimal ?_ cl h
  rintro z ⟨f,ht,hu,hg⟩
  exact (integral_congr_ae ((hg j).mono fun x hx => congrArg (· * φ x) hx)).trans
    ((parts ht.1 hf (.inl ht) j).trans (congrArg Neg.neg (integral_congr_ae
      (hu.mono fun x hx => congrArg (· * partialDeriv j φ x) hx.symm))))

theorem paste {ι : Type} [Fintype ι] {L : ℝ} (hp : p.region = cell L n)
    (hb : p.bc = .periodic L) (Q : ι → FormData n)
    (he : cellMeasure p = ∑ k, cellMeasure (Q k))
    (R : Space p ≃ₗ[ℂ] (∀ k, Space (Q k)))
    (hr : ∀ u k, ∀ᵐ x ∂cellMeasure (Q k), R u k x = u x)
    (u : ∀ k, Space (Q k)) (g : ∀ k, Grad (Q k))
    (hz : ∀ k, zeroBoundary (Q k) (u k) (g k)) :
    formJet p (R.symm u) (fun j => R.symm (fun k => g k j)) := by
  have le (k : ι) : cellMeasure (Q k) ≤ cellMeasure p := by
    rw [he]
    exact Finset.single_le_sum (f := fun i => cellMeasure (Q i)) (fun _ _ => bot_le)
      (Finset.mem_univ k)
  have eq (w : ∀ k, Space (Q k)) (φ : E n → ℂ) (hc : Continuous φ) :
      (∫ x, R.symm w x * φ x ∂cellMeasure p) =
        ∑ k, ∫ x, w k x * φ x ∂cellMeasure (Q k) := by
    have hi : Integrable (fun x => R.symm w x * φ x) (cellMeasure p) :=
      (Lp.memLp _).integrable_mul (cell_mem hp hc)
    refine (congrArg (fun μ => ∫ x, R.symm w x * φ x ∂μ) he).trans ?_
    rw [integral_finsetSum_measure fun k _ => hi.mono_measure (le k)]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    have H := hr (R.symm w) k
    rw [R.apply_symm_apply] at H
    exact H.mono fun x hx => congrArg (· * φ x) hx.symm
  refine ⟨?_, by simp [hb]⟩
  intro φ hφ j
  rw [hb] at hφ
  rw [eq _ φ hφ.1.continuous, eq _ _ (partial_cont hφ.1 j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => zero_parts hp (le k) _ _ (hz k) hφ.1 j

theorem partition : Expected.partition := by
  intro n hn L h hL hh V hc hp M hM d v P Q
  let t := L / (M : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hmt : (M : ℝ) * t = L := mul_div_cancel₀ _ (by positivity)
  have mem (k) (x : E n) (hx : x ∈ (Q k).region) (i : Fin n) :
      (k i).val * t < x i ∧ x i < ((k i).val + 1 : ℝ) * t := hx i
  have sub (k) : (Q k).region ⊆ P.region := by
    intro x hx i
    have h : ((k i).val : ℝ) + 1 ≤ M := by exact_mod_cast (k i).isLt
    exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) ht.le) (mem k x hx i).1,
      (mem k x hx i).2.trans_le ((mul_le_mul_of_nonneg_right h ht.le).trans_eq hmt)⟩
  have hm (k) : MeasurableSet (Q k).region := by
    change MeasurableSet {x : E n | ∀ i, (k i).val * t < x i ∧ x i < ((k i).val + 1 : ℝ) * t}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage
      (show Measurable (fun x : E n => x i) by fun_prop)
  have hd : Pairwise (fun i j => Disjoint (Q i).region (Q j).region) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun x hx hy => hkl ?_
    funext i
    apply Fin.ext
    have aux (a) (ha : x ∈ (Q a).region) : ⌊x i / t⌋₊ = (a i).val := by
      obtain ⟨h1,h2⟩ := mem a x ha i
      exact (Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) h1.le) ht.le)).mpr
        ⟨(le_div_iff₀ ht).mpr h1.le, (div_lt_iff₀ ht).mpr h2⟩
    exact (aux _ hx).symm.trans (aux _ hy)
  have he : cellMeasure P = ∑ k, cellMeasure (Q k) := grid hL hM
  obtain ⟨R,hr,hnorm⟩ := splitSpace Q hm hd he
  refine ⟨R,hr,hnorm,?_,?_⟩
  · intro heq u g hz k
    obtain ⟨_,_,H,_⟩ := embedding hn L h hL hh V hc hp
    have hz' : (u,g) ∈ closure (smooth P L) := by rw [H.2.2.2.1]; exact hz
    have hw := restrict_interior (sub k) (z := (u,g)) (w := (R u k, fun j => R (g j) k))
      (smooth_interior hz') (hr u k) (fun j => hr (g j) k)
    subst d
    exact ⟨hw, fun e => by cases e⟩
  · intro heq u g hz
    apply paste (L := L) (p := P) rfl rfl Q he R hr u g
    subst d
    exact fun k => (hz k).2 rfl

theorem compact_transfer {q : FormData n}
    (hc : ∀ B : ℝ, IsCompact (closure (Prod.fst '' {z ∈ graph p | ‖z‖ ≤ B})))
    (r : Space p →ₗ[ℂ] Space q) (hr : ∀ u, ‖r u‖ ≤ ‖u‖)
    (B D : ℝ) (he : ∀ z ∈ graph q, ‖z‖ ≤ B →
      ∃ w ∈ graph p, ‖w‖ ≤ D ∧ r w.1 = z.1) :
    IsCompact (closure (Prod.fst '' {z ∈ graph q | ‖z‖ ≤ B})) := by
  have h : Continuous r := (r.mkContinuous 1 (fun u => by simpa using hr u)).continuous
  apply ((hc D).image h).of_isClosed_subset isClosed_closure
  apply closure_minimal _ ((hc D).image h).isClosed
  rintro _ ⟨z,⟨hz,hb⟩,rfl⟩
  obtain ⟨w,hw,hD,heq⟩ := he z hz hb
  exact ⟨w.1,subset_closure ⟨w,⟨hw,hD⟩,rfl⟩,heq⟩

theorem zero_jet (q : FormData n) : formJet q 0 0 := by
  have hz : ∀ᵐ x ∂cellMeasure q, (0 : Space q) x = 0 := Lp.coeFn_zero ..
  constructor
  · intro φ _ j
    have aux (f : E n → ℂ) : (∫ x, (0 : Space q) x * f x ∂cellMeasure q) = 0 :=
      integral_eq_zero_of_ae (hz.mono fun x hx => mul_eq_zero_of_left hx (f x))
    simp only [Pi.zero_apply, aux, neg_zero]
  · intro _
    apply subset_closure
    refine ⟨0, ⟨contDiff_const, ?_, ?_⟩, hz, fun j => ?_⟩
    · exact HasCompactSupport.zero
    · simp
    · simpa [partialDeriv] using hz

theorem compact_dirichlet (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (M : ℕ) (hM : 0 < M) (k : Fin n → Fin M) (v : ℝ) (B : ℝ) :
    let q := cube hn L h hL hh M hM k true v
    IsCompact (closure (Prod.fst '' {z ∈ graph q | ‖z‖ ≤ B})) := by
  classical
  let V : E n → ℝ := fun _ => 0
  have hp : periodicLift L V := fun _ _ => rfl
  let P := torus hn L h hL hh V continuous_const hp
  let Q := fun a => cube hn L h hL hh M hM a true v
  obtain ⟨_,_,_,hc,_⟩ := embedding hn L h hL hh V continuous_const hp
  obtain ⟨R,_,hs,_,he⟩ := partition hn L h hL hh V continuous_const hp M hM true (fun _ => v)
  let r : Space P →ₗ[ℂ] Space (Q k) := (LinearMap.proj k).comp R.toLinearMap
  have hr (u : Space P) : ‖r u‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hs u]
    exact Finset.single_le_sum (f := fun i => ‖R u i‖^2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)
  have bound (u : ∀ i, Space (Q i)) (hu : ∀ i, i ≠ k → u i = 0) :
      ‖R.symm u‖ ≤ ‖u k‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hs, R.apply_symm_apply, Finset.sum_eq_single k]
    · intro i _ hik
      simp [hu i hik]
    · simp
  refine compact_transfer (p := P) (q := Q k) hc.2 r hr B B ?_
  intro z hz hb
  let w : ∀ i, Jet (Q i) := Pi.single k z
  have wk : w k = z := Pi.single_eq_same _ _
  have wo (i) (hi : i ≠ k) : w i = 0 := Pi.single_eq_of_ne hi _
  have hw (i) : w i ∈ graph (Q i) := by
    by_cases hi : i = k
    · subst i
      rwa [wk]
    · rw [wo i hi]
      exact zero_jet _
  refine ⟨(_, _), he rfl (fun i => (w i).1) (fun i => (w i).2) hw, ?_, ?_⟩
  · apply max_le
    · exact (bound _ (fun i hi => by rw [wo i hi]; rfl)).trans
        (by rw [wk]; exact (le_max_left _ _).trans hb)
    · apply (pi_norm_le_iff_of_nonneg ((norm_nonneg z).trans hb)).mpr
      intro j
      exact (bound _ (fun i hi => by rw [wo i hi]; rfl)).trans
        (by rw [wk]; exact (norm_le_pi_norm z.2 j).trans ((le_max_right _ _).trans hb))
  · change R (R.symm (fun i => (w i).1)) k = z.1
    rw [R.apply_symm_apply, wk]

open scoped Topology
open Real

def cutoff (a : E n → ℝ) (m : ℕ) (x : E n) :=
  smoothTransition ((m : ℝ) * a x - 1)

theorem cutoff_smooth {a : E n → ℝ} (ha : ContDiff ℝ ∞ a) (m : ℕ) :
    ContDiff ℝ ∞ (cutoff a m) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul ha).sub contDiff_const)

theorem cutoff_support {a : E n → ℝ} (ha : Continuous a) (m : ℕ) :
    tsupport (cutoff a m) ⊆ {x | 0 < a x} := by
  have hs : Function.support (cutoff a m) ⊆ {x | 1 ≤ (m : ℝ) * a x} := by
    intro x hx
    exact le_of_not_gt fun h => hx (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
  apply (closure_minimal hs (isClosed_le continuous_const (continuous_const.mul ha))).trans
  intro x hx
  change 1 ≤ (m : ℝ) * a x at hx
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hx) (Nat.cast_nonneg _)

theorem cutoff_eventually {a : E n → ℝ} (ha : Continuous a) {x : E n} (hx : 0 < a x) :
    ∀ᶠ m in atTop, cutoff a m =ᶠ[𝓝 x] 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / a x)
  filter_upwards [eventually_ge_atTop N] with m hm
  have h : 2 < (m : ℝ) * a x := (div_lt_iff₀ hx).mp (hN.trans_le (by exact_mod_cast hm))
  filter_upwards [(continuous_const.mul ha).continuousAt.eventually
    (lt_mem_nhds h)] with y hy
  exact smoothTransition.one_of_one_le (by change 2 < (m : ℝ) * a y at hy; linarith)

abbrev axis (j : Fin n) := EuclideanSpace.single j (1 : ℝ)

def Controlled (a : E n → ℝ) (j : Fin n) (φ : E n → ℂ) (s : Set (E n)) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ‖fderiv ℝ a x (axis j)‖ * ‖φ x‖ ≤ C * a x

theorem cutoff_bound {a : E n → ℝ} {j : Fin n} {φ : E n → ℂ} {s : Set (E n)}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ φ) (hc : Controlled a j φ s)
    (hs : ∀ x ∈ s, 0 < a x) :
    ∃ D : ℝ, ∀ m x, x ∈ s →
      ‖partialDeriv j (cutoff a m • φ) x‖ ≤ ‖partialDeriv j φ x‖ + D := by
  obtain ⟨C,hC,H⟩ := hc
  have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ht.continuous_fderiv (by simp)).continuousOn
  refine ⟨|K| * (2*C), fun m x hx => ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hcut := cutoff_smooth ha m
  by_cases h : 2 < (m : ℝ) * a x
  · have he : cutoff a m • φ =ᶠ[𝓝 x] φ := by
      filter_upwards [(continuous_const.mul ha.continuous).continuousAt.eventually
        (lt_mem_nhds h)] with y hy
      change 2 < (m : ℝ) * a y at hy
      simp [cutoff,smoothTransition.one_of_one_le (show 1 ≤ (m : ℝ) * a y - 1 by linarith)]
    unfold partialDeriv
    rw [he.fderiv_eq]
    exact le_add_of_nonneg_right (by positivity)
  have hder : HasFDerivAt (fun y => (m : ℝ) * a y - 1)
      ((m : ℝ) • fderiv ℝ a x) x :=
    (((ha.differentiable (by simp) x).hasFDerivAt.const_smul (m : ℝ)).sub_const 1)
  have hd := (ht.differentiable (by simp) _).hasFDerivAt.comp x hder
  have he : fderiv ℝ (cutoff a m) x = _ := hd.fderiv
  unfold partialDeriv
  rw [fderiv_smul (hcut.differentiable (by simp) x) (hf.differentiable (by simp) x),
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul, cutoff, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)
  · rw [norm_smul,he, ContinuousLinearMap.comp_apply, smul_apply]
    let d := fderiv ℝ smoothTransition (↑m * a x - 1)
    have hk : ‖d‖ ≤ |K| := (hK _ ⟨by linarith [mul_nonneg hm (hs x hx).le],
      by linarith⟩).trans (le_abs_self K)
    refine (mul_le_mul_of_nonneg_right (d.le_opNorm _) (norm_nonneg _)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, mul_assoc, mul_assoc]
    apply mul_le_mul hk _ (by positivity) (abs_nonneg _)
    calc
      _ ≤ (m : ℝ) * (C * a x) := mul_le_mul_of_nonneg_left (H x hx) hm
      _ = (m * a x) * C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_gt h) hC

theorem cutoff_le (a : E n → ℝ) (m : ℕ) (φ : E n → ℂ) (x : E n) :
    ‖(cutoff a m • φ) x‖ ≤ ‖φ x‖ := by
  change ‖cutoff a m x • φ x‖ ≤ _
  rw [norm_smul, cutoff, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)

def Identity (z : Jet p) (j : Fin n) (φ : E n → ℂ) :=
  (∫ x, z.2 j x * φ x ∂cellMeasure p) =
    -(∫ x, z.1 x * partialDeriv j φ x ∂cellMeasure p)

theorem remove_cutoff {z : Jet p} {j : Fin n} {a : E n → ℝ} {φ : E n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ φ) (hc : Controlled a j φ p.region)
    (hs : ∀ x ∈ p.region, 0 < a x) (hm : MeasurableSet p.region)
    (hb : IsCompact (closure p.region))
    (H : ∀ m, Identity z j (cutoff a m • φ)) : Identity z j φ := by
  haveI : IsFiniteMeasure (cellMeasure p) :=
    ⟨by
      rw [cellMeasure, Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hb.measure_lt_top (μ := volume))⟩
  have lim (u : Space p) (f : E n → ℂ) (g : ℕ → E n → ℂ) (D : ℝ)
      (h1 : Continuous f) (h2 : ∀ m, Continuous (g m))
      (h3 : ∀ m x, x ∈ p.region → ‖g m x‖ ≤ ‖f x‖ + D)
      (h4 : ∀ x ∈ p.region, ∀ᶠ m in atTop, g m x = f x) :
      Tendsto (fun m => ∫ x, u x * g m x ∂cellMeasure p) atTop
        (𝓝 (∫ x, u x * f x ∂cellMeasure p)) := by
    obtain ⟨K,hK⟩ := hb.exists_bound_of_continuousOn h1.continuousOn
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ * (K + D))
    · exact fun m => (Lp.aestronglyMeasurable u).mul (h2 m).aestronglyMeasurable
    · exact ((Lp.memLp u).integrable (by norm_num)).norm.mul_const _
    · intro m
      filter_upwards [ae_restrict_mem (μ := euclideanVolume n) hm] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((h3 m x hx).trans
        (add_le_add_left (hK _ (subset_closure hx)) _)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (μ := euclideanVolume n) hm] with x hx
      exact tendsto_const_nhds.congr' ((h4 x hx).mono fun m he =>
        congrArg (u x * ·) he.symm)
  have ev (x) (hx : x ∈ p.region) : ∀ᶠ m in atTop, cutoff a m • φ =ᶠ[𝓝 x] φ :=
    (cutoff_eventually ha.continuous (hs x hx)).mono fun m he =>
      he.mono fun y hy => by simp [hy]
  obtain ⟨D,hD⟩ := cutoff_bound ha hf hc hs
  have hsm (m) := (cutoff_smooth ha m).smul hf
  have l := lim (z.2 j) φ (fun m => cutoff a m • φ) 0 hf.continuous
    (fun m => (hsm m).continuous) (fun m x _ => by simpa using cutoff_le a m φ x)
    (fun x hx => (ev x hx).mono fun _ he => he.eq_of_nhds)
  have r := lim z.1 (partialDeriv j φ) (fun m => partialDeriv j (cutoff a m • φ))
    D (partial_cont hf j) (fun m => partial_cont (hsm m) j) hD
    (fun x hx => (ev x hx).mono fun _ he => by unfold partialDeriv; rw [he.fderiv_eq])
  exact tendsto_nhds_unique (l.congr (fun m => H m)) r.neg

theorem test_faces {ι : Type} [Fintype ι] (a : ι → E n → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hp : ∀ x, x ∈ p.region ↔ ∀ i, 0 < a i x)
    (hb : IsCompact (closure p.region)) {z : Jet p} (hz : z ∈ interiorGraph p)
    {j : Fin n} {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hc : ∀ i, Controlled (a i) j φ p.region) : Identity z j φ := by
  classical
  have hm : MeasurableSet p.region := by
    rw [show p.region = ⋂ i, {x | 0 < a i x} by ext; simp [hp]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (ha i).continuous.measurable
  suffices ∀ s : Finset ι, ∀ f : E n → ℂ, ContDiff ℝ ∞ f →
      (∀ i, Controlled (a i) j f p.region) →
      (∀ i, i ∉ s → tsupport f ⊆ {x | 0 < a i x}) → Identity z j f from
    this Finset.univ φ hf hc (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f h1 _ h3
    have h : tsupport f ⊆ p.region :=
      fun x hx => (hp x).mpr fun i => h3 i (by simp) hx
    exact hz f ⟨h1, hb.of_isClosed_subset (isClosed_tsupport _) (h.trans subset_closure), h⟩ j
  | @insert i s hi ih =>
    intro f h1 h2 h3
    apply remove_cutoff (ha i) h1 (h2 i) (fun x hx => (hp x).mp hx i) hm hb
    intro m
    apply ih _ ((cutoff_smooth (ha i) m).smul h1)
    · intro k
      obtain ⟨C,hC,H⟩ := h2 k
      exact ⟨C,hC,fun x hx => (mul_le_mul_of_nonneg_left
        (cutoff_le _ _ _ x) (norm_nonneg _)).trans (H x hx)⟩
    · intro k hk
      by_cases e : k = i
      · subst k
        exact (tsupport_smul_subset_left (cutoff (a i) m) f).trans (cutoff_support (ha i).continuous m)
      exact (tsupport_smul_subset_right (cutoff (a i) m) f).trans (h3 k (by simp [e,hk]))

def rect (a b : Fin n → ℝ) : Set (E n) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

theorem rect_compact (a b : Fin n → ℝ) : IsCompact (closure (rect a b)) := by
  have h := (isCompact_Icc (a := a) (b := b)).image
    (show Continuous (@WithLp.toLp 2 (Fin n → ℝ)) by fun_prop)
  exact h.of_isClosed_subset isClosed_closure (closure_minimal
    (fun x hx => ⟨x.ofLp,⟨fun i => (hx i).1.le,fun i => (hx i).2.le⟩,rfl⟩) h.isClosed)

theorem face_bound {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ) {s : Set (E n)}
    (hb : IsCompact (closure s)) (j : Fin n) (t : ℝ)
    (h : ∀ x : E n, x j = t → φ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ‖φ x‖ ≤ C * |x j - t| := by
  let F (x : E n) := x - (x j - t) • axis j
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨R,hR⟩ := (hb.union (hb.image hF)).isBounded.subset_closedBall (0 : E n)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨|C|,abs_nonneg _,fun x hx => ?_⟩
  have e := (convex_closedBall (0 : E n) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable (by simp) y) (fun y hy => (hC y hy).trans (le_abs_self C))
    (hR (.inr ⟨x,subset_closure hx,rfl⟩)) (hR (.inl (subset_closure hx)))
  have hz : φ (F x) = 0 := h _ (by simp [F,axis])
  rw [hz,sub_zero, show x - F x = (x j - t) • axis j by unfold F; abel,norm_smul] at e
  simpa [axis,Real.norm_eq_abs] using e

theorem test_rect {a b : Fin n → ℝ} (hp : p.region = rect a b)
    {z : Jet p} (hz : z ∈ interiorGraph p) {j : Fin n} {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ)
    (h0 : ∀ x : E n, x j = a j → φ x = 0)
    (h1 : ∀ x : E n, x j = b j → φ x = 0) : Identity z j φ := by
  let A (i : Fin n × Bool) (x : E n) := if i.2 then b i.1 - x i.1 else x i.1 - a i.1
  have hb : IsCompact (closure p.region) := hp.symm ▸ rect_compact a b
  apply test_faces A _ _ hb hz hf
  · rintro ⟨i,d⟩
    let P : E n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    have he (x : E n) : ‖fderiv ℝ (A (i,d)) x (axis j)‖ = ‖axis j i‖ := by
      cases d
      · rw [show fderiv ℝ (A (i,false)) x = P from (P.hasFDerivAt.sub_const (a i)).fderiv]
        rfl
      · rw [show fderiv ℝ (A (i,true)) x = -P from (P.hasFDerivAt.const_sub (b i)).fderiv]
        simp [P]
    by_cases e : i = j
    · subst i
      cases d
      · obtain ⟨C,hC,H⟩ := face_bound hf hb j _ h0
        refine ⟨C,hC,fun x hx => ?_⟩
        have lt := ((show x ∈ rect a b from hp ▸ hx) j).1
        rw [he]; simpa [axis, A, abs_of_pos (sub_pos.mpr lt)] using H x hx
      · obtain ⟨C,hC,H⟩ := face_bound hf hb j _ h1
        refine ⟨C,hC,fun x hx => ?_⟩
        have lt := ((show x ∈ rect a b from hp ▸ hx) j).2
        rw [he]; simpa [axis, A, abs_of_neg (sub_neg.mpr lt)] using H x hx
    · exact ⟨0, le_rfl, fun x _ => by rw [he]; simp [axis,e]⟩
  · rintro ⟨i,d⟩
    cases d <;> simp [A] <;> fun_prop
  · intro x
    rw [hp]
    simp [rect,A,Prod.forall,Bool.forall_bool]

abbrev Tiles (n : ℕ) := Fin n → Fin 2

def sign (k : Tiles n) (i : Fin n) : ℝ := if k i = 0 then 1 else -1

def mirror (k : Tiles n) : E n ≃ₗᵢ[ℝ] E n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if k i = 0 then .refl ℝ ℝ else .neg ℝ

def unfoldTile (a : Fin n → ℝ) (t : ℝ) (k : Tiles n) : E n ≃ₜ E n :=
  (Homeomorph.addRight (-WithLp.toLp 2 a)).trans
    ((mirror k).toHomeomorph.trans (Homeomorph.addRight
      (WithLp.toLp 2 (fun i => if k i = 0 then 0 else 2*t))))

theorem tile_coord (a : Fin n → ℝ) (t : ℝ) (k : Tiles n) (x : E n) (i : Fin n) :
    unfoldTile a t k x i =
      if k i = 0 then x i - a i else 2*t - (x i - a i) := by
  change mirror k (x + -WithLp.toLp 2 a) i + (if k i = 0 then 0 else 2*t) = _
  by_cases h : k i = 0 <;> simp [mirror,h] <;> ring

def tileRegion (t : ℝ) (k : Tiles n) : Set (E n) :=
  rect (fun i => (k i).val * t) (fun i => ((k i).val + 1 : ℝ) * t)

theorem tile_preserving (a : Fin n → ℝ) (t : ℝ) (k : Tiles n) :
    MeasurePreserving (unfoldTile a t k)
      (volume.restrict (rect a (fun i => a i + t))) (volume.restrict (tileRegion t k)) := by
  have h : MeasurePreserving (unfoldTile a t k) volume volume :=
    (measurePreserving_add_right volume _).comp
      ((mirror k).measurePreserving.comp (measurePreserving_add_right volume _))
  have hm : MeasurableSet (tileRegion t k) := by
    unfold tileRegion rect
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage
      (show Measurable (fun x : E n => x i) by fun_prop)
  have e : (unfoldTile a t k) ⁻¹' tileRegion t k = rect a (fun i => a i + t) := by
    ext x
    apply forall_congr'
    intro i
    rw [tile_coord]
    dsimp only
    generalize k i = b
    fin_cases b <;> norm_num <;> intros <;> constructor <;> intro hh <;> first | linarith | obtain ⟨l,r⟩ := hh; constructor <;> linarith
  rw [← e]
  exact h.restrict_preimage hm

theorem tile_deriv (a : Fin n → ℝ) (t : ℝ) (k : Tiles n) {φ : E n → ℂ}
    (hf : ContDiff ℝ ∞ φ) (j : Fin n) (x : E n) :
    partialDeriv j (φ ∘ unfoldTile a t k) x =
      sign k j • partialDeriv j φ (unfoldTile a t k x) := by
  have h : HasFDerivAt (unfoldTile a t k) (mirror k).toContinuousLinearEquiv.toContinuousLinearMap x :=
    ((mirror k).toContinuousLinearEquiv.hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (-WithLp.toLp 2 a))).add_const _
  have e : mirror k (axis j) = sign k j • axis j := by
    ext i
    by_cases h1 : i = j
    · subst i
      by_cases h2 : k j = 0 <;> simp [mirror,axis,sign,h2]
    by_cases h2 : k j = 0 <;> simp [mirror,axis,sign,h2,h1]
  unfold partialDeriv
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp x h).fderiv]
  change fderiv ℝ φ _ (mirror k (axis j)) = _
  rw [e,map_smul]

theorem tile_smooth (a : Fin n → ℝ) (t : ℝ) (k : Tiles n) :
    ContDiff ℝ ∞ (unfoldTile a t k) := by
  exact ((mirror k).toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.add contDiff_const)).add contDiff_const

def signedTest (a : Fin n → ℝ) (t : ℝ) (φ : E n → ℂ) (j : Fin n) :=
  ∑ k : Tiles n, sign k j • (φ ∘ unfoldTile a t k)

theorem signedTest_faces (a : Fin n → ℝ) (t : ℝ) {φ : E n → ℂ}
    (hp : periodicLift (2*t) φ) (j : Fin n) (x : E n)
    (hx : x j = a j ∨ x j = a j + t) : signedTest a t φ j x = 0 := by
  let e : Equiv.Perm (Tiles n) := Equiv.addRight (Pi.single j 1)
  have flip (k : Tiles n) : e k j = k j + 1 := by simp [e]
  have same (k : Tiles n) (i : Fin n) (hi : i ≠ j) : e k i = k i := by simp [e,hi]
  have val (k : Tiles n) : φ (unfoldTile a t (e k) x) = φ (unfoldTile a t k x) := by
    let m : Fin n → ℤ := Pi.single j (if k j = 0 then 1 else -1)
    rcases hx with hx|hx
    · rw [← hp (unfoldTile a t k x) m]
      congr 1
      ext i
      by_cases h : i = j
      · subst i
        simp only [tile_coord,flip,hx,PiLp.add_apply,WithLp.ofLp_toLp,m,Pi.single_eq_same]
        generalize k j = b
        fin_cases b <;> norm_num <;> ring
      · simp [tile_coord,same k i h,m,h]
    · congr 1
      ext i
      by_cases h : i = j
      · subst i
        simp [tile_coord,hx,two_mul]
      simp [tile_coord,same k i h]
  have neg (k : Tiles n) : sign (e k) j = -sign k j := by
    simp only [sign,flip]
    generalize k j = b
    fin_cases b <;> norm_num
  unfold signedTest
  rw [Finset.sum_apply]
  let f (k : Tiles n) := sign k j • φ (unfoldTile a t k x)
  change ∑ k, f k = 0
  have h : ∑ k, f k = -(∑ k, f k) := by
    refine (Equiv.sum_comp e f).symm.trans ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [f,neg,val]
  exact (mul_eq_zero.mp (show (2 : ℂ) * (∑ k, f k) = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (by norm_num)

theorem signedTest_deriv (a : Fin n → ℝ) (t : ℝ) {φ : E n → ℂ}
    (hf : ContDiff ℝ ∞ φ) (j : Fin n) (x : E n) :
    partialDeriv j (signedTest a t φ j) x =
      ∑ k : Tiles n, partialDeriv j φ (unfoldTile a t k x) := by
  have hd (k : Tiles n) := (hf.comp (tile_smooth a t k)).differentiable (by simp) x
  unfold partialDeriv signedTest
  rw [fderiv_sum (fun k _ => (hd k).const_smul (sign k j)), ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_const_smul (hd k),smul_apply]
  change sign k j • partialDeriv j (φ ∘ unfoldTile a t k) x = _
  rw [tile_deriv a t k hf]
  by_cases h : k j = 0 <;> simp [sign,h,partialDeriv]

theorem signedTest_identity {a : Fin n → ℝ} {t : ℝ}
    (hp : p.region = rect a (fun i => a i + t)) {z : Jet p} (hz : z ∈ interiorGraph p)
    {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ) (hper : periodicLift (2*t) φ) (j : Fin n) :
    Identity z j (signedTest a t φ j) := by
  apply test_rect hp hz
  · unfold signedTest
    rw [show (∑ k : Tiles n, sign k j • (φ ∘ unfoldTile a t k)) = fun x => ∑ k : Tiles n, sign k j • (φ ∘ unfoldTile a t k) x by funext x; rw [Finset.sum_apply]; rfl]
    exact ContDiff.sum fun k _ => (hf.comp (tile_smooth a t k)).const_smul (sign k j)
  · exact fun x hx => signedTest_faces a t hper j x (.inl hx)
  · exact fun x hx => signedTest_faces a t hper j x (.inr hx)

theorem pull_equiv {q : FormData n} (F : E n ≃ₜ E n)
    (h : MeasurePreserving F (cellMeasure q) (cellMeasure p)) :
    ∃ R : Space p ≃ₗ[ℂ] Space q, (∀ u, ‖R u‖ = ‖u‖) ∧
      ∀ u, ⇑(R u) =ᵐ[cellMeasure q] (⇑u ∘ F) := by
  have hi : MeasurePreserving F.symm (cellMeasure p) (cellMeasure q) :=
    MeasurePreserving.symm F.toMeasurableEquiv h
  let T : Space p →ₗ[ℂ] Space q := Lp.compMeasurePreservingₗ ℂ F h
  let S : Space q →ₗ[ℂ] Space p := Lp.compMeasurePreservingₗ ℂ F.symm hi
  have l : Function.LeftInverse S T := by
    intro u
    change Lp.compMeasurePreserving _ hi (Lp.compMeasurePreserving _ h u) = u
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving u (h.comp hi)).trans (Eventually.of_forall fun x => by simp)
  have r : Function.RightInverse S T := by
    intro u
    change Lp.compMeasurePreserving _ h (Lp.compMeasurePreserving _ hi u) = u
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving u (hi.comp h)).trans (Eventually.of_forall fun x => by simp)
  exact ⟨LinearEquiv.ofBijective T ⟨l.injective,r.surjective⟩,
    fun u => Lp.norm_compMeasurePreserving u h, fun u => Lp.coeFn_compMeasurePreserving u h⟩

theorem reflectedSplit (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) {a : Fin n → ℝ}
    {q : FormData n} (hq : q.region = rect a (fun i => a i + t)) :
    let P := torus hn (2*t) 1 (by positivity) zero_lt_one (fun _ => 0) continuous_const
      (fun _ _ => rfl)
    ∃ R : Space P ≃ₗ[ℂ] (Tiles n → Space q),
      (∀ u, ‖u‖^2 = ∑ k, ‖R u k‖^2) ∧
      ∀ (u : Space P) (φ : E n → ℂ), Continuous φ →
        (∫ x, u x * φ x ∂cellMeasure P) =
          ∫ x, ∑ k, R u k x * φ (unfoldTile a t k x) ∂cellMeasure q := by
  intro P
  let Q := fun k : Tiles n => cube hn (2*t) 1 (by positivity) zero_lt_one 2
    (by decide) k false 0
  have hside : 2*t / (↑(2 : ℕ) : ℝ) = t := by norm_num
  have mp (k : Tiles n) : MeasurePreserving (unfoldTile a t k)
      (cellMeasure q) (cellMeasure (Q k)) := by
    unfold cellMeasure
    rw [hq, show (Q k).region = tileRegion t k by simp only [Q,cube,hside]; rfl]
    exact tile_preserving a t k
  choose T hT hcoe using fun k => pull_equiv _ (mp k)
  obtain ⟨S,hs,hS,_⟩ := partition hn (2*t) 1 (by positivity) zero_lt_one (fun _ => 0)
    continuous_const (fun _ _ => rfl) 2 (by decide) false (fun _ => 0)
  let R : Space P ≃ₗ[ℂ] (Tiles n → Space q) := S.trans (LinearEquiv.piCongrRight T)
  refine ⟨R, fun u => (hS u).trans (Finset.sum_congr rfl fun k _ =>
    congrArg (· ^ 2) (hT k (S u k)).symm), ?_⟩
  intro u φ hφ
  have he : cellMeasure P = ∑ k, cellMeasure (Q k) := grid (by positivity) (M := 2) (by decide)
  have le (k) : cellMeasure (Q k) ≤ cellMeasure P := by
    rw [he]
    exact Finset.single_le_sum (f := fun i => cellMeasure (Q i)) (fun _ _ => bot_le)
      (Finset.mem_univ k)
  have hi (k) : Integrable (fun x => u x * φ x) (cellMeasure (Q k)) :=
    ((Lp.memLp u).integrable_mul (cell_mem (p := P) (L := 2*t) rfl hφ)).mono_measure (le k)
  have ae (k) : (fun x => R u k x * φ (unfoldTile a t k x)) =ᵐ[cellMeasure q]
      (fun x => u x * φ x) ∘ unfoldTile a t k := by
    have e : ⇑(S u k) =ᵐ[cellMeasure (Q k)] ⇑u := hs u k
    exact ((hcoe k (S u k)).trans ((mp k).quasiMeasurePreserving.ae_eq_comp e)).mono
      fun x hx => congrArg (· * φ (unfoldTile a t k x)) hx
  refine (congrArg (fun μ => ∫ x, u x * φ x ∂μ) he).trans ?_
  rw [integral_finsetSum_measure fun k _ => hi k, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ =>
      ((mp k).integral_comp (unfoldTile a t k).measurableEmbedding _).symm.trans
        (integral_congr_ae (ae k).symm)
  · exact fun k _ => (((mp k).integrable_comp (hi k).aestronglyMeasurable).mpr (hi k)).congr (ae k).symm

theorem reflect_jet {q : FormData n} {a : Fin n → ℝ} {t : ℝ}
    (hq : q.region = rect a (fun i => a i + t)) (hp : p.bc = .periodic (2*t))
    (R : Space p ≃ₗ[ℂ] (Tiles n → Space q))
    (he : ∀ (u : Space p) (φ : E n → ℂ), Continuous φ →
      (∫ x, u x * φ x ∂cellMeasure p) =
        ∫ x, ∑ k, R u k x * φ (unfoldTile a t k x) ∂cellMeasure q)
    {z : Jet q} (hz : z ∈ interiorGraph q) :
    formJet p (R.symm (fun _ => z.1))
      (fun j => R.symm (fun k => sign k j • z.2 j)) := by
  refine ⟨?_, by simp [hp]⟩
  intro φ hφ j
  rw [hp] at hφ
  obtain ⟨hf,hper⟩ := hφ
  rw [he _ φ hf.continuous,he _ _ (partial_cont hf j)]
  simp only [R.apply_symm_apply]
  have H := signedTest_identity hq hz hf hper j
  refine Eq.trans (integral_congr_ae ?_) (H.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [ae_all_iff.mpr (fun k : Tiles n => Lp.coeFn_smul (sign k j) (z.2 j))]
      with x hx
    rw [signedTest,Finset.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx k]
    change (sign k j • z.2 j x) * φ _ = z.2 j x * (sign k j • φ _)
    rw [smul_mul_assoc,mul_smul_comm]
  · filter_upwards with x
    rw [signedTest_deriv a t hf,Finset.mul_sum]

theorem compact_rect {q : FormData n} (hn : 1 ≤ n) {a : Fin n → ℝ} {t : ℝ}
    (ht : 0 < t) (hq : q.region = rect a (fun i => a i + t))
    (hg : graph q ⊆ interiorGraph q) (B : ℝ) :
    IsCompact (closure (Prod.fst '' {z ∈ graph q | ‖z‖ ≤ B})) := by
  let P := torus hn (2*t) 1 (by positivity) zero_lt_one (fun _ => 0) continuous_const
    (fun _ _ => rfl)
  obtain ⟨_,_,_,hc,_⟩ := embedding hn (2*t) 1 (by positivity) zero_lt_one
    (fun _ => 0) continuous_const (fun _ _ => rfl)
  obtain ⟨R,hs,he⟩ := reflectedSplit hn ht hq
  let r : Space P →ₗ[ℂ] Space q := (LinearMap.proj (0 : Tiles n)).comp R.toLinearMap
  have hr (u : Space P) : ‖r u‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hs u]
    exact Finset.single_le_sum (f := fun i => ‖R u i‖^2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ 0)
  let D := Real.sqrt (∑ _k : Tiles n, B^2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have bound (w : Tiles n → Space q) (hw : ∀ k, ‖w k‖ ≤ B) : ‖R.symm w‖ ≤ D := by
    apply le_of_sq_le_sq _ hD
    unfold D
    rw [hs,R.apply_symm_apply,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
  refine compact_transfer (p := P) hc.2 r hr B D ?_
  intro z hz hb
  refine ⟨(_, _), reflect_jet hq rfl R he (hg hz), ?_, ?_⟩
  · apply max_le
    · exact bound _ (fun _ => (le_max_left _ _).trans hb)
    · apply (pi_norm_le_iff_of_nonneg hD).mpr
      intro j
      apply bound
      intro k
      have H := (norm_le_pi_norm z.2 j).trans ((le_max_right _ _).trans hb)
      by_cases h : k j = 0 <;> simpa [sign,h] using H
  · change R (R.symm (fun _ => z.1)) 0 = z.1
    rw [R.apply_symm_apply]

theorem compact : Expected.compact := by
  intro n hn L h hL hh M hM k d v Q B
  cases d
  · let t := L / (M : ℝ)
    let a := fun i => (k i).val * t
    apply compact_rect (a := a) (t := t) hn (by unfold t; positivity) _ _ B
    · change rect a (fun i => ((k i).val + 1 : ℝ) * t) = _
      simp [a,add_mul]
    · exact fun _ hz => hz.1
  · exact compact_dirichlet hn L h hL hh M hM k v B

end JointExpansions.AN19.Spectral.CubeEmbedding
