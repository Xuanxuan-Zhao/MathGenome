import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.OffVertexTranslation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported
namespace A056.OffVertex

open private A056.WeightPortmanteau.cutoff A056.WeightPortmanteau.testLimit from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau

-- Localize both tests before taking limits, so no global mass bound is needed.
private lemma limit_le {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {v : ℕ → Measure X} {μ : Measure X} [IsLocallyFiniteMeasure μ]
    (hf : ∀ i K, IsCompact K → v i K < ∞)
    (hv : VaguelyConverges atTop v μ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 1))
    (he : ∀ᶠ i in atTop, b i • (v i).map (F (a i)) = v i)
    {O : Set X} (ho : IsOpen O) : μ (F 1 ⁻¹' O) ≤ μ O := by
  have hc (r : ℝ) : Continuous (F r) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hp := ho.preimage (hc 1)
  rw [hp.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hK => ?_
  obtain ⟨f,hs,hi⟩ := A056.WeightPortmanteau.cutoff hK hp hk
  have ht : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨W,hw,hsw,hwo,hcl⟩ := exists_open_between_and_isCompact_closure
    (ht.image (hc 1)) ho (image_subset_iff.mpr hs)
  obtain ⟨g,hg,hj⟩ := A056.WeightPortmanteau.cutoff hcl ho hwo
  have hu : IsCompact (tsupport g) := g.hasCompactSupport
  have hmem : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ x ∈ tsupport f, F r x ∈ W :=
    ht.eventually_forall_of_forall_eventually (P := fun r x => F r x ∈ W)
      fun x hx => hF.continuousAt.eventually (hw.eventually_mem (hsw (mem_image_of_mem _ hx)))
  refine (hi μ ht.measure_lt_top).1.trans (le_trans ?_
    ((hj μ hu.measure_lt_top).2.trans (measure_mono hg)))
  have hl := ENNReal.Tendsto.mul hb (.inl one_ne_zero) (A056.WeightPortmanteau.testLimit hv f) (.inr ENNReal.one_ne_top)
  rw [one_mul] at hl
  apply le_of_tendsto_of_tendsto hl (A056.WeightPortmanteau.testLimit hv g)
  filter_upwards [ha.eventually hmem, he] with i hi' he'
  have eq := congrArg (fun ν : Measure X => ν W) he'
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hc _).measurable hw.measurableSet] at eq
  exact (mul_le_mul_right (α := ℝ≥0∞) ((hi _ (hf i _ ht)).2.trans
    (measure_mono (show tsupport f ⊆ F (a i) ⁻¹' W from fun x hx => hi' x hx))) _).trans
      (eq.le.trans ((measure_mono subset_closure).trans (hj _ (hf i _ hu)).1))

variable {N m : ℕ}
private abbrev B (N m : ℕ) := GrassmannBundle (univ : Set (E N)) m
private abbrev V (N m : ℕ) := Varifold (univ : Set (E N)) m

private def lift (f : E N → E N) (z : B N m) : B N m :=
  (⟨f z.1.val, mem_univ _⟩, z.2)

private lemma cont {f : E N → E N} (h : Continuous f) :
    Continuous (lift (m := m) f) := by unfold lift; fun_prop

private lemma etaCont (y : E N) (r : ℝ) :
    Continuous (lift (m := m) (η y r)) := cont (by unfold η; fun_prop)

private lemma formula (C : V N m) (y : E N) (r : ℝ) (hr : 0 < r) :
    C.ambientRescale y r hr = ENNReal.ofReal (r⁻¹ ^ m) • C.val.map (lift (η y r)) := by
  have hb := C.measurable_rescale_bundleMap y r hr
  let j : GrassmannBundle (η y r '' (univ : Set (E N))) m → B N m :=
    fun z => (⟨z.1.val, mem_univ _⟩, z.2)
  have hj : Measurable j :=
    (measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk measurable_snd
  have he : j ∘ bundleMap (m := m) (C.rescaleDiffeo y r hr) = lift (η y r) := by
    funext z
    exact Prod.ext rfl (Varifold.planeImage_eta z.2 y z.1 r hr)
  have hw : (fun z : B N m =>
      ENNReal.ofReal (planeJacobian (fderiv ℝ (C.rescaleDiffeo y r hr).val.1 z.1) z.2)) =
      fun _ => ENNReal.ofReal (r⁻¹ ^ m) := by
    funext z
    exact congrArg ENNReal.ofReal (Varifold.planeJacobian_eta z.2 y z.1 r hr)
  change (C.rescale y r hr).map j = _
  rw [Varifold.rescale, Varifold.push, hw, withDensity_const, Measure.map_map hj hb, he,
    Measure.map_smul _ (etaCont _ _).measurable.aemeasurable]

private def move (y : E N) (t a : ℝ) : B N m → B N m :=
  lift (fun x => a • x + t • y)

private lemma invariant (C : V N m) (hc : C.IsCone) (y : E N) (t r : ℝ)
    (hr : 0 < r) (ha : 0 < 1 + t * r) :
    ENNReal.ofReal ((1 + t * r) ^ m) •
      (C.ambientRescale y r hr).map (move y t (1 + t * r)) = C.ambientRescale y r hr := by
  have h := hc _ (inv_pos.mpr ha)
  rw [formula, inv_inv] at h
  have hm : Measurable (move (m := m) y t (1 + t * r)) :=
    by unfold move lift; exact (show Continuous _ by fun_prop).measurable
  have he : move (m := m) y t (1 + t * r) ∘ lift (η y r) =
      lift (η y r) ∘ lift (η 0 (1 + t * r)⁻¹) := by
    funext z
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1 + t * r) • (r⁻¹ • (z.1.val - y)) + t • y =
      r⁻¹ • ((1 + t * r)⁻¹⁻¹ • (z.1.val - 0) - y)
    rw [inv_inv, sub_zero, add_smul, one_smul, mul_smul, smul_inv_smul₀ hr.ne',
      add_smul, one_smul, mul_comm t r, mul_smul, add_sub_right_comm, smul_add,
      inv_smul_smul₀ hr.ne', smul_sub t, add_assoc, sub_add_cancel]
  have hη := (etaCont (m := m) y r).measurable
  rw [formula, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hη, he,
    ← Measure.map_map hη (etaCont _ _).measurable, smul_comm,
    ← Measure.map_smul _ hη.aemeasurable, h]

private lemma finite (C : V N m) (y : E N) (r : ℝ) (hr : 0 < r)
    (K : Set (B N m)) (hk : IsCompact K) : C.ambientRescale y r hr K < ∞ := by
  have := C.property.2.2.2.1
  let g : B N m → B N m := lift (fun x => r • x + y)
  have hg : Continuous g := cont (by fun_prop)
  have hs : lift (η y r) ⁻¹' K ⊆ g '' K := by
    intro z hz
    refine ⟨_, hz, Prod.ext (Subtype.ext ?_) rfl⟩
    change r • (r⁻¹ • (z.1.val - y)) + y = z.1.val
    rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
  rw [formula, Measure.smul_apply, smul_eq_mul, Measure.map_apply
    (etaCont _ _).measurable hk.measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono hs).trans_lt (hk.image hg).measure_lt_top)

private lemma bound (C T : V N m) (y : E N) (hc : C.IsCone)
    (ht : C.IsTangentVarifold y T) (t : ℝ) (S : Set (B N m)) :
    T.val (move y t 1 ⁻¹' S) ≤ T.val S := by
  obtain ⟨_,r,hr,hl,_,hv⟩ := ht
  have : LocallyCompactSpace (univ : Set (E N)) := isOpen_univ.locallyCompactSpace
  have : CompactSpace (G N m) := plane_compact N m
  have := T.property.2.2.2.1
  have := T.property.2.2.2.2.1
  have ha : Tendsto (fun i => 1 + t * r i) atTop (𝓝 1) := by
    simpa using (hl.const_mul t).const_add 1
  have hb : Tendsto (fun i => ENNReal.ofReal ((1 + t * r i) ^ m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (ha.pow m)
  have hF : Continuous (Function.uncurry (move (m := m) y t)) := by
    unfold Function.uncurry move lift
    fun_prop
  rw [S.measure_eq_iInf_isOpen T.val]
  refine le_iInf fun O => le_iInf fun hs => le_iInf fun ho => ?_
  refine (measure_mono (preimage_mono (f := move y t 1) hs)).trans
    (limit_le (fun i => finite C y _ (hr i)) hv _ hF ha hb ?_ ho)
  filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one)] with i hi
  exact invariant C hc y t _ (hr i) hi

end A056.OffVertex

namespace A056
open OffVertex

theorem offVertexTranslation {N m : ℕ} (C T : Varifold (univ : Set (E N)) m)
    (y : E N) (hc : C.IsCone) (ht : C.IsTangentVarifold y T) (t : ℝ) :
    T.val.map (fun z => ((⟨z.1.val + t • y, Set.mem_univ _⟩ :
      (Set.univ : Set (E N))), z.2)) = T.val := by
  have he : (fun z : B N m => ((⟨z.1.val + t • y, Set.mem_univ _⟩ :
      (Set.univ : Set (E N))), z.2)) = move y t 1 := by
    unfold move OffVertex.lift
    simp
  have hm : Continuous (move (m := m) y t 1) := by unfold move lift; fun_prop
  rw [he]
  ext S hs
  rw [Measure.map_apply hm.measurable hs]
  refine le_antisymm (bound C T y hc ht t S) ?_
  have h := bound C T y hc ht (-t) (move y t 1 ⁻¹' S)
  rw [preimage_preimage, show (fun x : B N m => move y t 1 (move y (-t) 1 x)) = id from by
    funext z
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [move, OffVertex.lift, add_assoc], preimage_id] at h
  exact h

end A056
