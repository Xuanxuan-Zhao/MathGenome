import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finsupp.Encodable

open Set MeasureTheory TopologicalSpace
open scoped BigOperators
set_option linter.style.haveILetI false

namespace LocalUniformity.Sel

noncomputable section

universe u v
set_option linter.checkUnivs false

abbrev rationalDisc := SelSpec.rationalDisc
abbrev RationalPolynomial := @SelSpec.RationalPolynomial.{u,v}
abbrev rationalAtoms := @SelSpec.rationalAtoms.{u,v}

private theorem measurable_on_fibers {Z J B : Type*} [MeasurableSpace Z] [Countable J]
    [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace B]
    {j : Z → J} (hj : Measurable j) {f : Z → B}
    (h : ∀ s : J, Measurable (fun z : {z // j z = s} => f z)) : Measurable f := by
  intro S hS
  have heq : f ⁻¹' S =
      ⋃ s : J, Subtype.val '' ((fun z : {z // j z = s} => f z) ⁻¹' S) := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists]
    constructor
    · intro hz
      exact ⟨j z, z, rfl, hz, rfl⟩
    · rintro ⟨s, x, hx, hfx, rfl⟩
      exact hfx
  rw [heq]
  exact MeasurableSet.iUnion fun s =>
    (hj (measurableSet_singleton s)).subtype_image (h s hS)

theorem fiberMeasurable : SelSpec.fiberMeasurableStatement.{u,v,w} := by
  intro Z J B _ _ _ _ _ j f hj hf
  exact measurable_on_fibers hj hf

theorem measurableWindows : SelSpec.measurableWindowsStatement.{u,v} := by
  intro Z _ ι _ I hv hL
  apply Measurable.of_eval
  intro i
  let b : Z → ℤ × ℤ := fun z => (⌊(I z i).v⌋, ⌊(I z i).v + (I z i).length⌋)
  have hb : Measurable b := (Int.measurable_floor.comp (hv i)).prodMk
    (Int.measurable_floor.comp ((hv i).add (hL i)))
  exact (measurable_of_countable (fun p : ℤ × ℤ => Finset.Ioc p.1 p.2)).comp hb

private theorem measurable_window_set {Z : Type*} [MeasurableSpace Z]
    (I : Z → ShortInterval) (hv : Measurable fun z => (I z).v)
    (hL : Measurable fun z => (I z).length) :
    Measurable (fun z => (I z).integers) :=
  (measurable_pi_apply ()).comp
    (measurableWindows (fun z (_ : Unit) => I z) (fun _ => hv) (fun _ => hL))

theorem windowAverage : SelSpec.windowAverageStatement.{u} := by
  intro Z _ I w f hv hL hw hf
  apply measurable_on_fibers (measurable_window_set I hv hL)
  intro s
  have heq (z : {z // (I z).integers = s}) :
      (I z).average (f z) (w z) = (∑ n ∈ s, (w z n : ℂ) * f z n) / ((I z).length : ℂ) := by
    rw [ShortInterval.average, z.property]
  simp only [heq]
  exact (Finset.measurable_sum _ fun n _ =>
    ((Complex.continuous_ofReal.measurable.comp (hw n)).mul (hf n)).comp measurable_subtype_coe).div
      ((Complex.continuous_ofReal.measurable.comp hL).comp measurable_subtype_coe)

theorem windowAverageIntegrable : SelSpec.windowAverageIntegrableStatement.{u} := by
  intro Z _ μ S I w f J L C hS hμ hv hlen hw hf hL hC h
  refine IntegrableOn.of_bound hμ
    (windowAverage I w f hv hlen hw hf).aestronglyMeasurable (J.card * C / L) ?_
  rw [ae_restrict_iff' hS]
  filter_upwards [] with z hz
  obtain ⟨hsub, hlen', hsum⟩ := h z hz
  have hpos := hL.trans_le hlen'
  rw [ShortInterval.average, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc
    _ ≤ ((I z).integers.card * C) / (I z).length := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact (norm_sum_le _ _).trans (by
        simpa using Finset.sum_le_sum hsum)
    _ ≤ (J.card * C) / (I z).length := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hC
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hL hlen'

private theorem iSup_of_denseRange {X ι : Type*} [TopologicalSpace X] [Nonempty ι]
    {r : ι → X} (hr : DenseRange r) {f : X → ℝ} (hf : Continuous f)
    (hb : BddAbove (range f)) : (⨆ x, f x) = ⨆ i, f (r i) := by
  have hb' : BddAbove (range fun i => f (r i)) :=
    hb.mono (by rintro _ ⟨i, rfl⟩; exact mem_range_self _)
  letI : Nonempty X := ⟨r (Classical.choice ‹Nonempty ι›)⟩
  apply le_antisymm
  · apply ciSup_le
    intro x
    exact (closure_minimal (fun y (hy : y ∈ range r) => by
      obtain ⟨i, rfl⟩ := hy
      exact le_ciSup hb' i) (isClosed_Iic.preimage hf)) (hr x)
  · exact ciSup_le fun i => le_ciSup hb (r i)

private theorem iInf_of_denseRange {X ι : Type*} [TopologicalSpace X] [Nonempty ι]
    {r : ι → X} (hr : DenseRange r) {f : X → ℝ} (hf : Continuous f)
    (hb : BddBelow (range f)) : (⨅ x, f x) = ⨅ i, f (r i) := by
  have hb' : BddBelow (range fun i => f (r i)) :=
    hb.mono (by rintro _ ⟨i, rfl⟩; exact mem_range_self _)
  letI : Nonempty X := ⟨r (Classical.choice ‹Nonempty ι›)⟩
  apply le_antisymm
  · exact le_ciInf fun i => ciInf_le hb (r i)
  · apply le_ciInf
    intro x
    exact (closure_minimal (fun y (hy : y ∈ range r) => by
      obtain ⟨i, rfl⟩ := hy
      exact ciInf_le hb' i) (isClosed_Ici.preimage hf)) (hr x)

private theorem compact_bddAbove_range {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) : BddAbove (range f) :=
  (isCompact_range hf).bddAbove

private theorem compact_bddBelow_range {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) : BddBelow (range f) :=
  (isCompact_range hf).bddBelow

private theorem measurable_sample_sup {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X]
    (f : Z → X → ℝ) (hc : ∀ z, Continuous (f z))
    (hm : ∀ t, Measurable fun z => f z t) (hb : ∀ z, BddAbove (range (f z))) :
    Measurable fun z => ⨆ t, f z t := by
  obtain ⟨r, hr⟩ := exists_dense_seq X
  simp_rw [iSup_of_denseRange hr (hc _) (hb _)]
  exact Measurable.iSup (fun i => hm (r i))

theorem windowSup : SelSpec.windowSupStatement.{u} := by
  intro Z _ J T f hJ hne hk hc hm
  apply measurable_on_fibers hJ
  intro s
  have heq : ∀ z : {z // J z = s},
      (⨆ t : T (J z), f (J z) ⟨z, rfl⟩ t) = ⨆ t : T s, f s z t := by
    rintro ⟨z, hz⟩
    subst s
    rfl
  simp only [heq]
  letI : Nonempty (T s) := (hne s).to_subtype
  refine measurable_sample_sup (fun z (t : T s) => f s z t)
    (fun z => (hc s z).comp continuous_subtype_val) (fun t => hm s t) ?_
  intro z
  refine ((hk s).bddAbove_image (hc s z).continuousOn).mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨t, subset_closure t.property, rfl⟩

theorem discrepancy : SelSpec.discrepancyStatement.{u,v,w} := by
  intro Z _ P _ _ T _ _ _ _ f hc hm
  refine ⟨fun z => ?_, ?_⟩
  · simpa only [image_univ, iSup] using
      (isCompact_univ : IsCompact (univ : Set T)).continuous_sSup (hc z)
  · exact measurable_sample_sup (fun (p : Z × P) t => f p.1 p.2 t)
      (fun p => (hc p.1).comp (continuous_const.prodMk continuous_id)) hm
      (fun p => compact_bddAbove_range ((hc p.1).comp (continuous_const.prodMk continuous_id)))

private theorem measurable_first {Z : Type*} [MeasurableSpace Z]
    (P : Z → ℕ → Prop) [∀ z j, Decidable (P z j)]
    (hex : ∀ z, ∃ j, P z j) (hm : ∀ j, MeasurableSet {z | P z j}) :
    Measurable (fun z => Nat.find (hex z)) := by
  apply measurable_to_countable'
  intro j
  have heq : (fun z => Nat.find (hex z)) ⁻¹' ({j} : Set ℕ) =
      {z | P z j} ∩ ⋂ i : Fin j, {z | ¬P z i} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h
      refine ⟨h ▸ Nat.find_spec (hex z), fun i => Nat.find_min (hex z) ?_⟩
      simpa only [h] using i.isLt
    · rintro ⟨hp, hmin⟩
      refine le_antisymm (Nat.find_min' (hex z) hp) (le_of_not_gt fun h => ?_)
      exact hmin ⟨_, h⟩ (Nat.find_spec (hex z))
  rw [heq]
  exact (hm j).inter (MeasurableSet.iInter fun i => (hm i).compl)

theorem windowSupSelection : SelSpec.windowSupSelectionStatement.{u} := by
  classical
  intro Z _ J T f hJ hne hk hc hm ε hε
  have chooseOnCell (s : Finset ℤ) :
      ∃ a : {z // J z = s} → T s, Measurable a ∧
        ∀ z, (⨆ t : T s, f s z t) - ε < f s z (a z) := by
    letI : Nonempty (T s) := (hne s).to_subtype
    obtain ⟨r, hr⟩ := exists_dense_seq (T s)
    let g := fun z (i : ℕ) => f s z (r i)
    have heq (z : {z // J z = s}) : (⨆ t : T s, f s z t) = ⨆ i, g z i := by
      apply iSup_of_denseRange hr ((hc s z).comp continuous_subtype_val)
      refine ((hk s).bddAbove_image (hc s z).continuousOn).mono ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨t, subset_closure t.property, rfl⟩
    let P := fun z i => (⨆ j, g z j) - ε < g z i
    have hex (z : {z // J z = s}) : ∃ i, P z i :=
      exists_lt_of_lt_ciSup (sub_lt_self _ hε)
    have hmeas : Measurable (fun z => Nat.find (hex z)) := by
      apply measurable_first
      intro j
      exact measurableSet_lt ((Measurable.iSup (fun i => hm s (r i))).sub measurable_const)
        (hm s (r j))
    refine ⟨fun z => r (Nat.find (hex z)), (measurable_of_countable r).comp hmeas, ?_⟩
    intro z
    rw [heq]
    exact Nat.find_spec (hex z)
  choose a ha hopt using chooseOnCell
  let pad (s : Finset ℤ) (t : T s) (n : ℤ) :=
    if h : n ∈ s then t.val ⟨n, h⟩ else 0
  let b : Z → IntegerSequence := fun z => pad (J z) (a (J z) ⟨z, rfl⟩)
  refine ⟨b, ?_, ?_, ?_⟩
  · apply measurable_on_fibers hJ
    intro s
    have heq : (fun z : {z // J z = s} => b z) = fun z => pad s (a s z) := by
      funext z
      obtain ⟨z, hz⟩ := z
      subst s
      rfl
    rw [heq]
    refine (show Measurable (pad s) from ?_).comp (ha s)
    apply Measurable.of_eval
    intro n
    by_cases hn : n ∈ s
    · simp only [pad, dite_eq_left hn]
      exact (measurable_pi_apply (⟨n, hn⟩ : s)).comp measurable_subtype_coe
    · simpa only [pad, dite_eq_right hn] using (measurable_const (a := (0 : ℂ)))
  · intro z n hn
    exact dite_eq_right hn
  · intro z
    have heq : (fun n : J z => b z n) = (a (J z) ⟨z, rfl⟩).val := by
      funext n
      simp only [b, pad, dite_eq_left n.property, Subtype.coe_eta]
    rw [heq]
    exact ⟨(a (J z) ⟨z, rfl⟩).property, hopt (J z) ⟨z, rfl⟩⟩

theorem selection : SelSpec.selectionStatement.{u,v,w} := by
  classical
  intro Z _ A _ _ _ U _ _ _ a₀ u₀ D ha₀ hu₀ hc hm
  dsimp only
  letI : Nonempty A := ⟨a₀ 0⟩
  letI : Nonempty U := ⟨u₀ 0⟩
  let m := fun z a => ⨅ u, D z a u
  let e := fun z => ⨆ a, m z a
  have hcont (z : Z) : Continuous (m z) := by
    simpa only [m, image_univ, iInf] using
      (isCompact_univ : IsCompact (univ : Set U)).continuous_sInf (hc z)
  have hb (z : Z) (a : A) : BddBelow (range (D z a)) :=
    compact_bddBelow_range ((hc z).comp (continuous_const.prodMk continuous_id))
  have hmin (z : Z) (a : A) : m z a = ⨅ j, D z a (u₀ j) :=
    iInf_of_denseRange hu₀ ((hc z).comp (continuous_const.prodMk continuous_id)) (hb z a)
  have hmax (z : Z) : e z = ⨆ i, m z (a₀ i) :=
    iSup_of_denseRange ha₀ (hcont z) (compact_bddAbove_range (hcont z))
  have hm' : Measurable (fun p : Z × A => m p.1 p.2) := by
    simp_rw [hmin]
    exact Measurable.iInf hm
  refine ⟨hmin, ?_, hm', ?_, ?_⟩
  · intro z
    change e z = ⨆ i, ⨅ j, D z (a₀ i) (u₀ j)
    rw [hmax]
    exact congrArg iSup (funext fun i => hmin z (a₀ i))
  · change Measurable e
    rw [show e = (fun z => ⨆ i, m z (a₀ i)) from funext hmax]
    exact Measurable.iSup fun i => hm'.comp (measurable_id.prodMk measurable_const)
  · intro a ha ε hε S uZero hS hZero
    let P := fun z j => D z (a z) (u₀ j) < m z (a z) + ε
    have hex (z : Z) : ∃ j, P z j := by
      change ∃ j, D z (a z) (u₀ j) < m z (a z) + ε
      rw [hmin]
      exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)
    let j := fun z => Nat.find (hex z)
    have hj : Measurable j := measurable_first P hex (fun i =>
      measurableSet_lt ((hm i).comp (measurable_id.prodMk ha))
        ((hm'.comp (measurable_id.prodMk ha)).add measurable_const))
    let u := S.piecewise (fun _ => uZero) (fun z => u₀ (j z))
    refine ⟨j, u, hj, measurable_const.piecewise hS ((measurable_of_countable _).comp hj),
      fun z => ⟨Nat.find_spec (hex z), fun i hi => le_of_not_gt (Nat.find_min (hex z) hi)⟩,
      fun z hz => piecewise_eq_of_mem S _ _ hz,
      fun z hz => piecewise_eq_of_notMem S _ _ hz, ?_⟩
    intro z
    have hopt : D z (a z) (u z) < m z (a z) + ε := by
      by_cases hz : z ∈ S
      · simpa only [u, piecewise_eq_of_mem S _ _ hz, hZero z hz] using
          lt_add_of_pos_right (m z (a z)) hε
      · simpa only [u, piecewise_eq_of_notMem S _ _ hz] using Nat.find_spec (hex z)
    exact ⟨hopt, hopt.trans_le (add_le_add_left
      (le_ciSup (compact_bddAbove_range (hcont z)) (a z)) ε)⟩

private theorem closure_inter_of_dense_open {X : Type*} [TopologicalSpace X]
    {s V K : Set X} (hs : Dense s) (hV : IsOpen V) (hVK : closure V = K)
    (hK : IsClosed K) : closure (K ∩ s) = K := by
  refine (closure_minimal inter_subset_left hK).antisymm ?_
  rw [← hVK]
  exact closure_minimal
    ((hs.open_subset_closure_inter hV).trans (closure_mono (fun _ h =>
      ⟨hVK ▸ subset_closure h.1, h.2⟩))) isClosed_closure

theorem rationalDiscDense : SelSpec.rationalDiscStatement := by
  let c := fun q : ℚ × ℚ => Complex.equivRealProdCLM.symm ((q.1 : ℝ), (q.2 : ℝ))
  have h : DenseRange c := Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous
  exact ⟨(countable_range c).mono inter_subset_right,
    closure_inter_of_dense_open h Metric.isOpen_ball (closure_ball 0 one_ne_zero)
      Metric.isClosed_closedBall⟩

theorem rationalConvexHull : SelSpec.rationalConvexHullStatement.{u} := by
  intro E _ _ _ _ S T hS hST
  letI : Countable S := hS.to_subtype
  refine ⟨?_, ?_⟩
  · letI : Convexity.ConvexSpace ℚ E := Convexity.ConvexSpace.ofModule
    rw [Set.convexHull_eq_range_iConvexComb]
    letI : Countable (Convexity.StdSimplex ℚ S) :=
      Function.Injective.countable (f := fun x : Convexity.StdSimplex ℚ S => x.weights)
        (fun x y h => by cases x; cases y; congr)
    exact countable_range _
  · let K := closure (convexHull ℚ S)
    have hq : Convex ℚ K := by
      letI : ContinuousConstSMul ℚ E :=
        ⟨fun q => by simpa only [Rat.cast_smul_eq_qsmul ℝ] using
          (continuous_const_smul (q : ℝ) : Continuous (fun x : E => (q : ℝ) • x))⟩
      exact (convex_convexHull ℚ S).closure
    have hr : Convex ℝ K := by
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      let g : ℝ → E := fun t => t • x + (1 - t) • y
      have hg : Continuous g := (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
      have hd : Icc (0 : ℝ) 1 ⊆ closure
          (Icc (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))) := by
        rw [closure_inter_of_dense_open Rat.denseRange_cast isOpen_Ioo
          (closure_Ioo zero_ne_one) isClosed_Icc]
      have hsub : Icc (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ)) ⊆ g ⁻¹' K := by
        rintro _ ⟨hqmem, q, rfl⟩
        have hq0 : 0 ≤ q := Rat.cast_nonneg.mp hqmem.1
        have hq1 : q ≤ 1 := Rat.cast_le.mp (by simpa only [Rat.cast_one] using hqmem.2)
        have hh := hq hx hy hq0 (sub_nonneg.mpr hq1)
          (add_sub_cancel _ _ : q + (1 - q) = 1)
        simpa [g, ← Rat.cast_smul_eq_qsmul ℝ] using hh
      have ham : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, by linarith⟩
      have hga : g a ∈ K := closure_minimal hsub (isClosed_closure.preimage hg) (hd ham)
      simpa only [g, show 1 - a = b by linarith] using hga
    apply Subset.antisymm
    · refine closure_minimal (convexHull_min ?_ ?_) isClosed_closure
      · exact (show S ⊆ closure T from hST ▸ subset_closure).trans
          (closure_mono (subset_convexHull ℝ T))
      · intro x hx y hy a b ha hb hab
        have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
        simpa only [Rat.cast_smul_eq_qsmul ℝ] using
          (convex_convexHull ℝ T).closure hx hy (by exact_mod_cast ha) (by exact_mod_cast hb) hab'
    · exact closure_minimal (convexHull_min
        ((show T ⊆ closure S from hST.symm ▸ subset_closure).trans
          (closure_mono (subset_convexHull ℚ S))) hr) isClosed_closure

private theorem observable_continuous {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {F : M.Quotient → ℂ} (hF : B.LipschitzObservable F) : Continuous F := by
  obtain ⟨m, hm, heq⟩ := (ChainMetric.quotientMetric N k d M B).1
  obtain ⟨C, hC, hLip⟩ := hF
  have h : @Continuous _ _ m.toUniformSpace.toTopologicalSpace _ F := by
    letI := m
    have hL : LipschitzWith ⟨C, hC⟩ F := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm]
      change ‖F x - F y‖ ≤ C * m.toDist.dist x y
      rw [heq]
      exact hLip x y
    exact hL.continuous
  rwa [hm] at h

theorem rationalAtomsDense : SelSpec.rationalAtomsStatement.{u,v} := by
  classical
  intro N k d M B F I hF
  choose tail htail hLayer using fun i : Fin (k + 1) => B.adapted_tail i
  let R := Fin (k + 1) → Fin d → ℝ
  let Q := Fin (k + 1) → Fin d → ℚ
  let mask : R → R := fun r i j => if tail i ≤ (j : ℕ) then r i j else 0
  let C : R → Fin (k + 1) → N.Algebra := fun r i => B.basis.equivFun.symm (mask r i)
  have hC (r : R) (i : Fin (k + 1)) : C r i ∈ M.lieLayer i := by
    rw [hLayer i]
    apply B.basis.mem_span_image.mpr
    intro j hj
    by_contra hj'
    have hzero : B.basis.repr (C r i) j = 0 := by
      change B.basis.equivFun (B.basis.equivFun.symm (mask r i)) j = 0
      rw [LinearEquiv.apply_symm_apply]
      exact ite_eq_right hj'
    exact (Finsupp.mem_support_iff.mp hj) hzero
  let p : R → M.AdaptedPolynomial := fun r => ⟨C r, hC r⟩
  have hrecover (g : M.AdaptedPolynomial) :
      p (fun i => B.basis.equivFun (g.coefficient i)) = g := by
    cases g with
    | mk a ha =>
      unfold p
      congr 1
      funext i
      change B.basis.equivFun.symm (mask (fun i => B.basis.equivFun (a i)) i) = a i
      apply B.basis.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext j
      by_cases hj : tail i ≤ (j : ℕ)
      · exact ite_eq_left hj
      · rw [show mask (fun i => B.basis.equivFun (a i)) i j = 0 from ite_eq_right hj]
        symm
        change B.basis.repr (a i) j = 0
        have hmem : a i ∈ basisTail (fun l => B.basis l) (tail i) := by
          change a i ∈ (basisTail (fun l => B.basis l) (tail i) : Set N.Algebra)
          rw [← hLayer i]
          exact ha i
        by_contra hn
        exact hj (B.basis.mem_span_image.mp hmem (Finsupp.mem_support_iff.mpr hn))
  have hsurj : Function.Surjective p := fun g => ⟨_, hrecover g⟩
  let cast : Q → R := fun q i j => (q i j : ℝ)
  have hcast : DenseRange cast :=
    DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))
  have hrat (q : Q) : SelSpec.RationalPolynomial B (p (cast q)) := by
    intro i j
    change ∃ a : ℚ, (a : ℝ) = B.basis.equivFun (B.basis.equivFun.symm (mask (cast q) i)) j
    rw [LinearEquiv.apply_symm_apply]
    by_cases hj : tail i ≤ (j : ℕ)
    · exact ⟨q i j, (ite_eq_left hj).symm⟩
    · exact ⟨0, by simpa only [Rat.cast_zero] using (ite_eq_right hj : mask (cast q) i j = 0).symm⟩
  have hsurjQ (g : M.AdaptedPolynomial) (hg : SelSpec.RationalPolynomial B g) :
      ∃ q : Q, p (cast q) = g := by
    choose q hq using hg
    have hq' : cast q = fun i => B.basis.equivFun (g.coefficient i) := by
      funext i j
      exact hq i j
    exact ⟨q, hq' ▸ hrecover g⟩
  let ev : ℂ × R → IntervalSample I := fun x =>
    sampleOn I (fun n => x.1 * AtomSpec.nilsequence F (p x.2) n)
  have hEv : Continuous ev := by
    apply continuous_pi
    intro n
    have hExp : Continuous (N.exp : N.Algebra → N.G) :=
      (ExpDerivative.smoothExponential N).continuous
    refine continuous_fst.mul ((observable_continuous hF).comp
      (QuotientGroup.continuous_mk.comp (hExp.comp ?_)))
    refine continuous_finsetSum _ (fun i _ => continuous_const.smul ?_)
    apply B.basis.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
    apply continuous_pi
    intro j
    by_cases hj : tail i ≤ (j : ℕ)
    · simp only [mask, ite_eq_left hj]
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd : Continuous (Prod.snd : ℂ × R → R)))
    · simpa only [mask, ite_eq_right hj] using (continuous_const : Continuous (fun _ : ℂ × R => (0 : ℝ)))
  let E := SelSpec.rationalDisc ×ˢ range cast
  have heq : SelSpec.rationalAtoms B F I = {0} ∪ ev '' E := by
    ext x
    constructor
    · rintro (hx | ⟨c, g, hc, hg, rfl⟩)
      · exact Or.inl hx
      · obtain ⟨q, rfl⟩ := hsurjQ g hg
        exact Or.inr ⟨(c, cast q), ⟨hc, mem_range_self q⟩, rfl⟩
    · rintro (hx | ⟨⟨c, r⟩, ⟨hc, ⟨q, rfl⟩⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨c, p (cast q), hc, hrat q, rfl⟩
  refine ⟨heq ▸ (countable_singleton _).union
    ((rationalDiscDense.1.prod (countable_range cast)).image ev), ?_⟩
  have hsub : SelSpec.rationalAtoms B F I ⊆ AtomSpec.atomSet F I := by
    rintro x (hx | ⟨c, g, hc, _, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨c, g, mem_closedBall_zero_iff.mp hc.1, rfl⟩
  refine (closure_mono hsub).antisymm (closure_minimal ?_ isClosed_closure)
  rintro x (hx | ⟨c, g, hc, rfl⟩)
  · exact subset_closure (Or.inl hx)
  · obtain ⟨r, rfl⟩ := hsurj g
    have hh : (c, r) ∈ closure E := by
      change (c, r) ∈ closure (SelSpec.rationalDisc ×ˢ range cast)
      rw [closure_prod_eq, rationalDiscDense.2]
      exact ⟨mem_closedBall_zero_iff.mpr hc, hcast r⟩
    exact closure_mono (by rw [heq]; exact subset_union_right)
      (image_closure_subset_closure_image hEv ⟨(c, r), hh, rfl⟩)

theorem atomHullList : SelSpec.atomHullListStatement.{u,v} := by
  classical
  intro N k d M B F hF ι _ I
  dsimp only
  let S := fun p => convexHull ℚ (SelSpec.rationalAtoms B F (I p))
  have hc p := rationalConvexHull (rationalAtomsDense B F (I p) hF.2.1).1
    (rationalAtomsDense B F (I p) hF.2.1).2
  have hS : (Set.pi univ S).Countable := countable_univ_pi (fun p => (hc p).1)
  have hz (p : ι) : 0 ∈ S p := subset_convexHull ℚ _ (Or.inl rfl)
  have hn : (Set.pi univ S).Nonempty := ⟨fun _ => 0, fun p _ => hz p⟩
  obtain ⟨a, ha⟩ := (Set.countable_iff_exists_surjective hn).mp hS
  refine ⟨isCompact_univ_pi (fun p => ?_), fun i => a i, ?_, ?_⟩
  · refine (isCompact_closedBall (0 : IntervalSample (I p)) 1).of_isClosed_subset
      isClosed_closure ?_
    intro x hx
    exact mem_closedBall_zero_iff.mpr (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr
      (Atoms.closedAtomHullUnitBound B F (I p) hF x hx))
  · exact fun i p => (a i).property p (mem_univ p)
  · have heq : (range fun i => (a i : ∀ p, IntervalSample (I p))) = Set.pi univ S := by
      exact (ha.range_comp Subtype.val).trans Subtype.range_coe
    rw [heq, closure_pi_set]
    exact Set.pi_congr rfl (fun p _ => (hc p).2)

/-- The rational lists also give dense ranges in the subtype with the induced
topology, as used for the input and output types in the selection theorem. -/
theorem atomHullDenseLists {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (F : M.Quotient → ℂ) (hF : AtomSpec.IsFixedObservable B F)
    (ι : Type) [Fintype ι] (I : ι → ShortInterval) :
    let T := Set.pi univ (fun p => AtomSpec.closedAtomHull F (I p))
    IsCompact T ∧ ∃ a : ℕ → T, DenseRange a ∧
      ∀ i p, (a i).val p ∈ convexHull ℚ (SelSpec.rationalAtoms B F (I p)) := by
  dsimp only
  obtain ⟨hK, a, ha, hclose⟩ := atomHullList B F hF ι I
  let T := Set.pi univ (fun p => AtomSpec.closedAtomHull F (I p))
  let a' : ℕ → T := fun i => ⟨a i, by
    change a i ∈ Set.pi univ (fun p => AtomSpec.closedAtomHull F (I p))
    rw [← hclose]
    exact subset_closure (mem_range_self i)⟩
  refine ⟨hK, a', ?_, ha⟩
  intro x
  apply closure_subtype.mpr
  change x.val ∈ closure (Subtype.val '' range a')
  rw [← range_comp]
  change x.val ∈ closure (range a)
  rw [hclose]
  exact x.property

private theorem bounded_samples_compact {s : Finset ℤ} {T : Set (s → ℂ)}
    (hT : ∀ t ∈ T, ∀ n, ‖t n‖ ≤ 1) : IsCompact (closure T) := by
  apply (isCompact_closedBall (0 : s → ℂ) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro t ht
  exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (hT t ht))

theorem localCorrelation : SelSpec.localCorrelationStatement.{u,v} := by
  classical
  intro N k d M B F hF f hf
  let p : M.AdaptedPolynomial := ⟨fun _ => 0, fun i => by
    change N.exp 0 ∈ M.layer i
    rw [(ExpDerivative.exponential N).1.1]
    exact (M.layer i).one_mem⟩
  letI : Nonempty M.AdaptedPolynomial := ⟨p⟩
  have hmeas H : Measurable (fun x => AtomSpec.localCorrelation F f x H) := by
    let J : ℝ → Finset ℤ := fun x => (ShortInterval.mk x H).integers
    let test : (s : Finset ℤ) → M.AdaptedPolynomial → (s → ℂ) :=
      fun s g n => AtomSpec.nilsequence F g n
    let T : (s : Finset ℤ) → Set (s → ℂ) := fun s => range (test s)
    let D : (s : Finset ℤ) → {x // J x = s} → (s → ℂ) → ℝ :=
      fun s _ t => ‖∑ n : s, zeroExtend f n * t n‖
    have hJ : Measurable J := measurable_window_set (fun x => ⟨x, H⟩)
      measurable_id measurable_const
    have hne (s : Finset ℤ) : (T s).Nonempty := by
      exact ⟨test s p, mem_range_self p⟩
    have hk (s : Finset ℤ) : IsCompact (closure (T s)) := by
      apply bounded_samples_compact
      rintro _ ⟨g, rfl⟩ n
      exact hF.2.2 _
    have hc (s : Finset ℤ) (x : {x // J x = s}) : Continuous (D s x) :=
      (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_apply n)).norm
    have hEq (x : ℝ) :
        AtomSpec.localCorrelation F f x H = ⨆ t : T (J x), D (J x) ⟨x, rfl⟩ t := by
      let project : M.AdaptedPolynomial → T (J x) := fun g => ⟨test (J x) g, mem_range_self g⟩
      have hp : Function.Surjective project := by
        rintro ⟨t, g, rfl⟩
        exact ⟨g, rfl⟩
      have hFuns : (fun g : M.AdaptedPolynomial =>
          ‖∑ n ∈ (ShortInterval.mk x H).integers, zeroExtend f n * AtomSpec.nilsequence F g n‖) =
          (fun g => D (J x) ⟨x, rfl⟩ (project g)) := by
        funext g
        change ‖∑ n ∈ J x, zeroExtend f n * AtomSpec.nilsequence F g n‖ =
          ‖∑ n : J x, (fun n : ℤ => zeroExtend f n * AtomSpec.nilsequence F g n) n‖
        exact congrArg norm (Finset.sum_coe_sort (J x)
          (fun n : ℤ => zeroExtend f n * AtomSpec.nilsequence F g n)).symm
      unfold AtomSpec.localCorrelation
      rw [hFuns]
      exact congrArg sSup (hp.range_comp (fun t => D (J x) ⟨x, rfl⟩ t))
    simp_rw [hEq]
    exact windowSup J T D hJ hne hk hc (fun _ _ => measurable_const)
  refine ⟨hmeas, ?_⟩
  intro X H hH hHX
  let s := Finset.Ioc ⌊X⌋ ⌊2 * X + H⌋
  apply IntegrableOn.of_bound (C := (s.card : ℝ)) measure_Icc_lt_top (hmeas H).aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [] with x hx
  have hsub : (ShortInterval.mk x H).integers ⊆ s := Finset.Ioc_subset_Ioc
    (Int.floor_mono hx.1) (Int.floor_mono (add_le_add_left hx.2 H))
  have hf' n : ‖zeroExtend f n‖ ≤ 1 := by
    unfold zeroExtend
    split
    · exact hf n.toNat (Int.pos_iff_toNat_pos.mp ‹0 < n›)
    · simp
  have hbound (g : M.AdaptedPolynomial) :
      ‖∑ n ∈ (ShortInterval.mk x H).integers, zeroExtend f n * AtomSpec.nilsequence F g n‖ ≤ s.card :=
    calc
      _ ≤ ∑ n ∈ (ShortInterval.mk x H).integers,
          ‖zeroExtend f n * AtomSpec.nilsequence F g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (ShortInterval.mk x H).integers, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hf' n)).trans (hF.2.2 _)
      _ ≤ _ := by
        simpa using (show ((ShortInterval.mk x H).integers.card : ℝ) ≤ s.card by
          exact_mod_cast Finset.card_le_card hsub)
  have hn : 0 ≤ AtomSpec.localCorrelation F f x H :=
    Real.iSup_nonneg (fun _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn]
  exact ciSup_le (fun g => hbound g)

end

end LocalUniformity.Sel
