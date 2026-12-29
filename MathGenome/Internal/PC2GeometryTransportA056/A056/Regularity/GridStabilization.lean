import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridStabilization
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CubicalRigidity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridSkeleton
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Real.Cardinality

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridExpectations
noncomputable section
open MeasureTheory Filter Set A056.GridSweep
open scoped ENNReal NNReal Topology
namespace A056.GridStabilization
open private slope from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridSkeleton
variable {N : ℕ} {m : ℤ} {δ η : ℝ}

private lemma countCubical (N : ℕ) (m : ℤ) (δ : ℝ) :
    {B : PolyhedralChain N m | IsCubical δ B}.Countable := by
  let G := gridGenerators N δ m
  have hg : G.Countable := by
    cases m with
    | negSucc k => exact countable_empty
    | ofNat k =>
      apply (countable_range (fun u : (Fin N → ℤ) × (Fin k ↪ Fin N) =>
        gridFaceCurrent δ u.1 k u.2)).mono
      rintro T ⟨z,a,rfl⟩
      exact ⟨(z,a),rfl⟩
  have : Countable G := hg
  let f : G × ℤ → AmbientCurrent N m := fun u => u.2 • u.1.val
  have h : (cubicalGroup N δ m : Set (AmbientCurrent N m)).Countable := by
    apply (countable_range (fun l : List (G × ℤ) => (l.map f).sum)).mono
    intro T ht
    change T ∈ AddSubgroup.closure G at ht
    induction ht using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨[(⟨x,hx⟩,1)],by simp [f]⟩
    | zero => exact ⟨[],rfl⟩
    | add x y _ _ a b =>
      obtain ⟨l,rfl⟩ := a
      obtain ⟨r,rfl⟩ := b
      exact ⟨l ++ r,by simp⟩
    | neg x _ a =>
      obtain ⟨l,rfl⟩ := a
      refine ⟨l.map (fun u => (u.1,-u.2)),?_⟩
      simp [List.map_map,Function.comp_def,f]
      simpa only [List.map_map,Function.comp_def] using (List.sum_neg (l.map f)).symm
  exact h.preimage Subtype.val_injective

private def K (a : ℝ) : ℝ≥0 := Real.toNNReal ((2*a)⁻¹)

private lemma coordinateLip {a : ℝ} (ha : 0 < a) (_hd : 0 < δ)
    (_he : gridWidthOK η) (hle : a ≤ η) (v : ℝ)
    (slope : ∀ {x y : ℝ}, x ≤ y →
      0 ≤ 2 * η * (gridCoordinate δ η v y - gridCoordinate δ η v x) ∧
      2 * η * (gridCoordinate δ η v y - gridCoordinate δ η v x) ≤ y - x) :
    LipschitzWith (K a) (gridCoordinate δ η v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this y x (le_of_not_ge h)
  obtain ⟨h1,h2⟩ := slope h
  have hq : 0 < 2 * η := by linarith
  have hp := nonneg_of_mul_nonneg_right h1 hq
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr h),
    K, Real.coe_toNNReal _ (by positivity)]
  exact (le_inv_mul_iff₀ (by positivity : 0 < 2*a)).mpr
    ((mul_le_mul_of_nonneg_right (by linarith : 2*a ≤ 2*η) hp).trans h2)

variable {X : Type} [TopologicalSpace X]

private lemma coordContinuous {e t : X → ℝ} {v a : ℝ}
    (he : Continuous e) (ht : Continuous t) (hp : ∀ x, 0 < e x)
    (hl : ∀ x, LipschitzWith (K a) (gridCoordinate δ (e x) v)) :
    Continuous fun x => gridCoordinate δ (e x) v (t x) := by
  rw [continuous_iff_continuousAt]
  intro x
  let u := t x - v + e x * δ
  let b := (⌊u / δ⌋ : ℝ) * δ
  let g := fun y => b + min δ ((u - b) / (2 * e y))
  let r := fun y => u + v - e y * δ
  have hg : Continuous g := by
    exact continuous_const.add (continuous_const.min
      (continuous_const.div (continuous_const.mul he) (fun y => by positivity [hp y])))
  have eq (y) : gridCoordinate δ (e y) v (r y) = g y := by
    unfold gridCoordinate
    dsimp only
    rw [show r y - v + e y * δ = u by unfold r; ring]
  have hr : Continuous r := continuous_const.sub (he.mul continuous_const)
  have hx : r x = t x := by unfold r u; ring
  have hz := (continuous_const.mul (ht.dist hr) :
    Continuous fun y => (K a : ℝ) * dist (t y) (r y)).tendsto x
  simp only [Pi.mul_apply] at hz
  rw [hx,dist_self,mul_zero] at hz
  have hs := squeeze_zero (fun y => dist_nonneg) (fun y => (hl y).dist_le_mul (t y) (r y)) hz
  simp_rw [eq] at hs
  have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simp_rw [dist_eq_norm] at hs
    exact hs : Tendsto (fun y => ‖gridCoordinate δ (e y) v (t y) - g y‖) (𝓝 x) (𝓝 0))
  have hh := hsub.add (hg.tendsto x)
  simpa only [ContinuousAt,sub_add_cancel,zero_add,← eq,hx] using hh


private lemma evaluation [SequentialSpace X] {e : X → ℝ} {v : X → E N} {a : ℝ}
    (he : Continuous e) (hv : Continuous v) (hp : ∀ x, 0 < e x)
    (hl : ∀ x b, LipschitzWith (K a) (gridCoordinate δ (e x) b))
    (A : PolyhedralChain N m) (B : X → PolyhedralChain N m)
    (hn : CompactNormal A.val) (cont : NormalPushSpec.continuity)
    (hb : ∀ x, IsPushLimit A.val (gridCompression δ (e x) (v x)) (B x).val)
    (α : AmbientTest N m) : Continuous fun x => (B x).val α := by
  let f := fun x (t : Fin N → ℝ) (i : Fin N) => gridCoordinate δ (e x) (v x i) (t i)
  have hf (x) : LipschitzWith (K a) (f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    apply (dist_pi_le_iff (mul_nonneg (K a).2 dist_nonneg)).mpr
    intro i
    exact ((hl x _).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_pi_le_iff dist_nonneg).mp le_rfl i) (K a).2)
  let F := fun x => gridCompression δ (e x) (v x)
  have eq (x) : F x = (WithLp.toLp 2) ∘ (f x ∘ WithLp.ofLp) := by
    funext t
    ext i
    simp [F,gridCompression,partialCompression,f]
  have hc : Continuous fun p : X × E N => F p.1 p.2 := by
    simp_rw [eq, Function.comp_apply]
    apply (PiLp.lipschitzWith_toLp 2 (fun _ : Fin N => ℝ)).continuous.comp
    apply continuous_pi
    intro i
    have hi := PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i
    have ht := (hi.comp (continuous_snd : Continuous (Prod.snd : X × E N → E N))).sub
      (hi.comp (hv.comp continuous_fst))
    have h := coordContinuous (he.comp continuous_fst) ht (fun p => hp p.1) (fun p => hl p.1 0)
    simpa only [Function.comp_def,Pi.sub_apply,gridCoordinate,sub_zero,f] using h
  let C : C(X × E N,E N) := ⟨_,hc⟩
  rw [continuous_iff_seqContinuous]
  intro u x hu
  have ht := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((C.curry.continuous.tendsto x).comp hu)) _ hn.1
  have hL (j : ℕ) := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin N => ℝ)).comp
    ((hf (u j)).comp (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin N => ℝ)))
  simp_rw [← eq] at hL
  exact cont hn isOpen_univ (subset_univ _) (fun j => (hL j).lipschitzOnWith)
    ht (hb x) (fun j => hb (u j)) α

private lemma constantOn {a b : ℝ} (B : Icc a b → PolyhedralChain N m)
    (hc : ∀ α : AmbientTest N m, Continuous fun x => (B x).val α)
    (hg : ∀ x, IsCubical δ (B x)) (x y : Icc a b) : B x = B y := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro α
  let f := fun z => (B z).val α
  have h : (range f).Countable := by
    apply ((countCubical N m δ).image (fun A => A.val α)).mono
    rintro _ ⟨z,rfl⟩
    exact ⟨B z,hg z,rfl⟩
  have le (u w : Icc a b) : f w ≤ f u := by
    apply Cardinal.Real.Ioo_countable_iff.mp
    apply h.mono
    have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact Ioo_subset_Icc_self.trans ((isPreconnected_univ.intermediate_value
      (mem_univ u) (mem_univ w) (hc α).continuousOn).trans (image_subset_range _ _))
  exact le_antisymm (le y x) (le x y)

private lemma fiberClosed {B : X → PolyhedralChain N m}
    (hc : ∀ α : AmbientTest N m, Continuous fun x => (B x).val α)
    (D : PolyhedralChain N m) : IsClosed {x | B x = D} := by
  have he : {x | B x = D} = ⋂ α : AmbientTest N m, {x | (B x).val α = D.val α} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h α => by rw [h],fun h => Subtype.ext (ContinuousLinearMap.ext h)⟩
  rw [he]
  exact isClosed_iInter fun α => isClosed_eq (hc α) continuous_const

section Choice
variable {Y : Type} [MeasurableSpace Y]

private def limitChoice (δ : ℝ) (B : ℕ → Y → PolyhedralChain N m)
    (y : Y) : PolyhedralChain N m := by
  classical
  exact if h : ∃ D, IsCubical δ D ∧ ∀ᶠ j in atTop, B j y = D then h.choose else 0

omit [MeasurableSpace Y] in
private lemma choice_eq {B : ℕ → Y → PolyhedralChain N m} {y : Y}
    {D : PolyhedralChain N m} (hg : IsCubical δ D)
    (he : ∀ᶠ j in atTop, B j y = D) : limitChoice δ B y = D := by
  classical
  have h : ∃ D, IsCubical δ D ∧ ∀ᶠ j in atTop, B j y = D := ⟨D,hg,he⟩
  rw [limitChoice,dite_eq_left h]
  obtain ⟨j,hj,hj'⟩ := (h.choose_spec.2.and he).exists
  exact hj.symm.trans hj'

private lemma choice_meas (δ : ℝ) (B : ℕ → Y → PolyhedralChain N m)
    (hb : ∀ j D, MeasurableSet {y | B j y = D}) (s : Set (PolyhedralChain N m)) :
    MeasurableSet (limitChoice δ B ⁻¹' s) := by
  classical
  let G := {D : PolyhedralChain N m | IsCubical δ D}
  let E := fun D => {y | ∀ᶠ j in atTop, B j y = D}
  have hm (D) : MeasurableSet (E D) := by
    simp only [E,eventually_atTop,ofPred_exists,ofPred_forall]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => hb j D
  have hu (s : Set (PolyhedralChain N m)) : MeasurableSet (⋃ D ∈ G ∩ s, E D) :=
    MeasurableSet.biUnion ((countCubical N m δ).mono inter_subset_left) fun D _ => hm D
  have he : limitChoice δ B ⁻¹' s = (⋃ D ∈ G ∩ s, E D) ∪
      ((⋃ D ∈ G, E D)ᶜ ∩ { _y : Y | (0 : PolyhedralChain N m) ∈ s}) := by
    ext y
    simp only [mem_preimage,mem_union,mem_iUnion,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,G,E]
    constructor
    · intro hy
      by_cases h : ∃ D, IsCubical δ D ∧ ∀ᶠ j in atTop, B j y = D
      · obtain ⟨D,hg,hd⟩ := h
        rw [choice_eq hg hd] at hy
        exact Or.inl ⟨D,⟨hg,hy⟩,hd⟩
      · rw [limitChoice,dite_eq_right h] at hy
        exact Or.inr ⟨by simpa using h,hy⟩
    · rintro (⟨D,⟨hg,hs⟩,hd⟩|⟨h,hs⟩)
      · rwa [choice_eq hg hd]
      · rw [limitChoice,dite_eq_right (by simpa using h)]
        exact hs
  rw [he]
  exact (hu s).union ((MeasurableSet.biUnion (countCubical N m δ)
    (fun D _ => hm D)).compl.inter (MeasurableSet.const _))

private lemma bound (μ : Measure Y) (B : ℕ → Y → PolyhedralChain N m)
    (hb : ∀ j D, MeasurableSet {y | B j y = D})
    (Q : Y → PolyhedralChain N m)
    (hq : ∀ s : Set (PolyhedralChain N m), MeasurableSet (Q ⁻¹' s))
    (hg : ∀ y, IsCubical δ (Q y))
    (he : ∀ᵐ y ∂μ, ∀ᶠ j in atTop, B j y = Q y)
    (w : PolyhedralChain N m → ℝ≥0∞) (b : ℝ≥0∞)
    (hw : ∀ j, (∫⁻ y, w (B j y) ∂μ) ≤ b) : (∫⁻ y, w (Q y) ∂μ) ≤ b := by
  classical
  let S := fun j => {y | B j y = Q y}
  have hm (j) : MeasurableSet (S j) := by
    have e : S j = ⋃ D ∈ {D : PolyhedralChain N m | IsCubical δ D},
        {y | B j y = D} ∩ Q ⁻¹' {D} := by
      ext y
      simp only [S,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
      exact ⟨fun h => ⟨Q y,hg y,h,rfl⟩,fun ⟨_,_,h,k⟩ => h.trans k.symm⟩
    rw [e]
    exact MeasurableSet.biUnion (countCubical N m δ) fun D _ => (hb j D).inter (hq _)
  let f := fun j => (S j).indicator (w ∘ Q)
  have hf (j) : Measurable (f j) := Measurable.indicator (fun s _ => hq (w ⁻¹' s)) (hm j)
  calc
    _ = ∫⁻ y, liminf (fun j => f j y) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [he] with y hy
      apply Eq.symm
      apply Tendsto.liminf_eq
      apply tendsto_const_nhds.congr'
      filter_upwards [hy] with j hj
      exact (indicator_of_mem (show y ∈ S j from hj) (w ∘ Q)).symm
    _ ≤ _ := lintegral_liminf_le hf
    _ ≤ b := by
      apply (liminf_le_limsup).trans
      refine limsup_le_of_le (h := ?_)
      apply Eventually.of_forall
      intro j
      apply le_trans _ (hw j)
      apply lintegral_mono
      intro y
      by_cases h : y ∈ S j
      · unfold f
        rw [indicator_of_mem h,Function.comp_apply,← show B j y = Q y from h]
      · unfold f
        rw [indicator_of_notMem h]
        exact bot_le
end Choice

private abbrev Width := {e : ℝ // gridWidthOK e}
private def width (j : ℕ) : Width :=
  ⟨(1 / (j + 1 : ℝ)) / 8, by
    constructor
    · positivity
    · have : 1 / (j + 1 : ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
      linarith⟩
private lemma small {r : ℝ} (hr : 0 < r) : ∀ᶠ j in atTop, (width j).val < r := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 8
  rw [zero_div] at h
  exact h.eventually (gt_mem_nhds hr)

private lemma stableSeq {v : E N} {A D : PolyhedralChain N m}
    (uniq : NormalPushSpec.unique)
    (B : ℕ → PolyhedralChain N m)
    (hb : ∀ j, IsPushLimit A.val (gridCompression δ (width j).val v) (B j).val)
    (hs : Stable δ v A D) : ∀ᶠ j in atTop, B j = D := by
  obtain ⟨r,hr,h⟩ := hs
  filter_upwards [small hr] with j hj
  exact Subtype.ext (uniq (hb j) (h _ (width j).property hj))

private lemma good {v : E N} (A : PolyhedralChain N m)
    (B : Width → PolyhedralChain N m)
    (hb : ∀ e, IsPushLimit A.val (gridCompression δ e.val v) (B e).val)
    (hc : ∀ a b : ℝ, 0 < a → b < 1/4 →
      ∀ g : Icc a b → Width, (∀ x, (g x).val = x.val) →
      ∀ α : AmbientTest N m, Continuous fun x => (B (g x)).val α)
    (r : ℝ) (hr : 0 < r) (hg : ∀ e : Width, e.val < r → IsCubical δ (B e)) :
    ∃ D, IsCubical δ D ∧ Stable δ v A D := by
  obtain ⟨j,hj⟩ := (small hr).exists
  refine ⟨B (width j),hg _ hj,r,hr,?_⟩
  intro η hη h
  let a := min η (width j).val
  let b := max η (width j).val
  have ha := lt_min hη.1 (width j).property.1
  have hb' := max_lt hη.2 (width j).property.2
  let g : Icc a b → Width := fun x => ⟨x.val,ha.trans_le x.property.1,x.property.2.trans_lt hb'⟩
  let x : Icc a b := ⟨η,min_le_left _ _,le_max_left _ _⟩
  let y : Icc a b := ⟨(width j).val,min_le_right _ _,le_max_right _ _⟩
  have eq : B (⟨η,hη⟩ : Width) = B (width j) :=
    constantOn (fun z => B (g z)) (hc a b ha hb' g (fun _ => rfl))
      (fun z => hg _ (z.property.2.trans_lt (max_lt h hj))) x y
  rw [← eq]
  exact hb ⟨η,hη⟩


private lemma choice_support (δ : ℝ) (B : ℕ → ↥(gridShifts N δ) → PolyhedralChain N m)
    (v : ↥(gridShifts N δ)) (U : Set (E N))
    (hs : ∀ j, currentSupport (B j v).val ⊆ U) :
    IsCubical δ (limitChoice δ B v) ∧ currentSupport (limitChoice δ B v).val ⊆ U := by
  classical
  unfold limitChoice
  split
  next h =>
    obtain ⟨j,hj⟩ := h.choose_spec.2.exists
    exact ⟨h.choose_spec.1,hj ▸ hs j⟩
  next =>
    refine ⟨(cubicalGroup N δ m).zero_mem,?_⟩
    intro x hx
    exact (hx.2 ⊤ trivial (fun _ _ => rfl)).elim

private lemma shiftMeas (N : ℕ) (δ : ℝ) : MeasurableSet (gridShifts N δ) := by
  simp only [gridShifts,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable

private lemma normal (A : PolyhedralChain N m) : CompactNormal A.val := by
  let B : PolyhedralChain N (m-1) := ⟨currentBoundary A.val,PolyhedralOperations.boundary A.property⟩
  have h := PolyhedralOperations.support A
  exact ⟨h.1,h.2.1,(PolyhedralOperations.support B).2.1⟩

private lemma rigid (hd : 0 < δ) (A : PolyhedralChain N m)
    (h : currentSupport A.val ⊆ gridSkeleton N δ m)
    (hb : currentSupport (currentBoundary A.val) ⊆ gridSkeleton N δ (m-1)) :
    IsCubical δ A := by
  by_cases ho : m < 0 ∨ (N : ℤ) < m
  · have := polyhedral_outside ho
    rw [Subsingleton.elim A 0]
    exact (cubicalGroup N δ m).zero_mem
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat,by omega⟩
  exact CubicalRigidity.rigidity hd (by omega : k ≤ N) A h hb

private lemma stableAE (hd : 0 < δ) (A : PolyhedralChain N m)
    (B : Width → ↥(gridShifts N δ) → PolyhedralChain N m)
    (hb : ∀ e v, IsPushLimit A.val (gridCompression δ e.val v.val) (B e v).val) :
    ∀ᵐ v ∂(gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N),
      Stable δ v.val A (limitChoice δ (fun j => B (width j)) v) := by
  have hs := (ae_restrict_iff_subtype (shiftMeas N δ)).mp
    (ae_restrict_of_ae (GridSkeleton.support A hd))
  filter_upwards [hs] with v hv
  obtain ⟨r,hr,h⟩ := hv
  have hg (e : Width) (he : e.val < r) : IsCubical δ (B e v) := by
    obtain ⟨_,_,S,hS,h1,h2⟩ := h e.val e.property he
    rw [NormalPush.unique hS (hb e v)] at h1 h2
    exact rigid hd _ h1 h2
  have hc (a b : ℝ) (ha : 0 < a) (_ : b < 1/4) (g : Icc a b → Width)
      (eg : ∀ x, (g x).val = x.val) (α : AmbientTest N m) :
      Continuous fun x => (B (g x) v).val α := by
    have he : Continuous (fun x => (g x).val) := by
      simp_rw [eg]
      exact continuous_subtype_val
    exact evaluation he (continuous_const (y := v.val)) (fun x => (g x).property.1)
      (fun x t => coordinateLip ha hd (g x).property (by rw [eg]; exact x.property.1)
        t (slope hd (g x).property t)) A _ (normal A) NormalPush.continuity
      (fun x => hb (g x) v) α
  obtain ⟨D,hD,hsD⟩ := good A (fun e => B e v) (fun e => hb e v) hc r hr hg
  rw [choice_eq hD (stableSeq NormalPush.unique (fun j => B (width j) v)
    (fun j => hb (width j) v) hsD)]
  exact hsD

private lemma fibers (hd : 0 < δ) (A : PolyhedralChain N m)
    (e : Width) (B : ↥(gridShifts N δ) → PolyhedralChain N m)
    (hb : ∀ v, IsPushLimit A.val (gridCompression δ e.val v.val) (B v).val)
    (D : PolyhedralChain N m) : MeasurableSet {v | B v = D} := by
  apply IsClosed.measurableSet
  apply fiberClosed
  exact evaluation (continuous_const (y := e.val)) continuous_subtype_val
    (fun _ => e.property.1) (fun _ t => coordinateLip e.property.1 hd e.property le_rfl
      t (slope hd e.property t)) A B (normal A) NormalPush.continuity hb


open scoped RealInnerProductSpace
variable {k : ℕ}


private def diag (a : Fin N → ℝ) : E N →L[ℝ] E N :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => a i • (EuclideanSpace.proj i : E N →L[ℝ] ℝ))

private lemma diag_apply (a : Fin N → ℝ) (x : E N) (i : Fin N) :
    diag a x i = a i * x i := rfl

private lemma piecewise_prod (f : Fin N → ℝ → ℝ)
    (hf : ∀ i (K : Set ℝ), IsCompact K → ∃ S : Set ℝ, S.Finite ∧
      ∀ t ∈ K, ∃ l ∈ S, ∃ u ∈ S, t ∈ Icc l u ∧ ∃ a b : ℝ,
        ∀ z ∈ Icc l u, f i z = b + a*z) :
    PolyhedralPush.PiecewiseAffine (fun x : E N => WithLp.toLp 2 fun i => f i (x i)) := by
  intro K hK
  choose S hs h using fun i : Fin N => hf i _ (hK.image (PiLp.continuous_apply 2
    (fun _ : Fin N => ℝ) i))
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let H := fun i => (fun r => (e i,r)) '' S i ∪ (fun r => (-e i,-r)) '' S i
  refine ⟨⋃ i, H i,finite_iUnion (fun i => ((hs i).image _).union ((hs i).image _)),?_⟩
  intro x hx
  choose l hl u hu ht a b hab using fun i => h i _ (mem_image_of_mem _ hx)
  let R := fun i => ({(e i,u i),(-e i,-l i)} : Set (E N × ℝ))
  refine ⟨⋃ i, R i, iUnion_mono (fun i => ?_),?_,diag a,WithLp.toLp 2 b,?_⟩
  · rintro _ (rfl|h')
    · exact Or.inl ⟨_,hu i,rfl⟩
    · rw [mem_singleton_iff.mp h']
      exact Or.inr ⟨_,hl i,rfl⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases hi with rfl|hi
    · simpa only [e,neg_le_neg_iff,EuclideanSpace.basisFun_inner] using (ht i).2
    · rw [mem_singleton_iff.mp hi]
      simpa only [e,neg_le_neg_iff,inner_neg_left,EuclideanSpace.basisFun_inner] using (ht i).1
  · intro y hy
    ext i
    apply hab i
    constructor
    · simpa only [e,neg_le_neg_iff,inner_neg_left,EuclideanSpace.basisFun_inner] using
        hy.2 _ (mem_iUnion.mpr ⟨i,show (-e i,-l i) ∈ R i by simp [R]⟩)
    · simpa only [e,neg_le_neg_iff,EuclideanSpace.basisFun_inner] using
        hy.2 _ (mem_iUnion.mpr ⟨i,show (e i,u i) ∈ R i by simp [R]⟩)

private lemma fderivProd (f : Fin N → ℝ → ℝ) (x : E N)
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    HasFDerivAt (fun y : E N => WithLp.toLp 2 fun i => f i (y i))
      (diag (fun i => deriv (f i) (x i))) x := by
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp
  apply hasFDerivAt_pi.mpr
  intro i
  exact (hf i).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj i : E N →L[ℝ] ℝ).hasFDerivAt
private def major {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ≥0∞)
    (c : ℝ≥0∞) := ∃ g : Y → ℝ≥0∞, Measurable g ∧ f ≤ᵐ[μ] g ∧ ∫⁻ y, g y ∂μ ≤ c

private lemma major.integral {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ≥0∞}
    {c : ℝ≥0∞} (h : major μ f c) : ∫⁻ y, f y ∂μ ≤ c := by
  obtain ⟨g,_,hle,hg⟩ := h
  exact (lintegral_mono_ae hle).trans hg

private lemma major.add {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ≥0∞}
    {c d : ℝ≥0∞} (h : major μ f c) (h' : major μ g d) :
    major μ (fun y => f y + g y) (c+d) := by
  obtain ⟨u,hu,hl,hi⟩ := h
  obtain ⟨w,hw,hr,hj⟩ := h'
  refine ⟨fun y => u y + w y,hu.add hw,?_,?_⟩
  · filter_upwards [hl,hr] with y a b
    exact add_le_add a b
  · rw [lintegral_add_left hu]
    exact add_le_add hi hj

private lemma major.mono {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ≥0∞}
    {c d : ℝ≥0∞} (h : major μ f c) (hfg : ∀ y, g y ≤ f y) (hcd : c ≤ d) :
    major μ g d := by
  obtain ⟨u,hu,hl,hi⟩ := h
  exact ⟨u,hu,hl.mono (fun y hy => (hfg y).trans hy),hi.trans hcd⟩

private lemma major.sum {Y ι : Type} [MeasurableSpace Y] [Fintype ι]
    {μ : Measure Y} {f : ι → Y → ℝ≥0∞} {c : ι → ℝ≥0∞} (w : ι → ℝ≥0∞)
    (h : ∀ i, major μ (f i) (c i)) :
    major μ (fun y => ∑ i, w i * f i y) (∑ i, w i * c i) := by
  choose g hg hl hi using h
  refine ⟨fun y => ∑ i, w i * g i y, by fun_prop,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hl] with y hy
    exact Finset.sum_le_sum fun i _ => mul_le_mul_right (hy i) _
  · dsimp only
    rw [lintegral_finsetSum (f := fun i y => w i * g i y) _ (fun i _ => measurable_const.mul (hg i))]
    apply Finset.sum_le_sum
    intro i _
    rw [lintegral_const_mul _ (hg i)]
    exact mul_le_mul_right (hi i) _

private lemma domainCompact (p : PolyhedralOperations.Piece N k) : IsCompact p.domain := by
  obtain ⟨s,h,he⟩ := p.full.1
  rw [he]
  exact h.isCompact_convexHull ℝ

private def patch (p : PolyhedralOperations.Piece N k) : TangentialPush.Piece k N where
  domain := p.domain
  compact := domainCompact p
  parametrization := p.chart
  lip := ⟨1,p.chart.isometry.lipschitzWith⟩
  lower := ⟨1,fun x _ y _ => by simp⟩
  weight := fun _ => 1
  integrable := integrableOn_const (domainCompact p).measure_lt_top.ne
  integer := Eventually.of_forall fun _ => ⟨1,by simp⟩


private lemma chartMeasure (p : PolyhedralOperations.Piece N k) :
    (volume.restrict p.domain).map p.chart = (H k).restrict p.cell := by
  ext s hs
  rw [Measure.map_apply p.chart.continuous.measurable hs,Measure.restrict_apply hs,
    Measure.restrict_apply (p.chart.continuous.measurable hs)]
  rw [PolyhedralOperations.Piece.cell,← image_preimage_inter, H_affineIsometry_image,
    lebesgueVolume_apply]

private abbrev Operator (N : ℕ) :=
  ∀ j : ℤ, PolyhedralChain N j →+ PolyhedralChain N j

private def Commutes (P : Operator N) : Prop :=
  ∀ j (A : PolyhedralChain N j) (B : PolyhedralChain N (j-1)), B.val = currentBoundary A.val →
    (P (j-1) B).val = currentBoundary (P j A).val

private lemma commuteCast {P : Operator N} (h : Commutes P) {j : ℤ}
    (e : j-1 = m) (C : PolyhedralChain N j) (B : PolyhedralChain N m)
    (hb : B.val = (e ▸ currentBoundary C.val : AmbientCurrent N m)) :
    (P m B).val = (e ▸ currentBoundary (P j C).val : AmbientCurrent N m) := by
  subst m
  exact h j C B hb

private lemma flatMajor {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (P : Y → Operator N) (h : ∀ y, Commutes (P y))
    (c : ℝ≥0∞) (hc : c < ∞) (hc0 : c ≠ 0)
    (H : ∀ j (A : PolyhedralChain N j),
      major μ (fun y => polyhedralMass (P y j A)) (c * polyhedralMass A))
    (A : PolyhedralChain N m) :
    (∫⁻ y, polyhedralFlat (P y m A) ∂μ) ≤ c * polyhedralFlat A := by
  unfold polyhedralFlat
  rw [ENNReal.mul_iInf (fun e => (hc.ne e).elim)]
  refine le_iInf fun B => ?_
  rw [ENNReal.mul_iInf (fun e => (hc.ne e).elim)]
  refine le_iInf fun C => ?_
  by_cases he : A.val = B.val + fillingBoundary C
  · rw [ciInf_pos he, mul_add]
    apply le_trans _ ((H m B).add (H (m+1) C)).integral
    apply lintegral_mono
    intro y
    have eq : (P y m A).val = (P y m B).val + fillingBoundary (P y (m+1) C) := by
      have hx : (A-B).val = fillingBoundary C := by
        change A.val - B.val = _
        rw [he,add_sub_cancel_left]
      have hh := commuteCast (h y) (add_sub_cancel_right m 1) C (A-B) hx
      rw [map_sub] at hh
      exact (sub_eq_iff_eq_add'.mp hh)
    exact iInf_le_of_le (P y m B) (iInf_le_of_le (P y (m+1) C) (iInf_le_of_le eq le_rfl))
  · simp [he,hc0]

private def chain (p : PolyhedralOperations.Piece N k) : PolyhedralChain N k :=
  ⟨p.act,p.mem (subset_univ _)⟩

private lemma sumMass {ι : Type} [Fintype ι] (p : ι → PolyhedralChain N m) (n : ι → ℤ) :
    polyhedralMass (∑ i, n i • p i) ≤ ∑ i, (n i).natAbs * polyhedralMass (p i) := by
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun h => ?_
  have hb (i) : ENNReal.ofReal |(p i).val α| ≤ polyhedralMass (p i) := by
    rcases le_total 0 ((p i).val α) with a|a
    · rw [abs_of_nonneg a]
      exact le_iSup_of_le α (le_iSup_of_le (subset_univ _) (le_iSup_of_le h le_rfl))
    · rw [abs_of_nonpos a]
      have h' : ∀ x, comass ((-α) x) ≤ 1 := by
        intro x
        simpa [comass_eq_norm] using h x
      exact le_iSup_of_le (-α) (le_iSup_of_le (subset_univ _) (le_iSup_of_le h' (by simp)))
  have eq : (∑ i, n i • p i : PolyhedralChain N m).val α =
      ∑ i, (n i : ℝ) * (p i).val α := by
    simp
  rw [eq]
  apply le_trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  apply le_trans (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,ENNReal.ofReal_mul (abs_nonneg _),← show ((n i).natAbs : ℝ) = |(n i : ℝ)| by simp, ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hb i) _

private lemma massMajor {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (P : Y → Operator N) (c : ℝ≥0∞)
    (H : ∀ k (p : PolyhedralOperations.Piece N k),
      major μ (fun y => polyhedralMass (P y k (chain p))) (c * A056.H k p.cell))
    (A : PolyhedralChain N m) :
    major μ (fun y => polyhedralMass (P y m A)) (c * polyhedralMass A) := by
  cases m with
  | negSucc j =>
    have := polyhedral_outside (N := N) (m := Int.negSucc j) (Or.inl (by omega))
    rw [Subsingleton.elim A 0]
    refine ⟨fun _ => 0,measurable_const,?_,by simp⟩
    apply Eventually.of_forall; intro y; simp [polyhedralMass,currentMass,currentMassOn]
  | ofNat k =>
    obtain ⟨ι,hi,p,n,_,hd,he⟩ := PolyhedralOperations.decompose A.property
    have e : A = ∑ i, n i • chain (p i) := by
      apply Subtype.ext
      simpa [chain] using he
    apply (major.sum (fun i => ((n i).natAbs : ℝ≥0∞)) (fun i => H k (p i))).mono
    · intro y
      rw [e,map_sum]
      simp_rw [map_zsmul]
      exact sumMass _ _
    · rw [polyhedralMass,he,PolyhedralOperations.mass p n hd,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (mul_left_comm _ _ _).le

private lemma compress_eq (δ η : ℝ) (v : E N) :
    gridCompression δ η v = fun x : E N => WithLp.toLp 2 fun i =>
      gridCoordinate δ η (v i) (x i) := by
  funext x
  ext i
  simp [gridCompression,partialCompression]

private lemma periodBounds (hd : 0 < δ) (v t η : ℝ) :
    let j := ⌊(t - v + η * δ)/δ⌋
    v + j * δ - η*δ ≤ t ∧ t < v + (j + 1 : ℝ) * δ - η*δ := by
  dsimp
  constructor
  · linarith [(le_div_iff₀ hd).mp (Int.floor_le ((t - v + η*δ)/δ))]
  · linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((t - v + η*δ)/δ))]

private lemma piecewiseGrid (hd : 0 < δ) (he : gridWidthOK η) (v : E N) :
    PolyhedralPush.PiecewiseAffine (gridCompression δ η v) := by
  rw [compress_eq]
  apply piecewise_prod (fun i => gridCoordinate δ η (v i))
  intro i K hK
  let f := fun t => (t - v i + η * δ)/δ
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨a,ha⟩ := hK.bddBelow_image hf.continuousOn
  obtain ⟨b,hb⟩ := hK.bddAbove_image hf.continuousOn
  let l := fun j : ℤ => v i + j * δ - η*δ
  let u := fun j : ℤ => v i + j * δ + η*δ
  let r := fun j : ℤ => v i + (j + 1 : ℝ)*δ - η*δ
  let D := Icc ⌊a⌋ ⌊b⌋
  have hD : D.Finite := finite_Icc _ _
  refine ⟨l '' D ∪ u '' D ∪ r '' D,((hD.image _).union (hD.image _)).union (hD.image _),?_⟩
  intro t ht
  let j := ⌊f t⌋
  have hj : j ∈ D := ⟨Int.floor_mono (ha (mem_image_of_mem f ht)),
    Int.floor_mono (hb (mem_image_of_mem f ht))⟩
  obtain ⟨hl,hr⟩ := periodBounds hd (v i) t η
  by_cases h : t ≤ u j
  · refine ⟨l j,Or.inl (Or.inl ⟨_,hj,rfl⟩),u j,Or.inl (Or.inr ⟨_,hj,rfl⟩),
      ⟨hl,h⟩,(2*η)⁻¹,j*δ - l j/(2*η),?_⟩
    intro z hz
    rw [gridCoordinate_ramp hd he _ _ j hz]
    unfold l
    ring
  · refine ⟨u j,Or.inl (Or.inr ⟨_,hj,rfl⟩),r j,Or.inr ⟨_,hj,rfl⟩,
      ⟨le_of_not_ge h,hr.le⟩,0,(j + 1 : ℝ)*δ,?_⟩
    intro z hz
    rw [gridCoordinate_gap hd he _ _ j hz,zero_mul,add_zero]

private lemma disp (hd : 0 < δ) (he : gridWidthOK η) {v : ℝ} (hv : v ∈ Ioo 0 δ) (t : ℝ) :
    |gridCoordinate δ η v t - t| ≤ 2*δ := by
  let j := ⌊(t - v + η * δ)/δ⌋
  obtain ⟨hl,hr⟩ := periodBounds hd v t η
  have hs := mul_lt_mul_of_pos_right he.2 hd
  have hq : 0 < 2 * η := by linarith [he.1]
  change v + j*δ - η*δ ≤ t at hl
  change t < v + (j+1 : ℝ)*δ - η*δ at hr
  rcases le_total t (v+j*δ+η*δ) with h|h
  · rw [gridCoordinate_ramp hd he _ _ j ⟨hl,h⟩]
    have h1 := div_nonneg (sub_nonneg.mpr hl) hq.le
    have h2 : (t - (v + j * δ - η*δ))/(2*η) ≤ δ := (div_le_iff₀ hq).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith [hv.2],by linarith [hv.1]⟩
  · rw [gridCoordinate_gap hd he _ _ j ⟨h,hr.le⟩]
    exact abs_le.mpr ⟨by linarith [hv.2,mul_pos he.1 hd],by linarith [hv.1,mul_pos he.1 hd]⟩

private lemma diffCoord (hd : 0 < δ) (he : gridWidthOK η) (v t : ℝ)
    (h : ∀ j : ℤ, t ≠ v + j * δ - η*δ ∧ t ≠ v + j * δ + η*δ) :
    DifferentiableAt ℝ (gridCoordinate δ η v) t := by
  let j := ⌊(t - v + η * δ)/δ⌋
  obtain ⟨hl,hr⟩ := periodBounds hd v t η
  rcases lt_or_gt_of_ne (h j).2 with hu|hu
  · apply DifferentiableAt.congr_of_eventuallyEq (f := fun z : ℝ =>
      j * δ + (z - (v + j*δ - η*δ))/(2*η)) (by fun_prop)
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hl (h j).1.symm) hu] with z hz
    exact gridCoordinate_ramp hd he _ _ j (Ioo_subset_Icc_self hz)
  · apply DifferentiableAt.congr_of_eventuallyEq (f := fun _ : ℝ => (j+1 : ℝ) * δ)
      (by fun_prop)
    filter_upwards [Ioo_mem_nhds hu hr] with z hz
    exact gridCoordinate_gap hd he _ _ j (Ioo_subset_Icc_self hz)


open private lip from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridSkeleton
open GridSweep
private lemma operatorExists (hd : 0 < δ) (he : gridWidthOK η) (v : ↥(gridShifts N δ)) :
    ∃ P : Operator N, Commutes P ∧ ∀ j (A : PolyhedralChain N j),
      IsPushLimit A.val (gridCompression δ η v.val) (P j A).val ∧
      currentSupport (P j A).val ⊆ nearby (2*N*δ) (currentSupport A.val) := by
  obtain ⟨L,hL⟩ := lip hd he v.val
  obtain ⟨P,hP,_⟩ := PolyhedralPush.push hL (piecewiseGrid hd he v.val)
  refine ⟨P,fun j A => (hP j A).2.2.2,fun j A => ⟨(hP j A).1,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (hP j A).2.2.1 hy
  refine ⟨x,hx,?_⟩
  rw [dist_eq_norm,compress_eq]
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  suffices h : ∀ z : E N, (∀ i, |z i| ≤ 2*δ) → ‖z‖ ≤ 2*N*δ by
    exact h _ (fun i => disp hd he (v.property i) (x i))
  intro z hz
  calc
    ‖z‖ = ‖∑ i, b.repr z i • b i‖ := by rw [b.sum_repr]
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, 2*δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,b.orthonormal.1 i,mul_one,Real.norm_eq_abs]
      exact hz i
    _ = _ := by simp; ring

private def factor (δ η : ℝ) (v x : E N) (i : Fin N) : ℝ :=
  deriv (gridCoordinate δ η (v i)) (x i)

private lemma factorMeas (i : Fin N) :
    Measurable (fun p : E N × E N => factor δ η p.1 p.2 i) := by
  have eq (v t : ℝ) : deriv (gridCoordinate δ η v) t = deriv (gridCoordinate δ η 0) (t-v) := by
    rw [← deriv_comp_sub_const]
    simp only [gridCoordinate,sub_zero]
    rfl
  rw [show (fun p : E N × E N => factor δ η p.1 p.2 i) = fun p => deriv (gridCoordinate δ η 0) (p.2 i - p.1 i) from funext fun p => eq _ _]
  have hi := PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i
  exact (measurable_deriv (gridCoordinate δ η 0)).comp ((hi.comp continuous_snd).sub (hi.comp continuous_fst)).measurable

private lemma factorDiff (hd : 0 < δ) (he : gridWidthOK η) (v x : E N)
    (h : ∀ i : Fin N, ∀ j : ℤ,
      x i ≠ v i + j * δ - η*δ ∧ x i ≠ v i + j * δ + η*δ) :
    HasFDerivAt (gridCompression δ η v) (diag (factor δ η v x)) x := by
  rw [compress_eq]
  exact fderivProd (fun i => gridCoordinate δ η (v i)) x (fun i => diffCoord hd he _ _ (h i))

open TangentialPush MinorContinuity VariationalNotes.Sobolev Minors

private lemma chartDer (p : PolyhedralOperations.Piece N k) (x : E k) :
    HasFDerivAt p.chart p.chart.toContinuousAffineMap.contLinear x :=
  p.chart.toContinuousAffineMap.hasFDerivAt

private lemma pushEval (p : PolyhedralOperations.Piece N k) {L : ℝ≥0} {f : E N → E N}
    {S : AmbientCurrent N k} (hf : LipschitzWith L f) (hs : IsPushLimit p.act f S)
    (α : AmbientTest N k) :
    S α = ∫ x in p.domain, pull α (f ∘ p.chart) x := by
  obtain ⟨F,hF⟩ := NormalPush.regularize hf
  have ht := PolyhedralPush.normal (chain p)
  obtain ⟨K,hk,hi,_⟩ := exists_compact_between ht.1 isOpen_univ (Set.subset_univ _)
  obtain ⟨χ,hχ,hc,h1⟩ := PolyhedralPush.bump p.compact
  have hsub : currentSupport p.act ⊆ p.cell :=
    ((PolyhedralOperations.support_any (chain p)).2.2 _).mp (p.mem Subset.rfl)
  have ha : IsPushApproximation p.act f F (fun _ => χ) :=
    ⟨⟨K,⟨hk,hi⟩,hF.conv K hk,L,L.coe_nonneg,fun n _ _ =>
      ⟨(hF.smooth n).contDiffAt,norm_fderiv_le_of_lipschitz ℝ (hF.lip n)⟩⟩,
      fun j => ⟨hχ,hc,fun x hx => h1 x (hsub hx),fun _ _ => (hF.smooth j).contDiffAt⟩⟩
  have ht' := ((patch p).converges hF.lip hF.conv α).2.2
  simp only [patch,TangentialPush.Piece.term,one_mul] at ht'
  apply tendsto_nhds_unique ((hs α).2 _ _ ha)
  refine ht'.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [smoothPushPairing,p.eval,← chartMeasure,
    p.chart.isometry.isClosedEmbedding.measurableEmbedding.integral_map]
  apply setIntegral_congr_fun (domainCompact p).measurableSet
  intro x hx
  dsimp only
  rw [pull,cutoffPullback_apply (ha.2 j)]
  dsimp only
  rw [(h1 _ (mem_image_of_mem p.chart hx)).eq_of_nhds,
    one_smul,fderiv_comp x ((hF.smooth j).differentiable (by simp) _)
      (chartDer p x).differentiableAt,
    (chartDer p x).fderiv]
  rfl

private def coeffBound (N k : ℕ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (MinorContinuity.bound k N 1)^k

private def weight (δ η : ℝ) (v x : E N) (s : Rows N k) :=
  ∏ i : Fin k, ENNReal.ofReal |factor δ η v x (rows s i)|

private def multiplier (k : ℕ) (δ η : ℝ) (v x : E N) :=
  ∑ s : Rows N k, weight δ η v x s * ENNReal.ofReal (coeffBound N k)

private lemma minorEq (p : PolyhedralOperations.Piece N k)
    (v : E N) (x : E k) (s : Rows N k)
    (h : HasFDerivAt (gridCompression δ η v) (diag (factor δ η v (p.chart x))) (p.chart x)) :
    minor (idx s) (jac (gridCompression δ η v ∘ p.chart) x) =
      (∏ i : Fin k, factor δ η v (p.chart x) (rows s i)) * minor (idx s) (jac p.chart x) := by
  unfold minor submatrix jac
  rw [(h.comp x (chartDer p x)).fderiv,
    (chartDer p x).fderiv]
  exact Matrix.det_mul_column (fun i => factor δ η v (p.chart x) (rows s i)) (Matrix.of fun i j => p.chart.toContinuousAffineMap.contLinear (EuclideanSpace.basisFun (Fin k) ℝ j) (rows s i))

private lemma pullBound (p : PolyhedralOperations.Piece N k) (v : E N) (x : E k)
    (α : AmbientTest N k) (ha : ∀ z, comass (α z) ≤ 1)
    (h : HasFDerivAt (gridCompression δ η v) (diag (factor δ η v (p.chart x))) (p.chart x)) :
    ‖pull α (gridCompression δ η v ∘ p.chart) x‖ₑ ≤ multiplier k δ η v (p.chart x) := by
  rw [expand]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hc (y) : ‖coeff α s y‖ₑ ≤ 1 := by
    rw [← ofReal_norm,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply ((α y).le_opNorm (EuclideanSpace.basisFun (Fin N) ℝ ∘ rows s)).trans
    change ‖α y‖ * (∏ i : Fin k, ‖EuclideanSpace.basisFun (Fin N) ℝ (rows s i)‖) ≤ 1
    simpa only [Function.comp_apply,(EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.1,
      Finset.prod_const_one,mul_one,comass_eq_norm] using ha y
  have hj := jac_bound isOpen_univ p.chart.isometry.lipschitzWith.lipschitzOnWith (mem_univ x)
  have hm : ‖minor (idx s) (jac p.chart x)‖ₑ ≤ ENNReal.ofReal (coeffBound N k) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((WeakMinors.minor_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj _) (by positivity)))
  rw [minorEq p v x s h,enorm_mul,enorm_mul, Real.enorm_eq_ofReal_abs (∏ i : Fin k, _),
    Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
  exact (mul_le_of_le_one_left' (hc _)).trans (mul_le_mul_right hm _)

private lemma measurableWeight (s : Rows N k) :
    Measurable (Function.uncurry (fun v x => weight δ η v x s)) := by
  unfold Function.uncurry weight
  exact Finset.measurable_prod _ fun i _ => (factorMeas (δ := δ) (η := η) (rows s i)).norm.ennreal_ofReal

private lemma measurableMultiplier (k N : ℕ) (δ η : ℝ) :
    Measurable (Function.uncurry (multiplier k δ η (N := N))) := by
  unfold Function.uncurry multiplier
  exact Finset.measurable_sum _ fun s _ =>
    (measurableWeight (δ := δ) (η := η) s).mul measurable_const

private def cost (N k : ℕ) := ∑ _ : Rows N k, ENNReal.ofReal (coeffBound N k)

private lemma average (minors : GridExpectations.Spec.minors)
    (hd : 0 < δ) (he : gridWidthOK η) (x : E N) (k : ℕ) :
    (∫⁻ v, multiplier k δ η v x ∂gridLaw N δ) = cost N k := by
  have hm0 : Measurable (fun v : E N => (v,x)) := measurable_id.prodMk measurable_const
  have hw (s : Rows N k) := (measurableWeight (δ := δ) (η := η) s).comp hm0
  simp only [Function.comp_def,Function.uncurry] at hw
  unfold multiplier cost
  rw [lintegral_finsetSum _ (f := fun s v => weight δ η v x s * ENNReal.ofReal (coeffBound N k))
    (fun s _ => (hw s).mul measurable_const)]
  apply Finset.sum_congr rfl
  intro s _
  rw [lintegral_mul_const _ (hw s)]
  have hm := minors hd he x (Finset.univ.map (rows s).toEmbedding)
  simp only [Finset.prod_map] at hm
  change (∫⁻ v, weight δ η v x s ∂gridLaw N δ) = 1 at hm
  rw [hm,one_mul]

private lemma pieceMass (hd : 0 < δ) (he : gridWidthOK η)
    (p : PolyhedralOperations.Piece N k) (v : E N) (T : PolyhedralChain N k)
    (ht : IsPushLimit p.act (gridCompression δ η v) T.val)
    (h : ∀ᵐ x ∂(H k).restrict p.cell, ∀ i : Fin N, ∀ j : ℤ,
      x i ≠ v i + j * δ - η*δ ∧ x i ≠ v i + j * δ + η*δ) :
    polyhedralMass T ≤ ∫⁻ x in p.cell, multiplier k δ η v x ∂H k := by
  have hm := p.chart.isometry.isClosedEmbedding.measurableEmbedding
  rw [← chartMeasure,hm.ae_map_iff] at h
  rw [← chartMeasure,hm.lintegral_map]
  obtain ⟨L,hL⟩ := lip hd he v
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ?_
  rw [pushEval p hL ht α]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.enorm_eq_ofReal_abs]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  exact pullBound p v x α ha (factorDiff hd he _ _ hx)

private lemma costFinite (N k : ℕ) : cost N k < ∞ :=
  ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

private def constant (N : ℕ) : ℝ≥0∞ := 1 + ∑ k ∈ Finset.range (N+1), cost N k

private lemma costLe (N k : ℕ) : cost N k ≤ constant N := by
  by_cases h : k ≤ N
  · exact (Finset.single_le_sum (f := cost N) (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans le_add_self
  · have : IsEmpty (Rows N k) := ⟨fun s => h (by
      simpa using Fintype.card_le_of_injective (rows s) (rows s).injective)⟩
    simp [cost]

private lemma pieceAverage (avoid : GridExpectations.Spec.avoid) (minors : GridExpectations.Spec.minors)
    (hd : 0 < δ) (he : gridWidthOK η)
    (p : PolyhedralOperations.Piece N k) (T : ↥(gridShifts N δ) → PolyhedralChain N k)
    (ht : ∀ v, IsPushLimit p.act (gridCompression δ η v.val) (T v).val) :
    major ((gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N))
      (fun v => polyhedralMass (T v)) (constant N * H k p.cell) := by
  let μ := (H k).restrict p.cell
  have : IsFiniteMeasure μ := by
    unfold μ
    rw [← chartMeasure]
    have : IsFiniteMeasure (volume.restrict p.domain) :=
      isFiniteMeasure_restrict.mpr (domainCompact p).measure_lt_top.ne
    infer_instance
  have : IsProbabilityMeasure (gridLaw N δ) := gridLaw_probability N hd
  let g := fun v : E N => ∫⁻ x, multiplier k δ η v x ∂μ
  have hg : Measurable g := (measurableMultiplier k N δ η).lintegral_prod_right
  refine ⟨fun v => g v.val,hg.comp measurable_subtype_coe,?_,?_⟩
  · have ha := (ae_restrict_iff_subtype (shiftMeas N δ)).mp
      (ae_restrict_of_ae (avoid hd he μ))
    filter_upwards [ha] with v hv
    exact pieceMass hd he p _ _ (ht v) hv
  · rw [lintegral_subtype_comap (shiftMeas N δ) g]
    apply (setLIntegral_le_lintegral _ _).trans
    unfold g
    rw [lintegral_lintegral_swap (measurableMultiplier k N δ η).aemeasurable]
    simp_rw [average minors hd he]
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact mul_le_mul_left (costLe N k) _

/-- Direct averaging of the product push needs only the diagonal minors and
almost-everywhere avoidance of breakpoints. -/
theorem stabilization_conditional (avoid : GridExpectations.Spec.avoid)
    (minors : GridExpectations.Spec.minors) : Spec.stabilization := by
  intro N
  have hc : constant N < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.sum_lt_top.mpr fun k _ => costFinite N k⟩
  have hc0 : constant N ≠ 0 := by unfold constant; positivity
  refine ⟨constant N,hc,?_⟩
  intro δ hd m
  choose P h using fun (e : Width) (v : ↥(gridShifts N δ)) =>
    operatorExists hd e.property v
  let B := fun A : PolyhedralChain N m => fun e : Width => fun v : ↥(gridShifts N δ) =>
    P e v m A
  let R := fun A j => B A (width j)
  let Q := fun A => limitChoice δ (R A)
  have hb (A) (e : Width) (v : ↥(gridShifts N δ)) :
      IsPushLimit A.val (gridCompression δ e.val v.val) (B A e v).val :=
    ((h e v).2 m A).1
  have seq (A : PolyhedralChain N m) (v : ↥(gridShifts N δ))
      (hs : Stable δ v.val A (Q A v)) : ∀ᶠ j in atTop, R A j v = Q A v :=
    stableSeq NormalPush.unique _ (fun j => hb A (width j) v) hs
  refine ⟨Q,?_,?_⟩
  · intro A
    have hm (j : ℕ) (D) : MeasurableSet {v | R A j v = D} :=
      fibers hd A (width j) _ (hb A (width j)) D
    have hq := choice_meas δ (R A) hm
    have hg (v) := choice_support δ (R A) v (nearby (2*N*δ) (currentSupport A.val))
      (fun j => ((h (width j) v).2 m A).2)
    have hs := stableAE hd A (B A) (hb A)
    have ht := hs.mono (fun v hv => seq A v hv)
    have hbnd := bound _ (R A) hm (Q A) hq (fun v => (hg v).1) ht
    have hmj (j : ℕ) (l : ℤ) (D : PolyhedralChain N l) :
        major ((gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N))
          (fun v => polyhedralMass (P (width j) v l D)) (constant N * polyhedralMass D) :=
      massMajor _ (P (width j)) _ (fun k p =>
        pieceAverage avoid minors hd (width j).property p _
          (fun v => ((h (width j) v).2 k (chain p)).1)) D
    exact ⟨hq,hg,hs,hbnd polyhedralMass _ (fun j => (hmj j m A).integral),
      hbnd polyhedralFlat _ (fun j => flatMajor _ (P (width j)) (fun v => (h (width j) v).1)
        _ hc hc0 (hmj j) A)⟩
  · intro A D v ha hd' had
    obtain ⟨j,h1,h2,h3⟩ := ((seq A v ha).and ((seq D v hd').and (seq _ v had))).exists
    rw [← h1,← h2,← h3]
    exact map_add (P (width j) v m) A D

end A056.GridStabilization

theorem _root_.«A056».«GridStabilization».«stabilization» : _root_.«A056».«GridStabilization».«Spec».«stabilization» :=
  @_root_.«A056».«GridStabilization».«stabilization_conditional» (@_root_.«A056».«GridExpectations».«avoid») (@_root_.«A056».«GridExpectations».«minors»)
