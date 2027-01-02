import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PointCompact

noncomputable section
open JointGeometry.Spectra.Specs IndexGeometry.AN10 Topology Set Function
open scoped OnePoint ZeroAtInfty unitInterval
namespace IndexGeometry.TOP05.PointCompact
universe u v

theorem augmented : Spec.augmented.{u} := by
  intro U _ _ _
  refine ⟨ZeroAtInftyContinuousMap.unitizationStarAlgEquiv U ℂ ℂ, fun f => ?_, fun f x => ?_⟩
  · exact ZeroAtInftyContinuousMap.unitizationEquiv_apply_infty f
  · change ZeroAtInftyContinuousMap.unitizationEquiv U ℂ (Unitization.inr f) ↑x = _
    simp

theorem collapse {U : Type u} {X : Type v} [TopologicalSpace U] [T2Space U]
    [LocallyCompactSpace U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (j : U → X) (hj : IsOpenEmbedding j) (s : X → Prop)
    (hs : ∀ x, s x ↔ x ∉ range j) (a : X) (ha : s a) :
    ∃ e : Quot (collapseRel s) ≃ₜ OnePoint U,
      e (Quot.mk _ a) = ∞ ∧ ∀ u, e (Quot.mk _ (j u)) = ↑u := by
  let g := extend j ((↑) : U → OnePoint U) (fun _ => ∞)
  have gj (u : U) : g (j u) = ↑u := hj.injective.extend_apply _ _ _
  have gs (x : X) (h : s x) : g x = ∞ := extend_apply' _ _ _ ((hs x).mp h)
  have imageEq (V : Set (OnePoint U)) (hV : ∞ ∉ V) :
      g ⁻¹' V = j '' (((↑) : U → OnePoint U) ⁻¹' V) := by
    ext x
    by_cases h : x ∈ range j
    · obtain ⟨u,rfl⟩ := h
      rw [mem_preimage, gj, hj.injective.mem_set_image]
      rfl
    · rw [mem_preimage, gs x ((hs x).mpr h)]
      exact iff_of_false hV (fun hx => h (image_subset_range _ _ hx))
  have cg : Continuous g := by
    apply continuous_def.mpr
    intro V hV
    by_cases h : ∞ ∈ V
    · rw [← isClosed_compl_iff, ← preimage_compl, imageEq _ (not_not.mpr h)]
      exact ((hV.1 h).image hj.continuous).isClosed
    · rw [imageEq V h]
      exact hj.isOpenMap _ hV.2
  let e : Quot (collapseRel s) ≃ OnePoint U := {
    toFun := Quot.lift g (fun x y h => (gs x h.1).trans (gs y h.2).symm)
    invFun := fun p => p.elim (Quot.mk _ a) (fun u => Quot.mk _ (j u))
    left_inv := by
      intro p
      induction p using Quot.inductionOn with
      | _ x =>
        change (g x).elim _ _ = _
        by_cases h : x ∈ range j
        · obtain ⟨u,rfl⟩ := h
          rw [gj]
          rfl
        · rw [gs x ((hs x).mpr h)]
          exact Quot.sound ⟨ha, (hs x).mpr h⟩
    right_inv := by
      intro p
      induction p using OnePoint.rec with
      | infty => exact gs a ha
      | coe u => exact gj u }
  have ce : Continuous e := continuous_quot_lift _ cg
  exact ⟨ce.homeoOfEquivCompactToT2, gs a ha, gj⟩

theorem pair : Spec.pair.{u} := by
  intro X _ _ _ A h
  have : LocallyCompactSpace ↥(Aᶜ) := h.isOpen_compl.locallyCompactSpace
  unfold BundleKSpec.pairSpace
  by_cases hn : A.Nonempty
  · rw [dite_eq_left hn]
    obtain ⟨e,he,hj⟩ := collapse _ h.isOpen_compl.isOpenEmbedding_subtypeVal
      (· ∈ A) (by simp) hn.choose hn.choose_spec
    exact ⟨e,he,⟨Quot.mk _,continuous_quot_mk⟩,
      fun x hx => Quot.sound ⟨hx,hn.choose_spec⟩,hj⟩
  · rw [dite_eq_right hn]
    let j : ↥(Aᶜ) → X ⊕ (PUnit : Type u) := fun x => Sum.inl x.val
    let a : X ⊕ (PUnit : Type u) := Sum.inr PUnit.unit
    have hj : IsEmbedding j := IsEmbedding.inl.comp IsEmbedding.subtypeVal
    have hr : range j = {a}ᶜ := by
      ext y
      cases y with
      | inl x => exact iff_of_true ⟨⟨x,fun hx => hn ⟨x,hx⟩⟩,rfl⟩ (by simp [a])
      | inr p => cases p; simp [j,a]
    let e := OnePoint.equivOfIsEmbeddingOfRangeEq a j hj hr
    refine ⟨e.symm,e.symm_apply_eq.mpr rfl,⟨Sum.inl,continuous_inl⟩,
      fun x hx => (hn ⟨x,hx⟩).elim,fun x => e.symm_apply_eq.mpr rfl⟩

private def affine : Ioo (-1 : ℝ) 1 ≃o Ioo (0 : I) 1 where
  toFun x := by
    have h := x.property
    rw [mem_Ioo] at h
    refine ⟨⟨(x.val + 1) / 2, by constructor <;> linarith⟩, ?_⟩
    change 0 < (x.val + 1) / 2 ∧ (x.val + 1) / 2 < 1
    constructor <;> linarith
  invFun x := by
    have h : 0 < x.val.val ∧ x.val.val < 1 := x.property
    exact ⟨2 * x.val.val - 1, by constructor <;> linarith⟩
  left_inv x := by
    apply Subtype.ext
    change 2 * ((x.val + 1) / 2) - 1 = x.val
    ring
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (2 * x.val.val - 1 + 1) / 2 = x.val.val
    ring
  map_rel_iff' := by
    intro x y
    change (x.val + 1) / 2 ≤ (y.val + 1) / 2 ↔ x.val ≤ y.val
    constructor <;> intro h <;> linarith

variable {U : Type u} [TopologicalSpace U] [LocallyCompactSpace U] [T2Space U]
local notation "B" => BundleKSpec.compactification U

private theorem space (t : ℝ → I) (ht : IsOpenEmbedding t) (hr : range t = Ioo 0 1) :
    ∃ e : suspension B ≃ₜ OnePoint (U × ℝ),
      e (suspension B).point = ∞ ∧
      ∀ (x : U) r, e (suspMk B (t r) (↑x : OnePoint U)) = ↑(x,r) := by
  let j : U × ℝ → I × OnePoint U := fun p => (t p.2, ↑p.1)
  have hj : IsOpenEmbedding j := (ht.prodMap OnePoint.isOpenEmbedding_coe).comp
    (Homeomorph.prodComm U ℝ).isOpenEmbedding
  have hs : ∀ p : I × OnePoint U, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞) ↔ p ∉ range j := by
    rintro ⟨i,x⟩
    have hi : (i,x) ∈ range j ↔ i ∈ range t ∧ x ≠ ∞ := by
      rw [OnePoint.ne_infty_iff_exists]
      constructor
      · rintro ⟨⟨u,r⟩,h⟩
        exact ⟨⟨r,congrArg Prod.fst h⟩,u,congrArg Prod.snd h⟩
      · rintro ⟨⟨r,rfl⟩,u,rfl⟩
        exact ⟨(u,r),rfl⟩
    rw [hi,hr,mem_Ioo,unitInterval.pos_iff_ne_zero,unitInterval.lt_one_iff_ne_one]
    simp only
    tauto
  obtain ⟨e,he,ej⟩ := collapse j hj _ hs (0,∞) (.inl rfl)
  exact ⟨e,he,fun x r => ej (x,r)⟩

open ZeroAtInftyContinuousMap
local notation "D" => Suspension.Spec.SA C₀(U, ℂ)

omit [LocallyCompactSpace U] in
private theorem embed : IsEmbedding (toOnePoint (X := U) (R := ℂ)) :=
  (NonUnitalStarAlgHom.isometry (toOnePointNonUnitalStarAlgHom U ℂ ℂ)
    toOnePoint_injective).isEmbedding

private theorem restrictExists (t : ℝ → I)
    (e : suspension B ≃ₜ OnePoint (U × ℝ))
    (he : e (suspension B).point = ∞)
    (ej : ∀ (x : U) r, e (suspMk B (t r) (↑x : OnePoint U)) = ↑(x,r))
    (f : D) : ∃ g : C₀(U × ℝ, ℂ), ∀ x r, g (x,r) = f.val (t r) x := by
  let k : C(I, C(OnePoint U, ℂ)) :=
    ⟨fun i => (f.val i).toOnePoint, embed.continuous.comp f.val.continuous⟩
  let l := k.uncurry
  have hl (p : I × OnePoint U) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞) : l p = 0 := by
    change (f.val p.1).toOnePoint p.2 = 0
    rcases h with h|h|h
    · rw [f.property p.1 (Or.inl h),toOnePoint_zero]; rfl
    · rw [f.property p.1 (Or.inr h),toOnePoint_zero]; rfl
    · rw [h,toOnePoint_infty]
  let m : C(suspension B, ℂ) :=
    ⟨Quot.lift l (fun a b h => (hl a h.1).trans (hl b h.2).symm),
      continuous_quot_lift _ l.continuous⟩
  have hm : m (suspension B).point = 0 := hl (0,∞) (.inl rfl)
  refine ⟨(m.comp ⟨e.symm,e.symm.continuous⟩).toZeroAtInfty,fun x r => ?_⟩
  change m (e.symm ↑(x,r)) - m (e.symm ∞) = _
  rw [← ej x r,e.symm_apply_apply,← he,e.symm_apply_apply,hm,sub_zero]
  rfl

private theorem curryExists (t : ℝ → I)
    (e : suspension B ≃ₜ OnePoint (U × ℝ))
    (he : e (suspension B).point = ∞)
    (ej : ∀ (x : U) r, e (suspMk B (t r) (↑x : OnePoint U)) = ↑(x,r))
    (g : C₀(U × ℝ, ℂ)) : ∃ f : D, ∀ x r, f.val (t r) x = g (x,r) := by
  let k : C(I × OnePoint U, ℂ) :=
    ⟨fun p => g.toOnePoint (e (suspMk B p.1 p.2)),
      g.toOnePoint.continuous.comp (e.continuous.comp (continuous_suspMk B))⟩
  have hk (i : I) (x : OnePoint U) (h : i = 0 ∨ i = 1 ∨ x = ∞) : k.curry i x = 0 := by
    change g.toOnePoint (e (suspMk B i x)) = 0
    rw [suspMk_eq_point (X := B) (t := i) (x := x) h,he,toOnePoint_infty]
  let f := fun i => (k.curry i).toZeroAtInfty
  have hf (i : I) (x : U) : f i x = k.curry i ↑x := by
    simp only [f,ContinuousMap.toZeroAtInfty_apply,hk i ∞ (.inr (.inr rfl)),sub_zero]
  have cf : Continuous f := by
    apply embed.isInducing.continuous_iff.mpr
    have eq : toOnePoint ∘ f = k.curry := by
      funext i
      apply ContinuousMap.ext
      intro x
      induction x using OnePoint.rec with
      | infty => exact (hk i ∞ (.inr (.inr rfl))).symm
      | coe x => exact hf i x
    rw [eq]
    exact k.curry.continuous
  have van : ∀ i ∈ ({0,1} : Set I), f i = 0 := by
    intro i hi
    apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [hf]
    exact hk i ↑x (hi.imp_right Or.inl)
  refine ⟨⟨⟨f,cf⟩,van⟩,fun x r => ?_⟩
  change f (t r) x = _
  rw [hf]
  change g.toOnePoint (e (suspMk B (t r) (↑x : OnePoint U))) = _
  rw [ej,toOnePoint_coe]

theorem cylinder : Spec.cylinder.{u} := by
  let a := (orderIsoIooNegOneOne ℝ).trans affine
  let t : ℝ → I := fun r => (a r).val
  have ht : IsOpenEmbedding t :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp a.toHomeomorph.isOpenEmbedding
  have hr : range t = Ioo 0 1 := by
    change range (Subtype.val ∘ a) = _
    rw [range_comp,a.surjective.range_eq,image_univ,Subtype.range_val]
  refine ⟨t,fun _ _ h => a.strictMono h,ht,hr,?_⟩
  intro U _ _ _
  obtain ⟨e,he,ej⟩ := space (U := U) t ht hr
  refine ⟨⟨e,he,ej⟩,?_⟩
  choose G hG using restrictExists t e he ej
  let F : Suspension.Spec.SA C₀(U, ℂ) →⋆ₙₐ[ℂ] C₀(U × ℝ, ℂ) := {
    toFun := G
    map_zero' := ZeroAtInftyContinuousMap.ext fun p => hG _ p.1 p.2
    map_add' f g := by
      apply ZeroAtInftyContinuousMap.ext
      rintro ⟨x,r⟩
      simp only [ZeroAtInftyContinuousMap.add_apply,hG]
      rfl
    map_mul' f g := by
      apply ZeroAtInftyContinuousMap.ext
      rintro ⟨x,r⟩
      simp only [mul_apply,hG]
      rfl
    map_smul' c f := by
      apply ZeroAtInftyContinuousMap.ext
      rintro ⟨x,r⟩
      simp only [ZeroAtInftyContinuousMap.smul_apply,hG]
      rfl
    map_star' f := by
      apply ZeroAtInftyContinuousMap.ext
      rintro ⟨x,r⟩
      simp only [star_apply,hG]
      rfl }
  refine ⟨F,⟨?_,?_⟩,hG⟩
  · intro f g h
    apply Subtype.ext
    apply ContinuousMap.ext
    intro i
    by_cases hi : i ∈ ({0,1} : Set I)
    · exact (f.property i hi).trans (g.property i hi).symm
    have hi' : i ∈ range t := by
      rw [hr,mem_Ioo,unitInterval.pos_iff_ne_zero,unitInterval.lt_one_iff_ne_one]
      exact ⟨fun h => hi (.inl h),fun h => hi (.inr h)⟩
    obtain ⟨r,rfl⟩ := hi'
    apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [← hG,← hG,show G f = G g from h]
  · intro g
    obtain ⟨f,hf⟩ := curryExists t e he ej g
    exact ⟨f,ZeroAtInftyContinuousMap.ext fun p => (hG f p.1 p.2).trans (hf p.1 p.2)⟩

end IndexGeometry.TOP05.PointCompact
