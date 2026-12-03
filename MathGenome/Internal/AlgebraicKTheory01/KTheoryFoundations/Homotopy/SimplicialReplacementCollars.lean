import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialReplacementSkeleta
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SimplicialReplacementCollars
import Mathlib.Topology.Order.Lattice

noncomputable section

open CategoryTheory Opposite Convexity Set Topology
open scoped Simplicial unitInterval

universe u v w

namespace KTheoryFoundations.ReplacementCollars

open ReplacementSkeletaSpec ReplacementCollarsSpec ReplacementSkeleta

open private nerve_interior_mem_skeleton_iff nerve_boundary_mem_skeleton
  stage_continuous_iff chart_same_degree chart_fixed_injective
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialReplacementSkeleta

private theorem leastWeight_le {k : SimplexCategory} (t : Barycentric k)
    (i : Fin (k.len+1)) : leastWeight t ≤ t.weights i :=
  Finset.inf'_le t.weights (Finset.mem_univ i)

private theorem leastWeight_attained {k : SimplexCategory} (t : Barycentric k) :
    ∃ i, t.weights i = leastWeight t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ t.weights i)
    Finset.univ_nonempty
  exact ⟨i, le_antisymm (Finset.le_inf' _ _ (fun j hj ↦ hi j hj)) (leastWeight_le t i)⟩

private theorem leastWeight_nonneg {k : SimplexCategory} (t : Barycentric k) :
    0 ≤ leastWeight t :=
  Finset.le_inf' _ _ fun i _ ↦ t.weights_nonneg i

private theorem leastWeight_boundary {k : SimplexCategory} {t : Barycentric k}
    (h : ¬ Positive t) : leastWeight t = 0 := by
  unfold Positive at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact le_antisymm ((leastWeight_le t i).trans hi) (leastWeight_nonneg t)

private theorem continuous_leastWeight (k : SimplexCategory) :
    Continuous (leastWeight (k := k)) :=
  Continuous.finset_inf'_apply _ fun i _ ↦ StdSimplex.continuous_weights_apply ℝ i

private theorem collarWidth_pos (n : ℕ) : 0 < collarWidth n := by
  unfold collarWidth
  positivity

private theorem isOpen_collarCoordinates (n : ℕ) : IsOpen (collarCoordinates n) :=
  isOpen_lt (continuous_leastWeight _) continuous_const

private theorem isOpen_interiorCoordinates (n : ℕ) : IsOpen (interiorCoordinates n) := by
  have h : interiorCoordinates n = {t | 0 < leastWeight t} := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := leastWeight_attained t
      change 0 < leastWeight t
      rw [← hi]
      exact ht i
    · intro ht i
      exact lt_of_lt_of_le ht (leastWeight_le t i)
  rw [h]
  exact isOpen_lt continuous_const (continuous_leastWeight _)

private def simplexOfWeights {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := by simpa using hn i
  total := by simpa [Finsupp.sum_fintype] using hs

@[simp]
private theorem simplexOfWeights_apply {ι : Type*} [Fintype ι] (f : ι → ℝ) (hn hs) (i : ι) :
    (simplexOfWeights f hn hs).weights i = f i := by
  simp [simplexOfWeights]

private theorem simplex_continuous {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : X → StdSimplex ℝ ι} (h : ∀ i, Continuous fun x ↦ (f x).weights i) :
    Continuous f :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff.mpr (continuous_pi h)

private def radialDenominator (n : ℕ) (t : collarCoordinates n) : ℝ :=
  1 - ((n : ℝ)+2) * leastWeight t.val

private theorem radialDenominator_pos (n : ℕ) (t : collarCoordinates n) :
    0 < radialDenominator n t := by
  have hw : (0 : ℝ) < (n : ℝ)+2 := by positivity
  have ht : leastWeight t.val < 1 / (2 * ((n : ℝ)+2)) := t.property
  have h := (lt_div_iff₀ (show 0 < 2 * ((n : ℝ)+2) by positivity)).mp ht
  unfold radialDenominator
  nlinarith only [h]

private def radialSimplex (n : ℕ) (t : collarCoordinates n) : Barycentric ⦋n+1⦌ :=
  simplexOfWeights (fun i ↦ (t.val.weights i - leastWeight t.val) / radialDenominator n t)
    (fun i ↦ div_nonneg (sub_nonneg.mpr (leastWeight_le t.val i)) (radialDenominator_pos n t).le)
    (by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, StdSimplex.total_of_fintype]
      simp [radialDenominator, Nat.cast_add, add_assoc]
      exact (radialDenominator_pos n t).ne')

private theorem radialSimplex_apply (n : ℕ) (t : collarCoordinates n) (i : Fin (n+2)) :
    (radialSimplex n t).weights i = (t.val.weights i - leastWeight t.val) / radialDenominator n t :=
  simplexOfWeights_apply _ _ _ i

private theorem radialSimplex_boundary (n : ℕ) (t : collarCoordinates n) :
    ¬ Positive (radialSimplex n t) := by
  intro h
  obtain ⟨i, hi⟩ := leastWeight_attained t.val
  have hp := h i
  rw [radialSimplex_apply, hi, sub_self, zero_div] at hp
  exact (lt_irrefl 0) hp

private def radial (n : ℕ) : C(collarCoordinates n, Boundary ⦋n+1⦌) :=
  ⟨fun t ↦ ⟨radialSimplex n t, radialSimplex_boundary n t⟩, by
    refine (simplex_continuous fun i ↦ ?_).subtype_mk _
    simp only [radialSimplex_apply]
    have hm := (continuous_leastWeight ⦋n+1⦌).comp
      (continuous_subtype_val : Continuous (Subtype.val : collarCoordinates n → _))
    exact ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val |>.sub hm).div
      (continuous_const.sub (continuous_const.mul hm)) (fun t ↦ (radialDenominator_pos n t).ne')⟩

private theorem radial_fixed (n : ℕ) (t : collarCoordinates n) (ht : ¬ Positive t.val) :
    (radial n t).val = t.val := by
  apply StdSimplex.ext
  ext i
  change (radialSimplex n t).weights i = t.val.weights i
  rw [radialSimplex_apply]
  simp [radialDenominator, leastWeight_boundary ht]

private def collarPath (n : ℕ) (s : I) (t : collarCoordinates n) : Barycentric ⦋n+1⦌ :=
  simplexOfWeights
    (fun i ↦ (1-(s : ℝ)) * t.val.weights i + (s : ℝ) * (radial n t).val.weights i)
    (fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr s.prop.2) (t.val.weights_nonneg i))
      (mul_nonneg s.prop.1 ((radial n t).val.weights_nonneg i)))
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp)

private theorem collarPath_apply (n : ℕ) (s : I) (t : collarCoordinates n) (i : Fin (n+2)) :
    (collarPath n s t).weights i =
      (1-(s : ℝ)) * t.val.weights i + (s : ℝ) * (radial n t).val.weights i :=
  simplexOfWeights_apply _ _ _ i

private theorem collarPath_mem (n : ℕ) (s : I) (t : collarCoordinates n) :
    collarPath n s t ∈ collarCoordinates n := by
  obtain ⟨i, hi⟩ := leastWeight_attained t.val
  apply lt_of_le_of_lt (leastWeight_le _ i)
  rw [collarPath_apply, hi]
  have hzero : (radial n t).val.weights i = 0 := by
    change (radialSimplex n t).weights i = 0
    rw [radialSimplex_apply, hi, sub_self, zero_div]
  rw [hzero, mul_zero, add_zero]
  exact (mul_le_of_le_one_left (leastWeight_nonneg t.val) (sub_le_self _ s.prop.1)).trans_lt
    t.property

private theorem continuous_collarPath (n : ℕ) :
    Continuous (fun p : I × collarCoordinates n ↦ collarPath n p.1 p.2) := by
  apply simplex_continuous
  intro i
  simp only [collarPath_apply]
  have hs : Continuous (fun p : I × collarCoordinates n ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : I × collarCoordinates n ↦ p.2.val.weights i) :=
    (StdSimplex.continuous_weights_apply ℝ i).comp (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous (fun p : I × collarCoordinates n ↦ (radial n p.2).val.weights i) :=
    (StdSimplex.continuous_weights_apply ℝ i).comp
      (continuous_subtype_val.comp ((radial n).continuous.comp continuous_snd))
  exact ((continuous_const.sub hs).mul ht).add (hs.mul hr)

@[simp]
private theorem collarPath_zero (n : ℕ) (t : collarCoordinates n) : collarPath n 0 t = t.val := by
  apply StdSimplex.ext
  ext i
  simp [collarPath_apply]

@[simp]
private theorem collarPath_one (n : ℕ) (t : collarCoordinates n) :
    collarPath n 1 t = (radial n t).val := by
  apply StdSimplex.ext
  ext i
  simp [collarPath_apply]

private theorem collarPath_fixed (n : ℕ) (s : I) (t : collarCoordinates n)
    (ht : ¬ Positive t.val) : collarPath n s t = t.val := by
  apply StdSimplex.ext
  ext i
  rw [collarPath_apply, radial_fixed n t ht]
  ring

section Stages

variable {J : Type v} [Category.{w} J]
variable {F G : J ⥤ TopCat.{max u v w}}
variable {π : Projection.{u,v,w} F} {πF : Projection.{u,v,w} F}
variable {πG : Projection.{u,v,w} G}

private def attachment (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    stage.{u,v,w} π n ⊕ Pieces.{u,v,w} F (n+1) → stage.{u,v,w} π (n+1) :=
  Sum.elim (nextStage.{u,v,w} π n) (newCells.{u,v,w} F h n)

private theorem attachment_surjective (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    Function.Surjective (attachment h n) := by
  intro z
  obtain ⟨k,c,x,t,ht,hz⟩ := exists_interior_chart.{u,v,w} F z.val
  have hp := z.property
  change π z.val ∈ nerveSkeleton J (n+1) at hp
  rw [← hz, h] at hp
  have hk := (nerve_interior_mem_skeleton_iff (n+1) c t ht).mp hp
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · have hzold : π z.val ∈ nerveSkeleton J n := by
      rw [← hz, h]
      exact (nerve_interior_mem_skeleton_iff n c t ht).mpr (Nat.lt_succ_iff.mp hlt)
    exact ⟨Sum.inl ⟨z.val,hzold⟩, Subtype.ext rfl⟩
  · exact ⟨Sum.inr ⟨c,(x,t)⟩, Subtype.ext hz⟩

private theorem attachment_quotient (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    IsQuotientMap (attachment h n) := by
  let q := attachment h n
  have hc : Continuous q := (nextStage.{u,v,w} π n).hom.continuous.sumElim
    (newCells.{u,v,w} F h n).hom.continuous
  refine ⟨⟨le_antisymm hc.coinduced_le ?_ |>.symm⟩, attachment_surjective h n⟩
  suffices hh : Continuous[_, TopologicalSpace.coinduced q inferInstance]
      (id : stage.{u,v,w} π (n+1) → stage.{u,v,w} π (n+1)) from
    continuous_id_iff_le.mp hh
  let τ := TopologicalSpace.coinduced q inferInstance
  have hq : Continuous[_, τ] q := continuous_coinduced_rng
  apply (@stage_continuous_iff J _ F π h (n+1) (stage.{u,v,w} π (n+1)) τ id).mpr
  intro k hk c
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · exact hq.comp (continuous_inl.comp
      (stageChart.{u,v,w} F h n c.val (Nat.lt_succ_iff.mp hlt)).continuous)
  · exact hq.comp (continuous_inr.comp continuous_sigmaMk)

private theorem old_mem (n : ℕ) (z : stage.{u,v,w} π n) :
    nextStage.{u,v,w} π n z ∈ oldStage.{u,v,w} π n :=
  z.property

private theorem new_mem_old (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    (z : Pieces.{u,v,w} F (n+1)) :
    newCells.{u,v,w} F h n z ∈ oldStage.{u,v,w} π n ↔ ¬ Positive z.2.2 := by
  change π (chart.{u,v,w} F z.1.val z.2) ∈ nerveSkeleton J n ↔ _
  rw [h]
  exact ⟨fun hz ht ↦ Nat.not_succ_le_self n
    ((nerve_interior_mem_skeleton_iff n z.1 z.2.2 ht).mp hz),
    nerve_boundary_mem_skeleton n z.1.val z.2.2⟩

private theorem new_injective_positive (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {a b : Pieces.{u,v,w} F (n+1)} (hb : Positive b.2.2)
    (he : newCells.{u,v,w} F h n a = newCells.{u,v,w} F h n b) : a = b := by
  obtain ⟨c,x,s⟩ := a
  obtain ⟨d,y,t⟩ := b
  have hv : chart.{u,v,w} F c.val (x,s) = chart.{u,v,w} F d.val (y,t) :=
    congrArg Subtype.val he
  have hp := congrArg π hv
  rw [h, h] at hp
  obtain ⟨rfl,rfl⟩ := chart_same_degree c d s t hb hp
  have hxy := chart_fixed_injective.{u,v,w} F c s hb hv
  subst y
  rfl

private def collar (π : Projection.{u,v,w} F) (n : ℕ) : Set (stage.{u,v,w} π (n+1)) :=
  oldStage.{u,v,w} π n ∪ collarInterior.{u,v,w} π n

private def interior (π : Projection.{u,v,w} F) (n : ℕ) : Set (stage.{u,v,w} π (n+1)) :=
  (oldStage.{u,v,w} π n)ᶜ

private theorem old_mem_collar (n : ℕ) (z : stage.{u,v,w} π n) :
    nextStage.{u,v,w} π n z ∈ collar π n :=
  Or.inl (old_mem n z)

private theorem old_not_mem_interior (n : ℕ) (z : stage.{u,v,w} π n) :
    nextStage.{u,v,w} π n z ∉ interior π n :=
  fun hz ↦ hz (old_mem n z)

private theorem new_mem_interior (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    (z : Pieces.{u,v,w} F (n+1)) :
    newCells.{u,v,w} F h n z ∈ interior π n ↔ z.2.2 ∈ interiorCoordinates n := by
  classical
  change (¬ newCells.{u,v,w} F h n z ∈ oldStage.{u,v,w} π n) ↔ Positive z.2.2
  rw [new_mem_old]
  exact not_not

private theorem new_mem_collar (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    (z : Pieces.{u,v,w} F (n+1)) :
    newCells.{u,v,w} F h n z ∈ collar π n ↔ z.2.2 ∈ collarCoordinates n := by
  classical
  constructor
  · intro hz
    rcases hz with hold | ⟨c,x,t,ht⟩
    · change leastWeight z.2.2 < collarWidth n
      rw [show leastWeight z.2.2 = 0 from leastWeight_boundary ((new_mem_old h n z).mp hold)]
      exact collarWidth_pos n
    · have he : newCells.{u,v,w} F h n z = newCells.{u,v,w} F h n ⟨c,(x,t.val)⟩ :=
        Subtype.ext ht
      have hh := new_injective_positive h n (a := z) (b := ⟨c,(x,t.val)⟩)
        (show Positive t.val from t.property.2) he
      exact (congrArg (fun p : Pieces.{u,v,w} F (n+1) ↦ p.2.2) hh).symm ▸ t.property.1
  · intro hz
    by_cases hp : Positive z.2.2
    · exact Or.inr ⟨z.1,z.2.1,⟨z.2.2,hz,hp⟩,rfl⟩
    · exact Or.inl ((new_mem_old h n z).mpr hp)

private theorem isOpen_of_attachment (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))}
    (hOld : IsOpen ((nextStage.{u,v,w} π n) ⁻¹' W))
    (hNew : IsOpen ((newCells.{u,v,w} F h n) ⁻¹' W)) : IsOpen W :=
  (attachment_quotient h n).isOpen_preimage.mp (isOpen_sum_iff.mpr ⟨hOld,hNew⟩)

private theorem isOpen_collar (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    IsOpen (collar π n) := by
  apply isOpen_of_attachment h n
  · convert isOpen_univ
    ext z
    exact iff_true_intro (old_mem_collar n z)
  · rw [show (newCells.{u,v,w} F h n) ⁻¹' collar π n =
        (fun p : Pieces.{u,v,w} F (n+1) ↦ p.2.2) ⁻¹' collarCoordinates n
        from Set.ext (new_mem_collar h n)]
    exact (isOpen_collarCoordinates n).preimage (continuous_sigma (fun _ ↦ continuous_snd))

private theorem isOpen_interior (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    IsOpen (interior π n) := by
  apply isOpen_of_attachment h n
  · convert isOpen_empty
    ext z
    exact iff_false_intro (old_not_mem_interior n z)
  · rw [show (newCells.{u,v,w} F h n) ⁻¹' interior π n =
        (fun p : Pieces.{u,v,w} F (n+1) ↦ p.2.2) ⁻¹' interiorCoordinates n
        from Set.ext (new_mem_interior h n)]
    exact (isOpen_interiorCoordinates n).preimage (continuous_sigma (fun _ ↦ continuous_snd))

private theorem stageMap_new (α : F ⟶ G) (hπ : RespectsProjection.{u,v,w} α πF πG)
    (hF : ForgetsCoordinates.{u,v,w} πF) (hG : ForgetsCoordinates.{u,v,w} πG) (n : ℕ)
    (z : Pieces.{u,v,w} F (n+1)) :
    stageMap α hπ (n+1) (newCells.{u,v,w} F hF n z) =
      newCells.{u,v,w} G hG n (piecesMap.{u,v,w} α (n+1) z) := by
  apply Subtype.ext
  exact chart_naturality.{u,v,w} α z.1.val z.2.1 z.2.2

private theorem stageMap_old (α : F ⟶ G) (hπ : RespectsProjection.{u,v,w} α πF πG)
    (n : ℕ) (z : stage.{u,v,w} πF n) :
    stageMap α hπ (n+1) (nextStage.{u,v,w} πF n z) =
      nextStage.{u,v,w} πG n (stageMap α hπ n z) :=
  Subtype.ext rfl

private def forgetRestriction (n : ℕ) (D : Set (Barycentric ⦋n+1⦌))
    (z : RestrictedPieces.{u,v,w} F n D) : Pieces.{u,v,w} F (n+1) :=
  ⟨z.1,(z.2.1,z.2.2.val)⟩

private theorem forgetRestriction_openEmbedding (n : ℕ)
    {D : Set (Barycentric ⦋n+1⦌)} (hD : IsOpen D) :
    IsOpenEmbedding (forgetRestriction.{u,v,w} (F := F) n D) := by
  let β (c : (nerve J).nonDegenerate (n+1)) := F.obj c.val.left × D
  let γ (c : (nerve J).nonDegenerate (n+1)) := F.obj c.val.left × Barycentric ⦋n+1⦌
  let f (c : (nerve J).nonDegenerate (n+1)) : β c → γ c := Prod.map id Subtype.val
  have hf : IsOpenEmbedding (Sigma.map (β₁ := β) (β₂ := γ) id f) :=
    (isOpenEmbedding_sigmaMap (f₂ := f) Function.injective_id).mpr fun _ ↦
      IsOpenEmbedding.id.prodMap hD.isOpenEmbedding_subtypeVal
  exact hf

private theorem range_forgetRestriction (n : ℕ) (D : Set (Barycentric ⦋n+1⦌)) :
    range (forgetRestriction.{u,v,w} (F := F) n D) = {z | z.2.2 ∈ D} := by
  ext b
  constructor
  · rintro ⟨z,rfl⟩
    exact z.2.2.property
  · rcases b with ⟨c,x,t⟩
    intro ht
    exact ⟨⟨c,(x,⟨t,ht⟩)⟩,rfl⟩

private theorem quotient_restrict {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {q : A → B} (hq : IsQuotientMap q) {W : Set B} (hW : IsOpen W)
    {e : C → A} (he : IsOpenEmbedding e) (hr : range e = q ⁻¹' W)
    (f : C → W) (hf : ∀ z, (f z).val = q (e z)) : IsQuotientMap f := by
  let er : C → q ⁻¹' W := fun z ↦ ⟨e z, hr ▸ mem_range_self z⟩
  have her : IsOpenEmbedding er :=
    IsOpenEmbedding.of_comp er (hW.preimage hq.continuous).isOpenEmbedding_subtypeVal he
  have hs : Function.Surjective er := by
    intro z
    have hz : z.val ∈ range e := hr.symm ▸ z.property
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,Subtype.ext hx⟩
  have hh : IsQuotientMap (W.restrictPreimage q ∘ er) :=
    (hq.restrictPreimage_isOpen hW).comp
      (her.isEmbedding.toHomeomorphOfSurjective hs).isQuotientMap
  convert hh using 1
  exact funext fun z ↦ Subtype.ext (hf z)

private def restrictedChart (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))} {D : Set (Barycentric ⦋n+1⦌)}
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1), newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ D)
    (z : RestrictedPieces.{u,v,w} F n D) : W :=
  ⟨newCells.{u,v,w} F h n (forgetRestriction.{u,v,w} n D z), (hNew _).mpr z.2.2.property⟩

private def chartHomeomorph (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))} {D : Set (Barycentric ⦋n+1⦌)}
    (hW : IsOpen W) (hD : IsOpen D) (hPos : D ⊆ interiorCoordinates n)
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∉ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1), newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ D) :
    RestrictedPieces.{u,v,w} F n D ≃ₜ W := by
  let incl := forgetRestriction.{u,v,w} (F := F) n D
  let e : RestrictedPieces.{u,v,w} F n D →
      stage.{u,v,w} π n ⊕ Pieces.{u,v,w} F (n+1) := Sum.inr ∘ incl
  have he : IsOpenEmbedding e := IsOpenEmbedding.inr.comp (forgetRestriction_openEmbedding.{u,v,w} n hD)
  have hr : range e = (attachment h n) ⁻¹' W := by
    change range (Sum.inr ∘ forgetRestriction.{u,v,w} (F := F) n D) = _
    rw [range_comp, range_forgetRestriction.{u,v,w}]
    ext (a | b)
    · constructor
      · rintro ⟨_,_,h⟩
        cases h
      · intro ha
        exact (hOld a ha).elim
    · change (∃ z, z.2.2 ∈ D ∧ Sum.inr z = Sum.inr b) ↔ newCells.{u,v,w} F h n b ∈ W
      simpa only [Sum.inr.injEq, exists_eq_right] using (hNew b).symm
  let f := restrictedChart h n hNew
  have hq : IsQuotientMap f := quotient_restrict (attachment_quotient h n) hW he hr _ (fun _ ↦ rfl)
  have hi : Function.Injective f := by
    intro a b hab
    apply (forgetRestriction_openEmbedding.{u,v,w} (F := F) n hD).injective
    exact new_injective_positive h n (a := incl a) (b := incl b)
      (hPos b.2.2.property) (congrArg Subtype.val hab)
  exact ((isHomeomorph_iff_isQuotientMap_injective).mpr ⟨hq,hi⟩).homeomorph f

private def pairedCharts (α : F ⟶ G) (hπ : RespectsProjection.{u,v,w} α πF πG)
    (hF : ForgetsCoordinates.{u,v,w} πF) (hG : ForgetsCoordinates.{u,v,w} πG) (n : ℕ)
    {W : Set (stage.{u,v,w} πG (n+1))} {D : Set (Barycentric ⦋n+1⦌)}
    (hW : IsOpen W) (hD : IsOpen D) (hPos : D ⊆ interiorCoordinates n)
    (hOld : ∀ z, nextStage.{u,v,w} πG n z ∉ W)
    (hNew : ∀ z : Pieces.{u,v,w} G (n+1), newCells.{u,v,w} G hG n z ∈ W ↔ z.2.2 ∈ D) :
    PairedCharts.{u,v,w} α hπ n W D := by
  have hOldF : ∀ z, nextStage.{u,v,w} πF n z ∉ (stageMap α hπ (n+1)) ⁻¹' W := by
    intro z hz
    change stageMap α hπ (n+1) (nextStage.{u,v,w} πF n z) ∈ W at hz
    rw [stageMap_old] at hz
    exact hOld _ hz
  have hNewF : ∀ z : Pieces.{u,v,w} F (n+1), newCells.{u,v,w} F hF n z ∈
      (stageMap α hπ (n+1)) ⁻¹' W ↔ z.2.2 ∈ D := by
    intro z
    change stageMap α hπ (n+1) (newCells.{u,v,w} F hF n z) ∈ W ↔ _
    rw [stageMap_new α hπ hF hG n z]
    exact hNew _
  let eF := chartHomeomorph hF n (hW.preimage (stageMap α hπ (n+1)).hom.continuous)
    hD hPos hOldF hNewF
  let eG := chartHomeomorph hG n hW hD hPos hOld hNew
  exact ⟨eF,eG,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,
    fun c x t ↦ stageMap_new α hπ hF hG n ⟨c,(x,t.val)⟩⟩

private def collarAttachment (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))}
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n) :
    stage.{u,v,w} π n ⊕ RestrictedPieces.{u,v,w} F n (collarCoordinates n) → W :=
  Sum.elim (fun z ↦ ⟨nextStage.{u,v,w} π n z,hOld z⟩) (restrictedChart h n hNew)

private theorem collarAttachment_quotient (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))} (hW : IsOpen W)
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n) :
    IsQuotientMap (collarAttachment h n hOld hNew) := by
  let e := Sum.map (id : stage.{u,v,w} π n → _)
    (forgetRestriction.{u,v,w} (F := F) n (collarCoordinates n))
  have hinc := forgetRestriction_openEmbedding.{u,v,w} (F := F) n (isOpen_collarCoordinates n)
  have he : IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap (continuous_id.sumMap hinc.continuous)
      (Sum.map_injective.mpr ⟨Function.injective_id,hinc.injective⟩)
      (IsOpenMap.id.sumMap hinc.isOpenMap)
  have hr : range e = (attachment h n) ⁻¹' W := by
    ext (a | b)
    · exact iff_of_true ⟨Sum.inl a,rfl⟩ (hOld a)
    · constructor
      · rintro ⟨z,hz⟩
        cases z with
        | inl a => cases hz
        | inr p =>
          have hp := Sum.inr.inj hz
          exact (hNew b).mpr ((congrArg (fun z : Pieces.{u,v,w} F (n+1) ↦ z.2.2) hp) ▸
            p.2.2.property)
      · intro hb
        have ht : b ∈ range (forgetRestriction.{u,v,w} (F := F) n (collarCoordinates n)) := by
          rw [range_forgetRestriction]
          exact (hNew b).mp hb
        obtain ⟨z,hz⟩ := ht
        exact ⟨Sum.inr z,congrArg Sum.inr hz⟩
  exact quotient_restrict (attachment_quotient h n) hW he hr _ (fun z ↦ by cases z <;> rfl)

private def movePiece (n : ℕ) (s : I)
    (z : RestrictedPieces.{u,v,w} F n (collarCoordinates n)) :
    RestrictedPieces.{u,v,w} F n (collarCoordinates n) :=
  ⟨z.1,(z.2.1,⟨collarPath n s z.2.2,collarPath_mem n s z.2.2⟩)⟩

private theorem continuous_movePiece (n : ℕ) :
    Continuous (fun p : I × RestrictedPieces.{u,v,w} F n (collarCoordinates n) ↦
      movePiece.{u,v,w} n p.1 p.2) := by
  let e := (Homeomorph.prodComm I (RestrictedPieces.{u,v,w} F n (collarCoordinates n))).trans
    (Homeomorph.sigmaProdDistrib (Y := I))
  apply e.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro c
  change Continuous (fun p : (F.obj c.val.left × collarCoordinates n) × I ↦
    (⟨c,(p.1.1,⟨collarPath n p.2 p.1.2,collarPath_mem n p.2 p.1.2⟩)⟩ :
      RestrictedPieces.{u,v,w} F n (collarCoordinates n)))
  exact continuous_sigmaMk.comp ((continuous_fst.comp continuous_fst).prodMk
    (((continuous_collarPath n).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).subtype_mk _))

private def moveOnPieces (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))}
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n)
    (s : I) :
    stage.{u,v,w} π n ⊕ RestrictedPieces.{u,v,w} F n (collarCoordinates n) → W :=
  Sum.elim (fun z ↦ ⟨nextStage.{u,v,w} π n z,hOld z⟩)
    (fun z ↦ restrictedChart h n hNew (movePiece.{u,v,w} n s z))

private theorem moveOnPieces_fixed (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))}
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n)
    (s : I) (z) (hz : (collarAttachment h n hOld hNew z).val ∈ oldStage.{u,v,w} π n) :
    moveOnPieces h n hOld hNew s z = collarAttachment h n hOld hNew z := by
  cases z with
  | inl z => rfl
  | inr z =>
    have ht : ¬ Positive z.2.2.val :=
      (new_mem_old h n (forgetRestriction.{u,v,w} n _ z)).mp hz
    have hfix := collarPath_fixed n s z.2.2 ht
    apply Subtype.ext
    change newCells.{u,v,w} F h n ⟨z.1,(z.2.1,collarPath n s z.2.2)⟩ =
      newCells.{u,v,w} F h n ⟨z.1,(z.2.1,z.2.2.val)⟩
    rw [hfix]

private def descendInterval {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] {q : A → B} (hq : IsQuotientMap q) (f : C(I × A,Y))
    (hf : ∀ (s : I) (a b : A), q a = q b → f (s,a) = f (s,b)) :
    {H : C(I × B,Y) // ∀ s a, H (s,q a) = f (s,a)} := by
  let d : I × B → Y := fun p ↦ f (p.1,Function.surjInv hq.surjective p.2)
  have hd (s : I) (a : A) : d (s,q a) = f (s,a) :=
    hf s _ _ (Function.rightInverse_surjInv hq.surjective (q a))
  have hEq : (fun p : I × A ↦ d (p.1,q p.2)) = ⇑f := funext (fun p ↦ hd p.1 p.2)
  have hc := hq.continuous_lift_prod_right (g := d) (hEq.symm ▸ f.continuous)
  exact ⟨⟨d,hc⟩,hd⟩

private theorem continuous_moveOnPieces (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))} (hW : IsOpen W)
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n) :
    Continuous (fun p : I × (stage.{u,v,w} π n ⊕
      RestrictedPieces.{u,v,w} F n (collarCoordinates n)) ↦
      moveOnPieces h n hOld hNew p.1 p.2) := by
  have hq := collarAttachment_quotient h n hW hOld hNew
  apply (Homeomorph.prodSumDistrib (X := I)).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · exact hq.continuous.comp (continuous_inl.comp continuous_snd)
  · exact hq.continuous.comp (continuous_inr.comp (continuous_movePiece.{u,v,w} (F := F) n))

private theorem moveOnPieces_respects (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))}
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n)
    (s : I) (a b) (he : collarAttachment h n hOld hNew a = collarAttachment h n hOld hNew b) :
    moveOnPieces h n hOld hNew s a = moveOnPieces h n hOld hNew s b := by
  let q := collarAttachment h n hOld hNew
  change q a = q b at he
  by_cases hold : (q a).val ∈ oldStage.{u,v,w} π n
  · have hold' : (q b).val ∈ oldStage.{u,v,w} π n := he ▸ hold
    exact (moveOnPieces_fixed h n hOld hNew s a hold).trans
      (he.trans (moveOnPieces_fixed h n hOld hNew s b hold').symm)
  · have hold' : (q b).val ∉ oldStage.{u,v,w} π n := he ▸ hold
    cases a with
    | inl a => exact (hold (old_mem n a)).elim
    | inr a =>
      cases b with
      | inl b => exact (hold' (old_mem n b)).elim
      | inr b =>
        let incl := forgetRestriction.{u,v,w} (F := F) n (collarCoordinates n)
        have ht : Positive b.2.2.val := by
          by_contra hb
          exact hold' ((new_mem_old h n (incl b)).mpr hb)
        have he' : newCells.{u,v,w} F h n (incl a) = newCells.{u,v,w} F h n (incl b) :=
          congrArg Subtype.val he
        have hab' : a = b :=
          (forgetRestriction_openEmbedding.{u,v,w} n (isOpen_collarCoordinates n)).injective
            (new_injective_positive h n (a := incl a) (b := incl b) ht he')
        subst b
        rfl

private def collarHomotopy (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))} (hW : IsOpen W)
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n) :
    {H : C(I × W,W) // ∀ s z,
      H (s,collarAttachment h n hOld hNew z) = moveOnPieces h n hOld hNew s z} :=
  descendInterval (collarAttachment_quotient h n hW hOld hNew)
    ⟨fun p ↦ moveOnPieces h n hOld hNew p.1 p.2, continuous_moveOnPieces h n hW hOld hNew⟩
    (moveOnPieces_respects h n hOld hNew)

private def collarRetraction (h : ForgetsCoordinates.{u,v,w} π) (n : ℕ)
    {W : Set (stage.{u,v,w} π (n+1))} (hW : IsOpen W)
    (hOld : ∀ z, nextStage.{u,v,w} π n z ∈ W)
    (hNew : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F h n z ∈ W ↔ z.2.2 ∈ collarCoordinates n) :
    CollarRetraction.{u,v,w} F π n W (radial n) := by
  let q := collarAttachment h n hOld hNew
  have hq := collarAttachment_quotient h n hW hOld hNew
  let d := collarHomotopy h n hW hOld hNew
  let H := d.val
  have hH : ∀ s a, H (s,q a) = moveOnPieces h n hOld hNew s a := d.property
  have hEnd : ∀ z, (H (1,z)).val ∈ oldStage.{u,v,w} π n := by
    intro z
    obtain ⟨a,rfl⟩ := hq.surjective z
    change (H (1,q a)).val ∈ oldStage.{u,v,w} π n
    rw [hH]
    cases a with
    | inl a => exact old_mem n a
    | inr b =>
      change newCells.{u,v,w} F h n ⟨b.1,(b.2.1,collarPath n 1 b.2.2)⟩ ∈ oldStage.{u,v,w} π n
      rw [collarPath_one]
      exact (new_mem_old h n ⟨b.1,(b.2.1,(radial n b.2.2).val)⟩).mpr
        (radial n b.2.2).property
  have htime : Continuous (fun z : W ↦ H (1,z)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have hval₁ : Continuous (Subtype.val : W → stage.{u,v,w} π (n+1)) :=
    continuous_subtype_val
  have hval₂ : Continuous (Subtype.val : stage.{u,v,w} π (n+1) → Total.{u,v,w} F) :=
    continuous_subtype_val
  have hvalue : Continuous (fun z : W ↦ (H (1,z)).val.val) :=
    hval₂.comp (hval₁.comp htime)
  let r : C(W,stage.{u,v,w} π n) :=
    ⟨fun z ↦ ⟨(H (1,z)).val.val,hEnd z⟩,hvalue.subtype_mk _⟩
  let i : C(stage.{u,v,w} π n,W) :=
    ⟨fun z ↦ ⟨nextStage.{u,v,w} π n z,hOld z⟩,
      (nextStage.{u,v,w} π n).hom.continuous.subtype_mk _⟩
  have hFix : ∀ s z, H (s,i z) = i z := fun s z ↦ hH s (Sum.inl z)
  refine ⟨r,i,fun _ ↦ rfl,?_,?_,H,?_,?_,hFix⟩
  · intro z
    apply Subtype.ext
    change (H (1,i z)).val.val = z.val
    rw [hFix]
    rfl
  · intro z c x t hz
    let p : RestrictedPieces.{u,v,w} F n (collarCoordinates n) := ⟨c,(x,t)⟩
    have he : z = q (Sum.inr p) := Subtype.ext (Subtype.ext hz)
    change (H (1,z)).val.val = _
    rw [he, hH]
    change chart.{u,v,w} F c.val (x,collarPath n 1 t) = _
    rw [collarPath_one]
  · intro z
    obtain ⟨a,rfl⟩ := hq.surjective z
    change H (0,q a) = q a
    rw [hH]
    cases a with
    | inl a => rfl
    | inr b =>
      apply Subtype.ext
      change newCells.{u,v,w} F h n ⟨b.1,(b.2.1,collarPath n 0 b.2.2)⟩ =
        newCells.{u,v,w} F h n ⟨b.1,(b.2.1,b.2.2.val)⟩
      rw [collarPath_zero]
  · intro z
    exact Subtype.ext (Subtype.ext rfl)

private theorem retract_of_old (n : ℕ) {W : Set (stage.{u,v,w} π (n+1))}
    {ρ : C(collarCoordinates n, Boundary ⦋n+1⦌)}
    (r : CollarRetraction.{u,v,w} F π n W ρ) (z : W) (x : stage.{u,v,w} π n)
    (hx : z.val.val = x.val) : r.retract z = x := by
  have he : z = r.sectionMap x := Subtype.ext (Subtype.ext (hx.trans (r.section_val x).symm))
  exact he ▸ r.retract_section x

theorem skeletalCollars : ReplacementCollarsSpec.skeletalCollars.{u,v,w} := by
  intro J _ F G α πF πG hF hG hπ n
  let U := collar πG n
  let V := interior πG n
  let p := stageMap α hπ (n+1)
  have hU : IsOpen U := isOpen_collar hG n
  have hV : IsOpen V := isOpen_interior hG n
  have oldU : ∀ z, nextStage.{u,v,w} πG n z ∈ U := old_mem_collar n
  have newU := new_mem_collar hG n
  have eV := pairedCharts α hπ hF hG n hV (isOpen_interiorCoordinates n)
    Subset.rfl (old_not_mem_interior n) (new_mem_interior hG n)
  have eUV := pairedCharts α hπ hF hG n (hU.inter hV)
    ((isOpen_collarCoordinates n).inter (isOpen_interiorCoordinates n))
    inter_subset_right (fun z hz ↦ old_not_mem_interior n z hz.2)
    (fun z ↦ and_congr (newU z) (new_mem_interior hG n z))
  have hOldF : ∀ z, nextStage.{u,v,w} πF n z ∈ p ⁻¹' U := by
    intro z
    change p (nextStage.{u,v,w} πF n z) ∈ U
    dsimp only [p]
    rw [stageMap_old]
    exact oldU _
  have hNewF : ∀ z : Pieces.{u,v,w} F (n+1),
      newCells.{u,v,w} F hF n z ∈ p ⁻¹' U ↔ z.2.2 ∈ collarCoordinates n := by
    intro z
    change stageMap α hπ (n+1) (newCells.{u,v,w} F hF n z) ∈ U ↔ _
    rw [stageMap_new α hπ hF hG n z]
    exact newU _
  let rF := collarRetraction hF n (hU.preimage p.hom.continuous) hOldF hNewF
  let rG := collarRetraction hG n hU oldU newU
  refine ⟨U,V,radial n,eV,eUV,rF,rG,hU,hV,?_,rfl,rfl,?_,radial_fixed n,?_⟩
  · ext z
    refine iff_true_intro ?_
    by_cases hz : z ∈ oldStage.{u,v,w} πG n
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz
  · exact radialSimplex_apply n
  · intro z
    obtain ⟨a,ha⟩ := (collarAttachment_quotient hF n
      (hU.preimage p.hom.continuous) hOldF hNewF).surjective z
    subst z
    cases a with
    | inl x =>
      let z := collarAttachment hF n hOldF hNewF (Sum.inl x)
      let y : U := ⟨p z.val,z.property⟩
      change stageMap α hπ n (rF.retract z) = rG.retract y
      rw [retract_of_old n rF z x rfl, retract_of_old n rG y (stageMap α hπ n x) rfl]
    | inr a =>
      let z := collarAttachment hF n hOldF hNewF (Sum.inr a)
      have hsrc := rF.retract_chart z a.1 a.2.1 a.2.2 rfl
      have htgtInput : (p z.val).val =
          chart.{u,v,w} G a.1.val (α.app a.1.val.left a.2.1,a.2.2.val) :=
        chart_naturality.{u,v,w} α a.1.val a.2.1 a.2.2.val
      have htgt := rG.retract_chart ⟨p z.val,z.property⟩ a.1
        (α.app a.1.val.left a.2.1) a.2.2 htgtInput
      apply Subtype.ext
      change HomotopyColimitSpec.homotopyColimit.{u,v,w}.map α (rF.retract z).val =
        (rG.retract ⟨p z.val,z.property⟩).val
      rw [hsrc, htgt]
      exact chart_naturality.{u,v,w} α a.1.val a.2.1 (radial n a.2.2).val

end Stages

end KTheoryFoundations.ReplacementCollars
