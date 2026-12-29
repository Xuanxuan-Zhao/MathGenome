import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BlockDimension
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CechDescent
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace FourVolumes.AN05.BlockDimension
open Cech Godement

theorem bound_of_fine {X : TopCat.{0}} [CompactSpace X] [MetrizableSpace X]
    {D : ℕ} (h : Fine X D) : Bound X D := by
  refine ⟨h, ?_⟩
  intro A q hq
  cases q with
  | zero => omega
  | succ n =>
    let K := (cochains X).obj A
    change IsZero (K.homology (n+1))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' K n (n+1) (n+2)
        (ComplexShape.prev_eq' _ (by rfl)) (ComplexShape.next_eq' _ (by rfl)),
      ShortComplex.ab_exact_iff]
    have kd (j : ℕ) : K.d j (j+1) = (globalSections X).map (d A j) := by
      apply congrArg (globalSections X).map
      exact CochainComplex.of_d (fun i => I A i) (d A) j
    change ∀ c, K.d (n+1) (n+1+1) c = 0 → ∃ t, K.d n (n+1) t = c
    rw [kd, kd]
    intro c hc
    let U : Cover X := ⟨1, fun _ => ⊤, fun _ => ⟨0,trivial⟩⟩
    obtain ⟨V,_,z,hz,_,hs⟩ := descent A n c hc U
    obtain ⟨T,⟨r⟩,ht⟩ := h V
    refine primitive A n c V z hz hs T r 0 ?_ ?_
    · constructor
      · intros; exact map_zero _
      · intros; rfl
      · intros; rfl
      · intros; exact neg_zero.symm
    rw [δ_zero]
    intro W l hl
    symm
    by_cases hn : l.Nodup
    · by_cases he : l.length = n+2
      · apply TopCat.Presheaf.section_ext A W
        intro x hx
        have := ht x l hn (fun i hi => hl i hi hx)
        omega
      exact (hz.pull r).support W l hl he
    exact (hz.pull r).repeat_zero W l hl hn

variable {ι : Type} [Fintype ι]

private def shift {n : ℕ} (c : Fin (n+1)) : ℝ := c.val / ((n : ℝ)+1)

private lemma unique_shift {n : ℕ} (x : ℝ) (c b : Fin (n+1))
    (hc : (⌊x + shift c⌋ : ℝ) = x + shift c)
    (hb : (⌊x + shift b⌋ : ℝ) = x + shift b) : c = b := by
  have hp : 0 < (n : ℝ)+1 := by positivity
  have small (a : Fin (n+1)) : 0 ≤ shift a ∧ shift a < 1 := by
    unfold shift
    refine ⟨by positivity, (div_lt_one hp).mpr ?_⟩
    exact_mod_cast a.isLt
  have le (a b : Fin (n+1)) (ha : (⌊x + shift a⌋ : ℝ) = x + shift a)
      (hb : (⌊x + shift b⌋ : ℝ) = x + shift b) :
      ⌊x + shift a⌋ ≤ ⌊x + shift b⌋ := by
    apply Int.le_of_lt_add_one
    have : (⌊x + shift a⌋ : ℝ) < ⌊x + shift b⌋ + (1 : ℝ) := by
      linarith [(small a).2, (small b).1]
    exact_mod_cast this
  rw [le_antisymm (le c b hc hb) (le b c hb hc), hb] at hc
  have e := (div_left_inj' hp.ne').mp (show shift b = shift c from add_left_cancel hc)
  exact Fin.ext (by exact_mod_cast e.symm)

private lemma grid_cover (y : ι → ℝ) :
    ∃ c : Fin (Fintype.card ι + 1), ∃ k : ι → ℤ,
      ∀ j, (k j : ℝ) < y j + shift c ∧ y j + shift c < (k j : ℝ) + 1 := by
  classical
  suffices ∃ c : Fin (Fintype.card ι + 1), ∀ j,
      (⌊y j + shift c⌋ : ℝ) ≠ y j + shift c by
    obtain ⟨c,h⟩ := this
    exact ⟨c, fun j => ⌊y j + shift c⌋, fun j =>
      ⟨lt_of_le_of_ne (Int.floor_le _) (h j), Int.lt_floor_add_one _⟩⟩
  by_contra! h
  choose j hj using h
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  exact ne (unique_shift _ a b (hj a) (by rw [e]; exact hj b))

/-- For each shift take all open unit grid boxes, after scaling by the
Lebesgue number. A coordinate lies on the boundary for at most one shift. -/
theorem fine_of_embedding {X : TopCat.{0}} [CompactSpace X]
    (f : X → ι → ℝ) (hf : Continuous f) (hi : Function.Injective f) :
    Fine X (Fintype.card ι) := by
  classical
  letI := (hf.isClosedEmbedding hi).isEmbedding.comapMetricSpace f
  intro U
  obtain ⟨ε,hε,hU⟩ := lebesgue_number_lemma_of_metric (c := fun i => (U.sets i : Set X))
    isCompact_univ (fun i => (U.sets i).isOpen) (fun x _ => Set.mem_iUnion.mpr (U.covers x))
  let B := Fin (Fintype.card ι + 1) × (ι → ℤ)
  let g (b : B) (j : ι) (x : X) := f x j / ε + shift b.1
  let box (b : B) : Set X := {x | ∀ j, (b.2 j : ℝ) < g b j x ∧ g b j x < (b.2 j : ℝ) + 1}
  have opn (b : B) : IsOpen (box b) := by
    unfold box
    rw [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro j
    have hg : Continuous (g b j) :=
      (((continuous_apply j).comp hf).div_const ε).add continuous_const
    exact (isOpen_lt continuous_const hg).inter (isOpen_lt hg continuous_const)
  let J := {b : B // (box b).Nonempty}
  have cov (x : X) : ∃ i : J, x ∈ box i.val := by
    obtain ⟨c,k,h⟩ := grid_cover (fun j => f x j / ε)
    exact ⟨⟨(c,k),x,h⟩,h⟩
  have ref (i : J) : ∃ a, box i.val ⊆ U.sets a := by
    obtain ⟨x,hx⟩ := i.property
    obtain ⟨a,ha⟩ := hU x trivial
    refine ⟨a, fun y hy => ha ?_⟩
    change dist (f y) (f x) < ε
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, ← div_lt_one hε, ← show |(f y j - f x j) / ε| = |f y j - f x j| / ε by rw [abs_div, abs_of_pos hε], sub_div, abs_lt]
    have u := hx j
    have v := hy j
    unfold g at u v
    constructor
    · linarith
    · linarith
  choose a ha using ref
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i : J => box i.val)
    (fun i => opn _) (fun x _ => Set.mem_iUnion.mpr (cov x))
  let p (i : Fin t.card) : J := (t.equivFin.symm i).val
  let V : Cover X := {
    size := t.card
    sets := fun i => ⟨box (p i).val, opn _⟩
    covers := by
      intro x
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      refine ⟨t.equivFin ⟨i,hi⟩, ?_⟩
      change x ∈ box (p _).val
      simpa [p] using hx }
  refine ⟨V, ⟨⟨fun i => a (p i), fun i => ha (p i)⟩⟩, ?_⟩
  intro x l hn hx
  let color (i : Idx V) := (p i).val.1
  have key (i : Idx V) (hi : i ∈ l) (j : ι) :
      ⌊f x j / ε + shift (color i)⌋ = (p i).val.2 j := by
    have h : x ∈ box (p i).val := hx i hi
    exact Int.floor_eq_iff.mpr ⟨(h j).1.le,(h j).2⟩
  have nd : (l.map color).Nodup := by
    apply hn.map_on
    intro i hi k hk e
    apply t.equivFin.symm.injective
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext e ?_
    change (p i).val.2 = (p k).val.2
    funext j
    rw [← key i hi j, ← key k hk j, e]
  simpa using nd.length_le_card

theorem planar : planarType := by
  intro m Q
  let X := ↥(planarBlockSet Q)
  have hc : IsCompact (planarBlockSet Q) :=
    isCompact_pi_infinite (s := fun j => (Q j).val) fun j => (Q j).property.1
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hc
  apply bound_of_fine
  let E (j : Fin m) := vectorSpan ℝ (Q j).val
  let J := Σ j : Fin m, Fin (Module.finrank ℝ (E j))
  have card : planarBlockDim Q = Fintype.card J := by
    simp [J, Fintype.card_sigma, planarBlockDim, E]
  rw [card]
  by_cases h : Nonempty X
  · obtain ⟨o⟩ := h
    let v (j : Fin m) (x : X) : E j :=
      ⟨x.val j - o.val j, vsub_mem_vectorSpan ℝ (x.property j) (o.property j)⟩
    let e (j : Fin m) := (Module.finBasis ℝ (E j)).equivFun
    let f (x : X) (i : J) := e i.1 (v i.1 x) i.2
    apply fine_of_embedding (X := TopCat.of X) f
    · apply continuous_pi
      intro i
      have hv : Continuous (v i.1) :=
        (((continuous_apply i.1).comp continuous_subtype_val).sub continuous_const).subtype_mk _
      exact (continuous_apply i.2).comp ((e i.1).toLinearMap.continuous_of_finiteDimensional.comp hv)
    · intro x y he
      apply Subtype.ext
      funext j
      have eq : v j x = v j y :=
        (e j).injective (funext fun k => congrFun he ⟨j,k⟩)
      exact sub_left_inj.mp (show x.val j - o.val j = y.val j - o.val j from congrArg Subtype.val eq)
  · exact fine_of_embedding (X := TopCat.of X) (fun _ _ => 0) continuous_const
      (fun x => (h ⟨x⟩).elim)

private lemma interval_eq {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (h : a < b → x = y) : x = y := by
  by_cases hab : a < b
  · exact h hab
  exact le_antisymm (hx.2.trans ((not_lt.mp hab).trans hy.1))
    (hy.2.trans ((not_lt.mp hab).trans hx.1))

theorem rectangle : rectangleType := by
  intro m Q
  let X := ↥(blockSet Q)
  let R (j : Fin m) := Set.Icc (Q.val.1 j).re (Q.val.2 j).re
  let S (j : Fin m) := Set.Icc (Q.val.1 j).im (Q.val.2 j).im
  have hc : IsCompact (blockSet Q) := by
    let e := Complex.equivRealProdCLM.toHomeomorph
    exact isCompact_pi_infinite (s := fun j => e ⁻¹' (R j ×ˢ S j))
      (fun j => e.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc))
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hc
  apply bound_of_fine
  let r (j : Fin m) : ℕ := if (Q.val.1 j).re < (Q.val.2 j).re then 1 else 0
  let s (j : Fin m) : ℕ := if (Q.val.1 j).im < (Q.val.2 j).im then 1 else 0
  let J := Σ j : Fin m, Fin (r j) ⊕ Fin (s j)
  have card : blockDim Q = Fintype.card J := by
    simp [J, Fintype.card_sigma, blockDim, r, s]
  rw [card]
  let f (x : X) (i : J) := Sum.elim (fun _ => (x.val i.1).re) (fun _ => (x.val i.1).im) i.2
  apply fine_of_embedding (X := TopCat.of X) f
  · apply continuous_pi
    rintro ⟨j,k⟩
    cases k with
    | inl => exact Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val)
    | inr => exact Complex.continuous_im.comp ((continuous_apply j).comp continuous_subtype_val)
  · intro x y h
    apply Subtype.ext
    funext j
    apply Complex.ext
    · apply interval_eq (x.property j).1 (y.property j).1
      intro hr
      exact congrFun h ⟨j, Sum.inl ⟨0,by simp [r, hr]⟩⟩
    · apply interval_eq (x.property j).2 (y.property j).2
      intro hs
      exact congrFun h ⟨j, Sum.inr ⟨0,by simp [s, hs]⟩⟩

end FourVolumes.AN05.BlockDimension
