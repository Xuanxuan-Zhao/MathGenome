import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Cancel
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Refine
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.SplitFace
import MathGenome.Internal.MultivariableAnalysis.D04.C15.FinitePiecewiseStokes
/-! R057-D04-173. One face against two, with arbitrary external occurrences. -/
noncomputable section
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.NullCovers.Model (ContentZero)
open Specs.D04.C06.DarbouxIntegral.Model (Box carrier content)
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.D04.C15.FinitePiecewiseStokes.Model (plainPatch)
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model

open Specs.NotesR057.D04.U173.SplitFace
open Specs.NotesR057.D04.U173.SplitFace.Model
namespace NotesR057.D04.U173.SplitFace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem identical {d n} {O : Set (E n)} (p : WeightedPatch d O) :
    Transport p p 1 := by
  let h : LocalReparametrization p.patch.region p.patch.region ((1 : ℤ) : ℝ) := by
    refine ⟨id, ?_, ?_⟩
    · exact ⟨fun _ hx => hx, fun _ _ _ _ h => h, fun x hx => ⟨x,hx,rfl⟩⟩
    intro x _
    refine ⟨OpenPartialHomeomorph.refl _, trivial, contDiffOn_id, contDiffOn_id,
      fun _ _ => rfl, ?_⟩
    intro y _
    change Real.sign (fderiv ℝ (@id (E d)) y).det = _
    simp
    change Real.sign (LinearMap.det (LinearMap.id : E d →ₗ[ℝ] E d)) = 1
    rw [LinearMap.det_id, Real.sign_one]
  exact ⟨Or.inl rfl, ⟨h, by unfold h; exact fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => ⟨rfl,rfl,rfl⟩⟩

private def sides : (Fin 2 × Bool) ≃ (Fin 2 ⊕ Fin 2) where
  toFun v := if v.2 then .inr v.1 else .inl v.1
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by rintro ⟨i,_|_⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem split : splitType := by
  intro d n m O P x y hx S hj hs hc hz δ ht hy
  let parts := fun i => { x with weighted := restrictWeighted x.weighted (S i) (hj i) (hs i) }
  have hp : ∀ i, Paired (parts i) (y i) := by
    intro i
    refine ⟨δ i, ht i, ?_, ?_⟩
    · rw [hy, neg_mul]
      exact add_neg_cancel _
    · change (P x.owner.1).body.isRight = true → _
      simp [hx]
  refine ⟨hp, ?_⟩
  intro r outer
  let R := Sum.elim outer (Sum.elim parts y)
  have hr := Refinement.append
    (Refinement.reindex outer outer (Equiv.refl _) (fun _ => rfl))
    (Refinement.append (Refinement.cover x 2 S hj hs hc hz)
      (Refinement.reindex y y (Equiv.refl _) (fun _ => rfl)))
  let a : Accounting R outer := {
    pairCount := 2
    enumerate := Equiv.sumCongr (Equiv.refl _) sides
    outside := fun i => ⟨rfl, rfl, 1, identical (outer i).weighted, (mul_one _).symm⟩
    inside := hp }
  exact ⟨hr, ⟨a,rfl⟩, fun ω h => (Refine.invariant ω h hr).trans (Cancel.cancel R outer a ω h)⟩

private lemma halves_jordan (i : Fin 2) : Jordan (halves i) := by
  let Q : Box 1 := ⟨WithLp.toLp 2 (fun _ => (i.val : ℝ)/2),
    WithLp.toLp 2 (fun _ => ((i.val : ℝ)+1)/2), fun j => by
      change (i.val : ℝ)/2 ≤ ((i.val : ℝ)+1)/2
      linarith⟩
  have e : halves i = carrier Q := by
    ext x
    exact ⟨fun h j => by rw [Subsingleton.elim j 0]; exact h, fun h => h 0⟩
  rw [e]
  exact D04.OneCoordinate.Boxes.jordan_carrier Q

private lemma halves_cover : cube 1 = ⋃ i, halves i := by
  ext x
  rw [mem_iUnion]
  have e : x ∈ cube 1 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 :=
    ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
  rw [e]
  constructor
  · intro h
    rcases le_total (x 0) (1/2) with h'|h'
    · exact ⟨0, by norm_num [halves]; constructor <;> linarith⟩
    · exact ⟨1, by norm_num [halves]; constructor <;> linarith⟩
  · rintro ⟨i,hi⟩
    fin_cases i <;> norm_num [halves] at hi <;> constructor <;> linarith

private lemma halves_overlap (i j : Fin 2) (h : i ≠ j) :
    ContentZero (halves i ∩ halves j) := by
  let v : E 1 := WithLp.toLp 2 (fun _ => 1/2)
  let Q : Box 1 := ⟨v,v,fun _ => le_rfl⟩
  intro ε hε
  refine ⟨Unit, inferInstance, fun _ => Q, ?_, ?_⟩
  · rintro x ⟨hi,hj⟩
    refine mem_iUnion.mpr ⟨(), fun k => ?_⟩
    rw [Subsingleton.elim k 0]
    change 1/2 ≤ x 0 ∧ x 0 ≤ 1/2
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · norm_num [halves] at hi hj ⊢ <;> constructor <;> linarith
    · norm_num [halves] at hi hj ⊢ <;> constructor <;> linarith
    · exact (h rfl).elim
  · simpa [Q, content] using (ENNReal.ofReal_pos.mpr hε)

private def first (x : E 2) : E 1 := WithLp.toLp 2 (fun _ => x 0)

private lemma cylinder {n} (p : Patch 1 (univ : Set (E n))) (hr : p.region = cube 1)
    (b : Bool) (z : E n) :
    ∃ c : Cell 1 2 (univ : Set (E n)),
      (∀ x : cube 2, (c.toFun x).val =
        p.map (first x) + (x.val 1 - if b then 1 else 0) • z) ∧
      EqOn p.map (cellExtension (cellFace c 1 b)) (cube 1) := by
  have hfirst : ContDiff ℝ 1 first := by
    have h : ContDiff ℝ 1 (fun x : E 2 => fun _ : Fin 1 => x 0) :=
      contDiff_pi.mpr fun _ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    exact (coordinates 1).symm.toContinuousLinearEquiv.contDiff.comp h
  let g := fun x : E 2 => p.map (first x) + (x 1 - if b then 1 else 0) • z
  let c : Cell 1 2 (univ : Set (E n)) := {
    toFun := fun x => ⟨g x, trivial⟩
    open_target := isOpen_univ
    positive := le_rfl
    hasExtension := by
      refine ⟨g, first ⁻¹' p.domain, p.open_domain.preimage hfirst.continuous, ?_, ?_,
        fun _ => rfl⟩
      · intro x hx
        apply p.contains
        rw [hr]
        exact subset_closure (show first x ∈ cube 1 from fun _ => hx 0)
      · change ContDiffOn ℝ 1 g _
        have h : ContDiff ℝ 1 (fun x : E 2 => x 1) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        exact (p.regular.comp hfirst.contDiffOn (fun _ hx => hx)).add
          ((h.sub contDiff_const).smul contDiff_const).contDiffOn }
  refine ⟨c, fun _ => rfl, ?_⟩
  intro x hx
  rw [(extension_spec (cellFace c 1 b)).2.2.2 ⟨x,hx⟩]
  change p.map x = g (faceInsertion 1 b x)
  have he : first (faceInsertion 1 b x) = x := by
    ext i
    rw [Subsingleton.elim i 0]
    change Fin.insertNth (α := fun _ => ℝ) (1 : Fin 2) (if b then 1 else 0)
      (fun j => x j) ((1 : Fin 2).succAbove 0) = x 0
    rw [Fin.insertNth_apply_succAbove]
  unfold g
  rw [he]
  simp [faceInsertion]

private lemma evaluate {n} (p : Patch 1 (univ : Set (E n))) (hr : p.region = cube 1)
    (c : Cell 1 1 (univ : Set (E n))) (he : EqOn p.map (cellExtension c) (cube 1))
    (f : E n →L[ℝ] ℝ) :
    let ω := exteriorDerivative (fun x => scalarCovector (V := E n) (f x))
    IsCrForm (some 0) univ ω ∧
    patchIntegral p (fun _ => 1) ω = f (p.map (endpoint true)) - f (p.map (endpoint false)) := by
  let η : FormField n 0 := fun x => scalarCovector (f x)
  have hf : IsCrForm (some 1) univ η :=
    (D04.isCrForm_zero_iff (some 1) univ f).mpr
      ⟨isOpen_univ, (D04.crOn_iff_contDiffOn 1 univ f isOpen_univ).mpr f.contDiff.contDiffOn⟩
  have hω := D04.exteriorDerivative_continuous univ η hf
  refine ⟨hω, ?_⟩
  change patchIntegral p _ (exteriorDerivative η) = _
  rw [D04.FinitePiecewiseStokes.cell_patch_integral c p hr he _ hω,
    D04.Cells.cell_stokes_c1 c univ η hf (fun _ => trivial)]
  have hp (b : Bool) : cellIntegral (cellFace c 0 b) η = f (p.map (endpoint b)) := by
    refine (D04.Cells.cellIntegral_zero_degree (cellFace c 0 b) f).trans ?_
    have hm : endpoint b ∈ cube 1 := faceInsertion_mem 0 b (D04.Cells.zero_mem_cube 0)
    rw [he hm, (extension_spec c).2.2.2 ⟨endpoint b, hm⟩]
    rfl
  refine (D04.Cells.boundaryIntegral_eq_sum c η).trans ?_
  rw [Finset.sum_eq_single (0 : Fin (0+1)) (fun i _ hi => (hi (Fin.ext (by omega))).elim)
    (fun h => (h (Finset.mem_univ _)).elim)]
  change (-1 : ℝ)^0 * (cellIntegral (cellFace c 0 true) η - cellIntegral (cellFace c 0 false) η) = _
  rw [pow_zero, one_mul, hp, hp]

theorem adjacent : adjacentType := by
  intro n B o p s hreg hr hne z
  obtain ⟨i,hi⟩ : ∃ i, p.map (endpoint true) i ≠ p.map (endpoint false) i := by
    by_contra! h
    exact hne (by ext j; exact h j)
  let f : E n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : f (p.map (endpoint true)) ≠ f (p.map (endpoint false)) := hi
  obtain ⟨b,hb⟩ : ∃ b : Bool, -s.val = (-1 : ℝ)^1 * (if b then 1 else -1) := by
    rcases s.property with h|h
    · exact ⟨true, by simp [h]⟩
    · exact ⟨false, by simp [h]⟩
  let t : PointSign := ⟨-s.val, by rcases s.property with h|h <;> simp [h]⟩
  obtain ⟨c,hc,he⟩ := cylinder p hr b z
  have cover := hr.trans halves_cover
  have hs : ∀ j, halves j ⊆ p.region := fun j => (subset_iUnion halves j).trans cover.ge
  let q := fun j => restrictPatch p (halves j) (halves_jordan j) (hs j)
  let ω := exteriorDerivative (fun x => scalarCovector (V := E n) (f x))
  obtain ⟨hω,hval⟩ := evaluate p hr (cellFace c 1 b) he f
  refine ⟨b,c,t,halves_jordan,hs,f,hb,rfl,hc,he,cover,halves_overlap,?_,?_,hω,hd,?_⟩
  · intro j u hu
    have sub := closure_mono (hs j)
    obtain ⟨U,a,hU,hm,ha,hp,hsg⟩ := hreg u (sub hu)
    exact ⟨U,a,hU,hm,(inter_subset_inter sub (Subset.refl U)).trans ha,hp.mono
      (inter_subset_inter sub (Subset.refl _)),hsg⟩
  · intro m P a w ha _
    refine ⟨Refinement.cover (P := P) ⟨w,1,s,plainPatch p⟩ 2 halves halves_jordan hs cover halves_overlap, ?_⟩
    apply split _ _ ha halves halves_jordan hs cover halves_overlap (fun _ => 1)
    · exact fun j => identical (plainPatch (q j))
    · intro j
      change 1 * signInt s = -(1 * signInt t) * 1
      simp only [one_mul, mul_one]
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_neg, Chains.signInt_cast, Chains.signInt_cast]
      exact (neg_neg _).symm
  · have hsum : (∑ j, s.val * patchIntegral (q j) (fun _ => 1) ω) =
        s.val * patchIntegral p (fun _ => 1) ω := by
      rw [← Finset.mul_sum]
      exact congrArg (s.val * ·)
        (Refine.subdivision ω hω (plainPatch p) halves halves_jordan hs cover halves_overlap).symm
    have hn : s.val ≠ 0 := by rcases s.property with h|h <;> simp [h]
    change -s.val * patchIntegral p _ ω ≠ 0 ∧
      (∑ j, s.val * patchIntegral (q j) (fun _ => 1) ω) ≠ 0 ∧ _
    rw [hsum, hval]
    exact ⟨mul_ne_zero (neg_ne_zero.mpr hn) (sub_ne_zero.mpr hd),
      mul_ne_zero hn (sub_ne_zero.mpr hd), by simp [t]⟩

end NotesR057.D04.U173.SplitFace
