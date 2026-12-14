import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeDescent
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeTags
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeGrids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvPolarizeDescent

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec InvPolarizeTagsSpec
open GradedSpec InvPolarizeGridsSpec InvPolarizeDescentSpec InvSizeSpec

noncomputable section

universe u v

set_option maxHeartbeats 4000000

open private centralExpCommutes from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

/-- An observable invariant along the kernel and along the source lattice
descends to the right cosets of the image lattice. -/
private theorem descend_to_image_lattice {G H E : Type*} [Group G] [Group H]
    (q : G →* H) (hq : Function.Surjective q) (Γ : Subgroup G) (Λ : Subgroup H)
    (hΛ : Γ.map q = Λ) (f : G → E)
    (hf : ∀ u, q u = 1 → ∀ x, f (u * x) = f x)
    (hΓ : ∀ u ∈ Γ, ∀ x, f (x * u) = f x) :
    ∃ F : H ⧸ Λ → E, ∀ g, F (QuotientGroup.mk (q g)) = f g := by
  classical
  have hqmk : Function.Surjective (fun g : G => (QuotientGroup.mk (q g) : H ⧸ Λ)) :=
    QuotientGroup.mk_surjective.comp hq
  let F : H ⧸ Λ → E := fun z => f (Classical.choose (hqmk z))
  refine ⟨F, fun x => ?_⟩
  let y := Classical.choose (hqmk (QuotientGroup.mk (q x)))
  have heq : (QuotientGroup.mk (q y) : H ⧸ Λ) = QuotientGroup.mk (q x) :=
    Classical.choose_spec (hqmk (QuotientGroup.mk (q x)))
  have hl : (q y)⁻¹ * q x ∈ Γ.map q := hΛ ▸ QuotientGroup.eq.mp heq
  obtain ⟨γ, hγ, hqγ⟩ := hl
  have hu : q ((y * γ) * x⁻¹) = 1 := by
    simp [map_mul, map_inv, hqγ]
  have h := hf _ hu x
  change f y = f x
  simpa [mul_assoc, hΓ _ hγ y] using h

private theorem phase_cancels (r : ℝ) (z w : ℂ) :
    (additivePhase r * z) * conjugate (additivePhase r * w) = z * conjugate w := by
  have hn : ‖additivePhase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hc : additivePhase r * conjugate (additivePhase r) = 1 := by
    change _ * star (additivePhase r) = _
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  unfold conjugate at *
  rw [star_mul]
  calc
    _ = (additivePhase r * star (additivePhase r)) * (z * star w) := by ring
    _ = _ := by rw [hc, one_mul]

/-- The matching central phases make the product constant on the fibers of the
proper-tag quotient, including at zeros of the scalar observable. -/
theorem descend_diagonal_product : descendDiagonalProductStatement.{u,v} := by
  intro N t k L M bg qg qs G bs P R eG iG qG hq hlat he hi hr hmap s hn a F η hF m χ T ξ hT hχ hξ
  let O (j : Fin m) (g : G.group.G) : ℂ :=
    F (QuotientGroup.mk (a * eG g)) * conjugate (χ (QuotientGroup.mk (iG g)) j)
  have hright (j : Fin m) (g : G.group.G) (hg : g ∈ G.space.lattice) (x : G.group.G) :
      O j (x * g) = O j x := by
    have h₁ : (QuotientGroup.mk (a * eG (x * g)) : M.Quotient) =
        QuotientGroup.mk (a * eG x) := by
      symm
      apply QuotientGroup.eq.mpr
      simpa [map_mul, mul_assoc] using (hmap g hg).1
    have h₂ : (QuotientGroup.mk (iG (x * g)) : P.space.Quotient) =
        QuotientGroup.mk (iG x) := by
      symm
      apply QuotientGroup.eq.mpr
      simpa [map_mul] using (hmap g hg).2
    simp only [O, h₁, h₂]
  have hleft (j : Fin m) (g : G.group.G) (hg : qG g = 1) (x : G.group.G) :
      O j (g * x) = O j x := by
    obtain ⟨z, rfl⟩ : ∃ z : supported L Set.univ, G.expCoordinates z = g := by
      refine ⟨G.coordinates.symm (G.group.log g), ?_⟩
      rw [GridModel.expCoordinates, LinearEquiv.apply_symm_apply]
      exact (Bch.diffeomorphism G.group).2.1 g
    obtain ⟨zR, hzR, hrR⟩ := hr z
    have hz : project L (properInputTags t : Set _) z.val = 0 := by
      rw [← hzR]
      have h : R.group.exp (R.coordinates zR) = R.group.exp (R.coordinates 0) := by
        change qG (G.group.exp (G.coordinates z)) = 1 at hg
        rw [← hrR, hg, map_zero]
        exact (ExpDerivative.exponential R.group).1.1.symm
      have hzero := R.coordinates.injective ((Bch.diffeomorphism R.group).1.injective h)
      rw [hzero]
      rfl
    obtain ⟨zP, hzP, hiP⟩ := hi z
    let w : L.layer (inputTop t) := z.val (inputTopTag t)
    have heG : eG (G.expCoordinates z) = N.exp (w : N.Algebra) :=
      (he z).trans (congrArg N.exp (InvPolarizeTags.top_evaluation_of_project_zero z.val hz))
    let v : T := ⟨P.coordinates zP, (hT _).mpr ((P.ordinary_coordinates _ _).mpr
      (hzP ▸ InvPolarizeTags.substituteTags_top z.val hz))⟩
    have hiG : iG (G.expCoordinates z) = P.group.exp (v : P.group.Algebra) := hiP
    have hvw : ((P.coordinates.symm v.val).val (fullTag t) : N.Algebra) =
        (t.factorial : ℝ) • (w : N.Algebra) := by
      change ((P.coordinates.symm (P.coordinates zP)).val (fullTag t) : N.Algebra) = _
      rw [P.coordinates.symm_apply_apply, hzP]
      exact InvPolarizeTags.substituteTags_full z.val
    have hη := hξ v ((t.factorial : ℝ) • w) hvw.symm
    rw [map_smul, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity)] at hη
    have hcomm := centralExpCommutes hn (hF.1 w) a
    have hobs : F (QuotientGroup.mk (a * eG (G.expCoordinates z * x))) =
        additivePhase (η w) * F (QuotientGroup.mk (a * eG x)) := by
      rw [map_mul, heG, ← mul_assoc, ← hcomm.eq, mul_assoc]
      exact hF.2.2 w (QuotientGroup.mk (a * eG x))
    have hvec : χ (QuotientGroup.mk (iG (G.expCoordinates z * x))) j =
        additivePhase (η w) * χ (QuotientGroup.mk (iG x)) j := by
      rw [map_mul, hiG, ← hη]
      exact hχ.2.2 v (QuotientGroup.mk (iG x)) j
    simp only [O, hobs, hvec, phase_cancels]
  choose f hf using fun j : Fin m =>
    descend_to_image_lattice qG hq _ _ hlat (O j) (hleft j) (hright j)
  exact ⟨f, hf⟩

open private project_apply mem_supported packed_repr from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private substitutionLinear from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeTags
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private q_le_q q_mul_q two_mul_q ceil_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private chainDistance_le_stepCost chainDistance_comm quotientDistance_le
  quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem power_le_Q (A : ℝ) (c : ℕ) : power A c ≤ Q A c :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

private theorem factorial_le_Q {A : ℝ} (hA : 2 ≤ A) (t : ℕ) :
    (t.factorial : ℝ) ≤ Q A t.factorial := by
  apply le_trans _ (power_le_Q A t.factorial)
  exact (Nat.cast_le.mpr t.factorial.lt_two_pow_self.le).trans
    (by push_cast; exact pow_le_pow_left₀ (by norm_num) hA _)

private theorem norm_basis_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (i : ι) :
    ‖b.equivFun (b i)‖ ≤ 1 := by
  classical
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self_apply]
  split <;> simp

section Directions

variable {N : NilpotentLieGroup.{u,v}} {t k d : ℕ} {L : Filtration N (inputDegree t)}
    {M : FilteredNilmanifold N k} {b : ComponentBases L} {q r : ℕ}

local instance selectedFintype {n : ℕ} {D : InvMultidegreeDataSpec.DegreeSet n}
    (S : Set (Fin n → ℕ)) : Fintype {a : Tag D // index a ∈ S} := Fintype.ofFinite _

private def includeProper (x : supported L (properInputTags t : Set _)) :
    supported L Set.univ :=
  ⟨x.val, mem_supported.mpr (fun a h => (h (Set.mem_univ (index a))).elim)⟩

private theorem project_includeProper (x : supported L (properInputTags t : Set _)) :
    project L (properInputTags t : Set _) (includeProper x).val = x.val := by
  funext a
  change project L (properInputTags t : Set _) x.val a = x.val a
  rw [project_apply]
  split_ifs with h
  · rfl
  · exact (mem_supported.mp x.property a h).symm

private theorem evaluation_direction_bound
    (B : AdaptedIntegralBasis M d) (R : GridModel b q (properInputTags t : Set _))
    {A : ℝ} {c : ℕ} (hA : 2 ≤ A) (hb : IsControlledBasis b B A c)
    (hR : GridBasisBounds R (Q A (c + 1))) (i : Fin R.dim) :
    ‖B.basis.equivFun (evaluate L (R.coordinates.symm (R.basis.basis i)).val)‖ ≤ Q A (c + 2) := by
  let S : Set (Fin 2 → ℕ) := properInputTags t
  let E := (evaluate L).comp (supported L S).subtype
  let x := R.coordinates.symm (R.basis.basis i)
  have hbound := InvPolarizeGrids.coordinateBound_of_columns.{u,u,0,0}
    (Graded.packedBasis b S) B.basis E
    (H := Q A c) (Real.exp_pos _).le (fun j l => by
      obtain ⟨a, ha, hh⟩ := Graded.packed_eval_height B b hb S j l
      change ‖B.basis.repr (evaluate L (Graded.packedBasis b S j).val) l‖ ≤ _
      rw [← ha]
      exact (rational_norm_le_height a).trans hh)
  have hcard : (Fintype.card (GridIndex b S) : ℝ) ≤ Q A c :=
    ((Nat.cast_le.mpr (Graded.packed_card b S)).trans hb.1).trans (power_le_Q A c)
  have heq : (Graded.packedBasis b S).equivFun x = (gridBasis R).equivFun (R.basis.basis i) := by
    funext j
    rw [gridBasis_equivFun_apply, Module.Basis.equivFun_apply, packed_repr,
      Module.Basis.equivFun_apply]
  have hpacked : ‖(Graded.packedBasis b S).equivFun x‖ ≤ Q A (c + 1) := by
    rw [heq]
    exact (hR.1 (R.basis.basis i)).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (norm_basis_le_one R.basis.basis i))
  have hc : 0 ≤ Q A c := Real.exp_nonneg _
  have hc' : 0 ≤ Q A (c + 1) := Real.exp_nonneg _
  exact (hbound x).trans (calc
    _ ≤ (Q A c * Q A c) * Q A (c + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcard hc) hpacked
        (norm_nonneg _) (mul_nonneg hc hc)
    _ ≤ Q A (c + 1) * Q A (c + 1) :=
      mul_le_mul_of_nonneg_right (by simpa only [max_self] using q_mul_q hA c c) hc'
    _ ≤ Q A (c + 2) := by simpa only [max_self] using q_mul_q hA (c + 1) (c + 1))

private theorem substitution_direction_bound
    (P : GridModel (slotBases b) r (squareFree t : Set _))
    (R : GridModel b q (properInputTags t : Set _)) {A : ℝ} {c : ℕ} (hA : 2 ≤ A)
    (hP : GridBasisBounds P (Q A (c + 1))) (hR : GridBasisBounds R (Q A (c + 1)))
    (i : Fin R.dim) :
    ‖P.basis.basis.equivFun
      (P.coordinates (substitutionLinear (R.coordinates.symm (R.basis.basis i)).val))‖ ≤
        Q A (max t.factorial (c + 1) + 2) := by
  let x := R.coordinates.symm (R.basis.basis i)
  let y := P.coordinates (substitutionLinear x.val)
  have hp : ‖(gridBasis R).equivFun (R.basis.basis i)‖ ≤ Q A (c + 1) :=
    (hR.1 (R.basis.basis i)).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (norm_basis_le_one R.basis.basis i))
  have hentry : ‖(gridBasis P).equivFun y‖ ≤ (t.factorial : ℝ) * Q A (c + 1) := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).mpr
    intro j
    rw [gridBasis_equivFun_apply, show P.coordinates.symm y = substitutionLinear x.val from
      P.coordinates.symm_apply_apply _]
    have htag : index j.1.val ∈ squareFree t := j.1.property
    have hsub : substituteTags x.val j.1.val =
        factorialWeight (index j.1.val) • x.val (weightTag j.1.val) :=
      ite_eq_left htag
    rw [show (substitutionLinear x.val).val j.1.val = substituteTags x.val j.1.val from rfl, hsub]
    let ltag := weightTag j.1.val
    let k : Fin (b.dim ltag) := j.2
    change ‖(b.basis ltag).equivFun
      (factorialWeight (index j.1.val) • x.val ltag) k‖ ≤ _
    rw [map_smul]
    change ‖factorialWeight (index j.1.val) * (b.basis ltag).equivFun (x.val ltag) k‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ factorialWeight (index j.1.val) from Nat.cast_nonneg _)]
    have hfac : factorialWeight (index j.1.val) ≤ (t.factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (weight_squareFree j.1.property 1))
    refine mul_le_mul hfac ?_ (norm_nonneg _) (Nat.cast_nonneg _)
    by_cases h : index ltag ∈ (properInputTags t : Set _)
    · let l : GridIndex b (properInputTags t : Set _) := ⟨⟨ltag, h⟩, k⟩
      have he := gridBasis_equivFun_apply R (R.basis.basis i) l
      exact (congrArg (fun z : ℝ => ‖z‖) he.symm).le.trans
        ((norm_le_pi_norm _ l).trans hp)
    · rw [mem_supported.mp x.property _ h, map_zero, Pi.zero_apply, norm_zero]
      exact (Real.exp_pos _).le
  refine (hP.2 y).trans ((mul_le_mul_of_nonneg_left hentry (Real.exp_pos _).le).trans ?_)
  let D := max t.factorial (c + 1)
  have h₁ := (factorial_le_Q hA t).trans (q_le_q hA (le_max_left t.factorial (c + 1)))
  have h₂ : Q A (c + 1) ≤ Q A D := q_le_q hA (le_max_right _ _)
  have h₃ : (t.factorial : ℝ) * Q A (c + 1) ≤ Q A (D + 1) :=
    (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Real.exp_pos _).le).trans
      (by simpa only [max_self] using q_mul_q hA D D)
  have h₄ : Q A (c + 1) ≤ Q A (D + 1) := h₂.trans (q_le_q hA (Nat.le_succ _))
  exact (mul_le_mul h₄ h₃ (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans (by simpa only [max_self] using q_mul_q hA (D + 1) (D + 1))

end Directions

private theorem radial_quotient_distance
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) {J H : ℝ} (hH : 0 < H)
    (hstep : ∀ g, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
      B.stepCost 1 g ≤ J * ‖ChartSpec.logCoords B.basis g‖)
    (hJ : 0 ≤ J) (v : N.Algebra) (hv : ‖B.basis.equivFun v‖ ≤ H)
    (r : ℝ) (hr : |r| ≤ H⁻¹) (x : N.G) :
    B.quotientDistance (QuotientGroup.mk (N.exp (r • v) * x)) (QuotientGroup.mk x) ≤
      J * H * |r| := by
  let g := N.exp (r • v)
  have hg : ‖ChartSpec.logCoords B.basis g‖ ≤ |r| * H := by
    have he : N.log (N.exp (r • v)) = r • v := (Bch.diffeomorphism N).1 _
    have hh : ChartSpec.logCoords B.basis g = B.basis.equivFun (r • v) := by
      funext i
      exact congrArg (fun z => B.basis.repr z i) he
    rw [hh, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have hsmall : ‖ChartSpec.logCoords B.basis g‖ ≤ 1 := hg.trans
    (by simpa [hH.ne'] using (mul_le_mul_of_nonneg_right hr hH.le))
  calc
    _ ≤ B.chainDistance (g * x) x := quotientDistance_le B _ _
    _ = B.chainDistance g 1 := by
      simpa only [one_mul] using ChainMetric.chainDistance_mul_right B g 1 x
    _ = B.chainDistance 1 g := chainDistance_comm B _ _
    _ ≤ B.stepCost 1 g := chainDistance_le_stepCost B _ _
    _ ≤ J * ‖ChartSpec.logCoords B.basis g‖ := hstep _ hsmall
    _ ≤ J * H * |r| :=
      (mul_le_mul_of_nonneg_left hg hJ).trans_eq (by ring)

private theorem product_difference (x y z w : ℂ) :
    ‖x * conjugate z - y * conjugate w‖ ≤
      ‖x - y‖ * ‖z‖ + ‖y‖ * ‖z - w‖ := by
  have h : x * conjugate z - y * conjugate w =
      (x - y) * conjugate z + y * (conjugate z - conjugate w) := by ring
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [conjugate, norm_mul, ← star_sub, norm_star]

private theorem height_mono {x H K : ℝ} (h : RationalEntryHeightAtMost x H)
    (hHK : H ≤ K) : RationalEntryHeightAtMost x K := by
  obtain ⟨a, ha, hH⟩ := h
  exact ⟨a, ha, hH.trans hHK⟩

set_option maxHeartbeats 6000000 in
/-- Bound all the descended coordinates by lifting small radial moves through
the linear inclusion of the proper tags. -/
theorem descend_diagonal_product_controlled.{u₁,v₁} :
    descendDiagonalProductControlledStatement.{u₁,v₁} := by
  intro t k s c
  obtain ⟨E₁, h₁⟩ := ChainMetric.singleStep_conditional Chart.coordinateChanges.{u₁,v₁} s k
  obtain ⟨E₂, h₂⟩ := ChainMetric.singleStep_conditional Chart.coordinateChanges.{0,0} (t + 1) (t + 1)
  obtain ⟨E₃, h₃⟩ := ChainMetric.translationComparison_conditional
    Chart.coordinateChanges.{u₁,v₁} Chart.adjoint.{u₁,v₁} s k
  obtain ⟨D₁, b₁⟩ := Grids.budget.2.2 E₁ c (c + 1)
  obtain ⟨D₂, b₂⟩ := Grids.budget.2.2 E₂ c (c + 1)
  obtain ⟨D₃, b₃⟩ := Grids.budget.2.2 E₃ c (c + 1)
  let J := max (max D₁ D₂) (max D₃ (max t.factorial (c + 1) + 2))
  have hcJ : c ≤ J := by dsimp [J]; omega
  refine ⟨J + 7, ?_⟩
  intro N d L M b qg qs B A G P R eG iG qG hq hlat he hi hr hmap hn a F η hF
    m χ T ξ hT hχ hξ hA hL hb hP hR hPB hRB hnP ha hFc hχc
  obtain ⟨f, hf⟩ := descend_diagonal_product.{u₁,v₁}
    G P R eG iG qG hq hlat he hi hr hmap s hn a F η hF χ T ξ hT hχ hξ
  refine ⟨f, ?_, hf⟩
  let W := Q A J
  have hW : 0 < W := Real.exp_pos _
  have hQW : Q A c ≤ W := q_le_q hA hcJ
  let height := ⌈Q A c⌉₊
  have hceil : Q A c ≤ (height : ℝ) := Nat.le_ceil _
  obtain ⟨hheight, hceil'⟩ := ceil_q hA c
  have hBN : ChartSpec.RationalBasis B.basis height :=
    fun i j l => height_mono (hL.2.1 i j l) hceil
  have hBP : ChartSpec.RationalBasis P.basis.basis height :=
    fun i j l => height_mono (hP.2.1 i j l) hceil
  have hB₁ : ChainMetricSpec.budget d height E₁ ≤ W :=
    (b₁ A d height hA hheight hL.1 hceil').trans (q_le_q hA (by dsimp [J]; omega))
  have hB₂ : ChainMetricSpec.budget P.dim height E₂ ≤ W :=
    (b₂ A P.dim height hA hheight hP.1 hceil').trans (q_le_q hA (by dsimp [J]; omega))
  have hB₃ : ChainMetricSpec.budget d height E₃ ≤ W :=
    (b₃ A d height hA hheight hL.1 hceil').trans (q_le_q hA (by dsimp [J]; omega))
  have hdim : (R.dim : ℝ) ≤ W := hR.1.trans ((power_le_Q A c).trans hQW)
  have hstepN (g : N.G) (hg : ‖ChartSpec.logCoords B.basis g‖ ≤ 1) :
      B.stepCost 1 g ≤ W * ‖ChartSpec.logCoords B.basis g‖ :=
    (h₁ N d height M B hn hheight hBN g hg).trans
      (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _))
  have hstepP (g : P.group.G) (hg : ‖ChartSpec.logCoords P.basis.basis g‖ ≤ 1) :
      P.basis.stepCost 1 g ≤ W * ‖ChartSpec.logCoords P.basis.basis g‖ :=
    (h₂ P.group P.dim height P.space P.basis hnP hheight hBP g hg).trans
      (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))
  have htranslate (x y : M.Quotient) :
      B.quotientDistance (a • x) (a • y) ≤ W * B.quotientDistance x y :=
    ((h₃ N d height M B hn hheight hBN a (ha.trans hceil)).2 x y).1.trans
      (mul_le_mul_of_nonneg_right hB₃ (quotientDistance_nonneg B _ _))
  obtain ⟨sF, lF, hsF, hlF, hsumF, hsupF, hlipF⟩ := hFc
  obtain ⟨sχ, lχ, hsχ, hlχ, hsumχ, hsupχ, hlipχ⟩ := hχc.2
  have hsf : sF ≤ W := (le_add_of_nonneg_right hlF).trans (hsumF.trans hQW)
  have hlf : lF ≤ W := (le_add_of_nonneg_left hsF).trans (hsumF.trans hQW)
  have hsvec : sχ ≤ W := (le_add_of_nonneg_right hlχ).trans (hsumχ.trans hQW)
  have hlvec : lχ ≤ W := (le_add_of_nonneg_left hsχ).trans (hsumχ.trans hQW)
  have hsquare : W * W ≤ Q A (J + 1) := by
    simpa only [max_self] using q_mul_q hA J J
  have hprod (i : ℕ) : W * Q A (J + i) ≤ Q A (J + i + 1) := by
    simpa only [max_eq_right (Nat.le_add_right J i)] using q_mul_q hA J (J + i)
  intro j
  refine ⟨Q A (J + 1), Q A (J + 6), (Real.exp_pos _).le, (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * Q A (J + 6) := by
        have h := q_le_q hA (show J + 1 ≤ J + 6 by omega)
        linarith
      _ ≤ Q A (J + 7) := two_mul_q hA (J + 6)
  · intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x, rfl⟩ := hq y
    rw [hf j x, norm_mul, conjugate, norm_star]
    exact (mul_le_mul ((hsupF _).trans hsf)
      (((PiLp.norm_apply_le (χ _) j).trans (hsupχ _)).trans hsvec)
      (norm_nonneg _) hW.le).trans hsquare
  · have hLip := InvMulti.observableLipschitzFromRadial R.basis (f j)
      W⁻¹ (Q A (J + 5)) (inv_pos.mpr hW) (Real.exp_pos _).le
    intro y z
    refine (hLip ?_ y z).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hdim (Real.exp_pos _).le).trans (hprod 5))
      (quotientDistance_nonneg R.basis y z))
    intro i δ hδ x
    obtain ⟨g, rfl⟩ := hq x
    let v := R.coordinates.symm (R.basis.basis i)
    let w := includeProper (δ • v)
    let lift := G.expCoordinates w
    have hw : qG lift = R.group.exp (δ • R.basis.basis i) := by
      obtain ⟨y, hy, hyexp⟩ := hr w
      have hyv : y = δ • v := Subtype.ext (hy.trans (project_includeProper (δ • v)))
      change qG (G.group.exp (G.coordinates w)) = _
      rw [hyexp, hyv, map_smul, R.coordinates.apply_symm_apply]
    have hew : eG lift = N.exp (δ • evaluate L v.val) := by
      rw [he w]
      exact congrArg N.exp (map_smul (evaluate L) δ v.val)
    let p := P.coordinates (substitutionLinear v.val)
    have hiw : iG lift = P.group.exp (δ • p) := by
      obtain ⟨y, hy, hyexp⟩ := hi w
      have hy' : y = substitutionLinear (δ • v.val) := Subtype.ext hy
      change iG (G.group.exp (G.coordinates w)) = _
      rw [hyexp, hy', map_smul, map_smul]
    rw [← hw, ← map_mul, hf j (lift * g), hf j g, map_mul, map_mul]
    apply (product_difference _ _ _ _).trans
    have hev : ‖B.basis.equivFun (evaluate L v.val)‖ ≤ W :=
      (evaluation_direction_bound B R hA hb hRB i).trans
        (q_le_q hA (show c + 2 ≤ J by dsimp [J]; omega))
    have hiv : ‖P.basis.basis.equivFun p‖ ≤ W :=
      (substitution_direction_bound P R hA hPB hRB i).trans
        (q_le_q hA (show max t.factorial (c + 1) + 2 ≤ J by dsimp [J]; omega))
    have hdF := radial_quotient_distance B hW hstepN hW.le (evaluate L v.val) hev δ hδ (eG g)
    have hdχ := radial_quotient_distance P.basis hW hstepP hW.le p hiv δ hδ (iG g)
    have hdistF : B.quotientDistance (QuotientGroup.mk (a * (eG lift * eG g)))
        (QuotientGroup.mk (a * eG g)) ≤ W * (W * W * |δ|) := by
      rw [hew]
      exact (htranslate _ _).trans (mul_le_mul_of_nonneg_left hdF hW.le)
    have hdiffF : ‖F (QuotientGroup.mk (a * (eG lift * eG g))) -
        F (QuotientGroup.mk (a * eG g))‖ ≤ Q A (J + 3) * |δ| := by
      apply (hlipF _ _).trans
      calc
        _ ≤ W * (W * (W * W * |δ|)) :=
          mul_le_mul hlf hdistF (quotientDistance_nonneg B _ _) hW.le
        _ = (W * (W * (W * W))) * |δ| := by ring
        _ ≤ Q A (J + 3) * |δ| := by
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hsquare hW.le).trans (hprod 1)) hW.le).trans (hprod 2))
            (abs_nonneg _)
    have hdiffχ : ‖χ (QuotientGroup.mk (iG lift * iG g)) j -
        χ (QuotientGroup.mk (iG g)) j‖ ≤ Q A (J + 3) * |δ| := by
      refine (PiLp.norm_apply_le
        (χ (QuotientGroup.mk (iG lift * iG g)) - χ (QuotientGroup.mk (iG g))) j).trans
          ((hlipχ _ _).trans ?_)
      rw [hiw]
      calc
        _ ≤ W * (W * W * |δ|) :=
          mul_le_mul hlvec hdχ (quotientDistance_nonneg P.basis _ _) hW.le
        _ = (W * (W * W)) * |δ| := by ring
        _ ≤ Q A (J + 3) * |δ| := by
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hsquare hW.le).trans
              ((hprod 1).trans (q_le_q hA (by omega)))) (abs_nonneg _)
    have hsupχ' : ‖χ (QuotientGroup.mk (iG lift * iG g)) j‖ ≤ W :=
      (PiLp.norm_apply_le _ j).trans ((hsupχ _).trans hsvec)
    have hsupF' : ‖F (QuotientGroup.mk (a * eG g))‖ ≤ W := (hsupF _).trans hsf
    calc
      _ ≤ (Q A (J + 3) * |δ|) * W + W * (Q A (J + 3) * |δ|) :=
        add_le_add (mul_le_mul hdiffF hsupχ' (norm_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)))
          (mul_le_mul hsupF' hdiffχ (norm_nonneg _) hW.le)
      _ = 2 * (W * Q A (J + 3)) * |δ| := by ring
      _ ≤ Q A (J + 5) * |δ| := by
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hprod 3) (by norm_num)).trans
            (two_mul_q hA (J + 4))) (abs_nonneg _)

end

end LocalUniformity.InvPolarizeDescent
