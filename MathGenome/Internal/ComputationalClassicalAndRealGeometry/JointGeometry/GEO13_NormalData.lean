import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_NormalData
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_DoubleHeight
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeApprox
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace JointGeometry.NormalData

open Set Matrix MvPolynomial Filter
open Specs.JointGeometry.NormalData Specs.JointGeometry.RealAffine
open Specs.JointGeometry.RelativeApprox
open scoped Matrix ContDiff Topology

noncomputable section

private theorem gram_symm {R : Type*} [CommRing R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) : (gram G).IsSymm := by
  simp [Matrix.IsSymm, gram, transpose_mul]

private theorem gramNumerator_symm {R : Type*} [CommRing R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) : (gramNumerator G).IsSymm := by
  simp [Matrix.IsSymm, gramNumerator, transpose_mul, Matrix.mul_assoc,
    (gram_symm G).adjugate.eq]

private theorem gram_ker {k n : ℕ} (G : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ)
    (hv : gram G *ᵥ v = 0) : Gᵀ *ᵥ v = 0 := by
  have h := Matrix.ker_mulVecLin_transpose_mul_self Gᵀ
  rw [transpose_transpose, ← gram] at h
  exact (SetLike.ext_iff.mp h v).mp hv

theorem gramIdentity : GramIdentity := by
  intro k n G
  have hpos : (gram G).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
    · simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using (gram_symm G).eq
    · change 0 ≤ v ⬝ᵥ ((G * Gᵀ) *ᵥ v)
      rw [← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose Gᵀ v, transpose_transpose]
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  refine ⟨hpos.det_nonneg, ?_, ?_⟩
  · intro hdet
    have hz : gram G * (gram G).adjugate = 0 := by
      rw [mul_adjugate, hdet, zero_smul]
    have hz' : Gᵀ * (gram G).adjugate = 0 := by
      apply ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec, zero_mulVec]
      apply gram_ker
      rw [mulVec_mulVec, hz, zero_mulVec]
    simp [gramNumerator, hz']
  · intro B hB hBB hr _
    have hcol (j : Fin n) : ∃ v : Fin k → ℝ, Gᵀ *ᵥ v = B *ᵥ Pi.single j 1 := by
      have h : B *ᵥ Pi.single j 1 ∈ LinearMap.range B.toLin' := ⟨Pi.single j 1, rfl⟩
      rw [hr] at h
      exact h
    choose c hc using hcol
    let C : Matrix (Fin k) (Fin n) ℝ := of fun i j => c j i
    have hC : Gᵀ * C = B := by
      apply ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec]
      convert hc j using 2
      rw [mulVec_single_one]
      rfl
    have hfix (j : Fin k) : B *ᵥ (Gᵀ *ᵥ Pi.single j 1) = Gᵀ *ᵥ Pi.single j 1 := by
      have h : Gᵀ *ᵥ Pi.single j 1 ∈ LinearMap.range B.toLin' := by
        rw [hr]
        exact ⟨_, rfl⟩
      obtain ⟨u, hu⟩ := h
      change B *ᵥ u = _ at hu
      rw [← hu, mulVec_mulVec, hBB]
    have hBG : B * Gᵀ = Gᵀ := by
      apply ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec]
      exact hfix j
    have hGB : G * B = G := by
      have h := congrArg Matrix.transpose hBG
      simpa [transpose_mul, hB.eq] using h
    calc
      gramNumerator G = gramNumerator G * B := by
        simp [gramNumerator, Matrix.mul_assoc, hGB]
      _ = Gᵀ * ((gram G).adjugate * gram G) * C := by
        nth_rw 1 [← hC]
        simp only [gramNumerator, gram, Matrix.mul_assoc]
      _ = (gram G).det • B := by
        rw [adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hC]

private theorem map_gram {n k : ℕ} (x : Point n)
    (G : Matrix (Fin k) (Fin n) (Poly n)) :
    (eval x) ((gram G).det) = (gram (G.map (eval x))).det := by
  rw [RingHom.map_det]
  congr 1
  exact Matrix.map_mul (f := eval x)

private theorem map_gramNumerator {n k : ℕ} (x : Point n)
    (G : Matrix (Fin k) (Fin n) (Poly n)) :
    (gramNumerator G).map (eval x) = gramNumerator (G.map (eval x)) := by
  have h : (gram G).map (eval x) = gram (G.map (eval x)) :=
    Matrix.map_mul (f := eval x)
  simp only [gramNumerator, Matrix.map_mul (f := eval x)]
  have ha : (gram G).adjugate.map (eval x) = ((gram G).map (eval x)).adjugate :=
    (eval x).map_adjugate (gram G)
  rw [ha, h]
  rfl

private theorem gram_range_rank {k n : ℕ} (G : Matrix (Fin k) (Fin n) ℝ)
    (h : (gram G).det ≠ 0) :
    Module.finrank ℝ (LinearMap.range Gᵀ.toLin') = k := by
  have hi : Function.Injective Gᵀ.toLin' := by
    intro u v huv
    apply Matrix.mulVec_injective_of_det_ne_zero h
    rw [gram, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (G *ᵥ ·) huv
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_fin_fun]

theorem gramExtension : GramExtension := by
  classical
  intro n k l ι _ P e G B hP hB
  by_cases hEmpty : P = ∅
  · subst P
    refine ⟨0, 1, rfl, fun x => by simp, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
    · rw [hEmpty]
      simp
    · rw [hEmpty]
      simp
  let N := ∑ j, gramNumerator (G j)
  let D := (∑ j, (gram (G j)).det) + ∑ i, e i ^ 2
  have hD (x : Point n) : eval x D =
      (∑ j, (gram ((G j).map (eval x))).det) + ∑ i, eval x (e i) ^ 2 := by
    simp only [D, map_add, map_sum, map_pow, map_gram]
  have hDpos (x : Point n) : 0 < eval x D := by
    rw [hD]
    have hnon (j : ι) : 0 ≤ (gram ((G j).map (eval x))).det := (gramIdentity _).1
    by_cases hx : x ∈ P
    · obtain ⟨j, hj⟩ := (hB x hx).2.2.2.2
      exact add_pos_of_pos_of_nonneg
        ((lt_of_le_of_ne (hnon j) hj.symm).trans_le
          (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ j)))
        (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    · have he : ∃ i, eval x (e i) ≠ 0 := by
        by_contra! h
        apply hx
        rw [hP]
        rintro f ⟨i, rfl⟩
        exact h i
      obtain ⟨i, hi⟩ := he
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun j _ => hnon j))
        ((sq_pos_of_ne_zero hi).trans_le
          (Finset.single_le_sum (f := fun j => eval x (e j) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)))
  refine ⟨N, D, ?_, hDpos, ?_, fun h => (hEmpty h).elim, fun _ => ⟨rfl, rfl⟩⟩
  · apply Matrix.ext
    intro a b
    simp only [transpose_apply, N, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congr_fun (congr_fun (gramNumerator_symm (G j)).eq a) b
  · intro x hx
    obtain ⟨hs, hi, hle, hk, _⟩ := hB x hx
    have he (i : Fin l) : eval x (e i) = 0 := by
      rw [hP] at hx
      exact hx _ (mem_range_self i)
    have hterm (j : ι) : gramNumerator ((G j).map (eval x)) =
        (gram ((G j).map (eval x))).det • B x := by
      by_cases hz : (gram ((G j).map (eval x))).det = 0
      · rw [(gramIdentity _).2.1 hz, hz, zero_smul]
      · exact (gramIdentity _).2.2 _ hs hi
          (Submodule.eq_of_le_of_finrank_le (hle j) (by rw [gram_range_rank _ hz, hk])).symm hz
    rw [hD]
    simp only [he, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero,
      Finset.sum_smul]
    rw [← Finset.sum_congr rfl (fun j _ => hterm j)]
    apply Matrix.ext
    intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, N, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      congr_fun (congr_fun (map_gramNumerator x (G j)) a) b


open private smooth_eval from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeApprox
open scoped Manifold

private theorem eval_quotient_smooth {n : ℕ} (N D : Poly n) (hD : ∀ x, 0 < eval x D) :
    ContDiff ℝ ∞ (fun x : Point n => eval x N / eval x D) :=
  (smooth_eval N).div (smooth_eval D) (fun x => (hD x).ne')

private theorem compact_subset_box {n : ℕ} {K : Set (Point n)} (hK : IsCompact K) :
    ∃ a b : Point n, K ⊆ Icc a b := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  refine ⟨fun _ => -R, fun _ => R, ?_⟩
  intro x hx
  have hi (i : Fin n) : |x i| ≤ R :=
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans (hR x hx)
  exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩

private theorem relativeScalar {n m : ℕ} {P K O : Set (Point n)} (p : Fin m → Poly n)
    (hPc : IsCompact P) (hPa : isAlgebraic P) (hPn : isNonsingular P)
    (hp : Ideal.span (range p) = vanishingIdeal P)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (f : Point n → ℝ) (hf : ContDiffOn ℝ ∞ f O)
    (N D : Poly n) (hD : ∀ x, 0 < eval x D)
    (hP : ∀ x ∈ P, eval x N / eval x D = f x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Point n → ℝ, PositiveQuotient g ∧ EqOn g f P ∧ C1Close K ε g f := by
  let a := fun x : Point n => eval x N / eval x D
  obtain ⟨χ, hχzero, hχone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓘(ℝ, Point n)) (n := (⊤ : ℕ∞))
    hO.isClosed_compl hK.isClosed
    (disjoint_left.mpr (fun x hx hy => hx (hKO hy)))
  have ha : ContDiff ℝ ∞ a := eval_quotient_smooth N D hD
  have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  let F := fun x => χ x * (f x - a x)
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact hχ.contDiffAt.mul ((hf.contDiffAt (hO.mem_nhds hx)).sub ha.contDiffAt)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hχzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [F, hy]
  have hFzero : ∀ x ∈ P, F x = 0 := by
    intro x hx
    simp [F, a, hP x hx]
  obtain ⟨lo, hi, hbox⟩ := compact_subset_box hK
  obtain ⟨q, hqP, hq⟩ := JointGeometry.RelativeApprox.polynomialApproximation
    p F hPc hPa hPn hp hF hFzero lo hi ε hε
  let g := fun x => (eval x q) + a x
  refine ⟨g, ⟨q * D + N, D, hD, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [g, a, map_add, map_mul, add_div, mul_div_cancel_right₀ _ (hD x).ne']
  · intro x hx
    have hqx : eval x q = 0 := (JointGeometry.RealAffine.mem_vanishingIdeal.mp hqP) x hx
    simp [g, a, hqx, hP x hx]
  · intro x hx
    have hgerm : f =ᶠ[𝓝 x] (fun y => F y + a y) := by
      filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [F, hy]
    have hFadd : fderiv ℝ (fun y => F y + a y) x = fderiv ℝ F x + fderiv ℝ a x :=
      fderiv_add (hF.differentiable (by simp) x) (ha.differentiable (by simp) x)
    have hgadd : fderiv ℝ (fun y => eval y q + a y) x =
        fderiv ℝ (fun y => eval y q) x + fderiv ℝ a x :=
      fderiv_add ((smooth_eval q).differentiable (by simp) x) (ha.differentiable (by simp) x)
    obtain ⟨hqv, hqd⟩ := hq x (hbox hx)
    refine ⟨?_, ?_⟩
    · change |eval x q + a x - f x| < ε
      rw [hgerm.eq_of_nhds, add_sub_add_right_eq_sub]
      exact hqv
    · intro i
      change |fderiv ℝ (fun y => eval y q + a y) x (Pi.single i 1) -
        fderiv ℝ f x (Pi.single i 1)| < ε
      rw [hgerm.fderiv_eq, hFadd, hgadd]
      simpa only [_root_.add_apply, add_sub_add_right_eq_sub] using hqd i

theorem relativeNormalApproximation : RelativeNormalApproximation := by
  intro n m P p K O B w N D hPc hPa hPn hp hK hO hPO hKO hB hw hBs hNs hD hP ε hε
  have hQ (i j : Fin n) : ∃ g : Point n → ℝ,
      PositiveQuotient g ∧ EqOn g (fun x => B x i j) P ∧
      C1Close K ε g (fun x => B x i j) := by
    apply relativeScalar p hPc hPa hPn hp hK hO hKO _ (hB i j) (N i j) D hD _ ε hε
    intro x hx
    have h := congr_fun (congr_fun (hP x hx).1 i) j
    change eval x (N i j) = eval x D * B x i j at h
    exact (div_eq_iff (hD x).ne').mpr (by simpa [mul_comm] using h)
  have hv (i : Fin n) : ∃ g : Point n → ℝ,
      PositiveQuotient g ∧ EqOn g (fun x => w x i) P ∧
      C1Close K ε g (fun x => w x i) := by
    apply relativeScalar p hPc hPa hPn hp hK hO hKO _ (hw i) 0 1 (by simp) _ ε hε
    intro x hx
    simp [(hP x hx).2]
  choose f hf using hQ
  choose g hg using hv
  let Q := fun (x : Point n) (i j : Fin n) => f (min i j) (max i j) x
  refine ⟨Q, fun x i => g i x, ?_, (fun i j => (hf _ _).1), (fun i => (hg i).1), ?_, ?_,
    fun i => (hg i).2.2⟩
  · intro x
    ext i j
    change f (min j i) (max j i) x = f (min i j) (max i j) x
    rw [min_comm j i, max_comm j i]
  · intro x hx
    refine ⟨?_, (hP x hx).2 ▸ funext (fun i => (hg i).2.1 hx)⟩
    ext i j
    change f (min i j) (max i j) x = B x i j
    rw [(hf _ _).2.1 hx]
    change B x (min i j) (max i j) = B x i j
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact congr_fun (congr_fun (hBs x (hPO hx)).eq i) j
  · intro i j
    have hn (x : Point n) (hx : x ∈ K) :
        (fun y => B y (min i j) (max i j)) =ᶠ[𝓝 x] (fun y => B y i j) := by
      filter_upwards [hO.mem_nhds (hKO hx)] with y hy
      rcases le_total i j with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        exact congr_fun (congr_fun (hBs y hy).eq i) j
    intro x hx
    obtain ⟨hval, hder⟩ := (hf (min i j) (max i j)).2.2 x hx
    have hh := hn x hx
    exact ⟨by simpa only [Q, ← hh.eq_of_nhds] using hval,
      fun l => by simpa only [Q, ← hh.fderiv_eq (𝕜 := ℝ)] using hder l⟩


open Specs.JointGeometry.GEO13_Tube
open JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open SmoothManifolds.ModelData SmoothManifolds.MapData SmoothManifolds.EmbeddedData
  SmoothManifolds.EuclideanTubularData SmoothManifolds.EuclideanTubular

open private ambientBaseExtension contDiff_squareLength norm_sq_le_squareLength squareLength
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube

private theorem projectorRange {d n : ℕ} {S : Set (Point n)} {M : Manifold d .euclidean S}
    {T : Manifold n .euclidean (Point n)} (U : UniformTube M T) (p : S) :
    LinearMap.range (U.projector p).toLinearMap = normalFiber M Subtype.val p := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact U.isProjector.1 p v
  · intro v hv
    exact ⟨v, U.isProjector.2.2.1 p v hv⟩

private theorem projectorSubtract {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (p : S) (v : Point n) :
    v - U.projector p v ∈ ambientTangent M Subtype.val p := by
  let N := normalFiber M Subtype.val p
  let E := ambientTangent M Subtype.val p
  have hc : IsCompl N E := (isCompl_dotOrthogonal E).symm
  have he : U.projector p v = N.projection E hc v := by
    let w := N.projection E hc v
    have hw : w ∈ N := Submodule.projection_apply_mem _ _
    have hz : v - w ∈ E := Submodule.sub_projection_mem hc v
    have h := U.isProjector.2.1 p (v - w) hz
    rwa [map_sub, U.isProjector.2.2.1 p w hw, sub_eq_zero] at h
  rw [he]
  exact Submodule.sub_projection_mem hc v

private theorem projectorSymm {d n : ℕ} {S : Set (Point n)} {M : Manifold d .euclidean S}
    {T : Manifold n .euclidean (Point n)} (U : UniformTube M T) (p : S) :
    (LinearMap.toMatrix' (U.projector p).toLinearMap).IsSymm := by
  have h (a b : Point n) : (U.projector p a) ⬝ᵥ b = a ⬝ᵥ (U.projector p b) := by
    have h₁ := U.isProjector.1 p a _ (projectorSubtract U p b)
    have h₂ := U.isProjector.1 p b _ (projectorSubtract U p a)
    rw [dotProduct_sub, sub_eq_zero] at h₁ h₂
    rw [h₁, dotProduct_comm a, h₂, dotProduct_comm (U.projector p a)]
  apply Matrix.ext
  intro i j
  change U.projector p (Pi.single i 1) j = U.projector p (Pi.single j 1) i
  simpa only [dotProduct_single, single_dotProduct,
    one_mul, mul_one] using h (Pi.single i 1) (Pi.single j 1)

private theorem projectorIdem {d n : ℕ} {S : Set (Point n)} {M : Manifold d .euclidean S}
    {T : Manifold n .euclidean (Point n)} (U : UniformTube M T) (p : S) :
    let B := LinearMap.toMatrix' (U.projector p).toLinearMap
    B * B = B := by
  dsimp only
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  exact U.isProjector.2.2.1 p _ (U.isProjector.1 p x)

private theorem compactClosedTube {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (hS : IsCompact S) {r : ℝ} (hr : 0 < r) (hrU : r < U.radius) :
    IsCompact (closedTube U r) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let C : Set (S × Point n) := {z | U.projector z.1 z.2 = z.2 ∧ squareLength z.2 ≤ r ^ 2}
  have hproj : Continuous (fun z : S × Point n => U.projector z.1 z.2) := by
    have hcoeff (j : Fin n) : Continuous (fun p => U.projector p (Pi.single j 1)) :=
      continuous_iff_continuousAt.mpr (fun p => (U.isProjector.2.2.2 _ p).1)
    have hform (z : S × Point n) :
        U.projector z.1 z.2 = ∑ j, z.2 j • U.projector z.1 (Pi.single j 1) := by
      let L := U.projector z.1
      change L z.2 = ∑ j, z.2 j • L (Pi.single j 1)
      simp_rw [← map_smul L, ← map_sum]
      congr 1
      ext i
      simp [Pi.smul_apply, Pi.single_apply]
    simp_rw [hform]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).smul ((hcoeff j).comp continuous_fst)
  have hCclosed : IsClosed C := (isClosed_eq hproj continuous_snd).inter
    (isClosed_le (contDiff_squareLength.continuous.comp continuous_snd) continuous_const)
  have hC : IsCompact C := (isCompact_univ.prod (isCompact_closedBall (0 : Point n) r))
    |>.of_isClosed_subset hCclosed (fun z hz => ⟨mem_univ _, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp ((norm_sq_le_squareLength _).trans hz.2)⟩)
  have heq : closedTube U r = (fun z : S × Point n => z.1.val + z.2) '' C := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val.val, ⟨U.isProjector.2.2.1 _ _ z.val.property, hz⟩, U.addition_eq z |>.symm⟩
    · rintro ⟨z, hz, rfl⟩
      have hn : z.2 ∈ normalFiber M Subtype.val z.1 := hz.1 ▸ U.isProjector.1 z.1 z.2
      let v : NormalTotal M Subtype.val := ⟨z, hn⟩
      have hv : v ∈ normalDisk M U.radius :=
        hz.2.trans_lt ((sq_lt_sq₀ hr.le U.positive.le).mpr hrU)
      exact ⟨⟨v, hv⟩, hz.2, U.addition_eq _⟩
  rw [heq]
  exact hC.image ((continuous_subtype_val.comp continuous_fst).add continuous_snd)

private theorem smoothProjectorExtension {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (hT : euclideanChart n ∈ T.smoothStructure.val) (v : Point n) :
    ∀ x : U.neighborhood, HasLocalContDiffExtensionAt (⊤ : ℕ∞) Subtype.val
      (fun y : U.neighborhood => U.projector (U.base y) v) x := by
  intro x
  let O := U.neighborhood
  let e := (euclideanChart n).subtypeRestr (s := ⟨O, U.openNeighborhood⟩) ⟨x⟩
  let dchart := tangentChart M (U.base x)
  have he : e ∈ openSubsetAtlas T.smoothStructure.val O U.openNeighborhood :=
    ⟨⟨x⟩, euclideanChart n, hT, rfl⟩
  have hex : x ∈ e.source := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  have hd := tangentChart_mem M (U.base x)
  have hdx := mem_tangentChart_source M (U.base x)
  obtain ⟨A, hA, hxA, f, hf, hfEq⟩ := (U.smoothBase x).2 e he dchart hd hex hdx
  obtain ⟨V, hV, hxV, g, hg, hgEq⟩ := (U.isProjector.2.2.2 v (U.base x)).2 dchart hd hdx
  have hfAt : ContDiffAt ℝ (⊤ : ℕ∞) f x.val := hf.contDiffAt (hA.mem_nhds hxA)
  have hfx : f x.val = (dchart (U.base x)).val := hfEq.eq_of_nhds
  have hxV' : f x.val ∈ V := hfx ▸ hxV
  apply localExtension_of_subtype_germ _ _ _ x
  refine ⟨A ∩ f ⁻¹' V, ?_, ⟨hxA, hxV'⟩, g ∘ f, ?_, ?_⟩
  · exact hf.continuousOn.isOpen_inter_preimage hA hV
  · exact hg.comp (hf.mono inter_subset_left) inter_subset_right
  · filter_upwards [hfEq, hgEq.comp_tendsto (U.smoothBase x).1] with y hy hgy
    exact (congrArg g hy).trans hgy

theorem tubeNormalApproximation : TubeNormalApproximation := by
  classical
  intro d n m l S M T U P p e hS hT hEmb _ hPc hPa hPn hPS he hPe hG r hr hrU ε hε
  let b := fun x : Point (n + 1) => if hx : x ∈ U.neighborhood then
    LinearMap.toMatrix' (U.projector (U.base ⟨x, hx⟩)).toLinearMap else 0
  obtain ⟨ρ, hρ, hρEq⟩ := ambientBaseExtension M T hT hEmb.1 U
  let w := fun x => x - ρ x
  have hb (x : U.neighborhood) :
      b x.val = LinearMap.toMatrix' (U.projector (U.base x)).toLinearMap := dite_eq_left x.property
  have hb_smooth (i j : Fin (n + 1)) : ContDiffOn ℝ ∞ (fun x => b x i j) U.neighborhood := by
    intro x hx
    obtain ⟨V, hV, hxV, f, hf, hfEq⟩ := smoothProjectorExtension U hT (Pi.single j 1) ⟨x, hx⟩
    have heq : (fun y => f y i) =ᶠ[𝓝 x] (fun y => b y i j) := by
      filter_upwards [(hV.inter U.openNeighborhood).mem_nhds ⟨hxV, hx⟩] with y hy
      rw [hb ⟨y, hy.2⟩, LinearMap.toMatrix'_apply]
      exact congr_fun (hfEq ⟨y, hy.2⟩ hy.1) i
    exact (((contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i).contDiffAt.comp x
      (hf.contDiffAt (hV.mem_nhds hxV))).congr_of_eventuallyEq heq.symm).contDiffWithinAt
  have hw_smooth (i : Fin (n + 1)) : ContDiffOn ℝ ∞ (fun x => w x i) U.neighborhood :=
    (contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i).comp_contDiffOn (contDiffOn_id.sub hρ)
  have hbB (x : S) :
      b x.val = LinearMap.toMatrix' (U.projector x).toLinearMap := by
    rw [hb ⟨x.val, U.containsBase x.property⟩, U.fixesBase]
  have hW (x : S) : w x.val = 0 := by
    change x.val - ρ x.val = 0
    rw [hρEq ⟨x.val, U.containsBase x.property⟩, U.fixesBase, sub_self]
  obtain ⟨N, D, hNs, hD, hNP, _⟩ := gramExtension P e (horizontalGradients p) b hPe (by
    intro x hx
    let y : S := ⟨x, hPS hx⟩
    change (b y.val).IsSymm ∧ _
    have heq := hbB y
    rw [heq]
    refine ⟨projectorSymm U y, projectorIdem U y, ?_, ?_, (hG y hx).2⟩
    · simpa only [Matrix.toLin'_toMatrix', projectorRange] using (hG y hx).1
    · rw [Matrix.toLin'_toMatrix']
      exact U.projectorRank y)
  obtain ⟨Q, v, hq⟩ := relativeNormalApproximation P e (closedTube U r) U.neighborhood
    b w N D hPc hPa hPn he (compactClosedTube U hS hr hrU) U.openNeighborhood
    (hPS.trans U.containsBase) (by rintro _ ⟨z, _, rfl⟩; exact (U.addition z).property)
    hb_smooth hw_smooth
    (fun x hx => hb ⟨x, hx⟩ ▸ projectorSymm U (U.base ⟨x, hx⟩))
    hNs hD (fun x hx => ⟨hNP x hx, hW ⟨x, hPS hx⟩⟩) ε hε
  refine ⟨b, w, Q, v, ?_, ?_, hq⟩
  · intro x i j
    rw [hb x, LinearMap.toMatrix'_apply]
    rfl
  · intro x
    change x.val - ρ x.val = _
    rw [hρEq x]


open SmoothManifolds.EuclideanTubular.NormalFrames
open private gradient grad_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCotangent
open private evalDerivative evalDerivative_apply eval_hasFDerivAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

private theorem generatorGradientSpan {n m : ℕ} {L : Set (Point n)}
    (p : Fin m → Poly n) (hp : Ideal.span (range p) = vanishingIdeal L) (x : L) :
    Submodule.span ℝ (range (fun i => gradient x.val (p i))) =
      jacobianRows (vanishingIdeal L) x.val := by
  have hmem (i : Fin m) : p i ∈ vanishingIdeal L := by
    rw [← hp]
    exact Ideal.subset_span (mem_range_self i)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (mem_range_self (⟨p i, hmem i⟩ : vanishingIdeal L))
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    change gradient x.val q.val ∈ Submodule.span ℝ (range fun i => gradient x.val (p i))
    have hq : q.val ∈ Ideal.span (range p) := by rw [hp]; exact q.property
    refine Submodule.span_induction (fun a ha => ?_) ?_ (fun a b _ _ ha hb => ?_)
      (fun c a ha ha' => ?_) hq
    · obtain ⟨i, rfl⟩ := ha
      exact Submodule.subset_span (mem_range_self i)
    · exact (map_zero (gradient x.val)).symm ▸ Submodule.zero_mem _
    · exact (map_add (gradient x.val) a b).symm ▸ Submodule.add_mem _ ha hb
    · have hax : eval x.val a = 0 :=
        JointGeometry.RealAffine.mem_vanishingIdeal.mp (show a ∈ vanishingIdeal L from by rw [← hp]; exact ha) _ x.property
      rw [smul_eq_mul, grad_mul, hax, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ ha'

private def horizontalLift (n : ℕ) : Point n →ₗ[ℝ] Point (n + 1) where
  toFun v := Fin.snoc v 0
  map_add' a b := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c a := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem horizontalLift_injective (n : ℕ) : Function.Injective (horizontalLift n) := by
  intro a b h
  funext i
  simpa [horizontalLift] using congr_fun h i.castSucc

private theorem eval_horizontalRow {n k m : ℕ} (p : Fin m → Poly n) (J : Fin k ↪ Fin m)
    (x : Point (n + 1)) (a : Fin k) :
    (((horizontalGradients p J).map (eval x))ᵀ).col a =
      horizontalLift n (gradient (x ∘ Fin.castSucc) (p (J a))) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [horizontalGradients, horizontalLift, Matrix.col, Matrix.transpose, Matrix.map]
  · simp only [horizontalGradients, horizontalLift, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.col_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.snoc_castSucc, eval_rename]
    rfl

private theorem existsIndependentRows {n k m : ℕ} (v : Fin m → Point n)
    (hk : Module.finrank ℝ (Submodule.span ℝ (range v)) = k) :
    ∃ J : Fin k ↪ Fin m, LinearIndependent ℝ (fun i => v (J i)) := by
  obtain ⟨w, hw, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range v)
  let e := (finCongr hk).symm
  choose j hj using fun i => hw (e i)
  have hi' := hi.comp e e.injective
  have hj' : Function.Injective j := fun a b h => hi'.injective (by
    change w (e a) = w (e b)
    rw [← hj a, ← hj b, h])
  refine ⟨⟨j, hj'⟩, ?_⟩
  change LinearIndependent ℝ (fun i => v (j i))
  simp_rw [hj]
  exact hi'

private theorem gram_det_ne_zero_of_independent {n k : ℕ} (G : Matrix (Fin k) (Fin n) ℝ)
    (h : LinearIndependent ℝ Gᵀ.col) : (gram G).det ≠ 0 := by
  have hi : Function.Injective Gᵀ.mulVecLin := by
    have he : Gᵀ.mulVecLin = Fintype.linearCombination ℝ Gᵀ.col := by
      apply LinearMap.ext
      intro x
      funext i
      simp [vecMul, dotProduct, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
    rw [he]
    exact h.fintypeLinearCombination_injective
  have hker : LinearMap.ker (gram G).mulVecLin = ⊥ := by
    simpa only [gram, transpose_transpose, LinearMap.ker_eq_bot.mpr hi] using
      Matrix.ker_mulVecLin_transpose_mul_self Gᵀ
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker))
    |>.ne_zero

private theorem horizontalGradient_normal {d n : ℕ} {S : Set (Point (n + 1))}
    (M : Manifold d .euclidean S) (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (hT : euclideanChart (n + 1) ∈ T.smoothStructure.val) (hj : IsSmoothEmbedding M T Subtype.val)
    (x : S) (q : Poly n) (hq : ∀ᶠ y : S in 𝓝 x, eval (y.val ∘ Fin.castSucc) q = 0) :
    horizontalLift n (gradient (x.val ∘ Fin.castSucc) q) ∈ normalFiber M Subtype.val x := by
  let e := tangentChart M x
  have he := tangentChart_mem M x
  have hx := mem_tangentChart_source M x
  have hf := (hj.1 x).2 e he (euclideanChart (n + 1)) hT hx (mem_univ _)
  obtain ⟨U, F, V, hU, hF, hV, hxV, hVe, hVU, hFeq, hDeq⟩ :=
    coordinateDerivative_local_extension e Subtype.val x hx hf
  let A : Point (n + 1) →L[ℝ] Point n := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj i.castSucc
  have hA (y : Point (n + 1)) : A y = y ∘ Fin.castSucc := rfl
  have hgerm : (fun z => eval (A (F z)) q) =ᶠ[𝓝 (e x).val] (fun _ => (0 : ℝ)) := by
    obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp (inter_mem (hV.mem_nhds hxV) hq)
    have hWs : W ⊆ e.source := fun _ hz => hVe (hWsub hz).1
    have hOpen : IsOpen ((fun y : S => (e y).val) '' W) := by
      rw [← image_image Subtype.val e W]
      exact (show IsOpen (modelSet d .euclidean) from isOpen_univ).isOpenMap_subtype_val _ (e.isOpen_image_of_subset_source hW hWs)
    filter_upwards [hOpen.mem_nhds (mem_image_of_mem _ hxW)] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    change eval (A (F (e y).val)) q = 0
    have heq : F (e y).val = y.val := hFeq (hWsub hy).1
    rw [heq, hA]
    exact (hWsub hy).2
  have hder := (eval_hasFDerivAt q (A (F (e x).val))).comp (e x).val
    (A.hasFDerivAt.comp (e x).val
      ((hF.contDiffAt (hU.mem_nhds (hVU hxV))).differentiableAt (by simp)).hasFDerivAt)
  have hz : (evalDerivative (gradient (A (F (e x).val)) q)).comp
      (A.comp (fderiv ℝ F (e x).val)) = 0 :=
    ((hder.congr_of_eventuallyEq hgerm.symm).unique (hasFDerivAt_const (e x).val (c := (0 : ℝ))))
  intro w hw
  rw [ambientTangent_eq_chart M Subtype.val T hT hj.1 x e he hx] at hw
  change w ∈ LinearMap.range (SmoothManifolds.FiniteRegularityData.coordinateDerivative
    e Subtype.val x).toLinearMap at hw
  have heqD : SmoothManifolds.FiniteRegularityData.coordinateDerivative e Subtype.val x =
      fderiv ℝ F (e x).val := hDeq hxV
  rw [heqD] at hw
  obtain ⟨u, rfl⟩ := hw
  have hu := congrArg (fun f : Point d →L[ℝ] ℝ => f u) hz
  change evalDerivative (gradient (A (F (e x).val)) q) (A _) = 0 at hu
  have heqF : F (e x).val = x.val := hFeq hxV
  rw [heqF, hA, evalDerivative_apply] at hu
  simp only [hA, Function.comp_apply] at hu
  change ∑ i, gradient (x.val ∘ Fin.castSucc) q i *
    (fderiv ℝ F (e x).val u) i.castSucc = 0 at hu
  change dotProduct (Fin.snoc _ 0) (fderiv ℝ F (e x).val u) = 0
  rw [dotProduct, Fin.sum_univ_castSucc]
  simpa only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero] using hu



private def restrictHeight (n : ℕ) : Poly (n + 1) →+* Poly n :=
  eval₂Hom C (Fin.snoc X 0)

private theorem eval_restrictHeight {n : ℕ} (x : Point n) (q : Poly (n + 1)) :
    eval x (restrictHeight n q) = eval (Fin.snoc x 0) q := by
  change eval x (eval₂ C (Fin.snoc X 0) q) = _
  rw [eval_eval₂]
  have h : (eval x).comp C = RingHom.id ℝ := by ext r; simp
  rw [h, eval₂_id]
  have heq : (fun s => eval x (@Fin.snoc n (fun _ => Poly n) X 0 s)) = Fin.snoc x 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [heq]

private theorem restrictHeight_rename {n : ℕ} (q : Poly n) :
    restrictHeight n (rename Fin.castSucc q) = q := by
  change eval₂Hom C (Fin.snoc X 0) (rename Fin.castSucc q) = q
  rw [eval₂Hom_rename, Fin.snoc_comp_castSucc]
  exact eval₂_eta q

private theorem slice_eq_image {n : ℕ} (L : Set (Point n)) :
    heightSlice L = (fun x : Point n => Fin.snoc x 0) '' L := by
  ext x
  constructor
  · rintro ⟨hx, hτ⟩
    refine ⟨x ∘ Fin.castSucc, hx, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hτ.symm
    · simp
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa [Fin.snoc_comp_castSucc] using hy, by simp⟩

private theorem slice_algebraic {n : ℕ} {L : Set (Point n)} (hL : isAlgebraic L) :
    isAlgebraic (heightSlice L) := by
  obtain ⟨E, hE⟩ := hL
  refine ⟨insert (X (Fin.last n)) (rename Fin.castSucc '' E), ?_⟩
  ext x
  change (x ∘ Fin.castSucc ∈ L ∧ x (Fin.last n) = 0) ↔ _
  rw [hE]
  constructor
  · rintro ⟨hx, hτ⟩ q (rfl | ⟨u, hu, rfl⟩)
    · simpa using hτ
    · rw [eval_rename]
      exact hx u hu
  · intro h
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [← eval_rename]
      exact h _ (Or.inr ⟨q, hq, rfl⟩)
    · simpa using h _ (mem_insert _ _)

private theorem slice_nonsingular {n : ℕ} {L : Set (Point n)} (hL : isNonsingular L) :
    isNonsingular (heightSlice L) := by
  let P := heightSlice L
  let f := (Ideal.Quotient.mk (vanishingIdeal L)).comp (restrictHeight n)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨rename Fin.castSucc p, by simp [f, restrictHeight_rename]⟩
  have hk : vanishingIdeal P = RingHom.ker f := by
    ext q
    rw [RingHom.mem_ker, show f q = Ideal.Quotient.mk _ (restrictHeight n q) from rfl,
      Ideal.Quotient.eq_zero_iff_mem,
      JointGeometry.RealAffine.mem_vanishingIdeal, JointGeometry.RealAffine.mem_vanishingIdeal]
    dsimp only [P]
    rw [slice_eq_image]
    simp only [forall_mem_image, eval_restrictHeight]
  let E : coordRing P ≃+* coordRing L :=
    (Ideal.quotEquivOfEq hk).trans (f.quotientKerEquivOfSurjective hf)
  intro y
  let x : L := ⟨y.val ∘ Fin.castSucc, y.property.1⟩
  have hy : Fin.snoc x.val 0 = y.val := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using y.property.2.symm
    · simp [x]
  have hev (q : coordRing P) : evalPoint x (E q) = evalPoint y q := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change eval x.val (restrictHeight n p) = eval y.val p
    rw [eval_restrictHeight, hy]
  have hM : (pointIdeal (evalPoint y)).primeCompl.map E.toMonoidHom =
      (pointIdeal (evalPoint x)).primeCompl := by
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      change evalPoint x (E q) ≠ 0
      rw [hev]
      exact hq
    · intro hr
      refine ⟨E.symm r, ?_, E.apply_symm_apply r⟩
      change evalPoint y (E.symm r) ≠ 0
      rw [← hev, E.apply_symm_apply]
      exact hr
  have hlocal := IsLocalization.ringEquivOfRingEquiv
    (localRingAt (evalPoint y)) (localRingAt (evalPoint x)) E hM
  exact ((JointGeometry.RealAffine.localRingChange y x hlocal).2).mpr (hL x)

private theorem slice_equations {n : ℕ} (L : Set (Point n)) (hL : isAlgebraic L) :
    ∃ (l : ℕ) (e : Fin l → Poly (n + 1)),
      Ideal.span (range e) = vanishingIdeal (heightSlice L) ∧
      heightSlice L = zeroLocus (range e) := by
  let P := heightSlice L
  obtain ⟨l, e, he⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (vanishingIdeal P))
  change Ideal.span (range e) = _ at he
  let e' : Fin (l + 1) → Poly (n + 1) := @Fin.snoc l (fun _ => Poly (n + 1)) e (X (Fin.last n))
  have hx : X (Fin.last n) ∈ vanishingIdeal P :=
    JointGeometry.RealAffine.mem_vanishingIdeal.mpr (fun x hx => by simpa using hx.2)
  have he' : Ideal.span (range e') = vanishingIdeal P := by
    rw [Fin.range_snoc, Ideal.span_insert, he, sup_eq_right]
    exact ((vanishingIdeal P).span_singleton_le_iff_mem).mpr hx
  refine ⟨l + 1, e', he', ?_⟩
  rw [← JointGeometry.RealAffine.zariskiClosure_eq (slice_algebraic hL)]
  change zeroLocus (vanishingIdeal P : Set _) = zeroLocus (range e')
  rw [← he']
  apply Set.ext
  intro x
  change (∀ q ∈ Ideal.span (range e'), eval x q = 0) ↔ _
  exact ⟨fun h q hq => h q (Ideal.subset_span hq),
    fun h q hq => (Ideal.span_le.mpr h : Ideal.span (range e') ≤ RingHom.ker (eval x)) hq⟩


theorem collaredNormalApproximation : CollaredNormalApproximation := by
  classical
  intro d n m S M T U L p hS hT hEmb hdn hLc hLa hLn hdim hp hPS hCollar
  obtain ⟨l, e, he, hz⟩ := slice_equations L hLa
  have hPc : IsCompact (heightSlice L) := by
    rw [slice_eq_image]
    apply hLc.image
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Point n => (0 : ℝ)))
    · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun x : Point n => x j))
  apply tubeNormalApproximation M T U (heightSlice L) p e hS hT hEmb (by omega)
    hPc (slice_algebraic hLa) (slice_nonsingular hLn) hPS he hz
  intro x hx
  let y : L := ⟨x.val ∘ Fin.castSucc, hx.1⟩
  have hgen (i : Fin m) : p i ∈ vanishingIdeal L := by
    rw [← hp]
    exact Ideal.subset_span (mem_range_self i)
  have hNormal (i : Fin m) :
      horizontalLift n (gradient y.val (p i)) ∈ normalFiber M Subtype.val x := by
    apply horizontalGradient_normal M T hT hEmb
    filter_upwards [hCollar x hx] with z hz
    exact JointGeometry.RealAffine.mem_vanishingIdeal.mp (hgen i) _ hz
  have hcount : n + 1 - (d + 1) = n - d := by omega
  constructor
  · intro J
    rw [Matrix.range_toLin', Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [eval_horizontalRow]
    exact hNormal (J i)
  · have hRank : jacobianRank (vanishingIdeal L) y.val = n - d := by
      have hs := hLn y
      change (jacobianRank (vanishingIdeal L) y.val : WithBot ℕ∞) + localDimension (evalPoint y) = n at hs
      rw [hdim y, ← Nat.cast_add] at hs
      have heq : jacobianRank (vanishingIdeal L) y.val + d = n := by exact_mod_cast hs
      omega
    have hgrad : Module.finrank ℝ (Submodule.span ℝ (range fun i => gradient y.val (p i))) =
        n + 1 - (d + 1) := by
      rw [generatorGradientSpan p hp y, ← jacobianRank, hRank, hcount]
    obtain ⟨J, hJ⟩ := existsIndependentRows (fun i => gradient y.val (p i)) hgrad
    refine ⟨J, gram_det_ne_zero_of_independent _ ?_⟩
    rw [show (((horizontalGradients p J).map (eval x.val))ᵀ).col =
      (fun i => horizontalLift n (gradient y.val (p (J i)))) from funext (eval_horizontalRow p J x.val)]
    exact hJ.map' (horizontalLift n) (LinearMap.ker_eq_bot.mpr (horizontalLift_injective n))


private theorem baseFactor {d n : ℕ} {S : Set (Point n)} {M : Manifold d .euclidean S}
    {T : Manifold n .euclidean (Point n)} (U : UniformTube M T)
    (hT : euclideanChart n ∈ T.smoothStructure.val) (hEmb : IsSmoothEmbedding M T Subtype.val)
    (ρ : Point n → Point n) (hρ : ∀ x : U.neighborhood, ρ x.val = (U.base x).val)
    (x : U.neighborhood) :
    ∃ (F : Point n → Point d) (G : Point d → Point n),
      ContDiffAt ℝ ∞ F x.val ∧ ContDiffAt ℝ ∞ G (F x.val) ∧ ρ =ᶠ[𝓝 x.val] G ∘ F := by
  let e := (euclideanChart n).subtypeRestr (s := ⟨U.neighborhood, U.openNeighborhood⟩) ⟨x⟩
  let c := tangentChart M (U.base x)
  have he : e ∈ openSubsetAtlas T.smoothStructure.val U.neighborhood U.openNeighborhood :=
    ⟨⟨x⟩, euclideanChart n, hT, rfl⟩
  have hex : x ∈ e.source := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  have hc := tangentChart_mem M (U.base x)
  have hcx := mem_tangentChart_source M (U.base x)
  obtain ⟨V, hV, hxV, F, hF, hFeq⟩ := (U.smoothBase x).2 e he c hc hex hcx
  obtain ⟨W, hW, hxW, G, hG, hGeq⟩ := (hEmb.1 (U.base x)).2 c hc
    (euclideanChart n) hT hcx (mem_univ _)
  have hFval : F x.val = (c (U.base x)).val := hFeq.eq_of_nhds
  refine ⟨F, G, hF.contDiffAt (hV.mem_nhds hxV), hG.contDiffAt (hW.mem_nhds (hFval ▸ hxW)), ?_⟩
  have hsub : ∀ᶠ y : U.neighborhood in 𝓝 x, ρ y.val = G (F y.val) := by
    filter_upwards [hFeq, hGeq.comp_tendsto (U.smoothBase x).1] with y hy hgy
    change F y.val = (c (U.base y)).val at hy
    exact (hρ y).trans (hgy.symm.trans (congrArg G hy.symm))
  obtain ⟨A, hA, hsubA⟩ := (mem_nhds_subtype U.neighborhood x _).mp hsub
  filter_upwards [hA, U.openNeighborhood.mem_nhds x.property] with z hz hz'
  exact hsubA (a := ⟨z, hz'⟩) hz

private theorem productLocalDimension {d n m : ℕ} {S : Set (Point (n + 1))}
    (M : Manifold (d + 1) .euclidean S) (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (U : UniformTube M T) (L : Set (Point n)) (p : Fin m → Poly n)
    (hT : euclideanChart (n + 1) ∈ T.smoothStructure.val)
    (hEmb : IsSmoothEmbedding M T Subtype.val) (hdn : d < n)
    (hLa : isAlgebraic L) (hLn : isNonsingular L)
    (hp : Ideal.span (range p) = vanishingIdeal L) (hprod : IsProductAlong S L)
    (y : L) :
    localDimension (evalPoint y) = (d : WithBot ℕ∞) := by
  let x0 : Point (n + 1) := Fin.snoc y.val 0
  have hx0 : x0 ∈ S := (hprod y).self_of_nhds.mpr (by simp [Fin.snoc_comp_castSucc, y.property])
  let x : S := ⟨x0, hx0⟩
  obtain ⟨j, k, hd, c, hc⟩ := JointGeometry.RealAffine.regularGraphChart y hLa (hLn y)
  let coord := JointGeometry.Nash.coordinates n
  have hGraph : coord.symm y.val ∈ (fun t => c.split.symm (t, c.height t)) '' c.base := by
    rw [← c.eq_graph]
    exact ⟨by simp [coord, y.property], hc⟩
  obtain ⟨a, ha, hae⟩ := hGraph
  change c.split.symm (a, c.height a) = coord.symm y.val at hae
  let a0 : JointGeometry.Nash.Euclidean j × ℝ := (a, 0)
  let pack : Point n × ℝ →L[ℝ] Point (n + 1) :=
    ContinuousLinearMap.pi (Fin.snoc
      (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Point n) ℝ))
      (ContinuousLinearMap.snd ℝ (Point n) ℝ))
  have hpck (z : Point n × ℝ) : pack z = Fin.snoc z.1 z.2 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pack]
  let G := fun t : JointGeometry.Nash.Euclidean j =>
    coord (c.split.symm (t, c.height t))
  let γ := fun z : JointGeometry.Nash.Euclidean j × ℝ => pack (G z.1, z.2)
  have hGa : G a = y.val := by
    change coord (c.split.symm (a, c.height a)) = y.val
    rw [hae, ContinuousLinearEquiv.apply_symm_apply]
  have hγ0 : γ a0 = x0 := by
    change pack (G a, 0) = x0
    rw [hpck, hGa]
  have hγ : DifferentiableAt ℝ γ a0 := by
    have hG : DifferentiableAt ℝ G a :=
      coord.differentiableAt.comp a (c.split.symm.differentiableAt.comp a
        (differentiableAt_id.prodMk (c.analytic_height a ha).differentiableAt))
    have hGa0 : DifferentiableAt ℝ G a0.1 := hG
    exact pack.differentiableAt.comp a0
      ((hGa0.comp a0 differentiableAt_fst).prodMk differentiableAt_snd)
  have hγt : Tendsto γ (𝓝 a0) (𝓝 x0) := hγ.continuousAt.tendsto.trans_eq (congrArg nhds hγ0)
  have hγS : ∀ᶠ z in 𝓝 a0, γ z ∈ S := by
    have hcl := hγt.eventually (hprod y)
    filter_upwards [hcl, continuous_fst.continuousAt.preimage_mem_nhds (c.isOpen_base.mem_nhds ha)]
      with z hz hzbase
    apply hz.mpr
    change pack (G z.1, z.2) ∘ Fin.castSucc ∈ L
    rw [hpck, Fin.snoc_comp_castSucc]
    exact (show c.split.symm (z.1, c.height z.1) ∈ (coord ⁻¹' L) ∩ c.ambient from
      c.eq_graph.symm ▸ ⟨z.1, hzbase, rfl⟩).1
  obtain ⟨ρ, _, hρ⟩ := ambientBaseExtension M T hT hEmb.1 U
  obtain ⟨F, H, hF, hH, hρfact⟩ := baseFactor U hT hEmb ρ hρ
    ⟨x0, U.containsBase hx0⟩
  have hgerm : γ =ᶠ[𝓝 a0] H ∘ F ∘ γ := by
    filter_upwards [hγS, hρfact.comp_tendsto hγt] with z hz hze
    have hρfix : ρ (γ z) = γ z :=
      (hρ ⟨γ z, U.containsBase hz⟩).trans
        (congrArg Subtype.val (U.fixesBase ⟨γ z, hz⟩))
    exact hρfix.symm.trans hze
  let horizontal : Point (n + 1) →L[ℝ] Point n :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
  let project : Point (n + 1) →L[ℝ] (JointGeometry.Nash.Euclidean j × ℝ) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (c.split.toContinuousLinearMap.comp
      (coord.symm.toContinuousLinearMap.comp horizontal))).prod
      (ContinuousLinearMap.proj (Fin.last n))
  have hproγ (z : JointGeometry.Nash.Euclidean j × ℝ) : project (γ z) = z := by
    have h₁ : horizontal (γ z) = G z.1 := by
      funext i
      change pack (G z.1, z.2) i.castSucc = _
      rw [hpck, Fin.snoc_castSucc]
    have h₂ : γ z (Fin.last n) = z.2 := by
      change pack (G z.1, z.2) (Fin.last n) = _
      rw [hpck, Fin.snoc_last]
    change ((c.split (coord.symm (horizontal (γ z)))).1,
      γ z (Fin.last n)) = z
    rw [h₁, h₂]
    simp [G]
  have hFinj : Function.Injective (fderiv ℝ (F ∘ γ) a0) := by
    have hF' : DifferentiableAt ℝ F (γ a0) := by
      rw [hγ0]
      exact hF.differentiableAt (by simp)
    have hH' : DifferentiableAt ℝ H ((F ∘ γ) a0) := by
      change DifferentiableAt ℝ H (F (γ a0))
      rw [hγ0]
      exact hH.differentiableAt (by simp)
    have hder := (project.hasFDerivAt.comp ((F ∘ γ) a0) hH'.hasFDerivAt).comp a0
      ((hF'.comp a0 hγ).hasFDerivAt)
    have hge : (fun z => project (H (F (γ z)))) =ᶠ[𝓝 a0] id := by
      filter_upwards [hgerm] with z hz
      change project (H (F (γ z))) = z
      rw [← show γ z = H (F (γ z)) from hz, hproγ]
    have hid := (hder.congr_of_eventuallyEq hge.symm).unique (hasFDerivAt_id a0)
    intro u v huv
    let E := JointGeometry.Nash.Euclidean j × ℝ
    have hu := congrArg (fun f : E →L[ℝ] E => f u) hid
    have hv := congrArg (fun f : E →L[ℝ] E => f v) hid
    exact hu.symm.trans ((congrArg (project ∘ fderiv ℝ H ((F ∘ γ) a0)) huv).trans hv)
  have hjle : j ≤ d := by
    have hh := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ (F ∘ γ) a0).toLinearMap) hFinj
    rw [Module.finrank_prod, ((JointGeometry.Nash.coordinates j).toLinearEquiv.finrank_eq),
      Module.finrank_fin_fun, Module.finrank_self, Module.finrank_fin_fun] at hh
    omega
  have hspan : (jacobianRows (vanishingIdeal L) y.val).map (horizontalLift n) ≤
      normalFiber M Subtype.val x := by
    rw [← generatorGradientSpan p hp y, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hi : p i ∈ vanishingIdeal L := by rw [← hp]; exact Ideal.subset_span (mem_range_self i)
    have hxy : x.val ∘ Fin.castSucc = y.val := Fin.snoc_comp_castSucc
    rw [← hxy]
    apply horizontalGradient_normal M T hT hEmb x (p i)
    have hcont : Tendsto (Subtype.val : S → Point (n + 1)) (𝓝 x) (𝓝 x0) :=
      continuous_subtype_val.continuousAt
    have hsub := hcont.eventually (hprod y)
    filter_upwards [hsub] with z hz
    exact JointGeometry.RealAffine.mem_vanishingIdeal.mp hi _ (hz.mp z.property)
  have hRankLe := Submodule.finrank_mono hspan
  rw [← (Submodule.equivMapOfInjective _ (horizontalLift_injective n) _).finrank_eq,
    ← jacobianRank, ← projectorRange U x, U.projectorRank] at hRankLe
  have hRank := hLn y
  change (jacobianRank (vanishingIdeal L) y.val : WithBot ℕ∞) + localDimension (evalPoint y) = n at hRank
  rw [hd, ← Nat.cast_add] at hRank
  have hadd : jacobianRank (vanishingIdeal L) y.val + j = n := by exact_mod_cast hRank
  have hj : j = d := by omega
  rwa [hj] at hd

theorem productCollarNormalApproximation : ProductCollarNormalApproximation := by
  intro d n m S M T U L p hS hT hEmb hdn hLc hLa hLn hp hprod
  have hPS : heightSlice L ⊆ S := by
    rw [slice_eq_image]
    rintro _ ⟨y, hy, rfl⟩
    exact (hprod ⟨y, hy⟩).self_of_nhds.mpr (by simpa [Fin.snoc_comp_castSucc] using hy)
  refine collaredNormalApproximation M T U L p hS hT hEmb hdn hLc hLa hLn
    (productLocalDimension M T U L p hT hEmb hdn hLa hLn hp hprod) hp hPS ?_
  intro x hx
  let y : L := ⟨x.val ∘ Fin.castSucc, hx.1⟩
  have hxy : Fin.snoc y.val 0 = x.val := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hx.2.symm
    · simp [y]
  have hprod' : ∀ᶠ z : Point (n + 1) in 𝓝 x.val,
      (z ∈ S ↔ z ∘ Fin.castSucc ∈ L) := hxy ▸ hprod y
  have hc : Tendsto (Subtype.val : S → Point (n + 1)) (𝓝 x) (𝓝 x.val) :=
    continuous_subtype_val.continuousAt
  filter_upwards [hc.eventually hprod']
    with z hz
  exact hz.mp z.property


open Specs.Geo06.CollarDouble (Double SignedCollar)
open SmoothManifolds.CollarData (SmoothCollar)
open JointGeometry.Smooth (boundary)

/-- A signed collar with a fixed horizontal embedding supplies the local
cylinder equality in the ambient image. The open subset of the seam selects
the preserved boundary components. -/
theorem isProductAlong_of_signedCollar {d n : ℕ} {W : Type*} [TopologicalSpace W]
    {M : Manifold (d + 1) .halfSpace W} {c : SmoothCollar M}
    (j : SignedCollar c) (F : Double M → Point (n + 1)) (hF : Topology.IsEmbedding F)
    (H : boundary M → Point n) (B : Set (boundary M)) (hB : IsOpen B)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hprod : ∀ b ∈ B, ∀ t : Ioo (-1 : ℝ) 1, |t.val| < ε →
      F (j.toHomeomorph (b, t)).val = Fin.snoc (H b) t.val) :
    IsProductAlong (range F) (H '' B) := by
  intro x
  let t0 : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨b, hb, hbEq⟩ := x.property
  let A : Set (boundary M × Ioo (-1 : ℝ) 1) := B ×ˢ {t | |t.val| < ε}
  have hA : IsOpen A := hB.prod (isOpen_lt continuous_subtype_val.abs continuous_const)
  have hC : IsOpen (Subtype.val '' j.toHomeomorph '' A) :=
    j.isOpen_image.isOpenMap_subtype_val _ (j.toHomeomorph.isOpenMap A hA)
  obtain ⟨O, hO, hOeq⟩ := hF.isInducing.isOpen_iff.mp hC
  have hxO : Fin.snoc x.val 0 ∈ O := by
    have hmem : (j.toHomeomorph (b, t0)).val ∈ Subtype.val '' j.toHomeomorph '' A :=
      ⟨_, ⟨(b, t0), ⟨hb, by simpa [t0] using hε⟩, rfl⟩, rfl⟩
    rw [← hOeq] at hmem
    have he := hprod b hb t0 (by simpa [t0] using hε)
    rw [hbEq] at he
    exact he ▸ hmem
  have hHt : IsOpen {z : Point (n + 1) | |z (Fin.last n)| < ε} :=
    isOpen_lt (continuous_apply (Fin.last n)).abs continuous_const
  filter_upwards [hO.mem_nhds hxO, hHt.mem_nhds (by simpa using hε)] with z hzO hzH
  constructor
  · rintro ⟨w, rfl⟩
    have hw : w ∈ Subtype.val '' j.toHomeomorph '' A := hOeq ▸ hzO
    obtain ⟨_, ⟨⟨a, t⟩, ha, rfl⟩, rfl⟩ := hw
    rw [hprod a ha.1 t ha.2, Fin.snoc_comp_castSucc]
    exact mem_image_of_mem H ha.1
  · rintro ⟨a, ha, he⟩
    have hz : |z (Fin.last n)| < ε := hzH
    let t : Ioo (-1 : ℝ) 1 := ⟨z (Fin.last n), by linarith [(abs_lt.mp hz).1],
      by linarith [(abs_lt.mp hz).2]⟩
    refine ⟨(j.toHomeomorph (a, t)).val, ?_⟩
    rw [hprod a ha t hz, he]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [t]



/-- Appending zero coordinates preserves the hypotheses on the landmark. -/
theorem padding_preserves_algebraicLocus {n : ℕ} (r : ℕ) (L : Set (Point n))
    (hLc : IsCompact L) (hLa : isAlgebraic L) (hLn : isNonsingular L) :
    let P := (fun x : Point n => Fin.append x (0 : Point r)) '' L
    IsCompact P ∧ isAlgebraic P ∧ isNonsingular P := by
  induction r with
  | zero =>
      change IsCompact ((fun x : Point n => Fin.append x (0 : Point 0)) '' L) ∧ _
      have heq : (fun x : Point n => Fin.append x (0 : Point 0)) = id := by
        funext x
        simpa using Fin.append_right_nil x (0 : Point 0) rfl
      simp only [heq, image_id]
      exact ⟨hLc, hLa, hLn⟩
  | succ r ih =>
      have hpad (x : Point n) : Fin.append x (0 : Point (r + 1)) =
          Fin.snoc (Fin.append x (0 : Point r)) 0 := by
        rw [← Fin.append_snoc]
        congr 1
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      let P := (fun x : Point n => Fin.append x (0 : Point r)) '' L
      have heq : (fun x : Point n => Fin.append x (0 : Point (r + 1))) '' L =
          heightSlice P := by
        rw [slice_eq_image]
        exact (image_image (fun x : Point (n + r) => Fin.snoc x 0)
          (fun x : Point n => Fin.append x (0 : Point r)) L).trans
            (congrArg (fun f : Point n → Point (n + r + 1) => f '' L) (funext hpad).symm) |>.symm
      dsimp only
      rw [heq]
      refine ⟨?_, slice_algebraic ih.2.1, slice_nonsingular ih.2.2⟩
      rw [slice_eq_image]
      apply ih.1.image
      apply continuous_pi
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Point (n + r) => (0 : ℝ)))
      · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun x : Point (n + r) => x j))


end
end JointGeometry.NormalData
