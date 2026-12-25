import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransverseSlice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AlgebraicBranch
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SeparatingHeight
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace JointGeometry.TransverseSlice

open Set Filter MvPolynomial
open scoped ContDiff Topology
open Specs.JointGeometry.TransverseSlice
open Specs.JointGeometry.AlgebraicBranch (Ambient NormalQuotients pairPoint basePoint locus)
open Specs.JointGeometry.NormalData (heightSlice)
open Specs.JointGeometry.RealAffine
open JointGeometry.Nash (Euclidean coordinates polynomialMap)
open private pair_base smooth_eval scalar_opNorm_le fderiv_pair_surjective
  regular_of_submersion from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AlgebraicBranch
open private polynomialMap_hasFDerivAt polynomialDerivative_surjective polynomialMap_eq_zero
  eq_zero_near_of_local_generators from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

noncomputable section

private abbrev snoc {n : ℕ} (b : Point n) (t : ℝ) : Point (n + 1) := Fin.snoc b t

private def initial {n : ℕ} : Point (n + 1) →L[ℝ] Point n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

private def stack {n : ℕ} : (Point n × ℝ) →L[ℝ] Point (n + 1) :=
  ContinuousLinearMap.pi fun i =>
    Fin.lastCases (ContinuousLinearMap.snd ℝ (Point n) ℝ)
      (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Point n) ℝ)) i

private theorem stack_apply {n : ℕ} (x : Point n) (t : ℝ) :
    stack (x, t) = snoc x t := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [stack]
  · simp [stack]

private theorem hasDerivAt_snoc {n : ℕ} (b : Point n) (t : ℝ) :
    HasDerivAt (snoc b) (Pi.single (Fin.last n) 1) t := by
  have h := (stack (n := n)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right b t)
  have h' := h.hasDerivAt
  convert h' using 1
  · funext s
    exact (stack_apply b s).symm
  · change _ = stack (0, 1)
    rw [stack_apply]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.castSucc_ne_last]

private theorem gap_off_collar {n : ℕ} {S : Set (Point (n + 1))} {a : ℝ}
    (hS : IsCompact S) (ha : 0 < a)
    (ho : IsOpen {x : S | Fin.init x.val ∈ boundaryBase S ∧ |height x.val| < a}) :
    ∃ β > (0 : ℝ), ∀ x ∈ S, x ∉ collarBlock S a → β ≤ |height x| := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let K : Set S := {x | Fin.init x.val ∈ boundaryBase S ∧ |height x.val| < a}ᶜ
  have hk : IsCompact K := ho.isClosed_compl.isCompact
  have hn (x : S) (hx : x ∈ K) : 0 < |height x.val| := by
    apply abs_pos.mpr
    intro h
    apply hx
    refine ⟨?_, by simpa [h]⟩
    change snoc (Fin.init x.val) 0 ∈ S
    convert x.property using 1
    exact h ▸ Fin.snoc_init_self x.val
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hne
      ((height.continuous.comp continuous_subtype_val).abs.continuousOn)
    refine ⟨_, hn x hx, fun y hy hya => hmin (show (⟨y, hy⟩ : S) ∈ K from ?_)⟩
    intro hz
    exact hya ⟨hz.1, (abs_lt.mp hz.2).1.le, (abs_lt.mp hz.2).2.le⟩
  · refine ⟨1, zero_lt_one, fun y hy hya => False.elim (hne ⟨⟨y, hy⟩, ?_⟩)⟩
    intro hz
    exact hya ⟨hz.1, (abs_lt.mp hz.2).1.le, (abs_lt.mp hz.2).2.le⟩

private theorem collar_roots {n : ℕ} {S : Set (Point (n + 1))}
    {a ε : ℝ} {f : Point (n + 1) → ℝ}
    (ha : 0 < a) (hεa : ε ≤ a) (hε1 : ε ≤ 1)
    (hc : collarBlock S a ⊆ S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (he : PullbackClose S ε f) :
    ∃ ρ : boundaryBase S → ℝ,
      (∀ b, ρ b ∈ Ioo (-a) a) ∧
      (∀ b t, t ∈ Icc (-a) a → (f (snoc b.val t) = 0 ↔ t = ρ b)) ∧
      (∀ b, 0 < deriv (fun t => f (snoc b.val t)) (ρ b)) := by
  have hs (b : boundaryBase S) (t : ℝ) (ht : t ∈ Icc (-a) a) :
      snoc b.val t ∈ S :=
    hc (by simpa [collarBlock] using And.intro b.property ht)
  have hpos (b : boundaryBase S) (t : ℝ) (ht : t ∈ Icc (-a) a) :
      0 < deriv (fun t => f (snoc b.val t)) t := by
    let v : Point (n + 1) := Pi.single (Fin.last n) 1
    have hv : ‖v‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      by_cases hi : i = Fin.last n
      · simp [v, hi]
      · simp [v, Pi.single_eq_of_ne hi]
    have hD := ((hf _ (hs b t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_snoc b.val t)
    change 0 < deriv (f ∘ snoc b.val) t
    rw [hD.deriv]
    have hle := (fderiv ℝ f (snoc b.val t) - height).le_opNorm v
    have hv' : height v = 1 := by simp [height, v]
    change ‖fderiv ℝ f (snoc b.val t) v - height v‖ ≤ _ at hle
    rw [hv', Real.norm_eq_abs] at hle
    have hn := (he _ (hs b t ht)).2
    have hlt := hle.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt
      (hn.trans_le hε1))
    linarith [(abs_lt.mp hlt).1]
  have hex (b : boundaryBase S) : ∃ t ∈ Ioo (-a) a,
      (∀ s ∈ Icc (-a) a, f (snoc b.val s) = 0 ↔ s = t) := by
    let F := fun t => f (snoc b.val t)
    have hab : -a ≤ a := by linarith
    have hleft : F (-a) < 0 := by
      have h := (he _ (hs b (-a) ⟨le_rfl, hab⟩)).1
      change |F (-a) - (snoc b.val (-a)) (Fin.last n)| < ε at h
      simp only [snoc, Fin.snoc_last] at h
      linarith [(abs_lt.mp h).2]
    have hright : 0 < F a := by
      have h := (he _ (hs b a ⟨hab, le_rfl⟩)).1
      change |F a - (snoc b.val a) (Fin.last n)| < ε at h
      simp only [snoc, Fin.snoc_last] at h
      linarith [(abs_lt.mp h).1]
    have hfc : ContinuousOn F (Icc (-a) a) := fun t ht =>
      ((hf _ (hs b t ht)).continuousAt.comp (hasDerivAt_snoc b.val t).continuousAt).continuousWithinAt
    have hm : StrictMonoOn F (Icc (-a) a) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc
        (fun t ht => hpos b t (interior_subset ht))
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab hfc
      (show (0 : ℝ) ∈ Icc (F (-a)) (F a) from ⟨hleft.le, hright.le⟩)
    refine ⟨t, ⟨ht.1.lt_of_ne (fun e => hleft.ne (e ▸ hz)),
      ht.2.lt_of_ne (fun e => hright.ne' (e ▸ hz))⟩, ?_⟩
    intro s hs
    rw [← hz]
    exact ⟨hm.injOn hs ht, congrArg F⟩
  choose ρ hρ hzero using hex
  exact ⟨ρ, hρ, hzero, fun b => hpos b _ (Ioo_subset_Icc_self (hρ b))⟩


/-- A polynomial cuts a regular algebraic locus in codimension one when its
derivative on a local smooth curve in the locus is nonzero. -/
private theorem transverse_regular {N d : ℕ} {Z Y : Set (Point N)}
    (hZ : isAlgebraic Z) (q : Poly N) (hY : Y = Z ∩ zeroLocus {q}) (y : Y)
    (hreg : isNonsingularAt (⟨y.val, (show y.val ∈ Z ∩ zeroLocus {q} from hY ▸ (show y.val ∈ Y from y.property)).1⟩ : Z))
    (hdim : localDimension (evalPoint (⟨y.val, (show y.val ∈ Z ∩ zeroLocus {q} from hY ▸ (show y.val ∈ Y from y.property)).1⟩ : Z)) =
      ((d + 1 : ℕ) : WithBot ℕ∞))
    (φ : ℝ → Point N) (t : ℝ) (hφ : φ t = y.val)
    (hφd : DifferentiableAt ℝ φ t) (hφZ : ∀ᶠ s in 𝓝 t, φ s ∈ Z)
    (htrans : deriv (fun s => eval (φ s) q) t ≠ 0) :
    localDimension (evalPoint y) = (d : WithBot ℕ∞) ∧ isNonsingularAt y := by
  let z : Z := ⟨y.val, (show y.val ∈ Z ∩ zeroLocus {q} from hY ▸ (show y.val ∈ Y from y.property)).1⟩
  let k := jacobianRank (vanishingIdeal Z) z.val
  have hkn : k + (d + 1) = N := by
    have hh : (k : WithBot ℕ∞) + localDimension (evalPoint z) = (N : WithBot ℕ∞) := hreg
    rw [show localDimension (evalPoint z) = ((d + 1 : ℕ) : WithBot ℕ∞) from hdim] at hh
    exact_mod_cast hh
  have hregular := (JointGeometry.AffineCotangent.regularRealLocusCriterion z).mpr hreg
  obtain ⟨f, hf, hli⟩ := JointGeometry.AffineCotangent.independentLocalEquations
    (vanishingIdeal Z) z.val (JointGeometry.RealAffine.subset_zariskiClosure z.property) hregular
  let p : Fin k → Poly N := fun i => (f i).val
  obtain ⟨V, hVo, hzV, hV⟩ := eq_zero_near_of_local_generators hZ z f hf
  let c := coordinates N
  let x := c.symm y.val
  let φ' := c.symm ∘ φ
  let H := polynomialMap p
  let Q := fun z : Euclidean N => eval (c z) q
  have hφx : φ' t = x := congrArg c.symm hφ
  have hφ'd : DifferentiableAt ℝ φ' t := c.symm.differentiableAt.comp t hφd
  have hHd : DifferentiableAt ℝ H x := (polynomialMap_hasFDerivAt p x).differentiableAt
  have hQd : DifferentiableAt ℝ Q x :=
    ((smooth_eval q).differentiable (by simp) _).comp x c.differentiableAt
  have hHrank : Function.Surjective (fderiv ℝ H x) := by
    rw [(polynomialMap_hasFDerivAt p x).fderiv]
    apply polynomialDerivative_surjective
    rw [show coordinates N x = z.val from c.apply_symm_apply y.val]
    exact hli
  have hH0 : H ∘ φ' =ᶠ[𝓝 t] fun _ => 0 := by
    have hn : ∀ᶠ s in 𝓝 t, φ' s ∈ V := hφ'd.continuousAt
      (hVo.mem_nhds (hφx.symm ▸ hzV))
    filter_upwards [hn, hφZ] with s hs hsz
    exact (hV _ hs).mp (by simpa [φ', c] using hsz)
  have hQrank : Function.Surjective (fderiv ℝ (Q ∘ φ') t) := by
    have he : Q ∘ φ' = fun s => eval (φ s) q := by
      funext s
      simp [Q, φ']
    rw [he]
    intro a
    refine ⟨a / deriv (fun s => eval (φ s) q) t, ?_⟩
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
    exact div_mul_cancel₀ _ htrans
  have hpair := fderiv_pair_surjective (hφx.symm ▸ hHd) (hφx.symm ▸ hQd)
    hφ'd (hφx.symm ▸ hHrank) hH0 hQrank
  rw [hφx] at hpair
  let p' : Fin (k + 1) → Poly N := Fin.snoc (α := fun _ => Poly N) p q
  let C : (Euclidean k × ℝ) →L[ℝ] Euclidean (k + 1) :=
    (coordinates (k + 1)).symm.toContinuousLinearMap.comp
      (stack.comp ((coordinates k).toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)))
  have hC (v : Euclidean k) (t : ℝ) :
      coordinates (k + 1) (C (v, t)) = snoc (coordinates k v) t := by
    simp [C, stack_apply]
  have hCs : Function.Surjective C := by
    intro v
    let a := coordinates (k + 1) v
    refine ⟨((coordinates k).symm (Fin.init a), a (Fin.last k)), ?_⟩
    apply (coordinates (k + 1)).injective
    rw [hC, ContinuousLinearEquiv.apply_symm_apply]
    exact Fin.snoc_init_self a
  have hp' : polynomialMap p' = C ∘ (fun u => (H u, Q u)) := by
    funext u
    apply (coordinates (k+1)).injective
    rw [Function.comp_apply, hC]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [p', JointGeometry.Nash.polynomialMap, Q, c]
    · simp [p', JointGeometry.Nash.polynomialMap, H]
  have hpRank : Function.Surjective (fderiv ℝ (polynomialMap p') x) := by
    rw [hp', fderiv_comp x C.differentiableAt (hHd.prodMk hQd), C.fderiv]
    exact hCs.comp hpair
  have hpvan : ∀ i, p' i ∈ vanishingIdeal Y := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [p', Fin.snoc_last]
      apply JointGeometry.RealAffine.mem_vanishingIdeal.mpr
      intro u hu
      rw [hY] at hu
      exact hu.2 q (mem_singleton q)
    · simp only [p', Fin.snoc_castSucc]
      apply JointGeometry.RealAffine.mem_vanishingIdeal.mpr
      intro u hu
      rw [hY] at hu
      exact JointGeometry.RealAffine.mem_vanishingIdeal.mp (f j).property u hu.1
  have hlocal : ∀ᶠ u in 𝓝 x, c u ∈ Y ↔ polynomialMap p' u = 0 := by
    filter_upwards [hVo.mem_nhds hzV] with u hu
    have hVu : c u ∈ Z ↔ polynomialMap p u = 0 := hV u hu
    rw [hY, mem_inter_iff, hVu, polynomialMap_eq_zero, polynomialMap_eq_zero]
    constructor
    · rintro ⟨ha, hb⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [p'] using hb q (mem_singleton q)
      · simpa [p'] using ha j
    · intro h
      exact ⟨fun j => by simpa [p'] using h j.castSucc,
        fun r hr => by simpa [p', mem_singleton_iff.mp hr] using h (Fin.last k)⟩
  have hYa : isAlgebraic Y := by
    obtain ⟨E, hE⟩ := hZ
    refine ⟨E ∪ {q}, ?_⟩
    rw [hY, hE]
    ext u
    exact ⟨fun h r hr => hr.elim (h.1 r) (h.2 r),
      fun h => ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩⟩
  have h := regular_of_submersion y p' hYa hpvan hlocal hpRank
  simpa only [show N - (k + 1) = d by omega] using h


private def baseLinear (n : ℕ) : Ambient n →L[ℝ] Point n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd (n*n) i)

private theorem pullback_close {n : ℕ} {S : Set (Point (n + 1))}
    (hS : IsCompact S) {α : ℝ} (hα : 0 < α)
    (w : Point (n + 1) → Point (n + 1))
    (hw : ∀ x ∈ S, DifferentiableAt ℝ w x ∧ ‖w x‖ < α / 2 ∧ ‖fderiv ℝ w x‖ < α / 2)
    (g : Point (n + 1) → Ambient (n + 1))
    (hbg : ∀ x, basePoint (g x) = x + w x)
    (hg : ∀ x ∈ S, ContDiffAt ℝ ∞ g x) :
    ∃ δ > (0 : ℝ), ∀ u : Ambient (n + 1) → ℝ,
      Differentiable ℝ u →
      Specs.JointGeometry.RelativeApprox.C1Close (g '' S) δ u (height.comp (baseLinear _)) →
      PullbackClose S α (u ∘ g) := by
  let N := n + 1 + (n + 1) * (n + 1)
  let H := height.comp (baseLinear (n + 1))
  have hgc : ContinuousOn (fun x => ‖fderiv ℝ g x‖) S :=
    fun x hx => ((hg x hx).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hS.bddAbove_image hgc
  let B' := max B 0 + 1
  have hBp : 0 < B' := by dsimp [B']; positivity
  have hBg (x) (hx : x ∈ S) : ‖fderiv ℝ g x‖ ≤ B' :=
    (hB (mem_image_of_mem _ hx)).trans (by dsimp [B']; linarith [le_max_left B 0])
  let D : ℝ := (N : ℝ) + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let δ := α / 2 / (D * B')
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : D * B' * δ = α / 2 := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ (mul_pos (by linarith) hBp).ne']
  have hδle : δ ≤ α / 2 := by
    have hb : 1 ≤ B' := by dsimp [B']; linarith [le_max_right B (0 : ℝ)]
    have hd : 1 ≤ D * B' := one_le_mul_of_one_le_of_one_le hD hb
    nlinarith
  refine ⟨δ, hδ, fun u hu hclose x hx => ?_⟩
  obtain ⟨hwd, hwv, hwD⟩ := hw x hx
  obtain ⟨hv, hj⟩ := hclose (g x) (mem_image_of_mem g hx)
  have he : H ∘ g = fun x => height x + height (w x) := by
    funext x
    change height (basePoint (g x)) = _
    rw [hbg, map_add]
  have hnorm : ‖height (n := n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
      intro z
      simpa [height] using norm_le_pi_norm z (Fin.last n))
  have hval : |height (w x)| < α / 2 :=
    (norm_le_pi_norm (w x) (Fin.last n)).trans_lt hwv
  have hd₁ : ‖fderiv ℝ u (g x) - H‖ ≤ (N : ℝ) * δ := by
    apply scalar_opNorm_le δ hδ.le
    intro j
    simpa [H, Real.norm_eq_abs, H.fderiv] using (hj j).le
  have hd₂ : fderiv ℝ (H ∘ g) x = height + height.comp (fderiv ℝ w x) := by
    rw [he]
    exact (height.hasFDerivAt.add (height.hasFDerivAt.comp x hwd.hasFDerivAt)).fderiv
  constructor
  · have hv' : |u (g x) - H (g x)| < δ := hv
    have hx' : H (g x) = height x + height (w x) := congrFun he x
    simp only [Function.comp_apply]
    calc
      |u (g x) - height x| = |(u (g x) - H (g x)) + height (w x)| := by
        rw [hx']; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < α := by linarith
  · have hgD := (hg x hx).differentiableAt (by simp)
    have hd₃ : (fderiv ℝ u (g x) - H).comp (fderiv ℝ g x) =
        fderiv ℝ (u ∘ g) x - fderiv ℝ (H ∘ g) x := by
      rw [fderiv_comp x (hu _) hgD, fderiv_comp x H.differentiableAt hgD, H.fderiv]
      ext z
      rfl
    have hnorm₁ : ‖(fderiv ℝ u (g x) - H).comp (fderiv ℝ g x)‖ ≤ α / 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc
        _ ≤ ((N : ℝ) * δ) * B' := mul_le_mul hd₁ (hBg x hx) (norm_nonneg _) (by positivity)
        _ ≤ D * δ * B' := by gcongr; dsimp [D]; linarith
        _ = α / 2 := by rw [mul_right_comm, hδeq]
    have hnorm₂ : ‖height.comp (fderiv ℝ w x)‖ < α / 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
      simpa using (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_lt (by simpa using hwD)
    calc
      ‖fderiv ℝ (u ∘ g) x - height‖ =
          ‖(fderiv ℝ u (g x) - H).comp (fderiv ℝ g x) + height.comp (fderiv ℝ w x)‖ := by
        rw [hd₃, hd₂]
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
      _ < α := by linarith

private theorem root_smooth {n : ℕ} {f : Point (n + 1) → ℝ}
    {S : Set (Point (n + 1))} {a : ℝ} (ρ : boundaryBase S → ℝ)
    (hc : Continuous ρ) (hρ : ∀ b, ρ b ∈ Ioo (-a) a)
    (hz : ∀ b t, t ∈ Icc (-a) a → (f (snoc b.val t) = 0 ↔ t = ρ b))
    (ht : ∀ b, 0 < deriv (fun t => f (snoc b.val t)) (ρ b))
    (hf : ∀ b, ContDiffAt ℝ ∞ f (snoc b.val (ρ b))) (b : boundaryBase S) :
    ∃ r : Point n → ℝ, ContDiffAt ℝ ∞ r b.val ∧ ∀ᶠ b' in 𝓝 b, r b'.val = ρ b' := by
  let z := (b.val, ρ b)
  let G := f ∘ (stack (n := n))
  have hG : ContDiffAt ℝ ∞ G z := by
    apply ContDiffAt.comp _ _ (stack.contDiff.contDiffAt)
    simpa [z, stack_apply] using hf b
  let L := fderiv ℝ G z
  have hpartial : L (0, 1) = deriv (fun t => f (snoc b.val t)) (ρ b) := by
    have h := ((hG.differentiableAt (by simp)).hasFDerivAt.comp (ρ b)
      (hasFDerivAt_prodMk_right b.val (ρ b))).hasDerivAt
    have he : (G ∘ fun t => (b.val, t)) = fun t => f (snoc b.val t) := by
      funext t
      simp [G, stack_apply]
    rw [he] at h
    exact h.deriv.symm
  let K := L.comp (ContinuousLinearMap.inr ℝ (Point n) ℝ)
  have hbij : Function.Bijective K := by
    let c := L (0, 1)
    have hn : c ≠ 0 := hpartial.trans_ne (ht b).ne'
    have he (s : ℝ) : L (0, s) = s * c := by
      simpa [c] using L.map_smul s ((0 : Point n), (1 : ℝ))
    constructor
    · intro s t h
      change L (0, s) = L (0, t) at h
      rw [he, he] at h
      exact mul_right_cancel₀ hn h
    · intro s
      exact ⟨s / c, (he (s / c)).trans (div_mul_cancel₀ _ hn)⟩
  have hi : K.IsInvertible := by
    let E := ContinuousLinearEquiv.ofBijective K (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)
    exact ⟨E, ContinuousLinearEquiv.coe_ofBijective ..⟩
  let r := hG.implicitFunction (by simp) hi
  refine ⟨r, hG.contDiffAt_implicitFunction (by simp) hi, ?_⟩
  have hn : Tendsto (fun b' : boundaryBase S => (b'.val, ρ b')) (𝓝 b) (𝓝 z) :=
    (continuous_subtype_val.prodMk hc).continuousAt
  filter_upwards [hn.eventually (hG.eventually_apply_eq_iff_implicitFunction (by simp) hi)]
    with b' hb'
  have hzero (x : boundaryBase S) : G (x.val, ρ x) = 0 := by
    simpa [G, stack_apply] using (hz x _ (Ioo_subset_Icc_self (hρ x))).mpr rfl
  exact hb'.mp ((hzero b').trans (hzero b).symm)

open Specs.JointGeometry.AlgebraicBranch (equations)
open Specs.JointGeometry.GEO13_NormalGraph (base)

theorem transverseSlice : Construction := by
  intro d n m S M T U L p hS hT hEmb hdn hLc hLa hLn hp hLS hprod a ha hcoll ho
    r hr hrU ε hε
  obtain ⟨β, hβ, hgap⟩ := gap_off_collar hS ha ho
  let α := min ε (min β (min a 1))
  have hα : 0 < α := lt_min hε (lt_min hβ (lt_min ha zero_lt_one))
  have hαε : α ≤ ε := min_le_left _ _
  have hαβ : α ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hαa : α ≤ a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα1 : α ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let η := α / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨F, hF, Ω, A, w, hΩ, hTubeΩ, hA, hwSmooth, hAprop, hw, hwP,
    hbranch, hSc, hSZ, hcl, hreg, ⟨eS, heS, heSinv, hg, hbase⟩, _, hPS, hPc, hPa, hPn⟩ :=
    JointGeometry.AlgebraicBranch.algebraicBranch M T U L p hS hT hEmb hdn
      hLc hLa hLn hp hLS hprod r hr hrU η hη
  let k := n + 1 - (d + 1)
  let Z := locus k F
  let g := fun x => pairPoint (x + w x) (A (x + w x))
  let S' := g '' S
  let P' := (fun x => pairPoint x (F.Q x)) '' heightSlice L
  let H := height.comp (baseLinear (n + 1))
  have hZa : isAlgebraic Z := ⟨equations k F, rfl⟩
  have hclosed (p : Poly (n + 1 + (n + 1) * (n + 1))) :
      IsClosed {y | eval y p = 0} := isClosed_eq (smooth_eval p).continuous continuous_const
  have hZc : IsClosed Z := by
    rw [show Z = ⋂ p : equations k F, {y | eval y p.val = 0} by
      ext y; simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]; rfl]
    exact isClosed_iInter fun p => hclosed p.val
  have hcompl : IsClosed (Z \ S') := by
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hcl.2
    have hset : Z \ S' = Z ∩ Oᶜ := by
      ext y
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        intro hy
        exact h.2 (show (⟨y, h.1⟩ : Z) ∈ Subtype.val ⁻¹' S' from hOeq ▸ hy)
      · intro h
        refine ⟨h.1, ?_⟩
        intro hy
        exact h.2 (show (⟨y, h.1⟩ : Z) ∈ Subtype.val ⁻¹' O from hOeq.symm ▸ hy)
    rw [hset]
    exact hZc.inter hO.isClosed_compl
  have hPfix : ∀ x ∈ heightSlice L, w x = 0 ∧ A x = F.Q x := by
    intro x hx
    obtain ⟨h₁, h₂, h₃, _⟩ := hwP ⟨x, hLS hx⟩ hx
    exact ⟨h₁, h₂.trans h₃.symm⟩
  have hHP : ∀ y ∈ P', H y = 0 := by
    rintro y ⟨x, hx, rfl⟩
    change height (basePoint (pairPoint x (F.Q x))) = 0
    rw [pair_base]
    exact hx.2
  have hwD : ∀ x ∈ S, DifferentiableAt ℝ w x ∧ ‖w x‖ < α / 2 ∧ ‖fderiv ℝ w x‖ < α / 2 := by
    intro x hx
    have hs := (hwSmooth.contDiffAt (U.openNeighborhood.mem_nhds (U.containsBase hx))).differentiableAt (by simp)
    exact ⟨hs, (hw ⟨x, hx⟩).2.2.1, (hw ⟨x, hx⟩).2.2.2⟩
  obtain ⟨δ, hδ, hδcontrol⟩ := pullback_close hS hα w hwD g (fun x => pair_base _ _)
    (fun x hx => hg ⟨x, hx⟩)
  obtain ⟨q, b, hqP, hb, hpos, hC⟩ :=
    JointGeometry.SeparatingHeight.separatingHeight H hZa hSZ hSc hcompl hPS hPc hPa hPn hHP δ hδ
  let u := fun y => eval y q / eval y b
  let f := u ∘ g
  let Y := Z ∩ zeroLocus {q}
  have hu : ContDiff ℝ ∞ u := (smooth_eval q).div (smooth_eval b) (fun x => (hb x).ne')
  have hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x :=
    fun x hx => hu.contDiffAt.comp x (hg ⟨x, hx⟩)
  have hclose : PullbackClose S α f := hδcontrol u (hu.differentiable (by simp)) hC
  have hY : ∀ y, y ∈ Y ↔ y ∈ Z ∧ u y = 0 := by
    intro y
    change (y ∈ Z ∧ (∀ p ∈ ({q} : Set (Poly _)), eval y p = 0)) ↔ _
    simp [u, div_eq_zero_iff, (hb y).ne']
  have hYS : Y ⊆ S' := by
    intro y hy
    obtain ⟨hyZ, hy0⟩ := (hY y).mp hy
    by_contra hn
    exact (hpos y ⟨hyZ, hn⟩).ne' hy0
  have hPY : P' ⊆ Y :=
    fun y hy => (hY y).mpr ⟨hSZ (hPS hy), by
      simp [u, JointGeometry.RealAffine.mem_vanishingIdeal.mp hqP y hy]⟩
  have hYc : IsCompact Y := by
    have heq : Y = S' ∩ {y | eval y q = 0} := by
      ext y
      exact ⟨fun hy => ⟨hYS hy, hy.2 q (mem_singleton q)⟩,
        fun hy => ⟨hSZ hy.1, fun p hp => (mem_singleton_iff.mp hp).symm ▸ hy.2⟩⟩
    rw [heq]
    exact hSc.inter_right (hclosed q)
  have hYa : isAlgebraic Y := by
    refine ⟨equations k F ∪ {q}, ?_⟩
    ext y
    exact ⟨fun h q hq => hq.elim (h.1 q) (h.2 q),
      fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩⟩
  have hnz (x) (hx : x ∈ S) (hz : f x = 0) : x ∈ collarBlock S a := by
    by_contra hn
    have hv := (hclose x hx).1
    rw [hz, zero_sub, abs_neg] at hv
    exact (hgap x hx hn).not_gt (hv.trans_le hαβ)
  obtain ⟨ρ, hρ, hz, hpρ⟩ := collar_roots ha hαa hα1 hcoll hf hclose
  let s := fun x : boundaryBase S => snoc x.val (ρ x)
  have hs (x) : s x ∈ S := hcoll (by
    simpa [s, collarBlock] using And.intro x.property (Ioo_subset_Icc_self (hρ x)))
  have hgS : InjOn g S := by
    intro x hx y hy hxy
    have e : eS ⟨x, hx⟩ = eS ⟨y, hy⟩ := Subtype.ext ((heS ⟨x, hx⟩).trans (hxy.trans (heS ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (eS.injective e)
  have hρP (x : boundaryBase S) (hx : x.val ∈ L) : ρ x = 0 := by
    have hx' : snoc x.val 0 ∈ heightSlice L := by simpa [heightSlice, Fin.init] using hx
    have hgx : g (snoc x.val 0) ∈ P' := by
      refine ⟨_, hx', ?_⟩
      simp only [g, (hPfix _ hx').1, add_zero, (hPfix _ hx').2]
    exact ((hz x 0 ⟨by linarith, ha.le⟩).mp ((hY _).mp (hPY hgx)).2).symm
  let mapToY : boundaryBase S → Y := fun x =>
    ⟨g (s x), (hY _).mpr ⟨hSZ (mem_image_of_mem g (hs x)),
      (hz x _ (Ioo_subset_Icc_self (hρ x))).mpr rfl⟩⟩
  have hsur : Function.Surjective mapToY := by
    intro y
    obtain ⟨x, hx, he⟩ := hYS y.property
    have hfx : f x = 0 := by
      change u (g x) = 0
      rw [he]
      exact ((hY y.val).mp y.property).2
    obtain ⟨hb', ht⟩ := hnz x hx hfx
    let b' : boundaryBase S := ⟨Fin.init x, hb'⟩
    have hsnoc : snoc b'.val (height x) = x := Fin.snoc_init_self x
    have heq : height x = ρ b' := (hz b' (height x) ht).mp (congrArg f hsnoc |>.trans hfx)
    refine ⟨b', Subtype.ext ?_⟩
    change g (s b') = _
    rw [show s b' = x by change snoc b'.val (ρ b') = x; rw [← heq]; exact hsnoc, he]
  have hinj : Function.Injective mapToY := by
    intro x y hxy
    have heq := hgS (hs x) (hs y) (congrArg Subtype.val hxy)
    exact Subtype.ext (by simpa [s] using congrArg Fin.init heq)
  let e : boundaryBase S ≃ Y := Equiv.ofBijective mapToY ⟨hinj, hsur⟩
  let J : Ambient (n + 1) → Point (n + 1) := base U ∘ basePoint
  have hJg (x : S) : J (g x.val) = x.val := by
    obtain ⟨hx, hx'⟩ := heSinv (eS x)
    change base U (basePoint (g x.val)) = x.val
    have heq : (eS x).val = g x.val := heS x
    rw [← heq]
    unfold base
    rw [dite_eq_left hx, ← hx', eS.symm_apply_apply]
  have hJs (y : Y) : J y.val = s (e.symm y) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    exact hJg ⟨s x, hs x⟩
  have hJ (y : Y) : ContDiffAt ℝ ∞ J y.val := hbase ⟨y.val, hYS y.property⟩
  have hec : Continuous e.symm := by
    apply Continuous.subtype_mk
    have hh : (fun y : Y => (e.symm y).val) = fun y => initial (J y.val) := by
      funext y
      rw [hJs]
      simp [s, initial]
    change Continuous (fun y : Y => (e.symm y).val)
    rw [hh]
    exact continuous_iff_continuousAt.mpr fun y =>
      initial.continuous.continuousAt.comp ((hJ y).continuousAt.comp continuous_subtype_val.continuousAt)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hYc
  let E : boundaryBase S ≃ₜ Y := (Continuous.homeoOfEquivCompactToT2 hec).symm
  have hρc : Continuous ρ := by
    have hh : ρ = fun x => height (J (E x).val) := by
      funext x
      change ρ x = height (J (g (s x)))
      rw [hJg ⟨s x, hs x⟩]
      simp [s, height]
    rw [hh]
    apply height.continuous.comp
    exact (continuous_iff_continuousAt.mpr (fun y : Y =>
      (hJ y).continuousAt.comp continuous_subtype_val.continuousAt)).comp E.continuous
  have hrρ := root_smooth ρ hρc hρ hz hpρ (fun x => hf _ (hs x))
  have halg (y : Y) : localDimension (evalPoint y) = (d : WithBot ℕ∞) ∧ isNonsingularAt y := by
    let x := E.symm y
    let t := ρ x
    let C := fun v => g (snoc x.val v)
    have hx : C t = y.val := congrArg Subtype.val (E.apply_symm_apply y)
    have hconst : ∀ᶠ v in 𝓝 t, C v ∈ Z := by
      filter_upwards [Ioo_mem_nhds (hρ x).1 (hρ x).2] with v hv
      exact hSZ (mem_image_of_mem g (hcoll (by
        simpa [collarBlock] using And.intro x.property (Ioo_subset_Icc_self hv))))
    have hCd : DifferentiableAt ℝ C t := by
      change DifferentiableAt ℝ (g ∘ snoc x.val) t
      have hgx : DifferentiableAt ℝ g (snoc x.val t) := (hg ⟨s x, hs x⟩).differentiableAt (by simp)
      exact hgx.comp t (hasDerivAt_snoc x.val t).differentiableAt
    have htrans : deriv (fun v => eval (C v) q) t ≠ 0 := by
      have hfun : (fun v => eval (C v) q) = fun v => eval (C v) b * u (C v) := by
        funext v
        change _ = eval (C v) b * (eval (C v) q / eval (C v) b)
        exact ((mul_comm (eval (C v) b) _).trans (div_mul_cancel₀ _ (hb (C v)).ne')).symm
      rw [hfun]
      change deriv (((fun y => eval y b) ∘ C) * (u ∘ C)) t ≠ 0
      rw [deriv_mul (((smooth_eval b).differentiable (by simp) _).comp t hCd)
        ((hu.differentiable (by simp) _).comp t hCd)]
      simp only [Function.comp_apply]
      have hzero : u (C t) = 0 := (hz x t (Ioo_subset_Icc_self (hρ x))).mpr rfl
      rw [hzero, mul_zero, zero_add]
      exact mul_ne_zero (hb _).ne' (hpρ x).ne'
    exact transverse_regular hZa q rfl y (hreg ⟨y.val, ((hY _).mp y.property).1⟩ (hYS y.property)).1
      (hreg ⟨y.val, ((hY _).mp y.property).1⟩ (hYS y.property)).2 C t hx hCd hconst htrans
  have hEP (x : boundaryBase S) : (E x).val ∈ P' ↔ x.val ∈ L := by
    change g (s x) ∈ P' ↔ _
    constructor
    · rintro ⟨z, hz, hgz⟩
      have hh : g z = g (s x) := by
        simpa [g, (hPfix z hz).1, (hPfix z hz).2] using hgz
      have heq := hgS (hLS hz) (hs x) hh
      simpa [heq, s, Fin.init] using hz.1
    · intro hx
      have hz' : s x ∈ heightSlice L := by simp [s, hρP x hx, heightSlice, hx]
      refine ⟨s x, hz', ?_⟩
      simp [g, (hPfix _ hz').1, (hPfix _ hz').2]
  have hLo : IsOpen (Subtype.val ⁻¹' L : Set (boundaryBase S)) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have ht : Tendsto (fun y : boundaryBase S => snoc y.val 0) (𝓝 x) (𝓝 (snoc x.val 0)) := by
      have hc : Continuous (fun y : boundaryBase S => snoc y.val 0) := by
        have h : Continuous (fun y : boundaryBase S => stack (y.val, (0 : ℝ))) :=
          stack.continuous.comp (continuous_subtype_val.prodMk continuous_const)
        simpa only [stack_apply] using h
      exact hc.continuousAt
    filter_upwards [ht.eventually (hprod ⟨x.val, hx⟩)] with y hy
    have hy' := hy.mp y.property
    simpa [Fin.init] using hy'
  have hPcl : IsClopen (Subtype.val ⁻¹' P' : Set Y) := by
    refine ⟨hPc.isClosed.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val ⁻¹' P' : Set Y) = E.symm ⁻¹' (Subtype.val ⁻¹' L) := by
      ext y
      simpa only [mem_preimage, E.apply_symm_apply] using hEP (E.symm y)
    rw [heq]
    exact hLo.preimage E.symm.continuous
  refine ⟨η, δ, F, hη, hδ, hF, w, A, fun x hx => (hwD x hx).2,
    fun x => ⟨(hw x).1, (hw x).2.1⟩, fun x hx => hg ⟨x, hx⟩,
    hbranch, hSc, hSZ, hcl, hPfix, hPS, hPc, hPa, hPn, q, b, Y, hqP, hb, hpos, hC,
    fun x hx => ⟨(hclose x hx).1.trans_le hαε, (hclose x hx).2.trans_le hαε⟩,
    rfl, hPY, hPcl, hYc, hYa, fun y => (halg y).2, fun y => (halg y).1,
    ρ, hρ, hz, hpρ, hρP, hnz, E, fun _ => rfl, hEP, hrρ, ?_, ?_⟩
  · intro x
    obtain ⟨R, hR, hR'⟩ := hrρ x
    refine ⟨fun b => g (stack (b, R b)), ?_, ?_⟩
    · have heq : stack (x.val, R x.val) = s x := by rw [stack_apply, hR'.self_of_nhds]
      have hgs : ContDiffAt ℝ ∞ g (stack (x.val, R x.val)) := by
        rw [heq]; exact hg ⟨s x, hs x⟩
      exact hgs.comp x.val (stack.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk hR))
    · filter_upwards [hR'] with b hb
      simp [stack_apply, hb, s, show (E b).val = g (s b) from rfl]
  · intro y
    refine ⟨fun z => initial (J z), initial.contDiff.contDiffAt.comp _ (hJ y), ?_⟩
    filter_upwards with z
    rw [hJs]
    change initial (snoc (e.symm z).val (ρ (e.symm z))) = (e.symm z).val
    simp [initial]

end
end JointGeometry.TransverseSlice
