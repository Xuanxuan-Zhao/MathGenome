import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFixedChartBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanJetRegularity
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.MeanBounds IndexGeometry.GEO12.MeanJetRegularity Set Filter
namespace IndexGeometry.GEO12.MeanFixedChartBounds
variable {M : Manifold} {m : ℕ}
open private meanEq sliceRep L from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

/-- A dimension-dependent estimate for an ambient multilinear form. -/
lemma norm_le_of_square {k : ℕ} (A : Arr m k) {B : ℝ} (h : square A ≤ B) :
    ‖A‖ ≤ Fintype.card (Fin k → Fin (m+1)) * Real.sqrt B := by
  classical
  have hcomp (r : Fin k → Fin (m+1)) : ‖A (orth m ∘ r)‖ ≤ Real.sqrt B := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [pow_two]
    exact le_trans (Finset.single_le_sum (f := fun i => A (orth m ∘ i) * A (orth m ∘ i))
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ r)) h
  apply A.opNorm_le_bound (by positivity)
  intro v
  let u := fun i j => ⟪orth m j,v i⟫_ℝ • orth m j
  have e : A v = ∑ r : Fin k → Fin (m+1), A (fun i => u i (r i)) := by
    refine Eq.trans ?_ (A.toMultilinearMap.map_sum (α := fun _ => Fin (m+1)) u)
    exact congrArg A (funext fun i => ((orth m).sum_repr' (v i)).symm)
  rw [e,mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.sqrt B * ∏ i, ‖v i‖) ?_).trans (by simp [nsmul_eq_mul])
  intro r _
  change ‖A.toMultilinearMap (fun i => ⟪orth m (r i),v i⟫_ℝ • (orth m ∘ r) i)‖ ≤ _
  rw [MultilinearMap.map_smul_univ,norm_smul,norm_prod,mul_comm]
  refine mul_le_mul (hcomp r) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_)
    (by positivity) (by positivity)
  intro i _
  simpa using norm_inner_le_norm (𝕜 := ℝ) (orth m (r i)) (v i)

variable {T s : ℝ} {F : ℝ → M → Ambient m} {g : ℝ → RiemannianMetric M}
    {y : ℕ → ℝ → M → ℝ}

def Represents (F : ℝ → M → Ambient m) (g : ℝ → RiemannianMetric M)
    (y : ℕ → ℝ → M → ℝ) (T : ℝ) :=
  ∀ t ∈ Ico 0 T, ∀ x, (∃ N, LocalNormal F (Ico 0 T) t x N) ∧
    ∀ N, LocalNormal F (Ico 0 T) t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x

lemma ambientBound (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F g y T) (k : ℕ) (htail : Parabolic.TailBound (y k) s T) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico s T, ∀ x N, LocalNormal F (Ico 0 T) t x N →
      ∃ A : Arr m (2+k), ‖A‖ ≤ C ∧ Tangential (N t x) A ∧
        ∀ V, jet (g t) (F t) (N t) k x V = A (differential (F t) x ∘ V) := by
  obtain ⟨B,hB⟩ := htail
  refine ⟨Fintype.card (Fin (2+k) → Fin (m+1)) * Real.sqrt B,by positivity,?_⟩
  intro t ht x N hn
  have ht' : t ∈ Ico 0 T := ⟨hs.le.trans ht.1,ht.2⟩
  obtain ⟨A,_,he⟩ := jetRep hf.2 ht' hg hn k
  obtain ⟨ha,hj⟩ := he.self_of_nhdsWithin ⟨ht',trivial⟩
  refine ⟨A t x,norm_le_of_square _ ?_,ha,hj⟩
  have h := hB t ht x
  rw [(hy t ht' x).2 N hn k,energy,funext hj] at h
  have hu := hn.2.self_of_nhdsWithin ⟨ht',trivial⟩
  exact (pairRep (hf.2.2.2.2 t ht').1 (hg t ht' x) hu _ _ _ ha ha).symm.trans_le h

section Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {z : E} {f : E → Ambient m}

lemma metricEstimate (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U)
    (v w : E) (k : ℕ) (C : ℕ → ℝ) (hc : ∀ j, 0 ≤ C j)
    (h : ∀ j, ‖iteratedFDeriv ℝ (j+1) f z‖ ≤ C j) :
    ‖iteratedFDeriv ℝ k (fun p => ⟪fderiv ℝ f p v, fderiv ℝ f p w⟫_ℝ) z‖ ≤
      ‖ip (m := m)‖ * ∑ i ∈ Finset.range (k+1),
        (k.choose i : ℝ) * (‖v‖ * C i) * (‖w‖ * C (k-i)) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by simp)
  have hu (u : E) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p u) U :=
    hd.clm_apply contDiffOn_const
  have he := (ip (m := m)).norm_iteratedFDerivWithin_le_of_bilinear
    (hu v) (hu w) ho.uniqueDiffOn hz (n := k) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hz] at he
  have hb (u : E) (j : ℕ) :
      ‖iteratedFDeriv ℝ j (fun p => fderiv ℝ f p u) z‖ ≤ ‖u‖ * C j := by
    refine (norm_iteratedFDeriv_clm_apply_const (hd.contDiffAt (ho.mem_nhds hz))
      (by simp)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_iteratedFDeriv_fderiv]
    exact h j
  refine he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (norm_nonneg (ip (m := m))))
  intro i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hb v i) (by positivity)) (hb w _)
    (by positivity) (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg v) (hc i)))

end Metric

lemma targetOpen (hb : M.model.boundary M = ∅) (a : M) :
    IsOpen (extChartAt M.model a).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  let e := extChartAt M.model a
  have hy := e.map_target hz
  unfold e at hy
  rw [extChartAt_source] at hy
  have h : e (e.symm z) ∈ interior e.target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) hy).mp BoundarylessManifold.isInteriorPoint
  rw [e.right_inv hz] at h
  exact mem_interior_iff_mem_nhds.mp h

lemma inverseSmooth {a : M} {z : Model M} (hb : M.model.boundary M = ∅)
    (hz : z ∈ (extChartAt M.model a).target) :
    ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ (extChartAt M.model a).symm z := by
  exact (contMDiffWithinAt_extChartAt_symm_target a hz).contMDiffAt
    ((targetOpen hb a).mem_nhds hz)

lemma chartPush {a : M} {z : Model M} {f : M → Ambient m} (hf : hypersurface f)
    (hz : z ∈ (extChartAt M.model a).target) (w : Model M) :
    let e := (extChartAt M.model a).symm
    fderiv ℝ (f ∘ e) z w = differential f (e z) (mfderiv 𝓘(ℝ,Model M) M.model e z w) := by
  have h := mfderiv_comp z ((hf.2.2.1 _).mdifferentiableAt (by simp))
    ((inverseSmooth hf.2.1 hz).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h (show TangentSpace 𝓘(ℝ,Model M) z from w)


lemma chartFirstBound (hf : closedMCF (Ico 0 T) F)
    (hm : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x v,
      ‖differential (F 0) x v‖ ≤ C * ‖differential (F t) x v‖ ∧
      ‖differential (F t) x v‖ ≤ C * ‖differential (F 0) x v‖)
    (a : M) {K : Set (Model M)} (hc : IsCompact K)
    (hk : K ⊆ (extChartAt M.model a).target) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ z ∈ K,
      ‖fderiv ℝ (F t ∘ (extChartAt M.model a).symm) z‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := hm
  obtain ⟨b,hb⟩ := hf.2.2.1.nonempty
  have h0 := (hf.2.2.2.2 0 ⟨le_rfl,hb.1.trans_lt hb.2⟩).1
  let e := (extChartAt M.model a).symm
  have hd : ContinuousOn (fderiv ℝ (F 0 ∘ e)) K := by
    intro z hz
    have hs := contMDiffAt_iff_contDiffAt.mp ((h0.2.2.1 _).comp z (inverseSmooth h0.2.1 (hk hz)))
    exact (hs.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hd
  refine ⟨C * max D 0,fun t ht z hz => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [chartPush (hf.2.2.2.2 t ht).1 (hk hz),mul_assoc]
  refine (h t ht _ _).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [← chartPush h0 (hk hz)]
  exact ((fderiv ℝ (F 0 ∘ e) z).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right ((hD z hz).trans (le_max_left _ _)) (norm_nonneg w))

lemma jetBound (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T) (k : ℕ)
    (htail : Parabolic.TailBound (y k) s T) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico s T, ∀ x N, LocalNormal F (Ico 0 T) t x N →
      ∃ A : MultilinearMap ℝ (fun _ : Fin (2+k) => Tangent M x) ℝ,
        (∀ V, A V = jet (g t) (F t) (N t) k x V) ∧
        ∀ V, ‖A V‖ ≤ C * ∏ i, ‖differential (F t) x (V i)‖ := by
  obtain ⟨C,hC,h⟩ := ambientBound hf hg hy k htail hs
  refine ⟨C,hC,fun t ht x N hn => ?_⟩
  obtain ⟨A,ha⟩ := jetMultilinear hf hp hg t ⟨hs.le.trans ht.1,ht.2⟩ x N hn k
  obtain ⟨P,hP,_,he⟩ := h t ht x N hn
  refine ⟨A,ha,fun V => ?_⟩
  rw [ha,he]
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP (by positivity))

lemma traceAmbient {f : M → Ambient m} {x : M} {n : Ambient m}
    {G : RiemannianMetric M} (hf : hypersurface f) (hn : unitNormal f x n)
    (hg : ∀ u v, G.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (A : Arr m 2) (ha : Tangential n A) :
    traceMetric G x (fun u v => A ![differential f x u,differential f x v]) =
      ∑ i, A ![orth m i,orth m i] := by
  let a (i : Fin (m+1)) := firstSlot (k := 1) A (fun _ => orth m i)
  let b (i : Fin (m+1)) := ip (orth m i)
  have expand (u v : Ambient m) : A ![u,v] = ∑ i, a i u * b i v := by
    let L := continuousMultilinearCurryFin1 ℝ (Ambient m) ℝ (A.curryLeft u)
    trans L v
    · change A _ = A (Fin.cons u (fun _ : Fin 1 => v))
      apply congrArg A
      funext j
      fin_cases j <;> rfl
    conv_lhs => rw [← (orth m).sum_repr' v]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let B := fun i (u v : Tangent M x) => a i (differential f x u) * b i (differential f x v)
  trans traceMetric G x (fun u v => ∑ i, B i u v)
  · exact congrArg (traceMetric G x) (funext fun u => funext fun v => expand _ _)
  rw [traceSum B]
  have hz (i) : a i n = 0 := by
    change A (Fin.cons n (fun _ : Fin 1 => orth m i)) = 0
    rw [← projCons ha,proj_self hn.1]
    exact map_zero (firstSlot A _)
  simp only [B,traceRank hf hg hn _ _ (hz _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (expand _ _).symm

lemma speedBound (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T)
    (htail : Parabolic.TailBound (y 0) s T) (hs : 0 < s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ico s T, ∀ x, ‖meanVector (F t) x‖ ≤ L := by
  obtain ⟨C,hC,h⟩ := ambientBound hf hg hy 0 htail hs
  refine ⟨(m+1 : ℕ) * C,by positivity,fun t ht x => ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨hs.le.trans ht.1,ht.2⟩
  obtain ⟨N,hn⟩ := (hy t ht' x).1
  obtain ⟨A,hA,ha,hj⟩ := h t ht x N hn
  have hu : unitNormal (F t) x (N t x) := hn.2.self_of_nhdsWithin ⟨ht',trivial⟩
  have hG : gram (g t) x (basis x) = inducedGram (F t) x (basis x) := by
    ext i j
    exact hg t ht' x _ _
  have he : scalarMean (F t) x (N t x) =
      ∑ i, A ![orth m i,orth m i] := by
    rw [← traceAmbient (hf.2.2.2.2 t ht').1 hu (hg t ht' x) A ha,traceMetric,hG]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (_ * ·)
    refine (hj ![basis x i,basis x j]).trans ?_
    apply congrArg A
    funext l
    fin_cases l <;> rfl
  rw [meanEq hf.2 hp ht' hu,norm_smul,hu.1,mul_one,he]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C ?_).trans (by simp [nsmul_eq_mul])
  intro i _
  refine (A.le_opNorm _).trans ?_
  simpa [Fin.prod_univ_two] using hA

lemma positionBound (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T)
    (htail : Parabolic.TailBound (y 0) s T) (hs : 0 < s) :
    ∃ B : ℝ, ∀ t ∈ Ico s T, ∀ x, ‖F t x‖ ≤ B := by
  by_cases hsT : s < T
  · obtain ⟨L,hL,hl⟩ := speedBound hf hp hg hy htail hs
    have h0 := (hf.2.2.2.2 s ⟨hs.le,hsT⟩).1
    have hc : IsCompact (univ : Set M) := by
      letI : CompactSpace M := hf.1.1
      exact isCompact_univ
    obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn h0.2.2.1.continuous.continuousOn
    refine ⟨L * (T-s) + D,fun t ht x => ?_⟩
    have hsub : Ico s T ⊆ Ico 0 T := Ico_subset_Ico_left hs.le
    have h := (convex_Ico s T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hp r (hsub hr) x).mono hsub) (fun r hr => hl r hr x) ⟨le_rfl,hsT⟩ ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
    exact (norm_le_norm_sub_add (F t x) (F s x)).trans
      (add_le_add (h.trans (mul_le_mul_of_nonneg_left (sub_le_sub ht.2.le le_rfl) hL))
        (hD x trivial))
  · exact ⟨0,fun t ht => (hsT (ht.1.trans_lt ht.2)).elim⟩

/-- Only the derivatives of the immersion from order two onward, and the
positive order normal derivatives, remain after applying the basic estimates. -/
lemma assemble (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T)
    (htail : ∀ s, 0 < s → Parabolic.TailBound (y 0) s T)
    (hm : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x v,
      ‖differential (F 0) x v‖ ≤ C * ‖differential (F t) x v‖ ∧
      ‖differential (F t) x v‖ ≤ C * ‖differential (F 0) x v‖)
    (higher : ∀ s, 0 < s → ∀ a : M, ∀ K : Set (Model M), IsCompact K →
      K ⊆ (extChartAt M.model a).target → ∀ k : ℕ, ∃ B : ℝ,
      ∀ t ∈ Ico s T, ∀ z ∈ K,
        let e := (extChartAt M.model a).symm
        ‖iteratedFDeriv ℝ (k+2) (F t ∘ e) z‖ ≤ B ∧
        ∀ N : Model M → Ambient m, ContDiffAt ℝ ∞ N z →
          (∀ᶠ p in 𝓝 z, unitNormal (F t) (e p) (N p)) →
          ‖iteratedFDeriv ℝ (k+1) N z‖ ≤ B) :
    FixedBounds F T := by
  intro s hs a K hc hk k
  let e := extChartAt M.model a
  obtain ⟨P,hP⟩ := positionBound hf hp hg hy (htail s hs) hs
  obtain ⟨D,hD⟩ := chartFirstBound hf hm a hc hk
  choose H hH using higher s hs a K hc hk
  let C : ℕ → ℝ := fun n => Nat.casesOn n (max D 0) (fun j => max (H j) 0)
  have hC (j) : 0 ≤ C j := by cases j <;> exact le_max_right _ _
  have hop : IsOpen e.target := targetOpen hf.1.2 a
  let G := ‖ip (m := m)‖ * ∑ i ∈ Finset.range (k+1),
    (k.choose i : ℝ) * C i * C (k-i)
  refine ⟨max G (max (max P 1) (max (C (k-1)) (H (k-1)))),fun t ht z hz => ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨hs.le.trans ht.1,ht.2⟩
  have h (j : ℕ) : ‖iteratedFDeriv ℝ (j+1) (F t ∘ e.symm) z‖ ≤ C j := by
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_one]
      exact (hD t ht' z hz).trans (le_max_left _ _)
    | succ j => exact (hH j t ht z hz).1.trans (le_max_left _ _)
  refine ⟨?_,fun i j => ?_,fun N hn hu => ?_⟩
  · apply le_max_of_le_right
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_max_of_le_left (le_max_of_le_left (hP t ht _))
    | succ k => exact le_max_of_le_right (le_max_of_le_left (h k))
  · apply le_max_of_le_left
    have hd : ContDiffOn ℝ ∞ (F t ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.mp
        ((hf.2.2.2.2 t ht').1.2.2.1.comp_contMDiffOn (contMDiffOn_extChartAt_symm a))
    simpa only [Pi.norm_single,norm_one,one_mul,G] using
      metricEstimate hop hd (hk hz) (Pi.single i 1) (Pi.single j 1) k C hC h
  · apply le_max_of_le_right
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero,hu.self_of_nhds.1]
      exact le_max_of_le_left (le_max_right _ _)
    | succ k =>
      apply le_max_of_le_right
      have hN := (hH k t ht z hz).2 N hn hu
      exact hN.trans (le_max_right _ _)


lemma tangentRange {f : M → Ambient m} {x : M} {n : Ambient m}
    {G : RiemannianMetric M} (hf : hypersurface f) (hn : unitNormal f x n)
    (hg : ∀ u v, G.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (w : Ambient m) (hw : ⟪n,w⟫_ℝ = 0) : ∃ v, differential f x v = w := by
  let c := (ip w).toLinearMap.comp (L f x)
  let v := sharp G x c
  have hd (u : Tangent M x) : ⟪differential f x u,w - differential f x v⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_comm w,← hg,TensorCalculus.metricDual]
    exact sub_self _
  have he := parallelNormal hf hn _ hd
  rw [inner_sub_right,hw,real_inner_comm _ n,hn.2,sub_zero,zero_smul,sub_eq_zero] at he
  exact ⟨v,he.symm⟩

lemma normalOrthogonal {a : M} {z : Model M} {N : Model M → Ambient m}
    {f : M → Ambient m} (hn : ContDiffAt ℝ 1 N z)
    (hu : ∀ᶠ p in 𝓝 z, unitNormal f ((extChartAt M.model a).symm p) (N p))
    (w : Model M) : ⟪N z,fderiv ℝ N z w⟫_ℝ = 0 := by
  have he : (fun p => ⟪N p,N p⟫_ℝ) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hu] with p hp
    rw [real_inner_self_eq_norm_sq,hp.1,one_pow]
  have hd := hn.differentiableAt (by simp)
  have h := congrArg (fun D : Model M →L[ℝ] ℝ => D w) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_inner_apply ℝ hd hd,(hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) z).fderiv,
    zero_apply,real_inner_comm (fderiv ℝ N z w)] at h
  rw [real_inner_comm]
  linarith

lemma chartWeingarten {t : ℝ} (hf : smoothMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    {a : M} {z : Model M} (hz : z ∈ (extChartAt M.model a).target)
    {N : Model M → Ambient m} (hn : ContDiffAt ℝ 1 N z)
    (hu : ∀ᶠ p in 𝓝 z, unitNormal (F t) ((extChartAt M.model a).symm p) (N p))
    (w : Model M) :
    let e := extChartAt M.model a
    let x := e.symm z
    ∀ v : Tangent M x, -⟪fderiv ℝ N z w,differential (F t) x v⟫_ℝ =
      flowSecondForm (F t) x (N z) (mfderiv 𝓘(ℝ,Model M) M.model e.symm z w) v := by
  let e := extChartAt M.model a
  let x := e.symm z
  have hx : x ∈ e.source := e.map_target hz
  have he : e x = z := e.right_inv hz
  have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ e x :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hx)
  have hd : MDifferentiableAt M.model 𝓘(ℝ,Ambient m) (N ∘ e) x := by
    have h : ContDiffAt ℝ 1 N (e x) := he.symm ▸ hn
    exact ((contMDiffAt_iff_contDiffAt.mpr h).comp x (hc.of_le (by simp))).mdifferentiableAt (by simp)
  have htend : Tendsto e (𝓝 x) (𝓝 z) := he ▸ hc.continuousAt
  have hl : ∀ᶠ y in 𝓝 x, unitNormal (F t) y ((N ∘ e) y) := by
    filter_upwards [htend.eventually hu,(isOpen_extChartAt_source a).mem_nhds hx] with y hy hy'
    rw [e.left_inv hy'] at hy
    exact hy
  have hi := inverseSmooth (hf.2.2.2 t ht).1.2.1 hz
  have hc' : (N ∘ e) ∘ e.symm =ᶠ[𝓝 z] N := by
    have htgt := (targetOpen (hf.2.2.2 t ht).1.2.1 a).mem_nhds hz
    filter_upwards [htgt] with p hp
    exact congrArg N (e.right_inv hp)
  have h := mfderiv_comp z hd (hi.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,hc'.fderiv_eq] at h
  intro _ _ v
  have h' := formNormal (hf.2.2.2 t ht).1 (sliceRep hf ht x) hl hd
    (mfderiv 𝓘(ℝ,Model M) M.model e.symm z w) v
  rw [Function.comp_apply,he] at h'
  have heq : fderiv ℝ N z w = differential (N ∘ e) x
      (mfderiv 𝓘(ℝ,Model M) M.model e.symm z w) :=
    DFunLike.congr_fun h (show TangentSpace 𝓘(ℝ,Model M) z from w)
  rw [heq]
  exact h'

lemma normalFirstBound (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T)
    (htail : Parabolic.TailBound (y 0) s T) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico s T, ∀ a : M, ∀ z ∈ (extChartAt M.model a).target,
      ∀ N : Model M → Ambient m, ContDiffAt ℝ ∞ N z →
      (∀ᶠ p in 𝓝 z, unitNormal (F t) ((extChartAt M.model a).symm p) (N p)) →
      ‖fderiv ℝ N z‖ ≤ C * ‖fderiv ℝ (F t ∘ (extChartAt M.model a).symm) z‖ := by
  obtain ⟨C,hC,h⟩ := jetBound hf hp hg hy 0 htail hs
  refine ⟨C,hC,fun t ht a z hz N hn hu => ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨hs.le.trans ht.1,ht.2⟩
  have hft := (hf.2.2.2.2 t ht').1
  let e := (extChartAt M.model a).symm
  let x := e z
  obtain ⟨P,hp'⟩ := (hy t ht' x).1
  obtain ⟨A,ha,hb⟩ := h t ht x P hp'
  have hsign := normal_sign hft (show unitNormal (F t) x (P t x) from
    hp'.2.self_of_nhdsWithin ⟨ht',trivial⟩) hu.self_of_nhds
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let u : Tangent M x := mfderiv 𝓘(ℝ,Model M) M.model e z w
  obtain ⟨v,hv⟩ := tangentRange hft hu.self_of_nhds (hg t ht' x) _
    (normalOrthogonal (hn.of_le (by simp)) hu w)
  have hform : ‖flowSecondForm (F t) x (N z) u v‖ ≤
      C * (‖differential (F t) x u‖ * ‖differential (F t) x v‖) := by
    have b := hb ![u,v]
    rw [ha] at b
    change ‖flowSecondForm (F t) x (P t x) u v‖ ≤ C * ∏ i : Fin 2, ‖differential (F t) x (![u,v] i)‖ at b
    rw [Fin.prod_univ_two] at b
    rcases hsign with he|he
    · rw [he]
      exact b
    · rw [he,flowSecondForm,inner_neg_right,norm_neg]
      exact b
  have he := chartWeingarten hf.2 ht' hz (hn.of_le (by simp)) hu w v
  change -⟪fderiv ℝ N z w,differential (F t) x v⟫_ℝ =
    flowSecondForm (F t) x (N z) u v at he
  rw [← he,hv,real_inner_self_eq_norm_sq,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),pow_two,← mul_assoc] at hform
  by_cases hw : ‖fderiv ℝ N z w‖ = 0
  · rw [hw]
    positivity
  have hw' := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
  refine (le_of_mul_le_mul_right hform hw').trans ?_
  have huEq : fderiv ℝ (F t ∘ e) z w = differential (F t) x u := chartPush hft hz w
  rw [mul_assoc,← huEq]
  exact mul_le_mul_of_nonneg_left ((fderiv ℝ (F t ∘ e) z).le_opNorm w) hC

/-- In a fixed chart the top derivative may also be estimated directly in
time. This version allows linear growth in that same derivative. -/
lemma chartGronwall (hf : closedMCF (Ico 0 T) F) (hs : 0 < s)
    (a : M) {K : Set (Model M)} (hc : IsCompact K)
    (hk : K ⊆ (extChartAt M.model a).target) (k : ℕ)
    (growth : ∃ L B : ℝ, ∀ z ∈ K, ∀ t ∈ Ico s T,
      let u := fun r => iteratedFDeriv ℝ k (F r ∘ (extChartAt M.model a).symm) z
      ∃ d, HasDerivAt u d t ∧ ‖d‖ ≤ L * ‖u t‖ + B) :
    ∃ C : ℝ, ∀ t ∈ Ico s T, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (F t ∘ (extChartAt M.model a).symm) z‖ ≤ C := by
  by_cases hst : s < T
  · obtain ⟨L,B,h⟩ := growth
    let e := (extChartAt M.model a).symm
    have h0 := (hf.2.2.2.2 s ⟨hs.le,hst⟩).1
    have hd : ContinuousOn (iteratedFDeriv ℝ k (F s ∘ e)) K := by
      intro z hz
      have hsm := contMDiffAt_iff_contDiffAt.mp
        ((h0.2.2.1 _).comp z (inverseSmooth h0.2.1 (hk hz)))
      have hfin : ContDiffAt ℝ (↑(k+1 : ℕ)) (F s ∘ e) z := hsm.of_le (by simp)
      exact (hfin.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)).continuousAt.continuousWithinAt
    obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hd
    have hcont : Continuous (gronwallBound D L B) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gronwallBound D L B x).continuousAt
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T-s)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨C,fun t ht z hz => ?_⟩
    let u := fun r => iteratedFDeriv ℝ k (F r ∘ e) z
    have hu (r) (hr : r ∈ Ico s T) : HasDerivAt u (deriv u r) r ∧
        ‖deriv u r‖ ≤ L * ‖u r‖ + B := by
      obtain ⟨d,hd',hb⟩ := h z hz r hr
      have he : deriv u r = d := hd'.deriv
      rw [he]
      exact ⟨hd',hb⟩
    have hsub : Icc s t ⊆ Ico s T := fun r hr => ⟨hr.1,hr.2.trans_lt ht.2⟩
    have hc' : ContinuousOn u (Icc s t) :=
      fun r hr => (hu r (hsub hr)).1.continuousAt.continuousWithinAt
    have hsub' : Ico s t ⊆ Ico s T := Ico_subset_Ico_right ht.2.le
    have he := norm_le_gronwallBound_of_norm_deriv_right_le hc'
      (fun r hr => (hu r (hsub' hr)).1.hasDerivWithinAt)
      (hD z hz) (fun r hr => (hu r (hsub' hr)).2) t ⟨ht.1,le_rfl⟩
    exact he.trans ((Real.le_norm_self _).trans (hC _ ⟨sub_nonneg.mpr ht.1,
      sub_le_sub ht.2.le le_rfl⟩))
  · exact ⟨0,fun t ht => (hst (ht.1.trans_lt ht.2)).elim⟩


/- All the time estimates below take place at positive times strictly below T.
The mixed derivative lemma for functions on a product is iterated with the
codomain generalized to spaces of continuous linear maps. -/
section Mixed
open private mixed from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {t : ℝ} {z : E}

private lemma spaceSmooth {u : ℝ × E → G} (hu : ContDiffAt ℝ ∞ u (t,z)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (fun y => u (q.1,y)) q.2) (t,z) := by
  have h := smoothSpatialDerivative (mem_univ t) uniqueDiffOn_univ
    (hu.contDiffWithinAt (s := univ ×ˢ univ))
  simpa only [univ_prod_univ,contDiffWithinAt_univ] using h

private lemma timeSpace {u : ℝ × E → G} (hu : ContDiffAt ℝ ∞ u (t,z))
    {V : E → G} (hv : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s => u (s,y)) (V y) t) :
    HasDerivAt (fun s => fderiv ℝ (fun y => u (s,y)) z) (fderiv ℝ V z) t := by
  classical
  let U := fun q : ℝ × E => if HasDerivAt (fun s => u (s,q.2)) (V q.2) t then u q else q.1 • V q.2
  have heq : U =ᶠ[𝓝 (t,z)] u := by
    filter_upwards [continuousAt_snd.tendsto.eventually hv] with q hq
    exact if_pos hq
  have hU := hu.congr_of_eventuallyEq heq
  have hV (y : E) : HasDerivWithinAt (fun s => U (s,y)) (V y) univ t := by
    by_cases h : HasDerivAt (fun s => u (s,y)) (V y) t
    · simpa [U,h] using h.hasDerivWithinAt (s := univ)
    · simpa [U,h] using ((hasDerivAt_id' t).smul_const (V y)).hasDerivWithinAt (s := univ)
  have h := mixed (I := univ) ordConnected_univ Set.nontrivial_univ
    (mem_univ t) ((hU.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).contDiffWithinAt) V hV
  have hd : DifferentiableAt ℝ (fun s => fderiv ℝ (fun y => u (s,y)) z) t :=
    ((spaceSmooth hu).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  convert hd.hasDerivAt using 1
  ext v
  have he := hd.hasDerivAt.clm_apply (hasDerivAt_const t v)
  have eq (s : ℝ) : fderiv ℝ (fun y => U (s,y)) z = fderiv ℝ (fun y => u (s,y)) z :=
    Filter.EventuallyEq.fderiv_eq (hv.mono fun y hy => if_pos hy)
  have h' := hasDerivWithinAt_univ.mp (h.2.1 v)
  simp only [eq] at h'
  simpa using h'.unique he

lemma timeIterated {u : ℝ × E → G} {V : E → G}
    (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u (t,y))
    (hv : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s => u (s,y)) (V y) t) (k : ℕ) :
    HasDerivAt (fun s => iteratedFDeriv ℝ k (fun y => u (s,y)) z)
      (iteratedFDeriv ℝ k V z) t := by
  induction k generalizing G with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      ).comp_hasDerivAt t hv.self_of_nhds
  | succ k ih =>
    let U := fun q : ℝ × E => fderiv ℝ (fun y => u (q.1,y)) q.2
    have hs : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U (t,y) := hu.mono fun _ h => spaceSmooth h
    have hd : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s => U (s,y)) (fderiv ℝ V y) t :=
      (hu.and hv.eventually_nhds).mono fun _ h => timeSpace h.1 h.2
    have hi := ih hs hd
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact ((continuousMultilinearCurryRightEquiv' ℝ k E G).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      ).comp_hasDerivAt t hi

end Mixed

lemma chartTime (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {a : M} {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) (k : ℕ) :
    let e := (extChartAt M.model a).symm
    HasDerivAt (fun s => iteratedFDeriv ℝ k (F s ∘ e) z)
      (iteratedFDeriv ℝ k (meanVector (F t) ∘ e) z) t := by
  let e := (extChartAt M.model a).symm
  have hI := Ico_mem_nhds ht.1 ht.2
  refine timeIterated (u := fun q => F q.1 (e q.2)) ?_
    (Eventually.of_forall fun y => (hp t ⟨ht.1.le,ht.2⟩ (e y)).hasDerivAt hI) k
  filter_upwards [(targetOpen hf.1.2 a).mem_nhds hz] with y hy
  have h : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun q : ℝ × Model M => (q.1,e q.2)) (t,y) :=
    contMDiffAt_fst.prodMk ((inverseSmooth hf.1.2 hy).comp (f := Prod.snd) (t,y) contMDiffAt_snd)
  have h' := (hf.2.2.2.1 (t,e y) ⟨⟨ht.1.le,ht.2⟩,trivial⟩).contMDiffAt
    (prod_mem_nhds hI univ_mem)
  apply contMDiffAt_iff_contDiffAt.mp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h'.comp (t,y) h

section Control
variable {ι E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {z : ι → E} {k : ℕ} {f : ι → E → G} {h : ι → E → H}

/-- Uniform bounds on jets at a family of base points. No common domain of
smoothness or radius for the representatives of the germs is required. -/
structure Control (z : ι → E) (k : ℕ) (f : ι → E → G) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (f i) (z i)
  bound : ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖iteratedFDeriv ℝ j (f i) (z i)‖ ≤ C

lemma Control.congr (hf : Control z k f) {g : ι → E → G}
    (he : ∀ i, g i =ᶠ[𝓝 (z i)] f i) : Control z k g := by
  refine ⟨fun i => (hf.smooth i).congr_of_eventuallyEq (he i),fun j hj => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound j hj
  exact ⟨C,hC,fun i => ((he i).iteratedFDeriv ℝ j).self_of_nhds ▸ h i⟩

lemma Control.lower (hf : Control z (k+1) f) : Control z k f :=
  ⟨hf.smooth,fun j hj => hf.bound j (Nat.le_succ_of_le hj)⟩

lemma Control.derivative (hf : Control z (k+1) f) :
    Control z k (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i => (hf.smooth i).fderiv_right (by simp),fun j hj => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound (j+1) (Nat.succ_le_succ hj)
  exact ⟨C,hC,fun i => by rw [norm_iteratedFDeriv_fderiv]; exact h i⟩

lemma Control.step (hf : Control z 0 f)
    (hd : Control z k (fun i => fderiv ℝ (f i))) : Control z (k+1) f := by
  refine ⟨hf.smooth,fun j hj => ?_⟩
  cases j with
  | zero => exact hf.bound 0 le_rfl
  | succ j =>
    obtain ⟨C,hC,h⟩ := hd.bound j (Nat.le_of_succ_le_succ hj)
    exact ⟨C,hC,fun i => by rw [← norm_iteratedFDeriv_fderiv]; exact h i⟩

lemma Control.pair (hf : Control z k f) (hh : Control z k h) :
    Control z k (fun i p => (f i p,h i p)) := by
  refine ⟨fun i => (hf.smooth i).prodMk (hh.smooth i),fun j hj => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.bound j hj
  obtain ⟨B,hB,hb⟩ := hh.bound j hj
  refine ⟨max A B,le_max_of_le_left hA,fun i => ?_⟩
  rw [iteratedFDeriv_prodMk (hf.smooth i) (hh.smooth i) (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left hA)
  intro v
  rw [ContinuousMultilinearMap.prod_apply,Prod.norm_def]
  exact max_le (((iteratedFDeriv ℝ j (f i) (z i)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((ha i).trans (le_max_left _ _)) (by positivity)))
    (((iteratedFDeriv ℝ j (h i) (z i)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hb i).trans (le_max_right _ _)) (by positivity)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

lemma Control.post (hf : Control z k f) {P : G → H} (hp : ContDiff ℝ ∞ P) :
    Control z k (fun i => P ∘ f i) := by
  induction k generalizing G H with
  | zero =>
    refine ⟨fun i => hp.contDiffAt.comp _ (hf.smooth i),fun j hj => ?_⟩
    obtain ⟨B,_,hb⟩ := hf.bound 0 le_rfl
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : G) B).exists_bound_of_continuousOn
      hp.continuous.continuousOn
    obtain rfl := Nat.eq_zero_of_le_zero hj
    refine ⟨max C 0,le_max_right _ _,fun i => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (hC _ (by simpa [Metric.mem_closedBall] using hb i)).trans (le_max_left _ _)
  | succ k ih =>
    have h0 := ih hf.lower hp
    refine Control.step ⟨h0.smooth,fun j hj => h0.bound j (by omega)⟩ ?_
    let Q := fun w : G × (E →L[ℝ] G) => (fderiv ℝ P w.1).comp w.2
    have hq : ContDiff ℝ ∞ Q :=
      ((hp.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp contDiff_snd
    apply (ih (hf.lower.pair hf.derivative) hq).congr
    intro i
    filter_upwards [((hf.smooth i).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually
      (by simp)] with x hx
    exact fderiv_comp x (hp.differentiable (by simp) _) (hx.differentiableAt (by simp))

end Control

section Growth
variable {ι E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {z : ι → E} {k : ℕ} {f : ι → E → G}

lemma Control.growth (hf : Control z k f) {Q : ι → E → G →L[ℝ] H}
    (hq : Control z k Q) {V : ι → E → H}
    (he : ∀ i, fderiv ℝ (V i) =ᶠ[𝓝 (z i)] fun p => (Q i p).comp (fderiv ℝ (f i) p)) :
    ∃ C : ℝ, ∀ i, ‖iteratedFDeriv ℝ (k+1) (V i) (z i)‖ ≤
      C * ‖iteratedFDeriv ℝ (k+1) (f i) (z i)‖ + C := by
  classical
  have hq' (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ (j ≤ k → ∀ i, ‖iteratedFDeriv ℝ j (Q i) (z i)‖ ≤ A) := by
    by_cases hj : j ≤ k
    · obtain ⟨A,ha,h⟩ := hq.bound j hj
      exact ⟨A,ha,fun _ => h⟩
    exact ⟨0,le_rfl,fun h => (hj h).elim⟩
  let R := fun i => ‖iteratedFDeriv ℝ (k+1) (f i) (z i)‖
  have hr (i) : 0 ≤ R i := norm_nonneg _
  have hf' (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ (j ≤ k → ∀ i,
      ‖iteratedFDeriv ℝ j (fderiv ℝ (f i)) (z i)‖ ≤ B * (R i + 1)) := by
    by_cases hj : j < k
    · obtain ⟨B,hb,h⟩ := hf.bound (j+1) hj
      refine ⟨B,hb,fun _ i => ?_⟩
      rw [norm_iteratedFDeriv_fderiv,mul_add,mul_one]
      exact (h i).trans (le_add_of_nonneg_left (mul_nonneg hb (hr i)))
    refine ⟨1,zero_le_one,fun hj' i => ?_⟩
    obtain rfl := le_antisymm hj' (le_of_not_gt hj)
    rw [norm_iteratedFDeriv_fderiv,one_mul]
    exact le_add_of_nonneg_right zero_le_one
  choose A hA ha using hq'
  choose B hB hb using hf'
  let L := ContinuousLinearMap.compL ℝ E G H
  refine ⟨∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (k-j),fun i => ?_⟩
  obtain ⟨U,hu,hs⟩ := (hq.smooth i).contDiffOn (m := k) (by simp) (by simp)
  obtain ⟨W,hw,hd⟩ := ((hf.smooth i).fderiv_right (m := ∞) (by simp)).contDiffOn
    (m := k) (by simp) (by simp)
  obtain ⟨S,hsub,ho,hz⟩ := mem_nhds_iff.mp (inter_mem hu hw)
  have hx := L.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hs.mono (hsub.trans inter_subset_left)) (hd.mono (hsub.trans inter_subset_right))
    ho.uniqueDiffOn hz (n := k) le_rfl (ContinuousLinearMap.norm_compL_le ℝ E G H)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hz] at hx
  rw [← norm_iteratedFDeriv_fderiv,((he i).iteratedFDeriv ℝ k).self_of_nhds]
  refine hx.trans ?_
  have alg (c r : ℝ) : c * r + c = c * (r+1) := by ring
  rw [alg,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_assoc _ (B _)]
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha j hj' i) (by positivity))
    (hb _ (Nat.sub_le _ _) i) (by positivity) (mul_nonneg (by positivity) (hA _))

end Growth

section Coefficients

def shapeOp (A : Arr m 2) : Ambient m →L[ℝ] Ambient m :=
  -((InnerProductSpace.toDual ℝ (Ambient m)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((continuousMultilinearCurryFin1 ℝ (Ambient m) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      A.curryLeft))

lemma shapeInner (A : Arr m 2) (u v : Ambient m) :
    ⟪shapeOp A u,v⟫_ℝ = - A ![u,v] := by
  unfold shapeOp
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,inner_neg_left]
  rw [show ∀ b : Ambient m →L[ℝ] ℝ,
    ⟪(InnerProductSpace.toDual ℝ (Ambient m)).symm.toContinuousLinearEquiv.toContinuousLinearMap b,v⟫_ℝ =
      b v from fun b => InnerProductSpace.toDual_symm_apply]
  congr 1
  change A (Fin.cons u (Fin.snoc 0 v)) = A _
  apply congrArg A
  funext j
  fin_cases j <;> rfl

def curryOp (m k : ℕ) : Arr m (k+1) →L[ℝ] Ambient m →L[ℝ] Arr m k :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Ambient m) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

lemma smoothCurry (m k : ℕ) : ContDiff ℝ ∞ (curryOp m k) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Arr m (k+1)) (F := Ambient m →L[ℝ] Arr m k) (curryOp m k)

set_option maxHeartbeats 800000 in
lemma smoothShape : ContDiff ℝ ∞ (shapeOp (m := m)) := by
  let R := (InnerProductSpace.toDual ℝ (Ambient m)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (continuousMultilinearCurryFin1 ℝ (Ambient m) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun A => -(R.comp (C.comp (curryOp m 1 A))))
  apply ContDiff.neg
  apply ContDiff.clm_comp contDiff_const
  apply ContDiff.clm_comp contDiff_const
  exact smoothCurry m 1

def restrictPair (m k : ℕ) (p : Ambient m × Arr m k) := restrictArr p.1 p.2

def jetOp {k : ℕ} (n : Ambient m) (B : Arr m 2) (A : Arr m k) (D : Arr m (k+1)) :
    Ambient m →L[ℝ] Arr m k :=
  curryOp m k D + (fderiv ℝ (restrictPair m k) (n,A)).comp ((ContinuousLinearMap.inl ℝ (Ambient m) (Arr m k)).comp (shapeOp B))

set_option maxHeartbeats 800000 in
lemma smoothJetOp (m k : ℕ) :
    ContDiff ℝ ∞ (fun p : (Ambient m × Arr m 2) × (Arr m k × Arr m (k+1)) =>
      jetOp p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hr : ContDiff ℝ ∞ (restrictPair m k) := smoothRestrict k
  unfold jetOp
  apply ContDiff.add
  · exact (smoothCurry m k).comp contDiff_snd.snd
  apply ContDiff.clm_comp
  · exact (hr.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.fst.prodMk contDiff_snd.fst)
  apply ContDiff.clm_comp contDiff_const
  exact smoothShape.comp contDiff_fst.snd

end Coefficients

lemma restrictSecond {k : ℕ} (n : Ambient m) (A B : Arr m k) :
    fderiv ℝ (restrictPair m k) (n,A) (0,B) = restrictArr n B := by
  let L : Arr m k →L[ℝ] Arr m k :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ => proj n
  have hs : ContDiff ℝ ∞ (restrictPair m k) := smoothRestrict k
  have hd := (hs.differentiable (by simp) (n,A)).hasFDerivAt.comp A
    ((hasFDerivAt_const (𝕜 := ℝ) n A).prodMk (hasFDerivAt_id A))
  have he := hd.unique (L.hasFDerivAt (x := A))
  exact DFunLike.congr_fun he B

lemma differentiateRestriction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {n : E → Ambient m} {A : E → Arr m k} {z : E}
    (hn : DifferentiableAt ℝ n z) (ha : DifferentiableAt ℝ A z)
    (ht : ∀ᶠ p in 𝓝 z, Tangential (n p) (A p)) (w : E) :
    fderiv ℝ A z w = restrictArr (n z) (fderiv ℝ A z w) +
      fderiv ℝ (restrictPair m k) (n z,A z) (fderiv ℝ n z w,0) := by
  have he : A =ᶠ[𝓝 z] restrictPair m k ∘ (fun p => (n p,A p)) := by
    filter_upwards [ht] with p hp
    ext V
    exact (hp V).symm
  have hs : ContDiff ℝ ∞ (restrictPair m k) := smoothRestrict k
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hs.differentiable (by simp) _) (hn.prodMk ha),
    hn.fderiv_prodMk ha] at h
  have h' := DFunLike.congr_fun h w
  change _ = fderiv ℝ (restrictPair m k) (n z,A z)
    (fderiv ℝ n z w,fderiv ℝ A z w) at h'
  rw [← restrictSecond,← map_add]
  simpa using h'

section Geometric
variable {x : M} {G : RiemannianMetric M} {f : M → Ambient m} {n : Ambient m}

lemma projOrtho (hn : ‖n‖ = 1) (v : Ambient m) : ⟪n,proj n v⟫_ℝ = 0 := by
  rw [proj_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

lemma uniqueTangential {k : ℕ} (h : hypersurface f) (hn : unitNormal f x n)
    (hg : ∀ u v, G.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    {A B : Arr m k} (ha : Tangential n A) (hb : Tangential n B)
    (he : ∀ V : Fin k → Tangent M x,
      A (fun i => differential f x (V i)) = B (fun i => differential f x (V i))) :
    A = B := by
  ext V
  rw [← ha,← hb V]
  choose v hv using fun i => tangentRange h hn hg _ (projOrtho hn.1 (V i))
  simpa only [hv] using he v

lemma projectedJet {k : ℕ} {t : ℝ} {N : M → Ambient m} {A : M → Arr m (2+k)}
    {B : Arr m (2+(k+1))} (hf : smoothMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    (hg : Induced F (Ico 0 T) g) (hn : unitNormal (F t) x (N x))
    (ha : MDifferentiableAt M.model 𝓘(ℝ,Arr m (2+k)) A x)
    (hta : Tangential (N x) (A x)) (htb : Tangential (N x) B)
    (he : ∀ᶠ y in 𝓝 x, ∀ V, jet (g t) (F t) N k y V = A y (fun i => differential (F t) y (V i)))
    (hb : ∀ V, jet (g t) (F t) N (k+1) x V = B (fun i => differential (F t) x (V i)))
    (D : Ambient m →L[ℝ] Arr m (2+k))
    (hd : ∀ v, D (differential (F t) x v) = mfderiv M.model 𝓘(ℝ,Arr m (2+k)) A x v)
    (u : Tangent M x) :
    restrictArr (N x) (D (differential (F t) x u)) =
      curryOp m (2+k) B (differential (F t) x u) := by
  have eq : B = restrictArr (N x) (nextArr D) := by
    apply uniqueTangential (hf.2.2.2 t ht).1 hn (hg t ht x) htb (tangential hn.1 _)
    intro V
    rw [← hb,jet]
    exact covRep (hf.2.2.2 t ht).1 (sliceRep hf ht x) (hg t ht) hn ha hta he D hd V
  rw [eq]
  ext V
  change D _ (proj (N x) ∘ V) = nextArr D
    (proj (N x) ∘ Fin.cons (differential (F t) x u) V)
  rw [Fin.comp_cons,proj_push hn]
  rfl

lemma pullDerivative {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a : M} {z : Model M} (hb : M.model.boundary M = ∅)
    (hz : z ∈ (extChartAt M.model a).target) {A : M → B}
    (ha : MDifferentiableAt M.model 𝓘(ℝ,B) A ((extChartAt M.model a).symm z))
    (w : Model M) :
    let e := (extChartAt M.model a).symm
    fderiv ℝ (A ∘ e) z w = mfderiv M.model 𝓘(ℝ,B) A (e z)
      (mfderiv 𝓘(ℝ,Model M) M.model e z w) := by
  have h := mfderiv_comp z ha ((inverseSmooth hb hz).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h (show TangentSpace 𝓘(ℝ,Model M) z from w)

lemma normalFormula {t : ℝ} (hf : smoothMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    (hg : Induced F (Ico 0 T) g) {a : M} {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target)
    {N : Model M → Ambient m} (hn : ContDiffAt ℝ 1 N z)
    (hu : ∀ᶠ p in 𝓝 z, unitNormal (F t) ((extChartAt M.model a).symm p) (N p))
    {A : Arr m 2} (ha : Tangential (N z) A)
    (he : let x := (extChartAt M.model a).symm z
          ∀ u v, flowSecondForm (F t) x (N z) u v =
            A ![differential (F t) x u,differential (F t) x v]) :
    fderiv ℝ N z = (shapeOp A).comp
      (fderiv ℝ (F t ∘ (extChartAt M.model a).symm) z) := by
  let e := (extChartAt M.model a).symm
  let x := e z
  have hft := (hf.2.2.2 t ht).1
  have hN : unitNormal (F t) x (N z) := hu.self_of_nhds
  ext1 w
  let u : Tangent M x := mfderiv 𝓘(ℝ,Model M) M.model e z w
  have hw : fderiv ℝ (F t ∘ e) z w = differential (F t) x u := chartPush hft hz w
  apply ext_inner_right ℝ
  intro b
  obtain ⟨v,hv⟩ := tangentRange hft hN (hg t ht x) _ (projOrtho hN.1 b)
  have hp : ⟪fderiv ℝ N z w,proj (N z) b⟫_ℝ = ⟪fderiv ℝ N z w,b⟫_ℝ := by
    rw [proj_apply,inner_sub_right,real_inner_smul_right,real_inner_comm (N z),
      normalOrthogonal hn hu w,mul_zero,sub_zero]
  have hk : -⟪fderiv ℝ N z w,differential (F t) x v⟫_ℝ =
      flowSecondForm (F t) x (N z) u v := chartWeingarten hf ht hz hn hu w v
  rw [he u v,hv,hp] at hk
  rw [ContinuousLinearMap.comp_apply,shapeInner,hw,← neg_eq_iff_eq_neg,hk]
  rw [← ha ![differential (F t) x u,b]]
  apply congrArg A
  funext i
  fin_cases i
  · exact (proj_push hN u).symm
  · rfl

end Geometric

def velocity (w : Ambient m × Arr m 2) :=
  (∑ i, w.2 ![orth m i,orth m i]) • w.1

lemma smoothVelocity (m : ℕ) : ContDiff ℝ ∞ (velocity (m := m)) := by
  have h : ContDiff ℝ ∞ (fun w : Ambient m × Arr m 2 => ∑ i, w.2 ![orth m i,orth m i]) := by
    apply ContDiff.sum
    intro i _
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Ambient m) ℝ ![orth m i,orth m i]
    exact L.contDiff.comp contDiff_snd
  exact h.smul contDiff_fst

section Local
variable {t : ℝ} {a : M} {z : Model M} {N : ℝ → M → Ambient m}

lemma sliceGerm {P : ℝ × M → Prop} {x : M} (ht : t ∈ Ico 0 T)
    (h : ∀ᶠ q in 𝓝[Ico 0 T ×ˢ univ] (t,x), P q) :
    ∀ᶠ y in 𝓝 x, P (t,y) := by
  have he : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝[Ico 0 T ×ˢ univ] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  exact he.eventually h

lemma sliceSmooth {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {A : ℝ → M → B} (ht : t ∈ Ico 0 T) (hb : M.model.boundary M = ∅)
    (hz : z ∈ (extChartAt M.model a).target)
    (h : Reg (Ico 0 T) t ((extChartAt M.model a).symm z) A) :
    ContDiffAt ℝ ∞ (A t ∘ (extChartAt M.model a).symm) z := by
  let e := (extChartAt M.model a).symm
  have he : ContMDiffAt 𝓘(ℝ,Model M) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun p => (t,e p)) z := contMDiffAt_const.prodMk (inverseSmooth hb hz)
  apply contMDiffAt_iff_contDiffAt.mp
  exact (h.comp z he.contMDiffWithinAt (s := univ) (by intro p _; exact ⟨ht,trivial⟩)).contMDiffAt univ_mem

lemma jetZeroEval {f : M → Ambient m} {x : M} {G : RiemannianMetric M}
    {n : M → Ambient m} {A : Arr m 2}
    (he : ∀ V, jet G f n 0 x V = A (fun i => differential f x (V i)))
    (u v : Tangent M x) : flowSecondForm f x (n x) u v =
      A ![differential f x u,differential f x v] := by
  refine (he ![u,v]).trans ?_
  apply congrArg A
  funext i
  fin_cases i <;> rfl

lemma velocityEq (hf : smoothMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (ht : t ∈ Ico 0 T) (hg : Induced F (Ico 0 T) g)
    {x : M} (hn : unitNormal (F t) x (N t x)) {A : Arr m 2}
    (ha : Tangential (N t x) A)
    (he : ∀ V, jet (g t) (F t) (N t) 0 x V = A (fun i => differential (F t) x (V i))) :
    meanVector (F t) x = velocity (N t x,A) := by
  have hG : gram (g t) x (basis x) = inducedGram (F t) x (basis x) := by
    ext i j
    exact hg t ht x _ _
  rw [meanEq hf hp ht hn]
  unfold velocity
  dsimp only
  rw [← traceAmbient (hf.2.2.2 t ht).1 hn (hg t ht x) A ha,traceMetric,hG]
  simp only [scalarMean,jetZeroEval he]

structure LocalData (F : ℝ → M → Ambient m) (g : ℝ → RiemannianMetric M)
    (T t : ℝ) (a : M) (z : Model M) where
  N : ℝ → M → Ambient m
  A : ∀ k, ℝ → M → Arr m (2+k)
  normal : LocalNormal F (Ico 0 T) t ((extChartAt M.model a).symm z) N
  reg : ∀ k, Reg (Ico 0 T) t ((extChartAt M.model a).symm z) (A k)
  represents : ∀ k, ∀ᶠ x in 𝓝 ((extChartAt M.model a).symm z),
    Tangential (N t x) (A k t x) ∧
      ∀ V, jet (g t) (F t) (N t) k x V = A k t x (fun i => differential (F t) x (V i))

lemma localDataExists (hf : closedMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T) (a : M) (z : Model M) :
    Nonempty (LocalData F g T t a z) := by
  obtain ⟨N,hn⟩ := (hy t ht ((extChartAt M.model a).symm z)).1
  choose A ha he using jetRep hf.2 ht hg hn
  exact ⟨⟨N,A,hn,ha,fun k => sliceGerm ht (he k)⟩⟩

namespace LocalData
variable (d : LocalData F g T t a z)
def normalField := d.N t ∘ (extChartAt M.model a).symm
def tensor (k : ℕ) := d.A k t ∘ (extChartAt M.model a).symm

lemma unit (ht : t ∈ Ico 0 T) (hb : M.model.boundary M = ∅)
    (hz : z ∈ (extChartAt M.model a).target) :
    ∀ᶠ p in 𝓝 z, unitNormal (F t) ((extChartAt M.model a).symm p) (d.normalField p) :=
  (inverseSmooth hb hz).continuousAt.tendsto.eventually (sliceGerm ht d.normal.2)

lemma dNormal (hf : closedMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    (hg : Induced F (Ico 0 T) g) (hz : z ∈ (extChartAt M.model a).target) :
    fderiv ℝ d.normalField =ᶠ[𝓝 z] fun p => (shapeOp (d.tensor 0 p)).comp
      (fderiv ℝ (F t ∘ (extChartAt M.model a).symm) p) := by
  have hs : ContDiffAt ℝ ∞ d.normalField z := sliceSmooth ht hf.1.2 hz d.normal.1
  filter_upwards [(targetOpen hf.1.2 a).mem_nhds hz,(d.unit ht hf.1.2 hz).eventually_nhds,
    ((hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
    (inverseSmooth hf.1.2 hz).continuousAt.tendsto.eventually (d.represents 0)]
    with p hpt hu hn he
  exact normalFormula hf.2 ht hg hpt hn hu he.1 (jetZeroEval he.2)

lemma velocityGerm (hf : closedMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    (hg : Induced F (Ico 0 T) g) (hp : normalParametrization (Ico 0 T) F)
    (hz : z ∈ (extChartAt M.model a).target) :
    meanVector (F t) ∘ (extChartAt M.model a).symm =ᶠ[𝓝 z]
      fun p => velocity (d.normalField p,d.tensor 0 p) := by
  filter_upwards [d.unit ht hf.1.2 hz,
    (inverseSmooth hf.1.2 hz).continuousAt.tendsto.eventually (d.represents 0)]
    with p hu he
  exact velocityEq (N := d.N) hf.2 hp ht hg hu he.1 he.2

set_option maxHeartbeats 1000000 in
lemma dTensor (hf : closedMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    (hg : Induced F (Ico 0 T) g) (hz : z ∈ (extChartAt M.model a).target) (k : ℕ) :
    fderiv ℝ (d.tensor k) =ᶠ[𝓝 z] fun p =>
      (jetOp (k := 2+k) (d.normalField p) (d.tensor 0 p) (d.tensor k p) (d.tensor (k+1) p)).comp
        (fderiv ℝ (F t ∘ (extChartAt M.model a).symm) p) := by
  let e := (extChartAt M.model a).symm
  obtain ⟨D,_,hd⟩ := ambientDerivative hf.2 ht d.normal (d.reg k)
  have hc := (inverseSmooth hf.1.2 hz).continuousAt.tendsto
  have hn : ContDiffAt ℝ ∞ d.normalField z := sliceSmooth ht hf.1.2 hz d.normal.1
  have hA : ContDiffAt ℝ ∞ (d.tensor k) z := sliceSmooth ht hf.1.2 hz (d.reg k)
  have htan : ∀ᶠ p in 𝓝 z, Tangential (d.normalField p) (d.tensor k p) :=
    (hc.eventually (d.represents k)).mono fun _ h => h.1
  filter_upwards [(targetOpen hf.1.2 a).mem_nhds hz,d.unit ht hf.1.2 hz,
    d.dNormal hf ht hg hz,htan.eventually_nhds,
    (hn.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    (hA.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    hc.eventually (sliceGerm ht hd),hc.eventually (d.represents k).eventually_nhds,
    hc.eventually (d.represents (k+1))] with p hpt hu hN hta hn' ha' hD he hb
  ext1 w
  let u : Tangent M (e p) := mfderiv 𝓘(ℝ,Model M) M.model e p w
  have hpush : fderiv ℝ (F t ∘ e) p w = differential (F t) (e p) u :=
    chartPush (hf.2.2.2.2 t ht).1 hpt w
  have hder : fderiv ℝ (d.tensor k) p w = D t (e p) (differential (F t) (e p) u) :=
    (pullDerivative hf.1.2 hpt hD.1 w).trans (hD.2.2 u).symm
  have hproj := projectedJet (k := k) (N := d.N t) (A := d.A k t)
    (B := d.A (k+1) t (e p)) hf.2 ht hg hu hD.1 hta.self_of_nhds hb.1
    (he.mono fun _ h => h.2) hb.2 (D t (e p)) hD.2.2 u
  rw [differentiateRestriction (hn'.differentiableAt (by simp))
    (ha'.differentiableAt (by simp)) hta w,hder,hN]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hpush]
  exact congrArg (· + fderiv ℝ (restrictPair m (2+k)) (d.normalField p,d.tensor k p)
    (shapeOp (d.tensor 0 p) (differential (F t) (e p) u),0)) hproj

end LocalData
end Local

private theorem finiteArr (m k : ℕ) : FiniteDimensional ℝ (Arr m k) := by
  induction k with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ (Ambient m) ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ k ih =>
    letI := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Ambient m) ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

attribute [local instance] finiteArr

section Velocity
variable {E G H B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma smoothProdCLM : ContDiff ℝ ∞ (fun w : (E →L[ℝ] G) × (E →L[ℝ] H) => w.1.prod w.2) := by
  have he : (fun w : (E →L[ℝ] G) × (E →L[ℝ] H) => w.1.prod w.2) =
      fun w => (ContinuousLinearMap.inl ℝ G H).comp w.1 + (ContinuousLinearMap.inr ℝ G H).comp w.2 := by
    funext w
    ext x <;> simp
  rw [he]
  apply ContDiff.add
  · exact contDiff_const.clm_comp contDiff_fst
  · exact contDiff_const.clm_comp contDiff_snd

variable {ι : Type} {z : ι → E} {k : ℕ}

lemma Control.composeMaps [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ B]
    {A : ι → E → H →L[ℝ] B} {D : ι → E → G →L[ℝ] H}
    (ha : Control z k A) (hd : Control z k D) :
    Control z k (fun i x => (A i x).comp (D i x)) := by
  have h : ContDiff ℝ ∞ (fun p : (H →L[ℝ] B) × (G →L[ℝ] H) => p.1.comp p.2) :=
    contDiff_fst.clm_comp contDiff_snd
  exact (ha.pair hd).post h

lemma dVelocity {z : E} {n : E → Ambient m} {A : E → Arr m 2} {f V : E → Ambient m}
    {S : E → Ambient m →L[ℝ] Ambient m} {J : E → Ambient m →L[ℝ] Arr m 2}
    (hn : ContDiffAt ℝ ∞ n z) (ha : ContDiffAt ℝ ∞ A z)
    (hs : fderiv ℝ n =ᶠ[𝓝 z] fun p => (S p).comp (fderiv ℝ f p))
    (hj : fderiv ℝ A =ᶠ[𝓝 z] fun p => (J p).comp (fderiv ℝ f p))
    (he : V =ᶠ[𝓝 z] fun p => velocity (n p,A p)) :
    fderiv ℝ V =ᶠ[𝓝 z] fun p =>
      ((fderiv ℝ velocity (n p,A p)).comp ((S p).prod (J p))).comp (fderiv ℝ f p) := by
  filter_upwards [he.eventually_nhds,hs,hj,
    (hn.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    (ha.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with x hx hs' hj' hn' ha'
  have eq : V =ᶠ[𝓝 x] velocity ∘ (fun p => (n p,A p)) := hx
  have dn := hn'.differentiableAt (by simp)
  have da := ha'.differentiableAt (by simp)
  rw [eq.fderiv_eq,fderiv_comp x ((smoothVelocity m).differentiable (by simp) _) (dn.prodMk da),
    dn.fderiv_prodMk da,hs',hj']
  rfl

end Velocity

section Algebra
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {z : ι → E} {f n V : ι → E → Ambient m}
    {A : ∀ j, ι → E → Arr m (2+j)}

/-- The Weingarten and Gauss equations written using ambient tensors.
The derivative of each tensor factors through the differential of the
immersion. Its coefficient is a smooth function of the normal, second
fundamental form, current tensor and next covariant derivative. -/
structure SpatialSystem (z : ι → E) (f n V : ι → E → Ambient m)
    (A : ∀ j, ι → E → Arr m (2+j)) : Prop where
  normal : Control z 0 n
  tensor : ∀ j, Control z 0 (A j)
  weingarten : ∀ i, fderiv ℝ (n i) =ᶠ[𝓝 (z i)] fun p =>
    (shapeOp (A 0 i p)).comp (fderiv ℝ (f i) p)
  equation : ∀ j i, fderiv ℝ (A j i) =ᶠ[𝓝 (z i)] fun p =>
    (jetOp (k := 2+j) (n i p) (A 0 i p) (A j i p) (A (j+1) i p)).comp (fderiv ℝ (f i) p)
  speed : ∀ i, V i =ᶠ[𝓝 (z i)] fun p => velocity (n i p,A 0 i p)

set_option maxHeartbeats 1000000 in
lemma SpatialSystem.bounds (sys : SpatialSystem z f n V A) {k : ℕ}
    (hf : Control z k f) : Control z k n ∧ ∀ j, Control z k (A j) := by
  induction k with
  | zero => exact ⟨sys.normal,sys.tensor⟩
  | succ k ih =>
    obtain ⟨hn,ha⟩ := ih hf.lower
    constructor
    · apply sys.normal.step
      exact (((ha 0).post smoothShape).composeMaps hf.derivative).congr sys.weingarten
    intro j
    apply (sys.tensor j).step
    have h := ((hn.pair (ha 0)).pair ((ha j).pair (ha (j+1)))).post (smoothJetOp m (2+j))
    exact (h.composeMaps hf.derivative).congr (sys.equation j)

set_option maxHeartbeats 1000000 in
lemma SpatialSystem.growth (sys : SpatialSystem z f n V A) {k : ℕ}
    (hf : Control z k f) :
    ∃ C : ℝ, ∀ i, ‖iteratedFDeriv ℝ (k+1) (V i) (z i)‖ ≤
      C * ‖iteratedFDeriv ℝ (k+1) (f i) (z i)‖ + C := by
  obtain ⟨hn,ha⟩ := sys.bounds hf
  have h0 := hn.pair (ha 0)
  have hs := (ha 0).post smoothShape
  have hj := (h0.pair ((ha 0).pair (ha 1))).post (smoothJetOp m 2)
  have hq := (hs.pair hj).post (smoothProdCLM (E := Ambient m) (G := Ambient m) (H := Arr m 2))
  have hd := h0.post ((smoothVelocity m).fderiv_right (m := ∞) (by simp))
  apply hf.growth (hd.composeMaps hq)
  intro i
  exact dVelocity (hn.smooth i) ((ha 0).smooth i) (sys.weingarten i) (sys.equation 0 i) (sys.speed i)

end Algebra

section Application
variable {a : M} {K : Set (Model M)}

lemma normalNorm {t : ℝ} {z : Model M} (hf : closedMCF (Ico 0 T) F)
    (ht : t ∈ Ico 0 T) (hz : z ∈ (extChartAt M.model a).target)
    (d : LocalData F g T t a z) {N : Model M → Ambient m} (hn : ContDiffAt ℝ ∞ N z)
    (hu : ∀ᶠ p in 𝓝 z, unitNormal (F t) ((extChartAt M.model a).symm p) (N p)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k N z‖ = ‖iteratedFDeriv ℝ k d.normalField z‖ := by
  have hc : ContinuousAt d.normalField z := (sliceSmooth ht hf.1.2 hz d.normal.1).continuousAt
  have he : ∀ᶠ p in 𝓝 z, N p = d.normalField p ∨ N p = -d.normalField p := by
    filter_upwards [d.unit ht hf.1.2 hz,hu] with p hd hp
    exact normal_sign (hf.2.2.2.2 t ht).1 hd hp
  by_cases h : N z = d.normalField z
  · have hn' : N z ≠ (-d.normalField) z := by
      intro h'
      have hh := congrArg (fun v => ⟪N z,v⟫_ℝ) h'
      rw [Pi.neg_apply,← h,inner_neg_right,real_inner_self_eq_norm_sq,hu.self_of_nhds.1] at hh
      norm_num at hh
    have eq : N =ᶠ[𝓝 z] d.normalField := by
      filter_upwards [he,(hn.continuousAt.sub hc.neg).eventually_ne (sub_ne_zero.mpr hn')] with p hp hp'
      exact hp.resolve_right (sub_ne_zero.mp hp')
    rw [(eq.iteratedFDeriv ℝ k).self_of_nhds]
  · have eq : N =ᶠ[𝓝 z] -d.normalField := by
      filter_upwards [he,(hn.continuousAt.sub hc).eventually_ne (sub_ne_zero.mpr h)] with p hp hp'
      exact hp.resolve_left (sub_ne_zero.mp hp')
    rw [(eq.iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_neg_apply,norm_neg]

abbrev Samples (s T : ℝ) {E : Type} (K : Set E) := ↥(Ico s T) × ↥K

lemma spatialSystem (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T)
    (htail : ∀ k, Parabolic.TailBound (y k) s T) (hs : 0 < s)
    (hk : K ⊆ (extChartAt M.model a).target)
    (d : ∀ i : Samples s T K, LocalData F g T i.1.val a i.2.val) :
    SpatialSystem (fun i : Samples s T K => i.2.val)
      (fun i => F i.1.val ∘ (extChartAt M.model a).symm)
      (fun i => (d i).normalField)
      (fun i => meanVector (F i.1.val) ∘ (extChartAt M.model a).symm)
      (fun j i => (d i).tensor j) := by
  have ht (i : Samples s T K) : i.1.val ∈ Ico 0 T := ⟨hs.le.trans i.1.property.1,i.1.property.2⟩
  have hz (i : Samples s T K) := hk i.2.property
  refine ⟨⟨fun i => sliceSmooth (ht i) hf.1.2 (hz i) (d i).normal.1,?_⟩,
    fun j => ⟨fun i => sliceSmooth (ht i) hf.1.2 (hz i) ((d i).reg j),?_⟩,
    fun i => (d i).dNormal hf (ht i) hg (hz i),
    fun j i => (d i).dTensor hf (ht i) hg (hz i) j,
    fun i => (d i).velocityGerm hf (ht i) hg hp (hz i)⟩
  · intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    refine ⟨1,zero_le_one,fun i => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact ((d i).unit (ht i) hf.1.2 (hz i)).self_of_nhds.1.le
  · intro k hk'
    obtain rfl := Nat.eq_zero_of_le_zero hk'
    obtain ⟨C,hC,h⟩ := ambientBound hf hg hy j (htail j) hs
    refine ⟨C,hC,fun i => ?_⟩
    let x := (extChartAt M.model a).symm i.2.val
    obtain ⟨B,hB,hb,he⟩ := h _ i.1.property x _ (d i).normal
    obtain ⟨ha,hj⟩ := ((d i).represents j).self_of_nhds
    have eq := uniqueTangential (hf.2.2.2.2 _ (ht i)).1
      (((d i).unit (ht i) hf.1.2 (hz i)).self_of_nhds) (hg _ (ht i) x) ha hb
      (fun V => (hj V).symm.trans (he V))
    rw [norm_iteratedFDeriv_zero]
    exact (congrArg norm eq).trans_le hB

/-- The order k estimates bound the coefficients of the spatial derivative
of the velocity through order k. The sole order k+1 factor in Leibniz's rule
is then linear in the order k+1 derivative of the immersion. -/
lemma immersionControl (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F g y T)
    (htail : ∀ k, Parabolic.TailBound (y k) s T) (hs : 0 < s)
    (hc : IsCompact K) (hk : K ⊆ (extChartAt M.model a).target)
    (d : ∀ i : Samples s T K, LocalData F g T i.1.val a i.2.val) (k : ℕ) :
    Control (fun i : Samples s T K => i.2.val) k
      (fun i => F i.1.val ∘ (extChartAt M.model a).symm) := by
  have sys := spatialSystem hf hp hg hy htail hs hk d
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := positionBound hf hp hg hy (htail 0) hs
    refine ⟨fun i => ?_,fun j hj => ?_⟩
    · have h := (hf.2.2.2.2 i.1.val ⟨hs.le.trans i.1.property.1,i.1.property.2⟩).1
      exact contMDiffAt_iff_contDiffAt.mp
        ((h.2.2.1 _).comp _ (inverseSmooth hf.1.2 (hk i.2.property)))
    · obtain rfl := Nat.eq_zero_of_le_zero hj
      refine ⟨max C 0,le_max_right _ _,fun i => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      exact (hC _ i.1.property _).trans (le_max_left _ _)
  | succ k ih =>
    obtain ⟨C,hC⟩ := sys.growth ih
    have h : ∃ B : ℝ, ∀ t ∈ Ico s T, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ (k+1) (F t ∘ (extChartAt M.model a).symm) z‖ ≤ B := by
      apply chartGronwall hf hs a hc hk
      refine ⟨C,C,fun z hz t ht => ?_⟩
      exact ⟨_,chartTime hf hp ⟨hs.trans_le ht.1,ht.2⟩ (hk hz) (k+1),
        hC (⟨t,ht⟩,⟨z,hz⟩)⟩
    obtain ⟨B,hB⟩ := h
    refine ⟨ih.smooth,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · exact ⟨max B 0,le_max_right _ _,fun i =>
        (hB _ i.1.property _ i.2.property).trans (le_max_left _ _)⟩
    exact ih.bound j (Nat.le_of_lt_succ hlt)

end Application

theorem fixedBounds : Specs.IndexGeometry.GEO12.MeanFixedChartBounds.fixedBounds := by
  intro M m T F g y hf hp hg hy _ htail hm
  refine assemble hf hp hg hy (htail 0) hm ?_
  intro s hs a K hc hk k
  let d := fun i : Samples s T K =>
    Classical.choice (localDataExists hf
      (show i.1.val ∈ Ico 0 T from ⟨hs.le.trans i.1.property.1,i.1.property.2⟩)
      hg hy a i.2.val)
  have h := immersionControl hf hp hg hy (fun j => htail j s hs) hs hc hk d (k+2)
  obtain ⟨B,_,hb⟩ := h.bound (k+2) le_rfl
  cases k with
  | zero =>
    obtain ⟨L,hL,hN⟩ := normalFirstBound hf hp hg hy (htail 0 s hs) hs
    obtain ⟨D,hD⟩ := chartFirstBound hf hm a hc hk
    refine ⟨max B (L * D),fun t ht z hz => ?_⟩
    let i : Samples s T K := (⟨t,ht⟩,⟨z,hz⟩)
    refine ⟨(hb i).trans (le_max_left _ _),fun N hn hu => ?_⟩
    rw [norm_iteratedFDeriv_one]
    exact le_max_of_le_right ((hN t ht a z (hk hz) N hn hu).trans
      (mul_le_mul_of_nonneg_left (hD t ⟨hs.le.trans ht.1,ht.2⟩ z hz) hL))
  | succ k =>
    have sys := spatialSystem hf hp hg hy (fun j => htail j s hs) hs hk d
    obtain ⟨C,_,hc'⟩ := (sys.bounds h.lower).1.bound (k+2) le_rfl
    refine ⟨max B C,fun t ht z hz => ?_⟩
    let i : Samples s T K := (⟨t,ht⟩,⟨z,hz⟩)
    refine ⟨(hb i).trans (le_max_left _ _),fun N hn hu => ?_⟩
    rw [normalNorm hf ⟨hs.le.trans ht.1,ht.2⟩ (hk hz) (d i) hn hu]
    exact (hc' i).trans (le_max_right _ _)

end IndexGeometry.GEO12.MeanFixedChartBounds
