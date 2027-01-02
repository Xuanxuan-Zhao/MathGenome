import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open scoped Manifold ContDiff Matrix
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.TensorCalculus IndexGeometry.GEO12.Transport.Native
open IndexGeometry.GEO12.Support.SpatialTimeDerivative
namespace IndexGeometry.GEO12.ConnectionTimeDerivative
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {U : Set M}
    {I : Set ℝ} {X Y Z : TangentField M} {t : ℝ} {h : Form M}

set_option maxHeartbeats 1000000

private abbrev Joint (S : Set (ℝ × M)) (f : ℝ × M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ f S

private lemma detSmooth {S : Set (ℝ × M)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℝ × M → Matrix ι ι ℝ) (ha : ∀ i j, Joint S fun p => A p i j) :
    Joint S fun p => (A p).det := by
  simp only [Matrix.det_apply']
  intro p hp
  exact ContMDiffWithinAt.sum fun σ _ => contMDiffWithinAt_const.mul
    (ContMDiffWithinAt.prod fun i _ => ha (σ i) i p hp)

private lemma solutionSmooth {S : Set (ℝ × M)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℝ × M → Matrix ι ι ℝ) (b v : ℝ × M → ι → ℝ)
    (ha : ∀ i j, Joint S fun p => A p i j) (hb : ∀ i, Joint S fun p => b p i)
    (hd : ∀ p ∈ S, (A p).det ≠ 0) (he : ∀ p ∈ S, A p *ᵥ v p = b p)
    (i : ι) : Joint S fun p => v p i := by
  have hc : Joint S fun p => ((A p).updateCol i (b p)).det := by
    apply detSmooth
    intro j k
    by_cases h : k = i
    · subst k
      simpa using hb j
    · simpa [h] using ha j k
  apply (((detSmooth A ha).inv₀ hd).mul hc).congr
  intro p hp
  simp only [Pi.mul_apply]
  rw [← Matrix.cramer_apply, ← he p hp, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hd p hp)]

private lemma pairingSmooth (hi : Convex ℝ I) (hg : SmoothMetrics g I) (ho : IsOpen U)
    (hx : VectorFieldOn M U X) (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z) :
    Joint (I ×ˢ U) fun p => (g p.1).g p.2 (Z p.2) (nabla (g p.1) X Y p.2) := by
  have h₁ := spatialSmooth (F := fun s y => (g s).g y (Y y) (Z y)) ho hi (hg _ ho _ _ hy hz) hx
  have h₂ := spatialSmooth (F := fun s y => (g s).g y (Z y) (X y)) ho hi (hg _ ho _ _ hz hx) hy
  have h₃ := spatialSmooth (F := fun s y => (g s).g y (X y) (Y y)) ho hi (hg _ ho _ _ hx hy) hz
  have h₄ := hg _ ho _ _ hx (bracket_smooth ho hy hz)
  have h₅ := hg _ ho _ _ hy (bracket_smooth ho hz hx)
  have h₆ := hg _ ho _ _ hz (bracket_smooth ho hx hy)
  apply ((((((h₁.add h₂).sub h₃).sub h₄).add h₅).add h₆).div₀
    (contMDiffOn_const (c := (2 : ℝ))) (fun _ _ => two_ne_zero)).congr
  intro p hp
  exact koszul_field _ (diff_of_smooth ho hp.2 hx) (diff_of_smooth ho hp.2 hy)
    (diff_of_smooth ho hp.2 hz)

private lemma chartDet (G : RiemannianMetric M) (a y : M)
    (hy : y ∈ (extChartAt M.model a).source) :
    (Matrix.of fun i j => G.g y (coordField a i y) (coordField a j y)).det ≠ 0 := by
  suffices hh : (Matrix.of fun i j => G.g y (coordField a i y) (coordField a j y)).PosDef from
    hh.det_pos.ne'
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, G.symm y (coordField a j y) (coordField a i y)]
  intro v hv
  have hn : ∑ i, v i • coordField a i y ≠ 0 := by
    intro he
    apply hv
    funext j
    have hc := congrArg (coframe a j y) he
    simpa [map_sum, coframe_basis hy] using hc
  have hpos := G.positive y _ hn
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Finset.mul_sum, G.symm, mul_comm, mul_left_comm, mul_assoc] using hpos

theorem connectionSmooth : Specs.IndexGeometry.GEO12.ConnectionTimeDerivative.connectionSmooth := by
  intro M g I U X Y hi hg ho hx hy a i
  let V := U ∩ (extChartAt M.model a).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source a)
  have he (j) : VectorFieldOn M V (coordField a j) :=
    (extend_smooth a _).mono Set.inter_subset_right
  let W := fun p : ℝ × M => nabla (g p.1) X Y p.2
  let A := fun p : ℝ × M => Matrix.of fun j k =>
    (g p.1).g p.2 (coordField a j p.2) (coordField a k p.2)
  let b := fun (p : ℝ × M) j => (g p.1).g p.2 (coordField a j p.2) (W p)
  let v := fun (p : ℝ × M) j => coframe a j p.2 (W p)
  refine solutionSmooth (S := I ×ˢ V) A b v (fun j k => hg _ hv _ _ (he j) (he k))
    (fun j => pairingSmooth hi hg hv (hx.mono Set.inter_subset_left)
      (hy.mono Set.inter_subset_left) (he j))
    (fun p hp => chartDet _ _ _ hp.2.2) ?_ i
  intro p hp
  funext j
  change _ = (g p.1).g p.2 (coordField a j p.2) (W p)
  conv_rhs => rw [← coframe_span hp.2.2 (W p)]
  simp [A, v, Matrix.mulVec, dotProduct, mul_comm]

private lemma vectorRate (hi : Convex ℝ I) (hg : SmoothMetrics g I) (ht : t ∈ I)
    (dh : ∀ x v w, HasDerivWithinAt (fun s => (g s).g x v w) (h x v w) I t)
    (x : M) (u v : Tangent M x) :
    let V := fun s => leviCivita (g s) (extend x v) x u
    ∃ r, HasDerivWithinAt V r I t ∧ ∀ w,
      HasDerivWithinAt (fun s => (g s).g x w (V s))
        (h x w (V t) + (g t).g x w r) I t := by
  intro V
  let c := fun (i : Fin M.dim) (s : ℝ) => coframe x i x (V s)
  let a := fun i => derivWithin (c i) I t
  have hx := mem_extChartAt_source (I := M.model) x
  have hc (i) : HasDerivWithinAt (c i) (a i) I t := by
    have hs := connectionSmooth hi hg (isOpen_extChartAt_source x) (extend_smooth x u)
      (extend_smooth x v) x i (t,x) ⟨ht,hx,hx⟩
    have hp : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun s => (s,x)) I t := contMDiffWithinAt_id.prodMk contMDiffWithinAt_const
    have hq := hs.comp t hp (by intro s hs; exact ⟨hs,hx,hx⟩)
    simp only [Function.comp_def, nabla, extend_self] at hq
    exact ((contMDiffWithinAt_iff_contDiffWithinAt.mp hq).differentiableWithinAt
      (by simp)).hasDerivWithinAt
  have span (s) : ∑ i, c i s • basis x i = V s := by
    simpa only [coordField, extend_self] using coframe_span hx (V s)
  refine ⟨∑ i, a i • basis x i, ?_, ?_⟩
  · letI : NormedAddCommGroup (Tangent M x) := inferInstanceAs (NormedAddCommGroup (Model M))
    letI : NormedSpace ℝ (Tangent M x) := inferInstanceAs (NormedSpace ℝ (Model M))
    have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hc i).smul_const (basis x i)
    simpa only [span] using hd
  intro w
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hc i).sub_const (c i t)).mul (dh x w (basis x i))
  have he (s : ℝ) :
      (g s).g x w (V t) + ∑ i, (c i s - c i t) * (g s).g x w (basis x i) =
        (g s).g x w (V s) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, sub_smul, Finset.sum_sub_distrib,
      span, map_sub, add_sub_cancel]
  have hh := (dh x w (V t)).add hd
  simp only [Pi.add_def, Pi.mul_def, sub_self, zero_mul, add_zero, he] at hh
  simpa only [map_sum, map_smul, smul_eq_mul] using hh

private lemma metricSpatialRate (hi : Convex ℝ I) (hg : SmoothMetrics g I) (ht : t ∈ I)
    (dh : ∀ x v w, HasDerivWithinAt (fun s => (g s).g x v w) (h x v w) I t)
    (x : M) (u v w : Tangent M x) :
    HasDerivWithinAt (fun s => d (fun y => (g s).g y (extend x v y) (extend x w y)) x u)
      (d (fun y => h y (extend x v y) (extend x w y)) x u) I t := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hd := spatialRate (F := fun s y => (g s).g y (extend x v y) (extend x w y))
    (R := fun y => h y (extend x v y) (extend x w y)) ho hi ht
    (hg _ ho _ _ (extend_smooth x v) (extend_smooth x w)) (extend_smooth x u)
    (fun y _ => dh y _ _)
  simpa only [extend_self] using hd.2 x (mem_extChartAt_source x)

theorem extendRate (hi : Convex ℝ I) (hg : SmoothMetrics g I) (ht : t ∈ I)
    (dh : ∀ x v w, HasDerivWithinAt (fun s => (g s).g x v w) (h x v w) I t)
    (x : M) (u v : Tangent M x) :
    HasDerivWithinAt (fun s => leviCivita (g s) (extend x v) x u)
      (rate (g t) h x u v) I t := by
  by_cases hn : I.Nontrivial
  swap
  · change HasDerivWithinAt (fun s => (show Model M from leviCivita (g s) (extend x v) x u))
      (show Model M from rate (g t) h x u v) I t
    rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
    simp
  have hu := uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn) t ht
  have sym (y : M) (a b : Tangent M y) : h y a b = h y b a := by
    rw [← (dh y a b).derivWithin hu, ← (dh y b a).derivWithin hu]
    exact congrArg (fun f => derivWithin f I t) (funext fun s => (g s).symm y a b)
  obtain ⟨r,hr,hp⟩ := vectorRate hi hg ht dh x u v
  suffices he : r = rate (g t) h x u v by rw [← he]; exact hr
  apply metric_ext (g t)
  intro i
  rw [rate, sharp_basis]
  let w := basis x i
  have ds := metricSpatialRate hi hg ht dh x
  have hd := (((ds u v w).add (ds v u w)).sub (ds w u v)).div_const 2
  simp only [Pi.add_def, Pi.sub_def] at hd
  have eq (s : ℝ) : (g s).g x w (leviCivita (g s) (extend x v) x u) =
      (d (fun y => (g s).g y (extend x v y) (extend x w y)) x u +
       d (fun y => (g s).g y (extend x u y) (extend x w y)) x v -
       d (fun y => (g s).g y (extend x u y) (extend x v y)) x w) / 2 := by
    have e : (fun y => (g s).g y (coordField x i y) (extend x u y)) =
        (fun y => (g s).g y (extend x u y) (extend x w y)) :=
      funext fun y => (g s).symm y _ _
    exact (christoffel (g s) x u v i).trans (by rw [e]; rfl)
  have he := (hp w).derivWithin hu
  simp only [eq] at he
  have hh := he.symm.trans (hd.derivWithin hu)
  change (g t).g x w r = (cov (g t) h x u v w + cov (g t) h x v u w -
    cov (g t) h x w u v) / 2
  unfold cov
  rw [coordinate_symmetry (g t) x v u, coordinate_symmetry (g t) x w u,
    coordinate_symmetry (g t) x w v, sym x (leviCivita (g t) (extend x v) x u) w,
    sym x (leviCivita (g t) (extend x w) x u) v]
  linear_combination hh

theorem connectionRate : Specs.IndexGeometry.GEO12.ConnectionTimeDerivative.connectionRate := by
  intro M g I t h U Y hi hg ht dh ho hy x hx u
  have he (s : ℝ) : leviCivita (g s) Y x u =
      leviCivita (g s) (extend x (Y x)) x u + bracket (extend x u) Y x := by
    have hh := torsionFree M (g s) _ (ho.inter (isOpen_extChartAt_source x))
      (extend x u) Y ((extend_smooth x u).mono Set.inter_subset_right)
      (hy.mono Set.inter_subset_left) x ⟨hx,mem_extChartAt_source x⟩
    simp only [nabla, extend_self] at hh
    rw [coordinate_symmetry (g s) x u (Y x), ← hh, add_sub_cancel]
  simp_rw [he]
  have hd : HasDerivWithinAt (fun s => (show Model M from leviCivita (g s) (extend x (Y x)) x u))
      (show Model M from rate (g t) h x u (Y x)) I t := extendRate hi hg ht dh x u (Y x)
  exact hd.add_const (show Model M from bracket (extend x u) Y x)

end IndexGeometry.GEO12.ConnectionTimeDerivative
