import Mathlib.LinearAlgebra.Multilinear.Basis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FixedAtlas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpacetimeExtraction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology Manifold
namespace IndexGeometry.GEO12.Support.SpacetimeExtraction

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set X} {f : ℕ → X → Y} {g : X → Y}

/-- Includes time endpoints, using neighborhoods in the relative topology. -/
structure Patches (D : Set X) : Prop where
  unique : UniqueDiffOn ℝ D
  basis : ∀ x ∈ D, ∀ V ∈ 𝓝[D] x, ∃ K ∈ 𝓝[D] x, IsCompact K ∧ Convex ℝ K ∧ K ⊆ D ∩ V

structure Bounds (D : Set X) (f : ℕ → X → Y) : Prop where
  reg : ∀ K, IsCompact K → K ⊆ D → ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffWithinAt ℝ ∞ (f i) D x
  jets : ∀ K, IsCompact K → K ⊆ D → ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ‖iteratedFDerivWithin ℝ k (f i) D x‖ ≤ C

theorem Bounds.next (h : Bounds D f) (p : Patches D) :
    Bounds D (fun i => fderivWithin ℝ (f i) D) := by
  constructor
  · intro K hc hs
    filter_upwards [h.reg K hc hs] with i hi x hx
    exact (hi x hx).fderivWithin_right p.unique (by simp) (hs hx)
  · intro K hc hs k
    obtain ⟨C,hC⟩ := h.jets K hc hs (k+1)
    refine ⟨C,?_⟩
    filter_upwards [hC] with i hi x hx
    rw [norm_iteratedFDerivWithin_fderivWithin p.unique (hs hx)]
    exact hi x hx

theorem Bounds.oscillation (h : Bounds D f) (p : Patches D) (x) (hx : x ∈ D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ V ∈ 𝓝[D] x, V ⊆ D ∧ ∀ᶠ i in atTop, ∀ y ∈ V, dist (f i y) (f i x) < ε := by
  obtain ⟨K,hK,hc,hv,hs⟩ := p.basis x hx D self_mem_nhdsWithin
  have s : K ⊆ D := hs.trans inter_subset_left
  obtain ⟨C,hC⟩ := h.jets K hc s 1
  have cp : 0 < |C| + 1 := by positivity
  refine ⟨K ∩ ball x (ε / (|C| + 1)), inter_mem hK
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (div_pos he cp))), inter_subset_left.trans s, ?_⟩
  filter_upwards [hC,h.reg K hc s] with i hi hr y hy
  have bd (z) (hz : z ∈ K) : ‖fderivWithin ℝ (f i) D z‖ ≤ |C| + 1 := by
    rw [← norm_iteratedFDerivWithin_one (f i) (p.unique z (s hz))]
    exact (hi z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [dist_eq_norm]
  refine (hv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((hr z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono s)
    bd (mem_of_mem_nhdsWithin hx hK) hy.1).trans_lt ?_
  rw [mul_comm, ← dist_eq_norm]
  exact (lt_div_iff₀ cp).mp (mem_ball.mp hy.2)

theorem Bounds.uniform (h : Bounds D f) (p : Patches D)
    (hg : ∀ x ∈ D, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (K) (hc : IsCompact K) (hs : K ⊆ D) : TendstoUniformlyOn f g atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε he x hx
  have e : 0 < ε / 3 := by positivity
  obtain ⟨V,hV,s,hf⟩ := h.oscillation p x (hs hx) _ e
  refine ⟨V,nhdsWithin_mono x hs hV,?_⟩
  filter_upwards [hf, Metric.tendsto_nhds.mp (hg x (hs hx)) _ e] with i hi hi' y hy
  have lim := le_of_tendsto ((hg y (s hy)).dist (hg x (hs hx)))
    (hf.mono fun j hj => (hj y hy).le)
  apply (dist_triangle4 _ (g x) (f i x) _).trans_lt
  rw [dist_comm (g x),dist_comm (f i x) (f i y)]
  linarith [hi y hy]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem Bounds.diff (h : Bounds D f) (p : Patches D)
    (hg : ∀ x ∈ D, Tendsto (fun i => f i x) atTop (𝓝 (g x))) (x) (hx : x ∈ D) :
    DifferentiableWithinAt ℝ g D x ∧
    Tendsto (fun i => fderivWithin ℝ (f i) D x) atTop (𝓝 (fderivWithin ℝ g D x)) := by
  let d := fun i => fderivWithin ℝ (f i) D
  have hd := h.next p
  have step (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
      ∃ L, HasFDerivWithinAt g L D x ∧ Tendsto (fun i => d i x) u (𝓝 L) := by
    obtain ⟨C,hC⟩ := hd.jets {x} isCompact_singleton (singleton_subset_iff.mpr hx) 0
    have mem : ∀ᶠ i in u, d i x ∈ closedBall 0 C := by
      filter_upwards [hC.filter_mono hu] with i hi
      simpa only [mem_closedBall,dist_zero_right,norm_iteratedFDerivWithin_zero,d] using
        hi x (mem_singleton x)
    obtain ⟨L,_,hl⟩ := (isCompact_closedBall (0 : X →L[ℝ] Y) C).ultrafilter_le_nhds
      (u.map fun i => d i x) (le_principal_iff.mpr mem)
    have ht : Tendsto (fun i => d i x) u (𝓝 L) := hl
    refine ⟨L,HasFDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr ?_),ht⟩
    intro ε he
    have ep : 0 < ε / 2 := by positivity
    obtain ⟨V,hV,_,hv⟩ := hd.oscillation p x hx _ ep
    obtain ⟨K,hK,hc,hconv,hs⟩ := p.basis x hx V hV
    have s : K ⊆ D := hs.trans inter_subset_left
    filter_upwards [hK] with y hy
    apply le_of_tendsto (((((hg y (s hy)).sub (hg x hx)).sub
      (tendsto_const_nhds (x := L (y-x)))).norm).mono_left hu)
    filter_upwards [hv.filter_mono hu,(h.reg K hc s).filter_mono hu,
      Metric.tendsto_nhds.mp ht _ ep] with i hi hr hi'
    have bd (z) (hz : z ∈ K) : ‖d i z - L‖ ≤ ε := by
      rw [← dist_eq_norm]
      apply (dist_triangle _ (d i x) _).trans
      have hh : dist (d i z) (d i x) < ε / 2 := hi z (hs hz).2
      linarith
    exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => ((hr z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono s)
      bd (mem_of_mem_nhdsWithin hx hK) hy
  obtain ⟨_,hl,_⟩ := step (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  refine ⟨hl.differentiableWithinAt,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro u hu
  obtain ⟨L,hL,ht⟩ := step u hu
  rw [hL.fderivWithin (p.unique x hx)]
  exact ht

theorem Bounds.smooth (h : Bounds D f) (p : Patches D)
    (hg : ∀ x ∈ D, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    ContDiffOn ℝ ∞ g D := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing Y with
  | zero =>
    have hc : DifferentiableOn ℝ g D := fun x hx => (h.diff p hg x hx).1
    simpa using hc.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin p.unique]
    exact ⟨fun x hx => (h.diff p hg x hx).1,by simp,
      ih (h.next p) (fun x hx => (h.diff p hg x hx).2)⟩

theorem Bounds.convergence (h : Bounds D f) (p : Patches D)
    (hg : ∀ x ∈ D, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (K) (hc : IsCompact K) (hs : K ⊆ D) (k : ℕ) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (f i) D)
      (iteratedFDerivWithin ℝ k g D) atTop K := by
  induction k generalizing Y with
  | zero =>
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform p hg K hc hs) ε he] with i hi x hx
    simpa only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,
      LinearIsometryEquiv.dist_map] using hi x hx
  | succ k ih =>
    have ht := ih (h.next p) (g := fderivWithin ℝ g D) (fun x hx => (h.diff p hg x hx).2)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε he] with i hi x hx
    rw [iteratedFDerivWithin_succ_eq_comp_right p.unique (hs hx),
      iteratedFDerivWithin_succ_eq_comp_right p.unique (hs hx),
      Function.comp_apply,Function.comp_apply,LinearIsometryEquiv.dist_map]
    exact hi x hx

theorem Bounds.limit {u : ℕ → X → ℝ} {v : X → ℝ} (h : Bounds D u) (p : Patches D)
    (hv : ∀ x ∈ D, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    Pointed.smoothLimitOn D u v :=
  ⟨h.smooth p hv,fun K hc hs => ⟨h.reg K hc hs,h.convergence p hv K hc hs⟩⟩

theorem Patches.of_open (ho : IsOpen D) : Patches D := by
  refine ⟨ho.uniqueDiffOn,?_⟩
  intro x hx V hV
  rw [ho.nhdsWithin_eq hx] at hV ⊢
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (ho.mem_nhds hx) hV)
  exact ⟨_,closedBall_mem_nhds x hr,isCompact_closedBall x r,convex_closedBall x r,hs⟩

theorem Patches.interval {I : Set ℝ} (hc : Convex ℝ I) (hn : I.Nontrivial) :
    Patches I := by
  refine ⟨uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp hn),?_⟩
  intro x hx V hV
  have left : ∃ l ∈ I, Ici l ∈ 𝓝[I] x := by
    by_cases h : ∃ l ∈ I, l < x
    · obtain ⟨l,hl,e⟩ := h
      exact ⟨l,hl,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds e)⟩
    exact ⟨x,hx,mem_of_superset self_mem_nhdsWithin fun y hy =>
      le_of_not_gt fun e => h ⟨y,hy,e⟩⟩
  have right : ∃ r ∈ I, Iic r ∈ 𝓝[I] x := by
    by_cases h : ∃ r ∈ I, x < r
    · obtain ⟨r,hr,e⟩ := h
      exact ⟨r,hr,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds e)⟩
    exact ⟨x,hx,mem_of_superset self_mem_nhdsWithin fun y hy =>
      le_of_not_gt fun e => h ⟨y,hy,e⟩⟩
  obtain ⟨l,hl,el⟩ := left
  obtain ⟨r,hr,er⟩ := right
  obtain ⟨W,hw,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hw
  have si : Icc l r ⊆ I := hc.ordConnected.out hl hr
  refine ⟨Icc l r ∩ closedBall x δ,inter_mem (inter_mem el er)
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hδ)),
    isCompact_Icc.inter_right isClosed_closedBall,
    (convex_Icc _ _).inter (convex_closedBall _ _),?_⟩
  exact fun _ hy => ⟨si hy.1,hs ⟨sub hy.2,si hy.1⟩⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Patches.prod {A : Set Y} (h : Patches D) (k : Patches A) : Patches (D ×ˢ A) := by
  refine ⟨h.unique.prod k.unique,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩ V hV
  rw [nhdsWithin_prod_eq] at hV ⊢
  obtain ⟨U,hu,W,hw,s⟩ := mem_prod_iff.mp hV
  obtain ⟨K,hK,ck,vk,sk⟩ := h.basis x hx U hu
  obtain ⟨L,hL,cl,vl,sl⟩ := k.basis y hy W hw
  exact ⟨_,prod_mem_prod hK hL,ck.prod cl,vk.prod vl,fun z hz =>
    ⟨⟨(sk hz.1).1,(sl hz.2).1⟩,s ⟨(sk hz.1).2,(sl hz.2).2⟩⟩⟩

open Geometry Pointed ReferenceSlice FixedAtlas TopologicalSpace
variable {A : ℕ → Manifold} {M : Manifold} {p : M} {q : ∀ i, A i}
  {E : Comparison p q} {I : Set ℝ} {F : ∀ i, ℝ → RiemannianMetric (A i)}

theorem boundaryless (hm : M.kind = .euclidean) : M.model.Boundaryless := by
  constructor
  apply eq_univ_of_forall
  intro z
  have hz : z ∈ SmoothManifolds.ModelData.modelSet M.dim M.kind := by
    rw [hm]
    exact mem_univ _
  exact ⟨⟨z,hz⟩,M.inclusion _⟩

abbrev Pairing (x : M) := Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ

def pull (E : Comparison p q) (F : ∀ i, ℝ → RiemannianMetric (A i))
    (i : ℕ) (t : ℝ) (x : M) : Pairing x :=
  let L := (mfderiv M.model (A i).model (E.map i) x).toLinearMap
  ((F i t).g (E.map i x)).compl₁₂ L L

theorem expand {x : M} (B : Frame M x) (P : Pairing x) (v w : Tangent M x) :
    P v w = ∑ j, B.repr w j * ∑ k, B.repr v k * P (B k) (B j) := by
  conv => lhs; rw [← B.sum_repr v, ← B.sum_repr w]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem basisLimit {x : M} {P : ℕ → Pairing x} {Q : Pairing x} {l : Filter ℕ}
    (ht : ∀ j k, Tendsto (fun i => P i (basis x j) (basis x k)) l
      (𝓝 (Q (basis x j) (basis x k)))) (v w : Tangent M x) :
    Tendsto (fun i => P i v w) l (𝓝 (Q v w)) := by
  simp_rw [expand (basis x) _ v w]
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (ht k j))

theorem center (x : M) (j : Fin M.dim) : chartFrame x x j = basis x j :=
  (isInvertible_mfderiv_extChartAt (I := M.model)
    (mem_extChartAt_source x)).inverse_apply_eq.mpr rfl

def ChartBounds (E : Comparison p q) (F : ∀ i, ℝ → RiemannianMetric (A i)) (I : Set ℝ) :=
  ∀ (a : M) (j k : Fin M.dim), Bounds ((extChartAt M.model a).target ×ˢ I)
    (fun i z => pulledCoefficient (E.map i) (F i z.2) a j k z.1)

abbrev U : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

theorem ChartBounds.point (hb : ChartBounds E F I) (t : ℝ) (ht : t ∈ I) (x : M) :
    ∃ P : Pairing x, ∀ v w, Tendsto (fun i => pull E F i t x v w) U (𝓝 (P v w)) := by
  have step (j k : Fin M.dim) : ∃ l, Tendsto
      (fun i => pull E F i t x (basis x j) (basis x k)) U (𝓝 l) := by
    let y := (extChartAt M.model x x,t)
    obtain ⟨C,hC⟩ := (hb x j k).jets {y} isCompact_singleton
      (singleton_subset_iff.mpr ⟨mem_extChartAt_target x,ht⟩) 0
    let f := fun i => pull E F i t x (basis x j) (basis x k)
    have hmem : ∀ᶠ i in U, f i ∈ closedBall 0 C := by
      filter_upwards [hC.filter_mono (show U ≤ atTop from Ultrafilter.of_le _)] with i hi
      have hh := hi y (mem_singleton y)
      simp only [norm_iteratedFDerivWithin_zero,y,pulledCoefficient] at hh
      have ex : (extChartAt M.model x).symm (extChartAt M.model x x) = x :=
        (extChartAt M.model x).left_inv (mem_extChartAt_source x)
      rw [ex,center,center] at hh
      rw [mem_closedBall,dist_zero_right]
      exact hh
    obtain ⟨l,_,hl⟩ := (isCompact_closedBall (0 : ℝ) C).ultrafilter_le_nhds
      ((Ultrafilter.of atTop).map f) (le_principal_iff.mpr hmem)
    exact ⟨l,hl⟩
  choose l hl using step
  have lim (v w : Tangent M x) : ∃ z, Tendsto (fun i => pull E F i t x v w) U (𝓝 z) := by
    refine ⟨∑ j, (basis x).repr w j * ∑ k, (basis x).repr v k * l k j,?_⟩
    simp_rw [expand (basis x) _ v w]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hl k j))
  choose b h using lim
  refine ⟨LinearMap.mk₂ ℝ b ?_ ?_ ?_ ?_,h⟩
  · intro v w z
    apply tendsto_nhds_unique (h (v+w) z)
    simpa only [map_add,LinearMap.add_apply] using (h v z).add (h w z)
  · intro c v z
    apply tendsto_nhds_unique (h (c • v) z)
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using (h v z).const_mul c
  · intro v w z
    apply tendsto_nhds_unique (h v (w+z))
    simpa only [map_add] using (h v w).add (h v z)
  · intro c v z
    apply tendsto_nhds_unique (h v (c • z))
    simpa only [map_smul,smul_eq_mul] using (h v z).const_mul c

theorem select (hb : ChartBounds E F I) (hn : I.Nontrivial) (hc : Convex ℝ I)
    [M.model.Boundaryless] {P : I → ∀ x : M, Pairing x}
    (hp : ∀ (t : I) x v w, Tendsto (fun i => pull E F i t x v w) U (𝓝 (P t x v w))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (t : I) x v w,
      Tendsto (fun i => pull E F (ψ i) t x v w) atTop (𝓝 (P t x v w)) := by
  let : Nonempty M := ⟨p⟩
  let : Nonempty I := hn.nonempty.to_subtype
  let a := denseSeq (M × I)
  let test (i m : ℕ) (j k : Fin M.dim) :=
    pull E F i (a m).2 (a m).1 (basis (a m).1 j) (basis (a m).1 k)
  let target (m : ℕ) (j k : Fin M.dim) :=
    P (a m).2 (a m).1 (basis (a m).1 j) (basis (a m).1 k)
  have hu : U ≤ atTop := Ultrafilter.of_le _
  have lim : Tendsto test U (𝓝 target) := tendsto_pi_nhds.mpr fun m =>
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => hp _ _ _ _
  obtain ⟨ψ,hψ,hlim⟩ := (lim.mapClusterPt.mono hu).tendsto_subseq
  have dense (m : ℕ) (v w : Tangent M (a m).1) :
      Tendsto (fun i => pull E F (ψ i) (a m).2 (a m).1 v w) atTop (𝓝 (P (a m).2 (a m).1 v w)) :=
    basisLimit (P := fun i => pull E F (ψ i) (a m).2 (a m).1) (fun j k =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim m) j) k) v w
  refine ⟨ψ,hψ,fun t x => basisLimit (P := fun i => pull E F (ψ i) t x) ?_⟩
  intro j k
  let c := extChartAt M.model x
  let f (i : ℕ) (z : Model M × ℝ) := pulledCoefficient (E.map i) (F i z.2) x j k z.1
  let b := fun y : M × I => (c y.1,(y.2 : ℝ))
  let u := (x,t)
  have eq (y : M × I) (hy : y.1 ∈ c.source) (i : ℕ) :
      f i (b y) = pull E F i y.2 y.1 (chartFrame x y.1 j) (chartFrame x y.1 k) := by
    change pull E F i y.2 (c.symm (c y.1)) (chartFrame x _ j) (chartFrame x _ k) = _
    rw [c.left_inv hy]
  have ex (i) : f i (b u) = pull E F i t x (basis x j) (basis x k) := by
    rw [eq u (mem_extChartAt_source x)]
    simp only [u,center]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep : 0 < ε / 3 := by positivity
  obtain ⟨V,hV,_,hv⟩ := (hb x j k).oscillation
    ((Patches.of_open (isOpen_extChartAt_target x)).prod (Patches.interval hc hn))
    (b u) ⟨mem_extChartAt_target x,t.property⟩ _ ep
  have src : ∀ᶠ y : M × I in 𝓝 u, y.1 ∈ c.source :=
    continuousAt_fst.eventually (eventually_mem_set.mpr (extChartAt_source_mem_nhds x))
  have bcont : ContinuousAt b u :=
    ((continuousAt_extChartAt (I := M.model) x).tendsto.comp
      (continuous_fst.tendsto u)).prodMk_nhds
      ((continuous_subtype_val.comp continuous_snd).tendsto u)
  have bt : Tendsto b (𝓝 u) (𝓝[c.target ×ˢ I] (b u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨bcont,src.mono fun y hy => ⟨c.map_source hy,y.2.property⟩⟩
  obtain ⟨W,hw,ho,huw⟩ := mem_nhds_iff.mp (inter_mem src (bt hV))
  obtain ⟨m,hm⟩ := (denseRange_denseSeq (M × I)).exists_mem_open ho ⟨u,huw⟩
  have hsrc : (a m).1 ∈ c.source := (hw hm).1
  have hmem : b (a m) ∈ V := (hw hm).2
  let v := chartFrame x (a m).1 j
  let w := chartFrame x (a m).1 k
  have near : ∀ᶠ i in atTop, dist (pull E F i (a m).2 (a m).1 v w)
      (pull E F i t x (basis x j) (basis x k)) < ε / 3 := by
    filter_upwards [hv] with i hi
    rw [← ex,← eq (a m) hsrc i]
    exact hi _ hmem
  have bound := le_of_tendsto ((hp (a m).2 (a m).1 v w).dist (hp t x (basis x j) (basis x k)))
    ((near.filter_mono hu).mono fun _ h => h.le)
  filter_upwards [hψ.tendsto_atTop.eventually near,Metric.tendsto_nhds.mp (dense m v w) _ ep]
    with i hi hi'
  apply (dist_triangle4 _ (pull E F (ψ i) (a m).2 (a m).1 v w) (P (a m).2 (a m).1 v w) _).trans_lt
  rw [dist_comm _ (pull E F (ψ i) (a m).2 (a m).1 v w)]
  linarith

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Bounds.subseq (h : Bounds D f) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Bounds D (fun i => f (ψ i)) := by
  refine ⟨fun K hc hs => hψ.tendsto_atTop.eventually (h.reg K hc hs),?_⟩
  intro K hc hs k
  obtain ⟨C,hC⟩ := h.jets K hc hs k
  exact ⟨C,hψ.tendsto_atTop.eventually hC⟩

variable {B : ∀ i, RiemannianMetric (A i)} {b : RiemannianMetric M}
  {a : ℝ} {J : ℕ → Set ℝ}

def Estimates (B : ∀ i, RiemannianMetric (A i)) (F : ∀ i, ℝ → RiemannianMetric (A i))
    (a : ℝ) (I : Set ℝ) : Prop :=
  ∀ L : Set ℝ, IsCompact L → Convex ℝ L → a ∈ L → L ⊆ I →
    ∃ (R : ℝ) (W : ℕ → ℕ → ℝ), 1 ≤ R ∧ ∀ᶠ i in atTop,
      (∀ t ∈ L, Comparable (B i) (F i t) R) ∧
      ∀ k, TimeBounds (B i) L (fun t => jet (B i) (metricForm (F i t)) k) (W k)

theorem positive {P : ∀ x : M, Pairing x} {t : ℝ}
    (ht : t ∈ I) (d : FlowData B a I J F) (hb : sliceAlong E B b)
    (he : Estimates B F a I)
    (hp : ∀ x v w, Tendsto (fun i => pull E F i t x v w) U (𝓝 (P x v w)))
    (x : M) (v : Tangent M x) (hv : v ≠ 0) : 0 < P x v v := by
  obtain ⟨R,_,hr,hR⟩ := he (uIcc a t) isCompact_uIcc (convex_uIcc _ _)
    left_mem_uIcc (d.1.ordConnected.uIcc_subset d.2.1 ht)
  have ref : Tendsto (fun i => pull E (fun i _ => B i) i t x v v) atTop (𝓝 (b.g x v v)) := by
    apply basisLimit (P := fun i => pull E (fun i _ => B i) i t x)
    intro j k
    let z := extChartAt M.model x x
    have h0 := ((hb x j k).2 {z} isCompact_singleton
      (singleton_subset_iff.mpr (mem_extChartAt_target x))).2 0
    have h1 := ((continuousMultilinearCurryFin0 ℝ (Model M) ℝ).continuous.tendsto _).comp
      (h0.tendsto_at (mem_singleton z))
    change Tendsto (fun i => pulledCoefficient (E.map i) (B i) x j k z) atTop
      (𝓝 (coefficient b x j k z)) at h1
    have eq : (extChartAt M.model x).symm z = x :=
      (extChartAt M.model x).left_inv (mem_extChartAt_source x)
    simp only [pulledCoefficient,coefficient] at h1
    rw [eq] at h1
    simp only [center] at h1
    exact h1
  have hu : U ≤ atTop := Ultrafilter.of_le _
  have le : b.g x v v ≤ R * P x v v :=
    le_of_tendsto_of_tendsto (ref.mono_left hu) ((hp x v v).const_mul R)
      ((hR.filter_mono hu).mono fun i hi => (hi.1 t right_mem_uIcc _ _).2)
  exact pos_of_mul_pos_right ((b.positive x v hv).trans_le le) (zero_le_one.trans hr)

def SpatialBounds (E : Comparison p q) (F : ∀ i, ℝ → RiemannianMetric (A i)) (I : Set ℝ) :=
  ∀ t ∈ I, ∀ (a : M) (j k : Fin M.dim), Bounds (extChartAt M.model a).target
    (fun i => pulledCoefficient (E.map i) (F i t) a j k)

def component (P : ∀ x : M, Pairing x) (a : M) (j k : Fin M.dim) (z : Model M) :=
  let x := (extChartAt M.model a).symm z
  P x (chartFrame a x j) (chartFrame a x k)

theorem singleton (hn : ¬ I.Nontrivial) (d : FlowData B a I J F) (hb : sliceAlong E B b)
    (ex : ∀ D : Set ℝ, IsCompact D → D ⊆ I → ∀ᶠ i in atTop, D ⊆ J i) :
    flowAlong E J F I (fun _ => b) := by
  refine ⟨ex,?_,fun h => (hn h).elim⟩
  intro t ht
  have e : t = a := not_nontrivial_iff.mp hn ht d.2.1
  subst t
  simpa only [d.2.2.1] using (show sliceAlong E (fun i => B i) b from hb)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem restrictBounds {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : Set Z} {b : X → Z} (hb : ContDiff ℝ ∞ b)
    (L : X →L[ℝ] Z) (hl : ∀ x, HasFDerivAt b L x)
    (p : Patches D) (q : Patches T) (hs : MapsTo b D T)
    {u : ℕ → Z → Y} (h : Bounds T u) : Bounds D (fun i => u i ∘ b) := by
  have reg (K) (hc : IsCompact K) (hk : K ⊆ D) :
      ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffWithinAt ℝ ∞ (u i) T (b x) := by
    filter_upwards [h.reg (b '' K) (hc.image hb.continuous)
      (image_subset_iff.mpr (fun _ hx => hs (hk hx)))] with i hi x hx
    exact hi _ (mem_image_of_mem _ hx)
  refine ⟨fun K hc hk => (reg K hc hk).mono fun i hi x hx =>
    (hi x hx).comp x hb.contDiffWithinAt hs,?_⟩
  intro K hc hk k
  clear reg
  induction k generalizing Y with
  | zero =>
    obtain ⟨C,hC⟩ := h.jets (b '' K) (hc.image hb.continuous)
      (image_subset_iff.mpr (fun _ hx => hs (hk hx))) 0
    refine ⟨C,?_⟩
    filter_upwards [hC] with i hi x hx
    simpa only [norm_iteratedFDerivWithin_zero,Function.comp_apply] using
      hi _ (mem_image_of_mem b hx)
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih (h.next q)
    let R := (ContinuousLinearMap.compL ℝ X Z Y).flip L
    refine ⟨‖R‖ * C,?_⟩
    filter_upwards [hC,h.reg (b '' K) (hc.image hb.continuous)
      (image_subset_iff.mpr (fun _ hx => hs (hk hx)))] with i hi hr x hx
    have xd := hk hx
    have xb := hs xd
    have hu := hr _ (mem_image_of_mem b hx)
    have he := (hu.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    rw [insert_eq_of_mem xb] at he
    have hbt := hb.continuous.continuousWithinAt.tendsto_nhdsWithin hs (x := x)
    have eq : fderivWithin ℝ (u i ∘ b) D =ᶠ[𝓝[D] x]
        R ∘ (fderivWithin ℝ (u i) T ∘ b) := by
      filter_upwards [hbt.eventually he,self_mem_nhdsWithin] with y hy yd
      exact (((hy.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp y
        (hl y).hasFDerivWithinAt hs).fderivWithin (p.unique y yd))
    rw [← norm_iteratedFDerivWithin_fderivWithin p.unique xd,
      eq.iteratedFDerivWithin_eq (eq.self_of_nhdsWithin xd) k]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hi x hx) (norm_nonneg R))
    exact R.norm_iteratedFDerivWithin_comp_left
      ((hu.fderivWithin_right q.unique (m := ∞) (by simp) xb).comp x hb.contDiffWithinAt hs)
      p.unique xd (by simp)

theorem spatial [M.model.Boundaryless] (hc : Convex ℝ I) (hn : I.Nontrivial)
    (h : ChartBounds E F I) : SpatialBounds E F I := by
  intro t ht x j k
  have p := Patches.of_open (isOpen_extChartAt_target (I := M.model) x)
  exact restrictBounds (b := fun z => (z,t)) (contDiff_id.prodMk contDiff_const)
    (ContinuousLinearMap.inl ℝ _ _) (fun z => (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z))
    p (p.prod (Patches.interval hc hn)) (fun _ hz => ⟨hz,ht⟩) (h x j k)

open TensorCalculus
theorem glue [M.model.Boundaryless]
    (P : ∀ x : M, Pairing x)
    (h : ∀ x j k, ContDiffOn ℝ ∞ (component P x j k) (extChartAt M.model x).target)
    (V : Set M) (ho : IsOpen V) (X Y : TangentField M)
    (hx : VectorFieldOn M V X) (hy : VectorFieldOn M V Y) :
    ScalarOn M V (fun x => P x (X x) (Y x)) := by
  intro x xv
  let c := extChartAt M.model x
  have hs : x ∈ c.source := mem_extChartAt_source x
  have hn : V ∩ c.source ∈ 𝓝 x := inter_mem (ho.mem_nhds xv) (extChartAt_source_mem_nhds x)
  have hv := ho.inter (isOpen_extChartAt_source (I := M.model) x)
  have a (i : Fin M.dim) := (coframe_smooth (x := x) i _ hv inter_subset_right X (hx.mono inter_subset_left)).contMDiffAt hn
  have b (i : Fin M.dim) := (coframe_smooth (x := x) i _ hv inter_subset_right Y (hy.mono inter_subset_left)).contMDiffAt hn
  have e (i j : Fin M.dim) : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (component P x i j ∘ c) x :=
    ((h x i j).contDiffAt (extChartAt_target_mem_nhds x)).contMDiffAt.comp x contMDiffAt_extChartAt
  have eq : (fun y => P y (X y) (Y y)) =ᶠ[𝓝 x] fun y =>
      ∑ j, coframe x j y (Y y) * ∑ i, coframe x i y (X y) * component P x i j (c y) := by
    filter_upwards [hn] with y hy'
    conv => lhs; rw [← coframe_span hy'.2 (X y), ← coframe_span hy'.2 (Y y)]
    have val (i j) : component P x i j (c y) = P y (coordField x i y) (coordField x j y) := by
      change P (c.symm (c y)) (chartFrame x _ i) (chartFrame x _ j) = _
      rw [c.left_inv hy'.2]
      rfl
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,val]
  apply ContMDiffAt.contMDiffWithinAt
  exact (ContMDiffAt.sum fun j _ => (b j).mul
    (ContMDiffAt.sum fun i _ => (a i).mul (e i j))).congr_of_eventuallyEq eq

theorem fromBounds (hm : M.kind = .euclidean)
    (hb : sliceAlong E B b) (d : FlowData B a I J F)
    (ex : ∀ D : Set ℝ, IsCompact D → D ⊆ I → ∀ᶠ i in atTop, D ⊆ J i)
    (he : Estimates B F a I)
    (bounds : I.Nontrivial → ChartBounds E F I) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : ℝ → RiemannianMetric M),
      flowAlong (restrict E ψ hψ) (fun i => J (ψ i)) (fun i => F (ψ i)) I H := by
  classical
  by_cases hn : I.Nontrivial
  case neg =>
    exact ⟨id,strictMono_id,fun _ => b,singleton hn d hb ex⟩
  let : M.model.Boundaryless := boundaryless hm
  have st := bounds hn
  have sp := spatial d.1 hn st
  choose P hp using fun (t : I) x => st.point t t.property x
  obtain ⟨ψ,hψ,hlim⟩ := select st hn d.1 hp
  have sl (t : I) (x : M) (j k : Fin M.dim) :
      smoothLimitOn (extChartAt M.model x).target
        (fun i => pulledCoefficient (E.map (ψ i)) (F (ψ i) t) x j k)
        (component (P t) x j k) := by
    apply ((sp t t.property x j k).subseq hψ).limit (Patches.of_open (isOpen_extChartAt_target x))
    intro z _
    exact hlim t ((extChartAt M.model x).symm z) (chartFrame x _ j) (chartFrame x _ k)
  let G : I → RiemannianMetric M := fun t => {
    g := P t
    symm := by
      intro x v w
      apply tendsto_nhds_unique (hp t x v w)
      apply (hp t x w v).congr'
      exact Eventually.of_forall fun i => (F i t).symm _ _ _
    positive := positive t.property d hb he (hp t)
    smooth := glue (P t) (fun x j k => (sl t x j k).1) }
  let H := fun t => if h : t ∈ I then G ⟨t,h⟩ else b
  have eq (t) (ht : t ∈ I) : H t = G ⟨t,ht⟩ := dite_eq_left ht
  refine ⟨ψ,hψ,H,fun D hc hs => hψ.tendsto_atTop.eventually (ex D hc hs),?_,?_⟩
  · intro t ht
    rw [eq t ht]
    exact sl ⟨t,ht⟩
  · intro _ x j k
    apply ((st x j k).subseq hψ).limit
      ((Patches.of_open (isOpen_extChartAt_target x)).prod (Patches.interval d.1 hn))
    rintro ⟨z,t⟩ ⟨_,ht⟩
    dsimp only
    rw [eq t ht]
    exact hlim ⟨t,ht⟩ ((extChartAt M.model x).symm z) (chartFrame x _ j) (chartFrame x _ k)

theorem referenceBounds (hb : sliceAlong E B b)
    (x : M) (j k : Fin M.dim) :
    Bounds (extChartAt M.model x).target (fun i => pulledCoefficient (E.map i) (B i) x j k) := by
  have h := hb x j k
  refine ⟨fun K hc hs => (h.2 K hc hs).1,?_⟩
  intro K hc hs m
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    ((h.1.continuousOn_iteratedFDerivWithin (m := m) (by simp)
      (uniqueDiffOn_extChartAt_target x)).mono hs)
  refine ⟨1+C,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ((h.2 K hc hs).2 m) 1 zero_lt_one]
    with i hi y hy
  have e := hi y hy
  rw [dist_comm,dist_eq_norm] at e
  exact (norm_le_norm_sub_add _ _).trans (add_le_add e.le (hC y hy))

def pushed (E : Comparison p q) (i : ℕ) (x : M) (z : Model M) (j : Fin M.dim) :
    Tangent (A i) (E.map i ((extChartAt M.model x).symm z)) :=
  let y := (extChartAt M.model x).symm z
  mfderiv M.model (A i).model (E.map i) y (chartFrame x y j)

theorem frameBound (hb : sliceAlong E B b) (x : M)
    (K : Set (Model M)) (hc : IsCompact K) (hs : K ⊆ (extChartAt M.model x).target)
    (j : Fin M.dim) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      size (B i) (E.map i ((extChartAt M.model x).symm z)) (pushed E i x z j) ≤ C := by
  obtain ⟨C,hC⟩ := (referenceBounds hb x j j).jets K hc hs 0
  refine ⟨Real.sqrt C,?_⟩
  filter_upwards [hC] with i hi z hz
  have e := hi z hz
  rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at e
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans e)

def jetComponent (E : Comparison p q) (B : ∀ i, RiemannianMetric (A i))
    (F : ∀ i, ℝ → RiemannianMetric (A i)) (x : M) (k : ℕ) (v : Fin (2+k) → Fin M.dim)
    (i : ℕ) (z : Model M) (t : ℝ) : ℝ :=
  jet (B i) (metricForm (F i t)) k (E.map i ((extChartAt M.model x).symm z))
    (fun r => pushed E i x z (v r))

theorem jetTime (hb : sliceAlong E B b) (he : Estimates B F a I)
    (x : M) (k : ℕ) (v : Fin (2+k) → Fin M.dim)
    (K : Set (Model M)) (hc : IsCompact K) (hs : K ⊆ (extChartAt M.model x).target)
    (L : Set ℝ) (hl : IsCompact L) (hv : Convex ℝ L) (ha : a ∈ L) (hi : L ⊆ I) :
    ∃ C : ℕ → ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∃ D : ℕ → ℝ → ℝ,
      D 0 = jetComponent E B F x k v i z ∧ ∀ m t, t ∈ L →
        |D m t| ≤ C m ∧ HasDerivWithinAt (D m) (D (m+1) t) L t := by
  obtain ⟨_,W,_,hw⟩ := he L hl hv ha hi
  choose R hR using fun r => frameBound hb x K hc hs (v r)
  refine ⟨fun m => |W k m| * ∏ r, R r,?_⟩
  filter_upwards [hw,eventually_all.mpr hR] with i h hr z hz
  obtain ⟨D,hD,hd⟩ := h.2 k
  let y := E.map i ((extChartAt M.model x).symm z)
  let u := fun r => pushed E i x z (v r)
  refine ⟨fun m t => D m t y u,?_,?_⟩
  · funext t
    dsimp only
    rw [hD]
    rfl
  intro m t ht
  obtain ⟨bnd,der⟩ := hd m t ht
  refine ⟨(bnd y u).trans ?_,der y u⟩
  exact mul_le_mul (le_abs_self _) (Finset.prod_le_prod₀
    (fun r _ => Real.sqrt_nonneg _) (fun r _ => hr r z hz))
    (Finset.prod_nonneg fun r _ => Real.sqrt_nonneg _) (abs_nonneg _)

omit [FiniteDimensional ℝ X] in
/-- A fixed coordinate basis suffices, including for operators of order zero. -/
theorem ofComponents {ι : Type} [Fintype ι] (e : Module.Basis ι ℝ X) {u : ℕ → X → ℝ}
    (reg : ∀ K, IsCompact K → K ⊆ D → ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffWithinAt ℝ ∞ (u i) D x)
    (bound : ∀ K, IsCompact K → K ⊆ D → ∀ (k : ℕ) (v : Fin k → ι),
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
        |iteratedFDerivWithin ℝ k (u i) D x (fun r => e (v r))| ≤ C) : Bounds D u := by
  classical
  refine ⟨reg,?_⟩
  intro K hc hs k
  let Z := ContinuousMultilinearMap ℝ (fun _ : Fin k => X) ℝ
  let T : Z →ₗ[ℝ] ((Fin k → ι) → ℝ) := {
    toFun := fun P v => P (fun r => e (v r))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective T := by
    intro P Q eq
    have he : P.toMultilinearMap = Q.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => e) (fun v => congrFun eq v)
    ext m
    exact DFunLike.congr_fun he m
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  choose C hC using bound K hc hs k
  obtain ⟨R,hR⟩ := (finite_range C).bddAbove
  refine ⟨‖L.toContinuousLinearMap‖ * |R|,?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi x hx
  let P : Z := iteratedFDerivWithin ℝ k (u i) D x
  have eq : L.toContinuousLinearMap (T P) = P := DFunLike.congr_fun hL P
  change ‖P‖ ≤ _
  conv => lhs; rw [← eq]
  apply (L.toContinuousLinearMap.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro v
  rw [Real.norm_eq_abs]
  exact (hi v x hx).trans ((hR (mem_range_self v)).trans (le_abs_self _))

open Transport.Native RicciFlow

theorem localRegularity [M.model.Boundaryless] {N : Manifold} {f : M → N}
    {G : ℝ → RiemannianMetric N} {x : M} {z : Model M} {t : ℝ} {L : Set ℝ}
    (hz : z ∈ (extChartAt M.model x).target) (ht : t ∈ I)
    (hl : L ∈ 𝓝[I] t) (hg : SmoothMetrics G L)
    (hf : ContMDiffAt M.model N.model ∞ f ((extChartAt M.model x).symm z))
    (j k : Fin M.dim) :
    ContDiffWithinAt ℝ ∞ (fun w : Model M × ℝ => pulledCoefficient f (G w.2) x j k w.1)
      ((extChartAt M.model x).target ×ˢ I) (z,t) := by
  let c := extChartAt M.model x
  let y := c.symm z
  let a := f y
  let S := (extChartAt N.model a).source
  let D := c.target ×ˢ I
  let u := (z,t)
  let b := fun w : Model M × ℝ => c.symm w.1
  let r := fun w : Model M × ℝ => (w.2,f (b w))
  have hy : y ∈ c.source := c.map_target hz
  have ha : a ∈ S := mem_extChartAt_source a
  have os : IsOpen S := isOpen_extChartAt_source a
  have cb : ContMDiffAt 𝓘(ℝ, Model M × ℝ) M.model ∞ b u :=
    ((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)).comp u contDiffAt_fst.contMDiffAt
  have cr : ContMDiffAt 𝓘(ℝ, Model M × ℝ) (𝓘(ℝ, ℝ).prod N.model) ∞ r u :=
    contDiffAt_snd.contMDiffAt.prodMk (hf.comp u cb)
  have near : ∀ᶠ w in 𝓝[D] u, f (b w) ∈ S :=
    ((hf.comp u cb).continuousAt.continuousWithinAt).eventually
      (eventually_mem_set.mpr (os.mem_nhds ha))
  have times : ∀ᶠ w in 𝓝[D] u, w.2 ∈ L :=
    (continuous_snd.continuousWithinAt.tendsto_nhdsWithin (s := D)
      (t := I) (x := u) (fun _ hw => hw.2)) hl
  let X := fun l w => mfderiv M.model N.model f (b w) (chartFrame x (b w) l)
  have co (l i) : ContMDiffAt 𝓘(ℝ, Model M × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun w => coframe a i (f (b w)) (X l w)) u := by
    let V : TangentBundle M.model M := ⟨y,chartFrame x y l⟩
    have he : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) a :=
      contMDiffAt_extChartAt
    have hs := (extend_smooth x (basis x l)).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds hy)
    have h1 := hf.contMDiffAt_tangentMap (X := V) (m := ∞) (by simp)
    have h2 := he.contMDiffAt_tangentMap (X := tangentMap M.model N.model f V)
      (m := ∞) (by simp)
    have h3 := (contMDiff_snd_tangentBundle_modelSpace (Model N) 𝓘(ℝ, Model N)
      (n := ∞)).contMDiffAt.comp y (h2.comp y (h1.comp y hs))
    exact ((ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y h3).comp u cb
  let g := fun i l (w : Model M × ℝ) =>
    (G w.2).g (f (b w)) (coordField a i (f (b w))) (coordField a l (f (b w)))
  have cg (i l) : ContMDiffWithinAt 𝓘(ℝ, Model M × ℝ) 𝓘(ℝ, ℝ) ∞ (g i l) D u := by
    have h := hg S os _ _ (extend_smooth a (basis a i)) (extend_smooth a (basis a l))
      (r u) ⟨mem_of_mem_nhdsWithin ht hl,ha⟩
    apply (h.comp' u (cr.contMDiffWithinAt (s := D))).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (times.and near)
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  refine (ContMDiffWithinAt.sum (t := Finset.univ) fun l _ => (co k l).contMDiffWithinAt.mul
    (ContMDiffWithinAt.sum (t := Finset.univ) fun i _ => (co j i).contMDiffWithinAt.mul (cg i l))).congr_of_eventuallyEq_of_mem
    ?_ (show u ∈ D from ⟨hz,ht⟩)
  filter_upwards [near] with w hw
  change (G w.2).g (f (b w)) (X j w) (X k w) = _
  conv => lhs; rw [← coframe_span hw (X j w),← coframe_span hw (X k w)]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,g,Pi.mul_apply]

theorem slab (hc : Convex ℝ I) (ha : a ∈ I) {T : Set ℝ}
    (ht : IsCompact T) (hs : T ⊆ I) :
    ∃ L, IsCompact L ∧ Convex ℝ L ∧ a ∈ L ∧ L ⊆ I ∧ ∀ t ∈ T, L ∈ 𝓝[I] t := by
  obtain ⟨u,hu⟩ := (ht.insert a).exists_isLeast (insert_nonempty a T)
  obtain ⟨v,hv⟩ := (ht.insert a).exists_isGreatest (insert_nonempty a T)
  have sub := insert_subset ha hs
  have left : ∃ l ∈ I, l ≤ u ∧ ∀ t : ℝ, u ≤ t → Ici l ∈ 𝓝[I] t := by
    by_cases e : ∃ l ∈ I, l < u
    · obtain ⟨l,h,e⟩ := e
      exact ⟨l,h,e.le,fun _ h' => mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (e.trans_le h'))⟩
    exact ⟨u,sub hu.1,le_rfl,fun _ _ => mem_of_superset self_mem_nhdsWithin
      fun y hy => le_of_not_gt fun h => e ⟨y,hy,h⟩⟩
  have right : ∃ r ∈ I, v ≤ r ∧ ∀ t : ℝ, t ≤ v → Iic r ∈ 𝓝[I] t := by
    by_cases e : ∃ r ∈ I, v < r
    · obtain ⟨r,h,e⟩ := e
      exact ⟨r,h,e.le,fun _ h' => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (h'.trans_lt e))⟩
    exact ⟨v,sub hv.1,le_rfl,fun _ _ => mem_of_superset self_mem_nhdsWithin
      fun y hy => le_of_not_gt fun h => e ⟨y,hy,h⟩⟩
  obtain ⟨l,hl,lu,el⟩ := left
  obtain ⟨r,hr,vr,er⟩ := right
  exact ⟨Icc l r,isCompact_Icc,convex_Icc _ _,
    ⟨lu.trans (hu.2 (mem_insert _ _)),(hv.2 (mem_insert _ _)).trans vr⟩,
    hc.ordConnected.out hl hr,fun t h => inter_mem (el t (hu.2 (mem_insert_of_mem _ h)))
      (er t (hv.2 (mem_insert_of_mem _ h)))⟩

theorem regular [M.model.Boundaryless] (E : Comparison p q) (d : FlowData B a I J F)
    (x : M) (j k : Fin M.dim) (K : Set (Model M × ℝ)) (hc : IsCompact K)
    (hs : K ⊆ (extChartAt M.model x).target ×ˢ I) :
    ∀ᶠ i in atTop, ∀ z ∈ K, ContDiffWithinAt ℝ ∞
      (fun w : Model M × ℝ => pulledCoefficient (E.map i) (F i w.2) x j k w.1)
      ((extChartAt M.model x).target ×ˢ I) z := by
  obtain ⟨L,hl,hv,ha,hi,hL⟩ := slab d.1 d.2.1 (hc.image continuous_snd)
    (image_subset_iff.mpr fun _ h => (hs h).2)
  obtain ⟨_,hg⟩ := d.2.2.2 L hl hv ha hi
  have hz : Prod.fst '' K ⊆ (extChartAt M.model x).target :=
    image_subset_iff.mpr fun _ h => (hs h).1
  have cp := (hc.image continuous_fst).image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).continuousOn.mono hz)
  filter_upwards [hg,E.pointedEmbedding,E.exhausts _ cp] with i gi ei si z h
  exact localRegularity (hs h).1 (hs h).2 (hL _ (mem_image_of_mem _ h)) gi.2.1.1
    (ei.2.2.2.1.contMDiffAt ((E.opened i).mem_nhds
      (si (mem_image_of_mem _ (mem_image_of_mem _ h))))) j k

def directions (M : Manifold) : Module.Basis (Fin M.dim ⊕ Unit) ℝ (Model M × ℝ) :=
  (Pi.basisFun ℝ (Fin M.dim)).prod (Module.Basis.singleton Unit ℝ)

/-- Testing a word of coordinate directions, with inr denoting time. -/
def MixedBounds (E : Comparison p q) (F : ∀ i, ℝ → RiemannianMetric (A i)) (I : Set ℝ) :=
  ∀ (x : M) (j k : Fin M.dim) (K : Set (Model M × ℝ)), IsCompact K →
    K ⊆ (extChartAt M.model x).target ×ˢ I →
    ∀ (m : ℕ) (v : Fin m → Fin M.dim ⊕ Unit), ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      |iteratedFDerivWithin ℝ m
        (fun w : Model M × ℝ => pulledCoefficient (E.map i) (F i w.2) x j k w.1)
        ((extChartAt M.model x).target ×ˢ I) z (fun r => directions M (v r))| ≤ C

theorem extract (hm : M.kind = .euclidean)
    (hb : sliceAlong E B b) (d : FlowData B a I J F)
    (ex : ∀ D : Set ℝ, IsCompact D → D ⊆ I → ∀ᶠ i in atTop, D ⊆ J i)
    (he : Estimates B F a I) (h : I.Nontrivial → MixedBounds E F I) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : ℝ → RiemannianMetric M),
      flowAlong (restrict E ψ hψ) (fun i => J (ψ i)) (fun i => F (ψ i)) I H := by
  let : M.model.Boundaryless := boundaryless hm
  exact fromBounds hm hb d ex he fun hn x j k =>
    ofComponents (directions M) (regular E d x j k) (h hn x j k)

omit [FiniteDimensional ℝ X] in
theorem timeWord {L : Set ℝ} {z : X} {f : X × ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (p : UniqueDiffOn ℝ D) (q : UniqueDiffOn ℝ I) (hz : z ∈ D)
    (reg : ∀ t ∈ L, ContDiffWithinAt ℝ ∞ f (D ×ˢ I) (z,t))
    (zero : ∀ t ∈ L, f (z,t) = d 0 t)
    (succ : ∀ m t, t ∈ L → HasDerivWithinAt (d m) (d (m+1) t) L t)
    (m : ℕ) (t : ℝ) (ht : t ∈ I) (hl : L ∈ 𝓝[I] t) :
    iteratedFDerivWithin ℝ m f (D ×ˢ I) (z,t) (fun _ => (0,1)) = d m t := by
  induction m generalizing t with
  | zero =>
    rw [iteratedFDerivWithin_zero_apply]
    exact zero t (mem_of_mem_nhdsWithin ht hl)
  | succ m ih =>
    have htl := mem_of_mem_nhdsWithin ht hl
    have hz' : (z,t) ∈ D ×ˢ I := ⟨hz,ht⟩
    have h := (reg t htl).differentiableWithinAt_iteratedFDerivWithin (m := m)
      (by exact WithTop.coe_lt_coe.mpr (show (m : ℕ∞) < ⊤ by simp)) (by rw [insert_eq_of_mem hz']; exact p.prod q)
    let v : Fin m → X × ℝ := fun _ => (0,1)
    let g := fun s : ℝ => iteratedFDerivWithin ℝ m f (D ×ˢ I) (z,s) v
    have he : g =ᶠ[𝓝[I] t] d m := by
      filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr hl] with s hs hs'
      exact ih s hs hs'
    have h1 := ((succ m t htl).mono_of_mem_nhdsWithin hl).congr_of_eventuallyEq_of_mem he ht
    have h2 := ((h.continuousMultilinear_apply_const v).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t z).prodMk (hasDerivAt_id t)).hasDerivWithinAt
      (s := I) (fun s hs => ⟨hz,hs⟩))
    rw [fderivWithin_continuousMultilinear_apply_const_apply (p.prod q _ hz') h] at h2
    exact (h2.derivWithin (q t ht)).symm.trans (h1.derivWithin (q t ht))

theorem timeBounds [M.model.Boundaryless] (hb : sliceAlong E B b)
    (d : FlowData B a I J F) (he : Estimates B F a I) (hn : I.Nontrivial)
    (x : M) (j k : Fin M.dim) (K : Set (Model M × ℝ)) (hc : IsCompact K)
    (hs : K ⊆ (extChartAt M.model x).target ×ˢ I) (m : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, |iteratedFDerivWithin ℝ m
      (fun w : Model M × ℝ => pulledCoefficient (E.map i) (F i w.2) x j k w.1)
      ((extChartAt M.model x).target ×ˢ I) z (fun _ => (0,1))| ≤ C := by
  obtain ⟨L,hl,hv,ha,hi,hL⟩ := slab d.1 d.2.1 (hc.image continuous_snd)
    (image_subset_iff.mpr fun _ h => (hs h).2)
  have hz : Prod.fst '' K ⊆ (extChartAt M.model x).target :=
    image_subset_iff.mpr fun _ h => (hs h).1
  obtain ⟨C,hC⟩ := jetTime hb he x 0 ![j,k] _ (hc.image continuous_fst) hz L hl hv ha hi
  refine ⟨C m,?_⟩
  filter_upwards [hC,regular E d x j k _ ((hc.image continuous_fst).prod hl)
    (prod_mono hz hi)] with i h reg z hzk
  have hfst := mem_image_of_mem Prod.fst hzk
  have htl := hL _ (mem_image_of_mem Prod.snd hzk)
  obtain ⟨D,hD,hd⟩ := h _ hfst
  have e := timeWord (f := fun w : Model M × ℝ =>
      pulledCoefficient (E.map i) (F i w.2) x j k w.1) (d := D)
    (uniqueDiffOn_extChartAt_target x) (Patches.interval d.1 hn).unique (hz hfst)
    (L := L) (fun t ht => reg _ ⟨hfst,ht⟩) (fun t _ => by rw [hD]; rfl)
    (fun l t ht => (hd l t ht).2) m z.2 (hs hzk).2 htl
  exact e.symm ▸ (hd m z.2 (mem_of_mem_nhdsWithin (hs hzk).2 htl)).1

/-- The remaining estimates concern only words containing a spatial direction. -/
theorem mixedOfSpatial [M.model.Boundaryless] (hb : sliceAlong E B b)
    (d : FlowData B a I J F) (he : Estimates B F a I) (hn : I.Nontrivial)
    (h : ∀ (x : M) (j k : Fin M.dim) (K : Set (Model M × ℝ)), IsCompact K →
      K ⊆ (extChartAt M.model x).target ×ˢ I →
      ∀ (m : ℕ) (v : Fin m → Fin M.dim ⊕ Unit), (∃ r l, v r = Sum.inl l) →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
        |iteratedFDerivWithin ℝ m
          (fun w : Model M × ℝ => pulledCoefficient (E.map i) (F i w.2) x j k w.1)
          ((extChartAt M.model x).target ×ˢ I) z (fun r => directions M (v r))| ≤ C) :
    MixedBounds E F I := by
  intro x j k K hc hs m v
  by_cases hv : ∃ r l, v r = Sum.inl l
  · exact h x j k K hc hs m v hv
  have eq : (fun r => directions M (v r)) = fun _ => (0,1) := by
    funext r
    cases e : v r with
    | inl l => exact (hv ⟨r,l,e⟩).elim
    | inr u =>
      apply Prod.ext
      · exact Module.Basis.prod_apply_inr_fst _ _ _
      · simp [directions]
  rw [eq]
  exact timeBounds hb d he hn x j k K hc hs m

end IndexGeometry.GEO12.Support.SpacetimeExtraction

end

/-! ### Coordinate derivatives and bounded linear combinations of tensor components -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace IndexGeometry.GEO12.Support.SpacetimeExtraction
namespace Words
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Set X} {x : X} {f : X → ℝ}

def part (D : Set X) (a : X) (f : X → ℝ) (x : X) :=
  fderivWithin ℝ f D x a

def word (D : Set X) : List X → (X → ℝ) → X → ℝ
  | [], f => f
  | a :: w, f => part D a (word D w f)

def Loc (D : Set X) (f : X → ℝ) (x : X) :=
  x ∈ D ∧ ∀ᶠ y in 𝓝[D] x, ContDiffWithinAt ℝ ∞ f D y

theorem Loc.smooth (h : Loc D f x) : ContDiffWithinAt ℝ ∞ f D x :=
  h.2.self_of_nhdsWithin h.1

theorem Loc.near (h : Loc D f x) : ∀ᶠ y in 𝓝[D] x, Loc D f y :=
  (eventually_mem_nhdsWithin.and (eventually_eventually_nhdsWithin.mpr h.2))

theorem Loc.part (h : Loc D f x) (hd : UniqueDiffOn ℝ D) (a : X) :
    Loc D (part D a f) x := by
  refine ⟨h.1,?_⟩
  filter_upwards [h.near] with y hy
  exact hy.smooth.fderivWithin_right_apply contDiffWithinAt_const hd (by simp) hy.1

theorem Loc.word (h : Loc D f x) (hd : UniqueDiffOn ℝ D) (w : List X) :
    Loc D (word D w f) x := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ih.part hd a

theorem part_eq {g : X → ℝ} (hx : x ∈ D) (he : f =ᶠ[𝓝[D] x] g) (v : X) :
    part D v f x = part D v g x := by
  unfold part
  rw [he.fderivWithin_eq (he.self_of_nhdsWithin hx)]

theorem comm (h : Loc D f x) (hd : UniqueDiffOn ℝ D)
    (hc : D ⊆ closure (interior D)) (u v : X) :
    part D u (part D v f) x = part D v (part D u f) x := by
  have sym := h.smooth.isSymmSndFDerivWithinAt (by simp) hd (hc h.1) h.1
  have diff := (h.smooth.fderivWithin_right hd (m := ∞) (by simp) h.1).differentiableWithinAt (by simp)
  unfold part
  rw [fderivWithin_clm_apply (hd x h.1) diff (differentiableWithinAt_const v),
    fderivWithin_clm_apply (hd x h.1) diff (differentiableWithinAt_const u)]
  simpa using sym u v

theorem word_eq (h : Loc D f x) (hd : UniqueDiffOn ℝ D)
    {m : ℕ} (v : Fin m → X) :
    iteratedFDerivWithin ℝ m f D x v = word D (List.ofFn v) f x := by
  induction m generalizing x with
  | zero => simp [word,iteratedFDerivWithin_zero_apply]
  | succ m ih =>
    have diff := h.smooth.differentiableWithinAt_iteratedFDerivWithin (m := m)
      (WithTop.coe_lt_coe.mpr (show (m : ℕ∞) < ⊤ by simp))
      (by rw [insert_eq_of_mem h.1]; exact hd)
    rw [iteratedFDerivWithin_succ_apply_left,
      ← fderivWithin_continuousMultilinear_apply_const_apply (hd x h.1) diff,
      List.ofFn_succ,word]
    exact part_eq h.1 (h.near.mono fun y hy => ih hy (Fin.tail v)) _

theorem perm (hd : UniqueDiffOn ℝ D) (hc : D ⊆ closure (interior D))
    {u v : List X} (hp : u.Perm v) (h : Loc D f x) :
    word D u f x = word D v f x := by
  induction hp generalizing x with
  | nil => rfl
  | cons a _ ih =>
    exact part_eq h.1 (h.near.mono fun _ hy => ih hy) a
  | swap a b l => exact comm (h.word hd l) hd hc b a
  | trans _ _ ih ik => exact (ih h).trans (ik h)

theorem append (D : Set X) (v w : List X) (f : X → ℝ) :
    word D (v ++ w) f = word D v (word D w f) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.cons_append,word,ih]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem sort {ι : Type} (e : ι → X) (t : X) (v : List (ι ⊕ Unit)) :
    ∃ (m : ℕ) (w : List ι), (v.map (Sum.elim e fun _ => t)).Perm
      (List.replicate m t ++ w.map e) := by
  induction v with
  | nil => exact ⟨0,[],.nil⟩
  | cons b v ih =>
    obtain ⟨m,w,hw⟩ := ih
    cases b with
    | inl i =>
      refine ⟨m,i::w, (hw.cons (e i)).trans ?_⟩
      exact (List.perm_middle).symm
    | inr u =>
      refine ⟨m+1,w,?_⟩
      rw [List.replicate_succ,List.cons_append]
      exact hw.cons t

/-- Commute the time directions to the outside, retaining their multiplicity. -/
theorem ordered {ι : Type} (e : ι → X) (t : X) {k : ℕ} (v : Fin k → ι ⊕ Unit) :
    ∃ (m : ℕ) (w : List ι), ∀ {D : Set X} {x : X} {f : X → ℝ},
      UniqueDiffOn ℝ D → D ⊆ closure (interior D) → Loc D f x →
      iteratedFDerivWithin ℝ k f D x (fun j => Sum.elim e (fun _ => t) (v j)) =
      iteratedFDerivWithin ℝ m (word D (w.map e) f) D x (fun _ => t) := by
  obtain ⟨m,w,hw⟩ := sort e t (List.ofFn v)
  refine ⟨m,w,?_⟩
  intro D x f hd hc h
  rw [List.map_ofFn] at hw
  rw [word_eq h hd,word_eq (h.word hd _) hd,List.ofFn_const,
    ← append]
  exact perm hd hc hw h

variable {I : Set ℝ}
def slicePart (a : X) (F : X × ℝ → ℝ) (z : X × ℝ) :=
  fderiv ℝ (fun y => F (y,z.2)) z.1 a

def slices : List X → (X × ℝ → ℝ) → X × ℝ → ℝ
  | [], F => F
  | a :: w, F => slicePart a (slices w F)

theorem slice_eq {F : X × ℝ → ℝ} {z : X × ℝ} (ho : IsOpen D)
    (_hd : UniqueDiffOn ℝ (D ×ˢ I)) (h : Loc (D ×ˢ I) F z) (a : X) :
    part (D ×ˢ I) (a,0) F z = slicePart a F z := by
  let b := fun y : X => (y,z.2)
  have hb : HasFDerivAt b (ContinuousLinearMap.inl ℝ X ℝ) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hf := ((h.smooth.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
    z.1 hb.hasFDerivWithinAt (show MapsTo b D (D ×ˢ I) from fun y hy => ⟨hy,h.1.2⟩)).hasFDerivAt (ho.mem_nhds h.1.1)
  unfold slicePart
  change _ = fderiv ℝ (F ∘ b) z.1 a
  rw [hf.fderiv]
  rfl

theorem slices_eq {F : X × ℝ → ℝ} {z : X × ℝ} (ho : IsOpen D)
    (hd : UniqueDiffOn ℝ (D ×ˢ I)) (h : Loc (D ×ˢ I) F z) (w : List X) :
    word (D ×ˢ I) (w.map fun a => (a,0)) F z = slices w F z := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,word,slices,slice_eq ho hd (h.word hd _)]
    unfold slicePart
    have he : (fun y => word (D ×ˢ I) (w.map fun a => (a,(0:ℝ))) F (y,z.2)) =ᶠ[𝓝 z.1]
        (fun y => slices w F (y,z.2)) := by
      have ht : Tendsto (fun y : X => (y,z.2)) (𝓝 z.1) (𝓝[D ×ˢ I] z) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.prodMk_nhds tendsto_const_nhds,
          (eventually_mem_set.mpr (ho.mem_nhds h.1.1)).mono fun _ hy => ⟨hy,h.1.2⟩⟩
      exact (ht.eventually h.near).mono fun _ hy => ih hy
    rw [he.fderiv_eq]

end Words
namespace Coeff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {a b : ℕ → X → ℝ}

def step (v : X) (a : ℕ → X → ℝ) := fun i x => fderiv ℝ (a i) x v

/-- A uniform bound and differentiability near each test point. The neighborhoods may depend on the index. -/
def Base (K : Set X) (a : ℕ → X → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (a i) y ∧ |a i y| ≤ C

def Order (K : Set X) : ℕ → (ℕ → X → ℝ) → Prop
  | 0, a => Base K a
  | n+1, a => Base K a ∧ ∀ v, Order K n (step v a)

def Good (K : Set X) (a : ℕ → X → ℝ) := ∀ n, Order K n a

variable {n : ℕ}

theorem Order.base (h : Order K n a) : Base K a := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Order.down (h : Order K (n+1) a) : Order K n a := by
  induction n generalizing a with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun v => ih (h.2 v)⟩

theorem Base.diff (h : Base K a) : ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (a i) y := by
  obtain ⟨_,h⟩ := h
  exact h.mono fun i hi x hx => (hi x hx).mono fun _ hy => hy.1

def Agree (K : Set X) (a b : ℕ → X → ℝ) :=
  ∀ᶠ i in atTop, ∀ x ∈ K, a i =ᶠ[𝓝 x] b i

theorem Base.congr (h : Base K a) (e : Agree K a b) : Base K b := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [h,e] with i hi ei x hx
  filter_upwards [hi x hx,(ei x hx).eventuallyEq_nhds] with y hy ey
  exact ⟨hy.1.congr_of_eventuallyEq ey.symm,ey.eq_of_nhds ▸ hy.2⟩

theorem Order.congr (h : Order K n a) (e : Agree K a b) : Order K n b := by
  induction n generalizing a b with
  | zero => exact h.base.congr e
  | succ n ih =>
    refine ⟨h.base.congr e,fun v => ih (h.2 v) ?_⟩
    filter_upwards [e] with i hi x hx
    filter_upwards [(hi x hx).eventuallyEq_nhds] with y hy
    exact congrArg (fun L : X →L[ℝ] ℝ => L v) hy.fderiv_eq

theorem Base.add (ha : Base K a) (hb : Base K b) : Base K (a+b) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  refine ⟨A+B,?_⟩
  filter_upwards [ha,hb] with i hi hj x hx
  filter_upwards [hi x hx,hj x hx] with y hy hz
  exact ⟨hy.1.add hz.1,(abs_add_le _ _).trans (add_le_add hy.2 hz.2)⟩

theorem Base.mul (ha : Base K a) (hb : Base K b) : Base K (a*b) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  refine ⟨A*B,?_⟩
  filter_upwards [ha,hb] with i hi hj x hx
  filter_upwards [hi x hx,hj x hx] with y hy hz
  refine ⟨hy.1.mul hz.1,?_⟩
  exact (abs_mul _ _).le.trans (mul_le_mul hy.2 hz.2 (abs_nonneg _) ((abs_nonneg _).trans hy.2))

theorem Order.add (ha : Order K n a) (hb : Order K n b) : Order K n (a+b) := by
  induction n generalizing a b with
  | zero => exact ha.base.add hb.base
  | succ n ih =>
    refine ⟨ha.base.add hb.base,fun v => ?_⟩
    have h : Order K n (step v a + step v b) := by
      exact ih (ha.2 v) (hb.2 v)
    apply h.congr
    filter_upwards [ha.base.diff,hb.base.diff] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz
    simp [step,fderiv_add hy hz]

theorem Order.mul (ha : Order K n a) (hb : Order K n b) : Order K n (a*b) := by
  induction n generalizing a b with
  | zero => exact ha.base.mul hb.base
  | succ n ih =>
    refine ⟨ha.base.mul hb.base,fun v => ?_⟩
    apply ((ih ha.down (hb.2 v)).add (ih hb.down (ha.2 v))).congr
    filter_upwards [ha.base.diff,hb.base.diff] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz
    simp [step,fderiv_mul hy hz]

theorem constant (K : Set X) (c : ℝ) : Good K (fun _ _ => c) := by
  have base (r : ℝ) : Base K (fun _ _ => r) :=
    ⟨|r|,Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ =>
      ⟨differentiableAt_const _,le_rfl⟩⟩
  intro n
  induction n generalizing c with
  | zero => exact base c
  | succ n ih =>
    refine ⟨base c,fun v => ?_⟩
    unfold step
    simpa using ih 0

theorem Good.add (ha : Good K a) (hb : Good K b) : Good K (a+b) :=
  fun n => (ha n).add (hb n)

theorem Good.mul (ha : Good K a) (hb : Good K b) : Good K (a*b) :=
  fun n => (ha n).mul (hb n)

theorem Good.deriv (ha : Good K a) (v : X) : Good K (step v a) :=
  fun n => (ha (n+1)).2 v

theorem Good.inv (ha : Good K a)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, c ≤ |a i y|) :
    Good K a⁻¹ := by
  obtain ⟨c,hc,hl⟩ := h
  have base : Base K a⁻¹ := by
    refine ⟨c⁻¹,?_⟩
    filter_upwards [(ha 0).base.diff,hl] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz
    refine ⟨hy.inv (abs_pos.mp (hc.trans_le hz)),(abs_inv _).le.trans ?_⟩
    simpa only [one_div] using one_div_le_one_div_of_le hc hz
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    refine ⟨base,fun v => ?_⟩
    apply (((constant K (-1) n).mul (ih.mul ih)).mul (ha.deriv v n)).congr
    filter_upwards [(ha 0).base.diff,hl] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz
    have e := (hasFDerivAt_inv (abs_pos.mp (hc.trans_le hz))).comp y hy.hasFDerivAt
    change -1 * ((a i y)⁻¹ * (a i y)⁻¹) * (fderiv ℝ (a i) y v) =
      fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ a i) y v
    rw [e.fderiv]
    simp [ContinuousLinearMap.toSpanSingleton_apply,pow_two,mul_comm]

theorem sum {ι : Type} (s : Finset ι) {a : ι → ℕ → X → ℝ}
    (h : ∀ i, Good K (a i)) : Good K (fun j x => ∑ i ∈ s, a i j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant K 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {a : ι → ℕ → X → ℝ}
    (h : ∀ i, Good K (a i)) : Good K (fun j x => ∏ i ∈ s, a i j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact constant K 1
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ℕ → X → Matrix ι ι ℝ}

theorem det (h : ∀ i j, Good K (fun n x => G n x i j)) :
    Good K (fun n x => (G n x).det) := by
  simp_rw [Matrix.det_apply']
  exact sum _ fun σ => (constant K _).mul (prod _ fun i => h (σ i) i)

theorem inverse (h : ∀ i j, Good K (fun n x => G n x i j))
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, c ≤ |(G n y).det|)
    (i j : ι) : Good K (fun n x => (G n x)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply ((det h).inv hl).mul
  apply det (G := fun n x => (G n x).updateRow j (Pi.single i 1))
  intro l m
  by_cases e : l = j
  · subst l
    simp only [Matrix.updateRow_self]
    exact constant K _
  · simp only [Matrix.updateRow_ne e]
    exact h l m
end Coeff

namespace Expansion
open Words
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {L : Set ℝ}
abbrev Family (X : Type) := ℕ → X × ℝ → ℝ
variable {J : Family X → Prop} {f g : Family X}

def Germ (K : Set X) (f g : Family X) :=
  ∀ᶠ i in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ t, f i (y,t) = g i (y,t)

def Regular (K : Set X) (f : Family X) :=
  ∀ᶠ i in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ t, DifferentiableAt ℝ (fun z => f i (z,t)) y

def scale (a : ℕ → X → ℝ) (f : Family X) : Family X :=
  fun i z => a i z.1 * f i z

def Tower (K : Set X) (L : Set ℝ) (f : Family X) :=
  ∃ C : ℕ → ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∃ D : ℕ → ℝ → ℝ,
    D 0 = (fun t => f i (z,t)) ∧ ∀ m t, t ∈ L →
      |D m t| ≤ C m ∧ HasDerivWithinAt (D m) (D (m+1) t) L t

/-- Finite linear combinations of jet evaluations with time-independent coefficients.
The germ relation allows restriction to the domains of the comparison maps. -/
inductive Span (K : Set X) (J : Family X → Prop) : Family X → Prop
  | seed {f : Family X} : J f → Span K J f
  | zero : Span K J 0
  | add {f g : Family X} : Span K J f → Span K J g → Span K J (f+g)
  | mul {a : ℕ → X → ℝ} {f : Family X} : Coeff.Good K a → Span K J f → Span K J (scale a f)
  | congr {f g : Family X} : Span K J f → Germ K f g → Span K J g

theorem Span.sum {ι : Type} (s : Finset ι) {f : ι → Family X}
    (h : ∀ l, Span K J (f l)) : Span K J (fun i z => ∑ l ∈ s, f l i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Span.tower (h : Span K J f) (b : ∀ f, J f → Tower K L f) : Tower K L f := by
  induction h with
  | seed h => exact b _ h
  | zero =>
    exact ⟨fun _ => 0,Eventually.of_forall fun _ _ _ =>
      ⟨fun _ _ => 0,rfl,fun _ _ _ => ⟨by simp,hasDerivWithinAt_const _ _ _⟩⟩⟩
  | @add f g _ _ ih ik =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ik
    refine ⟨fun m => A m+B m,?_⟩
    filter_upwards [hA,hB] with i hi hj z hz
    obtain ⟨D,hD,hd⟩ := hi z hz
    obtain ⟨E,hE,he⟩ := hj z hz
    refine ⟨D+E,by rw [Pi.add_apply,hD,hE]; rfl,fun m t ht => ?_⟩
    exact ⟨(abs_add_le _ _).trans (add_le_add (hd m t ht).1 (he m t ht).1),
      (hd m t ht).2.add (he m t ht).2⟩
  | @mul a f ha _ ih =>
    obtain ⟨A,hA⟩ := (ha 0).base
    obtain ⟨B,hB⟩ := ih
    refine ⟨fun m => A * |B m|,?_⟩
    filter_upwards [hA,hB] with i hi hj z hz
    obtain ⟨D,hD,hd⟩ := hj z hz
    refine ⟨fun m t => a i z * D m t,by simp only [hD]; rfl,fun m t ht => ?_⟩
    have h := (hi z hz).self_of_nhds.2
    exact ⟨(abs_mul _ _).le.trans (mul_le_mul h ((hd m t ht).1.trans (le_abs_self _))
      (abs_nonneg _) ((abs_nonneg _).trans h)),(hd m t ht).2.const_mul _⟩
  | congr _ e ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨A,?_⟩
    filter_upwards [hA,e] with i hi he z hz
    obtain ⟨D,hD,hd⟩ := hi z hz
    exact ⟨D,hD.trans (funext (he z hz).self_of_nhds),hd⟩

theorem Span.reg (h : Span K J f) (r : ∀ f, J f → Regular K f) : Regular K f := by
  induction h with
  | seed h => exact r _ h
  | zero => exact Eventually.of_forall fun _ _ _ =>
      Eventually.of_forall fun _ _ => differentiableAt_const _
  | add _ _ ih ik =>
    filter_upwards [ih,ik] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz t
    exact (hy t).add (hz t)
  | mul ha _ ih =>
    filter_upwards [(ha 0).base.diff,ih] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz t
    exact hy.mul (hz t)
  | congr _ e ih =>
    filter_upwards [ih,e] with i hi hj x hx
    filter_upwards [hi x hx,eventually_eventually_nhds.mpr (hj x hx)] with y hy hz t
    exact (hy t).congr_of_eventuallyEq (hz.mono fun _ he => (he t).symm)

theorem Span.step (h : Span K J f) (v : X)
    (r : ∀ f, J f → Regular K f)
    (s : ∀ f, J f → Span K J (fun i => slicePart v (f i))) :
    Span K J (fun i => slicePart v (f i)) := by
  induction h with
  | seed h => exact s _ h
  | zero =>
    apply Span.zero.congr
    exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ _ => by simp [slicePart]
  | @add f g hf hg ih ik =>
    apply (ih.add ik).congr
    filter_upwards [hf.reg r,hg.reg r] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz t
    simp [slicePart,fderiv_fun_add (hy t) (hz t)]
  | @mul a f ha hf ih =>
    apply ((Span.mul ha ih).add (.mul (ha.deriv v) hf)).congr
    filter_upwards [(ha 0).base.diff,hf.reg r] with i hi hj x hx
    filter_upwards [hi x hx,hj x hx] with y hy hz t
    simp [slicePart,scale,Coeff.step,fderiv_fun_mul hy (hz t)]
    exact mul_comm _ _
  | congr _ e ih =>
    apply ih.congr
    filter_upwards [e] with i hi x hx
    filter_upwards [eventually_eventually_nhds.mpr (hi x hx)] with y hy t
    unfold slicePart
    exact congrArg (fun L : X →L[ℝ] ℝ => L v)
      (Filter.EventuallyEq.fderiv_eq (hy.mono fun _ he => he t))

theorem Span.spatial {ι : Type} (e : ι → X) (h : Span K J f)
    (r : ∀ f, J f → Regular K f)
    (s : ∀ l f, J f → Span K J (fun i => slicePart (e l) (f i))) (w : List ι) :
    Span K J (fun i => slices (w.map e) (f i)) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ih.step _ r (s a)
end Expansion
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set X} {f : ℕ → X → Y} {g : X → Y}
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ Y] in
theorem Bounds.baseCoeff (h : Bounds D f) (ho : IsOpen D)
    {K : Set X} (hk : IsCompact K) (hs : K ⊆ D) (L : Y →L[ℝ] ℝ) :
    (∀ᶠ i in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (f i) y) ∧
      Coeff.Base K (fun i => L ∘ f i) := by
  obtain ⟨W,hw,hkW,hwD⟩ := exists_compact_between hk ho hs
  have reg : ∀ᶠ i in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (f i) y := by
    filter_upwards [h.reg W hw hwD] with i hi x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (hkW hx)] with y hy
    exact (hi y hy).contDiffAt (ho.mem_nhds (hwD hy))
  have base : Coeff.Base K (fun i => L ∘ f i) := by
    obtain ⟨C,hC⟩ := h.jets W hw hwD 0
    refine ⟨‖L‖*C,?_⟩
    filter_upwards [reg,hC] with i hi hj x hx
    filter_upwards [hi x hx,mem_interior_iff_mem_nhds.mp (hkW hx)] with y hy hz
    refine ⟨L.differentiableAt.comp y (hy.differentiableAt (by simp)),?_⟩
    rw [← Real.norm_eq_abs]
    have e := hj y hz
    rw [norm_iteratedFDerivWithin_zero] at e
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  exact ⟨reg,base⟩

theorem Bounds.coeff (h : Bounds D f) (ho : IsOpen D)
    {K : Set X} (hk : IsCompact K) (hs : K ⊆ D) (L : Y →L[ℝ] ℝ) :
    Coeff.Good K (fun i => L ∘ f i) := by
  intro n
  induction n generalizing Y with
  | zero => exact (h.baseCoeff ho hk hs L).2
  | succ n ih =>
    obtain ⟨reg,base⟩ := h.baseCoeff ho hk hs L
    refine ⟨base,fun v => ?_⟩
    let P := L.comp (ContinuousLinearMap.apply ℝ Y v)
    have next := h.next (Patches.of_open ho)
    have g : Coeff.Order K n (fun i => P ∘ fderivWithin ℝ (f i) D) := by
      exact ih next P
    apply g.congr
    filter_upwards [reg] with i hi x hx
    filter_upwards [hi x hx,ho.mem_nhds (hs hx)] with y hy hz
    unfold Coeff.step
    rw [Function.comp_apply,fderivWithin_of_isOpen ho hz,
      fderiv_comp y L.differentiableAt (hy.differentiableAt (by simp)),L.fderiv]
    rfl

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem uniformLower {K : Set X} (hk : IsCompact K)
    {u : ℕ → X → ℝ} {v : X → ℝ} (hv : ContinuousOn v K)
    (hp : ∀ x ∈ K, v x ≠ 0)
    (h : ∀ x ∈ K, Tendsto (fun p : ℕ × X => u p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (v x))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, c ≤ |u i y| := by
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c < |v x| := by
    rcases K.eq_empty_or_nonempty with e|ne
    · exact ⟨1,zero_lt_one,by simp [e]⟩
    obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ne hv.abs
    obtain ⟨c,hc,hlt⟩ := exists_between (abs_pos.mpr (hp x hx))
    exact ⟨c,hc,fun y hy => hlt.trans_le (hmin hy)⟩
  have m : {p : ℕ × X | c ≤ |u p.1 p.2|} ∈ (atTop ×ˢ 𝓝ˢ K) := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro x hx
    exact (h x hx).abs.eventually (le_mem_nhds (hc' x hx))
  obtain ⟨A,hA,B,hB,s⟩ := mem_prod_iff.mp m
  exact ⟨c,hc,eventually_of_mem hA fun i hi x hx =>
    eventually_of_mem (mem_nhdsSet_iff_forall.mp hB x hx) fun y hy => @s (i,y) ⟨hi,hy⟩⟩

end IndexGeometry.GEO12.Support.SpacetimeExtraction

end

/-! ### Local coordinates from a nonsingular parametrization -/

noncomputable section
open Filter Set VectorField
open scoped Manifold Topology ContDiff Matrix
namespace IndexGeometry.GEO12.Support.SpacetimeExtraction
open Geometry Transport.Native TensorCalculus
namespace LocalFrame
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem rightInv {P : X →L[ℝ] Y} {Q : Y →L[ℝ] X}
    (h : P.IsInvertible) (e : P.comp Q = ContinuousLinearMap.id ℝ Y) :
    Q = P.inverse := by
  ext v
  exact (h.inverse_apply_eq.mpr (congrArg (fun f : Y →L[ℝ] Y => f v) e).symm).symm

theorem inverse [CompleteSpace X] {f : X → Y} {x : X}
    (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z ∧ (fderiv ℝ f z).IsInvertible) :
    ∃ g : Y → X, (g ∘ f =ᶠ[𝓝 x] id) ∧
      ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ g y ∧ (fderiv ℝ g y).IsInvertible := by
  have hf := h.self_of_nhds.1
  obtain ⟨e,he⟩ := h.self_of_nhds.2
  have ha : HasFDerivAt f (e : X →L[ℝ] Y) x := he.symm ▸
    (hf.differentiableAt (by simp)).hasFDerivAt
  let p := hf.toOpenPartialHomeomorph f ha (by simp)
  have hx : x ∈ p.source := hf.mem_toOpenPartialHomeomorph_source ha (by simp)
  have hy : f x ∈ p.target := p.map_source hx
  refine ⟨p.symm,eventuallyEq_of_mem (p.open_source.mem_nhds hx) (fun z hz => p.left_inv hz),?_⟩
  have ht : Tendsto p.symm (𝓝 (f x)) (𝓝 x) := by
    have t := (p.continuousAt_symm hy).tendsto
    rwa [show p.symm (f x) = x from p.left_inv hx] at t
  filter_upwards [ht.eventually h,p.open_target.mem_nhds hy] with y hz hyt
  obtain ⟨d,hd⟩ := hz.2
  have hd' : HasFDerivAt f (d : X →L[ℝ] Y) (p.symm y) := by
    rw [hd]
    exact (hz.1.differentiableAt (by simp)).hasFDerivAt
  have hg := p.contDiffAt_symm hyt hd' hz.1
  refine ⟨hg,?_⟩
  have eq : f ∘ p.symm =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem (p.open_target.mem_nhds hyt) fun _ h => p.right_inv h
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd'.differentiableAt (hg.differentiableAt (by simp)),fderiv_id] at de
  rw [rightInv hz.2 de]
  exact hz.2.inverse

variable {N : Manifold} {f : X → N} {x : X}

def Param (f : X → N) (x : X) :=
  ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,X) N.model ∞ f z ∧
    (mfderiv 𝓘(ℝ,X) N.model f z).IsInvertible

theorem Param.inverse [CompleteSpace X] (h : Param f x) :
    ∃ g : N → X, (g ∘ f =ᶠ[𝓝 x] id) ∧
      ∀ᶠ y in 𝓝 (f x), ContMDiffAt N.model 𝓘(ℝ,X) ∞ g y ∧
        (mfderiv N.model 𝓘(ℝ,X) g y).IsInvertible := by
  let c := extChartAt N.model (f x)
  have hs : c.source ∈ 𝓝 (f x) := extChartAt_source_mem_nhds _
  have hc (y) (hy : y ∈ c.source) : ContMDiffAt N.model 𝓘(ℝ,Model N) ∞ c y :=
    contMDiffAt_extChartAt' (by simpa [c] using hy)
  have hx := (show ∀ᶠ z in 𝓝 x, _ from h).self_of_nhds.1
  have ok : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (c ∘ f) z ∧
      (fderiv ℝ (c ∘ f) z).IsInvertible := by
    filter_upwards [h,hx.continuousAt.preimage_mem_nhds hs] with z hz hy
    have a := hc _ hy
    refine ⟨(a.comp z hz.1).contDiffAt,?_⟩
    have t := (isInvertible_mfderiv_extChartAt (I := N.model) (x := f x)
      (show f z ∈ c.source from hy)).comp hz.2
    have s : (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Model N) (c ∘ f) z).IsInvertible := by
      rw [mfderiv_comp _ (a.mdifferentiableAt (by simp)) (hz.1.mdifferentiableAt (by simp))]
      exact t
    simpa only [mfderiv_eq_fderiv,ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] using s
  obtain ⟨g,eg,hg⟩ := LocalFrame.inverse ok
  refine ⟨g ∘ c,eg,?_⟩
  filter_upwards [hs,(hc _ (mem_of_mem_nhds hs)).continuousAt.eventually hg] with y hy gy
  refine ⟨gy.1.contMDiffAt.comp y (hc y hy),?_⟩
  rw [mfderiv_comp _ (gy.1.contMDiffAt.mdifferentiableAt (by simp))
    ((hc y hy).mdifferentiableAt (by simp))]
  exact (show (mfderiv 𝓘(ℝ,Model N) 𝓘(ℝ,X) g (c y)).IsInvertible by
    simpa only [mfderiv_eq_fderiv,ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] using gy.2).comp
    (isInvertible_mfderiv_extChartAt hy)

def push (f : X → N) (z v : X) : Tangent N (f z) :=
  mfderiv 𝓘(ℝ,X) N.model f z v

def fixed (v : X) : ∀ y : X, TangentSpace 𝓘(ℝ,X) y := fun _ => v

theorem fixedSmooth (v x : X) :
    ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X).tangent ∞
      (fun y => (⟨y,fixed v y⟩ : TangentBundle 𝓘(ℝ,X) X)) x :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

/-- Pull constant fields back along a local left inverse. This gives commuting extensions of the pushed vectors. -/
theorem frame [CompleteSpace X] (h : Param f x) :
    ∃ (U : Set N) (V : X → TangentField N), IsOpen U ∧ f x ∈ U ∧
      (∀ v, VectorFieldOn N U (V v)) ∧
      (∀ u v, bracket (V u) (V v) (f x) = 0) ∧
      ∀ᶠ z in 𝓝 x, ∀ v, V v (f z) = push f z v := by
  obtain ⟨g,e,hg⟩ := h.inverse
  let V := fun v => mpullback N.model 𝓘(ℝ,X) g (fixed v)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hg
  have H := hg.self_of_nhds
  refine ⟨U,V,ho,hx,?_,?_,?_⟩
  · intro v y hy
    exact ((fixedSmooth v _).mpullback_vectorField_preimage (hu hy).1
      (hu hy).2 (by simp)).contMDiffWithinAt
  · intro u v
    have : IsManifold N.model (minSmoothness ℝ 2) N := N.regular.of_le (by simp)
    refine (mpullback_mlieBracket
      ((fixedSmooth u _).mdifferentiableAt (by simp))
      ((fixedSmooth v _).mdifferentiableAt (by simp)) H.1 (by simp)).symm.trans ?_
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    have zero (w p : X) : fderivWithin ℝ (fixed w) univ p = 0 := by
      change fderivWithin ℝ (fun _ : X => w) univ p = 0
      simp
    simp only [mpullback, lieBracketWithin,zero]
    change (mfderiv N.model 𝓘(ℝ,X) g (f x)).inverse (0 - 0) = 0
    rw [sub_zero,map_zero]
  · have hf : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,X) N.model ∞ f z ∧
        (mfderiv 𝓘(ℝ,X) N.model f z).IsInvertible := h
    filter_upwards [hf,hf.self_of_nhds.1.continuousAt.eventually hg,e.eventuallyEq_nhds]
      with z hz gz ez v
    apply gz.2.inverse_apply_eq.mpr
    change v = (mfderiv N.model 𝓘(ℝ,X) g (f z)) (mfderiv 𝓘(ℝ,X) N.model f z v)
    have eq := mfderiv_comp_apply z (gz.1.mdifferentiableAt (by simp))
      (hz.1.mdifferentiableAt (by simp)) (show TangentSpace 𝓘(ℝ,X) z from v)
    rw [mfderiv_eq_fderiv,ez.fderiv_eq,fderiv_id] at eq
    exact eq

theorem Param.atPoint (h : Param f x) :
    ContMDiffAt 𝓘(ℝ,X) N.model ∞ f x ∧ (mfderiv 𝓘(ℝ,X) N.model f x).IsInvertible :=
  (show ∀ᶠ _ in 𝓝 x, _ from h).self_of_nhds

theorem chain (h : Param f x) {U : Set N} (ho : IsOpen U) (hx : f x ∈ U)
    {u : N → ℝ} (hu : ScalarOn N U u) {g : X → ℝ} (e : g =ᶠ[𝓝 x] u ∘ f) (v : X) :
    DifferentiableAt ℝ g x ∧ fderiv ℝ g x v = d u (f x) (push f x v) := by
  have a := hu.contMDiffAt (ho.mem_nhds hx)
  have b := h.atPoint.1
  refine ⟨((a.comp x b).contDiffAt.differentiableAt (by simp)).congr_of_eventuallyEq e,?_⟩
  rw [e.fderiv_eq]
  have eq := mfderiv_comp_apply x (a.mdifferentiableAt (by simp))
    (b.mdifferentiableAt (by simp)) (show TangentSpace 𝓘(ℝ,X) x from v)
  rw [mfderiv_eq_fderiv] at eq
  exact eq

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev unit (j : Fin n) := Pi.basisFun ℝ (Fin n) j

def matrix (f : Vec n → N) (b : RiemannianMetric N) (z : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => b.g (f z) (push f z (unit j)) (push f z (unit k))

def gamma (G : Vec n → Matrix (Fin n) (Fin n) ℝ) (j k r : Fin n) (z : Vec n) : ℝ :=
  ∑ l, (G z)⁻¹ r l *
    ((fderiv ℝ (fun y => G y k l) z (unit j) +
      fderiv ℝ (fun y => G y l j) z (unit k) -
      fderiv ℝ (fun y => G y j k) z (unit l)) / 2)

variable {φ : Vec n → N} {z : Vec n} (b : RiemannianMetric N)

def lin (f : Vec n → N) (x : Vec n) : Vec n →L[ℝ] Tangent N (f x) :=
  mfderiv 𝓘(ℝ,Vec n) N.model f x

theorem expand (a : Vec n) : push φ z a = ∑ i, a i • push φ z (unit i) := by
  change lin φ z a = ∑ i, a i • lin φ z (unit i)
  have s : ∑ i, a i • unit i = a := (Pi.basisFun ℝ (Fin n)).sum_repr a
  conv => lhs; rw [← s]
  simp only [map_sum,map_smul]

theorem spanning (h : Param φ z) (v : Tangent N (φ z)) :
    ∃ a : Vec n, v = ∑ i, a i • push φ z (unit i) := by
  obtain ⟨e,he⟩ := h.atPoint.2
  refine ⟨e.symm v,?_⟩
  refine Eq.trans ?_ (expand (φ := φ) (z := z) (e.symm v))
  unfold push
  rw [← he]
  exact (e.apply_symm_apply _).symm

theorem matrix_pos (h : Param φ z) : (matrix φ b z).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [matrix,Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
    exact b.symm _ _ _
  intro a ha
  obtain ⟨e,he⟩ := h.atPoint.2
  have hn : push φ z a ≠ 0 := by
    unfold push
    rw [← he]
    exact (map_ne_zero_iff _ e.injective).mpr ha
  have hp := b.positive _ _ hn
  rw [expand a] at hp
  simpa only [matrix,Matrix.of_apply,Matrix.mulVec,dotProduct,star_trivial,map_sum,
    map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,
    b.symm,mul_comm,mul_left_comm,mul_assoc] using hp

theorem solve (h : Param φ z) (v : Tangent N (φ z)) (B : Vec n)
    (hb : ∀ i, b.g (φ z) (push φ z (unit i)) v = B i) :
    v = ∑ r, ((matrix φ b z)⁻¹ *ᵥ B) r • push φ z (unit r) := by
  obtain ⟨a,ha⟩ := spanning h v
  have e : matrix φ b z *ᵥ a = B := by
    funext i
    rw [← hb,ha]
    simp only [matrix,Matrix.mulVec,dotProduct,Matrix.of_apply,map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [← e,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (matrix_pos b h).det_pos.ne'),Matrix.one_mulVec]
  exact ha

variable {U : Set N} {V : Vec n → TangentField N}

theorem connection (h : Param φ z) (ho : IsOpen U) (hx : φ z ∈ U)
    (hv : ∀ v, VectorFieldOn N U (V v))
    (br : ∀ u v, bracket (V u) (V v) (φ z) = 0)
    (eq : ∀ᶠ y in 𝓝 z, ∀ v, V v (φ y) = push φ y v)
    (j k : Fin n) :
    nabla b (V (unit j)) (V (unit k)) (φ z) =
      ∑ r, gamma (matrix φ b) j k r z • push φ z (unit r) := by
  have dm (i j k : Fin n) :
      fderiv ℝ (fun y => matrix φ b y j k) z (unit i) =
        d (fun y => b.g y (V (unit j) y) (V (unit k) y)) (φ z) (V (unit i) (φ z)) := by
    rw [eq.self_of_nhds]
    apply (chain h ho hx (b.smooth U ho _ _ (hv (unit j)) (hv (unit k))) _ (unit i)).2
    filter_upwards [eq] with y hy
    simp only [Function.comp_apply,hy,matrix,Matrix.of_apply]
  apply solve b h _ (fun l =>
    (fderiv ℝ (fun y => matrix φ b y k l) z (unit j) +
      fderiv ℝ (fun y => matrix φ b y l j) z (unit k) -
      fderiv ℝ (fun y => matrix φ b y j k) z (unit l)) / 2)
  intro l
  have diff (i) := diff_of_smooth ho hx (hv (unit i))
  rw [← eq.self_of_nhds,koszul_field b (diff j) (diff k) (diff l)]
  simp only [expression,br,map_zero,sub_zero,add_zero,dm]

open FixedAtlas
def evalJet (φ : Vec n → N) (b g : RiemannianMetric N) (k : ℕ)
    (v : Fin (2+k) → Fin n) (z : Vec n) :=
  jet b (metricForm g) k (φ z) (fun r => push φ z (unit (v r)))

/-- The new covariant slot accounts for the derivative after subtracting one connection term per old slot. -/
theorem jetRule (g : RiemannianMetric N) (h : Param φ z) (k : ℕ)
    (v : Fin (2+k) → Fin n) (j : Fin n) :
    DifferentiableAt ℝ (evalJet φ b g k v) z ∧
    fderiv ℝ (evalJet φ b g k v) z (unit j) =
      evalJet φ b g (k+1) (Fin.cons j v) z +
        ∑ s, ∑ r, gamma (matrix φ b) j (v s) r z *
          evalJet φ b g k (Function.update v s r) z := by
  obtain ⟨U,V,ho,hx,hv,br,eq⟩ := frame h
  have hm : SmoothForm (metricForm g) := fun A ha F hf => g.smooth A ha _ _ (hf 0) (hf 1)
  obtain ⟨linear,sm⟩ := smooth_jet b (metric_linear g) hm k
  let W := fun s => V (unit (v s))
  have hw : ∀ s, VectorFieldOn N U (W s) := fun _ => hv _
  have ec : evalJet φ b g k v =ᶠ[𝓝 z]
      (fun y => jet b (metricForm g) k y (fun s => W s y)) ∘ φ := by
    filter_upwards [eq] with y hy
    simp only [Function.comp_apply,W,hy,evalJet]
  have dc := chain h ho hx (sm U ho W hw) ec (unit j)
  refine ⟨dc.1,?_⟩
  have e := spatial_eval b (φ z) linear sm ho hx (hv (unit j)) hw
  unfold fieldD at e
  rw [dc.2,← eq.self_of_nhds (unit j),← sub_eq_iff_eq_add']
  have head : evalJet φ b g (k+1) (Fin.cons j v) z =
      FixedAtlas.spatial b (jet b (metricForm g) k) (φ z)
        (Fin.cons (V (unit j) (φ z)) (fun s => W s (φ z))) := by
    unfold evalJet
    rw [jet]
    congr 1
    funext s
    cases s using Fin.cases with
    | zero => simp [eq.self_of_nhds]
    | succ i => simp [W,eq.self_of_nhds]
  rw [head,e]
  rw [sub_sub_cancel]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨l,hl⟩ := linear (φ z) (fun i => W i (φ z)) s
  rw [hl]
  unfold W
  rw [connection b h ho hx hv br eq j (v s),map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul,smul_eq_mul,← hl]
  unfold evalJet
  congr 2
  funext i
  by_cases hi : i = s
  · subst i; simp
  · simp [W,Function.update_of_ne hi,eq.self_of_nhds]
end LocalFrame

end IndexGeometry.GEO12.Support.SpacetimeExtraction

end

/-! ### Uniform control of the pulled reference connection and spatial derivatives -/

noncomputable section
open Filter Set Metric
open scoped Manifold Topology ContDiff Matrix
namespace IndexGeometry.GEO12.Support.SpacetimeExtraction
open Geometry Pointed TensorCalculus ReferenceSlice
variable {A : ℕ → Manifold} {M : Manifold} {p : M} {q : ∀ i, A i}
  {E : Comparison p q} {I : Set ℝ} {F : ∀ i, ℝ → RiemannianMetric (A i)}
  {B : ∀ i, RiemannianMetric (A i)} {b : RiemannianMetric M}
  {a : ℝ} {J : ℕ → Set ℝ}

namespace LocalFrame
variable [M.model.Boundaryless]
theorem chartParam (x : M) {z : Model M} (hz : z ∈ (extChartAt M.model x).target) :
    Param (extChartAt M.model x).symm z := by
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds hz] with y hy
  have h := isInvertible_mfderivWithin_extChartAt_symm hy
  rw [M.model.range_eq_univ,mfderivWithin_univ] at h
  exact ⟨(contMDiffOn_extChartAt_symm x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hy),h⟩

theorem chartPush (x : M) {z : Model M} (hz : z ∈ (extChartAt M.model x).target)
    (j : Fin M.dim) : push (extChartAt M.model x).symm z (unit j) =
      chartFrame x ((extChartAt M.model x).symm z) j := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz
  rw [M.model.range_eq_univ,mfderivWithin_univ] at h
  have hi := isInvertible_mfderiv_extChartAt ((extChartAt M.model x).map_target hz)
  unfold chartFrame Geometry.extend push
  rw [coord_basis]
  exact (hi.inverse_apply_eq.mpr (DFunLike.congr_fun h (unit j)).symm).symm

def chartMap (E : Comparison p q) (x : M) (i : ℕ) : Model M → A i :=
  E.map i ∘ (extChartAt M.model x).symm

theorem chartMaps (E : Comparison p q) (x : M) {K : Set (Model M)}
    (hc : IsCompact K) (hs : K ⊆ (extChartAt M.model x).target) :
    ∀ᶠ i in atTop, ∀ z ∈ K, ∀ᶠ y in 𝓝 z,
      Param (chartMap E x i) y ∧
      ∀ j, push (chartMap E x i) y (unit j) = pushed E i x y j := by
  let c := extChartAt M.model x
  have cp := hc.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).continuousOn.mono hs)
  filter_upwards [E.pointedEmbedding,E.exhausts _ cp] with i he hi z hz
  have h₁ : ∀ᶠ y in 𝓝 z, y ∈ c.target ∧ c.symm y ∈ E.domain i :=
    (eventually_mem_set.mpr ((isOpen_extChartAt_target x).mem_nhds (hs hz))).and
      ((chartParam x (hs hz)).atPoint.1.continuousAt.eventually
        (eventually_mem_set.mpr ((E.opened i).mem_nhds (hi (mem_image_of_mem _ hz)))))
  have h₂ (y) (_hy : y ∈ c.target) (hy' : c.symm y ∈ E.domain i) :=
    he.2.2.2.1.contMDiffAt ((E.opened i).mem_nhds hy')
  filter_upwards [eventually_eventually_nhds.mpr h₁] with y hy
  constructor
  · filter_upwards [hy] with w hw
    have hf := h₂ w hw.1 hw.2
    have h := (chartParam x hw.1).atPoint
    refine ⟨hf.comp w h.1,?_⟩
    unfold chartMap
    rw [mfderiv_comp _ (hf.mdifferentiableAt (by simp)) (h.1.mdifferentiableAt (by simp))]
    have inj := he.2.2.2.2.1 _ hw.2
    let L := mfderiv M.model (A i).model (E.map i) (c.symm w)
    have dim : Module.finrank ℝ (Tangent M (c.symm w)) =
        Module.finrank ℝ (Tangent (A i) (E.map i (c.symm w))) := by
      rw [Module.finrank_eq_card_basis (basis (c.symm w)),
        Module.finrank_eq_card_basis (basis (E.map i (c.symm w)))]
      simp [he.1]
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) dim).mp inj
    have inv : L.IsInvertible :=
      ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩
    exact inv.comp h.2
  · intro j
    have m := hy.self_of_nhds
    have hf := h₂ y m.1 m.2
    unfold push chartMap
    rw [mfderiv_comp _ (hf.mdifferentiableAt (by simp))
      ((chartParam x m.1).atPoint.1.mdifferentiableAt (by simp))]
    change mfderiv M.model (A i).model (E.map i) (c.symm y)
      (push c.symm y (unit j)) = _
    rw [chartPush x m.1]
    rfl

def matSeq (E : Comparison p q) (B : ∀ i, RiemannianMetric (A i)) (x : M)
    (i : ℕ) (z : Model M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun j k => pulledCoefficient (E.map i) (B i) x j k z

def matLim (b : RiemannianMetric M) (x : M) (z : Model M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun j k => coefficient b x j k z

theorem matLower (hb : sliceAlong E B b) (x : M) {K : Set (Model M)}
    (hc : IsCompact K) (hs : K ⊆ (extChartAt M.model x).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ z ∈ K, ∀ᶠ y in 𝓝 z, c ≤ |(matSeq E B x i y).det| := by
  have det : Continuous (fun G : Matrix (Fin M.dim) (Fin M.dim) ℝ => G.det) :=
    continuous_id.matrix_det
  have ho := isOpen_extChartAt_target (I := M.model) x
  have ct (z) (hz : z ∈ K) (j k : Fin M.dim) : ContinuousAt (coefficient b x j k) z :=
    ((hb x j k).1.contDiffAt (ho.mem_nhds (hs hz))).continuousAt
  apply uniformLower hc (v := fun z => (matLim b x z).det)
  · intro z hz
    have h : ContinuousAt (matLim b x) z :=
      tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ct z hz j k
    exact (det.continuousAt.comp h).continuousWithinAt
  · intro z hz
    have eq : matLim b x z = matrix (extChartAt M.model x).symm b z := by
      ext j k
      simp only [matrix,matLim,Matrix.of_apply,coefficient,chartPush x (hs hz)]
    rw [eq]
    exact (matrix_pos b (chartParam x (hs hz))).det_pos.ne'
  · intro z hz
    suffices ht : Tendsto (fun p : ℕ × Model M => matSeq E B x p.1 p.2)
        (atTop ×ˢ 𝓝 z) (𝓝 (matLim b x z)) from (det.tendsto _).comp ht
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_pi_nhds.mpr
    intro k
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hs hz))
    have lim := ((hb x j k).2 _ (isCompact_closedBall z r) sub).2 0
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have ep : 0 < ε / 2 := by positivity
    have hl := Metric.tendstoUniformlyOn_iff.mp lim _ ep
    have hct := Metric.tendsto_nhds.mp (ct z hz j k) _ ep
    filter_upwards [tendsto_fst.eventually hl,tendsto_snd.eventually hct,
      tendsto_snd.eventually (eventually_mem_set.mpr (closedBall_mem_nhds z hr))] with p h1 h2 h3
    have h4 := h1 _ h3
    simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map] at h4
    exact (dist_triangle _ (coefficient b x j k p.2) _).trans_lt
      ((add_lt_add ((dist_comm _ _).trans_lt h4) h2).trans_eq (add_halves ε))

theorem gammaGood (hb : sliceAlong E B b) (x : M) {K : Set (Model M)}
    (hc : IsCompact K) (hs : K ⊆ (extChartAt M.model x).target)
    (j k r : Fin M.dim) :
    Coeff.Good K (fun i => gamma (matrix (chartMap E x i) (B i)) j k r) := by
  let G := fun i => matrix (chartMap E x i) (B i)
  have eq : ∀ᶠ i in atTop, ∀ z ∈ K, G i =ᶠ[𝓝 z] matSeq E B x i := by
    filter_upwards [chartMaps E x hc hs] with i hi z hz
    filter_upwards [hi z hz] with y hy
    ext l m
    simp only [G,matrix,Matrix.of_apply,hy.2]
    rfl
  have h (u v : Fin M.dim) : Coeff.Good K (fun i y => G i y u v) := by
    have e := (referenceBounds hb x u v).coeff (isOpen_extChartAt_target x) hc hs
      (ContinuousLinearMap.id ℝ ℝ)
    intro n
    apply (e n).congr
    filter_upwards [eq] with i hi z hz
    filter_upwards [hi z hz] with y hy
    rw [hy]
    rfl
  have inv (u v : Fin M.dim) : Coeff.Good K (fun i y => (G i y)⁻¹ u v) := by
    apply Coeff.inverse (G := G) h _ u v
    obtain ⟨c,hc',hl⟩ := matLower hb x hc hs
    refine ⟨c,hc',?_⟩
    filter_upwards [eq,hl] with i hi hj z hz
    filter_upwards [hi z hz,hj z hz] with y hy hy'
    rwa [hy]
  unfold gamma
  apply Coeff.sum
  intro l
  have e := ((h k l).deriv (unit j)).add ((h l j).deriv (unit k))
  have d := (Coeff.constant K (-1)).mul ((h j k).deriv (unit l))
  simp only [div_eq_mul_inv,sub_eq_add_neg]
  have q := (inv r l).mul ((e.add d).mul (Coeff.constant K (2:ℝ)⁻¹))
  simpa only [G,Coeff.step,Pi.mul_def,Pi.add_def,neg_one_mul] using q

open Expansion
def family (E : Comparison p q) (B : ∀ i, RiemannianMetric (A i))
    (F : ∀ i, ℝ → RiemannianMetric (A i)) (x : M)
    (k : ℕ) (v : Fin (2+k) → Fin M.dim) : Family (Model M) :=
  fun i z => evalJet (chartMap E x i) (B i) (F i z.2) k v z.1

def seed (E : Comparison p q) (B : ∀ i, RiemannianMetric (A i))
    (F : ∀ i, ℝ → RiemannianMetric (A i)) (x : M)
    (f : Family (Model M)) : Prop :=
  ∃ k v, f = family E B F x k v

/-- Every spatial coordinate derivative has an all-order time derivative tower on the slab. -/
theorem spatialTower (hb : sliceAlong E B b) (he : Estimates B F a I) (x : M)
    {K : Set (Model M)} (hc : IsCompact K) (hs : K ⊆ (extChartAt M.model x).target)
    {L : Set ℝ} (hl : IsCompact L) (hv : Convex ℝ L) (ha : a ∈ L) (hi : L ⊆ I)
    (j k : Fin M.dim) (w : List (Fin M.dim)) :
    Tower K L (fun i => Words.slices (w.map unit)
      (fun z => pulledCoefficient (E.map i) (F i z.2) x j k z.1)) := by
  have cm := chartMaps E x hc hs
  have gen (m v) : Span K (seed E B F x) (family E B F x m v) :=
    .seed ⟨m,v,rfl⟩
  have reg : ∀ f, seed E B F x f → Regular K f := by
    rintro _ ⟨m,v,rfl⟩
    filter_upwards [cm] with i hi z hz
    filter_upwards [hi z hz] with y hy t
    exact (jetRule (B i) (F i t) hy.1 m v j).1
  have rule : ∀ l f, seed E B F x f → Span K (seed E B F x)
      (fun i => Words.slicePart (unit l) (f i)) := by
    rintro l _ ⟨m,v,rfl⟩
    have a := gen (m+1) (Fin.cons l v)
    have c := Span.sum Finset.univ fun s => Span.sum Finset.univ fun r =>
      (gen m (Function.update v s r)).mul (gammaGood hb x hc hs l (v s) r)
    apply (a.add c).congr
    filter_upwards [cm] with i hi z hz
    filter_upwards [hi z hz] with y hy t
    exact (jetRule (B i) (F i t) hy.1 m v l).2.symm
  have base : Span K (seed E B F x)
      (fun i z => pulledCoefficient (E.map i) (F i z.2) x j k z.1) := by
    apply (gen 0 ![j,k]).congr
    filter_upwards [cm] with i hi z hz
    filter_upwards [hi z hz] with y hy t
    simp only [family,evalJet,FixedAtlas.jet,FixedAtlas.metricForm,hy.2]
    rfl
  apply (base.spatial unit reg rule w).tower
  rintro _ ⟨m,v,rfl⟩
  obtain ⟨C,hC⟩ := jetTime hb he x m v K hc hs L hl hv ha hi
  refine ⟨C,?_⟩
  filter_upwards [cm,hC] with i h h' z hz
  obtain ⟨D,hd,ds⟩ := h' z hz
  refine ⟨D,hd.trans ?_,ds⟩
  funext t
  simp only [family,evalJet,(h z hz).self_of_nhds.2]
  rfl
end LocalFrame

end IndexGeometry.GEO12.Support.SpacetimeExtraction

end

/-! ### Mixed derivative estimates and extraction -/

noncomputable section
open Filter Set Metric
open scoped Manifold Topology ContDiff Matrix
namespace IndexGeometry.GEO12.Support.SpacetimeExtraction
open Geometry Pointed TensorCalculus ReferenceSlice
variable {A : ℕ → Manifold} {M : Manifold} {p : M} {q : ∀ i, A i}
  {E : Comparison p q} {I : Set ℝ} {F : ∀ i, ℝ → RiemannianMetric (A i)}
  {B : ∀ i, RiemannianMetric (A i)} {b : RiemannianMetric M}
  {a : ℝ} {J : ℕ → Set ℝ}

/-- Enlarge both projections of the test compact. The outer time slab provides relative neighborhoods even at included endpoints. -/
theorem mixed [M.model.Boundaryless] (hb : sliceAlong E B b)
    (d : FlowData B a I J F) (he : Estimates B F a I) (hn : I.Nontrivial) :
    MixedBounds E F I := by
  intro x j k K hc hs m v
  let S := (extChartAt M.model x).target
  let D := S ×ˢ I
  have ho : IsOpen S := isOpen_extChartAt_target x
  have q := (Patches.interval d.1 hn).unique
  have hd : UniqueDiffOn ℝ D := ho.uniqueDiffOn.prod q
  have dense : D ⊆ closure (interior D) := by
    unfold D
    rw [interior_prod_eq,ho.interior_eq,closure_prod_eq,
      d.1.closure_interior_eq_closure_of_nonempty_interior
        (d.1.nontrivial_iff_nonempty_interior.mp hn)]
    exact Set.prod_mono subset_closure subset_closure
  let e : Fin M.dim → Model M × ℝ := fun l => (LocalFrame.unit l,0)
  have dirs : ∀ l, directions M l = Sum.elim e (fun _ => (0,1)) l := by
    rintro (l | u)
    · apply Prod.ext <;> simp [directions,e,LocalFrame.unit]
    · apply Prod.ext <;> simp [directions]
  obtain ⟨r,w,ord⟩ := Words.ordered e (0,1) v
  have hz : Prod.fst '' K ⊆ S := image_subset_iff.mpr fun _ h => (hs h).1
  have cp := hc.image continuous_fst
  obtain ⟨L,hl,hv,ha,hi,hL⟩ := slab d.1 d.2.1 (hc.image continuous_snd)
    (image_subset_iff.mpr fun _ h => (hs h).2)
  obtain ⟨L',hl',_,_,hi',hL'⟩ := slab d.1 d.2.1 hl hi
  obtain ⟨P,hP,hp,ps⟩ := exists_compact_between cp ho hz
  obtain ⟨C,hC⟩ := LocalFrame.spatialTower hb he x cp hz hl hv ha hi j k w
  let f (i : ℕ) (z : Model M × ℝ) := pulledCoefficient (E.map i) (F i z.2) x j k z.1
  refine ⟨C r,?_⟩
  filter_upwards [hC,regular E d x j k _ (hP.prod hl') (Set.prod_mono ps hi')] with i h reg z hzk
  have hfst := mem_image_of_mem Prod.fst hzk
  have ht := (hs hzk).2
  have htl := hL _ (mem_image_of_mem Prod.snd hzk)
  have loc (t) (ht : t ∈ L) : Words.Loc D (f i) (z.1,t) := by
    refine ⟨⟨hz hfst,hi ht⟩,?_⟩
    have big : P ×ˢ L' ∈ 𝓝[D] (z.1,t) := by
      unfold D
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod (mem_nhdsWithin_of_mem_nhds
        (mem_interior_iff_mem_nhds.mp (hp hfst))) (hL' t ht)
    exact eventually_of_mem big reg
  obtain ⟨T,hT,dt⟩ := h _ hfst
  have zero (t) (htt : t ∈ L) : Words.word D (w.map e) (f i) (z.1,t) = T 0 t := by
    rw [hT]
    simpa only [List.map_map,Function.comp_def] using
      Words.slices_eq ho hd (loc t htt) (w.map LocalFrame.unit)
  have tw := timeWord (f := Words.word D (w.map e) (f i)) (d := T) ho.uniqueDiffOn
    q (hz hfst) (L := L) (fun t htt => ((loc t htt).word hd _).smooth) zero
    (fun l t htt => (dt l t htt).2) r z.2 ht htl
  have hlt := mem_of_mem_nhdsWithin ht htl
  change |iteratedFDerivWithin ℝ m (f i) D z (fun r => directions M (v r))| ≤ C r
  simp_rw [dirs]
  rw [ord hd dense (loc z.2 hlt),tw]
  exact (dt r z.2 hlt).1

theorem result : Specs.IndexGeometry.GEO12.Support.SpacetimeExtraction.result := by
  intro A M p q n ρ K B b E a I J F _ _ ref d ex he
  let : M.model.Boundaryless := boundaryless ref.2.1
  exact extract ref.2.1 ref.2.2.2.2 d ex he (mixed ref.2.2.2.2 d he)

end IndexGeometry.GEO12.Support.SpacetimeExtraction

end
