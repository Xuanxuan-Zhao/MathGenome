import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeturckCovariantJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus

noncomputable section
open scoped ContDiff Topology Manifold
open Filter
namespace IndexGeometry.GEO12.Deturck.CovariantJet
open Geometry Sobolev TensorCalculus Transport.Native
variable {M : Manifold} (g h : RiemannianMetric M) (c : M)

private theorem op : IsOpen (chart c).source := isOpen_extChartAt_source c

private theorem frame (i : Ix M) : VectorFieldOn M (chart c).source (coordField c i) :=
  extend_smooth c (basis c i)

private theorem smoothH (a b : Ix M) : VectorFieldOn M (chart c).source (H h c a b) :=
  nabla_smooth h (op c) (frame c a) (frame c b)

private theorem smoothCoeff (a b k : Ix M) : ScalarOn M (chart c).source (coeff h c a b k) :=
  coframe_smooth (x := c) k _ (op c) Set.Subset.rfl _ (smoothH h c a b)

private theorem smoothG (i j : Ix M) : ScalarOn M (chart c).source (component g c i j) :=
  g.smooth _ (op c) _ _ (frame c i) (frame c j)

private theorem smoothLower (a b j : Ix M) : ScalarOn M (chart c).source (lower g h c a b j) :=
  g.smooth _ (op c) _ _ (frame c j) (smoothH h c a b)

private theorem onJet {f : M → ℝ} (hf : ScalarOn M (chart c).source f) :
    ContDiffOn ℝ ∞ (fun z : Jet M => f ((chart c).symm z.1)) (domain c) := by
  have hs : ContDiffOn ℝ ∞ (f ∘ (chart c).symm) (chart c).target :=
    (hf.comp (contMDiffOn_extChartAt_symm c) (chart c).mapsTo_symm).contDiffOn
  exact hs.comp contDiff_fst.contDiffOn (fun _ hz => hz)

private def B (z : Jet M) : Triple M := fun a b j =>
  ∑ k, coeff h c a b k ((chart c).symm z.1) * z.2.1 j k

private def D (z : Jet M) : Triple M := fun a i j =>
  z.2.2 a i j + B h c z a i j + B h c z a j i

private def E (z : Jet M) : Quad M := fun i a b j =>
  ∑ k, (coeff h c a b k ((chart c).symm z.1) * D h c z i j k +
    z.2.1 j k * partialC c i (coeff h c a b k) ((chart c).symm z.1))

private def K (z : Jet M) : Quad M := fun a b i j =>
  E h c z a b i j + E h c z a b j i +
    correction h c ((chart c).symm z.1) z.2.2 a b i j

private theorem projG (i j : Ix M) :
    ContDiffOn ℝ ∞ (fun z : Jet M => z.2.1 i j) (domain c) := by
  apply ContDiff.contDiffOn
  fun_prop

private theorem projP (a i j : Ix M) :
    ContDiffOn ℝ ∞ (fun z : Jet M => z.2.2 a i j) (domain c) := by
  apply ContDiff.contDiffOn
  fun_prop

private theorem smoothB (a b j : Ix M) :
    ContDiffOn ℝ ∞ (fun z => B h c z a b j) (domain c) := by
  unfold B
  exact ContDiffOn.sum fun k _ => (onJet c (smoothCoeff h c a b k)).mul (projG c j k)

private theorem smoothD (a i j : Ix M) :
    ContDiffOn ℝ ∞ (fun z => D h c z a i j) (domain c) :=
  ((projP c a i j).add (smoothB h c a i j)).add (smoothB h c a j i)

private theorem smoothE (i a b j : Ix M) :
    ContDiffOn ℝ ∞ (fun z => E h c z i a b j) (domain c) := by
  unfold E
  refine ContDiffOn.sum fun k _ => ?_
  have hs := smoothCoeff h c a b k
  exact ((onJet c hs).mul (smoothD h c i j k)).add
    ((projG c j k).mul (onJet c (directional_smooth (op c) hs (frame c i))))

private theorem smoothK (a b i j : Ix M) :
    ContDiffOn ℝ ∞ (fun z => K h c z a b i j) (domain c) := by
  unfold K correction
  refine ((smoothE h c a b i j).add (smoothE h c a b j i)).add ?_
  refine ContDiffOn.sum fun k _ => ?_
  exact (((onJet c (smoothCoeff h c a i k)).mul (projP c b k j)).add
    ((onJet c (smoothCoeff h c a j k)).mul (projP c b i k))).add
      ((onJet c (smoothCoeff h c a b k)).mul (projP c k i j))

variable {c} {x : M} (hx : x ∈ (chart c).source)
include hx

private theorem lowerSum (a b j : Ix M) :
    lower g h c a b j x = ∑ k, coeff h c a b k x * component g c j k x := by
  have e := congrArg (g.g x (coordField c j x)) (coframe_span hx (H h c a b x))
  rw [map_sum] at e
  simp only [map_smul, smul_eq_mul] at e
  exact e.symm

private theorem evalB (a b j : Ix M) :
    B h c (jet g h c x) a b j = lower g h c a b j x := by
  simp only [B, jet, (chart c).left_inv hx]
  exact (lowerSum g h hx a b j).symm

private theorem evalD (a i j : Ix M) :
    D h c (jet g h c x) a i j = partialC c a (component g c i j) x := by
  unfold D
  rw [evalB g h hx, evalB g h hx]
  change first g h c a i j x + _ + _ = _
  unfold first lower
  rw [g.symm x (H h c a i x)]
  ring

private theorem evalE (i a b j : Ix M) :
    E h c (jet g h c x) i a b j = partialC c i (lower g h c a b j) x := by
  let f := fun (k : Ix M) (y : M) => coeff h c a b k y * component g c j k y
  have he : lower g h c a b j =ᶠ[𝓝 x] fun y => ∑ k, f k y :=
    eventuallyEq_of_mem ((op c).mem_nhds hx) (fun _ hy => lowerSum g h hy a b j)
  have hf (k) : DiffScalar x (f k) :=
    diff_scalar_on (op c) hx ((smoothCoeff h c a b k).mul (smoothG g c j k))
  unfold E
  simp_rw [evalD g h hx]
  change _ = d (lower g h c a b j) x (coordField c i x)
  rw [d_congr he, d_sum Finset.univ f hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [jet, (chart c).left_inv hx]
  exact (d_mul (diff_scalar_on (op c) hx (smoothCoeff h c a b k))
    (diff_scalar_on (op c) hx (smoothG g c j k)) (coordField c i x)).symm

private theorem evalK (a b i j : Ix M) :
    K h c (jet g h c x) a b i j =
      partialC c a (partialC c b (component g c i j)) x - hessian g h c x a b i j := by
  have he : first g h c b i j = fun y =>
      partialC c b (component g c i j) y - lower g h c b i j y - lower g h c b j i y := by
    funext y
    unfold first lower
    rw [g.symm y (H h c b i y)]
  have hs : ScalarOn M (chart c).source (partialC c b (component g c i j)) :=
    directional_smooth (op c) (smoothG g c i j) (frame c b)
  have ht := smoothLower g h c b i j
  have hu := smoothLower g h c b j i
  unfold K hessian
  rw [evalE g h hx, evalE g h hx, he]
  have eq : (chart c).symm (jet g h c x).1 = x := (chart c).left_inv hx
  rw [eq]
  unfold partialC
  erw [d_sub (diff_scalar_on (op c) hx (hs.sub ht)) (diff_scalar_on (op c) hx hu),
    d_sub (diff_scalar_on (op c) hx hs) (diff_scalar_on (op c) hx ht)]
  unfold partialC
  ring

omit hx in
theorem convert : Conversion := by
  intro M _ h c
  refine ⟨D h c, B h c, E h c, K h c, smoothD h c, smoothB h c, smoothE h c, smoothK h c, ?_⟩
  intro g x hx
  exact ⟨evalD g h hx, evalB g h hx, evalE g h hx, evalK g h hx⟩

end IndexGeometry.GEO12.Deturck.CovariantJet
