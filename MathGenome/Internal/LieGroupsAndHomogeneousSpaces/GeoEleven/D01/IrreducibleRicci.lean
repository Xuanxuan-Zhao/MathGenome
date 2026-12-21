import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IrreducibleRicci
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.EffectiveSymmetricAlgebra
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelCurvatureTransport
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Batteries.Tactic.OpenPrivate

open Set Filter LinearMap
open scoped ContDiff Manifold Topology
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
  Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.LeviCivitaBasic
  Specs.GeoEleven.EffectiveSymmetricAlgebra Specs.GeoEleven.SymmetricKilling
  Specs.GeoEleven.ParallelTransport Specs.GeoEleven.ParallelCurvatureTransport
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.CurveData

namespace GeoEleven.IrreducibleRicci

noncomputable section

open private tangentCore from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricKilling
open private piecewiseTransport_realizes fiberComparison_unique compactPiece parallelField_of_equation from
  MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelTransport
open private contraction_preserved from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelCurvatureTransport
open private transport_preserves_parallel_tensor from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCurvature

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "Metric" => RiemannianMetricData (M := M) I
local notation "Conn" => AffineConnectionValue (M := M) I
local notation "Curv" => CurvatureTensorData (M := M) I

private theorem flat_at_of_ricci_zero (g : Metric) (R : Curv) (p : M)
    (D : Model (R.val p) (fun x y ↦ g.inner p x y))
    (hzero : ∀ x y, ricciValue R p x y = 0) : R.val p = 0 := by
  let := D.lieRing
  let := D.lieAlgebra
  let V := TangentSpace I p
  have hrad (x : V) (u : D.isotropy × V) : killingForm D u (0, x) = 0 := by
    rw [show u = (u.1, 0) + (0, u.2) by simp, map_add, LinearMap.add_apply,
      SymmetricKilling.orthogonal D, SymmetricKilling.ricci g R p D, hzero]
    ring
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  let A := (D.bracket (0, x) (0, y)).1
  have hA : D.bracket (0, x) (0, y) = (A, 0) := by
    apply Prod.ext
    · rfl
    · simp [D.bracket_second]
  have hinv := LieModule.traceForm_apply_lie_apply ℝ (D.isotropy × V)
    (D.isotropy × V) (A, 0) (0, x) (0, y)
  change killingForm D (D.bracket (A, 0) (0, x)) (0, y) =
    killingForm D (A, 0) (D.bracket (0, x) (0, y)) at hinv
  rw [hrad, hA] at hinv
  have hz : A = 0 := by
    by_contra hn
    exact (SymmetricKilling.negative g R p D A hn).ne hinv.symm
  have h := D.bracket_first (0, x) (0, y)
  change A.val = ⁅(0 : Module.End ℝ V), 0⁆ - R.val p x y at h
  simpa [hz] using h.symm

omit [T2Space M] [SecondCountableTopology M] in
private theorem scalar_of_invariant (g : Metric) (C : Conn) (R : Curv)
    (hC : IsLeviCivitaValue g C) (p : M)
    (hirr : HolonomyIrreducibleAtValue g C hC p)
    (hsymm : ∀ x y, ricciValue R p x y = ricciValue R p y x)
    (hpres : ∀ A ∈ fullHolonomyValue g C hC p, ∀ x y,
      g.inner p (A x) (A y) = g.inner p x y ∧
      ricciValue R p (A x) (A y) = ricciValue R p x y) :
    ∃ c : ℝ, ∀ x y, ricciValue R p x y = c * g.inner p x y := by
  let V := TangentSpace I p
  let cv : InnerProductSpace.Core ℝ V := tangentCore g p
  let : NormedAddCommGroup V := cv.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := .ofCore inferInstance
  let : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ (TangentSpace I p))
  let B : LinearMap.BilinForm ℝ V := (ContinuousLinearMap.coeLM ℝ).comp (g.inner p).toLinearMap
  have hnd : B.Nondegenerate := by
    constructor <;> intro v hv <;> by_contra hn <;>
      exact (g.pos p v hn).ne' (hv v)
  let T : Module.End ℝ V := (B.toDual hnd).symm.toLinearMap.comp (ricciValue R p)
  have hT (x y : V) : g.inner p (T x) y = ricciValue R p x y :=
    BilinForm.apply_toDual_symm_apply (B := B) (hB := hnd) (ricciValue R p x) y
  have sep {v w : V} (h : ∀ y : V, g.inner p v y = g.inner p w y) : v = w := by
    apply (B.toDual hnd).injective
    exact LinearMap.ext h
  have hsym : T.IsSymmetric := by
    intro x y
    change g.inner p (T x) y = g.inner p x (T y)
    rw [g.symm p x (T y), hT, hT, hsymm]
  have commute (A : V ≃ₗ[ℝ] V) (hA : A ∈ fullHolonomyValue g C hC p) (x : V) :
      T (A x) = A (T x) := by
    apply sep
    intro y
    obtain ⟨z, rfl⟩ := A.surjective y
    rw [hT, (hpres A hA x z).2, (hpres A hA (T x) z).1, hT]
  let i : Fin (Module.finrank ℝ V) := ⟨0, hirr.1⟩
  let c := hsym.eigenvalues rfl i
  have hc : Module.End.HasEigenvalue T c := hsym.hasEigenvalue_eigenvalues rfl i
  let W := Module.End.eigenspace T c
  have hW : HolonomyInvariantValue g C hC p W := by
    intro A hA
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hy
      rw [Module.End.mem_eigenspace_iff]
      calc
        T (A y) = A (T y) := commute A hA y
        _ = c • A y := by rw [hy, map_smul]
    · intro hx
      obtain ⟨y, rfl⟩ := A.surjective x
      refine ⟨y, ?_, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hx
      rw [Module.End.mem_eigenspace_iff]
      apply A.injective
      rw [← commute A hA, hx, map_smul]
  have htop : W = ⊤ := (hirr.2 W hW).resolve_left hc
  refine ⟨c, fun x y ↦ ?_⟩
  have hx : x ∈ W := htop ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff] at hx
  rw [← hT, hx]
  simp

variable {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} {e : E ≃L[ℝ] Euclidean n}

private theorem transport_intertwines (hS : Matches e S) (g : Metric) (C : Conn) (R : Curv)
    (hC : IsLeviCivitaValue g C) (hrep : RepresentsAffineCurvatureValue C R)
    (hR : HasParallelCurvatureValue C R)
    {a b : ℝ} (c : PiecewiseC1Curve S a b) (s t : Icc a b) :
    Intertwines (R.val (c s)) (R.val (c t)) (piecewiseTransportValue C c s t) := by
  obtain ⟨L, F, D, m, hL, hF, hD, _, hLC, hcomp⟩ := GenomeCurvature.comparison e S hS
  obtain ⟨R', hdata⟩ := hcomp g C hC
  have heq := hdata.unique R hrep
  subst R'
  obtain ⟨K, G, A, hK, hG, hA, _, hder, _⟩ := GenomeCurveDerivative.comparison e S hS
  have hKL := fiberComparison_unique K L hK hL
  subst K
  have hGF : G = F := by
    ext X x : 2
    exact (hG X x).trans (hF X x).symm
  subst G
  have hAD : A C = D C := by
    have hc : (A C).cov = (D C).cov := by
      ext X Y : 2
      obtain ⟨U, rfl⟩ := F.surjective X
      obtain ⟨V, rfl⟩ := F.surjective Y
      exact (hA C U V).symm.trans (hD C U V)
    revert hc
    cases A C
    cases D C
    intro hc
    cases hc
    rfl
  let B := Specs.Geo0702.Core.Geodesics.leviCivitaConnectionValue (m g)
  have hB : A C = B := hAD.trans ((hLC g C).mp hC)
  let P := piecewiseTransportValue C c s t
  let Q := P202.ParallelData.transport B c s t
  have hPQ (v : TangentSpace I (c s)) : L (c t) (P v) = Q (L (c s) v) := by
    obtain ⟨V, hV, hv, _⟩ := GeoEleven.ParallelTransport.piecewiseExistsUnique hS C c s v
    let W (r : ℝ) := L (c r) (V r)
    have hW : P202.ParallelData.ParallelField B c W := by
      apply parallelField_of_equation B c W
      intro i hi r hr
      have h := (hder C c V _ r 0 hr (uniqueDiffOn_Icc hi r hr)).mp (hV i hi r hr)
      simpa only [hB, map_zero] using h
    have hw : W s = L (c s) v := congrArg (L (c s)) hv
    rw [← hv, show P (V s) = V t from piecewiseTransport_realizes hS C c s t V hV]
    obtain ⟨U, _, _, hu⟩ := Geo0701.C0104.parallel_exists_unique B c s (W s)
    have hsel := Geo0701.C0104.selectedField_parallel B c s (W s)
    exact (hu W hW rfl t t.property).trans
      (hu _ hsel.1 hsel.2 t t.property).symm
  intro x y z
  apply (L (c t)).injective
  change L (c t) (P (R.val (c s) x y z)) = L (c t) (R.val (c t) (P x) (P y) (P z))
  rw [hPQ, hdata.curvature, hdata.curvature, hPQ, hPQ, hPQ]
  exact transport_preserves_parallel_tensor B _ (hdata.parallel.mp hR) c s t _ _ _

private theorem transport_preserves (hS : Matches e S) (g : Metric) (C : Conn) (R : Curv)
    (hC : IsLeviCivitaValue g C) (hrep : RepresentsAffineCurvatureValue C R)
    (hR : HasParallelCurvatureValue C R)
    {a b : ℝ} (c : PiecewiseC1Curve S a b) (s t : Icc a b) :
    ∃ U : TangentSpace I (c s) ≃ₗ[ℝ] TangentSpace I (c t),
      (∀ v, U v = piecewiseTransportValue C c s t v) ∧
      ∀ x y, g.inner (c t) (U x) (U y) = g.inner (c s) x y ∧
        ricciValue R (c t) (U x) (U y) = ricciValue R (c s) x y := by
  obtain ⟨U, hU, _⟩ := (GeoEleven.ParallelTransport.piecewiseLaws hS C c).1 s t
  have hP : Intertwines (R.val (c s)) (R.val (c t)) U := by
    intro x y z
    simpa only [hU] using transport_intertwines hS g C R hC hrep hR c s t x y z
  refine ⟨U, hU, fun x y ↦ ⟨?_, contraction_preserved U hP x y⟩⟩
  simpa only [hU] using GeoEleven.ParallelTransport.piecewiseIsometry hS g C hC c s t x y

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private def curveOfSubdivision (hS : Matches e S) {a b : ℝ}
    (γ : PiecewiseSmoothPathData (M := M) I a b) (d : PathSubdivision a b)
    (hsmooth : ∀ i : Fin d.count, SmoothPathPiece I γ.curve (d.node i.castSucc) (d.node i.succ)) :
    PiecewiseC1Curve S a b where
  ordered := γ.ordered
  toFun := γ.curve
  continuousOn := γ.continuousOn
  pieces := d.count
  node := d.node
  monotone_node := d.strictMono_node.monotone
  first_node := d.first
  last_node := d.last
  regular := by
    intro i t ht
    obtain ⟨f, hf, heq⟩ := hsmooth i t ht
    let k := chartAt E (γ.curve t)
    have hk : k ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas _
    refine ⟨chart e k, by rw [hS]; exact ⟨k, hk, rfl⟩, mem_chart_source E _, e ∘ f,
      (e.contDiff.contDiffAt.comp t hf).of_le (by simp), ?_, ?_⟩
    · exact congrArg e (heq.eq_of_nhdsWithin ht)
    · filter_upwards [heq] with z hz
      exact congrArg e hz.symm


private theorem holonomy_preserves (hS : Matches e S) (g : Metric) (C : Conn) (R : Curv)
    (hC : IsLeviCivitaValue g C) (hrep : RepresentsAffineCurvatureValue C R)
    (hR : HasParallelCurvatureValue C R) (p : M)
    (hsym : ∀ x y, ricciValue R p x y = ricciValue R p y x)
    (A : TangentSpace I p ≃ₗ[ℝ] TangentSpace I p)
    (hA : A ∈ fullHolonomyValue g C hC p) (x y : TangentSpace I p) :
    g.inner p (A x) (A y) = g.inner p x y ∧
      ricciValue R p (A x) (A y) = ricciValue R p x y := by
  obtain ⟨a, b, γ, hγ⟩ := hA
  have diag (v : TangentSpace I p) :
      g.inner p (A v) (A v) = g.inner p v v ∧
        ricciValue R p (A v) (A v) = ricciValue R p v v := by
    obtain ⟨d, V, hp, hs, ht⟩ := hγ v
    let c := curveOfSubdivision hS γ.val d (fun i ↦ (hp i).1)
    let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
    let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
    have hV : PiecewiseParallel C c V := fun i _ ↦ (hp i).2
    obtain ⟨U, hU, hpres⟩ := transport_preserves hS g C R hC hrep hR c s t
    have he : U (V a) = V b := (hU _).trans (piecewiseTransport_realizes hS C c s t V hV)
    have h := hpres (V a) (V a)
    change (g.inner (γ.val.curve b) (U (V a)) (U (V a)) =
      g.inner (γ.val.curve a) (V a) (V a)) ∧
      (ricciValue R (γ.val.curve b) (U (V a)) (U (V a)) =
        ricciValue R (γ.val.curve a) (V a) (V a)) at h
    rw [he] at h
    let eval (z : TangentBundle I M) :=
      (g.inner z.proj z.snd z.snd, ricciValue R z.proj z.snd z.snd)
    have heval : eval ⟨γ.val.curve b, V b⟩ = eval ⟨γ.val.curve a, V a⟩ :=
      Prod.ext h.1 h.2
    rw [ht, hs] at heval
    exact ⟨congrArg Prod.fst heval, congrArg Prod.snd heval⟩
  have hm := (diag (x + y)).1
  have hr := (diag (x + y)).2
  simp only [map_add, LinearMap.add_apply, _root_.add_apply] at hm hr
  rw [g.symm p (A y) (A x), g.symm p y x, (diag x).1, (diag y).1] at hm
  rw [hsym (A y) (A x), hsym y x, (diag x).2, (diag y).2] at hr
  exact ⟨by linarith, by linarith⟩

private theorem nearby_transport (hS : Matches e S) (g : Metric) (C : Conn) (R : Curv)
    (hC : IsLeviCivitaValue g C) (hrep : RepresentsAffineCurvatureValue C R)
    (hR : HasParallelCurvatureValue C R) (p : M) :
    ∀ᶠ q in 𝓝 p, ∃ U : TangentSpace I p ≃ₗ[ℝ] TangentSpace I q,
      ∀ x y, g.inner q (U x) (U y) = g.inner p x y ∧
        ricciValue R q (U x) (U y) = ricciValue R p x y := by
  let k := chartAt E p
  have hp : p ∈ k.source := mem_chart_source E p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp k.open_target (k p) (k.map_source hp)
  have hsource : ∀ᶠ q in 𝓝 p, q ∈ k.source := k.open_source.mem_nhds hp
  have himage : ∀ᶠ q in 𝓝 p, k q ∈ Metric.ball (k p) r :=
    (k.continuousAt hp) (Metric.ball_mem_nhds _ hr)
  have hnear := hsource.and himage
  filter_upwards [hnear] with q hq
  let f : ℝ → E := AffineMap.lineMap (k p) (k q)
  have hf : ContDiff ℝ ∞ f := AffineMap.contDiff_lineMap _ _
  let J := f ⁻¹' k.target
  have hJ : IsOpen J := k.open_target.preimage hf.continuous
  have hsub : Icc (0 : ℝ) 1 ⊆ J := fun z hz ↦
    hball ((convex_ball (k p) r).lineMap_mem (Metric.mem_ball_self hr) hq.2 hz)
  let γ : ℝ → M := k.symm ∘ f
  have hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ J :=
    (show ContMDiffOn I I ∞ k.symm k.target from contMDiffOn_chart_symm).comp
      hf.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  let c := compactPiece hS hJ hγ zero_le_one hsub
  let s : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let t : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  have hs : c s = p := by
    change k.symm (AffineMap.lineMap (k p) (k q) 0) = p
    simpa using k.left_inv hp
  have ht : c t = q := by
    change k.symm (AffineMap.lineMap (k p) (k q) 1) = q
    simpa using k.left_inv hq.1
  obtain ⟨U, _, hU⟩ := transport_preserves hS g C R hC hrep hR c s t
  exact hs ▸ ht ▸ ⟨U, hU⟩

private theorem scalar_everywhere [ConnectedSpace M] (hS : Matches e S)
    (g : Metric) (C : Conn) (R : Curv)
    (hC : IsLeviCivitaValue g C) (hrep : RepresentsAffineCurvatureValue C R)
    (hR : HasParallelCurvatureValue C R) (p : M) (c : ℝ)
    (hc : ∀ x y, ricciValue R p x y = c * g.inner p x y) :
    ∀ q : M, ∀ x y, ricciValue R q x y = c * g.inner q x y := by
  let Z : Set M := {q | ∀ x y, ricciValue R q x y = c * g.inner q x y}
  have hloc (q : M) : ∀ᶠ z in 𝓝 q, z ∈ Z ↔ q ∈ Z := by
    filter_upwards [nearby_transport hS g C R hC hrep hR q] with z hz
    obtain ⟨U, hU⟩ := hz
    constructor
    · intro hz x y
      rw [← (hU x y).2, ← (hU x y).1]
      exact hz (U x) (U y)
    · intro hq x y
      obtain ⟨x, rfl⟩ := U.surjective x
      obtain ⟨y, rfl⟩ := U.surjective y
      rw [(hU x y).1, (hU x y).2]
      exact hq x y
  have hopen : IsOpen Z := isOpen_iff_eventually.mpr fun q hq ↦
    (hloc q).mono fun _ hz ↦ hz.mpr hq
  have hclosed : IsClosed Z := isOpen_compl_iff.mp (isOpen_iff_eventually.mpr fun q hq ↦
    (hloc q).mono fun _ hz h ↦ hq (hz.mp h))
  have hZ : Z = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p, hc⟩
  intro q
  show q ∈ Z
  rw [hZ]
  trivial

theorem scalar : Specs.GeoEleven.IrreducibleRicci.scalarType := by
  intro E M _ _ _ _ _ _ _ _ _ g C R hC hrep hR hnonflat p hp
  obtain ⟨e⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) e
  obtain ⟨L, F, D, m, _, _, _, _, _, hcomp⟩ := GenomeCurvature.comparison e S hS
  obtain ⟨R', hdata⟩ := hcomp g C hC
  have heq := hdata.unique R hrep
  subst R'
  have hsym := hdata.ricciSymmetric p
  obtain ⟨c, hc⟩ := scalar_of_invariant g C R hC p hp hsym
    (holonomy_preserves hS g C R hC hrep hR p hsym)
  have hall := scalar_everywhere hS g C R hC hrep hR p c hc
  refine ⟨c, ?_, hall⟩
  intro hz
  apply hnonflat
  intro q
  obtain ⟨Q⟩ := EffectiveSymmetricAlgebra.construction g C R hC hrep hR q
  exact flat_at_of_ricci_zero g R q Q (by simpa [hz] using hall q)


end

end GeoEleven.IrreducibleRicci
