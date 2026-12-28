import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMesh
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
open Set Topology P202.Cellular P202.Cellular.AbstractSimplicialComplex P202.Topology Convexity
namespace JointTopology.HMesh
universe u v
variable {V : Type u} (K : AbstractSimplicialComplex V)

theorem mesh : meshSpec.{u} := by
  intro W L hL d hd ε hε
  have hr : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := subdivision_simplex_mesh_tends_zero L hL d hd _ hr
  refine ⟨N, fun n hn => ⟨finite_iteratedSubdivision L hL n,
    subdivisionHomeomorphism L hL n, ?_⟩⟩
  let := d
  let m := L.iteratedSubdivisionMap n
  have small (s : (L.Subdivision n).Simplex) {x y}
      (hx : x ∈ range ((L.Subdivision n).simplexChart s))
      (hy : y ∈ range ((L.Subdivision n).simplexChart s)) :
      dist (m x) (m y) < ε / 3 :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mp ((distance_le_diameter d.toPseudoMetricSpace
      (mem_image_of_mem m hx) (mem_image_of_mem m hy)).trans_lt (hN n hn s))
  rintro s x ⟨t, hx, z, hzt, hzs⟩ y ⟨q, hy, w, hwq, hws⟩
  change dist (m x) (m y) < ε
  linarith [dist_triangle (m x) (m z) (m y), dist_triangle (m z) (m w) (m y),
    small t hx hzt, small s hzs hws, small q hwq hy]

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_interpolant (f : K.Realization → E) :
    ∃ g, Interpolates K f g := by
  let : ConvexSpace ℝ E := .ofModule
  let g := fun x => (K.activeCoordinates x).iConvexComb (fun v => f (vertexPoint K v))
  have he (s : K.Simplex) (p : K.GeometricSimplex s) :
      g (K.simplexChart s p) = ∑ i : s.val, p.weights i • f (corner K s i) := by
    unfold g
    rw [activeCoordinates_simplexChart, iConvexComb_map, iConvexComb_eq_sum,
      Finsupp.sum_fintype _ _ (by simp)]
    apply Finset.sum_congr rfl
    intro i _
    have h : corner K s i = vertexPoint K ⟨i.val, vertex_mem_of_mem s.property i.property⟩ := by
      apply Subtype.ext
      exact StdSimplex.map_single i _
    rw [h]
  refine ⟨g, (realization_continuous_iff K g).mpr ?_, he⟩
  intro s
  simp only [Function.comp_def, he]
  exact continuous_finsetSum _ (fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).smul continuous_const)

theorem interpolation : interpolationSpec.{u,v} := by
  intro W L hL F _ _ C U hC hU hCU f hf ε hε
  obtain ⟨d, hd, _⟩ := finite_realization_metric L hL
  let d' := d.replaceTopology hd.symm
  let : MetricSpace L.Realization := d'
  let : CompactSpace L.Realization := ⟨finiteRealization_compact L hL⟩
  obtain ⟨r, hr, hrU⟩ := hC.exists_cthickening_subset_open hU hCU
  have hc : IsCompact (Metric.cthickening r C) := Metric.isClosed_cthickening.isCompact
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (hf.mono hrU)) _ (half_pos hε)
  obtain ⟨N, hN⟩ := mesh L hL d' rfl _ (lt_min hr hδ)
  refine ⟨N, fun n hn => ?_⟩
  let m := L.iteratedSubdivisionMap n
  obtain ⟨g, hg⟩ := exists_interpolant (L.Subdivision n) (f ∘ m)
  refine ⟨g, hg, ?_⟩
  rintro s ⟨_, ⟨z, hz, rfl⟩, hCz⟩
  have small (x) (hx : x ∈ star (L.Subdivision n) s)
      (y) (hy : y ∈ star (L.Subdivision n) s) : dist (m x) (m y) < min r δ :=
    (hN n hn).2.2 s x hx y hy
  have near (x) (hx : x ∈ star (L.Subdivision n) s) : m x ∈ Metric.cthickening r C :=
    Metric.mem_cthickening_of_dist_le _ (m z) _ _ hCz
      ((lt_min_iff.mp (small x hx z ⟨s, hz, z, hz, hz⟩)).1.le)
  intro x hx
  refine ⟨hrU (near x hx), ?_⟩
  obtain ⟨t, ⟨p, rfl⟩, ht⟩ := hx
  rw [hg.2]
  let : ConvexSpace ℝ F := .ofModule
  let a := fun i : t.val => (f ∘ m) (corner (L.Subdivision n) t i)
  have hsum : ∑ i, p.weights i • a i = p.iConvexComb a := by
    rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  rw [show (∑ i : t.val, p.weights i • (f ∘ m) (corner (L.Subdivision n) t i)) = _ from hsum]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (dist_iConvexComb_left_le p a _).trans
  apply real_iConvexComb_le
  intro i _
  have hi : corner (L.Subdivision n) t i ∈ star (L.Subdivision n) s :=
    ⟨t, ⟨.single i, rfl⟩, ht⟩
  have hp : (L.Subdivision n).simplexChart t p ∈ star (L.Subdivision n) s :=
    ⟨t, ⟨p, rfl⟩, ht⟩
  exact (hdist _ (near _ hi) _ (near _ hp) (lt_min_iff.mp (small _ hi _ hp)).2).le

private theorem augmented_eq {I : Type u} [Fintype I] (a : I → E) (w : I → ℝ) :
    augmented a w = (∑ i, w i, ∑ i, w i • a i) := by
  apply Prod.ext <;> simp [augmented, Prod.fst_sum, Prod.snd_sum]

theorem fiber : fiberSpec.{u,v} := by
  intro W L F _ _ s a g hg y
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.nonneg, ?_⟩
    rw [augmented_eq, ← hg p, show g (L.simplexChart s p) = y from hp]
    have h := p.total
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    rw [h]
  · rintro ⟨hw, h⟩
    rw [augmented_eq, Prod.mk.injEq] at h
    let p : L.GeometricSimplex s :=
      { weights := Finsupp.equivFunOnFinite.symm w
        nonneg := fun i => by simpa using hw i
        total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using h.1 }
    refine ⟨p, ?_, ?_⟩
    · change g (L.simplexChart s p) = y
      rw [hg]
      simpa [p] using h.2
    · simp [p]

private theorem full_of_open (S : Submodule ℝ (ℝ × E)) (U : Set E)
    (ho : IsOpen U) (hne : U.Nonempty) (h : ∀ y ∈ U, (1, y) ∈ S) : S = ⊤ := by
  obtain ⟨x, hx⟩ := hne
  let T := S.comap (LinearMap.inr ℝ ℝ E)
  let B := (fun y => y + x) ⁻¹' U
  have hb : IsOpen B := ho.preimage (continuous_id.add continuous_const)
  have h0 : (0 : E) ∈ B := by simpa [B] using hx
  have hT : affineSpan ℝ B ≤ T.toAffineSubspace := by
    apply affineSpan_le.mpr
    intro y hy
    change ((0 : ℝ), y) ∈ S
    simpa using S.sub_mem (h (y + x) hy) (h x hx)
  rw [hb.affineSpan_eq_top ⟨0,h0⟩] at hT
  apply top_unique
  rintro ⟨r,y⟩ _
  have hy : ((0 : ℝ), y - r • x) ∈ S := hT (AffineSubspace.mem_top ℝ E _)
  simpa using S.add_mem hy (S.smul_mem r (h x hx))

theorem regular : regularSpec.{u,v} := by
  classical
  intro W L hL F _ _ _ a
  let : Finite L.Simplex := hL
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let S := fun s => LinearMap.range (augmented (a s))
  let G : L.Simplex → Set F := fun s => {y | (1, y) ∈ S s → S s = ⊤}
  have ho (s) : IsOpen (G s) := by
    by_cases hs : S s = ⊤
    · simp [G, hs]
    · have hc := (S s).closed_of_finiteDimensional
      have he : G s = ((fun y : F => ((1 : ℝ), y)) ⁻¹' (S s : Set (ℝ × F)))ᶜ := by
        ext y
        simp [G, hs]
      rw [he]
      exact (hc.preimage (continuous_const.prodMk continuous_id)).isOpen_compl
  have hd (s) : Dense (G s) := by
    rw [dense_iff_inter_open]
    intro U hu hne
    by_cases h : ∀ y ∈ U, (1, y) ∈ S s
    · obtain ⟨x,hx⟩ := hne
      exact ⟨x, hx, fun _ => full_of_open _ U hu ⟨x,hx⟩ h⟩
    · push Not at h
      obtain ⟨x,hx,hn⟩ := h
      exact ⟨x,hx,fun he => (hn he).elim⟩
  apply (dense_iInter_of_isOpen ho hd).mono
  intro y hy s hs
  have ht : LinearMap.range (augmented (a s)) = ⊤ := mem_iInter.mp hy s hs
  refine ⟨LinearMap.range_eq_top.mp ht, ?_, ?_⟩
  · have hk := (augmented (a s)).finrank_range_add_finrank_ker
    rw [ht, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
      Fintype.card_coe] at hk
    omega
  · intro w hw z hz
    rw [LinearMap.mem_ker, map_sub, hw.2, hz.2, sub_self]

/-- Restrict to any collection of affine pieces. The indexed union is finite,
and the dimension budget comes from the original triangulation. -/
theorem genericFiber [FiniteDimensional ℝ E] (hK : K.IsFinite)
    (D : ℕ) (hD : ∀ s : K.Simplex, s.val.card ≤ D + 1)
    (n : ℕ) (A : Set (K.Subdivision n).Simplex)
    (a : (s : (K.Subdivision n).Simplex) → s.val → E)
    (g : (K.Subdivision n).Realization → E)
    (hg : ∀ s ∈ A, ∀ p : (K.Subdivision n).GeometricSimplex s,
      g ((K.Subdivision n).simplexChart s p) = ∑ i : s.val, p.weights i • a s i) :
    A.Finite ∧ Dense {y : E |
      ((⋃ s ∈ A, range ((K.Subdivision n).simplexChart s)) ∩ g ⁻¹' {y}) =
        ⋃ s ∈ A, (K.Subdivision n).simplexChart s ''
          {p | (fun i => p.weights i) ∈ slice (a s) y} ∧
      ∀ s ∈ A, (slice (a s) y).Nonempty →
        Function.Surjective (augmented (a s)) ∧
        Module.finrank ℝ (LinearMap.ker (augmented (a s))) + Module.finrank ℝ E ≤ D ∧
        ∀ w ∈ slice (a s) y, ∀ z ∈ slice (a s) y, w - z ∈ LinearMap.ker (augmented (a s))} := by
  have hf := finite_iteratedSubdivision K hK n
  let : Finite (K.Subdivision n).Simplex := hf
  refine ⟨Set.toFinite _, (regular _ hf a).mono ?_⟩
  intro y hy
  constructor
  · ext x
    simp only [mem_inter_iff, mem_iUnion, mem_range, mem_preimage, mem_singleton_iff,
      mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨s, hs, p, rfl⟩, hp⟩
      refine ⟨s, hs, p, ?_, rfl⟩
      rw [← fiber _ s (a s) g (hg s hs) y]
      exact ⟨p, hp, rfl⟩
    · rintro ⟨s, hs, p, hp, rfl⟩
      refine ⟨⟨s, hs, p, rfl⟩, ?_⟩
      rw [← fiber _ s (a s) g (hg s hs) y] at hp
      obtain ⟨q, hq, he⟩ := hp
      have heq : q = p := by
        ext i
        exact congrFun he i
      exact heq ▸ (show g ((K.Subdivision n).simplexChart s q) = y from hq)
  · rintro s _ ⟨w, hw⟩
    obtain ⟨hs, he, hk⟩ := hy s ⟨w, hw.2⟩
    have hcard := iteratedSubdivision_simplex_card_bound K _ hD n s
    exact ⟨hs, by omega, hk⟩

end JointTopology.HMesh
