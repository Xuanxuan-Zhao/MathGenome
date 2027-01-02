import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrbitDiagonalAverage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrbitKernelTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.UniformPullbackAverage
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Equivariant
open Psi.Summand OrbitGeometry LocalAverage
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
namespace Diagonal
open Change
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] (I : ModelWithCorners ℝ L H)
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- Glue on one base neighborhood, allowing an empty family of entries. -/
lemma glue {n : ℕ} {U : Opens (E n)} {x : E n} (hx : x ∈ U)
    {ι : Type} (B : ι → G → Kernel U)
    (hl : ∀ g : G, ∃ (P : Set G) (W : Opens (E n)), IsOpen P ∧ g ∈ P ∧ x ∈ W ∧
      ∀ (V : Opens (E n)), V ≤ W → ∀ (h : V ≤ U) (ρ : G → ℂ),
      ContMDiff I 𝓘(ℝ,ℂ) ∞ ρ → tsupport ρ ⊆ P → ∀ j,
      let K := fun t => ρ t • restrictK (B j t) h
      (∀ t, IsClassicalPsi 0 (K t)) ∧ IntegratesClassically μ 0 K) :
    ∃ (V : Opens (E n)) (h : V ≤ U), x ∈ V ∧ ∀ j,
      IntegratesClassically μ 0 (fun g => restrictK (B j g) h) := by
  classical
  let : FiniteDimensional ℝ L := FiniteDimensional.of_locallyCompact_manifold G I
  let : T1Space G := I.t1Space G
  choose P W op gp wx good using hl
  rcases isCompact_univ.elim_finite_subcover P op
    (fun g _ => mem_iUnion.mpr ⟨g,gp g⟩) with ⟨s,hs⟩
  have cov : (univ : Set G) ⊆ ⋃ i : s, P i := by
    intro g hg
    rcases mem_iUnion₂.mp (hs hg) with ⟨i,hi,hg'⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hg'⟩
  rcases SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : s => P i) (fun i => op i) cov with ⟨f,hf⟩
  let V : Opens (E n) := ⟨(U : Set _) ∩ ⋂ i : s, (W i : Set _),
    U.isOpen.inter (isOpen_iInter_of_finite fun i : s => (W i).isOpen)⟩
  have hv : V ≤ U := fun _ h => h.1
  refine ⟨V,hv,⟨hx,mem_iInter.mpr fun i => wx i⟩,fun j => ?_⟩
  let ρ : s → G → ℂ := fun i g => f i g
  have sum (g : G) : ∑ i, ρ i g = 1 := by
    have e := f.sum_eq_one (mem_univ g)
    rw [finsum_eq_sum_of_fintype] at e
    simpa [ρ,Complex.ofReal_sum] using congrArg Complex.ofReal e
  let K := fun (i : s) (g : G) => ρ i g • restrictK (B j g) hv
  have hk (i : s) : (∀ t, IsClassicalPsi 0 (K i t)) ∧ IntegratesClassically μ 0 (K i) := by
    apply good i V (fun _ h => mem_iInter.mp h.2 i) hv (ρ i) _ _ j
    · exact Complex.ofRealCLM.contDiff.contMDiff.comp (f i).contMDiff
    · exact (closure_mono (show Function.support (ρ i) ⊆ Function.support (f i) from
        fun g hg hz => hg (by simp [ρ,hz]))).trans (hf i)
  have eq : (fun g => ∑ i, K i g) = fun g => restrictK (B j g) hv := by
    funext g
    simp only [K,← Finset.sum_smul,sum,one_smul]
  rw [← eq]
  exact sumIntegral (K := K) (fun i => (hk i).1) (fun i => (hk i).2)

end Diagonal

open Change LocalCalculus
private lemma commonOpen {α ι : Type} [TopologicalSpace α] [Finite ι]
    {x : α} (Q : ι → Set α) (op : ∀ j, IsOpen (Q j)) (hx : ∀ j, x ∈ Q j) :
    ∃ W : Opens α, x ∈ W ∧ ∀ j, (W : Set α) ⊆ Q j :=
  ⟨⟨⋂ j, Q j,isOpen_iInter_of_finite op⟩,mem_iInter.mpr hx,iInter_subset Q⟩

theorem orbitDiagonalAverage : IndexGeometry.GEO12.Equivariant.Spec.orbitDiagonalAverage := by
  classical
  intro L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y σ hi hh P C J hJ hc K hK hcl i x hx
  let A := Fin T.B.rank × Fin D.B.rank
  let B := fun (j : A) (g : G) => diagonalKernel (K g) i j.1 j.2
  suffices h : ∃ (V : Opens (E M.dim)) (h : V ≤ patch C.atlas i), x ∈ V ∧
      ∀ j, IntegratesClassically μ 0 (fun g => restrictK (B j g) h) by
    rcases h with ⟨V,h,hx',he⟩
    exact ⟨V,h,hx',fun r s => he (r,s)⟩
  apply Diagonal.glue I μ hx B
  intro g₀
  rcases C.atlas.cover (C.base (g₀⁻¹ • backPoint C i x)) with ⟨k,hk⟩
  have hx' : x ∈ domain C i k g₀ := ⟨hx,hk⟩
  rcases mem_nhds_prod_iff.mp (valid (I := I) C i k hm hx') with ⟨o,ho,w,hw,sub⟩
  rcases mem_nhds_iff.mp ho with ⟨O,ho',op,go⟩
  rcases mem_nhds_iff.mp hw with ⟨w',hw',ow,xw⟩
  let U : Opens (E M.dim) := ⟨w',ow⟩
  have dom (g : G) (hg : g ∈ O) : (U : Set _) ⊆ domain C i k g :=
    fun y hy => sub (a := (g,y)) ⟨ho' hg,hw' hy⟩
  let F := shiftBack C i k (G := G)
  let R := fun g : G => shiftBack C k i g⁻¹
  let c := fun (j l : A) => outCoeff (b := b) C i k j.1 l.1
  let e := fun (j l : A) => inCoeff (a := a) C i k l.2 j.2
  have coords (j l : A) : Coordinates I O U (patch C.atlas k) F R (c j l) (e j l) := by
    refine ⟨fun g hg y hy => OrbitGeometry.smooth C i k hm (dom g hg hy),?_,
      fun g hg y hy => (maps C i k (dom g hg hy)).1,
      fun g hg y hy => OrbitGeometry.inverse C i k (dom g hg hy),?_,
      fun g hg y hy => outputSmooth (b := b) C i k hm j.1 l.1 (dom g hg hy),
      fun g hg y hy => inputSmooth (a := a) C i k hm l.2 j.2 (dom g hg hy)⟩
    · intro g hg
      let Z := chartOpen C k i I hm g⁻¹
      have eq : F g '' (U : Set _) = (Z : Set _) ∩ R g ⁻¹' (U : Set _) := by
        ext y
        constructor
        · rintro ⟨z,hz,rfl⟩
          refine ⟨maps C i k (dom g hg hz),?_⟩
          change shiftBack C k i g⁻¹ (shiftBack C i k g z) ∈ U
          rwa [OrbitGeometry.inverse C i k (dom g hg hz)]
        · rintro ⟨hy,hz⟩
          refine ⟨R g y,hz,?_⟩
          simpa only [inv_inv] using OrbitGeometry.inverse C k i (g := g⁻¹) hy
      rw [eq]
      exact (slice (I := I) C k i hm g⁻¹).continuousOn.isOpen_inter_preimage Z.isOpen U.isOpen
    · rintro g hg _ ⟨y,hy,rfl⟩
      exact (OrbitGeometry.smooth (I := I) C k i hm (maps C i k (dom g hg hy))).comp (g,F g y)
        (f := fun p : G × E M.dim => (p.1⁻¹,p.2))
        (((contMDiff_inv I ∞).contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  -- Shrink before integration so all principal symbols refer to the same domain.
  choose Q W oq gq qo xW wu good using fun j l : A =>
    uniformPullbackAverage I μ op go (show x ∈ U from xw)
      (hc.2 k l.1 l.2) (coords j l)
  rcases commonOpen (fun p : A × A => Q p.1 p.2) (fun p => oq p.1 p.2)
    (fun p => gq p.1 p.2) with ⟨S,gs,sq⟩
  rcases commonOpen (fun p : A × A => (W p.1 p.2 : Set (E M.dim)))
    (fun p => (W p.1 p.2).isOpen) (fun p => xW p.1 p.2) with ⟨Z,xz,zw⟩
  refine ⟨O ∩ (S : Set G),Z,op.inter S.isOpen,⟨go,gs⟩,xz,?_⟩
  intro V hv h ρ hρ hs j
  have vw (l : A) : V ≤ W j l := fun _ hy => zw (j,l) (hv hy)
  choose N hn cn an using fun l : A => good j l V (vw l) ρ hρ
    (fun _ ht => sq (j,l) (hs ht).2)
  have eq : (fun g => ∑ l, N l g) = fun g => ρ g • restrictK (B j g) h := by
    funext g
    by_cases hg : g ∈ O
    · have subV : (V : Set _) ⊆ domain C i k g :=
        fun _ hy => dom g hg (wu j j (vw j hy))
      apply ContinuousLinearMap.ext
      intro φ
      rcases OrbitGeometry.transport I μ hm X Y σ hi hh P C J hJ hc K hK hcl
        g i k V subV φ j.1 j.2 with ⟨ψ,hψ,zψ,act⟩
      rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,restrictK_apply,
        smul_eq_mul]
      change _ = ρ g * (K g).val i i j.1 j.2 (extendKernelTest h φ)
      rw [act,Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases (hn (u,v)).2 g hg φ with ⟨θ,et,nt⟩
      -- The scalar Haar weight multiplies the transported test function.
      have et' : θ = ρ g • ψ u v := by
        apply TestFunction.ext
        intro z
        rw [et]
        change _ = ρ g * ψ u v z
        by_cases hz : z ∈ (F g '' (V : Set _)) ×ˢ (F g '' (V : Set _))
        · rw [indicator_of_mem hz,hψ u v z hz]
          dsimp only [R,c,e]
          ring
        · rw [indicator_of_notMem hz,zψ u v z hz,mul_zero]
      rw [nt,et']
      change (J.val k k u v) (ρ g • ψ u v) = _
      rw [map_smul,smul_eq_mul]
    · have hz : ρ g = 0 := by
        by_contra ne
        exact hg (hs (subset_tsupport ρ ne)).1
      apply ContinuousLinearMap.ext
      intro φ
      simp [hz,fun l => (hn l).1 g hg]
  rw [← eq]
  exact ⟨fun g => (Excision.KernelTransfer.sum_entry (fun l => cn l g)).1,sumIntegral cn an⟩
end IndexGeometry.GEO12.Equivariant
