import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HaarSubgroupGeometry
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set
open scoped Topology Manifold ContDiff

namespace LocalUniformity.HaarSubgroupGeometry

noncomputable section

universe u v

theorem exp_add_smul (N : NilpotentLieGroup.{u,v}) (X : N.Algebra) (a b : ℝ) :
    N.exp ((a + b) • X) = N.exp (a • X) * N.exp (b • X) :=
  (ExpDerivative.oneParameter N X).2 a b

theorem exp_intCast_smul (N : NilpotentLieGroup.{u,v}) (X : N.Algebra) (z : ℤ) :
    N.exp ((z : ℝ) • X) = (N.exp X) ^ z := by
  simpa only [NilpotentLieGroup.realPower, (Bch.diffeomorphism N).1 X] using
    Bch.integerPower N (N.exp X) z

theorem exponential_topology : HaarSubgroupGeometrySpec.exponentialTopologyStatement.{u,v} := by
  intro N k d M B
  obtain ⟨hL, hR, he, hl⟩ := Bch.diffeomorphism N
  exact ⟨he.continuous, hl.continuous, hL, hR⟩

theorem exp_contMDiff_two : HaarSubgroupGeometrySpec.expContMDiffTwoStatement.{u,v} := by
  intro N k d M B
  exact (Bch.diffeomorphism N).2.2.1.of_le (by simp)

theorem orderedExponential_continuous {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (Y : Fin d → N.Algebra) : Continuous (orderedExponential Y) := by
  unfold orderedExponential
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod (List.finRange d) (fun i _ =>
    (ExpDerivative.oneParameter N (Y i)).1.continuous.comp (continuous_apply i))

theorem orderedChart_continuous :
    HaarSubgroupGeometrySpec.orderedChartContinuousStatement.{u,v} := by
  intro N k d M B
  obtain ⟨_, hl, _, hR⟩ := exponential_topology B
  let L : N.Model →L[ℝ] (Fin d → ℝ) := B.basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  let inp (g : N.G) (q : Unit × Fin d) := L (N.log g) q.2
  have hi : Continuous inp := continuous_pi fun q =>
    (continuous_apply q.2).comp (L.continuous.comp hl)
  choose p _ hp using (Basis.triangularChartLaws B).2.1
  apply continuous_pi
  intro j
  apply ((continuous_apply ((), j)).comp hi |>.add ((p j).continuous_eval.comp hi)).congr
  intro g
  have he : B.basis.equivFun.symm (fun l => inp g ((), l)) = N.log g :=
    B.basis.equivFun.symm_apply_apply _
  change inp g ((), j) + (p j).eval (inp g) = B.orderedChart g j
  have h := hp j (inp g)
  change B.orderedChart (N.exp (B.basis.equivFun.symm (fun l => inp g ((), l)))) j =
    inp g ((), j) + (p j).eval (inp g) at h
  rw [he, hR] at h
  exact h.symm

theorem subgroup_log_lieSubalgebra :
    HaarSubgroupGeometrySpec.subgroupLogLieSubalgebraStatement.{u,v} := by
  intro N k d M B H hH hconn
  obtain ⟨S, hs, _⟩ := Bch.subgroup N H hH hconn
  exact ⟨S, hs⟩

theorem correctionCongr {ι : Type*} {d : ℕ}
    {p : MvPolynomial (ι × Fin d) ℝ} {j : Fin d}
    (hp : ∀ a ∈ p.support, ∀ q, a q ≠ 0 → q.2 < j)
    {t s : ι × Fin d → ℝ} (h : ∀ q, q.2 < j → t q = s q) :
    p.eval t = p.eval s := by
  classical
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro i hi _
  obtain ⟨a, ha, hai⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  exact h i (hp a ha i (Finsupp.mem_support_iff.mp hai))

theorem isClosed_of_compact_intersectionQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (Γ H : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (H ⧸ Γ.subgroupOf H)] :
    IsClosed (H : Set G) := by
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  let Λ := Γ.subgroupOf H
  let q : G → G ⧸ Γ := QuotientGroup.mk
  let p : H → H ⧸ Λ := QuotientGroup.mk
  let f : (H ⧸ Λ) → G ⧸ Γ :=
    Quotient.lift (fun h : H => q (h : G)) (fun a b hab => by
      apply QuotientGroup.eq.mpr
      change QuotientGroup.leftRel Λ a b at hab
      rw [QuotientGroup.leftRel_apply] at hab
      exact hab)
  have hcomm (h : H) : f (p h) = q (h : G) := rfl
  have hf : Continuous f :=
    (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hinj : Function.Injective f := by
    intro X Y h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective X
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective Y
    change (QuotientGroup.mk (s := Γ) (a : G)) = QuotientGroup.mk (b : G) at h
    apply (QuotientGroup.eq (s := Λ)).mpr
    change (a : G)⁻¹ * (b : G) ∈ Γ
    exact QuotientGroup.eq.mp h
  have hemb := hf.isClosedEmbedding hinj
  obtain ⟨U, hU, hΓU⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({1} : Set Γ))
  have hone : (1 : G) ∈ U := by
    have h : (1 : Γ) ∈ (Subtype.val ⁻¹' U : Set Γ) := hΓU.symm ▸ Set.mem_singleton 1
    exact h
  have hc : Continuous (fun xy : G × G => xy.1⁻¹ * xy.2) :=
    continuous_fst.inv.mul continuous_snd
  have hsmall : (fun xy : G × G => xy.1⁻¹ * xy.2) ⁻¹' U ∈ 𝓝 ((1 : G), 1) :=
    hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hone))
  rw [nhds_prod_eq] at hsmall
  obtain ⟨V₁, hV₁, V₂, hV₂, hVsub⟩ := Filter.mem_prod_iff.mp hsmall
  let V := interior (V₁ ∩ V₂)
  have hV : IsOpen V := isOpen_interior
  have h1V : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hV₁ hV₂)
  have qInj : Set.InjOn q V := by
    intro x hx y hy hq
    have hm : x⁻¹ * y ∈ Γ := QuotientGroup.eq.mp hq
    have hu : x⁻¹ * y ∈ U := by
      exact hVsub (a := (x, y)) ⟨(interior_subset hx).1, (interior_subset hy).2⟩
    have hh : (⟨x⁻¹ * y, hm⟩ : Γ) ∈ ({1} : Set Γ) := by
      rw [← hΓU]
      exact hu
    exact inv_mul_eq_one.mp (congrArg Subtype.val (Set.mem_singleton_iff.mp hh))
  have hopen : IsOpen (p '' (Subtype.val ⁻¹' V : Set H)) :=
    QuotientGroup.isOpenMap_coe _ (hV.preimage continuous_subtype_val)
  obtain ⟨W, hW, hWeq⟩ := hemb.isInducing.isOpen_iff.mp hopen
  let U₀ := V ∩ q ⁻¹' W
  have hU₀ : IsOpen U₀ := hV.inter (hW.preimage QuotientGroup.continuous_mk)
  have h1U₀ : (1 : G) ∈ U₀ := by
    refine ⟨h1V, ?_⟩
    have hh : p 1 ∈ p '' (Subtype.val ⁻¹' V : Set H) := ⟨1, h1V, rfl⟩
    rw [← hWeq] at hh
    exact hh
  have hpreRange : (H : Set G) ⊆ q ⁻¹' Set.range f :=
    fun x hx => ⟨p ⟨x, hx⟩, rfl⟩
  have hlocal : closure (H : Set G) ∩ U₀ ⊆ H := by
    intro x hx
    have hqx : q x ∈ Set.range f :=
      closure_minimal hpreRange (hemb.isClosed_range.preimage QuotientGroup.continuous_mk) hx.1
    obtain ⟨Y, hY⟩ := hqx
    have hY' : Y ∈ p '' (Subtype.val ⁻¹' V : Set H) := by
      rw [← hWeq]
      change f Y ∈ W
      rw [hY]
      exact hx.2.2
    obtain ⟨h, hv, hh⟩ := hY'
    have he : q x = q (h : G) := by rw [← hcomm, hh, hY]
    have hx' : x = (h : G) := qInj hx.2.1 hv he
    exact hx'.symm ▸ h.property
  let K := H.topologicalClosure
  let I : Subgroup K := H.subgroupOf K
  have hsub : (Subtype.val ⁻¹' U₀ : Set K) ⊆ (I : Set K) :=
    fun x hx => hlocal ⟨x.property, hx⟩
  have hIOpen : IsOpen (I : Set K) :=
    I.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
      ((hU₀.preimage continuous_subtype_val).mem_nhds
        (show (1 : K) ∈ (Subtype.val ⁻¹' U₀ : Set K) from h1U₀)) hsub)
  have hIClosed : IsClosed (I : Set K) :=
    (⟨I, hIOpen⟩ : OpenSubgroup K).isClosed
  have hclosedK : IsClosed (K : Set G) := isClosed_closure
  have himage : Subtype.val '' (I : Set K) = (H : Set G) := by
    ext x
    exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨⟨x, subset_closure hx⟩, hx, rfl⟩⟩
  rw [← himage]
  exact hclosedK.isClosedEmbedding_subtypeVal.isClosedMap _ hIClosed

theorem rationalSubgroup_isClosed {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (H : Subgroup N.G)
    (hH : IsRationalSubgroup M.lattice H) : IsClosed (H : Set N.G) := by
  let : DiscreteTopology M.lattice := M.isLattice.1
  let : CompactSpace (H ⧸ M.lattice.subgroupOf H) := hH.2.2
  exact isClosed_of_compact_intersectionQuotient M.lattice H

theorem subgroupExponentialHomeomorph {N : NilpotentLieGroup.{u,v}}
    (H : Subgroup N.G) (S : LieSubalgebra ℝ N.Algebra)
    (hS : (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G))
    (hL : Function.LeftInverse N.log N.exp) (hR : Function.RightInverse N.log N.exp)
    (he : Continuous N.exp) (hl : Continuous N.log) :
    ∃ e : S ≃ₜ H, ∀ X : S, (e X : N.G) = N.exp (X : N.Algebra) := by
  let forward : S → H := fun X => ⟨N.exp (X : N.Algebra), by
    have hX := X.property
    change (X : N.Algebra) ∈ (S : Set N.Algebra) at hX
    rwa [hS] at hX⟩
  let backward : H → S := fun g => ⟨N.log (g : N.G), by
    change N.log (g : N.G) ∈ (S : Set N.Algebra)
    rw [hS]
    change N.exp (N.log (g : N.G)) ∈ H
    rw [hR]
    exact g.property⟩
  refine ⟨{ toFun := forward
            invFun := backward
            left_inv := fun X => Subtype.ext (hL (X : N.Algebra))
            right_inv := fun g => Subtype.ext (hR (g : N.G))
            continuous_toFun := (he.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (hl.comp continuous_subtype_val).subtype_mk _ },
    fun X => rfl⟩

/-- For the intrinsic atlas, the unique chart is the inverse of the restricted
ambient exponential. In this chart the product is the restricted log product. -/
private theorem subgroupLieGroup {N : NilpotentLieGroup.{u,v}} (H : Subgroup N.G)
    (S : Submodule ℝ N.Model) (e : S ≃ₜ H)
    (he : ∀ X : S, (e X : N.G) = N.exp (X : N.Model)) :
    @LieGroup ℝ _ S _ S _ _ 𝓘(ℝ, S) ∞ H _ _
      e.symm.isOpenEmbedding.singletonChartedSpace := by
  let h := e.symm.isOpenEmbedding
  let : ChartedSpace S H := h.singletonChartedSpace
  have hmfd : IsManifold 𝓘(ℝ, S) ∞ H := h.isManifold_singleton
  have hc : ContMDiff 𝓘(ℝ, S) 𝓘(ℝ, S) ∞ e.symm := contMDiff_isOpenEmbedding h
  obtain ⟨hl, _, hExp, hLog⟩ := Bch.diffeomorphism N
  have hlog (x : H) : (e.symm x : N.Model) = N.log (x : N.G) := by
    exact (hl (e.symm x : N.Model)).symm.trans (congrArg N.log (by simpa using (he (e.symm x)).symm))
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  let htop := Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hQ
    S.closed_of_finiteDimensional
  let P : N.Model →L[ℝ] S := S.projectionOntoL Q htop
  let j : S × S →L[ℝ] N.Model × N.Model :=
    (S.subtypeL.comp (ContinuousLinearMap.fst ℝ S S)).prod
      (S.subtypeL.comp (ContinuousLinearMap.snd ℝ S S))
  let m (p : S × S) : S := e.symm (e p.1 * e p.2)
  have hm : ContDiff ℝ ∞ m := by
    let L : N.G → N.Model := N.log
    have hL : ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ L := hLog
    have ha : ContDiff ℝ ∞ (fun p : N.Model × N.Model => L (N.exp p.1 * N.exp p.2)) :=
      (hL.comp ((hExp.comp contDiff_fst.contMDiff).mul
        (hExp.comp contDiff_snd.contMDiff))).contDiff
    suffices (fun p : S × S => P (N.log (N.exp (j p).1 * N.exp (j p).2))) = m by
      rw [← this]
      exact P.contDiff.comp (ha.comp j.contDiff)
    funext p
    have hval : (N.log (N.exp (j p).1 * N.exp (j p).2) : N.Model) = (m p : N.Model) := by
      change N.log (N.exp (p.1 : N.Model) * N.exp (p.2 : N.Model)) = (m p : N.Model)
      exact (congrArg (fun g => (N.log g : N.Model))
        (congrArg₂ (· * ·) (he p.1).symm (he p.2).symm)).trans
        (hlog (e p.1 * e p.2)).symm
    exact (congrArg P hval).trans (Submodule.projectionOntoL_apply_left htop (m p))
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · apply ContMDiff.of_comp_isOpenEmbedding h
    refine (hm.contMDiff.comp ((hc.comp contMDiff_fst).prodMk_space
      (hc.comp contMDiff_snd))).congr ?_
    intro p
    simp [m]
  · apply ContMDiff.of_comp_isOpenEmbedding h
    refine (hc.neg).congr ?_
    intro x
    change e.symm x⁻¹ = -e.symm x
    symm
    apply e.injective
    apply Subtype.ext
    have hneg := exp_intCast_smul N (e.symm x : N.Model) (-1)
    have hx : N.exp (e.symm x : N.Model) = (x : N.G) := by
      simpa using (he (e.symm x)).symm
    rw [e.apply_symm_apply, he]
    change N.exp ((-e.symm x : S) : N.Model) = (x : N.G)⁻¹
    change N.exp (((-1 : ℤ) : ℝ) • (e.symm x : N.Model)) =
      (N.exp (e.symm x : N.Model)) ^ (-1 : ℤ) at hneg
    simpa only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, zpow_neg, zpow_one,
      Submodule.coe_neg, hx] using hneg

/-- A smooth map of vector spaces that is homogeneous on real lines equals
its derivative at zero. -/
private theorem linearEquiv_of_homogeneous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : E → F) (hc : DifferentiableAt ℝ c 0) (hb : Function.Bijective c)
    (hsmul : ∀ (X : E) (t : ℝ), c (t • X) = t • c X) :
    ∃ A : E ≃ₗ[ℝ] F, ∀ X, A X = c X := by
  have hder (X : E) : fderiv ℝ c 0 X = c X := by
    have hline : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const X
    have h1 := hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ X).symm
    have h2 : HasDerivAt (fun t : ℝ => t • c X) (c X) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (c X)
    rw [show c ∘ (fun t : ℝ => t • X) = (fun t : ℝ => t • c X) from funext (hsmul X)] at h1
    exact h1.unique h2
  let L := (fderiv ℝ c 0).toLinearMap
  have hL : (L : E → F) = c := funext hder
  exact ⟨LinearEquiv.ofBijective L (hL.symm ▸ hb), hder⟩

/-- The equality of integer powers in the ambient group first gives
homogeneity at rational parameters, then continuity gives it on ℝ. -/
private theorem exponential_coordinates_smul {N K : NilpotentLieGroup.{u,v}}
    (S : Submodule ℝ N.Model) (f : K.G →* N.G) (c : K.Algebra → S)
    (hc : Continuous c) (hcompat : ∀ X, N.exp (c X : N.Model) = f (K.exp X))
    (X : K.Algebra) (t : ℝ) : c (t • X) = t • c X := by
  have hi := (Bch.diffeomorphism N).1.injective
  have hz (z : ℤ) (Y : K.Algebra) : c ((z : ℝ) • Y) = (z : ℝ) • c Y := by
    apply Subtype.ext
    apply hi
    change N.exp (c ((z : ℝ) • Y) : N.Model) = N.exp ((z : ℝ) • (c Y : N.Model))
    calc
      _ = f (K.exp ((z : ℝ) • Y)) := hcompat _
      _ = f (K.exp Y) ^ z := by rw [exp_intCast_smul, map_zpow]
      _ = (N.exp (c Y : N.Model)) ^ z := congrArg (· ^ z) (hcompat Y).symm
      _ = _ := (exp_intCast_smul N (c Y : N.Model) z).symm
  have hq (q : ℚ) : c ((q : ℝ) • X) = (q : ℝ) • c X := by
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hm : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, mul_comm, div_mul_cancel₀ _ hd]
    have hden (Y : K.Algebra) : c ((q.den : ℝ) • Y) = (q.den : ℝ) • c Y := by
      simpa only [Int.cast_natCast] using hz (q.den : ℤ) Y
    apply smul_right_injective S hd
    change (q.den : ℝ) • c ((q : ℝ) • X) = (q.den : ℝ) • ((q : ℝ) • c X)
    rw [← hden, smul_smul, smul_smul, hm, hz]
  exact congrFun ((Rat.denseRange_cast (𝕜 := ℝ)).equalizer
    (hc.comp (continuous_id.smul continuous_const)) (continuous_id.smul continuous_const)
    (funext hq)) t

theorem closedConnectedSubgroupGeometry :
    HaarSubgroupGeometrySpec.closedConnectedSubgroupGeometryStatement.{u,v} := by
  intro N k d M B H hclosed hconn
  obtain ⟨S, hS⟩ := subgroup_log_lieSubalgebra B H hclosed hconn
  obtain ⟨he, hl, hL, hR⟩ := exponential_topology B
  obtain ⟨eS, heS⟩ := subgroupExponentialHomeomorph H S hS hL hR he hl
  let V : Submodule ℝ N.Model := S.toSubmodule
  let e : V ≃ₜ H := eS
  have heq (X : V) : (e X : N.G) = N.exp (X : N.Model) := heS X
  let h := e.symm.isOpenEmbedding
  let : ChartedSpace V H := h.singletonChartedSpace
  let : IsManifold 𝓘(ℝ, V) ∞ H := h.isManifold_singleton
  let : LieGroup 𝓘(ℝ, V) ∞ H := subgroupLieGroup H V e heq
  let : SimplyConnectedSpace H := e.symm.toHomotopyEquiv.simplyConnectedSpace
  let : SecondCountableTopology H :=
    (Topology.IsEmbedding.subtypeVal (p := fun x : N.G => x ∈ H)).secondCountableTopology
  let K : NilpotentLieGroup.{u,v} := { Model := V, G := H }
  let c (X : K.Algebra) : V := e.symm (K.exp X)
  obtain ⟨hKL, hKR, hKE, _⟩ := Bch.diffeomorphism K
  have hchart : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm := contMDiff_isOpenEmbedding h
  have hc : ContDiff ℝ ∞ (show V → V from c) := (hchart.comp hKE).contDiff
  have hb : Function.Bijective c :=
    e.symm.bijective.comp ⟨hKL.injective, hKR.surjective⟩
  have hcompat (X : K.Algebra) : N.exp (c X : N.Model) = (K.exp X : N.G) := by
    simpa [c] using (heq (c X)).symm
  have hsmul := exponential_coordinates_smul (K := K) V H.subtype c hc.continuous hcompat
  obtain ⟨A, hA⟩ := linearEquiv_of_homogeneous (show V → V from c)
    (hc.differentiable (by simp) 0) hb hsmul
  refine ⟨S, K, MulEquiv.refl H, A, hS, continuous_id, continuous_id, fun X => ?_⟩
  exact (hcompat X).symm.trans
    (congrArg (fun z : V => N.exp (z : N.Model)) (hA (show V from X)).symm)

end

end LocalUniformity.HaarSubgroupGeometry
