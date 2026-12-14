import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HaarSubgroupFiltration
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Baire.LocallyCompactRegular

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupGeometry
open Set Topology
open scoped commutatorElement

namespace LocalUniformity.HaarSubgroupFiltration

noncomputable section

universe u v

open HaarSubgroupGeometrySpec

private theorem compact_cosetRepresentatives {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] :
    ∃ K : Set G, IsCompact K ∧ (QuotientGroup.mk : G → G ⧸ Γ) '' K = univ := by
  classical
  let q : G → G ⧸ Γ := QuotientGroup.mk
  choose U hUc hU using fun x : G => exists_compact_mem_nhds x
  have hcover : (univ : Set (G ⧸ Γ)) ⊆ ⋃ x : G, q '' interior (U x) := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨x, ⟨x, mem_interior_iff_mem_nhds.mpr (hU x), rfl⟩⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x => q '' interior (U x))
    (fun _ => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcover
  refine ⟨⋃ x ∈ J, U x, J.isCompact_biUnion (fun x _ => hUc x),
    eq_univ_iff_forall.mpr (fun y => ?_)⟩
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.mp (hJ (mem_univ y))
  exact ⟨z, mem_iUnion₂.mpr ⟨x, hx, interior_subset hz⟩, rfl⟩

private theorem compact_quotient_of_compact_representatives {G : Type*} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) {K : Set G} (hK : IsCompact K)
    (hrep : (QuotientGroup.mk : G → G ⧸ Γ) '' K = univ) : CompactSpace (G ⧸ Γ) :=
  ⟨hrep ▸ hK.image QuotientGroup.continuous_mk⟩

private theorem subgroupOf_discrete {G : Type*} [Group G] [TopologicalSpace G]
    (Γ K : Subgroup G) [DiscreteTopology Γ] :
    DiscreteTopology (Γ.subgroupOf K) := by
  let f : Γ.subgroupOf K → Γ := fun x => ⟨x.1.1, x.2⟩
  have hf : Topology.IsInducing f := by
    have hh : Topology.IsInducing ((Subtype.val : Γ → G) ∘ f) :=
      show Topology.IsInducing ((Subtype.val : K → G) ∘
        (Subtype.val : Γ.subgroupOf K → K)) from
        Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact Topology.IsInducing.subtypeVal.of_comp_iff.mp hh
  have hinj : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : Γ => (y : G)) h))
  exact (show Topology.IsEmbedding f from ⟨hf, hinj⟩).discreteTopology

/-- A closed subgroup whose right cosets are detected by coordinates in which
the ambient lattice has discrete image inherits a compact intersection quotient. -/
private theorem compact_intersectionQuotient_of_discrete_projection
    {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace P]
    (Γ K : Subgroup G) [CompactSpace (G ⧸ Γ)] (hK : IsClosed (K : Set G))
    (p : G → P) (hp : Continuous p) (hcos : ∀ x y, p x = p y ↔ x * y⁻¹ ∈ K)
    (hDisc : IsDiscrete (p '' (Γ : Set G))) (hClosed : IsClosed (p '' (Γ : Set G))) :
    CompactSpace (K ⧸ Γ.subgroupOf K) := by
  classical
  obtain ⟨C, hC, hcover⟩ := compact_cosetRepresentatives Γ
  let T := p '' C ∩ p '' (Γ : Set G)
  have hcT : IsCompact T := (hC.image hp).inter_right hClosed
  have hfT : T.Finite := hcT.finite (hDisc.mono inter_subset_right)
  choose δ hδ using fun y : T => y.property.2
  let D (y : T) : Set G := ((fun x => x * (δ y)⁻¹) '' C) ∩ K
  let U : Set G := ⋃ y : T, D y
  have hU : IsCompact U := by
    let : Finite T := hfT.to_subtype
    exact isCompact_iUnion fun y => (hC.image (continuous_mul_const _)).inter_right hK
  let V : Set K := Subtype.val ⁻¹' U
  have hV : IsCompact V := hK.isClosedEmbedding_subtypeVal.isCompact_preimage hU
  apply compact_quotient_of_compact_representatives (Γ.subgroupOf K) hV
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg := hcover.symm ▸ (mem_univ ((QuotientGroup.mk (g : G)) : G ⧸ Γ))
  obtain ⟨c, hc, hcq⟩ := hg
  have hγ : c⁻¹ * (g : G) ∈ Γ := QuotientGroup.eq.mp hcq
  let γ := c⁻¹ * (g : G)
  have hcγ : c * γ = (g : G) := mul_inv_cancel_left _ _
  have hp' : p c = p γ⁻¹ := (hcos _ _).mpr (by simp [hcγ])
  have hT : p c ∈ T := ⟨⟨c, hc, rfl⟩, ⟨γ⁻¹, Γ.inv_mem hγ, hp'.symm⟩⟩
  let y : T := ⟨p c, hT⟩
  have hcy : c * (δ y)⁻¹ ∈ K := (hcos _ _).mp (hδ y).2.symm
  let k : K := ⟨c * (δ y)⁻¹, hcy⟩
  have hk : k ∈ V := mem_iUnion.mpr ⟨y, ⟨⟨c, hc, rfl⟩, hcy⟩⟩
  refine ⟨k, hk, QuotientGroup.eq.mpr ?_⟩
  change (c * (δ y)⁻¹)⁻¹ * (g : G) ∈ Γ
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  exact Γ.mul_mem (hδ y).1 hγ

/-- The prefix ending before the first tail coordinate detects the right cosets of a layer. -/
private theorem layer_prefix
    (htop : exponentialTopologyStatement.{u,v})
    (hcongr : correctionCongrStatement.{0})
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (i : ℕ) :
    ∃ j : ℕ, ∀ x y : N.G,
      (∀ l : Fin d, (l : ℕ) < j → B.orderedChart x l = B.orderedChart y l) ↔
        x * y⁻¹ ∈ M.layer i := by
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  obtain ⟨_, _, hleft, hright⟩ := htop B
  have hexp0 : N.exp 0 = 1 := by
    simpa [NilpotentLieGroup.realPower] using Bch.integerPower N (1 : N.G) 0
  have hlog1 : N.log (1 : N.G) = 0 := hexp0 ▸ hleft 0
  let E := orderedExponential fun l => B.basis l
  have hE (x : N.G) : E (B.orderedChart x) = x := B.orderedChart.symm_apply_apply x
  obtain ⟨hlog, _, hmul, _⟩ := Basis.triangularChartLaws B
  have htail (x : N.G) : x ∈ M.layer i ↔
      ∀ l : Fin d, (l : ℕ) < j → B.basis.repr (N.log x) l = 0 := by
    have hm : x ∈ M.layer i ↔ N.log x ∈ M.lieLayer i := by
      change x ∈ M.layer i ↔ N.exp (N.log x) ∈ M.layer i
      rw [hright x]
    rw [hm, hj]
    change N.log x ∈ Submodule.span ℝ (B.basis '' {l : Fin d | j ≤ (l : ℕ)}) ↔ _
    rw [B.basis.mem_span_image]
    constructor
    · intro h l hl
      by_contra hn
      exact (not_le_of_gt hl) (h (Finsupp.mem_support_iff.mpr hn))
    · intro h l hl
      exact le_of_not_gt fun hn => Finsupp.mem_support_iff.mp hl (h l hn)
  have hmul_coord (x y x' y' : N.G) (l : Fin d)
      (h₁ : ∀ m < l, B.orderedChart x m = B.orderedChart x' m)
      (h₂ : ∀ m < l, B.orderedChart y m = B.orderedChart y' m) :
      B.orderedChart (x * y) l = B.orderedChart (x' * y') l ↔
      B.orderedChart x l + B.orderedChart y l =
        B.orderedChart x' l + B.orderedChart y' l := by
    obtain ⟨p, hs, hp⟩ := hmul l
    let t : Bool × Fin d → ℝ := fun a => if a.1 then B.orderedChart y a.2 else B.orderedChart x a.2
    let t' : Bool × Fin d → ℝ := fun a => if a.1 then B.orderedChart y' a.2 else B.orderedChart x' a.2
    have heval : p.eval t = p.eval t' := hcongr (fun a ha q hq => (hs a ha).2 q hq)
      (by rintro ⟨b, m⟩ hm; cases b <;> simp [t, t', h₁ m hm, h₂ m hm])
    have ht := hp t
    have ht' := hp t'
    change B.orderedChart (E (B.orderedChart x) * E (B.orderedChart y)) l =
      B.orderedChart x l + B.orderedChart y l + p.eval t at ht
    change B.orderedChart (E (B.orderedChart x') * E (B.orderedChart y')) l =
      B.orderedChart x' l + B.orderedChart y' l + p.eval t' at ht'
    simp only [hE] at ht ht'
    rw [ht, ht', heval, add_left_inj]
  have hlog_coord (x y : N.G) (l : Fin d)
      (h : ∀ m < l, B.orderedChart x m = B.orderedChart y m) :
      B.basis.repr (N.log x) l = B.basis.repr (N.log y) l ↔
        B.orderedChart x l = B.orderedChart y l := by
    obtain ⟨p, hs, hp⟩ := hlog l
    let t : Unit × Fin d → ℝ := fun a => B.orderedChart x a.2
    let t' : Unit × Fin d → ℝ := fun a => B.orderedChart y a.2
    have heval : p.eval t = p.eval t' := hcongr (fun a ha q hq => (hs a ha).2 q hq)
      (fun q hq => h q.2 hq)
    have ht := hp t
    have ht' := hp t'
    change B.basis.repr (N.log (E (B.orderedChart x))) l =
      B.orderedChart x l + p.eval t at ht
    change B.basis.repr (N.log (E (B.orderedChart y))) l =
      B.orderedChart y l + p.eval t' at ht'
    simp only [hE] at ht ht'
    rw [ht, ht', heval, add_left_inj]
  have htail' (x : N.G) : x ∈ M.layer i ↔
      ∀ l : Fin d, (l : ℕ) < j → B.orderedChart x l = B.orderedChart 1 l := by
    rw [htail]
    have hzero (l : Fin d) : B.basis.repr (N.log (1 : N.G)) l = 0 := by simp [hlog1]
    constructor
    · intro hx l
      induction l using Fin.strong_induction_on with
      | h l ih =>
        intro hl
        exact (hlog_coord x 1 l (fun m hm => ih m hm (lt_trans hm hl))).mp ((hx l hl).trans (hzero l).symm)
    · intro hx l hl
      exact ((hlog_coord x 1 l (fun m hm => hx m (lt_trans hm hl))).mpr (hx l hl)).trans (hzero l)
  refine ⟨j, fun x y => ?_⟩
  rw [htail']
  constructor
  · intro h l hl
    have hm := (hmul_coord x y⁻¹ y y⁻¹ l
      (fun m hm => h m (lt_trans hm hl)) (fun _ _ => rfl)).mpr (by rw [h l hl])
    simpa using hm
  · intro h l hl
    have hm := (hmul_coord (x * y⁻¹) y 1 y l
      (fun m hm => h m (lt_trans hm hl)) (fun _ _ => rfl)).mpr (by rw [h l hl])
    simpa using hm

private theorem layer_connected
    (htop : exponentialTopologyStatement.{u,v})
    (hsub : subgroupExponentialHomeomorphStatement.{u,v})
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (H : Subgroup N.G) (S : LieSubalgebra ℝ N.Algebra)
    (hS : (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G)) (i : ℕ) :
    IsConnected ((M.layer i).subgroupOf H : Set H) := by
  obtain ⟨hexp, hlog, hleft, hright⟩ := htop B
  obtain ⟨e, he⟩ := hsub H S hS hleft hright hexp hlog
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  let T := (basisTail (fun l => B.basis l) j).comap S.toSubmodule.subtype
  have hT : e ⁻¹' ((M.layer i).subgroupOf H : Set H) = (T : Set S) := by
    ext X
    change (e X : N.G) ∈ M.layer i ↔ (X : N.Algebra) ∈ basisTail (fun l => B.basis l) j
    rw [he]
    exact Set.ext_iff.mp hj _
  exact e.isConnected_preimage.mp (hT ▸ T.convex.isConnected ⟨0, T.zero_mem⟩)

private theorem lattice_layer
    (htop : exponentialTopologyStatement.{u,v})
    (hchart : orderedChartContinuousStatement.{u,v})
    (hcongr : correctionCongrStatement.{0})
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (H : Subgroup N.G) (hH : IsClosed (H : Set N.G))
    (hΔ : IsLattice (M.lattice.subgroupOf H)) (i : ℕ) :
    IsLattice ((M.lattice.subgroupOf H).subgroupOf ((M.layer i).subgroupOf H)) := by
  let Δ := M.lattice.subgroupOf H
  let K := (M.layer i).subgroupOf H
  have : DiscreteTopology Δ := hΔ.1
  have : CompactSpace (H ⧸ Δ) := hΔ.2
  have : LocallyCompactSpace N.G := ChartedSpace.locallyCompactSpace N.Model N.G
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hK : IsClosed (K : Set H) := (M.closed i).preimage continuous_subtype_val
  refine ⟨subgroupOf_discrete Δ K, ?_⟩
  obtain ⟨j, hj⟩ := layer_prefix htop hcongr B i
  let J := {l : Fin d // (l : ℕ) < j}
  let p (x : H) (l : J) := B.orderedChart x l
  have hp : Continuous p := continuous_pi fun l =>
    (continuous_apply l.1).comp ((hchart B).comp continuous_subtype_val)
  have hcos (x y : H) : p x = p y ↔ x * y⁻¹ ∈ K := by
    rw [funext_iff]
    exact (show (∀ l : J, p x l = p y l) ↔
      ∀ l : Fin d, (l : ℕ) < j → B.orderedChart x l = B.orderedChart y l from
        ⟨fun h l hl => h ⟨l, hl⟩, fun h l => h l l.2⟩).trans (hj x y)
  let cast (z : J → ℤ) (l : J) : ℝ := z l
  have hcast : IsClosedEmbedding cast :=
    IsClosedEmbedding.piMap (fun _ : J => Int.isClosedEmbedding_coe_real)
  have hgrid : p '' (Δ : Set H) ⊆ range cast := by
    rintro _ ⟨x, hx, rfl⟩
    have hxΓ : (x : N.G) ∈ (M.lattice : Set N.G) := hx
    rw [← B.integral] at hxΓ
    obtain ⟨z, hz⟩ := hxΓ
    have hcoord : B.orderedChart x = fun l => (z l : ℝ) :=
      (congrArg B.orderedChart hz).symm.trans (B.orderedChart.apply_symm_apply _)
    exact ⟨fun l => z l, funext fun l => (congrFun hcoord l).symm⟩
  have himage : cast '' (cast ⁻¹' (p '' (Δ : Set H))) = p '' (Δ : Set H) :=
    image_preimage_eq_of_subset hgrid
  apply compact_intersectionQuotient_of_discrete_projection Δ K hK p hp hcos
  · exact hcast.isInducing.isDiscrete_range.mono hgrid
  · rw [← himage]
    exact hcast.isClosedMap _ (isClosed_discrete _)

theorem inducedFiltration_conditional
    (htop : exponentialTopologyStatement.{u,v})
    (hchart : orderedChartContinuousStatement.{u,v})
    (hcongr : correctionCongrStatement.{0})
    (hclosed : rationalSubgroupIsClosedStatement.{u,v})
    (hslie : subgroupLogLieSubalgebraStatement.{u,v})
    (hsub : subgroupExponentialHomeomorphStatement.{u,v}) :
    HaarSubgroupFiltrationSpec.inducedFiltrationStatement.{u,v} := by
  intro N k M H hH
  obtain ⟨d, ⟨B⟩⟩ := Basis.adaptedIntegralBasis N k M
  have hclosedH := hclosed M H hH
  obtain ⟨S, hS⟩ := hslie B H hclosedH hH.1
  dsimp only
  refine ⟨by rw [M.layer_zero]; rfl, by rw [M.layer_one]; rfl,
    fun i j hij => Subgroup.comap_mono (M.decreasing hij), ?_, ?_,
    fun i => (M.closed i).preimage continuous_subtype_val,
    layer_connected htop hsub B H S hS, lattice_layer htop hchart hcongr B H hclosedH hH.2⟩
  · intro i hi
    rw [M.trivial i hi]
    exact H.subtype.ker_eq_bot Subtype.coe_injective
  · intro i j
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact Subgroup.commutator_le.mp (M.commutator_le i j) x hx y hy

private theorem lattice_comap
    {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    (f : G' ≃* G) (hf : Continuous f) (hfi : Continuous f.symm)
    (Γ : Subgroup G) (hΓ : IsLattice Γ) : IsLattice (Γ.comap f.toMonoidHom) := by
  let e : G' ≃ₜ G := ⟨f.toEquiv, hf, hfi⟩
  have : DiscreteTopology Γ := hΓ.1
  have : CompactSpace (G ⧸ Γ) := hΓ.2
  let eΓ : Γ.comap f.toMonoidHom ≃ₜ Γ := e.subtype (fun _ => Iff.rfl)
  refine ⟨eΓ.isEmbedding.discreteTopology, ?_⟩
  let q : G' → G' ⧸ Γ.comap f.toMonoidHom := QuotientGroup.mk
  let F : G ⧸ Γ → G' ⧸ Γ.comap f.toMonoidHom := Quotient.lift (q ∘ f.symm) (by
    intro x y h
    have hxy : x⁻¹ * y ∈ Γ := QuotientGroup.eq.mp (Quotient.sound h)
    apply QuotientGroup.eq.mpr
    change f ((f.symm x)⁻¹ * f.symm y) ∈ Γ
    simpa using hxy)
  have hF : Continuous F :=
    (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp hfi)
  have hs : Function.Surjective F := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨QuotientGroup.mk (f x), congrArg q (f.symm_apply_apply x)⟩
  exact hs.compactSpace hF

private theorem layer_lattice_comap
    {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    (f : G' ≃* G) (hf : Continuous f) (hfi : Continuous f.symm)
    (Γ K : Subgroup G) (hΓ : IsLattice (Γ.subgroupOf K)) :
    IsLattice ((Γ.comap f.toMonoidHom).subgroupOf (K.comap f.toMonoidHom)) := by
  let e : G' ≃ₜ G := ⟨f.toEquiv, hf, hfi⟩
  let eK : K.comap f.toMonoidHom ≃ₜ K := e.subtype (fun _ => Iff.rfl)
  let fK : K.comap f.toMonoidHom ≃* K :=
    { eK.toEquiv with map_mul' := fun x y => Subtype.ext (f.map_mul x y) }
  exact lattice_comap fK eK.continuous eK.symm.continuous (Γ.subgroupOf K) hΓ

theorem intrinsicFiltration_conditional
    (htop : exponentialTopologyStatement.{u,v})
    (hchart : orderedChartContinuousStatement.{u,v})
    (hcongr : correctionCongrStatement.{0})
    (hclosed : rationalSubgroupIsClosedStatement.{u,v})
    (hslie : subgroupLogLieSubalgebraStatement.{u,v})
    (hsub : subgroupExponentialHomeomorphStatement.{u,v})
    (hgeom : closedConnectedSubgroupGeometryStatement.{u,v}) :
    HaarSubgroupFiltrationSpec.intrinsicFiltrationStatement.{u,v} := by
  intro N k M H hH
  obtain ⟨d, ⟨B⟩⟩ := Basis.adaptedIntegralBasis N k M
  obtain ⟨S, N_H, f, A, hS, hf, hfi, hA⟩ := hgeom B H (hclosed M H hH) hH.1
  obtain ⟨hzero, hone, hanti, htriv, hcomm, hcl, hconn, hlat⟩ :=
    inducedFiltration_conditional htop hchart hcongr hclosed hslie hsub M H hH
  let L (i : ℕ) := (M.layer i).subgroupOf H
  let Δ := M.lattice.subgroupOf H
  let e : N_H.G ≃ₜ H := ⟨f.toEquiv, hf, hfi⟩
  let M_H : FilteredNilmanifold N_H k :=
    { lattice := Δ.comap f.toMonoidHom
      isLattice := lattice_comap f hf hfi Δ hH.2
      layer := fun i => (L i).comap f.toMonoidHom
      layer_zero := by rw [show L 0 = ⊤ from hzero]; rfl
      layer_one := by rw [show L 1 = ⊤ from hone]; rfl
      decreasing := fun _ _ hij => Subgroup.comap_mono (hanti hij)
      trivial := fun i hi => by
        rw [show L i = ⊥ from htriv i hi]
        exact f.toMonoidHom.ker_eq_bot f.injective
      commutator_le := fun i j => Subgroup.commutator_le.mpr fun x hx y hy => by
        change f ⁅x, y⁆ ∈ L (i + j)
        rw [map_commutatorElement]
        exact Subgroup.commutator_le.mp (hcomm i j) (f x) hx (f y) hy
      closed := fun i => (hcl i).preimage hf
      connected := fun i => e.isConnected_preimage.mpr (hconn i)
      rational := fun i => layer_lattice_comap f hf hfi Δ (L i) (hlat i) }
  exact ⟨S, N_H, f, A, M_H, hS, hf, hfi, hA, rfl, fun _ => rfl⟩

end

end LocalUniformity.HaarSubgroupFiltration

universe v8_closure_0db94fb82e6d56ca_u0 v8_closure_0db94fb82e6d56ca_u1
theorem _root_.«LocalUniformity».«HaarSubgroupFiltration».«inducedFiltration» : _root_.«LocalUniformity».«HaarSubgroupFiltrationSpec».«inducedFiltrationStatement».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1} :=
  @_root_.«LocalUniformity».«HaarSubgroupFiltration».«inducedFiltration_conditional».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1} (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«exponential_topology».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«orderedChart_continuous».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«correctionCongr».{0}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«rationalSubgroup_isClosed».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«subgroup_log_lieSubalgebra».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«subgroupExponentialHomeomorph».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1})
theorem _root_.«LocalUniformity».«HaarSubgroupFiltration».«intrinsicFiltration» : _root_.«LocalUniformity».«HaarSubgroupFiltrationSpec».«intrinsicFiltrationStatement».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1} :=
  @_root_.«LocalUniformity».«HaarSubgroupFiltration».«intrinsicFiltration_conditional».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1} (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«exponential_topology».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«orderedChart_continuous».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«correctionCongr».{0}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«rationalSubgroup_isClosed».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«subgroup_log_lieSubalgebra».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«subgroupExponentialHomeomorph».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1}) (@_root_.«LocalUniformity».«HaarSubgroupGeometry».«closedConnectedSubgroupGeometry».{v8_closure_0db94fb82e6d56ca_u0, v8_closure_0db94fb82e6d56ca_u1})
