import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactTorusQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumFullLattice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumCentralKernel
open Function Set Filter Topology
open scoped ContDiff Manifold

namespace GeoEleven.D02.CompactTorusQuotient

open Specs.GeoEleven
open IntegralRootDatum
open scoped GeoEleven.VectorGroup

private theorem smooth_of_localDiffeomorph
    {A B C X Y W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace Y] [ChartedSpace B Y]
    [TopologicalSpace W] [ChartedSpace C W]
    {q : X → Y} {t : Y → W} (hq : IsLocalDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ q)
    (hsurj : Surjective q) (ht : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, C) ∞ (t ∘ q)) :
    ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, C) ∞ t := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨e, hx, hq⟩ := hq x
  have hy : q x ∈ e.target := hq hx ▸ e.map_source hx
  have he := e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hy)
  apply (ht.contMDiffAt.comp (q x) he).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hy] with y hy
  change t y = t (q (e.symm y))
  exact congrArg t ((hq (e.map_target hy)).trans (e.right_inv hy)).symm

/-- An open map pulls back preconnected sets when points of each fiber can
be joined in a preconnected subset of the preimage. -/
private theorem preconnected_preimage_of_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsOpenMap p) (hsurj : Surjective p) {S : Set Y} (hS : IsPreconnected S)
    (hjoin : ∀ x ∈ p ⁻¹' S, ∀ y, p x = p y →
      ∃ W ⊆ p ⁻¹' S, IsPreconnected W ∧ x ∈ W ∧ y ∈ W) :
    IsPreconnected (p ⁻¹' S) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro a b ha hb hab hd
  have hcover : S ⊆ p '' a ∪ p '' b := by
    intro z hz
    obtain ⟨x, rfl⟩ := hsurj z
    rcases hab hz with h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x, h, rfl⟩
  have hdisj : S ∩ (p '' a ∩ p '' b) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, ⟨x, hxa, rfl⟩, y, hyb, hy⟩
    obtain ⟨W, hW, hconn, hxW, hyW⟩ := hjoin x hz y hy.symm
    have hwdisj : W ∩ (a ∩ b) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun w hw => Set.notMem_empty w (hd ▸ ⟨hW hw.1, hw.2⟩)
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn a b ha hb (hW.trans hab)
        hwdisj with h | h
    · exact Set.notMem_empty y (hd ▸ ⟨hW hyW, h hyW, hyb⟩)
    · exact Set.notMem_empty x (hd ▸ ⟨hz, hxa, h hxW⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp hS _ _ (hp a ha) (hp b hb) hcover hdisj with h | h
  · refine Or.inl fun x hx => (hab hx).resolve_right fun hxb => ?_
    exact Set.notMem_empty (p x) (hdisj ▸ ⟨hx, h hx, x, hxb, rfl⟩)
  · refine Or.inr fun x hx => (hab hx).resolve_left fun hxa => ?_
    exact Set.notMem_empty (p x) (hdisj ▸ ⟨hx, ⟨x, hxa, rfl⟩, h hx⟩)

private theorem maximal_of_quotient
    {Z K G : Type*} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [ConnectedSpace Z] [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [IsTopologicalGroup K] [Group G] [TopologicalSpace G]
    (p : Z × K →* G) (hp : IsOpenMap p) (hsurj : Surjective p)
    (hdisc : IsDiscrete (p.ker : Set (Z × K)))
    (T : Subgroup K) (hT : TorusDefs.IsMaximalTorusValue T)
    (hker : p.ker ≤ T.comap (MonoidHom.snd Z K))
    (htorus : TorusDefs.IsTorusValue ((T.comap (MonoidHom.snd Z K)).map p)) :
    TorusDefs.IsMaximalTorusValue ((T.comap (MonoidHom.snd Z K)).map p) := by
  let S := T.comap (MonoidHom.snd Z K)
  refine ⟨htorus, ?_⟩
  intro U hU hSU
  let H := U.comap p
  have hSH : S ≤ H := fun x hx => hSU ⟨x, hx, rfl⟩
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  have hSrange : Set.range ((MonoidHom.id Z).prodMap T.subtype) = (S : Set (Z × K)) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      exact t.property
    · intro hx
      exact ⟨(x.1, ⟨x.2, hx⟩), rfl⟩
  have hSconn : IsPreconnected (S : Set (Z × K)) := by
    rw [← hSrange]
    exact isPreconnected_range (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hHconn : IsPreconnected (H : Set (Z × K)) := by
    apply preconnected_preimage_of_open hp hsurj hU.2.1.2
    intro x hx y hxy
    have hxyS : x⁻¹ * y ∈ S := hker (by simp [MonoidHom.mem_ker, ← hxy])
    refine ⟨(x * ·) '' (S : Set (Z × K)), ?_,
      hSconn.image _ (continuous_const.mul continuous_id).continuousOn,
      ⟨1, S.one_mem, mul_one _⟩, ⟨x⁻¹ * y, hxyS, by simp⟩⟩
    rintro w ⟨s, hs, rfl⟩
    exact H.mul_mem hx (hSH hs)
  have hcomm (x : Z × K) (hx : x ∈ H) (y : Z × K) (hy : y ∈ H) : Commute x y := by
    let c := fun z : Z × K => x * z * (z * x)⁻¹
    have hc : Continuous c := (continuous_const.mul continuous_id).mul
      (continuous_id.mul continuous_const).inv
    have hmaps : MapsTo c (H : Set (Z × K)) (p.ker : Set (Z × K)) := by
      intro z hz
      have hz' := hU.2.2 ⟨p x, hx⟩ ⟨p z, hz⟩
      have he : p x * p z = p z * p x := congrArg Subtype.val hz'
      simp [c, MonoidHom.mem_ker, he]
    have he := hHconn.constant_of_mapsTo hdisc hc.continuousOn hmaps hy H.one_mem
    exact mul_inv_eq_one.mp (he.trans (by simp [c]))
  let P := H.map (MonoidHom.snd Z K)
  let : IsMulCommutative P := IsMulCommutative.of_comm (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact Subtype.ext (congrArg Prod.snd (hcomm x hx y hy).eq))
  have hPconn : IsPreconnected (P : Set K) := hHconn.image _ continuous_snd.continuousOn
  have hPT : T ≤ P := fun k hk => ⟨(1, k), hSH hk, rfl⟩
  have hclos : TorusDefs.IsTorusValue P.topologicalClosure :=
    ⟨isClosed_closure.isCompact, ⟨⟨1, P.topologicalClosure.one_mem⟩, hPconn.closure⟩,
      isMulCommutative_iff.mp inferInstance⟩
  have hPT' := hT.2 _ hclos (hPT.trans (Subgroup.le_topologicalClosure _))
  have hHS : H ≤ S := fun x hx => by
    change x.2 ∈ T
    rw [← hPT']
    exact Subgroup.le_topologicalClosure P ⟨x, hx, rfl⟩
  exact le_antisymm (by
    intro u hu
    obtain ⟨x, rfl⟩ := hsurj u
    exact ⟨x, hHS hu, rfl⟩) hSU

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem realization_conditional
    (kernel : Specs.GeoEleven.D02.DatumCentralKernel.realizationType.{u}) :
    Specs.GeoEleven.D02.CompactTorusQuotient.realizationType.{u} := by
  intro Λ _ _ D
  obtain ⟨E, K, nE, sE, dE, gK, tK, hK, sK, cK, scK, chK, mK, lK, coK,
    hrad, T, A, j, hT, hA, hExp, hPer, hRoot, chT, mT, lT, hiT, eT, heT,
    htop, f, hf, hfs, hfl, hpre, hcentral, hΓTc, hΓTd, hΓc, hΓd⟩ := kernel D
  let := TangentLie.tangentLieRingValue (E := E) (G := K)
  let := TangentLie.tangentLieAlgebraValue (E := E) (G := K)
  let F : Submodule ℝ E := A.toSubmodule
  let V := Realification Λ
  let := D.finite
  let := D.free
  let := VectorGroup.basisNormValue V
  let := VectorGroup.basisNormedSpaceValue V
  let Z := rootKernel D.roots
  let := VectorGroup.chartedSpaceValue V
  let := VectorGroup.chartedSpaceValue Z
  let : SecondCountableTopology (Multiplicative V) := (GeoEleven.VectorGroup.topology (E := V)).2
  let : ConnectedSpace (Multiplicative V) := inferInstanceAs (ConnectedSpace V)
  let : SecondCountableTopology (Multiplicative Z) := (GeoEleven.VectorGroup.topology (E := Z)).2
  let : ConnectedSpace (Multiplicative Z) := inferInstanceAs (ConnectedSpace Z)
  let L := Multiplicative Z × K
  let lattice : Subgroup (Multiplicative V) := toReal.range.toAddSubgroup.toSubgroup
  let ΓT := lattice.map f
  let ι : Multiplicative Z × T →* L := (MonoidHom.id _).prodMap T.subtype
  let Γ := ΓT.map ι
  let := Γ.normal_of_le_center hcentral
  let G := L ⧸ Γ
  let Q := Multiplicative V ⧸ lattice
  let p : L →* G := QuotientGroup.mk' Γ
  let q : Multiplicative V →* Q := QuotientGroup.mk' lattice
  let : ChartedSpace (Z × E) L := prodChartedSpace Z (Multiplicative Z) E K
  let : IsManifold 𝓘(ℝ, Z × E) ∞ L := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, E)) (Multiplicative Z) K
  let : LieGroup 𝓘(ℝ, Z × E) ∞ L := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, E))
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hlat : IsDiscrete (lattice : Set (Multiplicative V)) := by
    change @IsDiscrete V (inferInstance : TopologicalSpace V) (range (toReal (Λ := Λ)))
    rw [htop]
    exact (IntegralRootDatum.toReal_closedDiscrete_conditional (Λ := Λ)).2.2
  have hlatcent : lattice ≤ Subgroup.center (Multiplicative V) := by
    rw [Subgroup.center_eq_top]
    exact le_top
  obtain ⟨_, tG, sG, B, cG, mG, lG, hp, hpcover, hps, hpl, _, _⟩ :=
    GeoEleven.D02.discreteCentralQuotient (E := Z × E) Γ hcentral hΓd
  obtain ⟨_, tQ, sQ, C, cQ, mQ, lQ, hq, _, hqs, hql, dq, hdq⟩ :=
    GeoEleven.D02.discreteCentralQuotient (E := V) lattice hlatcent hlat
  let := tG
  let := sG
  let := cG
  let := mG
  let := lG
  let := tQ
  let := sQ
  let := cQ
  let := mQ
  let := lQ
  have hGconn : ConnectedSpace G := hps.connectedSpace hp.continuous
  have hQconn : ConnectedSpace Q := hqs.connectedSpace hq.continuous
  let := hQconn
  have hpl' : IsLocalDiffeomorph (𝓘(ℝ, Z).prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞ p := by
    rw [← modelWithCornersSelf_prod]
    exact hpl
  have hΓker : p.ker = Γ := QuotientGroup.ker_mk' Γ
  have hi : Injective ι := by
    intro a b h
    have hZ := congrArg (Prod.fst : L → Multiplicative Z) h
    have hK' := congrArg (Prod.snd : L → K) h
    exact Prod.ext hZ (Subtype.ext hK')
  let g := p.comp (ι.comp f)
  have hgker : g.ker = lattice := by
    ext x
    change ((ι (f x) : L) : G) = 1 ↔ x ∈ lattice
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨y, hy, h⟩
      have hfx : f x ∈ ΓT := hi h ▸ hy
      exact (Set.ext_iff.mp hpre x).1 hfx
    · intro hx
      exact ⟨f x, (Set.ext_iff.mp hpre x).2 hx, rfl⟩
  let t : Q →* G := QuotientGroup.lift lattice g (le_of_eq hgker.symm)
  have htq (x) : t (q x) = g x := rfl
  have htinj : Injective t := by
    apply (MonoidHom.ker_eq_bot_iff _).1
    apply (Subgroup.eq_bot_iff_forall _).2
    intro y hy
    obtain ⟨x, rfl⟩ := hqs y
    apply (QuotientGroup.eq_one_iff x).2
    rw [← hgker]
    exact hy
  have hit : ContMDiff (𝓘(ℝ, Z).prod 𝓘(ℝ, F))
      (𝓘(ℝ, Z).prod 𝓘(ℝ, E)) ∞ ι :=
    contMDiff_fst.prodMk (hiT.1.1.comp contMDiff_snd)
  have hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, B) ∞ g :=
    hpl'.contMDiff.comp (hit.comp hfl.contMDiff)
  have ht : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, B) ∞ t :=
    smooth_of_localDiffeomorph hql hqs hg
  have hQcompact : CompactSpace Q := by
    let b := Module.Free.chooseBasis ℤ Λ
    let P := parallelepiped (b.baseChange ℝ)
    obtain ⟨hpCompact, hpCover⟩ := IntegralRootDatum.compactParallelepiped_conditional b
    have hc : IsCompact (P : Set V) := by
      change @IsCompact V (inferInstance : TopologicalSpace V) P
      rw [htop]
      exact hpCompact
    have hqP : q '' (P : Set (Multiplicative V)) = univ := by
      apply eq_univ_of_forall
      intro y
      obtain ⟨x, rfl⟩ := hqs y
      obtain ⟨l, hl⟩ := hpCover x.toAdd
      refine ⟨x / Multiplicative.ofAdd (toReal l), hl, ?_⟩
      have hl' : Multiplicative.ofAdd (toReal l) ∈ lattice := ⟨l, rfl⟩
      have hqone : q (Multiplicative.ofAdd (toReal l)) = 1 :=
        (QuotientGroup.eq_one_iff _).2 hl'
      rw [map_div, hqone, div_one]
    exact ⟨hqP ▸ hc.image hq.continuous⟩
  let := hQcompact
  have hidiff (w : Multiplicative Z × T) : Injective
      (mfderiv (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) (𝓘(ℝ, Z).prod 𝓘(ℝ, E)) ι w) := by
    change Injective (mfderiv _ _ (Prod.map id (T.subtype : T → K)) w)
    rw [mfderiv_prodMap mdifferentiableAt_id (hiT.1.1.mdifferentiableAt (by simp)), mfderiv_id]
    exact Function.Injective.prodMap (fun _ _ h => h) (hiT.1.2 w.2)
  have htimm : ∀ y, Injective (mfderiv 𝓘(ℝ, C) 𝓘(ℝ, B) t y) := by
    intro y
    obtain ⟨x, rfl⟩ := hqs y
    have hgi : Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) g x) := by
      change Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) (p ∘ (ι ∘ f)) x)
      rw [mfderiv_comp x (hpl'.contMDiff.mdifferentiableAt (by simp))
        ((hit.comp hfl.contMDiff).mdifferentiableAt (by simp)),
        mfderiv_comp x (hit.mdifferentiableAt (by simp)) (hfl.contMDiff.mdifferentiableAt (by simp))]
      exact ((hpl'.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
        (hidiff (f x))).comp (hfl.mfderivToContinuousLinearEquiv (by simp) x).injective
    change Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) (t ∘ q) x) at hgi
    rw [mfderiv_comp x (ht.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))] at hgi
    change Injective
      ((mfderiv 𝓘(ℝ, C) 𝓘(ℝ, B) t (q x)) ∘ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, C) q x)) at hgi
    exact hgi.of_comp_right (hql.mfderivToContinuousLinearEquiv (by simp) x).surjective
  have hrange : t.range = ι.range.map p := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hqs z
      exact ⟨ι (f x), ⟨f x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := hfs w
      exact ⟨q x, rfl⟩
  have hiRange : ι.range = T.comap (MonoidHom.snd (Multiplicative Z) K) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      exact t.property
    · intro hx
      exact ⟨(x.1, ⟨x.2, hx⟩), rfl⟩
  have htorus : TorusDefs.IsTorusValue t.range := by
    refine ⟨isCompact_range ht.continuous, isConnected_range ht.continuous, ?_⟩
    rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩
    exact Subtype.ext (by change t x * t y = t y * t x; rw [← map_mul, ← map_mul, mul_comm x y])
  have hmax : TorusDefs.IsMaximalTorusValue t.range := by
    rw [hrange, hiRange] at htorus ⊢
    apply maximal_of_quotient p hpl.isOpenMap hps (by simpa only [hΓker] using hΓd) T hT _ htorus
    rw [hΓker, ← hiRange]
    exact fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩
  let d := (VectorGroup.tangentCoordinatesValue (1 : Multiplicative V)).toLinearEquiv.symm.trans
    dq.toLinearEquiv
  have hexp (v : V) : Exponential.expValue (d v) = q (Multiplicative.ofAdd v) := by
    rw [show d v = LieGroups.groupHomDifferentialValue q
      ((VectorGroup.tangentCoordinatesValue (1 : Multiplicative V)).symm v) from hdq _]
    rw [← GeoEleven.Exponential.map_exp q hq]
    exact congrArg q (GeoEleven.VectorGroup.exp_eq
      ((VectorGroup.tangentCoordinatesValue (1 : Multiplicative V)).symm v))
  exact ⟨E, K, nE, sE, dE, gK, tK, hK, sK, cK, scK, chK, mK, lK, coK,
    hrad, T, A, j, hT, hA, hExp, hPer, hRoot, chT, mT, lT, hiT, eT, heT,
    htop, f, hf, hfs, hfl, hcentral, hpre, hΓTc, hΓTd, hΓc, hΓd,
    tG, sG, hGconn, tQ, sQ, hQconn, hQcompact, B, C, cG, cQ, mG, lG, mQ, lQ,
    hpcover, hpl', hql, t, htq, ⟨⟨ht, htimm⟩, (ht.continuous.isClosedEmbedding htinj).isEmbedding⟩,
    hrange, hmax, d, fun v => hdq _, hexp,
    fun v => by rw [hexp]; exact QuotientGroup.eq_one_iff (Multiplicative.ofAdd v)⟩

end GeoEleven.D02.CompactTorusQuotient

universe v8_closure_c718be218745a3d7_u0
theorem _root_.«GeoEleven».«D02».«CompactTorusQuotient».«realization» : _root_.«Specs».«GeoEleven».«D02».«CompactTorusQuotient».«realizationType».{v8_closure_c718be218745a3d7_u0} :=
  @_root_.«GeoEleven».«D02».«CompactTorusQuotient».«realization_conditional».{v8_closure_c718be218745a3d7_u0} (@_root_.«GeoEleven».«D02».«DatumCentralKernel».«realization».{v8_closure_c718be218745a3d7_u0})
