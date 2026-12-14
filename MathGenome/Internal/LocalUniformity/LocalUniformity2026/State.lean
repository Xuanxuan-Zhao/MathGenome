import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.State
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarBox
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ShiftedTest
import Batteries.Tactic.OpenPrivate

open MeasureTheory

namespace LocalUniformity.State

open StateSpec
open scoped Manifold commutatorElement
open Filter

universe u v
noncomputable section
set_option linter.checkUnivs false
set_option linter.style.haveILetI false

abbrev translatedGrids := StateSpec.TranslatedGrids
def gridSubstitution := StateSpec.gridSubstitution
def gridWindow := StateSpec.gridWindow
abbrev subgroupModel := @StateSpec.SubgroupModel
def isQuotientPolynomial := @StateSpec.IsQuotientPolynomial
abbrev family := @StateSpec.Family
def fibrePoint := @StateSpec.fibrePoint
def fibreProbability := @StateSpec.FibreProbability
def fibreIntegral := @StateSpec.fibreIntegral
def fibreAverage := @StateSpec.fibreAverage
def quotientAverage := @StateSpec.quotientAverage
def averagedAtom := @StateSpec.averagedAtom

theorem fibreRepresentative : fibreRepresentativeStatement.{v} := by
  intro H _ Λ K x z
  unfold StateSpec.fibrePoint
  apply QuotientGroup.eq.mpr
  have hz : (QuotientGroup.mk (QuotientGroup.mk (s := Λ.subgroupOf K) z).out :
      K ⧸ Λ.subgroupOf K) = QuotientGroup.mk z := Quotient.out_eq _
  have hh := QuotientGroup.eq.mp hz
  change ((↑((QuotientGroup.mk (s := Λ.subgroupOf K) z).out) : H)⁻¹ * ↑z) ∈ Λ at hh
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hh

theorem fibreContinuous : fibreContinuousStatement.{v} := by
  intro H _ _ _ Λ K x
  apply (QuotientGroup.isQuotientMap_mk (Λ.subgroupOf K)).continuous_iff.mpr
  have he : StateSpec.fibrePoint Λ K x ∘ QuotientGroup.mk =
      fun z : K => (QuotientGroup.mk (x * (z : H)) : H ⧸ Λ) :=
    funext (fibreRepresentative Λ K x)
  rw [he]
  exact QuotientGroup.continuous_mk.comp ((continuous_const_mul x).comp continuous_subtype_val)

theorem fibreProbability_exists : fibreProbabilityStatement.{u,v} := by
  intro H k Y K hK
  obtain ⟨S, d, A, e, E, _, _, _, _, h⟩ := HaarBox.rationalSubgroupHaarBox Y K hK
  letI : MeasurableSpace K := borel K
  letI : MeasurableSpace (K ⧸ Y.lattice.subgroupOf K) := borel _
  exact ⟨HaarBoxSpec.quotientProbability (Y.lattice.subgroupOf K)
    (HaarBoxSpec.logLebesgue e) (HaarBoxSpec.unitRegion E), h.2.2.2.2.2⟩

/-- A finite-index subgroup of a cocompact subgroup is cocompact. -/
private theorem compactSpace_of_finite_relIndex {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (L U : Subgroup G) [CompactSpace (G ⧸ U)]
    (hfin : L.relIndex U ≠ 0) : CompactSpace (G ⧸ L) := by
  classical
  let f := (QuotientGroup.mk : G → G ⧸ U)
  choose C hc hm using fun x : G => exists_compact_mem_nhds x
  have hcover : Set.univ ⊆ ⋃ x : G, f '' interior (C x) := by
    intro q _
    refine Set.mem_iUnion.mpr ⟨q.out, q.out, mem_interior_iff_mem_nhds.mpr (hm _), ?_⟩
    exact Quotient.out_eq _
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => f '' interior (C x))
    (fun x => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcover
  letI : Finite (U ⧸ L.subgroupOf U) := Subgroup.index_ne_zero_iff_finite.mp hfin
  letI : Fintype (U ⧸ L.subgroupOf U) := Fintype.ofFinite _
  let g := fun (j : U ⧸ L.subgroupOf U) (x : G) =>
    (QuotientGroup.mk (x * (j.out : G)) : G ⧸ L)
  let S : Set (G ⧸ L) := ⋃ x ∈ s, ⋃ j, g j '' C x
  have hS : IsCompact S := by
    apply s.finite_toSet.isCompact_biUnion
    intro x hx
    apply isCompact_iUnion
    intro j
    exact (hc x).image (QuotientGroup.continuous_mk.comp (continuous_mul_const _))
  have he : S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, hx, z, hz, hzx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (f q.out)))
    let u : U := ⟨z⁻¹ * q.out, QuotientGroup.eq.mp hzx⟩
    let j : U ⧸ L.subgroupOf U := QuotientGroup.mk u
    have hj : (QuotientGroup.mk j.out : U ⧸ L.subgroupOf U) = QuotientGroup.mk u := Quotient.out_eq _
    have hu : j.out⁻¹ * u ∈ L.subgroupOf U := QuotientGroup.eq.mp hj
    refine Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion.mpr ⟨j, z, interior_subset hz, ?_⟩⟩
    unfold g
    rw [← Quotient.out_eq q]
    apply QuotientGroup.eq.mpr
    change (j.out : G)⁻¹ * (u : G) ∈ L at hu
    simpa [u, mul_assoc] using hu
  exact ⟨he ▸ hS⟩

private theorem lattice_of_finite_relIndex {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (L U : Subgroup G)
    (hLU : L ≤ U) (hU : IsLattice U) (hfin : L.relIndex U ≠ 0) : IsLattice L := by
  letI := hU.1
  letI := hU.2
  refine ⟨?_, compactSpace_of_finite_relIndex L U hfin⟩
  exact (Topology.IsEmbedding.inclusion hLU).discreteTopology

/-- Obtain the same filtration with the pullback of the chosen sublattice. -/
theorem intersectionLatticeModel {G H : NilpotentLieGroup.{u,v}} {k : ℕ}
    (X : FilteredNilmanifold G k) (Y : FilteredNilmanifold H k)
    (j : H.G →* G.G) (hj : Y.lattice = X.lattice.comap j)
    (Γstar : Subgroup G.G) (hle : Γstar ≤ X.lattice) (hΓ : IsLattice Γstar) :
    ∃ Z : FilteredNilmanifold H k,
      Z.toFilteredLieGroup = Y.toFilteredLieGroup ∧ Z.lattice = Γstar.comap j := by
  have hfin := (ShiftedTest.latticeIndex (⊤ : Subgroup G.G) Γstar X.lattice hle hΓ X.isLattice).1
  let Λ := Γstar.comap j
  have hΛ : Λ ≤ Y.lattice := by rw [hj]; exact Subgroup.comap_mono hle
  have hi : Λ.relIndex Y.lattice ≠ 0 := by
    rw [hj]
    exact Subgroup.relIndex_comap_ne_zero j hfin
  letI : LocallyCompactSpace H.G := ChartedSpace.locallyCompactSpace H.Model H.G
  have hlat := lattice_of_finite_relIndex Λ Y.lattice hΛ Y.isLattice hi
  let Z : FilteredNilmanifold H k :=
    { Y with
      lattice := Λ
      isLattice := hlat
      rational := fun i => by
        letI : LocallyCompactSpace (Y.layer i) := (Y.closed i).locallyCompactSpace
        exact lattice_of_finite_relIndex _ _ (Subgroup.comap_mono hΛ) (Y.rational i)
          (Subgroup.relIndex_comap_ne_zero (Y.layer i).subtype hi) }
  exact ⟨Z, rfl, rfl⟩

theorem intersectionFibreProbability {G H : NilpotentLieGroup.{u,v}} {k : ℕ}
    (X : FilteredNilmanifold G k) (Y : FilteredNilmanifold H k)
    (j : H.G →* G.G) (hj : Y.lattice = X.lattice.comap j)
    (K : Subgroup H.G) (hK : IsRationalSubgroup Y.lattice K)
    (Γstar : Subgroup G.G) (hle : Γstar ≤ X.lattice) (hΓ : IsLattice Γstar) :
    let Λ := Γstar.comap j
    ∃ ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _), StateSpec.FibreProbability Λ K ν := by
  intro Λ
  have hf := (ShiftedTest.latticeIndex (⊤ : Subgroup G.G) Γstar X.lattice hle hΓ X.isLattice).1
  have hi : Λ.relIndex Y.lattice ≠ 0 := by
    rw [hj]
    exact Subgroup.relIndex_comap_ne_zero j hf
  have hΛ : Λ ≤ Y.lattice := by rw [hj]; exact Subgroup.comap_mono hle
  obtain ⟨S, d, A, e, _⟩ := HaarBox.rationalSubgroupHaarBox Y K hK
  letI : LocallyCompactSpace K := e.locallyCompactSpace_iff.mp inferInstance
  have hK' : IsRationalSubgroup Λ K := ⟨hK.1,
    lattice_of_finite_relIndex _ _ (Subgroup.comap_mono hΛ) hK.2
      (Subgroup.relIndex_comap_ne_zero K.subtype hi)⟩
  obtain ⟨Z, -, hZ⟩ := intersectionLatticeModel X Y j hj Γstar hle hΓ
  have hh := fibreProbability_exists Z K (hZ.symm ▸ hK')
  rw [hZ] at hh
  exact hh

private theorem integral_right_mul_subgroup {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (Λ K : Subgroup H)
    (ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _))
    (hν : StateSpec.FibreProbability Λ K ν) (A : H ⧸ Λ → ℂ) (hA : Continuous A)
    (x : H) (j : K) :
    StateSpec.fibreIntegral Λ K ν A (x * j) = StateSpec.fibreIntegral Λ K ν A x := by
  letI : MeasurableSpace (K ⧸ Λ.subgroupOf K) := borel _
  letI : BorelSpace (K ⧸ Λ.subgroupOf K) := ⟨rfl⟩
  let f := fun z => A (StateSpec.fibrePoint Λ K x z)
  have hf : AEStronglyMeasurable f ν := (hA.comp (fibreContinuous Λ K x)).stronglyMeasurable.aestronglyMeasurable
  have he (z : K ⧸ Λ.subgroupOf K) :
      A (StateSpec.fibrePoint Λ K (x * j) z) = f (j • z) := by
    induction z using QuotientGroup.induction_on with
    | H z =>
      change A (StateSpec.fibrePoint Λ K (x * j) (QuotientGroup.mk z)) =
        A (StateSpec.fibrePoint Λ K x (QuotientGroup.mk (j * z)))
      rw [fibreRepresentative, fibreRepresentative, Subgroup.coe_mul, mul_assoc]
  unfold StateSpec.fibreIntegral
  simp only [he]
  have hmap := integral_map (μ := ν) (f := f)
    ((continuous_const_smul j).measurable.aemeasurable)
    (by rwa [hν.1.2 j])
  rw [hν.1.2 j] at hmap
  exact hmap.symm

private theorem integral_right_mul_lattice {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (Λ K : Subgroup H) [K.Normal]
    (ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _))
    (hν : StateSpec.FibreProbability Λ K ν) (A : H ⧸ Λ → ℂ) (hA : Continuous A)
    (x : H) (j : Λ) :
    StateSpec.fibreIntegral Λ K ν A (x * j) = StateSpec.fibreIntegral Λ K ν A x := by
  letI : MeasurableSpace (K ⧸ Λ.subgroupOf K) := borel _
  letI : BorelSpace (K ⧸ Λ.subgroupOf K) := ⟨rfl⟩
  have hj : (j : H) ∈ Subgroup.normalizer K := by
    rw [Subgroup.normalizer_eq_top]
    trivial
  obtain ⟨g, hg, hmk, hpres⟩ :=
    HaarBox.subgroup_conjugation_preserves_probability Λ K j hj ν hν.1 hν.2
  let f := fun z => A (StateSpec.fibrePoint Λ K x z)
  have hf : AEStronglyMeasurable f ν := (hA.comp (fibreContinuous Λ K x)).stronglyMeasurable.aestronglyMeasurable
  have he (z : K ⧸ Λ.subgroupOf K) :
      A (StateSpec.fibrePoint Λ K (x * j) z) = f (g z) := by
    induction z using QuotientGroup.induction_on with
    | H z =>
      have hz : (j : H) * z * (j : H)⁻¹ ∈ K := ‹K.Normal›.conj_mem z z.property j
      rw [fibreRepresentative]
      change A _ = A (StateSpec.fibrePoint Λ K x (g (QuotientGroup.mk z)))
      rw [hmk z hz, fibreRepresentative]
      apply congrArg A
      have hm : x * ((j : H) * z * (j : H)⁻¹) * j = x * j * z := by group
      rw [← hm, QuotientGroup.mk_mul_of_mem _ j.property]
  unfold StateSpec.fibreIntegral
  simp only [he]
  have hm := integral_map (μ := ν) (f := f) hpres.measurable.aemeasurable
    (by rwa [hpres.map_eq])
  rw [hpres.map_eq] at hm
  exact hm.symm

theorem quotientRepresentative : quotientRepresentativeStatement.{v} := by
  intro H _ _ _ Λ K _ ν hν A hA x
  constructor
  · let y := (QuotientGroup.mk (s := Λ) x).out
    have hy : (QuotientGroup.mk y : H ⧸ Λ) = QuotientGroup.mk x := Quotient.out_eq _
    let j : Λ := ⟨x⁻¹ * y, QuotientGroup.eq.mp hy.symm⟩
    have hj : y = x * (j : H) := by simp [j]
    change StateSpec.fibreIntegral Λ K ν A y = _
    rw [hj, integral_right_mul_lattice Λ K ν hν A hA]
  · let π := QuotientGroup.mk' K
    let q : (H ⧸ K) ⧸ Λ.map π := QuotientGroup.mk (π x)
    let y := q.out.out
    have hy : π y = q.out := Quotient.out_eq _
    have hq : (QuotientGroup.mk q.out : (H ⧸ K) ⧸ Λ.map π) = q := Quotient.out_eq _
    have hmem : π x⁻¹ * π y ∈ Λ.map π := by
      rw [hy]
      exact QuotientGroup.eq.mp hq.symm
    obtain ⟨j, hj, hje⟩ := hmem
    have hker : (x * j)⁻¹ * y ∈ K := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π ((x * j)⁻¹ * y) = 1
      simp only [map_mul, map_inv, hje, mul_inv_cancel_left, inv_mul_cancel]
    let w : K := ⟨_, hker⟩
    have hw : y = (x * j) * (w : H) := by
      change y = (x * j) * ((x * j)⁻¹ * y)
      rw [mul_inv_cancel_left]
    change StateSpec.fibreIntegral Λ K ν A y = _
    rw [hw, integral_right_mul_subgroup Λ K ν hν A hA]
    exact integral_right_mul_lattice Λ K ν hν A hA x ⟨j, hj⟩

theorem commonLattices : commonLatticesStatement.{u,v} := by
  intro s k
  obtain ⟨C, hC⟩ := NormalSublattice.cover.{u,v} s k
  refine ⟨C, ?_⟩
  intro G d M X B hs hM hB b hb
  have he (i j : Fin d) : RationalEntryHeightAtMost (B.basis.repr (B.basis i) j) M := by
    classical
    by_cases hij : i = j
    · subst j
      refine ⟨1, by simp, ?_⟩
      simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)
    · refine ⟨0, by simp [Ne.symm hij], ?_⟩
      simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)
  obtain ⟨Ys, Yp, Bs, Bp, hYs, hYp, hsΓ, hΓp, hn, hfin, hgrid, hBs, hBp, _, _,
    hrBs, hrBp, hindex, hperiod, hcommon, _⟩ := hC G d M X B B.basis hs hM hB he b hb
  refine ⟨Ys, Yp, Bs, Bp, k.factorial * (Ys.lattice.subgroupOf Yp.lattice).index,
    hYs, hYp, hsΓ, hΓp, hn, hfin, hindex, ?_, hperiod, hBs, hBp, hrBs, hrBp, ?_⟩
  · letI := hfin
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  intro γ hγ
  have hcoeff (m : ℤ) :
      ChartSpec.logCoords B.basis (FilteredLieGroup.AdaptedPolynomial.eval γ (m : ℝ)) ∈
        GridsSpec.DenominatorGrid d b := by
    intro i
    choose z hz using fun j => hγ j i
    refine ⟨∑ j : Fin (k + 1), m ^ (j : ℕ) * z j, ?_⟩
    unfold ChartSpec.logCoords FilteredLieGroup.AdaptedPolynomial.eval
    rw [(Bch.diffeomorphism G).1 _]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hz,
      Int.cast_sum, Int.cast_mul, Int.cast_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    field_simp
  have hm (m : ℤ) : FilteredLieGroup.AdaptedPolynomial.eval γ (m : ℝ) ∈ Yp.lattice := by
    have h := (hgrid _ (hcoeff m)).1
    change G.exp (B.basis.equivFun.symm (B.basis.equivFun (G.log _))) ∈ Yp.lattice at h
    rw [LinearEquiv.symm_apply_apply] at h
    rw [show G.exp (G.log (FilteredLieGroup.AdaptedPolynomial.eval γ (m : ℝ))) =
      FilteredLieGroup.AdaptedPolynomial.eval γ (m : ℝ) from (Bch.diffeomorphism G).2.1 _] at h
    exact h
  exact ⟨hm, hcommon _ ⟨⟨γ, rfl⟩, by simpa only [one_mul] using hm⟩⟩

theorem quotientPolynomial : quotientPolynomialStatement.{u,v} := by
  intro H R k Y Z K hK f L J he hL hJ hJL β
  constructor
  · rintro ⟨p, hp⟩
    let q : Z.AdaptedPolynomial :=
      ⟨fun i => L (p.coefficient i), fun i => hL i _ (p.mem_layer i)⟩
    refine ⟨q, funext fun t => f.injective ?_⟩
    rw [MulEquiv.apply_symm_apply, ← hp t]
    unfold FilteredLieGroup.AdaptedPolynomial.eval
    change f (R.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • L (p.coefficient i))) =
      QuotientGroup.mk' K (H.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • p.coefficient i))
    simpa only [map_sum, map_smul] using
      he (∑ i : Fin (k + 1), t ^ (i : ℕ) • p.coefficient i)
  · rintro ⟨q, hq⟩
    let p : Y.AdaptedPolynomial :=
      ⟨fun i => J (q.coefficient i), fun i => hJ i _ (q.mem_layer i)⟩
    refine ⟨p, fun t => ?_⟩
    rw [← f.apply_symm_apply (β t), ← congrFun hq t]
    unfold FilteredLieGroup.AdaptedPolynomial.eval
    change QuotientGroup.mk' K (H.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • J (q.coefficient i))) =
      f (R.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • q.coefficient i))
    simpa only [map_sum, map_smul, (show ∀ x, L (J x) = x from hJL)] using
      (he (∑ i : Fin (k + 1), t ^ (i : ℕ) • J (q.coefficient i))).symm

theorem initial : initialStatement.{u,v} := by
  intro G k d X T B F a Q hQ c g hc hg
  have hlayer (i : ℕ) : B.subgroupHeightAtMost (X.layer i) Q := by
    classical
    obtain ⟨j, -, hj⟩ := B.adapted_tail i
    let S : Set (Fin d) := {l | j ≤ l.val}
    let v : S → G.Algebra := fun l => B.basis l.val
    have hv : LinearIndependent ℝ v :=
      B.basis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hr : Set.range v = B.basis '' S := by
      ext x
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨l.val, l.property, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨⟨l, hl⟩, rfl⟩
    let Y := (Module.Basis.span hv).reindex (Fintype.equivFin S)
    refine ⟨⟨X.connected i, X.rational i⟩, Submodule.span ℝ (Set.range v), _, Y, ?_, ?_⟩
    · rw [hr]
      exact hj.symm
    · intro a l
      let b := ((Fintype.equivFin S).symm a).val
      have hY : (Y a : G.Algebra) = B.basis b := by
        simp [Y, b, v]
      rw [hY]
      have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      by_cases h : b = l
      · subst l
        exact ⟨1, by simp, by simpa [rationalHeight] using hQ'⟩
      · exact ⟨0, by simp [Ne.symm h], by simpa [rationalHeight] using hQ'⟩
  have htop : B.subgroupHeightAtMost ⊤ Q := by
    rw [← X.layer_zero]
    exact hlayer 0
  have hrange : (MonoidHom.id G.G).range = ⊤ :=
    MonoidHom.range_eq_top.mpr Function.surjective_id
  let model : SubgroupModel X B Q :=
    { H := G
      Y := X
      incl := MonoidHom.id G.G
      embedding := Topology.IsEmbedding.id
      lattice_eq := rfl
      layer_le := fun i => by simp
      height := hrange.symm ▸ htop
      layer_height := fun i => by simpa only [Subgroup.map_id] using hlayer i }
  have hzero : G.exp 0 = 1 := (ExpDerivative.exponential G).1.1
  have hlog : G.log 1 = 0 := by exact hzero ▸ (Bch.diffeomorphism G).1 0
  let e : X.AdaptedPolynomial :=
    ⟨fun _ => 0, fun i => by
      change G.exp 0 ∈ X.layer i
      rw [hzero]
      exact (X.layer i).one_mem⟩
  have he (t : ℝ) : FilteredLieGroup.AdaptedPolynomial.eval e t = 1 := by
    simpa [FilteredLieGroup.AdaptedPolynomial.eval, e] using hzero
  let A : StateSpec.Family T B F a Q :=
    { model := model
      K := ⊤
      normal := inferInstance
      rationalK := by
        simpa [model] using htop.1
      heightK := by simpa [model] using htop
      c := c
      scalarBound := hc
      E := fun _ => e
      γ := fun _ => e
      h := g
      β := fun _ => 1
      adaptedβ := ⟨e, fun t => by rw [he, map_one]⟩
      projects := fun p m => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_top _)
      smooth := fun p => ⟨⟨e, rfl⟩, div_pos T.positiveV T.positiveP, fun _ => 0,
        fun i => by
          change ‖B.basis.equivFun 0‖ ≤ (Q : ℝ)
          simp, fun t => by simp [he, hlog]⟩
      denominator := 1
      denominator_pos := Nat.one_pos
      denominator_bound := hQ
      rationalγ := fun p j i => ⟨0, by simp [e]⟩
      represents := fun p m hm => by simpa [he, model, AtomSpec.nilsequence] using hg p m hm }
  exact ⟨A, hrange, rfl, fun i => Subgroup.map_id (X.layer i), fun _ => he, fun _ => he⟩

open private quotientDistance_le quotientDistance_approx
  chainDistance_nonneg chainDistance_le_stepCost budget_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem continuous_of_quotientDistance_bound
    {G : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis X d) (A : X.Quotient → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ x y, ‖A x - A y‖ ≤ C * B.quotientDistance x y) : Continuous A := by
  obtain ⟨⟨m, hm, hd⟩, _⟩ := ChainMetric.quotientMetric G k d X B
  change @Continuous _ _ (inferInstance : TopologicalSpace X.Quotient) _ A
  rw [← hm]
  letI := m
  have hLip : LipschitzWith ⟨C, hC⟩ A := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, hd]
    exact hA x y
  exact hLip.continuous

/-- A group estimate for a lattice-periodic function descends to the metric on cosets. -/
private theorem quotient_of_group_bound
    {H : NilpotentLieGroup.{u,v}} {l e : ℕ} {Y : FilteredNilmanifold H l}
    (E : AdaptedIntegralBasis Y e) (A : Y.Quotient → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x y : H.G, ‖A (QuotientGroup.mk x) - A (QuotientGroup.mk y)‖ ≤
      C * E.chainDistance x y) :
    ∀ x y, ‖A x - A y‖ ≤ C * E.quotientDistance x y := by
  intro x y
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
      by_cases hzero : C = 0
      · simpa [hzero] using h x y
      have hp := lt_of_le_of_ne hC (Ne.symm hzero)
      by_contra! hc
      obtain ⟨z, hz⟩ := quotientDistance_approx E x y _ ((lt_div_iff₀ hp).mpr (by simpa [mul_comm] using hc))
      have hxy := h x (y * z)
      rw [QuotientGroup.mk_mul_of_mem _ z.property] at hxy
      exact (not_lt_of_ge hxy) (by
        have hlt := mul_lt_mul_of_pos_left hz hp
        rwa [mul_div_cancel₀ _ hzero] at hlt)

theorem averagedLipschitz : averagedLipschitzStatement.{u,v} := by
  intro s t k l
  obtain ⟨C, hC⟩ := ChainMetric.translationComparison.{u,v} s k
  obtain ⟨D, hD⟩ := ChainMetric.lieMapComparison.{u,v} t s l k
  refine ⟨C, D, ?_⟩
  intro G H d e M X Y B E hs ht hM hB hE Γstar Γplus hstar hplus hn
    j J hJ hlog hlat K hK ν hν a ha F L hL hF hFL y
  dsimp only
  let A := ShiftedTestSpec.shiftedTest Y.lattice X.lattice j F a y
  have hA : ∀ z, ‖A z‖ ≤ 1 :=
    ShiftedTest.sup Y.lattice X.lattice j F a y 1 hF
  obtain ⟨C', D', hCD⟩ := ShiftedTest.lipschitz.{u,v} s t k l
  have hcA : Continuous A := continuous_of_quotientDistance_bound E A _
    (mul_nonneg hL (mul_nonneg (budget_nonneg ..) (budget_nonneg ..)))
    (hCD G H d e M X Y B E hs ht hM hB hE Γstar Γplus hstar hplus hn
      j J hJ hlog hlat a ha F L hL hFL y)
  letI : MeasurableSpace (K ⧸ Y.lattice.subgroupOf K) := borel _
  letI : BorelSpace (K ⧸ Y.lattice.subgroupOf K) := ⟨rfl⟩
  letI : IsProbabilityMeasure ν := hν.1.1
  have hI (x : H.G) : Integrable (fun z => A (StateSpec.fibrePoint Y.lattice K x z)) ν := by
    apply Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
    · exact (hcA.comp (fibreContinuous Y.lattice K x)).stronglyMeasurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => hA _
  constructor
  · intro x
    unfold StateSpec.fibreAverage StateSpec.fibreIntegral
    simpa using (norm_integral_le_of_norm_le_const (μ := ν)
      (Filter.Eventually.of_forall fun z => hA (StateSpec.fibrePoint Y.lattice K x.out z)))
  apply quotient_of_group_bound E _ _
    (mul_nonneg hL (mul_nonneg (budget_nonneg ..) (budget_nonneg ..)))
  intro x z
  rw [(quotientRepresentative Y.lattice K ν hν A hcA x).1,
    (quotientRepresentative Y.lattice K ν hν A hcA z).1]
  unfold StateSpec.fibreIntegral
  rw [← integral_sub (hI x) (hI z)]
  have hleft := (hC G d M X B hs hM hB a ha).1
  have hincl := (hD H G e d M Y X E B ht hs hM hE hB j J hJ hlog
    (fun x hx => hstar (hlat hx))).1
  have hright := (ChainMetric.groupMetric G k d X B).1
  suffices hbound : ∀ w : K ⧸ Y.lattice.subgroupOf K,
      ‖A (StateSpec.fibrePoint Y.lattice K x w) -
         A (StateSpec.fibrePoint Y.lattice K z w)‖ ≤
        L * (ChainMetricSpec.budget d M C * ChainMetricSpec.budget (e + d) M D) *
          E.chainDistance x z by
    simpa using (norm_integral_le_of_norm_le_const (μ := ν)
      (Filter.Eventually.of_forall hbound))
  intro w
  induction w using QuotientGroup.induction_on with
  | H w =>
    rw [fibreRepresentative, fibreRepresentative]
    unfold A
    rw [ShiftedTest.representative Y.lattice Γstar X.lattice Γplus hstar hplus hn j hlat,
      ShiftedTest.representative Y.lattice Γstar X.lattice Γplus hstar hplus hn j hlat]
    simp only [map_mul, mul_assoc]
    calc
      _ ≤ L * B.quotientDistance (QuotientGroup.mk (a * (j x * (j w * y))))
          (QuotientGroup.mk (a * (j z * (j w * y)))) := hFL _ _
      _ ≤ L * B.chainDistance (a * (j x * (j w * y))) (a * (j z * (j w * y))) :=
        mul_le_mul_of_nonneg_left (quotientDistance_le B _ _) hL
      _ = L * B.chainDistance (a * j x) (a * j z) := by
        simp only [← mul_assoc a (j x), ← mul_assoc a (j z), hright]
      _ ≤ L * (ChainMetricSpec.budget d M C * B.chainDistance (j x) (j z)) :=
        mul_le_mul_of_nonneg_left (hleft (j x) (j z)).1 hL
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hincl x z) (mul_nonneg hL (budget_nonneg ..))


open private budget_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

theorem quotientLipschitz : quotientLipschitzStatement.{u,v} := by
  intro s t k l
  obtain ⟨C, hC⟩ := ChainMetric.singleStep.{u,v} s k
  obtain ⟨b, D, hD⟩ := ChainMetric.endpoint.{u,v} t l
  refine ⟨C, D, b, ?_⟩
  intro H R e r M Y Z E B hs ht hM hE hB π J σ hJ hσ hlog _ P P₀ L hL hP hPL hP₀
  let T := ChainMetricSpec.budget e M C
  let U := ChainMetricSpec.budget r M D * (2 : ℝ)^b
  let W := 1 + (M : ℝ) * U
  have hT : 0 ≤ T := budget_nonneg ..
  have hU : 0 < U := mul_pos (lt_of_lt_of_le zero_lt_one (budget_one_le r M D hM)) (by positivity)
  have hMU : 0 ≤ (M : ℝ) * U := mul_nonneg (Nat.cast_nonneg _) hU.le
  have hW : 1 ≤ W := le_add_of_nonneg_right hMU
  have hconst : 0 ≤ (2 + L * T) * W :=
    mul_nonneg (add_nonneg (by norm_num) (mul_nonneg hL hT)) (zero_le_one.trans hW)
  rw [mul_assoc (M : ℝ)]
  change ∀ x z, ‖P₀ x - P₀ z‖ ≤ (2 + L * T) * W * B.quotientDistance x z
  apply quotient_of_group_bound B P₀ _ hconst
  intro x z
  have hrightR := (ChainMetric.groupMetric R l r Z B).1
  have hrightH := (ChainMetric.groupMetric H k e Y E).1
  have hsup (x : R.G) : ‖P₀ (QuotientGroup.mk x)‖ ≤ 1 := by
    rw [← hσ x, hP₀]
    exact hP _
  have htr : ‖P₀ (QuotientGroup.mk x) - P₀ (QuotientGroup.mk z)‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by linarith [hsup x, hsup z])
  by_cases hsmall : B.chainDistance x z < 1 / W
  · let g := z * x⁻¹
    have hg : B.chainDistance 1 g = B.chainDistance x z := by
      simpa [g, mul_assoc] using hrightR 1 g x |>.symm
    have hd1 : B.chainDistance 1 g < 1 :=
      (by simpa only [hg] using hsmall : B.chainDistance 1 g < 1 / W).trans_le (div_le_one_of_le₀ hW (zero_le_one.trans hW))
    have hlogR : ‖ChartSpec.logCoords B.basis g‖ ≤ U * B.chainDistance 1 g := by
      by_contra! hc
      obtain ⟨δ, hδ, hδ'⟩ := exists_between
        (lt_min hd1 ((lt_div_iff₀ hU).mpr (by simpa [mul_comm] using hc)))
      have hδ₁ := hδ'.trans_le (min_le_left _ _)
      have hδ₀ := (chainDistance_nonneg B 1 g).trans hδ.le
      obtain ⟨vs, hvs⟩ := exists_lt_of_ciInf_lt (show (⨅ vs, B.chainCost 1 vs g) < δ from hδ)
      have hlog' := hD R r M Z B ht hM hB g vs δ hvs.le
      have hestimate : ‖ChartSpec.logCoords B.basis g‖ ≤ U * δ := by
        refine hlog'.trans ?_
        dsimp [U]
        have hpow : (1 + δ)^b ≤ (2 : ℝ)^b :=
          pow_le_pow_left₀ (by positivity) (by linarith) b
        calc
          _ ≤ (ChainMetricSpec.budget r M D * δ) * (2 : ℝ)^b :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (budget_nonneg ..) hδ₀)
          _ = _ := by ring
      have hδnorm := hδ'.trans_le (min_le_right _ _)
      have := (lt_div_iff₀ hU).mp hδnorm
      linarith
    have hlogH : ‖ChartSpec.logCoords E.basis (σ g)‖ ≤
        ((M : ℝ) * U) * B.chainDistance x z := by
      rw [hlog, mul_assoc, ← hg]
      exact (J.le_opNorm _).trans
        (mul_le_mul hJ hlogR (norm_nonneg _) (Nat.cast_nonneg _))
    have hWd : W * B.chainDistance x z ≤ 1 := by
      have := (lt_div_iff₀ (zero_lt_one.trans_le hW)).mp hsmall
      simpa [mul_comm] using this.le
    have hlogH' : ‖ChartSpec.logCoords E.basis (σ g)‖ ≤ W * B.chainDistance x z :=
      hlogH.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (chainDistance_nonneg B _ _))
    have hx : π (σ x) = x := hσ x
    have hz : π (σ g * σ x) = z := by rw [map_mul, hσ g, hx]; simp [g]
    have htest :
        ‖P₀ (QuotientGroup.mk x) - P₀ (QuotientGroup.mk z)‖ ≤ L * E.chainDistance 1 (σ g) := by
      nth_rw 1 [← hx]
      nth_rw 1 [← hz]
      rw [hP₀, hP₀]
      refine (hPL _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hL
      exact (quotientDistance_le E _ _).trans (by simpa using hrightH 1 (σ g) (σ x) |>.le)
    calc
      _ ≤ L * E.chainDistance 1 (σ g) := htest
      _ ≤ L * (T * ‖ChartSpec.logCoords E.basis (σ g)‖) :=
        mul_le_mul_of_nonneg_left
          ((chainDistance_le_stepCost E _ _).trans (hC H e M Y E hs hM hE _ (hlogH'.trans hWd))) hL
      _ ≤ (L * T) * (W * B.chainDistance x z) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogH' hT) hL
      _ ≤ (2 + L * T) * W * B.chainDistance x z := by
        rw [mul_assoc _ W]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
          (mul_nonneg (zero_le_one.trans hW) (chainDistance_nonneg B _ _))
  · have hdist := (div_le_iff₀ (zero_lt_one.trans_le hW)).mp (le_of_not_gt hsmall)
    refine htr.trans ?_
    calc
      _ ≤ (2 + L * T) * (B.chainDistance x z * W) := by
        have := mul_nonneg hL hT
        nlinarith [mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 + L * T by linarith)]
      _ = _ := by ring

theorem averagedAtomQuotient : averagedAtomQuotientStatement.{u,v} := by
  intro G k d X T B F a Q A Γstar Γplus samples hstar hplus hn hF Λ ν hν p m
  letI := A.normal
  let j := A.model.incl
  let u := FilteredLieGroup.AdaptedPolynomial.eval (A.E p) (m : ℝ)
  let y : Γplus := ⟨FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (m : ℝ), samples p m⟩
  let Test := ShiftedTestSpec.shiftedTest Λ X.lattice j F u y
  have hc : Continuous Test := by
    apply (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    have he : Test ∘ QuotientGroup.mk =
        fun x => F (QuotientGroup.mk (u * j x * y)) := funext
      (ShiftedTest.representative Λ Γstar X.lattice Γplus hstar hplus hn j le_rfl F u y)
    rw [he]
    exact hF.comp (QuotientGroup.continuous_mk.comp
      ((continuous_mul_const (y : G.G)).comp
        ((continuous_const_mul u).comp A.model.embedding.continuous)))
  let x := FilteredLieGroup.AdaptedPolynomial.eval (A.h p) (m : ℝ)
  change A.c p * StateSpec.fibreAverage Λ A.K ν Test (QuotientGroup.mk x) = _
  have hrep := quotientRepresentative Λ A.K ν hν Test hc x
  rw [hrep.1, ← hrep.2, A.projects p (m : ℝ)]

open private log_commutator_velocity from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

/-- Realize a rational connected normal subgroup as the exponential of its Lie ideal. -/
theorem normalSubgroupLieIdeal {H : NilpotentLieGroup.{u,v}} {k : ℕ}
    (Y : FilteredNilmanifold H k) (K : Subgroup H.G) [hKn : K.Normal]
    (hK : IsRationalSubgroup Y.lattice K) :
    ∃ I : LieIdeal ℝ H.Algebra,
      (I : Set H.Algebra) = H.exp ⁻¹' (K : Set H.G) ∧
      H.exp '' (I : Set H.Algebra) = (K : Set H.G) := by
  let : NormedAddCommGroup H.Algebra := inferInstanceAs (NormedAddCommGroup H.Model)
  let : NormedSpace ℝ H.Algebra := inferInstanceAs (NormedSpace ℝ H.Model)
  let : FiniteDimensional ℝ H.Algebra := inferInstanceAs (FiniteDimensional ℝ H.Model)
  letI := Y.isLattice.1
  letI := hK.2.2
  have hclosed : IsClosed (K : Set H.G) :=
    HaarSubgroupGeometry.isClosed_of_compact_intersectionQuotient Y.lattice K
  obtain ⟨S, hS, hSE⟩ := Bch.subgroup H K hclosed hK.1
  have hclosedS : IsClosed (S.toSubmodule : Set H.Algebra) :=
    S.toSubmodule.closed_of_finiteDimensional
  have hδ (g : H.G) (y : H.Algebra) (hy : y ∈ S) :
      ExpDerivative.adjoint H g y - y ∈ S := by
    let c (t : ℝ) : H.Algebra := H.log ⁅g, H.exp (t • y)⁆
    have hc (t : ℝ) : c t ∈ S := by
      change c t ∈ (S : Set H.Algebra)
      rw [hS]
      change H.exp (H.log ⁅g, H.exp (t • y)⁆) ∈ K
      rw [show H.exp (H.log ⁅g, H.exp (t • y)⁆) = ⁅g, H.exp (t • y)⁆
        from (Bch.diffeomorphism H).2.1 _]
      have ht : H.exp (t • y) ∈ K := by
        change H.exp (t • y) ∈ (K : Set H.G)
        rw [← hSE]
        exact ⟨t • y, S.smul_mem t hy, rfl⟩
      exact K.mul_mem (hKn.conj_mem _ ht g) (K.inv_mem ht)
    have hd : HasDerivAt c (ExpDerivative.adjoint H g y - y) 0 :=
      log_commutator_velocity H Bch.diffeomorphism g y
    apply hclosedS.mem_of_tendsto hd.tendsto_slope_zero
    exact Eventually.of_forall fun t => by
      change (show H.Algebra from t⁻¹ • (c (0 + t) - c 0)) ∈ S
      simpa only [zero_add] using S.smul_mem t⁻¹ (S.sub_mem (hc t) (hc 0))
  let I : LieIdeal ℝ H.Algebra :=
    { S.toSubmodule with
      lie_mem := by
        intro x y hy
        let a (t : ℝ) : H.Algebra := ExpDerivative.adjoint H (H.exp (t • x)) y - y
        have ha : HasDerivAt a ⁅x, y⁆ 0 :=
          (ExpDerivative.hasDerivAt_adjoint_exp_zero H x y).sub_const (show H.Model from y)
        exact hclosedS.mem_of_tendsto ha.tendsto_slope_zero
          (Eventually.of_forall fun t => by
            change (show H.Algebra from t⁻¹ • (a (0 + t) - a 0)) ∈ S
            simpa only [zero_add] using S.smul_mem t⁻¹
              (S.sub_mem (hδ (H.exp (t • x)) y hy) (hδ (H.exp (0 • x)) y hy))) }
  exact ⟨I, hS, hSE⟩

open private coordinatesOfLinearMap coordinatesOfLinearMap_norm rationalBasis_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ShiftedTest

theorem quotientFromGrids : quotientFromGridsStatement.{u,v} := by
  intro s k
  obtain ⟨C, hC⟩ := GridsQuotient.quotientGrids.{u,v} s k
  obtain ⟨C₁, D₁, b, hLip⟩ := quotientLipschitz.{u,v} s s k k
  refine ⟨C, C₁, D₁, b, ?_⟩
  intro H e M Y E I i a hs hM hE ha
  dsimp only
  let H₀ := GridsSpec.budget e M C
  obtain ⟨K, hK, hKI, _, _, R, Z, f, L, J, r, bR, hre, hf, hfinv, hsR, _, hJL,
    hExp, _, _, hlat, hlay, _, hJ, _, _, _, B, hChange, hB, _, _, _⟩ :=
    hC H e M Y E I i a hs hM hE ha
  letI := hK
  refine ⟨K, hK, hKI, R, Z, r, B, f, hre, hf, hfinv, hlat, hlay, hB, ?_⟩
  intro ν hν A hA L₀ hL₀ hP hPL
  let V := max M (max H₀ (r^2 * H₀^2))
  let P := StateSpec.fibreAverage Y.lattice K ν A
  let π := (f.symm : (H.G ⧸ K) ≃* R.G).toMonoidHom.comp (QuotientGroup.mk' K)
  have hπlat : Y.lattice.map π = Z.lattice := by
    change Y.lattice.map (f.symm.toMonoidHom.comp (QuotientGroup.mk' K)) = Z.lattice
    rw [← Subgroup.map_map, ← hlat, Subgroup.map_map]
    simp
  let σ := fun g : R.G => H.exp (J (R.log g))
  have hσ : Function.RightInverse σ π := by
    intro g
    apply f.injective
    change f (f.symm (QuotientGroup.mk' K (H.exp (J (R.log g))))) = f g
    rw [MulEquiv.apply_symm_apply, ← hExp, hJL (R.log g)]
    exact congrArg f ((Bch.diffeomorphism R).2.1 g)
  let J₀ := coordinatesOfLinearMap B.basis bR (LinearMap.id : R.Algebra →ₗ[ℝ] R.Algebra)
  let J₁ := coordinatesOfLinearMap bR E.basis J
  have hJ₀ : ‖J₀‖ ≤ (r : ℝ) * H₀ :=
    coordinatesOfLinearMap_norm _ _ _ hChange.1
  have hJ₁ : ‖J₁‖ ≤ (r : ℝ) * H₀ :=
    coordinatesOfLinearMap_norm _ _ _ hJ
  have hJJ : ‖J₁.comp J₀‖ ≤ (V : ℝ) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hJ₁ hJ₀ (norm_nonneg _) (by positivity)).trans ?_
    have hbound : r^2 * H₀^2 ≤ V := (le_max_right _ _).trans (le_max_right _ _)
    have hbound' : (r : ℝ)^2 * (H₀ : ℝ)^2 ≤ (V : ℝ) := by exact_mod_cast hbound
    convert hbound' using 1
    ring
  have hlog : ∀ g, ChartSpec.logCoords E.basis (σ g) =
      (J₁.comp J₀) (ChartSpec.logCoords B.basis g) := by
    intro g
    unfold σ ChartSpec.logCoords
    rw [(Bch.diffeomorphism H).1]
    simp [J₀, J₁, coordinatesOfLinearMap]
  let P₀ : Z.Quotient → ℂ := fun q =>
    StateSpec.quotientAverage Y.lattice K ν A (QuotientGroup.mk (f q.out))
  have hP₀ (x : R.G) : P₀ (QuotientGroup.mk x) =
      StateSpec.quotientAverage Y.lattice K ν A (QuotientGroup.mk (f x)) := by
    apply congrArg (StateSpec.quotientAverage Y.lattice K ν A)
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul, ← hlat]
    exact ⟨_, QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk x)), rfl⟩
  have hP₀π (x : H.G) : P₀ (QuotientGroup.mk (π x)) = P (QuotientGroup.mk x) := by
    rw [hP₀]
    change StateSpec.quotientAverage Y.lattice K ν A
      (QuotientGroup.mk (f (f.symm (QuotientGroup.mk' K x)))) = _
    rw [MulEquiv.apply_symm_apply]
    exact (quotientRepresentative Y.lattice K ν hν A hA x).2.trans
      (quotientRepresentative Y.lattice K ν hν A hA x).1.symm
  have hMV : M ≤ V := le_max_left ..
  have hHV : H₀ ≤ V := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨P₀, ?_, hLip H R e r V Y Z E B hs hsR (hM.trans hMV)
    (rationalBasis_mono hE hMV) (rationalBasis_mono hB hHV)
    π (J₁.comp J₀) σ hJJ hσ hlog hπlat P P₀ L₀ hL₀ hP hPL hP₀π⟩
  intro x
  rw [hP₀, MulEquiv.apply_symm_apply]

end
end LocalUniformity.State
