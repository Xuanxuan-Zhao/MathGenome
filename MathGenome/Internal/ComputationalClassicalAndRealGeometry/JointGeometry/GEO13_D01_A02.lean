import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LocalLift
import Batteries.Tactic.OpenPrivate

open Set Filter JointGeometry.Nash JointGeometry.RealAffine
open Specs.GEO13_ChartTaylor
open scoped Topology

namespace JointGeometry.GEO13_D01_A02

noncomputable section

open private chartProjection chartProjection_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartTaylor
open private polynomialMap_analytic semialgebraic_graph_inverse
  analyticMap_of_localExtension semialgebraic_inter
  semialgebraic_polynomial_preimage_euclidean semialgebraic_sign
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
open private algebraic_semialgebraic from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

/-- A local section with an open image cut out in the normalization. -/
private structure Branch {n m : ℕ} (M : Set (Euclidean n)) (Y R : Set (Euclidean m))
    (ν : Euclidean m → Euclidean n) (p : M) where
  source : Set (Euclidean n)
  target : Set (Euclidean m)
  lift : Euclidean n → Euclidean m
  source_open : IsOpen source
  target_open : IsOpen target
  mem_source : p.val ∈ source
  analytic : AnalyticOnNhd ℝ lift source
  mapsTo : MapsTo lift (M ∩ source) (Y ∩ target)
  regular : Y ∩ target ⊆ R
  projects : LeftInvOn ν lift (M ∩ source)
  onto : Y ∩ target ⊆ lift '' (M ∩ source)

private theorem localBranches {n d m : ℕ} {M : Set (Euclidean n)}
    (hM : IsAffineNashManifoldOfDim M d) (hc : IsConnected M)
    {W : Set (Point n)} (hW : W = zariskiClosure (coordinates n '' M))
    [IsDomain (coordRing W)]
    (π : Poly m →ₐ[ℝ] normalization (coordRing W)) (hπ : Function.Surjective π)
    (P : Fin n → Poly m)
    (hP : ∀ j, π (P j) = normalizationMap (coordRing W)
      (Ideal.Quotient.mk (vanishingIdeal W) (MvPolynomial.X j)))
    {X : Set (Point m)} (hX : X = zeroLocus (RingHom.ker π.toRingHom : Set (Poly m)))
    (R : Set (Euclidean m))
    (hR : ∀ y, y ∈ R ↔ ∃ hy : coordinates m y ∈ X,
      isNonsingularAt (⟨coordinates m y, hy⟩ : X))
    (p : M) : Nonempty (Branch M (coordinates m ⁻¹' X) R (polynomialMap P) p) := by
  subst W
  subst X
  obtain ⟨c⟩ := JointGeometry.ChartTaylor.centeredCharts hM p
  obtain ⟨ha, _, _, _, _, _, hlocal⟩ := JointGeometry.LocalLift.localLift hM hc p c
  obtain ⟨ν, U, V, g, hν, hU, hq, hV, h0, hVc, hreg, hg, hg0, _, hproj, hgU,
    hleft, _, hagree⟩ := hlocal m π hπ
  let X := zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))
  have hνeq (y : Euclidean m) (hy : coordinates m y ∈ X) :
      ν y = polynomialMap P y := by
    apply (coordinates n).injective
    funext j
    obtain ⟨Q, hQ, heval⟩ := hν j
    rw [heval]
    simp only [polynomialMap, ContinuousLinearEquiv.apply_symm_apply]
    have hz : Q - P j ∈ RingHom.ker π.toRingHom := by
      change π (Q - P j) = 0
      rw [map_sub, hQ, hP, sub_self]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hy (Q - P j) hz)
  let C := chartProjection c
  have hC (x : Euclidean n) : AnalyticAt ℝ C x := by
    apply ((coordinates d).symm.toContinuousLinearMap.analyticAt _).comp
    apply analyticAt_pi_iff.mpr
    intro i
    exact (((ContinuousLinearMap.proj (c.indices i)).comp
      (coordinates n).toContinuousLinearMap).analyticAt x).sub analyticAt_const
  have hcproj (x : (M ∩ c.neighborhood : Set (Euclidean n))) :
      c.param (C x.val) = x.val := by
    change c.param (chartProjection c x.val) = x.val
    rw [chartProjection_eq c x, c.param_eq (c.equiv x), c.equiv.symm_apply_apply]
  let B := c.neighborhood ∩ C ⁻¹' V
  have hB : IsOpen B := c.neighborhood_open.inter (hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (hC x).continuousAt))
  have hpB : p.val ∈ B := by
    refine ⟨c.point_mem, ?_⟩
    change C p.val ∈ V
    simpa [C, chartProjection, show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl] using h0
  refine ⟨⟨B, U, g ∘ C, hB, hU, hpB, fun x hx => (hg _ hx.2).comp (hC x),
    fun _ hx => hgU hx.2.2, fun y hy => (hR y).mpr ⟨hy.1, hreg ⟨y, hy⟩⟩, ?_, ?_⟩⟩
  · intro x hx
    have hy := hgU hx.2.2
    exact (hνeq _ hy.1).symm.trans ((hagree _ hx.2.2).trans (hcproj ⟨x, hx.1, hx.2.1⟩))
  · intro y hy
    have hyU : y ∈ coordinates m ⁻¹' X ∩ U := hy
    have ht : C (ν y) ∈ V := hproj hyU
    have hgy : g (C (ν y)) = y := hleft hyU
    have hparam : c.param (C (ν y)) = ν y :=
      (hagree _ ht).symm.trans (congrArg ν hgy)
    have hx : ν y ∈ M ∩ c.neighborhood := by
      rw [← hparam, c.param_eq ⟨_, hVc ht⟩]
      exact (c.equiv.symm ⟨_, hVc ht⟩).property
    exact ⟨ν y, ⟨hx.1, hx.2, ht⟩, hgy⟩

private theorem glueBranches {n m : ℕ} {M : Set (Euclidean n)} {Y R : Set (Euclidean m)}
    {ν : Euclidean m → Euclidean n} {D : Set M} (hd : Dense D)
    (hu : ∀ x ∈ D, ∀ y ∈ Y, ∀ z ∈ Y, ν y = x.val → ν z = x.val → y = z)
    (b : ∀ p : M, Branch M Y R ν p) :
    ∃ (f : M → Euclidean m) (O : Set (Euclidean m)), IsOpen O ∧
      range f = Y ∩ O ∧ range f ⊆ R ∧
      (∀ p, ν (f p) = p.val) ∧ Continuous f ∧
      ∀ p : M, ∃ (U : Set (Euclidean n)) (F : Euclidean n → Euclidean m),
        IsOpen U ∧ p.val ∈ U ∧ AnalyticOnNhd ℝ F U ∧
          ∀ x : M, x.val ∈ U → F x.val = f x := by
  let f (p : M) := (b p).lift p.val
  let O := ⋃ p : M, (b p).target
  have hf (p : M) : f p ∈ Y ∩ (b p).target := (b p).mapsTo ⟨p.property, (b p).mem_source⟩
  have hν (p : M) : ν (f p) = p.val := (b p).projects ⟨p.property, (b p).mem_source⟩
  have hagree (p q x : M) (hp : x.val ∈ (b p).source) (hq : x.val ∈ (b q).source) :
      (b p).lift x.val = (b q).lift x.val := by
    let T : Set M := Subtype.val ⁻¹' ((b p).source ∩ (b q).source)
    have hT : IsOpen T :=
      ((b p).source_open.inter (b q).source_open).preimage continuous_subtype_val
    have heq : EqOn ((b p).lift ∘ Subtype.val) ((b q).lift ∘ Subtype.val) (T ∩ D) := by
      intro z hz
      have hpz : z.val ∈ M ∩ (b p).source := ⟨z.property, hz.1.1⟩
      have hqz : z.val ∈ M ∩ (b q).source := ⟨z.property, hz.1.2⟩
      exact hu z hz.2 _ ((b p).mapsTo hpz).1 _ ((b q).mapsTo hqz).1
        ((b p).projects hpz) ((b q).projects hqz)
    have hcont (r : M) (hr : ∀ z : M, z ∈ T → z.val ∈ (b r).source) :
        ContinuousOn ((b r).lift ∘ Subtype.val) T :=
      (b r).analytic.continuousOn.comp continuous_subtype_val.continuousOn hr
    exact heq.of_subset_closure (hcont p fun _ h => h.1) (hcont q fun _ h => h.2)
      inter_subset_left (hd.open_subset_closure_inter hT) ⟨hp, hq⟩
  have hext (p x : M) (hx : x.val ∈ (b p).source) : (b p).lift x.val = f x :=
    hagree p x x hx (b x).mem_source
  refine ⟨f, O, isOpen_iUnion fun p => (b p).target_open, ?_,
    fun _ ⟨p, hp⟩ => hp ▸ (b p).regular (hf p), hν, ?_, fun p =>
      ⟨(b p).source, (b p).lift, (b p).source_open, (b p).mem_source, (b p).analytic, hext p⟩⟩
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(hf p).1, mem_iUnion.mpr ⟨p, (hf p).2⟩⟩
    · rintro ⟨hy, ho⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp ho
      obtain ⟨x, hx, rfl⟩ := (b p).onto ⟨hy, hp⟩
      exact ⟨⟨x, hx.1⟩, (hext p ⟨x, hx.1⟩ hx.2).symm⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    apply ContinuousAt.congr (f := (b p).lift ∘ Subtype.val)
      (((b p).analytic _ (b p).mem_source).continuousAt.comp continuous_subtype_val.continuousAt)
    filter_upwards [((b p).source_open.preimage continuous_subtype_val).mem_nhds
      (show p.val ∈ (b p).source from (b p).mem_source)] with x hx
    exact hext p x hx

private theorem euclidean_closure_semialgebraic {m : ℕ} {S : Set (Euclidean m)}
    (hS : IsSemialgebraic S) : IsSemialgebraic (closure S) := by
  unfold IsSemialgebraic at *
  change OrderedRing.IsSemialgebraic ((coordinates m).toHomeomorph '' closure S)
  rw [(coordinates m).toHomeomorph.image_closure S]
  have htop : (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
    OrderTopology.topology_eq_generate_intervals
  have hcoord : (inferInstance : TopologicalSpace (Fin m → ℝ)) =
      Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ m := by
    unfold Specs.JointGeometry.GEO13_RCF.coordinateTopology
    rw [← htop]
  rw [show closure ((coordinates m).toHomeomorph '' S) =
    @closure _ (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ m)
      ((coordinates m).toHomeomorph '' S) by rw [← hcoord]]
  exact (JointGeometry.GEO13_C01_06.semialgebraic_topological_operations
    (RingHom.id ℝ) hS).1

private theorem section_range_eq {n m : ℕ} {M G : Set (Euclidean n)} {Y : Set (Euclidean m)}
    {ν : Euclidean m → Euclidean n} (hν : Continuous ν)
    {f : M → Euclidean m} (hf : Continuous f) (hfY : ∀ x, f x ∈ Y)
    (hsec : ∀ x, ν (f x) = x.val)
    (hd : Dense (Subtype.val ⁻¹' G : Set M))
    (hGM : G ⊆ M)
    (hu : ∀ x : M, x.val ∈ G → ∀ y ∈ Y, ν y = x.val → y = f x) :
    range f = ν ⁻¹' M ∩ closure (Y ∩ ν ⁻¹' G) := by
  let D : Set M := Subtype.val ⁻¹' G
  have hD : f '' D = Y ∩ ν ⁻¹' G := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hfY x, by change ν (f x) ∈ G; rwa [hsec]⟩
    · rintro ⟨hy, hyG⟩
      exact ⟨⟨ν y, hGM hyG⟩, hyG, (hu (⟨ν y, hGM hyG⟩ : M) hyG y hy rfl).symm⟩
  rw [← hD]
  apply subset_antisymm
  · rintro y ⟨x, rfl⟩
    exact ⟨by change ν (f x) ∈ M; rw [hsec]; exact x.property,
      image_closure_subset_closure_image hf (mem_image_of_mem f (hd x))⟩
  · intro y hy
    let T := ν ⁻¹' M
    let pr : T → M := fun z => ⟨ν z.val, z.property⟩
    let s : M → T := fun x => ⟨f x, by change ν (f x) ∈ M; rw [hsec]; exact x.property⟩
    have hpr : Continuous pr := (hν.comp continuous_subtype_val).subtype_mk _
    have hs : Continuous s := hf.subtype_mk _
    have hret : Function.LeftInverse pr s := fun x => Subtype.ext (hsec x)
    have hcl : (⟨y, hy.1⟩ : T) ∈ closure (range s) := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact closure_mono (by
        rintro _ ⟨x, _, rfl⟩
        exact ⟨s x, mem_range_self x, rfl⟩) hy.2
    rw [(hret.isClosed_range hpr hs).closure_eq] at hcl
    obtain ⟨x, hx⟩ := hcl
    exact ⟨x, congrArg Subtype.val hx⟩

private theorem principalOpen_dense {n d : ℕ} {M : Set (Euclidean n)}
    (hM : IsAffineNashManifoldOfDim M d) (hc : IsConnected M) (a : Poly n)
    (ha : Ideal.Quotient.mk (vanishingIdeal (zariskiClosure (coordinates n '' M))) a ≠ 0) :
    Dense ({x : M | MvPolynomial.eval (coordinates n x.val) a ≠ 0} : Set M) := by
  intro x
  by_contra hx
  have hz : ∀ᶠ y : M in 𝓝 x, MvPolynomial.eval (coordinates n y.val) a = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_closure hne)
  have hw := JointGeometry.ChartTaylor.polynomialContinuation hM hc x a hz
  apply ha
  rw [Ideal.Quotient.eq_zero_iff_mem, vanishingIdeal_zariskiClosure, mem_vanishingIdeal]
  rintro z ⟨y, hy, rfl⟩
  exact hw y hy

open private AnalyticGraphChart.restrictOpen from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

theorem nashNormalizationLift : Specs.GEO13_D01_A02.NashNormalizationLift := by
  classical
  intro n d M hM hc
  let W := zariskiClosure (coordinates n '' M)
  let A := coordRing W
  let mk : Poly n →ₐ[ℝ] A := Ideal.Quotient.mkₐ ℝ (vanishingIdeal W)
  have hA : IsDomain A := (JointGeometry.NashDimension.nashDimension hM hc).1
  let := hA
  let : Algebra.FiniteType ℝ A :=
    Algebra.FiniteType.of_surjective mk (Ideal.Quotient.mkₐ_surjective ℝ _)
  obtain ⟨k, ρ, hρ, _⟩ := normalization_presentation A
  refine ⟨hA, ⟨k, ρ, hρ⟩, ?_⟩
  intro m π hπ
  let X := zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))
  let Y := coordinates m ⁻¹' X
  let R := {y : Euclidean m | ∃ hy : coordinates m y ∈ X,
    isNonsingularAt (⟨coordinates m y, hy⟩ : X)}
  have hRY : R ⊆ Y := fun _ h => h.choose
  choose P hP using fun j : Fin n => hπ (normalizationMap A (mk (MvPolynomial.X j)))
  let ν := polynomialMap P
  have hν : AnalyticOnNhd ℝ ν univ := polynomialMap_analytic P
  have hνc : Continuous ν := continuousOn_univ.mp hν.continuousOn
  obtain ⟨a, ha, _, hpoints⟩ := normalization_principalOpen A
  obtain ⟨q, hq⟩ := Ideal.Quotient.mkₐ_surjective ℝ (vanishingIdeal W) a
  change mk q = a at hq
  let G := M ∩ {x : Euclidean n | MvPolynomial.eval (coordinates n x) q ≠ 0}
  let D : Set M := Subtype.val ⁻¹' G
  have hd : Dense D := by
    have he : D = {x : M | MvPolynomial.eval (coordinates n x.val) q ≠ 0} := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
    rw [he]
    apply principalOpen_dense hM hc q
    exact hq.symm ▸ ha
  obtain ⟨points, hval⟩ := normalization_presentation_points A π hπ
  let wx (x : M) : W :=
    ⟨coordinates n x.val, subset_zariskiClosure (mem_image_of_mem _ x.property)⟩
  have hpoint (x : M) (y : Y) (hy : ν y.val = x.val) :
      normalizationProjection (points.symm ⟨coordinates m y.val, y.property⟩) = evalPoint (wx x) := by
    let φ := points.symm ⟨coordinates m y.val, y.property⟩
    have hφ (p : Poly m) : MvPolynomial.eval (coordinates m y.val) p = φ (π p) := by
      simpa only [φ, points.apply_symm_apply] using hval φ p
    change φ.comp (normalizationMap A) = evalPoint (wx x)
    have he : (φ.comp (normalizationMap A)).comp mk = (evalPoint (wx x)).comp mk := by
      apply MvPolynomial.algHom_ext
      intro j
      change φ (normalizationMap A (mk (MvPolynomial.X j))) =
        MvPolynomial.eval (coordinates n x.val) (MvPolynomial.X j)
      rw [← hP, ← hφ, MvPolynomial.eval_X, ← hy]
      simp [ν, polynomialMap]
    ext1 z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (vanishingIdeal W) z
    exact DFunLike.congr_fun he p
  have hu (x : M) (hx : x ∈ D) (y : Euclidean m) (hy : y ∈ Y)
      (z : Euclidean m) (hz : z ∈ Y) (hyx : ν y = x.val) (hzx : ν z = x.val) : y = z := by
    have hax : evalPoint (wx x) a ≠ 0 := by
      rw [← hq]
      exact hx.2
    obtain ⟨φ, _, huniq⟩ := hpoints (evalPoint (wx x)) hax
    have he := (huniq _ (hpoint x ⟨y, hy⟩ hyx)).trans
      (huniq _ (hpoint x ⟨z, hz⟩ hzx)).symm
    exact (coordinates m).injective
      (congrArg Subtype.val (points.symm.injective he))
  have hb (p : M) : Nonempty (Branch M Y R ν p) :=
    localBranches hM hc rfl π hπ P hP rfl R (fun _ => Iff.rfl) p
  obtain ⟨f, O, hO, hS, hSR, hsec, hf, hloc⟩ := glueBranches hd hu fun p => (hb p).some
  have hfY (x : M) : f x ∈ Y :=
    (show f x ∈ Y ∩ O by rw [← hS]; exact mem_range_self x).1
  have hG : IsSemialgebraic G := by
    have hne := semialgebraic_sign q .zero
    have hcompl := JointGeometry.GEO13_C01_06.semialgebraic_compl (RingHom.id ℝ) hne
    have he : (coordinates n '' {x : Euclidean n |
        JointGeometry.OrderedRing.Sign.zero.holds (MvPolynomial.eval (coordinates n x) q)})ᶜ =
        coordinates n '' {x : Euclidean n | MvPolynomial.eval (coordinates n x) q ≠ 0} := by
      rw [← Set.image_compl_eq (coordinates n).bijective]
      rfl
    apply semialgebraic_inter hM.2
    unfold IsSemialgebraic
    rw [← he]
    exact hcompl
  have hX : isAlgebraic X := ⟨_, rfl⟩
  have hsemi : IsSemialgebraic (range f) := by
    rw [section_range_eq hνc hf hfY hsec hd inter_subset_left
      (fun x hx y hy he => hu x hx y hy (f x) (hfY x) he (hsec x))]
    exact semialgebraic_inter (semialgebraic_polynomial_preimage_euclidean hM.2 P)
      (euclidean_closure_semialgebraic (semialgebraic_inter (algebraic_semialgebraic hX)
        (semialgebraic_polynomial_preimage_euclidean hG P)))
  have hOeq : range f = R ∩ O := by
    apply subset_antisymm
    · intro y hy
      exact ⟨hSR hy, (hS ▸ hy).2⟩
    · intro y hy
      rw [hS]
      exact ⟨hRY hy.1, hy.2⟩
  have hM' : IsAffineNashManifold M :=
    ⟨fun x => by obtain ⟨k, c, h⟩ := hM.1 x; exact ⟨d, k, c, h⟩, hM.2⟩
  have hN : IsAffineNashManifold (R ∩ O) := by
    refine ⟨?_, hOeq ▸ hsemi⟩
    have he : R ∩ O = Y ∩ O := hOeq.symm.trans hS
    rw [he]
    intro y
    have hyr : y.val ∈ R := hSR (hS.symm ▸ y.property)
    obtain ⟨hy, hreg⟩ := hyr
    obtain ⟨e, l, _, c, hmem⟩ :=
      JointGeometry.RealAffine.regularGraphChart ⟨coordinates m y.val, hy⟩ hX hreg
    exact ⟨e, l, AnalyticGraphChart.restrictOpen c hO, by simpa [AnalyticGraphChart.restrictOpen] using hmem⟩
  have hinv (y : (R ∩ O : Set (Euclidean m))) : ν y.val ∈ M := by
    have hy : y.val ∈ range f := hOeq.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    rw [← hx, hsec]
    exact x.property
  let e : M ≃ (R ∩ O : Set (Euclidean m)) :=
    { toFun := fun x => ⟨f x, hOeq ▸ mem_range_self x⟩
      invFun := fun y => ⟨ν y.val, hinv y⟩
      left_inv := fun x => Subtype.ext (hsec x)
      right_inv := fun y => Subtype.ext (by
        have hy : y.val ∈ range f := hOeq.symm ▸ y.property
        obtain ⟨x, hx⟩ := hy
        change f ⟨ν y.val, hinv y⟩ = y.val
        have he : (⟨ν y.val, hinv y⟩ : M) = x := by
          apply Subtype.ext
          change ν y.val = x.val
          rw [← hx, hsec]
        exact (congrArg f he).trans hx) }
  have hei : IsNashMap e.symm := by
    exact nashPolynomialRestrictions P (fun y hy => hinv ⟨y, hy⟩) hN hM'
  have he : IsNashMap e := ⟨hM', hN,
    analyticMap_of_localExtension hM'.1 hN.1 hloc,
    by simpa only [Equiv.symm_symm] using semialgebraic_graph_inverse hei.2.2.2⟩
  exact ⟨P, O, hO, hP, e, ⟨he, hei⟩, fun _ => rfl⟩

end
end JointGeometry.GEO13_D01_A02
