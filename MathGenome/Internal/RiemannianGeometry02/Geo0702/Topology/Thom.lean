import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Thom
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.FibreGenerator
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.MetricVolume
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs P202Specs.SingularChains
open P202Specs.UniversalCoefficientsCohomology
open Geo0702.Cohomology.Spec Geo0702.ThomData.Spec
open SmoothManifolds.OrientationData SmoothManifolds.ModelData

namespace Geo0702.Thom

open Spec

universe u v w z

private theorem relativeEvaluation_pullback (R : Type) [CommRing R]
    {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ)
    (c : Relative R Q n) (x : relativeHomology R R P n) :
    relativeEval R P n (relativePullback R f n c) x =
      relativeEval R Q n c ((relativeHomologyFunctor R R (n : ℤ)).map f x) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural R R R
    (relativeMap (ordinaryFunctor R R) f) LinearMap.id n c x
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

private theorem relativePullback_comp (R : Type) [CommRing R] {P Q A : Pair.{u}}
    (f : P ⟶ Q) (g : Q ⟶ A) (n : ℤ) (c : Relative R A n) :
    relativePullback R f n (relativePullback R g n c) =
      relativePullback R (f ≫ g) n c := by
  change (((relativeCohomologyFunctor R R n).map g.op) ≫
    ((relativeCohomologyFunctor R R n).map f.op)) c =
      ((relativeCohomologyFunctor R R n).map (f ≫ g).op) c
  rw [← Functor.map_comp]
  rfl

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {d : ℕ} {ι : Type v} {κ : Type w} {E : M → Type u} {F : N → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) F)]

private theorem fiberSimplex_comp {B : RealBundleAtlas d ι E} {B' : RealBundleAtlas d κ F}
    {f : TopCat.of M ⟶ TopCat.of N} (g : BundleMap B B' f)
    (p : M) (b : Module.Basis (Fin d) ℝ (E p)) :
    fiberSimplex B p b ≫ g.pairMap = fiberSimplex B' (f p) (b.map (g.fiber p)) := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  congr 1

private theorem positive_map {B : RealBundleAtlas d ι E} {B' : RealBundleAtlas d κ F}
    {f : TopCat.of M ⟶ TopCat.of N} (g : BundleMap B B' f)
    {o : BundleOrientation B} {o' : BundleOrientation B'} (hg : g.preservesOrientation o o')
    {p : M} {b : Module.Basis (Fin d) ℝ (E p)}
    (hb : IsPositive (o.val p) (exteriorPower.ιMulti ℝ d b)) :
    IsPositive (o'.val (f p)) (exteriorPower.ιMulti ℝ d (b.map (g.fiber p))) := by
  let e := g.fiber p
  let D := LinearEquiv.ofBijective (exteriorPower.map d e.toLinearMap)
    ⟨exteriorPower.map_injective_field e.injective, exteriorPower.map_surjective e.surjective⟩
  have hD : D (exteriorPower.ιMulti ℝ d b) =
      exteriorPower.ιMulti ℝ d (b.map (g.fiber p)) :=
    exteriorPower.map_apply_ιMulti _ _
  obtain ⟨hv, hv'⟩ := hb
  rw [← hD]
  refine ⟨D.map_ne_zero_iff.mpr hv, ?_⟩
  rw [← Module.Ray.map_apply, hv'] <;> try exact hv
  exact hg p


theorem restrictions_compatible (R : Type) [CommRing R] (B : RealBundleAtlas d ι E)
    {J : Type z} (U : TrivializingGoodCover B J) (t : Relative R (bundlePair B) d) :
    Compatible B R U (fun j => relativePullback R (localInclusion B (U.cover.sets j)) d t) := by
  intro i j
  rw [relativePullback_comp, relativePullback_comp]
  rfl

theorem naturality : naturality_type.{u,v,w} := by
  intro M N _ _ ι κ d E F _ _ _ _ _ _ R _ B B' f g hd o o' hg t ht
  dsimp only
  constructor
  · intro p b hb
    change relativeEval R (bundlePair B) d (relativePullback R g.pairMap d t)
      ((relativeHomologyFunctor R R (d : ℤ)).map (fiberSimplex B p b) (simplexClass R d)) = 1
    rw [relativeEvaluation_pullback, ← ModuleCat.comp_apply,
      ← (relativeHomologyFunctor R R (d : ℤ)).map_comp, fiberSimplex_comp]
    exact ht _ _ (positive_map g hg hb)
  · have h := ((P202.CohomologyPairs.long_exact R R).choose_spec.2 _ _ g.pairMap).1 (d : ℤ)
    have he : pullback R g.pairMap.map d (forgetRelative R (bundlePair B') d t) =
        forgetRelative R (bundlePair B) d (relativePullback R g.pairMap d t) :=
      congrArg (fun a => a t) h
    have hz : zeroSection B ≫ g.pairMap.map = f ≫ zeroSection B' := by
      apply TopCat.ext
      intro p
      change (⟨f p, g.fiber p 0⟩ : Bundle.TotalSpace (Euclidean d) F) = ⟨f p, 0⟩
      rw [map_zero]
    rw [eulerClass, eulerClass, ← he]
    change ((ordinaryCohomologyFunctor R R (d : ℤ)).map g.pairMap.map.op ≫
      (ordinaryCohomologyFunctor R R (d : ℤ)).map (zeroSection B).op) _ =
      ((ordinaryCohomologyFunctor R R (d : ℤ)).map (zeroSection B').op ≫
        (ordinaryCohomologyFunctor R R (d : ℤ)).map f.op) _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rw [← op_comp, ← op_comp, hz]

open P202.ThomClass (pairIsoOfHomeomorph secondProductPair)
open P202Specs.ThomClass (modelPair)

private theorem mem_punctured_bundle (B : RealBundleAtlas d ι E)
    (x : (bundlePair B).space) : x ∈ (bundlePair B).subspace ↔ x.snd ≠ 0 := by
  change x ∉ Set.range (fun p : M => (⟨p, 0⟩ : Bundle.TotalSpace (Euclidean d) E)) ↔ _
  apply not_congr
  constructor
  · rintro ⟨p, hp⟩
    have hs : p = x.proj := congrArg Bundle.TotalSpace.proj hp
    subst p
    exact (Bundle.TotalSpace.mk_injective x.proj hp).symm
  · intro h
    exact ⟨x.proj, congrArg (fun v => (⟨x.proj, v⟩ : Bundle.TotalSpace (Euclidean d) E)) h.symm⟩

/-- Restrict a linear chart to any subset of its base set, with the
punctured subspace carried to the punctured model in each fibre. -/
def localPairIso (B : RealBundleAtlas d ι E) {S : Set M}
    (e : Bundle.Trivialization (Euclidean d) (project B)) (he : e.IsLinear ℝ)
    (hS : S ⊆ e.baseSet) :
    localPair B S ≅ secondProductPair (TopCat.of S) (modelPair.{u} d) := by
  let h : (localPair B S).space ≃ₜ
      (secondProductPair (TopCat.of S) (modelPair.{u} d)).space :=
    (e.preimageHomeomorph hS).trans (Homeomorph.prodCongr (Homeomorph.refl S) Homeomorph.ulift.symm)
  apply pairIsoOfHomeomorph _ _ h
  intro x
  change x.val ∈ (bundlePair B).subspace ↔ (h x).2.down ≠ 0
  rw [mem_punctured_bundle]
  let := he
  let L := e.linearEquivAt ℝ x.val.proj (hS x.property)
  have hval : (h x).2.down = L x.val.snd := by
    rcases x with ⟨⟨p, v⟩, hp⟩
    rfl
  rw [hval]
  exact L.map_ne_zero_iff.symm

/-- All rows below the rank vanish on a region contained in a linear
trivialization. This includes the empty region. -/
theorem localCohomology_below (R : Type) [CommRing R] (B : RealBundleAtlas d ι E)
    {S : Set M} (e : Bundle.Trivialization (Euclidean d) (project B))
    (he : e.IsLinear ℝ) (hS : S ⊆ e.baseSet) (hd : 0 < d)
    (q : ℤ) (hq : q < d) : Limits.IsZero (Relative R (localPair B S) q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  let H := relativeCohomologyFunctor R R q
  let a := localPairIso B e he hS
  exact (H.mapIso a.op).isZero_iff.mp
    (P202.ThomClass.secondProduct_model_cohomology_below R (TopCat.of S) n R q hq)

open P202.ThomClass (secondProductFiberInclusion secondProductProjection)

private theorem productFiber_homotopic (X : TopCat.{u}) [ContractibleSpace X]
    (A : Pair.{u}) (p : X) :
    Nonempty (P202Specs.PrismHomotopy.PairHomotopy
      (secondProductProjection X A ≫ secondProductFiberInclusion X A p)
      (𝟙 (secondProductPair X A))) := by
  obtain ⟨H⟩ := P202.ComplexProjectiveRing.homotopic_of_contractible_target
    (ContinuousMap.const X p) (ContinuousMap.id X)
  let G := H.prodMap ((ContinuousMap.Homotopy.refl (ContinuousMap.id A.space)))
  exact ⟨⟨G, fun _ x => x.property⟩⟩

/-- Over a nonempty contractible trivialized region, inclusion of any fibre
induces an isomorphism on relative cohomology. -/
theorem localCohomology_fiber (R : Type) [CommRing R] (B : RealBundleAtlas d ι E)
    {S : Set M} [ContractibleSpace S]
    (e : Bundle.Trivialization (Euclidean d) (project B))
    (he : e.IsLinear ℝ) (hS : S ⊆ e.baseSet) (p : S) (q : ℤ) :
    IsIso ((relativeCohomologyFunctor R R q).map
      (secondProductFiberInclusion (TopCat.of S) (modelPair.{u} d) p ≫ (localPairIso B e he hS).inv).op) := by
  let X := TopCat.of S
  let A := modelPair.{u} d
  let H := relativeCohomologyFunctor R R q
  let i := secondProductFiberInclusion X A p
  let r := secondProductProjection X A
  have hi : i ≫ r = 𝟙 A := P202.ThomClass.secondProductFiberInclusion_projection _ _ _
  obtain ⟨h⟩ := productFiber_homotopic X A p
  have hr : H.map (r ≫ i).op = H.map (𝟙 _).op :=
    (P202.CohomologyPairs.homotopy_invariant R R).2 h q
  let _ : IsIso (H.map i.op) := ⟨⟨H.map r.op,
    by rw [← H.map_comp, ← op_comp, hr, op_id, H.map_id],
    by rw [← H.map_comp, ← op_comp, hi, op_id, H.map_id]⟩⟩
  change IsIso (H.map (i ≫ (localPairIso B e he hS).inv).op)
  rw [op_comp, H.map_comp]
  infer_instance

section TotalComplex

open Geo0702.TotalComparison.Spec (Grid Total)
open private projection inclusion VanishesBefore coordinates_ext
  differential_at_head differential_inclusion_vanishes previous_vanishes previous_at_head
  liftPrevious projection_inclusion_same projection_inclusion_ne linear_differential
  map_unit_smul d_square_apply inclusion_vanishes from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison

variable {R : Type} [CommRing R]

/-- A closed total cochain supported in columns at or after `p` is a
coboundary there if all the corresponding column groups vanish. -/
private theorem total_boundary_from_columns (K : Grid.{0,u} R) (n p : ℕ)
    (exactColumns : ∀ i j, i + j = n → p ≤ i →
      ∀ x : (K.X i).X j, (K.X i).d j (j+1) x = 0 →
        ∃ b, (K.X i).d (j-1) j b = x)
    (x : (Total K).X n) (hx : (Total K).d n (n+1) x = 0)
    (hs : VanishesBefore K n p x) :
    ∃ b : (Total K).X (n-1), VanishesBefore K (n-1) p b ∧ (Total K).d (n-1) n b = x := by
  have aux (k i : ℕ) (hki : n + 1 ≤ i + k) (hi : p ≤ i)
      (y : (Total K).X n) (hy : (Total K).d n (n+1) y = 0)
      (hsy : VanishesBefore K n i y) :
      ∃ b : (Total K).X (n-1), VanishesBefore K (n-1) p b ∧ (Total K).d (n-1) n b = y := by
    induction k generalizing i y with
    | zero =>
      have hy0 : y = 0 := coordinates_ext K n (by
        intro a b hab
        rw [hsy a b hab (by omega), map_zero])
      exact ⟨0, fun a b _ _ => map_zero _, by rw [hy0, map_zero]⟩
    | succ k ih =>
      by_cases hni : n < i
      · have hy0 : y = 0 := coordinates_ext K n (by
          intro a b hab
          rw [hsy a b hab (by omega), map_zero])
        exact ⟨0, fun a b _ _ => map_zero _, by rw [hy0, map_zero]⟩
      let j := n-i
      have hij : i+j=n := by dsimp [j]; omega
      have hyj : (K.X i).d j (j+1) (projection K i j n y) = 0 := by
        have h := differential_at_head K i j n hij y hsy
        rw [hy, map_zero] at h
        apply (MulAction.injective ((-1 : ℤˣ)^i))
        simpa only [smul_zero] using h.symm
      obtain ⟨a, ha⟩ := exactColumns i j hij hi _ hyj
      let b := liftPrevious K i j n hij (((-1 : ℤˣ)^i)⁻¹ • a)
      have hb (s t : ℕ) (hst : s + t = n - 1) (hsi : s < i) : projection K s t (n-1) b = 0 := by
        by_cases hj : 0 < j
        · unfold b liftPrevious
          rw [dite_eq_left hj]
          exact projection_inclusion_ne K i (j-1) s t (n-1) _ (Or.inl (by omega)) _
        · simp [b, liftPrevious, hj]
      let D := (Total K).d (n-1) n
      have hDb : VanishesBefore K n i (D b) := previous_vanishes K i j n hij _
      have head : projection K i j n (D b) = projection K i j n y := by
        rw [previous_at_head K i j n hij, map_unit_smul, smul_inv_smul, ha]
      have hc : (Total K).d n (n+1) (y - D b) = 0 := by
        rw [map_sub, hy, d_square_apply, sub_zero]
      have hsuc : VanishesBefore K n (i+1) (y - D b) := by
        intro s t hst hs
        rw [map_sub]
        by_cases hsi : s < i
        · rw [hsy s t hst hsi, hDb s t hst hsi, sub_zero]
        · obtain rfl : s=i := by omega
          obtain rfl : t=j := by omega
          rw [head, sub_self]
      obtain ⟨c, hc₀, hc₁⟩ := ih (i+1) (by omega) (by omega) _ hc hsuc
      refine ⟨c+b, ?_, ?_⟩
      · intro s t hst hsp
        rw [map_add, hc₀ s t hst hsp, hb s t hst (by omega), add_zero]
      · change D (c+b) = y
        rw [map_add, hc₁, sub_add_cancel]
  exact aux (n+1) p (by omega) le_rfl x hx hs

/-- The compatible head of a cocycle extends to the total complex when
all vertical cohomology below its degree vanishes. -/
private theorem total_cocycle_of_compatible (K : Grid.{0,u} R) (n : ℕ)
    (hn : 0 < n)
    (exactColumns : ∀ i j, j < n →
      ∀ v : (K.X i).X j, (K.X i).d j (j+1) v = 0 →
        ∃ b, (K.X i).d (j-1) j b = v)
    (a : (K.X 0).X n) (ha : (K.X 0).d n (n+1) a = 0)
    (v : (K.X 1).X (n-1)) (hv : (K.X 1).d (n-1) n v = (K.d 0 1).f n a) :
    ∃ x : (Total K).X n, (Total K).d n (n+1) x = 0 ∧ projection K 0 n n x = a := by
  let a₀ := inclusion K 0 n n (Nat.zero_add n) a
  let a₁ := inclusion K 1 (n-1) n (by omega) v
  let y := a₀+a₁
  let D := (Total K).d n (n+1)
  have hy0 : projection K 0 n n y = a := by
    rw [map_add, projection_inclusion_same, projection_inclusion_ne, add_zero]
    exact Or.inl (by omega)
  have hy1 : projection K 1 (n-1) n y = v := by
    rw [map_add, projection_inclusion_same, projection_inclusion_ne, zero_add]
    exact Or.inl (by omega)
  have hy : VanishesBefore K (n+1) 2 (D y) := by
    intro i j hij hi
    have e := congrArg (fun f : (Total K).X n ⟶ (K.X i).X j => f y)
      (linear_differential K i j n hij)
    change projection K i j (n+1) (D y) = _ at e
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · obtain rfl : j=n+1 := by omega
      simpa [ModuleCat.comp_apply, Units.smul_def, hy0, ha] using e
    · obtain rfl : j=n := by omega
      simpa [ModuleCat.comp_apply, Units.smul_def, hn.ne', hy0, hy1, hv] using e
  obtain ⟨b, hb, hDb⟩ := total_boundary_from_columns K (n+1) 2
    (fun i j hij hi => exactColumns i j (by omega)) (D y) (d_square_apply _ _ _ _ _) hy
  change (Total K).X n at b
  change VanishesBefore K n 2 b at hb
  change D b = D y at hDb
  refine ⟨y-b, ?_, ?_⟩
  · rw [map_sub, hDb, sub_self]
  · rw [map_sub, hy0, hb 0 n (by omega) (by omega), sub_zero]

private theorem short_boundary_iff {S : ShortComplex (ModuleCat.{u} R)}
    (a : S.cycles) : S.homologyπ a = 0 ↔ ∃ b, S.f b = S.iCycles a := by
  have h : Function.Exact S.toCycles S.homologyπ :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ)).mp
      (ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel)
  rw [h]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, (congrArg (fun k => k b) S.toCycles_i).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance ?_⟩
    exact (congrArg (fun k => k b) S.toCycles_i).trans hb

private lemma cochain_boundary_iff {I : Type*} {c : ComplexShape I}
    (K : HomologicalComplex (ModuleCat.{u} R) c) {i j k : I}
    (hi : c.prev j = i) (hk : c.next j = k) (a : K.cycles j) :
    K.homologyπ j a = 0 ↔ ∃ b, K.d i j b = K.iCycles j a := by
  let E := K.cyclesIsoSc' i j k hi hk
  let F := K.homologyIsoSc' i j k hi hk
  have hπ : (K.sc' i j k).homologyπ (E.hom a) = F.hom (K.homologyπ j a) :=
    (congrArg (fun m => m a) (K.π_homologyIsoSc'_hom i j k hi hk)).symm
  have hι : (K.sc' i j k).iCycles (E.hom a) = K.iCycles j a :=
    congrArg (fun m => m a) (K.cyclesIsoSc'_hom_iCycles i j k hi hk)
  have h := short_boundary_iff (S := K.sc' i j k) (E.hom a)
  rw [hπ, hι] at h
  exact Iff.trans ((ModuleCat.mono_iff_injective F.hom).mp inferInstance |>.eq_iff' (map_zero _)).symm h

/-- Projection onto Čech degree zero is a cochain map. -/
private def totalHead (K : Grid.{0,u} R) : Total K ⟶ K.X 0 where
  f n := projection K 0 n n
  comm' i j h := by
    obtain rfl : j = i+1 := h.symm
    simpa using (linear_differential K 0 (i+1) i (by omega)).symm

private theorem totalHead_injective (K : Grid.{0,u} R) (n : ℕ) (hn : 0 < n)
    (exactColumns : ∀ i j, j < n →
      ∀ v : (K.X i).X j, (K.X i).d j (j+1) v = 0 →
        ∃ b, (K.X i).d (j-1) j b = v) :
    Function.Injective (homologyMap (totalHead K) n) := by
  apply (injective_iff_map_eq_zero (homologyMap (totalHead K) n).hom).mpr
  intro a ha
  let T := Total K
  let f := totalHead K
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (T.homologyπ n)).mp inferInstance a
  have hz : (K.X 0).homologyπ n (cyclesMap f n z) = 0 := by
    rw [← ModuleCat.comp_apply, ← homologyπ_naturality]
    exact ha
  have hprev : (ComplexShape.up ℕ).prev n = n-1 :=
    (ComplexShape.up ℕ).prev_eq' (by change n-1+1=n; omega)
  have hnext : (ComplexShape.up ℕ).next n = n+1 :=
    (ComplexShape.up ℕ).next_eq' rfl
  obtain ⟨v, hv⟩ := (cochain_boundary_iff (K.X 0) hprev hnext _).mp hz
  have hi : (K.X 0).iCycles n (cyclesMap f n z) = projection K 0 n n (T.iCycles n z) :=
    congrArg (fun k => k z) (cyclesMap_i f n)
  have hp : (K.X 0).d (n-1) n v = projection K 0 n n (T.iCycles n z) := hv.trans hi
  let w := liftPrevious K 0 n n (Nat.zero_add n) v
  have hw : projection K 0 n n (T.d (n-1) n w) = projection K 0 n n (T.iCycles n z) := by
    rw [previous_at_head K 0 n n (Nat.zero_add n), pow_zero, one_smul, hp]
  let y := T.iCycles n z - T.d (n-1) n w
  have hy : T.d n (n+1) y = 0 := by
    have h := congrArg (fun k => k z) (T.iCycles_d n (n+1))
    change T.d n (n+1) (T.iCycles n z) = 0 at h
    dsimp only [y]
    rw [map_sub, h, d_square_apply, sub_zero]
  have hs : VanishesBefore K n 1 y := by
    intro i j hij hi
    obtain rfl : i=0 := by omega
    obtain rfl : j=n := by omega
    dsimp only [y]
    rw [map_sub, hw, sub_self]
  obtain ⟨b, _, hb⟩ := total_boundary_from_columns K n 1
    (fun i j hij hi => exactColumns i j (by omega)) y hy hs
  apply (cochain_boundary_iff T hprev hnext z).2
  refine ⟨b+w, ?_⟩
  rw [map_add, hb]
  exact sub_add_cancel _ _

private theorem totalHead_lift (K : Grid.{0,u} R) (n : ℕ) (hn : 0 < n)
    (exactColumns : ∀ i j, j < n →
      ∀ v : (K.X i).X j, (K.X i).d j (j+1) v = 0 →
        ∃ b, (K.X i).d (j-1) j b = v)
    (a : (K.X 0).homology n) (ha : homologyMap (K.d 0 1) n a = 0) :
    ∃ t : (Total K).homology n, homologyMap (totalHead K) n t = a := by
  let V := K.X 0
  let W := K.X 1
  let f := K.d 0 1
  let T := Total K
  have hprev : (ComplexShape.up ℕ).prev n = n-1 :=
    (ComplexShape.up ℕ).prev_eq' (by change n-1+1=n; omega)
  have hnext : (ComplexShape.up ℕ).next n = n+1 := (ComplexShape.up ℕ).next_eq' rfl
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (V.homologyπ n)).mp inferInstance a
  have hz : W.homologyπ n (cyclesMap f n z) = 0 := by
    rw [← ModuleCat.comp_apply, ← homologyπ_naturality]
    exact ha
  obtain ⟨v, hv⟩ := (cochain_boundary_iff W hprev hnext _).mp hz
  have hi : W.iCycles n (cyclesMap f n z) = f.f n (V.iCycles n z) :=
    congrArg (fun k => k z) (cyclesMap_i f n)
  have hc : V.d n (n+1) (V.iCycles n z) = 0 :=
    congrArg (fun k => k z) (V.iCycles_d n (n+1))
  obtain ⟨x, hx, hhead⟩ := total_cocycle_of_compatible K n hn exactColumns _ hc v (hv.trans hi)
  let y := T.cyclesMk x (n+1) hnext hx
  refine ⟨T.homologyπ n y, ?_⟩
  change ((T.homologyπ n) ≫ homologyMap (totalHead K) n) y = V.homologyπ n z
  rw [homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (V.iCycles n)).mp inferInstance
  change (cyclesMap (totalHead K) n ≫ V.iCycles n) y = _
  rw [cyclesMap_i, ModuleCat.comp_apply]
  have hiy : T.iCycles n y = x := T.i_cyclesMk _ _ _ _
  change projection K 0 n n (T.iCycles n y) = _
  rw [hiy]
  exact hhead

end TotalComplex

section Coefficients

open P202Specs.CellularDegrees P202Specs.SpheresDisks
open P202.Homology.DiskBridge (relativeTransport ordinaryTransport simplexTransport)
open scoped Simplicial
open private simplexBoundaryLift from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData
open private absolute_ext pullback_simplexValue abMap inducedCoefficientMap_natural
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology

private abbrev intToReal : ℤ →+ ℝ := Int.castAddHom ℝ

private def eulerCochainMap (R : Type) [CommRing R] (B : RealBundleAtlas d ι E) :
    relativeCochains R R (bundlePair B) ⟶ ordinaryCochains R R (TopCat.of M) :=
  relativeToAbsolute R R (bundlePair B) ≫ (ordinaryCochainFunctor R R).map (zeroSection B).op

private lemma eulerCochainMap_value (R : Type) [CommRing R] (B : RealBundleAtlas d ι E)
    (n : ℕ) (a : (relativeCochains R R (bundlePair B)).X (n : ℤ))
    (s : Simplex (TopCat.of M) n) :
    simplexValue (TopCat.of M) n ((eulerCochainMap R B).f (n : ℤ) a) s =
      relativeSimplexValue (bundlePair B) n a ((TopCat.toSSet.map (zeroSection B)).app _ s) := by
  rw [eulerCochainMap, HomologicalComplex.comp_f, ModuleCat.comp_apply, pullback_simplexValue]
  exact (P202.CohomologyPairs.quotient_identification R R (bundlePair B) n a _).symm

private theorem euler_coefficientExtension (B : RealBundleAtlas d ι E)
    (C : CoefficientMaps.{0,u} intToReal) (t : Relative ℤ (bundlePair B) d) :
    eulerClass ℝ B (relativeCoefficientMap intToReal C (bundlePair B) d t) =
      absoluteCoefficientMap intToReal C (TopCat.of M) d (eulerClass ℤ B t) := by
  have h : C.relative (bundlePair B) ≫ abMap (eulerCochainMap ℝ B) =
      abMap (eulerCochainMap ℤ B) ≫ C.absolute (TopCat.of M) := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | ofNat n =>
      ext a : 2
      apply absolute_ext
      intro s
      change simplexValue (TopCat.of M) n ((eulerCochainMap ℝ B).f (n : ℤ)
          ((C.relative (bundlePair B)).f (n : ℤ) a)) s =
        simplexValue (TopCat.of M) n ((C.absolute (TopCat.of M)).f (n : ℤ)
          ((eulerCochainMap ℤ B).f (n : ℤ) a)) s
      rw [eulerCochainMap_value, C.relative_value, C.absolute_value, eulerCochainMap_value]
    | negSucc n =>
      apply ((forget₂ (ModuleCat.{u} ℤ) Ab).map_isZero
        ((P202.CohomologyPairs.negative ℤ ℤ).2 (bundlePair B) (Int.negSucc n) (by omega)).1).eq_of_src
  have he (R : Type) [CommRing R] (v : Relative R (bundlePair B) d) :
      homologyMap (eulerCochainMap R B) (d : ℤ) v = eulerClass R B v := by
    rw [eulerCochainMap, homologyMap_comp]
    rfl
  have hh := inducedCoefficientMap_natural _ _ _ _ h (d : ℤ) t
  simpa only [he, relativeCoefficientMap, absoluteCoefficientMap] using hh

private def transportedSimplex {P : Pair.{u}} (n : ℕ) (f : liftedSimplex.{u} n ⟶ P) :
    Simplex P.space n :=
  (TopCat.toSSet.map f.map).app (op ⦋n⦌)
    (simplexTransport Homeomorph.ulift.symm n (affineSimplex n))

/-- The specified fibre generator is carried by one singular simplex with
coefficient one, including the transport to the universe of the total space. -/
private theorem simplexClass_map (R : Type) [CommRing R]
    {P : Pair.{u}} (n : ℕ) (f : liftedSimplex.{u} n ⟶ P) :
    ∃ h : (ordinary R R P).d (n : ℤ) ((n : ℤ) - 1)
      (relativeSimplexChain R R P n (transportedSimplex n f) 1) = 0,
    (relativeHomologyFunctor R R (n : ℤ)).map f (simplexClass R n) =
      classOf R (ordinary R R P) (n : ℤ) _ h := by
  let e := relativeTransport R R (Q := liftedSimplex.{u} n)
    Homeomorph.ulift.symm (simplexBoundaryLift n) (fun _ => rfl)
  let F := e.hom ≫ relativeMap (ordinaryFunctor R R) f
  let x := relativeAffineChain R (ULift.{u} R) n ⟨1⟩
  have hx : (ordinary R (ULift.{u} R) (simplexPair n)).d (n : ℤ) ((n : ℤ) - 1) x = 0 :=
    P202.SpheresDisks.relativeAffineChain_cycle _ _ _ _
  have ht : e.hom.f (n : ℤ) x = relativeSimplexChain R R (liftedSimplex.{u} n) n
      (simplexTransport Homeomorph.ulift.symm n (affineSimplex n)) 1 := by
    have hp : projection (ordinaryFunctor R (ULift.{u} R)) (simplexPair n) ≫ e.hom =
        (ordinaryTransport R R Homeomorph.ulift.symm).hom ≫
          projection (ordinaryFunctor R R) (liftedSimplex.{u} n) :=
      Limits.cokernel.π_desc _ _ _
    have hh := congrArg (fun k => k.f (n : ℤ)
      (affineChainZ R (ULift.{u} R) n ⟨1⟩)) hp
    change e.hom.f (n : ℤ) x = (projection (ordinaryFunctor R R) (liftedSimplex.{u} n)).f
      (n : ℤ) ((ordinaryTransport R R Homeomorph.ulift.symm).hom.f
        (n : ℤ) (simplexChainZ R (ULift.{u} R) (simplexPair n).space n
          (affineSimplex n) ⟨1⟩)) at hh
    rw [hh, P202.Homology.CellularDegrees.ordinaryTransport_simplexChainZ]
    rfl
  have hF : F.f (n : ℤ) x = relativeSimplexChain R R P n (transportedSimplex n f) 1 := by
    change (relativeMap (ordinaryFunctor R R) f).f (n : ℤ) (e.hom.f (n : ℤ) x) = _
    rw [ht, P202.Homology.CellularDegrees.relativeSimplexChain_map]
    rfl
  have hc : (ordinary R R P).d (n : ℤ) ((n : ℤ) - 1) (F.f (n : ℤ) x) = 0 := by
    change (F.f (n : ℤ) ≫ (ordinary R R P).d (n : ℤ) ((n : ℤ) - 1)) x = 0
    rw [F.comm, ModuleCat.comp_apply, hx, map_zero]
  refine ⟨hF ▸ hc, ?_⟩
  change homologyMap (relativeMap (ordinaryFunctor R R) f) (n : ℤ)
    (homologyMap e.hom (n : ℤ) (P202.SpheresDisks.affineClassLinear R _ n ⟨1⟩)) = _
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, P202.SpheresDisks.affineClassLinear_apply]
  change homologyMap F (n : ℤ) (P202Specs.MayerVietoris.classOf _ _ x hx) = _
  rw [P202.MayerVietoris.classOf_map F _ _ hx hc]
  generalize relativeSimplexChain R R P n (transportedSimplex n f) 1 = c at *
  cases hF
  rfl

private theorem evaluate_simplexClass (R : Type) [CommRing R]
    {P : Pair.{u}} (n : ℕ) (f : liftedSimplex.{u} n ⟶ P)
    (a : (relativeCochains R R P).cycles (n : ℤ)) :
    relativeEval R P n ((relativeCochains R R P).homologyπ n a)
      ((relativeHomologyFunctor R R (n : ℤ)).map f (simplexClass R n)) =
      relativeSimplexValue P n ((relativeCochains R R P).iCycles n a) (transportedSimplex n f) := by
  obtain ⟨hz, hz'⟩ := simplexClass_map R n f
  rw [hz']
  let C := ordinary R R P
  let D := dualChain R R C
  let s := transportedSimplex n f
  let c := relativeSimplexChain R R P n s 1
  let z := C.cyclesMk c (n-1) ((ComplexShape.down ℤ).next_eq' (by simp)) hz
  let za := (D.sc n).moduleCatCyclesIso.hom a
  let zz := (C.sc n).moduleCatCyclesIso.hom z
  have ha := P202.UniversalCoefficientsCohomology.cycleClass_eq R D n za
  have hc := P202.UniversalCoefficientsCohomology.cycleClass_eq R C n zz
  simp only [za, zz, Iso.hom_inv_id_apply] at ha hc
  change evaluation R R C n (D.homologyπ n a) (C.homologyπ n z) = _
  rw [← ha, ← hc]
  refine (P202.UniversalCoefficientsCohomology.evaluation_formula R R C (n : ℤ) za zz).trans ?_
  change (show C.X (n : ℤ) →ₗ[R] R from za.val) zz.val = _
  have hza : za.val = D.iCycles n a :=
    congrArg (fun k => k a) ((D.sc n).moduleCatCyclesIso_hom_i)
  have hzz : zz.val = c :=
    (congrArg (fun k => k z) ((C.sc n).moduleCatCyclesIso_hom_i)).trans (C.i_cyclesMk _ _ _ _)
  rw [hza, hzz]
  exact (P202.CohomologyPairs.quotient_identification R R P n (D.iCycles n a) _).symm

private lemma forgetHomologyπ (R : Type) [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (asAb R K).homologyπ n ≫ (homologyAbIso R K n).hom =
      ((K.sc n).mapCyclesIso (forget₂ _ Ab)).hom ≫ (forget₂ _ Ab).map (K.homologyπ n) := by
  let S := K.sc n
  let U := forget₂ (ModuleCat.{u} R) Ab.{u}
  let h := S.leftHomologyData
  change (S.map U).homologyπ ≫ (S.mapHomologyIso U).hom =
    (S.mapCyclesIso U).hom ≫ U.map S.homologyπ
  rw [h.mapHomologyIso_eq U, h.mapCyclesIso_eq U]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    (h.map U).homologyπ_comp_homologyIso_hom_assoc, ← U.map_comp]
  rw [← h.π_comp_homologyIso_inv]
  rfl

private lemma coefficientRepresentative (P : Pair.{u}) (C : CoefficientMaps.{0,u} intToReal)
    (n : ℤ) (a : (relativeCochains ℤ ℤ P).cycles n) :
    ∃ b : (relativeCochains ℝ ℝ P).cycles n,
      (relativeCochains ℝ ℝ P).homologyπ n b =
        relativeCoefficientMap intToReal C P n ((relativeCochains ℤ ℤ P).homologyπ n a) ∧
      (relativeCochains ℝ ℝ P).iCycles n b = (C.relative P).f n ((relativeCochains ℤ ℤ P).iCycles n a) := by
  let K := relativeCochains ℤ ℤ P
  let L := relativeCochains ℝ ℝ P
  let ae := (K.sc n).mapCyclesIso (forget₂ _ Ab)
  let be := (L.sc n).mapCyclesIso (forget₂ _ Ab)
  let x := ae.inv a
  let y := cyclesMap (C.relative P) n x
  let b := be.hom y
  have ha : ae.hom x = a := Iso.inv_hom_id_apply ae a
  refine ⟨b, ?_, ?_⟩
  · have h₁ := congrArg (fun k => k x) (forgetHomologyπ ℤ K n)
    have h₂ := congrArg (fun k => k y) (forgetHomologyπ ℝ L n)
    change (homologyAbIso ℤ K n).hom ((asAb ℤ K).homologyπ n x) = K.homologyπ n (ae.hom x) at h₁
    change (homologyAbIso ℝ L n).hom ((asAb ℝ L).homologyπ n y) = L.homologyπ n b at h₂
    rw [ha] at h₁
    rw [← h₂]
    change _ = (homologyAbIso ℝ L n).hom
      (homologyMap (C.relative P) n ((homologyAbIso ℤ K n).inv (K.homologyπ n a)))
    rw [← h₁, Iso.hom_inv_id_apply]
    exact congrArg (fun k => (homologyAbIso ℝ L n).hom (k x)) (homologyπ_naturality (C.relative P) n).symm
  · have h₁ := congrArg (fun k => k x) ((K.sc n).mapCyclesIso_hom_iCycles (forget₂ _ Ab))
    have h₂ := congrArg (fun k => k y) ((L.sc n).mapCyclesIso_hom_iCycles (forget₂ _ Ab))
    change K.iCycles n (ae.hom x) = (asAb ℤ K).iCycles n x at h₁
    change L.iCycles n b = (asAb ℝ L).iCycles n y at h₂
    rw [ha] at h₁
    rw [h₂, h₁]
    exact congrArg (fun k => k x) (cyclesMap_i (C.relative P) n)

theorem coefficientExtension : coefficientExtension_type.{u,v} := by
  intro M _ ι d E _ _ _ B hd o C t ht
  refine ⟨?_, euler_coefficientExtension B C t⟩
  intro p b hb
  let P := bundlePair B
  let K := relativeCochains ℤ ℤ P
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (d : ℤ))).mp inferInstance t
  obtain ⟨a', h', hval⟩ := coefficientRepresentative P C (d : ℤ) a
  have hv := ht p b hb
  change relativeEval ℤ P d (K.homologyπ (d : ℤ) a)
    ((relativeHomologyFunctor ℤ ℤ (d : ℤ)).map (fiberSimplex B p b) (simplexClass ℤ d)) = 1 at hv
  rw [evaluate_simplexClass] at hv
  change relativeEval ℝ P d (relativeCoefficientMap intToReal C P d (K.homologyπ (d : ℤ) a))
    ((relativeHomologyFunctor ℝ ℝ (d : ℤ)).map (fiberSimplex B p b) (simplexClass ℝ d)) = 1
  rw [← h', evaluate_simplexClass, hval, C.relative_value, hv]
  exact Int.cast_one

end Coefficients


section NonnegativeRestriction

open ComplexShape (up embeddingUpNat)

variable {R : Type} [CommRing R]

private def nonnegativeHomologyIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    (K.restriction embeddingUpNat).homology (n+1) ≅ K.homology ((n+1 : ℕ) : ℤ) :=
  K.restrictionHomologyIso embeddingUpNat n (n+1) (n+2)
    ((up ℕ).prev_eq' rfl) ((up ℕ).next_eq' rfl) rfl rfl rfl
    ((up ℤ).prev_eq' (by change (n : ℤ)+1 = ((n+1 : ℕ) : ℤ); omega))
    ((up ℤ).next_eq' (by change ((n+1 : ℕ) : ℤ)+1 = ((n+2 : ℕ) : ℤ); omega))

private theorem nonnegativeHomologyIso_natural
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) (n : ℕ) :
    homologyMap (restrictionMap f embeddingUpNat) (n+1) ≫ (nonnegativeHomologyIso L n).hom =
      (nonnegativeHomologyIso K n).hom ≫ homologyMap f (embeddingUpNat.f (n+1)) := by
  dsimp only [nonnegativeHomologyIso]
  rw [← cancel_epi ((K.restriction embeddingUpNat).homologyπ (n+1)),
    homologyπ_naturality_assoc, homologyπ_restrictionHomologyIso_hom,
    homologyπ_restrictionHomologyIso_hom_assoc, homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  apply congrArg (fun k => k ≫ L.homologyπ (embeddingUpNat.f (n+1)))
  apply (cancel_mono (L.iCycles (embeddingUpNat.f (n+1)))).mp
  simp only [Category.assoc, restrictionCyclesIso_hom_iCycles, restrictionXIso,
    eqToIso_refl, Iso.refl_hom, Category.comp_id]
  rw [cyclesMap_i, cyclesMap_i, ← Category.assoc, restrictionCyclesIso_hom_iCycles]
  simp [restrictionXIso]

private def dropExtension (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    (K.extend embeddingUpNat).restriction embeddingUpNat ≅ K :=
  Hom.isoOfComponents (fun n => K.extendXIso embeddingUpNat rfl) (by
    intro i j _
    change _ ≫ K.d i j = (K.extend embeddingUpNat).d (embeddingUpNat.f i) (embeddingUpNat.f j) ≫ _
    rw [K.extend_d_eq embeddingUpNat rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

end NonnegativeRestriction

section CoverColumns

open Geo0702.CoverComplex.Spec
open P202Specs.SmallChainHomology
open private vertical_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

variable {R : Type} [CommRing R] {J : Type z} [LinearOrder J] {P : Pair.{u}}
  (U : OpenCover P.space J)

private def localCoordinates (S : Set P.space) (q : ℕ) :
    (relativeCochains R R (pairOn P S)).X (q : ℤ) ≃ₗ[R] Local R P S q :=
  (Geo0702.CoverComplex.localComparison R P S).choose q

private theorem localCoordinates_d {p q : ℕ}
    (a : ∀ t : Tuple J p, (relativeCochains R R (pairOn P (intersection U t))).X (q : ℤ)) :
    vertical R U p q (fun t => localCoordinates (intersection U t) q (a t)) =
      fun t => localCoordinates (intersection U t) (q+1)
        ((relativeCochains R R (pairOn P (intersection U t))).d (q : ℤ) ((q+1 : ℕ) : ℤ) (a t)) := by
  funext t
  apply Subtype.ext
  funext s
  rw [vertical_apply]
  exact ((Geo0702.CoverComplex.localComparison R P (intersection U t)).choose_spec.2 q (a t) s).symm

/-- A product column is exact in a degree where each intersection has
vanishing relative cohomology. -/
private theorem column_boundaries (p q : ℕ)
    (hzero : ∀ t : Tuple J p, Limits.IsZero (Relative R (pairOn P (intersection U t)) q))
    (x : C R P U p q) (hx : vertical R U p q x = 0) :
    ∃ b : C R P U p (q-1),
      (Geo0702.CoverComplex.column R U p).d (q-1) q b = x := by
  let A := fun t : Tuple J p => relativeCochains R R (pairOn P (intersection U t))
  let a := fun t => (localCoordinates (intersection U t) q).symm (x t)
  have ha : (fun t => localCoordinates (intersection U t) q (a t)) = x := by
    funext t
    exact LinearEquiv.apply_symm_apply _ _
  have hd (t : Tuple J p) : (A t).d (q : ℤ) ((q+1 : ℕ) : ℤ) (a t) = 0 := by
    apply (localCoordinates (R := R) (intersection U t) (q+1)).injective
    have h := congrFun (localCoordinates_d U a) t
    rw [ha, hx] at h
    exact h.symm.trans (map_zero _).symm
  have boundary (t : Tuple J p) :
      ∃ b : (A t).X ((q : ℤ)-1), (A t).d ((q : ℤ)-1) (q : ℤ) b = a t := by
    let S := (A t).sc' ((q : ℤ)-1) (q : ℤ) ((q+1 : ℕ) : ℤ)
    have e := (A t).homologyIsoSc' ((q : ℤ)-1) (q : ℤ) ((q+1 : ℕ) : ℤ)
      ((ComplexShape.up ℤ).prev_eq' (by simp [ComplexShape.up]))
      ((ComplexShape.up ℤ).next_eq' (by simp [ComplexShape.up]))
    have hS : S.Exact := S.exact_iff_isZero_homology.mpr (e.isZero_iff.mp (hzero t))
    exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS (a t)).mp (hd t)
  cases q with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    have hz : x = 0 := by
      rw [← ha]
      funext t
      obtain ⟨b, hb⟩ := boundary t
      have h : (A t).d (-1) 0 b = 0 := by
        have hz := ((P202.CohomologyPairs.negative R R).2 (pairOn P (intersection U t)) (-1) (by omega)).1
        rw [show b = 0 from (ModuleCat.subsingleton_of_isZero hz).elim _ _, map_zero]
      change (A t).d (-1) 0 b = a t at hb
      change localCoordinates (intersection U t) 0 (a t) = 0
      rw [← hb, h, map_zero]
    exact hz.symm
  | succ n =>
    have ex (t : Tuple J p) : ∃ b : (A t).X (n : ℤ),
        (A t).d (n : ℤ) ((n+1 : ℕ) : ℤ) b = a t := by
      have h : ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      have H := boundary t
      rw [h] at H
      exact H
    choose b hb using ex
    refine ⟨fun t => localCoordinates (intersection U t) n (b t), ?_⟩
    change (Geo0702.CoverComplex.column R U p).d n (n+1) _ = x
    simp only [Geo0702.CoverComplex.column, CochainComplex.of_d]
    change vertical R U p n _ = x
    rw [localCoordinates_d]
    refine Eq.trans ?_ ha
    funext t
    exact congrArg (localCoordinates (intersection U t) (n+1)) (hb t)

private theorem coverLocalCohomology_below (B : RealBundleAtlas d ι E)
    (V : TrivializingGoodCover B J) (hd : 0 < d) (p : ℕ)
    (t : Tuple J p) (q : ℤ) (hq : q < d) :
    Limits.IsZero (Relative R (pairOn (bundlePair B) (intersection (totalCover B V) t)) q) := by
  let S := ⋂ k : Fin (p+1), V.cover.sets (t k)
  have heq : intersection (totalCover B V) t = project B ⁻¹' S := by
    ext x
    simp [intersection, totalCover, S]
  rw [heq]
  change Limits.IsZero (Relative R (localPair B S) q)
  apply localCohomology_below R B (V.chart (t 0)) (V.chart_linear (t 0)) _ hd q hq
  rw [V.chart_baseSet]
  exact Set.iInter_subset _ 0

private theorem coverColumns_exact_below (B : RealBundleAtlas d ι E)
    (V : TrivializingGoodCover B J) (hd : 0 < d) (p q : ℕ) (hq : q < d)
    (x : ((Geo0702.CoverComplex.coverBicomplex R (totalCover B V)).X p).X q)
    (hx : ((Geo0702.CoverComplex.coverBicomplex R (totalCover B V)).X p).d q (q+1) x = 0) :
    ∃ b, ((Geo0702.CoverComplex.coverBicomplex R (totalCover B V)).X p).d (q-1) q b = x := by
  change (Geo0702.CoverComplex.column R (totalCover B V) p).d q (q+1) x = 0 at hx
  simp only [Geo0702.CoverComplex.column, CochainComplex.of_d] at hx
  exact column_boundaries (totalCover B V) p q
    (fun t => coverLocalCohomology_below B V hd p t q (by exact_mod_cast hq)) x hx


open Geo0702.Augmentation.Spec (liftedRelative)
open ComplexShape (embeddingUpNat)

private def columnToLocal {p : ℕ} (t : Tuple J p) :
    Geo0702.CoverComplex.column R U p ⟶
      (liftedRelative.{0,z,u} R (pairOn P (intersection U t))).restriction embeddingUpNat where
  f q := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((localCoordinates (intersection U t) q).symm.toLinearMap.comp (LinearMap.proj t)))
  comm' i j h := by
    obtain rfl : j=i+1 := h.symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    simp only [Geo0702.CoverComplex.column, CochainComplex.of_d]
    change ULift.up ((relativeCochains R R (pairOn P (intersection U t))).d (i : ℤ)
        ((i+1 : ℕ) : ℤ) ((localCoordinates (intersection U t) i).symm (a t))) =
      ULift.up ((localCoordinates (intersection U t) (i+1)).symm ((vertical R U p i a) t))
    congr 1
    apply (localCoordinates (intersection U t) (i+1)).injective
    rw [LinearEquiv.apply_symm_apply]
    have hd := congrFun (localCoordinates_d U (fun t' =>
      (localCoordinates (intersection U t') i).symm (a t'))) t
    simpa only [LinearEquiv.apply_symm_apply] using hd.symm

private def includePair (P : Pair.{u}) {S T : Set P.space} (h : S ⊆ T) :
    pairOn P S ⟶ pairOn P T where
  map := TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩
  mapsTo := fun _ hx => hx

private def includeTotal (P : Pair.{u}) (S : Set P.space) : pairOn P S ⟶ P where
  map := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo := fun _ h => h

private lemma localCoordinates_value (S : Set P.space) (q : ℕ)
    (a : (relativeCochains R R (pairOn P S)).X (q : ℤ))
    (s : Simplex (pairOn P S).space q) :
    (localCoordinates S q a).1 (simplexInclusion P S q s) =
      relativeSimplexValue (pairOn P S) q a s :=
  (Geo0702.CoverComplex.localComparison R P S).choose_spec.1 q a s

open private relativeValue_pullback from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmallCochains

open Geo0702.CoverComparison.Spec (lift liftCochain Tot Relative extendComponent)

private abbrev natRelative (R : Type) [CommRing R] (P : Pair.{u}) :=
  (liftedRelative.{0,z,u} R P).restriction embeddingUpNat

private def natRelativeIso (R : Type) [CommRing R] (P : Pair.{u}) (n : ℕ) :
    (lift.{0,z,u} R).obj (Geo0702.Cohomology.Spec.Relative R P ((n+1 : ℕ) : ℤ)) ≅
      (natRelative.{u,z} R P).homology (n+1) :=
  (((relativeCochains R R P).sc ((n+1 : ℕ) : ℤ)).mapHomologyIso
    (lift.{0,z,u} R)).symm ≪≫ (nonnegativeHomologyIso (liftedRelative.{0,z,u} R P) n).symm

private theorem natRelativeIso_natural {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ) :
    (lift.{0,z,u} R).map ((relativeCohomologyFunctor R R ((n+1 : ℕ) : ℤ)).map f.op) ≫
        (natRelativeIso.{u,z} R P n).hom =
      (natRelativeIso.{u,z} R Q n).hom ≫ homologyMap
        (restrictionMap ((liftCochain.{0,z,u} R).map ((relativeCochainFunctor R R).map f.op))
          embeddingUpNat) (n+1) := by
  let φ := (relativeCochainFunctor R R).map f.op
  let ψ := (liftCochain.{0,z,u} R).map φ
  let i := ((n+1 : ℕ) : ℤ)
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ _ i).map φ) (lift.{0,z,u} R)
  simp only [natRelativeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  apply (cancel_mono (nonnegativeHomologyIso (liftedRelative.{0,z,u} R P) n).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [nonnegativeHomologyIso_natural, Iso.inv_hom_id_assoc]
  apply (cancel_mono (((relativeCochains R R P).sc i).mapHomologyIso (lift.{0,z,u} R)).hom).mp
  simp only [Category.assoc]
  change _ = _ ≫ homologyMap ψ i ≫ _
  change homologyMap ψ i ≫ (((relativeCochains R R P).sc i).mapHomologyIso
      (lift.{0,z,u} R)).hom =
    (((relativeCochains R R Q).sc i).mapHomologyIso (lift.{0,z,u} R)).hom ≫
      (lift.{0,z,u} R).map (homologyMap φ i) at h
  rw [h, Iso.inv_hom_id_assoc]
  change (lift.{0,z,u} R).map (homologyMap φ i) ≫
    (((relativeCochains R R P).sc i).mapHomologyIso (lift.{0,z,u} R)).inv ≫
      (((relativeCochains R R P).sc i).mapHomologyIso (lift.{0,z,u} R)).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]

private lemma localCoordinates_restrict {S T : Set P.space} (h : S ⊆ T) (q : ℕ)
    (a : (relativeCochains R R (pairOn P T)).X (q : ℤ))
    (s : LocalSimplex P S q) :
    (localCoordinates S q (((relativeCochainFunctor R R).map (includePair P h).op).f (q : ℤ) a)).1 s =
      (localCoordinates T q a).1 ⟨s.1, s.2.trans h⟩ := by
  obtain ⟨σ, rfl⟩ := (Geo0702.CoverComplex.localSimplexEquiv P S q).surjective s
  dsimp only [Geo0702.CoverComplex.localSimplexEquiv, Equiv.coe_fn_mk]
  rw [localCoordinates_value, relativeValue_pullback]
  have he : simplexInclusion P T q (mapSimplex (includePair P h).map σ) =
      ⟨(simplexInclusion P S q σ).1, (simplexInclusion P S q σ).2.trans h⟩ := by
    apply Subtype.ext
    change (TopCat.toSSet.map (includeTotal P T).map).app _
      ((TopCat.toSSet.map (includePair P h).map).app _ σ) =
        (TopCat.toSSet.map (includeTotal P S).map).app _ σ
    rw [← types_comp_apply, ← NatTrans.comp_app, ← Functor.map_comp]
    rfl
  rw [← he, localCoordinates_value]

open private coverGrid from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Augmentation
open private projection projection_inclusion_same from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison

private def coverComparisonNat
    (D : Geo0702.CoverComparison.Spec.Relative (coverGrid R U)) :
    natRelative.{u,z} R P ⟶ Tot (coverGrid R U) :=
  restrictionMap D.comparison embeddingUpNat ≫ (dropExtension _).hom

private lemma coverComparisonNat_isIso
    (D : Geo0702.CoverComparison.Spec.Relative (coverGrid R U)) (n : ℕ) :
    IsIso (homologyMap (coverComparisonNat U D) (n+1)) := by
  haveI : IsIso (homologyMap D.comparison ((n+1 : ℕ) : ℤ)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (D.quasiIso.quasiIsoAt _)
  let F := homologyMap (restrictionMap D.comparison embeddingUpNat) (n+1)
  have h : F ≫ (nonnegativeHomologyIso _ n).hom =
      (nonnegativeHomologyIso _ n).hom ≫ homologyMap D.comparison ((n+1 : ℕ) : ℤ) :=
    nonnegativeHomologyIso_natural D.comparison n
  haveI : IsIso (F ≫ (nonnegativeHomologyIso _ n).hom) := by rw [h]; infer_instance
  haveI : IsIso F := IsIso.of_isIso_comp_right F (nonnegativeHomologyIso _ n).hom
  rw [coverComparisonNat, homologyMap_comp]
  infer_instance

private lemma coverComparisonNat_restrict (D : Geo0702.CoverComparison.Spec.Relative (coverGrid R U))
    (t : Tuple J 0) :
    coverComparisonNat U D ≫ totalHead (coverGrid R U).grid ≫ columnToLocal U t =
      restrictionMap ((liftCochain.{0,z,u} R).map ((relativeCochainFunctor R R).map
        (includeTotal P (intersection U t)).op)) embeddingUpNat := by
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨b, hb, hv⟩ := D.values q a
  have he : ((coverComparisonNat U D).f q) a =
      ((coverGrid R U).grid.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) b := hv
  have hh : projection (coverGrid R U).grid 0 q q (((coverComparisonNat U D).f q) a) = b := by
    rw [he]
    exact projection_inclusion_same _ _ _ _ _ _
  change ULift.up ((localCoordinates (intersection U t) q).symm
    (projection (coverGrid R U).grid 0 q q ((coverComparisonNat U D).f q a) t)) =
    ULift.up (((relativeCochainFunctor R R).map (includeTotal P (intersection U t)).op).f (q : ℤ) a.down)
  rw [hh]
  congr 1
  apply (localCoordinates (intersection U t) q).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  funext s
  obtain ⟨σ, rfl⟩ := (Geo0702.CoverComplex.localSimplexEquiv P (intersection U t) q).surjective s
  dsimp only [Geo0702.CoverComplex.localSimplexEquiv, Equiv.coe_fn_mk]
  rw [localCoordinates_value, relativeValue_pullback, hb]
  rfl

private lemma columnToLocal_detects (p n : ℕ)
    {a b : (Geo0702.CoverComplex.column R U p).homology (n+1)}
    (h : ∀ t : Tuple J p, homologyMap (columnToLocal U t) (n+1) a =
      homologyMap (columnToLocal U t) (n+1) b) : a = b := by
  let A := Geo0702.CoverComplex.column R U p
  let q := n+1
  have hzero (x : A.homology q) (hx : ∀ t, homologyMap (columnToLocal U t) q x = 0) : x = 0 := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ q)).mp inferInstance x
    let a := A.iCycles q z
    have pre : (ComplexShape.up ℕ).prev q = n := (ComplexShape.up ℕ).prev_eq' rfl
    have nxt : (ComplexShape.up ℕ).next q = q+1 := (ComplexShape.up ℕ).next_eq' rfl
    have ht (t : Tuple J p) :
        ∃ w : (relativeCochains R R (pairOn P (intersection U t))).X (n : ℤ),
          (relativeCochains R R (pairOn P (intersection U t))).d (n : ℤ) (q : ℤ) w =
            (localCoordinates (intersection U t) q).symm (a t) := by
      let f := columnToLocal (R := R) U t
      let B := natRelative.{u,z} R (pairOn P (intersection U t))
      let z' := cyclesMap f q z
      have hz' : B.homologyπ q z' = 0 := by
        change (cyclesMap f q ≫ B.homologyπ q) z = 0
        rw [← homologyπ_naturality, ModuleCat.comp_apply]
        exact hx t
      obtain ⟨w, hw⟩ := (cochain_boundary_iff B pre nxt z').mp hz'
      have hh : B.d n q w = f.f q a :=
        hw.trans (congrArg (fun k => k z) (cyclesMap_i f q))
      have he := congrArg ULift.down hh
      change (relativeCochains R R (pairOn P (intersection U t))).d (n : ℤ) (q : ℤ) w.down =
        (localCoordinates (intersection U t) q).symm (a t) at he
      exact ⟨w.down, he⟩
    choose w hw using ht
    apply (cochain_boundary_iff A pre nxt z).2
    refine ⟨fun t => localCoordinates (intersection U t) n (w t), ?_⟩
    change A.d n (n+1) _ = a
    simp only [A, Geo0702.CoverComplex.column, CochainComplex.of_d]
    change vertical R U p n _ = a
    rw [localCoordinates_d]
    funext t
    rw [hw t, LinearEquiv.apply_symm_apply]
  apply sub_eq_zero.mp
  apply hzero
  intro t
  rw [map_sub, h t, sub_self]

private lemma columnToLocal_realizes (p n : ℕ)
    (c : ∀ t : Tuple J p, (natRelative.{u,z} R (pairOn P (intersection U t))).homology (n+1)) :
    ∃ a : (Geo0702.CoverComplex.column R U p).homology (n+1),
      ∀ t : Tuple J p, homologyMap (columnToLocal U t) (n+1) a = c t := by
  let A := Geo0702.CoverComplex.column R U p
  let L := fun t : Tuple J p => natRelative.{u,z} R (pairOn P (intersection U t))
  let q := n+1
  have hsurj (t : Tuple J p) : ∃ a : (L t).cycles q, (L t).homologyπ q a = c t :=
    (ModuleCat.epi_iff_surjective ((L t).homologyπ q)).mp inferInstance (c t)
  choose a ha using hsurj
  let x := fun t => ((L t).iCycles q (a t)).down
  let b := fun t => localCoordinates (intersection U t) q (x t)
  have hx (t : Tuple J p) : (relativeCochains R R (pairOn P (intersection U t))).d
      (q : ℤ) ((q+1 : ℕ) : ℤ) (x t) = 0 := by
    have h := congrArg (fun k => (k (a t)).down) ((L t).iCycles_d q (q+1))
    exact h
  have hb : A.d q (q+1) b = 0 := by
    simp only [A, Geo0702.CoverComplex.column, CochainComplex.of_d]
    change vertical R U p q b = 0
    rw [localCoordinates_d U x]
    funext t
    rw [hx t, map_zero]
    rfl
  let z := A.cyclesMk b (q+1) ((ComplexShape.up ℕ).next_eq' rfl) hb
  refine ⟨A.homologyπ q z, ?_⟩
  intro t
  let f := columnToLocal (R := R) U t
  change (A.homologyπ q ≫ homologyMap f q) z = c t
  rw [homologyπ_naturality, ModuleCat.comp_apply, ← ha t]
  congr 1
  apply (ModuleCat.mono_iff_injective ((L t).iCycles q)).mp inferInstance
  change (cyclesMap f q ≫ (L t).iCycles q) z = _
  rw [cyclesMap_i, ModuleCat.comp_apply]
  have hiz : A.iCycles q z = b := A.i_cyclesMk _ _ _ _
  rw [hiz]
  change ULift.up ((localCoordinates (intersection U t) q).symm (b t)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

open private horizontal_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

private theorem columnToLocal_horizontal (t : Tuple J 1) :
    Geo0702.CoverComplex.columnMap R U 0 ≫ columnToLocal U t =
      columnToLocal U (delete t 0) ≫ restrictionMap ((liftCochain.{0,z,u} R).map
        ((relativeCochainFunctor R R).map (includePair P
          (show intersection U t ⊆ intersection U (delete t 0) from
            fun _ hx => Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hx ((0 : Fin 2).succAbove k)))).op))
          embeddingUpNat
      -
      columnToLocal U (delete t 1) ≫ restrictionMap ((liftCochain.{0,z,u} R).map
        ((relativeCochainFunctor R R).map (includePair P
          (show intersection U t ⊆ intersection U (delete t 1) from
            fun _ hx => Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hx ((1 : Fin 2).succAbove k)))).op))
          embeddingUpNat := by
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  simp only [HomologicalComplex.comp_f, HomologicalComplex.sub_f_apply, ModuleCat.hom_sub,
    LinearMap.sub_apply]
  let aa := fun k : Tuple J 0 => (localCoordinates (intersection U k) q).symm (a k)
  have hs (j : Fin 2) : intersection U t ⊆ intersection U (delete t j) :=
    fun _ hx => Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hx (j.succAbove k))
  let r := fun j => ((relativeCochainFunctor R R).map (includePair P (hs j)).op).f (q : ℤ)
  change ULift.up ((localCoordinates (intersection U t) q).symm ((horizontal R U 0 q a) t)) =
    ULift.up (r 0 (aa (delete t 0))) - ULift.up (r 1 (aa (delete t 1)))
  change _ = ULift.up (r 0 (aa (delete t 0)) - r 1 (aa (delete t 1)))
  congr 1
  apply (localCoordinates (intersection U t) q).injective
  rw [LinearEquiv.apply_symm_apply, map_sub]
  apply Subtype.ext
  funext s
  change (horizontal R U 0 q a t).1 s =
    (localCoordinates (intersection U t) q (r 0 (aa (delete t 0)))).1 s -
      (localCoordinates (intersection U t) q (r 1 (aa (delete t 1)))).1 s
  rw [horizontal_apply, Fin.sum_univ_two]
  dsimp only [r]
  rw [localCoordinates_restrict, localCoordinates_restrict]
  dsimp only [aa]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp [sub_eq_add_neg]

private def faceInclusionPair (t : Tuple J 1) (j : Fin 2) :
    pairOn P (intersection U t) ⟶ pairOn P (intersection U (delete t j)) :=
  includePair P (fun _ hx => Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hx (j.succAbove k)))

private theorem coverEdge (n : ℕ)
    (exactColumns : ∀ i j, j < n+1 →
      ∀ x : ((coverGrid R U).grid.X i).X j, ((coverGrid R U).grid.X i).d j (j+1) x = 0 →
        ∃ b, ((coverGrid R U).grid.X i).d (j-1) j b = x)
    (c : ∀ t : Tuple J 0, Relative R (pairOn P (intersection U t)) ((n+1 : ℕ) : ℤ))
    (hc : ∀ t : Tuple J 1,
      relativePullback R (faceInclusionPair U t 0) ((n+1 : ℕ) : ℤ) (c (delete t 0)) =
      relativePullback R (faceInclusionPair U t 1) ((n+1 : ℕ) : ℤ) (c (delete t 1))) :
    ∃! a : Relative R P ((n+1 : ℕ) : ℤ), ∀ t : Tuple J 0,
      relativePullback R (includeTotal P (intersection U t)) ((n+1 : ℕ) : ℤ) a = c t := by
  classical
  let q := n+1
  let K := (coverGrid R U).grid
  let N := fun Q : Pair.{u} => natRelativeIso.{u,z} R Q n
  let D := Classical.choice (Geo0702.CoverComparison.relativeComparison R U (coverGrid R U))
  let G := coverComparisonNat U D
  let _ : IsIso (homologyMap G q) := coverComparisonNat_isIso U D n
  let g := (N P) ≪≫ asIso (homologyMap G q)
  let head := homologyMap (totalHead K) q
  let F := fun Q₁ Q₂ : Pair.{u} => fun f : Q₁ ⟶ Q₂ => restrictionMap
    ((liftCochain.{0,z,u} R).map ((relativeCochainFunctor R R).map f.op)) embeddingUpNat
  let localClass := fun t : Tuple J 0 => (N (pairOn P (intersection U t))).hom (ULift.up (c t))
  obtain ⟨a, ha⟩ := columnToLocal_realizes U 0 n localClass
  have eulerCompatible : homologyMap (K.d 0 1) q a = 0 := by
    apply columnToLocal_detects U 1 n
    intro t
    change (homologyMap (K.d 0 1) q ≫ homologyMap (columnToLocal U t) q) a = _
    rw [← homologyMap_comp]
    change homologyMap (Geo0702.CoverComplex.columnMap R U 0 ≫ columnToLocal U t) q a = _
    rw [columnToLocal_horizontal, homologyMap_sub]
    change homologyMap (columnToLocal U (delete t 0) ≫ F _ _ (faceInclusionPair U t 0)) q a -
      homologyMap (columnToLocal U (delete t 1) ≫ F _ _ (faceInclusionPair U t 1)) q a = _
    rw [homologyMap_comp, homologyMap_comp]
    simp only [ModuleCat.comp_apply, map_zero]
    change homologyMap (F _ _ (faceInclusionPair U t 0)) q
          (homologyMap (columnToLocal U (delete t 0)) (n+1) a) -
        homologyMap (F _ _ (faceInclusionPair U t 1)) q
          (homologyMap (columnToLocal U (delete t 1)) (n+1) a) = 0
    rw [ha, ha]
    apply sub_eq_zero.mpr
    have step (j : Fin 2) :
        homologyMap (F _ _ (faceInclusionPair U t j)) q (localClass (delete t j)) =
          (N (pairOn P (intersection U t))).hom (ULift.up
            (relativePullback R (faceInclusionPair U t j) (q : ℤ) (c (delete t j)))) := by
      have h := natRelativeIso_natural.{u,z} (R := R) (faceInclusionPair U t j) n
      exact (congrArg (fun k => k (ULift.up (c (delete t j)))) h).symm
    exact Eq.trans (step 0) (Eq.trans (congrArg (fun x =>
      (N (pairOn P (intersection U t))).hom (ULift.up x)) (hc t)) (step 1).symm)
  obtain ⟨y, hy⟩ := totalHead_lift K q (by omega) exactColumns a eulerCompatible
  have restriction (a₀ : Relative R P (q : ℤ)) (t : Tuple J 0) :
      homologyMap (columnToLocal U t) q (head (g.hom (ULift.up a₀))) =
        (N (pairOn P (intersection U t))).hom
          (ULift.up (relativePullback R (includeTotal P (intersection U t)) (q : ℤ) a₀)) := by
    have h := natRelativeIso_natural.{u,z} (R := R) (includeTotal P (intersection U t)) n
    have he := congrArg (fun k => k (ULift.up a₀)) h
    change _ = homologyMap (F _ _ (includeTotal P (intersection U t))) q ((N P).hom (ULift.up a₀)) at he
    dsimp only [F] at he
    rw [← coverComparisonNat_restrict U D, homologyMap_comp, homologyMap_comp] at he
    exact he.symm
  let b := (g.inv y).down
  have hby : g.hom (ULift.up b) = y := Iso.inv_hom_id_apply g y
  refine ⟨b, ?_, ?_⟩
  · intro t
    apply ULift.up_injective
    apply (ModuleCat.mono_iff_injective (N (pairOn P (intersection U t))).hom).mp inferInstance
    rw [← restriction, hby, hy]
    exact ha t
  · intro b' hb'
    apply ULift.up_injective
    apply (ModuleCat.mono_iff_injective g.hom).mp inferInstance
    apply totalHead_injective K q (by omega) exactColumns
    apply columnToLocal_detects U 0 n
    intro t
    rw [restriction, hb', hby, hy]
    exact (ha t).symm

private def pairOnIsoLocal (B : RealBundleAtlas d ι E)
    {A : Set (bundlePair B).space} {S : Set M} (h : A = project B ⁻¹' S) :
    pairOn (bundlePair B) A ≅ localPair B S :=
  pairIsoOfHomeomorph _ _ (Homeomorph.setCongr h) (fun _ => Iff.rfl)

private def singletonTuple (J : Type z) [LinearOrder J] (j : J) : Tuple J 0 :=
  OrderEmbedding.ofStrictMono (fun _ => j) (fun a b h => (not_lt_of_ge (by omega : b ≤ a) h).elim)

private def coverOverBase (B : RealBundleAtlas d ι E) (V : OpenCover (TopCat.of M) J) :
    OpenCover (bundlePair B).space J where
  sets j := project B ⁻¹' V.sets j
  isOpen j := (V.isOpen j).preimage (project_continuous B)
  covers x := V.covers (project B x)

private lemma coverOverBase_intersection_singleton (B : RealBundleAtlas d ι E)
    (V : OpenCover (TopCat.of M) J) (t : Tuple J 0) :
    intersection (coverOverBase B V) t = project B ⁻¹' V.sets (t 0) := by
  ext x
  simp [intersection, coverOverBase, Fin.forall_fin_one]

private lemma coverOverBase_intersection_pair (B : RealBundleAtlas d ι E)
    (V : OpenCover (TopCat.of M) J) (t : Tuple J 1) :
    intersection (coverOverBase B V) t =
      project B ⁻¹' (V.sets (t 0) ∩ V.sets (t 1)) := by
  ext x
  simp [intersection, coverOverBase, Fin.forall_fin_two]

private theorem edgeOfBaseCover (B : RealBundleAtlas d ι E) (V : OpenCover (TopCat.of M) J)
    (n : ℕ)
    (hcols : ∀ p q, q < n+1 →
      ∀ x : ((coverGrid R (coverOverBase B V)).grid.X p).X q,
        ((coverGrid R (coverOverBase B V)).grid.X p).d q (q+1) x = 0 →
          ∃ b, ((coverGrid R (coverOverBase B V)).grid.X p).d (q-1) q b = x)
    (c : ∀ j, Relative R (localPair B (V.sets j)) ((n+1 : ℕ) : ℤ))
    (hc : ∀ i j, relativePullback R (localRestriction B
      (Set.inter_subset_left : V.sets i ∩ V.sets j ⊆ V.sets i)) ((n+1 : ℕ) : ℤ) (c i) =
    relativePullback R (localRestriction B
      (Set.inter_subset_right : V.sets i ∩ V.sets j ⊆ V.sets j)) ((n+1 : ℕ) : ℤ) (c j)) :
    ∃! a : Relative R (bundlePair B) ((n+1 : ℕ) : ℤ),
      ∀ j, relativePullback R (localInclusion B (V.sets j)) ((n+1 : ℕ) : ℤ) a = c j := by
  let V' := coverOverBase B V
  let P := bundlePair B
  let q : ℤ := ((n+1 : ℕ) : ℤ)
  let I := fun t => pairOnIsoLocal B (coverOverBase_intersection_singleton B V t)
  let c' := fun t => relativePullback R (I t).hom q (c (t 0))
  have hcompat (t : Tuple J 1) :
      relativePullback R (faceInclusionPair V' t 0) q (c' (delete t 0)) =
        relativePullback R (faceInclusionPair V' t 1) q (c' (delete t 1)) := by
    let Jt := pairOnIsoLocal B (coverOverBase_intersection_pair B V t)
    have h0 : (delete t 0) 0 = t 1 := rfl
    have h1 : (delete t 1) 0 = t 0 := rfl
    have he0 : faceInclusionPair V' t 0 ≫ (I (delete t 0)).hom =
        Jt.hom ≫ localRestriction B
          (show V.sets (t 0) ∩ V.sets (t 1) ⊆ V.sets ((delete t 0) 0)
            from by rw [h0]; exact Set.inter_subset_right) := by
      apply PairMap.ext
      ext x
      rfl
    have he1 : faceInclusionPair V' t 1 ≫ (I (delete t 1)).hom =
        Jt.hom ≫ localRestriction B
          (show V.sets (t 0) ∩ V.sets (t 1) ⊆ V.sets ((delete t 1) 0)
            from by rw [h1]; exact Set.inter_subset_left) := by
      apply PairMap.ext
      ext x
      rfl
    dsimp only [c']
    rw [relativePullback_comp, relativePullback_comp, he0, he1,
      ← relativePullback_comp, ← relativePullback_comp]
    congr 1
    exact (hc (t 0) (t 1)).symm
  obtain ⟨a, ha, hua⟩ := coverEdge V' n hcols c' hcompat
  have hincl (t : Tuple J 0) : (I t).hom ≫ localInclusion B (V.sets (t 0)) =
      includeTotal P (intersection V' t) := by
    apply PairMap.ext
    ext x
    rfl
  refine ⟨a, ?_, ?_⟩
  · intro j
    let t := singletonTuple J j
    have h := ha t
    rw [← hincl, ← relativePullback_comp] at h
    exact (ModuleCat.mono_iff_injective
      ((relativeCohomologyFunctor R R q).map (I t).hom.op)).mp inferInstance h
  · intro a' ha'
    apply hua a'
    intro t
    rw [← hincl, ← relativePullback_comp, ha']

theorem edge : edge_type.{u,v,z} := by
  intro M _ ι d E _ _ _ R _ _ _ B hd J V
  classical
  let _ : LinearOrder J := linearOrderOfSTO WellOrderingRel
  refine ⟨restrictions_compatible R B V, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  intro c hc
  exact edgeOfBaseCover B V.cover n (coverColumns_exact_below B V hd) c hc

end CoverColumns

section ModelNormalization

open P202Specs.SpheresDisks
open P202.ComplexProjectiveRing (positiveRealLocalSimplex radialBoundaryRetraction
  radialBoundaryLeftHomotopy radialBoundaryRightHomotopy homotopic_of_contractible_target)

private def liftTopMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.of (ULift.{u} X) ⟶ TopCat.of (ULift.{u} Y) :=
  TopCat.ofHom ⟨fun x => ULift.up (f x.down),
    continuous_uliftUp.comp (f.hom.continuous.comp continuous_uliftDown)⟩

private def liftHomotopy {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    TopCat.Homotopy (liftTopMap.{u} f) (liftTopMap.{u} g) where
  toFun tx := ULift.up (H (tx.1, tx.2.down))
  continuous_toFun := continuous_uliftUp.comp (H.continuous.comp
    (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
  map_zero_left x := congrArg ULift.up (H.map_zero_left x.down)
  map_one_left x := congrArg ULift.up (H.map_one_left x.down)

private def liftPair (P : Pair.{0}) : Pair.{u} :=
  pair (ULift.{u} P.space) {x | x.down ∈ P.subspace}

private def liftPairMap {P Q : Pair.{0}} (f : P ⟶ Q) : liftPair.{u} P ⟶ liftPair.{u} Q where
  map := liftTopMap f.map
  mapsTo x hx := f.mapsTo (x := x.down) hx

private def liftSubHomeo (P : Pair.{0}) : (liftPair.{u} P).sub ≃ₜ ULift.{u} P.sub where
  toFun x := ⟨⟨x.val.down, x.property⟩⟩
  invFun x := ⟨ULift.up x.down.val, x.down.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftUp.comp ((continuous_uliftDown.comp
    continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_uliftUp.comp
    (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _

private def liftSubIso (P : Pair.{0}) :
    (liftPair.{u} P).sub ≅ TopCat.of (ULift.{u} P.sub) where
  hom := TopCat.ofHom ⟨liftSubHomeo P, (liftSubHomeo P).continuous⟩
  inv := TopCat.ofHom ⟨(liftSubHomeo P).symm, (liftSubHomeo P).symm.continuous⟩
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

private lemma liftPairMap_restrict {P Q : Pair.{0}} (f : P ⟶ Q) :
    (liftPairMap.{u} f).restrict =
      (liftSubIso P).hom ≫ liftTopMap f.restrict ≫ (liftSubIso Q).inv := by
  ext x
  rfl

private def standardModelSimplex (d : ℕ) : liftedSimplex.{u} d ⟶ modelPair.{u} d :=
  liftPairMap (positiveRealLocalSimplex d)

private theorem standardModelSimplex_homologyIso (R : Type) [CommRing R] (d : ℕ) (q : ℤ) :
    IsIso ((relativeHomologyFunctor R R q).map (standardModelSimplex.{u} d)) := by
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso R R
  · intro j
    let f := (positiveRealLocalSimplex d).restrict
    let g := TopCat.ofHom (radialBoundaryRetraction d)
    haveI : IsIso ((homologyFunctor R R j).map (liftTopMap.{u} f)) :=
      (P202.PrismHomotopy.homologyIso R R (liftTopMap f) (liftTopMap g)
        (liftHomotopy (f := f ≫ g) (g := 𝟙 _) (radialBoundaryLeftHomotopy d))
        (liftHomotopy (f := g ≫ f) (g := 𝟙 _) (radialBoundaryRightHomotopy d)) j).1
    change IsIso ((homologyFunctor R R j).map (liftPairMap.{u} (positiveRealLocalSimplex d)).restrict)
    rw [liftPairMap_restrict, Functor.map_comp, Functor.map_comp]
    infer_instance
  · intro j
    let f := (positiveRealLocalSimplex d).map
    let g : TopCat.of (Fin d → ℝ) ⟶ simplex d :=
      TopCat.ofHom (ContinuousMap.const _ (Convexity.StdSimplex.single 0))
    let _ := P202.SpheresDisks.simplex_contractible d
    let _ : ContractibleSpace (Fin d → ℝ) := inferInstance
    let _ : ContractibleSpace (P202Specs.LocalOrientation.localPair (Fin d → ℝ) 0).space :=
      inferInstanceAs (ContractibleSpace (Fin d → ℝ))
    exact (P202.PrismHomotopy.homologyIso R R (liftTopMap f) (liftTopMap g)
      (liftHomotopy (f := f ≫ g) (g := 𝟙 _) (Classical.choice (homotopic_of_contractible_target
        (g.hom.comp f.hom) (ContinuousMap.id _))))
      (liftHomotopy (f := g ≫ f) (g := 𝟙 _) (Classical.choice (homotopic_of_contractible_target
        (f.hom.comp g.hom) (ContinuousMap.id _)))) j).1

open P202.Homology.DiskBridge (relativeTransport)
open private simplexBoundaryLift from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData

private def simplexClassLinear (R : Type) [CommRing R] (n : ℕ) :
    R →ₗ[R] relativeHomology R R (liftedSimplex.{u} n) (n : ℤ) :=
  let e := relativeTransport R R (Q := liftedSimplex.{u} n)
    Homeomorph.ulift.symm (simplexBoundaryLift n) (fun _ => rfl)
  (homologyMap e.hom (n : ℤ)).hom.comp
    ((P202.SpheresDisks.affineClassLinear R (ULift.{u} R) n).comp
      ULift.moduleEquiv.symm.toLinearMap)

private theorem simplexClassLinear_bijective (R : Type) [CommRing R] (n : ℕ) :
    Function.Bijective (simplexClassLinear.{u} R n) := by
  have hx := P202.SpheresDisks.simplexGenerator R (ULift.{u} R) n
  obtain ⟨hz, l, hl⟩ := hx
  have heq : P202.SpheresDisks.affineClassLinear R (ULift.{u} R) n = l.symm.toLinearMap := by
    ext m
    apply l.injective
    change l (P202.SpheresDisks.affineClassLinear R (ULift.{u} R) n m) = l (l.symm m)
    rw [LinearEquiv.apply_symm_apply, P202.SpheresDisks.affineClassLinear_apply]
    exact hl m
  let e := relativeTransport R R (Q := liftedSimplex.{u} n)
    Homeomorph.ulift.symm (simplexBoundaryLift n) (fun _ => rfl)
  change Function.Bijective ((homologyMap e.hom (n : ℤ)).hom.comp
    ((P202.SpheresDisks.affineClassLinear R (ULift.{u} R) n).comp ULift.moduleEquiv.symm.toLinearMap))
  rw [heq]
  exact (ConcreteCategory.bijective_of_isIso (homologyMap e.hom (n : ℤ))).comp
    (l.symm.bijective.comp ULift.moduleEquiv.symm.bijective)

open Geo0702.FibreGenerator.Spec (linearPairMap)
open private linearPairIso positiveLinear_homotopy from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.FibreGenerator

private def modelBasisSimplex (b : Module.Basis (Fin d) ℝ (Euclidean d)) :
    liftedSimplex.{u} d ⟶ modelPair.{u} d :=
  standardModelSimplex d ≫ liftPairMap (linearPairMap b.equivFun.symm)

private theorem liftPairMap_id (P : Pair.{0}) :
    liftPairMap.{u} (𝟙 P) = 𝟙 (liftPair.{u} P) := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  rfl

private theorem liftPairMap_comp {P Q A : Pair.{0}} (f : P ⟶ Q) (g : Q ⟶ A) :
    liftPairMap.{u} (f ≫ g) = liftPairMap.{u} f ≫ liftPairMap.{u} g := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  rfl

private def modelLinearIso (e : Euclidean d ≃ₗ[ℝ] Euclidean d) :
    modelPair.{u} d ≅ modelPair.{u} d where
  hom := liftPairMap (linearPairIso e).hom
  inv := liftPairMap (linearPairIso e).inv
  hom_inv_id := by rw [← liftPairMap_comp, Iso.hom_inv_id, liftPairMap_id]; rfl
  inv_hom_id := by rw [← liftPairMap_comp, Iso.inv_hom_id, liftPairMap_id]; rfl

private theorem modelBasisSimplex_homologyIso (R : Type) [CommRing R]
    (b : Module.Basis (Fin d) ℝ (Euclidean d)) (q : ℤ) :
    IsIso ((relativeHomologyFunctor R R q).map (modelBasisSimplex.{u} b)) := by
  let e := modelLinearIso.{u} b.equivFun.symm
  haveI := standardModelSimplex_homologyIso.{u} R d q
  change IsIso ((relativeHomologyFunctor R R q).map (standardModelSimplex d ≫ e.hom))
  rw [Functor.map_comp]
  infer_instance

private theorem modelEval_bijective (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) :
    Function.Bijective (relativeEval R (modelPair.{u} (n+1)) (n+1 : ℕ)) := by
  let P := modelPair.{u} (n+1)
  let C := ordinary R R P
  have hz : Limits.IsZero (C.homology (n : ℤ)) :=
    P202.ThomClass.modelHomology_isZero R n (n : ℤ) (by omega)
  let _ := ModuleCat.subsingleton_of_isZero hz
  let _ : Module.Free R (C.homology (n : ℤ)) := Module.Free.of_subsingleton _ _
  let res := AlgebraicExt.resolutionFamily R (C.homology (n : ℤ))
  have hk : previousDegree (n+1) = (n : ℤ) := rfl
  let _ : Subsingleton (actualExt R R C (previousDegree (n+1))) := by
    rw [hk]
    exact P103.Ch11.VanishingAndFlatness.ext_projective R (C.homology (n : ℤ)) R Module.Projective.of_free
      res.val res.property 0
  obtain ⟨α, σ, _, hexact, hsurj, _⟩ :=
    (P202.UniversalCoefficientsCohomology.all_degrees R R).2 P (n+1)
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, hsurj⟩
  intro x hx
  obtain ⟨z, rfl⟩ := (hexact x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

/-- Evaluation on the positive ordered simplex in any specified model basis
is a coordinate on the degree-rank relative cohomology. -/
private theorem modelBasisEvaluation_bijective (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (hd : 0 < d) (b : Module.Basis (Fin d) ℝ (Euclidean d)) :
    Function.Bijective (fun c : Relative R (modelPair.{u} d) d =>
      relativeEval R (modelPair.{u} d) d c
        ((relativeHomologyFunctor R R (d : ℤ)).map (modelBasisSimplex b) (simplexClass R d))) := by
  let f := ((relativeHomologyFunctor R R (d : ℤ)).map (modelBasisSimplex.{u} b)).hom
  let _ := modelBasisSimplex_homologyIso.{u} R b (d : ℤ)
  let l : R ≃ₗ[R] relativeHomology R R (modelPair.{u} d) (d : ℤ) :=
    LinearEquiv.ofBijective (f.comp (simplexClassLinear R d))
      ((ConcreteCategory.bijective_of_isIso
        (f := (relativeHomologyFunctor R R (d : ℤ)).map (modelBasisSimplex.{u} b))).comp
          (simplexClassLinear_bijective R d))
  let e := (LinearEquiv.arrowCongr l.symm (LinearEquiv.refl R R)).trans
    (LinearMap.ringLmapEquivSelf R R R)
  have hv : Function.Bijective (relativeEval R (modelPair.{u} d) d) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    exact modelEval_bijective R n
  exact e.bijective.comp hv

open SmoothManifolds.MetricVolumeResults (wedge_basis_expansion determinant_expansion)

private theorem has_positive_basis {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin d) ℝ V) (hd : 0 < d) (r : Module.Ray ℝ (⋀[ℝ]^d V)) :
    ∃ b' : Module.Basis (Fin d) ℝ V, IsPositive r (exteriorPower.ιMulti ℝ d b') := by
  classical
  induction r using Module.Ray.ind with | h v hv =>
  let a := exteriorPower.alternatingMapLinearEquiv b.det v
  have ha : a ≠ 0 := by
    intro h
    apply hv
    rw [determinant_expansion b v]
    change a • _ = 0
    rw [h, zero_smul]
  let i : Fin d := ⟨0, hd⟩
  let w := Function.update (fun _ : Fin d => (1 : ℝˣ)) i (Units.mk0 a ha)
  let b' := b.unitsSMul w
  have he : exteriorPower.ιMulti ℝ d b' = v := by
    rw [wedge_basis_expansion b, Module.Basis.det_unitsSMul_self]
    have hp : ∏ j : Fin d, (w j : ℝ) = a := by
      rw [Finset.prod_eq_single i]
      · simp [w]
      · intro j _ hj
        simp [w, hj]
      · simp
    rw [hp]
    exact (determinant_expansion b v).symm
  exact ⟨b', he.symm ▸ ⟨hv, rfl⟩⟩

private theorem det_pos_of_positive_bases
    {b b' : Module.Basis (Fin d) ℝ (Euclidean d)}
    {r : Module.Ray ℝ (⋀[ℝ]^d (Euclidean d))}
    (hb : IsPositive r (exteriorPower.ιMulti ℝ d b))
    (hb' : IsPositive r (exteriorPower.ιMulti ℝ d b')) :
    0 < LinearMap.det (b.equivFun.trans b'.equivFun.symm).toLinearMap := by
  obtain ⟨h, hr⟩ := hb
  obtain ⟨h', hr'⟩ := hb'
  have hs := (ray_eq_iff h' h).mp (hr'.trans hr.symm)
  obtain ⟨s, hs, he⟩ := hs.exists_pos_right h' h
  rw [wedge_basis_expansion b] at he
  have hdet : b.det b' = s :=
    (smul_left_injective ℝ h) he
  have hm : b.map (b.equivFun.trans b'.equivFun.symm) = b' := by
    ext i : 1
    change b'.equivFun.symm (b.equivFun (b i)) = b' i
    apply b'.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [b.equivFun_self, b'.equivFun_self]
  have hcomp := (b.orientation_comp_linearEquiv_eq_iff_det_pos
    (b.equivFun.trans b'.equivFun.symm))
  apply hcomp.mp
  rw [hm]
  exact ((b.orientation_eq_iff_det_pos b').mpr (hdet ▸ hs)).symm

private def liftPairHomotopy {P Q : Pair.{0}} {f g : P ⟶ Q}
    (H : P202Specs.PrismHomotopy.PairHomotopy f g) :
    P202Specs.PrismHomotopy.PairHomotopy (liftPairMap.{u} f) (liftPairMap.{u} g) where
  homotopy := liftHomotopy H.homotopy
  preserves t x := H.preserves t ⟨x.val.down, x.property⟩

private theorem modelBasisSimplex_class_eq (R : Type) [CommRing R] (hd : 0 < d)
    {b b' : Module.Basis (Fin d) ℝ (Euclidean d)}
    {r : Module.Ray ℝ (⋀[ℝ]^d (Euclidean d))}
    (hb : IsPositive r (exteriorPower.ιMulti ℝ d b))
    (hb' : IsPositive r (exteriorPower.ιMulti ℝ d b')) :
    (relativeHomologyFunctor R R (d : ℤ)).map (modelBasisSimplex.{u} b) (simplexClass R d) =
      (relativeHomologyFunctor R R (d : ℤ)).map (modelBasisSimplex.{u} b') (simplexClass R d) := by
  let e := b.equivFun.trans b'.equivFun.symm
  obtain ⟨H⟩ := positiveLinear_homotopy hd b e (det_pos_of_positive_bases hb hb')
  have he : modelBasisSimplex.{u} b ≫ liftPairMap (linearPairMap e) = modelBasisSimplex.{u} b' := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    change ULift.up (e (b.equivFun.symm _)) = ULift.up (b'.equivFun.symm _)
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [← he, Functor.map_comp,
    ← (P202.PrismHomotopy.relativeHomology R R (liftPairHomotopy.{u} H) (d : ℤ)).1,
    liftPairMap_id]
  let F := relativeHomologyFunctor R R (d : ℤ)
  change F.map (modelBasisSimplex b) (simplexClass R d) =
    (F.map (modelBasisSimplex b) ≫ F.map (𝟙 (modelPair.{u} d))) (simplexClass R d)
  rw [F.map_id, Category.comp_id]

private theorem modelNormalized (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (hd : 0 < d) (r : Module.Ray ℝ (⋀[ℝ]^d (Euclidean d))) :
    ∃! a : Relative R (modelPair.{u} d) d,
      ∀ b : Module.Basis (Fin d) ℝ (Euclidean d), IsPositive r (exteriorPower.ιMulti ℝ d b) →
      relativeEval R (modelPair.{u} d) d a
        ((relativeHomologyFunctor R R (d : ℤ)).map (modelBasisSimplex b) (simplexClass R d)) = 1 := by
  obtain ⟨b, hb⟩ := has_positive_basis (Pi.basisFun ℝ (Fin d)) hd r
  have h := modelBasisEvaluation_bijective.{u} R hd b
  obtain ⟨c, hc⟩ := h.surjective 1
  refine ⟨c, ?_, ?_⟩
  · intro b' hb'
    rw [← modelBasisSimplex_class_eq R hd hb hb']
    exact hc
  · intro c' hc'
    exact h.injective ((hc' b hb).trans hc.symm)

end ModelNormalization

section LocalNormalization
open P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec (intersection pairOn)
open private coverGrid from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Augmentation

open P202.ThomClass (secondProductFiberInclusion secondProductProjection)

private def localFiberSimplex (B : RealBundleAtlas d ι E) {S : Set M}
    (p : S) (b : Module.Basis (Fin d) ℝ (E p.val)) :
    liftedSimplex.{u} d ⟶ localPair B S where
  map := TopCat.ofHom ⟨fun x => ⟨(fiberSimplex B p.val b).map x, p.property⟩,
    (fiberSimplex B p.val b).map.hom.continuous.subtype_mk _⟩
  mapsTo := (fiberSimplex B p.val b).mapsTo

private theorem localFiberSimplex_inclusion (B : RealBundleAtlas d ι E) {S : Set M}
    (p : S) (b : Module.Basis (Fin d) ℝ (E p.val)) :
    localFiberSimplex B p b ≫ localInclusion B S = fiberSimplex B p.val b := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  rfl

private theorem localFiberSimplex_restriction (B : RealBundleAtlas d ι E) {S T : Set M}
    (h : S ⊆ T) (p : S) (b : Module.Basis (Fin d) ℝ (E p.val)) :
    localFiberSimplex B p b ≫ localRestriction B h = localFiberSimplex B ⟨p.val, h p.property⟩ b := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  rfl

private def ChartRay (B : RealBundleAtlas d ι E) (i : ι) (o : BundleOrientation B)
    (p : B.baseSet i) : Module.Ray ℝ (⋀[ℝ]^d (Euclidean d)) :=
  let L := B.fiberCoordinates i p.val p.property
  Module.Ray.map (LinearEquiv.ofBijective (exteriorPower.map d L.toLinearMap)
    ⟨exteriorPower.map_injective_field L.injective, exteriorPower.map_surjective L.surjective⟩) (o.val p)

private lemma mappedBasis_positive (B : RealBundleAtlas d ι E)
    (i : ι) (o : BundleOrientation B) (p : B.baseSet i)
    (b : Module.Basis (Fin d) ℝ (E p.val))
    (hb : IsPositive (o.val p.val) (exteriorPower.ιMulti ℝ d b)) :
    IsPositive (ChartRay B i o p)
      (exteriorPower.ιMulti ℝ d (b.map (B.fiberCoordinates i p.val p.property))) := by
  let L := B.fiberCoordinates i p.val p.property
  let D := LinearEquiv.ofBijective (exteriorPower.map d L.toLinearMap)
    ⟨exteriorPower.map_injective_field L.injective, exteriorPower.map_surjective L.surjective⟩
  obtain ⟨hv, hr⟩ := hb
  have ht : D (exteriorPower.ιMulti ℝ d b) = exteriorPower.ιMulti ℝ d (b.map L) :=
    exteriorPower.map_apply_ιMulti _ _
  rw [← ht]
  refine ⟨D.map_ne_zero_iff.mpr hv, ?_⟩
  rw [← Module.Ray.map_apply D _ hv, hr]
  rfl

private lemma chartFiberSimplex (B : RealBundleAtlas d ι E) (i : ι) {S : Set M}
    (hS : S ⊆ B.baseSet i) (p : S) (b : Module.Basis (Fin d) ℝ (E p.val)) :
    localFiberSimplex B p b ≫ (localPairIso B (B.trivialization i) (B.linear i) hS).hom =
      modelBasisSimplex (b.map (B.fiberCoordinates i p.val (hS p.property))) ≫
      secondProductFiberInclusion (TopCat.of S) (modelPair.{u} d) p := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  let L := B.fiberCoordinates i p.val (hS p.property)
  let y := P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates d x.down
  apply Prod.ext
  · let w : project B ⁻¹' S := ⟨⟨p.val, b.equivFun.symm y⟩, p.property⟩
    change ((B.trivialization i).preimageHomeomorph hS w).1 = p
    rw [Bundle.Trivialization.preimageHomeomorph_apply]
  · apply ULift.down_injective
    change ((B.trivialization i) ⟨p.val, b.equivFun.symm y⟩).2 =
      (b.map L).equivFun.symm y
    have he : ((B.trivialization i) ⟨p.val, b.equivFun.symm y⟩).2 = L (b.equivFun.symm y) := rfl
    rw [he]
    rfl

private def IsLocalThom (R : Type) [CommRing R] (B : RealBundleAtlas d ι E)
    (o : BundleOrientation B) (S : Set M) (a : Relative R (localPair B S) d) : Prop :=
  ∀ (p : S) (b : Module.Basis (Fin d) ℝ (E p.val)),
    IsPositive (o.val p.val) (exteriorPower.ιMulti ℝ d b) →
    relativeEval R (localPair B S) d a
      ((relativeHomologyFunctor R R (d : ℤ)).map (localFiberSimplex B p b) (simplexClass R d)) = 1

private lemma normalized_restrict (R : Type) [CommRing R] (B : RealBundleAtlas d ι E)
    {o : BundleOrientation B} {S T : Set M} (h : S ⊆ T) {c : Relative R (localPair B T) d}
    (hc : IsLocalThom R B o T c) :
    IsLocalThom R B o S (relativePullback R (localRestriction B h) d c) := by
  intro p b hb
  rw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
    localFiberSimplex_restriction]
  exact hc ⟨p.val, h p.property⟩ b hb

private theorem localNormalized_unique (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) (i : ι) {S : Set M} (hS : S ⊆ B.baseSet i)
    (hd : 0 < d) (o : BundleOrientation B) {a c : Relative R (localPair B S) d}
    (ha : IsLocalThom R B o S a) (hc : IsLocalThom R B o S c) : a = c := by
  let e := localPairIso B (B.trivialization i) (B.linear i) hS
  let F := relativeCohomologyFunctor R R (d : ℤ)
  let A := modelPair.{u} d
  apply (ModuleCat.mono_iff_injective (F.map e.inv.op)).mp inferInstance
  have hExt : ∀ v w : Relative R (secondProductPair (TopCat.of S) A) d,
      (∀ p : S, F.map (secondProductFiberInclusion (TopCat.of S) A p).op v =
        F.map (secondProductFiberInclusion (TopCat.of S) A p).op w) → v = w := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    exact P202.ThomClass.secondProduct_model_cohomology_ext R (TopCat.of S) n R
  apply hExt
  intro p
  let L := B.fiberCoordinates i p.val (hS p.property)
  obtain ⟨b, hb⟩ := has_positive_basis ((Pi.basisFun ℝ (Fin d)).map L.symm) hd (o.val p.val)
  let b' := b.map L
  let f := secondProductFiberInclusion (TopCat.of S) A p
  apply (modelBasisEvaluation_bijective.{u} R hd b').injective
  have hs : modelBasisSimplex.{u} b' ≫ f ≫ e.inv = localFiberSimplex B p b := by
    rw [← Category.assoc]
    rw [← chartFiberSimplex B i hS p b, Category.assoc]
    simp [e]
  have ev (v : Relative R (localPair B S) d) (hv : IsLocalThom R B o S v) :
      relativeEval R A d (F.map f.op (F.map e.inv.op v))
        ((relativeHomologyFunctor R R (d : ℤ)).map (modelBasisSimplex b') (simplexClass R d)) = 1 := by
    change relativeEval R A d (relativePullback R f d (relativePullback R e.inv d v)) _ = _
    rw [relativePullback_comp, relativeEvaluation_pullback, ← ModuleCat.comp_apply,
      ← Functor.map_comp, hs]
    exact hv p b hb
  exact (ev a ha).trans (ev c hc).symm

private theorem localNormalized_exists (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) (i : ι) {S : Set M} (hS : S ⊆ B.baseSet i)
    (hd : 0 < d) (o : BundleOrientation B) (r : Module.Ray ℝ (⋀[ℝ]^d (Euclidean d)))
    (hr : ∀ p : S, ChartRay B i o ⟨p.val, hS p.property⟩ = r) :
    ∃ a : Relative R (localPair B S) d, IsLocalThom R B o S a := by
  obtain ⟨c, hc, _⟩ := modelNormalized.{u} R hd r
  let e := localPairIso B (B.trivialization i) (B.linear i) hS
  let A := modelPair.{u} d
  let f := e.hom ≫ secondProductProjection (TopCat.of S) A
  refine ⟨relativePullback R f d c, ?_⟩
  intro p b hb
  have he : localFiberSimplex B p b ≫ f =
      modelBasisSimplex (b.map (B.fiberCoordinates i p.val (hS p.property))) := by
    rw [← Category.assoc]
    rw [chartFiberSimplex B i hS p b, Category.assoc,
      P202.ThomClass.secondProductFiberInclusion_projection, Category.comp_id]
  rw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp, he]
  apply hc
  rw [← hr p]
  exact mappedBasis_positive B i o ⟨p.val, hS p.property⟩ b hb

private def rayCover (B : RealBundleAtlas d ι E) (o : BundleOrientation B) :
    OpenCover (TopCat.of M) (ι × Module.Ray ℝ (⋀[ℝ]^d (Euclidean d))) where
  sets ir := Subtype.val '' {p : B.baseSet ir.1 | ChartRay B ir.1 o p = ir.2}
  isOpen ir := (B.trivialization ir.1).open_baseSet.isOpenMap_subtype_val _
    ((o.property ir.1).isOpen_fiber ir.2)
  covers p := by
    obtain ⟨i, hi⟩ := B.covers p
    exact ⟨⟨i, ChartRay B i o ⟨p, hi⟩⟩, ⟨⟨p, hi⟩, rfl, rfl⟩⟩

private lemma rayCover_subset (B : RealBundleAtlas d ι E) (o : BundleOrientation B)
    (i : ι × Module.Ray ℝ (⋀[ℝ]^d (Euclidean d))) :
    (rayCover B o).sets i ⊆ B.baseSet i.1 := by
  rintro _ ⟨p, _, rfl⟩
  exact p.property

private lemma rayCover_constant (B : RealBundleAtlas d ι E) (o : BundleOrientation B)
    (i : ι × Module.Ray ℝ (⋀[ℝ]^d (Euclidean d)))
    (p : (rayCover B o).sets i) :
    ChartRay B i.1 o ⟨p.val, rayCover_subset B o i p.property⟩ = i.2 := by
  rcases p with ⟨_, ⟨q, h, rfl⟩⟩
  exact h

private theorem rayCover_exact_below (R : Type) [CommRing R]
    [LinearOrder (ι × Module.Ray ℝ (⋀[ℝ]^d (Euclidean d)))] (B : RealBundleAtlas d ι E)
    (o : BundleOrientation B) (hd : 0 < d) (p q : ℕ) (hq : q < d)
    (x : ((coverGrid R (coverOverBase B (rayCover B o))).grid.X p).X q)
    (hx : ((coverGrid R (coverOverBase B (rayCover B o))).grid.X p).d q (q+1) x = 0) :
    ∃ b, ((coverGrid R (coverOverBase B (rayCover B o))).grid.X p).d (q-1) q b = x := by
  let V := rayCover B o
  let W := coverOverBase B V
  change (Geo0702.CoverComplex.column R W p).d q (q+1) x = 0 at hx
  simp only [Geo0702.CoverComplex.column, CochainComplex.of_d] at hx
  apply column_boundaries W p q _ x hx
  intro t
  let S := ⋂ k : Fin (p+1), V.sets (t k)
  have he : intersection W t = project B ⁻¹' S := by
    ext x
    simp [intersection, W, coverOverBase, S]
  rw [he]
  change Limits.IsZero (Relative R (localPair B S) q)
  apply localCohomology_below R B (B.trivialization (t 0).1) (B.linear (t 0).1) _ hd q
    (by exact_mod_cast hq)
  exact (Set.iInter_subset _ 0).trans (rayCover_subset B o (t 0))

private theorem globalNormalized_restrict (R : Type) [CommRing R] (B : RealBundleAtlas d ι E)
    (hd : 0 < d) (o : BundleOrientation B) {a : Relative R (bundlePair B) d}
    (ha : IsThomClass R B hd o a) (S : Set M) :
    IsLocalThom R B o S (relativePullback R (localInclusion B S) d a) := by
  intro p b hb
  rw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
    localFiberSimplex_inclusion]
  exact ha p.val b hb

/-- Use the subcover of the original atlas on which the chart rays are
constant. The column vanishing also holds for its arbitrary intersections. -/
theorem thomClass_existsUnique (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) (hd : 0 < d) (o : BundleOrientation B) :
    ∃! t : Relative R (bundlePair B) d, IsThomClass R B hd o t := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  let J' := ι × Module.Ray ℝ (⋀[ℝ]^(n+1) (Euclidean (n+1)))
  let _ : LinearOrder J' := linearOrderOfSTO WellOrderingRel
  let W := rayCover B o
  have h (i : J') : ∃ a : Relative R (localPair B (W.sets i)) ((n+1 : ℕ) : ℤ),
      IsLocalThom R B o (W.sets i) a :=
    localNormalized_exists R B i.1 (rayCover_subset B o i) hd o i.2 (rayCover_constant B o i)
  choose c hc using h
  have hcomp (i j : J') :
      relativePullback R (localRestriction B
        (Set.inter_subset_left : W.sets i ∩ W.sets j ⊆ W.sets i)) ((n+1 : ℕ) : ℤ) (c i) =
      relativePullback R (localRestriction B
        (Set.inter_subset_right : W.sets i ∩ W.sets j ⊆ W.sets j)) ((n+1 : ℕ) : ℤ) (c j) :=
    localNormalized_unique R B i.1 (Set.inter_subset_left.trans (rayCover_subset B o i)) hd o
      (normalized_restrict R B Set.inter_subset_left (hc i))
      (normalized_restrict R B Set.inter_subset_right (hc j))
  obtain ⟨a, ha, hua⟩ :=
    edgeOfBaseCover B W n (rayCover_exact_below R B o hd) c hcomp
  refine ⟨a, ?_, ?_⟩
  · intro p b hb
    obtain ⟨i, hi⟩ := W.covers p
    have ht := hc i ⟨p, hi⟩ b hb
    rw [← ha i, relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
      localFiberSimplex_inclusion] at ht
    exact ht
  · intro a' ha'
    apply hua a'
    intro i
    exact localNormalized_unique R B i.1 (rayCover_subset B o i) hd o
      (globalNormalized_restrict R B hd o ha' (W.sets i)) (hc i)

theorem existsUnique : existsUnique_type.{u,v,z} := by
  intro M _ ι d E _ _ _ R _ _ _ B J V hd o
  exact thomClass_existsUnique R B hd o

/-- The canonical relative cohomology class normalized by the oriented fibres. -/
def thomClass (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) (hd : 0 < d) (o : BundleOrientation B) :
    Relative R (bundlePair B) d :=
  Classical.choose (thomClass_existsUnique R B hd o).exists

theorem thomClass_normalized (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) (hd : 0 < d) (o : BundleOrientation B) :
    IsThomClass R B hd o (thomClass R B hd o) :=
  Classical.choose_spec (thomClass_existsUnique R B hd o).exists

/-- The Euler class of the oriented bundle, obtained along its actual zero section. -/
def euler (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) (hd : 0 < d) (o : BundleOrientation B) :
    Absolute R (TopCat.of M) d :=
  eulerClass R B (thomClass R B hd o)

end LocalNormalization

end Geo0702.Thom
