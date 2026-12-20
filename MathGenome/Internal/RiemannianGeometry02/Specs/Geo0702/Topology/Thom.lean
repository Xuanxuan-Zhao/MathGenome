import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComplex

noncomputable section

open CategoryTheory
open P202Specs.RelativeSingularChains P202Specs.SmallChainHomology
open SmoothManifolds.ModelData
open Geo0702.Cohomology.Spec Geo0702.ThomData.Spec

namespace Geo0702.Thom.Spec

universe u v w z
variable {d : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {ι : Type v} {κ : Type w} {E : M → Type u} {F : N → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ q, AddCommGroup (F q)] [∀ q, Module ℝ (F q)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) F)]

variable (B : RealBundleAtlas d ι E)

abbrev project (x : (bundlePair B).space) : M := x.proj

theorem project_continuous : Continuous (project B) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := B.covers x.proj
  exact (B.trivialization i).continuousAt_proj ((B.trivialization i).mem_source.mpr hi)

/-- A locally finite good cover of the base together with a linear trivialization
over each member, for the original total-space topology. -/
structure TrivializingGoodCover (J : Type z) where
  cover : OpenCover (TopCat.of M) J
  locallyFinite : LocallyFinite cover.sets
  good : ∀ s : Finset J, s.Nonempty → (⋂ j ∈ s, cover.sets j).Nonempty →
    ContractibleSpace (⋂ j ∈ s, cover.sets j)
  chart : J → Bundle.Trivialization (Euclidean d) (project B)
  chart_baseSet : ∀ j, (chart j).baseSet = cover.sets j
  chart_linear : ∀ j, (chart j).IsLinear ℝ

def totalCover {J : Type z} (U : TrivializingGoodCover B J) :
    OpenCover (bundlePair B).space J where
  sets j := project B ⁻¹' U.cover.sets j
  isOpen j := (U.cover.isOpen j).preimage (project_continuous B)
  covers x := U.cover.covers (project B x)

/-- The original bundle pair restricted to an open set of the base. -/
def localPair (S : Set M) : Pair.{u} :=
  pair {x : (bundlePair B).space // project B x ∈ S}
    {x | x.val ∈ (bundlePair B).subspace}

def localInclusion (S : Set M) : localPair B S ⟶ bundlePair B where
  map := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo := fun _ h => h

def localRestriction {S T : Set M} (h : S ⊆ T) : localPair B S ⟶ localPair B T where
  map := TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩
  mapsTo := fun _ hx => hx

variable (R : Type) [CommRing R]

def Compatible {J : Type z} (U : TrivializingGoodCover B J)
    (c : ∀ j, Relative R (localPair B (U.cover.sets j)) (d : ℤ)) : Prop :=
  ∀ i j, relativePullback R (localRestriction B
      (Set.inter_subset_left : U.cover.sets i ∩ U.cover.sets j ⊆ U.cover.sets i)) d (c i) =
    relativePullback R (localRestriction B
      (Set.inter_subset_right : U.cover.sets i ∩ U.cover.sets j ⊆ U.cover.sets j)) d (c j)

/-- The degree-d edge map is restriction to the cover members. -/
def edge_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v} {d : ℕ} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) (_hd : 0 < d) {J : Type z}
    (U : TrivializingGoodCover B J),
    (∀ t : Relative R (bundlePair B) d,
      Compatible B R U (fun j => relativePullback R (localInclusion B (U.cover.sets j)) d t)) ∧
    ∀ c, Compatible B R U c → ∃! t : Relative R (bundlePair B) d,
      ∀ j, relativePullback R (localInclusion B (U.cover.sets j)) d t = c j

/-- Fibrewise linear identifications over a continuous base map. This is the
map from a pullback bundle, and also includes bundle isomorphisms. -/
structure BundleMap (B' : RealBundleAtlas d κ F) (f : TopCat.of M ⟶ TopCat.of N) where
  fiber : ∀ p, E p ≃ₗ[ℝ] F (f p)
  continuous_total : Continuous (fun x : (bundlePair B).space =>
    (⟨f x.proj, fiber x.proj x.snd⟩ : (bundlePair B').space))

variable {B}
variable {B' : RealBundleAtlas d κ F} {f : TopCat.of M ⟶ TopCat.of N}

def BundleMap.pairMap (g : BundleMap B B' f) : bundlePair B ⟶ bundlePair B' where
  map := TopCat.ofHom ⟨_, g.continuous_total⟩
  mapsTo := by
    intro x hx hz
    obtain ⟨q, hq⟩ := hz
    have hqp : q = f x.proj := congrArg Bundle.TotalSpace.proj hq
    subst q
    have hv := Bundle.TotalSpace.mk_injective (f x.proj) hq
    have hz' : (g.fiber x.proj) 0 = (g.fiber x.proj) x.snd := (map_zero _).trans hv
    exact hx ⟨x.proj, congrArg (fun v => (⟨x.proj, v⟩ : Bundle.TotalSpace (Euclidean d) E)) ((g.fiber _).injective hz')⟩

def BundleMap.preservesOrientation (g : BundleMap B B' f)
    (o : BundleOrientation B) (o' : BundleOrientation B') : Prop :=
  ∀ p, let e := g.fiber p
    let D := LinearEquiv.ofBijective (exteriorPower.map d e.toLinearMap)
      ⟨exteriorPower.map_injective_field e.injective, exteriorPower.map_surjective e.surjective⟩
    Module.Ray.map D (o.val p) = o'.val (f p)

def existsUnique_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v} {d : ℕ} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (B : RealBundleAtlas d ι E) {J : Type z} (_U : TrivializingGoodCover B J)
    (hd : 0 < d) (o : BundleOrientation B),
    ∃! t : Relative R (bundlePair B) d, IsThomClass R B hd o t

def naturality_type : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {ι : Type v} {κ : Type w} {d : ℕ} {E : M → Type u} {F : N → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) F)]
    (R : Type) [CommRing R] (B : RealBundleAtlas d ι E) (B' : RealBundleAtlas d κ F)
    {f : TopCat.of M ⟶ TopCat.of N} (g : BundleMap B B' f) (hd : 0 < d)
    (o : BundleOrientation B) (o' : BundleOrientation B'),
    g.preservesOrientation o o' →
    ∀ t : Relative R (bundlePair B') d, IsThomClass R B' hd o' t →
      let s := relativePullback R g.pairMap d t
      IsThomClass R B hd o s ∧ eulerClass R B s = pullback R f d (eulerClass R B' t)

def coefficientExtension_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v} {d : ℕ} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (hd : 0 < d) (o : BundleOrientation B)
    (C : CoefficientMaps.{0,u} (Int.castAddHom ℝ))
    (t : Relative ℤ (bundlePair B) d), IsThomClass ℤ B hd o t →
      let s := relativeCoefficientMap (Int.castAddHom ℝ) C (bundlePair B) d t
      IsThomClass ℝ B hd o s ∧
        eulerClass ℝ B s = absoluteCoefficientMap (Int.castAddHom ℝ) C
          (TopCat.of M) d (eulerClass ℤ B t)

end Geo0702.Thom.Spec
