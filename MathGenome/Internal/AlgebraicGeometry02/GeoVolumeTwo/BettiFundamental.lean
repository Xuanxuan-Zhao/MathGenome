import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiFundamental
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiSupports
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiBoundaryVanishing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiRegularOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiComplexShuffle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCompactGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open GeoVolumeTwo.Analytification GeoVolumeTwo.BettiTriangulation
namespace GeoVolumeTwo.Betti.Fundamental
open Supports

theorem multiplicitiesThm : multiplicities := by
  intro P Q d e C I J x y a b
  simp only [cross, Finsupp.sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_sum, map_smul, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem cycles_of_integral (hi : integral) : cycles := by
  intro T d I F
  choose z hz using fun i => (hi _ _ (F i).model d (F i).dim).exists
  let f := fun i => Betti.push (F i).inclusion (2*d : ℕ) (z i)
  refine ⟨Finsupp.linearCombination ℚ f, ?_, ?_⟩
  · intro i a
    exact ⟨z i, hz i, by simp [f]⟩
  · intro g hg
    apply Finsupp.lhom_ext
    intro i a
    obtain ⟨w,hw,he⟩ := hg i a
    rw [he, (hi _ _ (F i).model d (F i).dim).unique hw (hz i)]
    simp [f]

open CategoryTheory.Limits HomologicalComplex
lemma triple_bijective {T : Type} [TopologicalSpace T] {A B : Set T}
    (h : A ⊆ B) (i j : ℤ) (hij : i = j + 1)
    (hi : Subsingleton (H (Triple.subspacePair A B) i))
    (hj : Subsingleton (H (Triple.subspacePair A B) j)) :
    Function.Bijective (Betti.push (Triple.tripleProjection h) i) := by
  let S := Triple.tripleSequence (ordinaryFunctor ℚ ℚ) h
  have hs : S.ShortExact := P202.RelativeFundamentalClass.Triple.triple_shortExact
    (ordinaryFunctor ℚ ℚ) h
  have h₁ : IsZero (S.X₁.homology i) := ModuleCat.isZero_iff_subsingleton.mpr hi
  have h₂ : IsZero (S.X₁.homology j) := ModuleCat.isZero_iff_subsingleton.mpr hj
  have hm : Mono (homologyMap S.g i) :=
    (hs.homology_exact₂ i).mono_g (h₁.eq_of_src _ _)
  have he : Epi (homologyMap S.g i) :=
    (hs.homology_exact₃ i j (by simpa using hij.symm)).epi_f (h₂.eq_of_tgt _ _)
  exact ⟨(ModuleCat.mono_iff_injective _).mp hm, (ModuleCat.epi_iff_surjective _).mp he⟩

lemma small_support {n d : ℕ} {K A B : Set (projectiveSpace base n).left}
    (ha : IsClosed A) (hb : IsClosed B) (_hab : A ⊆ B) (hbk : B ⊆ K)
    (hd : topologicalKrullDim (B \ A : Set _) ≤ d) (j : ℕ) (hj : 2*d < j) :
    Subsingleton (H (Triple.subspacePair (algebraicPair K A).subspace
      (algebraicPair K B).subspace) j) := by
  let P := algebraicPair B A
  let Q := Triple.subspacePair (algebraicPair K A).subspace (algebraicPair K B).subspace
  have : CompactSpace (ProjectivePoints n) := ComplexPoints.compact_space n
  have hc := ComplexPoints.Holomorphic.underlying_continuous (projectiveSpace base n)
  have hB : IsCompact (locus B) := (hb.preimage hc).isCompact
  have hA : IsClosed P.subspace := (ha.preimage hc).preimage continuous_subtype_val
  have hl : IsLocallyClosed (B \ A) := ⟨Aᶜ,B,ha.isOpen_compl,hb,by ext; simp [and_comm]⟩
  have : Subsingleton ((relativeHomologyFunctor ℚ ℚ j).obj P) :=
    (algebraicThm n B A hb.isLocallyClosed hB ha.isLocallyClosed hA).2 d hl hd j hj
  let e : Q.space ≃ₜ P.space :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,hbk x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact ((relativeHomologyFunctor ℚ ℚ j).mapIso
    (Duality.pairIso Q P e (fun _ => Iff.rfl))).toLinearEquiv.injective.subsingleton

theorem restrictionThm : restriction := by
  intro n d K A B hk ha hb hab hbk hd h
  cases d with
  | zero =>
    have he : B = A := by
      refine Subset.antisymm (fun x hx => ?_) hab
      by_contra hn
      let z : (B \ A : Set _) := ⟨x,hx,hn⟩
      have : Nonempty (TopologicalSpace.IrreducibleCloseds (B \ A : Set _)) :=
        ⟨⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩⟩
      rw [Nat.cast_zero] at hd
      exact hd.not_ge Order.krullDim_nonneg
    subst B
    have he : Triple.tripleProjection h = 𝟙 (boundaryPair (algebraicPair K A).space (algebraicPair K A).subspace) := rfl
    unfold Betti.push
    rw [he, CategoryTheory.Functor.map_id]
    exact Function.bijective_id
  | succ d =>
    rw [Nat.cast_succ, ENat.WithBot.lt_add_one_iff] at hd
    exact triple_bijective h _ ((2*d+1 : ℕ) : ℤ) (by omega)
      (small_support ha hb hab hbk hd _ (by omega))
      (small_support ha hb hab hbk hd _ (by omega))


open ComplexPoints
lemma immersion_points {X Y : Variety} (i : X ⟶ Y) [IsImmersion i.left] :
    IsEmbedding (Analytification.push i) ∧
    range (Analytification.push i) = underlying ⁻¹' range i.left.base := by
  let U : Variety := Over.mk (i.left.coborderRange.ι ≫ Y.hom)
  let j : U ⟶ Y := Over.homMk i.left.coborderRange.ι rfl
  let k : X ⟶ U := Over.homMk i.left.liftCoborder (by
    change i.left.liftCoborder ≫ i.left.coborderRange.ι ≫ Y.hom = X.hom
    rw [← Category.assoc, Scheme.Hom.liftCoborder_ι, Over.w])
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion i.left.coborderRange.ι)
  have hk : IsClosedImmersion k.left := inferInstanceAs (IsClosedImmersion i.left.liftCoborder)
  have he : k ≫ j = i := Over.OverMorphism.ext i.left.liftCoborder_ι
  rw [← he, show Analytification.push (k ≫ j) =
    Analytification.push j ∘ Analytification.push k from funext (push_comp k j)]
  refine ⟨(openMaps j hj).toIsEmbedding.comp (closed_embedding k).isEmbedding, ?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨underlying x,rfl⟩
  · rintro ⟨x,hx⟩
    change j.left (k.left x) = underlying y at hx
    obtain ⟨v,rfl⟩ := (ComplexPoints.mem_range j y).mpr ⟨k.left x,hx⟩
    obtain ⟨u,rfl⟩ := closed_point_lift k v ⟨x,j.left.isOpenEmbedding.injective hx⟩
    exact ⟨u,rfl⟩

theorem realizationThm : realization := by
  intro X n i hi K B hK hB hr
  obtain ⟨hemb,him⟩ := immersion_points i
  rw [hr] at him
  let P := algebraicPair K B
  have : CompactSpace (ProjectivePoints n) := ComplexPoints.compact_space n
  have hc := ComplexPoints.Holomorphic.underlying_continuous (projectiveSpace base n)
  have hk : IsCompact (locus K) := (hK.preimage hc).isCompact
  have hb : IsClosed P.subspace := (hB.preimage hc).preimage continuous_subtype_val
  have hp := (algebraicThm n K B hK.isLocallyClosed hk hB.isLocallyClosed hb).1
  have ht : T2Space P.space := by
    obtain ⟨m,C,A,e,_⟩ := hp
    exact ((P202.Topology.finiteRealization_coordinateEmbedding C (Set.toFinite _)).comp
      e.isEmbedding).t2Space
  have hmem (x : Points X) : underlying (Analytification.push i x) ∈ K \ B :=
    (Set.ext_iff.mp him _).mp (mem_range_self x)
  let f : Points X → P.space := fun x => ⟨Analytification.push i x,(hmem x).1⟩
  have hf : range f = P.subspaceᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (hmem x).2
    · intro hy
      obtain ⟨x,hx⟩ := (Set.ext_iff.mp him y.val).mpr ⟨y.property,hy⟩
      exact ⟨x,Subtype.ext hx⟩
  exact ⟨⟨isCompact_iff_compactSpace.mp hk,ht,hp,f,
    ⟨hemb.codRestrict _ (fun x => (hmem x).1), hf.symm ▸ hb.isOpen_compl⟩,hf⟩,fun _ => rfl⟩

open Thickening P202Specs.PrismHomotopy P202Specs.CompactOrientation
open P202.RelativeFundamentalClass
section Core
variable {T : Type} [TopologicalSpace T] {B : Set T}

/-- A single global homotopy collapses an open neighbourhood into the
boundary, keeping the boundary invariant. No manifold collar is needed. -/
lemma compression (hp : Polyhedral (boundaryPair T B)) :
    ∃ (U : Set T) (s : unitInterval × T → T), IsOpen U ∧ B ⊆ U ∧ Continuous s ∧
      (∀ x, s (0,x) = x) ∧ (∀ t x, x ∈ B → s (t,x) ∈ B) ∧
      ∀ x, x ∈ U → s (1,x) ∈ B := by
  obtain ⟨m,K,A,e,he⟩ := hp
  change B = e ⁻¹' A.carrier K at he
  refine ⟨e ⁻¹' neighborhood A, fun z => onSpace (X := TopCat.of T) e z.1 z.2,
    (neighborhood_open A).preimage e.continuous, ?_,
    continuous_onSpace (X := TopCat.of T) e, ?_, ?_, ?_⟩
  · rw [he]
    exact preimage_mono (neighborhood_contains A)
  · intro x
    simp [onSpace,shrink_zero]
  · intro t x hx
    rw [he] at hx ⊢
    simp only [mem_preimage,onSpace]
    erw [e.apply_symm_apply]
    exact shrink_mem A _ hx t
  · intro x hx
    rw [he]
    simp only [mem_preimage,onSpace]
    erw [e.apply_symm_apply]
    exact shrink_end A _ hx

variable [CompactSpace T] [T2Space T]

omit [T2Space T] in
lemma core_compact (U : Set T) (hu : IsOpen U) (h : B ⊆ U) :
    IsCompact {x : Interior B | x.val ∉ U} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' {x : Interior B | x.val ∉ U} = Uᶜ := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x,fun hx' => hx (h hx')⟩,hx,rfl⟩
  rw [he]
  exact hu.isClosed_compl.isCompact

lemma compact_test (hb : IsClosed B) (hp : Polyhedral (boundaryPair T B)) (n : ℕ)
    (A : Manifold n (Interior B)) :
    ∃ K : Set (Interior B), IsCompact K ∧
      ∀ g w : H (boundaryPair T B) n, (∀ x ∈ K, Betti.push (interiorPointMap B x) n g =
        Betti.push (interiorPointMap B x) n w) → g = w := by
  obtain ⟨U,s,hu,hbu,hc,hz,hs,he⟩ := compression hp
  let K := {x : Interior B | x.val ∉ U}
  have hk : IsCompact K := core_compact U hu hbu
  refine ⟨K,hk,?_⟩
  intro g w hw
  let F := relativeHomologyFunctor ℚ ℚ n
  have hzero : AgreesOnCompact ℚ B n K (g-w) 0 := by
    apply compactAgreement_of_localValuesOn P202.CompactOrientation.localDetection
      ℚ B hb n A (fun _ => 0) _ K hk
    · intro x hx
      rw [map_sub, map_zero, sub_eq_zero]
      exact hw x hx
    · intro x hx
      exact map_zero _
  let r : supportedPair T (Subtype.val '' K) ⟶ boundaryPair T B :=
    ⟨TopCat.ofHom ⟨fun x => s (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩,by
      intro x hx
      apply he
      by_contra hn
      exact hx ⟨⟨x,fun h => hn (hbu h)⟩,hn,rfl⟩⟩
  have L : PairHomotopy (𝟙 (boundaryPair T B)) (relativeToCompact B K ≫ r) :=
    ⟨⟨⟨s,hc⟩,hz,fun _ => rfl⟩,fun t x => hs t x.val x.property⟩
  have hi : F.map (relativeToCompact B K) ≫ F.map r = 𝟙 _ := by
    rw [← F.map_comp]
    exact (P202.PrismHomotopy.relativeHomology ℚ ℚ L n).1.symm.trans (F.map_id _)
  change F.map (relativeToCompact B K) (g-w) = F.map (compactSupportInclusion B K) 0 at hzero
  apply sub_eq_zero.mp
  change (𝟙 (F.obj (boundaryPair T B))) (g-w) = 0
  rw [← hi, ModuleCat.comp_apply,hzero,map_zero,map_zero]

/-- To prescribe all values on a compact K, pull a larger compact orientation
class back to the relative problem by compressing towards the boundary.
The tube lemma keeps the entire homotopy of the discarded region off K. -/
lemma realize_local_family (hb : IsClosed B) (hp : Polyhedral (boundaryPair T B)) (n : ℕ)
    (o : LocalChoice ℚ n (Interior B))
    (realize : ∀ K, IsCompact K → ∃ g, HasLocalValues ℚ o K g)
    (K : Set (Interior B)) (hk : IsCompact K) :
    ∃ g : H (boundaryPair T B) n, ∀ x ∈ K,
      Betti.push (interiorPointMap B x) n g =
        Betti.push (interiorLocalInclusion B x) n (o x) := by
  obtain ⟨U,s,hu,hbu,hc,hz,hs,he⟩ := compression hp
  have hopen := (hk.image (continuous_subtype_val (p := fun x => x ∉ B))).isClosed.isOpen_compl
  have hsub : (univ : Set unitInterval) ×ˢ B ⊆ s ⁻¹' (Subtype.val '' K)ᶜ := by
    rintro ⟨t,b⟩ ⟨_,hb⟩ ⟨x,_,hx⟩
    exact x.property (hx.symm ▸ hs t b hb)
  obtain ⟨W,V,_,hv,hw,hbv,hv'⟩ := generalized_tube_lemma
    isCompact_univ hb.isCompact (hopen.preimage hc) hsub
  let L := {x : Interior B | x.val ∉ U ∩ V}
  have hl : IsCompact L := core_compact _ (hu.inter hv) (subset_inter hbu hbv)
  obtain ⟨a,ha⟩ := realize L hl
  let r : supportedPair (Interior B) L ⟶ boundaryPair T B :=
    ⟨TopCat.ofHom ⟨fun x => s (1,x.val),hc.comp (continuous_const.prodMk continuous_subtype_val)⟩,
      fun x hx => he x.val (not_not.mp hx).1⟩
  let F := relativeHomologyFunctor ℚ ℚ n
  refine ⟨F.map r a,?_⟩
  intro x hx
  have avoid (t : unitInterval) (y : Interior B) (hy : y.val ∈ V) : s (t,y.val) ≠ x.val :=
    fun h => hv' (show (t,y.val) ∈ W ×ˢ V from ⟨hw trivial,hy⟩) ⟨x,hx,h.symm⟩
  have hxl : x ∈ L := fun h => avoid 0 x h.2 (hz _)
  have Ht : PairHomotopy (pointMap hxl ≫ interiorLocalInclusion B x)
      (r ≫ interiorPointMap B x) := by
    refine ⟨⟨⟨fun z => s (z.1,z.2.val),hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩,fun y => hz y.val,fun _ => rfl⟩,?_⟩
    intro t y
    exact avoid t y.val (not_not.mp y.property).2
  have eq : F.map (pointMap hxl ≫ interiorLocalInclusion B x) =
      F.map (r ≫ interiorPointMap B x) :=
    (P202.PrismHomotopy.relativeHomology ℚ ℚ Ht n).1
  change F.map (interiorPointMap B x) (F.map r a) =
    F.map (interiorLocalInclusion B x) (o x)
  rw [← ModuleCat.comp_apply, ← F.map_comp, ← eq, F.map_comp, ModuleCat.comp_apply]
  exact congrArg (F.map (interiorLocalInclusion B x)) (ha x hxl)

theorem class_of_compact_values (hb : IsClosed B) (hp : Polyhedral (boundaryPair T B)) (n : ℕ)
    (A : Manifold n (Interior B)) (o : LocalChoice ℚ n (Interior B))
    (realize : ∀ K, IsCompact K → ∃ g, HasLocalValues ℚ o K g) :
    ∃! g, HasInteriorValues ℚ B n o g := by
  obtain ⟨K,hk,detect⟩ := compact_test hb hp n A
  obtain ⟨g,hg⟩ := realize_local_family hb hp n o realize K hk
  refine ⟨g,?_,?_⟩
  · intro x
    obtain ⟨w,hw⟩ := realize_local_family hb hp n o realize (insert x K) (hk.insert x)
    have he : g = w := detect g w fun y hy =>
      (hg y hy).trans (hw y (mem_insert_of_mem _ hy)).symm
    rw [he]
    exact hw x (mem_insert _ _)
  · intro w hw
    exact detect w g fun x hx => (hw x).trans (hg x hx).symm


lemma realize_compact (hb : IsClosed B) (hp : Polyhedral (boundaryPair T B)) (n : ℕ)
    (A : Manifold n (Interior B)) (o : LocalOrientation.Orientation ℚ A)
    (K : Set (Interior B)) (hk : IsCompact K) :
    ∃ g : H (boundaryPair T B) n, ∀ x ∈ K,
      Betti.push (interiorPointMap B x) n g =
        Betti.push (interiorLocalInclusion B x) n (o.val x) :=
  realize_local_family hb hp n o.val (fun L hl =>
    (P202.CompactOrientation.compactClass ℚ n _ A o L hl).exists) K hk

theorem oriented_class (hb : IsClosed B) (hp : Polyhedral (boundaryPair T B)) (n : ℕ)
    (A : Manifold n (Interior B)) (o : LocalOrientation.Orientation ℚ A) :
    ∃! g, HasInteriorValues ℚ B n o.val g :=
  class_of_compact_values hb hp n A o.val fun L hl =>
    (P202.CompactOrientation.compactClass ℚ n _ A o L hl).exists

end Core

open ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent

def realModel (d : ℕ) : E d ≃ₜ Coordinate (2*d) := by
  have he : Module.finrank ℝ (E d) = Module.finrank ℝ (Fin (2*d) → ℝ) := by
    unfold E
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,mul_comm]
  exact (ContinuousLinearEquiv.ofFinrankEq he).toHomeomorph.trans (Homeomorph.Set.univ _).symm

def interiorEquiv {X : Variety} {P : Pair.{0}} (M : Model X P) :
    Points X ≃ₜ Interior P.subspace :=
  M.embedding.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr M.image)

def smoothManifold {X : Variety} {P : Pair.{0}} (M : Model X P) (d : ℕ)
    (hx : good X) (hs : SmoothOfRelativeDimension d X.hom) :
    Manifold (2*d) (Interior P.subspace) := by
  have : Fact (good X) := ⟨hx⟩
  let e := interiorEquiv M
  have : SecondCountableTopology (Points X) := (smoothCharts X d hx hs).2.1
  have : T2Space P.space := M.separated
  refine ⟨inferInstance,e.symm.isEmbedding.secondCountableTopology,univ,?_⟩
  intro y
  obtain ⟨c,_,hc⟩ := Analytic.adapted_cover functor affine_sheaf etale_comparison X d hs (e.symm y)
  exact ⟨e.symm.toOpenPartialHomeomorph.trans (c.trans (realModel d).toOpenPartialHomeomorph),
    trivial,trivial,hc,trivial⟩

theorem smooth_detection {X : Variety} {P : Pair.{0}} (M : Model X P) (d : ℕ)
    (hx : good X) (hs : SmoothOfRelativeDimension d X.hom)
    (g w : H P (2*d : ℕ)) (h : ∀ x, valueAt M d g x = valueAt M d w x) : g = w := by
  have : T2Space P.space := M.separated
  have : CompactSpace P.space := M.compact
  have hb : IsClosed P.subspace := isOpen_compl_iff.mp (M.image ▸ M.embedding.isOpen_range)
  obtain ⟨K,_,hd⟩ := compact_test hb M.finite (2*d) (smoothManifold M d hx hs)
  apply hd g w
  intro x _
  obtain ⟨y,rfl⟩ := (interiorEquiv M).surjective x
  exact h y

theorem local_injective {T U : Type} [TopologicalSpace T] [TopologicalSpace U] [T2Space U]
    (f : T → U) (hf : IsOpenEmbedding f) (x : T) (n : ℕ) :
    Function.Injective (Betti.push (localMap f hf x) n) := by
  let F := relativeHomologyFunctor ℚ ℚ n
  let e := hf.toIsEmbedding.toHomeomorph
  let i := Duality.pairIso (localPair T x) (localPair (range f) (e x)) e
    (fun y => not_congr e.injective.eq_iff)
  let j := openLocalInclusion (range f) (e x)
  have he : localMap f hf x = i.hom ≫ j := PairMap.ext _ _ rfl
  have : IsIso (F.map j) := P202.LocalOrientation.openLocalInclusion_isIso ℚ _
    hf.isOpen_range (e x) n
  have hi : IsIso (F.map (localMap f hf x)) := by
    rw [he,F.map_comp]
    infer_instance
  exact (asIso (F.map (localMap f hf x))).toLinearEquiv.injective

theorem positive_agree {X U : Variety} {P : Pair.{0}} (M : Model X P) (d : ℕ)
    (j : U ⟶ X) (hj : IsOpenImmersion j.left) (hu : good U)
    (hs : SmoothOfRelativeDimension d U.hom)
    {g w : H P (2*d : ℕ)} (hg : Positive M d g) (hw : Positive M d w) (x : Points U) :
    valueAt M d g (Analytification.push j x) = valueAt M d w (Analytification.push j x) := by
  obtain ⟨V,k,p,hV,hk,⟨v,rfl⟩,hp⟩ := (smoothCharts U d hu hs).2.2 x
  let : Fact (good V) := ⟨hV⟩
  have hl := (etale_comparison p hp).1
  obtain ⟨c,hv,he⟩ := ((affineHomeomorph d).isLocalHomeomorph.comp hl) v
  have hkj : IsOpenImmersion (k ≫ j).left := inferInstanceAs (IsOpenImmersion (k.left ≫ j.left))
  have hf := M.embedding.comp ((openMaps (k ≫ j) inferInstance).comp
    c.open_source.isOpenEmbedding_subtypeVal)
  have hc : IsOpenEmbedding (fun y : c.source => coords d (Analytification.push p y.val)) := by
    change IsOpenEmbedding (c.source.domRestrict (affineHomeomorph d ∘ Analytification.push p))
    rw [he]
    exact c.isOpenEmbedding_restrict
  rw [← push_comp k j v]
  obtain ⟨a,ha,ha'⟩ := hg V (k ≫ j) p inferInstance hp c.source ⟨v,hv⟩ hf hc
  obtain ⟨b,hb,hb'⟩ := hw V (k ≫ j) p inferInstance hp c.source ⟨v,hv⟩ hf hc
  have hab : a = b := local_injective _ hc ⟨v,hv⟩ (2*d)
    ((Relative.cls_rep ha').symm.trans (Relative.cls_rep hb'))
  exact ha.symm.trans ((congrArg _ hab).trans hb)

theorem smooth_unique {X : Variety} {P : Pair.{0}} (M : Model X P) (d : ℕ)
    (hx : good X) (hs : SmoothOfRelativeDimension d X.hom)
    {g w : H P (2*d : ℕ)} (hg : Positive M d g) (hw : Positive M d w) : g = w := by
  apply smooth_detection M d hx hs
  intro x
  have h := positive_agree M d (𝟙 X) inferInstance hx hs hg hw x
  have he : Analytification.push (𝟙 X) x = x := Category.comp_id (x : origin ⟶ X)
  rwa [he] at h


/-- Determination in the actual projective pairs. The larger closed boundary
B removes the lower-dimensional exceptional locus as well as the old boundary.
No irreducibility is needed. -/
theorem projective_detection {n d : ℕ} {K A B : Set (projectiveSpace base n).left}
    (hk : IsClosed K) (ha : IsClosed A) (hb : IsClosed B) (hab : A ⊆ B) (hbk : B ⊆ K)
    (hd : topologicalKrullDim (B \ A : Set _) < (d : WithBot ℕ∞))
    {U : Variety} (i : U ⟶ projectiveSpace base n) (hi : IsImmersion i.left)
    (hr : range i.left.base = K \ B) (hu : good U) (hs : SmoothOfRelativeDimension d U.hom)
    (g w : H (algebraicPair K A) (2*d : ℕ))
    (h : ∀ (x : (algebraicPair K A).space) (hx : x ∉ (algebraicPair K A).subspace),
      x.val ∉ locus B → Betti.push (point _ x hx) (2*d : ℕ) g =
        Betti.push (point _ x hx) (2*d : ℕ) w) : g = w := by
  obtain ⟨N,_⟩ := realizationThm U n i hi K B hk hb hr
  have incl : (algebraicPair K A).subspace ⊆ (algebraicPair K B).subspace :=
    fun _ hx => hab hx
  apply (restrictionThm n d K A B hk ha hb hab hbk hd incl).1
  apply smooth_detection N d hu hs
  intro x
  let F := relativeHomologyFunctor ℚ ℚ (2*d : ℕ)
  let r := Triple.tripleProjection incl
  let t := point (algebraicPair K B) _ (outside N x)
  change F.map t (F.map r g) = F.map t (F.map r w)
  erw [← ModuleCat.comp_apply, ← F.map_comp, ← ModuleCat.comp_apply, ← F.map_comp]
  exact h (N.incl x) (fun hy => outside N x (incl hy)) (outside N x)

lemma local_congr {T : Type} [TopologicalSpace T] {P : Pair.{0}}
    (f g : T → P.space) (eq : f = g) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (x : T) (h : f x ∉ P.subspace) (k : g x ∉ P.subspace) (n : ℕ)
    (a : H (localPair T x) n) (z : H P n)
    (hv : Betti.push (localMap g hg x) n a = Betti.push (point P _ k) n z) :
    Betti.push (localMap f hf x) n a = Betti.push (point P _ h) n z := by
  subst g
  exact hv

/-- Positive local values restrict along an open immersion by functoriality
of localization at a point of the smaller open. -/
theorem positive_restrict {X U : Variety} {P : Pair.{0}} {d : ℕ} (M : Model X P)
    (j : U ⟶ X) (hj : IsOpenImmersion j.left) {B : Set P.space} (h : P.subspace ⊆ B)
    (N : Model U (boundaryPair P.space B))
    (e : ∀ x, N.incl x = M.incl (Analytification.push j x))
    {z : H P (2*d : ℕ)} (hz : Positive M d z) :
    Positive N d (Betti.push (Triple.tripleProjection h) (2*d : ℕ) z) := by
  intro V k p hk hp W x
  dsimp only
  have hkj : IsOpenImmersion (k ≫ j).left :=
    inferInstanceAs (IsOpenImmersion (k.left ≫ j.left))
  let F := relativeHomologyFunctor ℚ ℚ (2*d : ℕ)
  have ev (y : Points V) : N.incl (Analytification.push k y) =
      M.incl (Analytification.push (k ≫ j) y) := by rw [e,push_comp]
  unfold valueAt
  intro hf hg
  have eq : (fun y : W => N.incl (Analytification.push k y.val)) =
      (fun y : W => M.incl (Analytification.push (k ≫ j) y.val)) := funext fun y => ev y.val
  have hf' : IsOpenEmbedding (fun y : W => M.incl (Analytification.push (k ≫ j) y.val)) :=
    eq ▸ hf
  obtain ⟨a,ha,ha'⟩ := hz V (k ≫ j) p hkj hp W x hf' hg
  refine ⟨a,?_,ha'⟩
  unfold Betti.push
  erw [← ModuleCat.comp_apply, ← F.map_comp]
  exact local_congr (P := P) _ _ eq hf hf' x (fun hy => outside N _ (h hy))
    (outside M _) (2*d) a z ha


lemma cross_natural (C : Cross.{0}) {P Q P' Q' : Pair.{0}}
    (f : P ⟶ P') (g : Q ⟶ Q') (p q : ℕ) (x : H P p) (y : H Q q) :
    Betti.push (boxMap f g) (p+q : ℕ) (cross C P Q p q x y) =
      cross C P' Q' p q (Betti.push f p x) (Betti.push g q y) := by
  unfold cross
  erw [C.natural,DirectSum.lmap_lof,TensorProduct.map_tmul]
  rfl

def localBox (P Q : Pair.{0}) (a : P.space) (b : Q.space) :
    (box (localPair P.space a) (localPair Q.space b)).unionPair ≅
      localPair (box P Q).unionPair.space (a,b) :=
  Duality.pairIso _ _ (Homeomorph.refl _) (by
    intro x
    change x ≠ (a,b) ↔ x.1 ≠ a ∨ x.2 ≠ b
    rw [Ne,Prod.ext_iff,not_and_or])

/-- The local homology value of the product is the shuffle product of the
two local values, with the factors in the given order. -/
lemma product_value (C : Cross.{0}) (P Q : Pair.{0}) (p q : ℕ)
    (x : H P p) (y : H Q q) (a : P.space) (b : Q.space)
    (ha : a ∉ P.subspace) (hb : b ∉ Q.subspace) :
    Betti.push (point (box P Q).unionPair (a,b) (fun h => h.elim ha hb)) (p+q : ℕ)
      (cross C P Q p q x y) =
    Betti.push (localBox P Q a b).hom (p+q : ℕ)
      (cross C (localPair P.space a) (localPair Q.space b) p q
        (Betti.push (point P a ha) p x) (Betti.push (point Q b hb) q y)) := by
  rw [← cross_natural]
  let F := relativeHomologyFunctor ℚ ℚ (p+q : ℕ)
  let f := boxMap (point P a ha) (point Q b hb)
  let g := (localBox P Q a b).hom
  change _ = F.map g (F.map f (cross C P Q p q x y))
  rw [← ModuleCat.comp_apply, ← F.map_comp]
  rfl

/-- Once a class exists on the entire support, its restriction is the
unique positive class on each smooth open. -/
lemma restriction_positive_iff {X U : Variety} {P : Pair.{0}} {d : ℕ} (M : Model X P)
    (j : U ⟶ X) (hj : IsOpenImmersion j.left) {B : Set P.space} (h : P.subspace ⊆ B)
    (N : Model U (boundaryPair P.space B))
    (e : ∀ x, N.incl x = M.incl (Analytification.push j x))
    (hu : good U) (hs : SmoothOfRelativeDimension d U.hom)
    (hi : Function.Injective (Betti.push (Triple.tripleProjection h) (2*d : ℕ)))
    (hex : ∃ w, Positive M d w) (z : H P (2*d : ℕ)) :
    Positive M d z ↔ Positive N d (Betti.push (Triple.tripleProjection h) (2*d : ℕ) z) := by
  refine ⟨positive_restrict M j hj h N e, ?_⟩
  intro hz
  obtain ⟨w,hw⟩ := hex
  have eq : z = w := hi (smooth_unique N d hu hs hz (positive_restrict M j hj h N e hw))
  exact eq.symm ▸ hw


theorem productModel_of_polyhedral
    (hbox : ∀ P Q : Pair.{0}, Polyhedral P → Polyhedral Q → Polyhedral (box P Q).unionPair) :
    productModel := by
  intro X Y Z p q P Q M N hx hy hp
  let e := fun t => (Analytification.push p t, Analytification.push q t)
  have he : IsHomeomorph e := ComplexPoints.products p q hx hy hp
  let f := Prod.map M.incl N.incl ∘ e
  have hf : IsOpenEmbedding f :=
    (M.embedding.prodMap N.embedding).comp he.isOpenEmbedding
  have : CompactSpace P.space := M.compact
  have : CompactSpace Q.space := N.compact
  have : T2Space P.space := M.separated
  have : T2Space Q.space := N.separated
  refine ⟨⟨inferInstanceAs (CompactSpace (P.space × Q.space)),
    inferInstanceAs (T2Space (P.space × Q.space)),hbox _ _ M.finite N.finite,f,hf,?_⟩,
    fun _ => rfl⟩
  ext ⟨a,b⟩
  constructor
  · rintro ⟨t,h⟩
    change (M.incl (e t).1,N.incl (e t).2) = (a,b) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact fun h => h.elim (outside M _) (outside N _)
  · intro h
    have ha : a ∈ range M.incl := M.image.symm ▸
      (show a ∈ P.subspaceᶜ from fun h' => h (.inl h'))
    have hb : b ∈ range N.incl := N.image.symm ▸
      (show b ∈ Q.subspaceᶜ from fun h' => h (.inr h'))
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    obtain ⟨t,ht⟩ := he.bijective.2 (x,y)
    exact ⟨t,congrArg (Prod.map M.incl N.incl) ht⟩

/-- The remaining local orientation problem concerns the manifold only.
It involves no class on the compactification. -/
def ChartOrientation {X : Variety} {P : Pair.{0}} (M : Model X P) (d : ℕ)
    (o : LocalChoice ℚ (2*d) (Interior P.subspace)) : Prop :=
  ∀ (U : Variety) (j : U ⟶ X) (p : U ⟶ A d), IsOpenImmersion j.left → Etale p.left →
  ∀ (V : Set (Points U)) (x : V),
    let f := fun y : V => M.incl (Analytification.push j y.val)
    let g := fun y : V => coords d (Analytification.push p y.val)
    ∀ (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g),
    ∃ w : H (localPair V x) (2*d : ℕ),
      Betti.push (localMap f hf x) (2*d : ℕ) w =
        Betti.push (interiorLocalInclusion P.subspace
          (interiorEquiv M (Analytification.push j x.val))) (2*d : ℕ)
            (o (interiorEquiv M (Analytification.push j x.val))) ∧
      Represents (localPair (E d) (g x)) (2*d) (Finsupp.single (positiveSimplex d (g x)) 1)
        (Betti.push (localMap g hg x) (2*d : ℕ) w)

theorem smooth_of_chart_orientation {X : Variety} {P : Pair.{0}} (M : Model X P) (d : ℕ)
    (hx : good X) (hs : SmoothOfRelativeDimension d X.hom)
    (o : LocalOrientation.Orientation ℚ (smoothManifold M d hx hs))
    (ho : ChartOrientation M d o.val) : ∃! z, Positive M d z := by
  have : T2Space P.space := M.separated
  have : CompactSpace P.space := M.compact
  have hb : IsClosed P.subspace := isOpen_compl_iff.mp (M.image ▸ M.embedding.isOpen_range)
  obtain ⟨z,hz,_⟩ := oriented_class hb M.finite (2*d) (smoothManifold M d hx hs) o
  have hpos : Positive M d z := by
    intro U j p hj hp V x f g hf hg
    obtain ⟨w,hw,hr⟩ := ho U j p hj hp V x hf hg
    exact ⟨w, hw.trans (hz (interiorEquiv M (Analytification.push j x.val))).symm,hr⟩
  exact ⟨z,hpos,fun _ h => smooth_unique M d hx hs h hpos⟩

namespace ProductPair
open P202.Cellular P202Specs.RelativeParametrizations.Simplicial
open RepTheorySurvey.Geometric.RealPolynomialChartTriangulation
open Geometry Classical

/-- Transfer a finite geometric triangulation to the finite abstract pair. -/
lemma transfer {n : ℕ} {P : Pair.{0}} (K : ComplexOf n) (hk : K.faces.Finite)
    (g : K.space ≃ₜ P.space) (hs : subcomplexSpace K (g ⁻¹' P.subspace)) :
    Polyhedral P := by
  obtain ⟨L,hL,he⟩ := hs
  have hf : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hk.biUnion fun _ _ => Finset.finite_toSet _
  let := hf.fintype
  let a := (Fintype.equivFin K.vertices).symm
  let v := a.toEmbedding.trans (Function.Embedding.subtype (· ∈ K.vertices))
  have hv : K.vertices ⊆ range v := fun x hx =>
    ⟨a.symm ⟨x,hx⟩,congrArg Subtype.val (a.apply_symm_apply ⟨x,hx⟩)⟩
  let C := facesOf K v
  let D : Subcomplex C := ⟨facesOf L v,fun _ h => hL h⟩
  let e := (realize K v hv).trans g
  refine ⟨_,C,D,e.symm,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [mem_preimage,e.symm_apply_apply]
  change realize K v hv x ∈ g ⁻¹' P.subspace ↔ face K v x ∈ L.faces
  rw [he]
  change value K v x ∈ L.space ↔ _
  constructor
  · intro hx
    obtain ⟨s,hs,hy⟩ := SimplicialComplex.mem_space_iff.mp hx
    apply L.down_closed hs _ (K.nonempty_of_mem_faces x.property)
    exact contained K x.property (hL hs) (inside K v x) hy
  · exact fun h => SimplicialComplex.convexHull_subset_space h
      (intrinsicInterior_subset (inside K v x))

lemma polyhedral_of_sign {n : ℕ} {P : Pair.{0}} [CompactSpace P.space]
    (hc : IsClosed P.subspace) (f : P.space → Ambient n) (hf : IsEmbedding f)
    (R : Finset (MvPolynomial (Index n) ℝ))
    (hr : IsUnionOfSignCells R (range f)) (hs : IsUnionOfSignCells R (f '' P.subspace)) :
    Polyhedral P := by
  obtain ⟨K,e,hk,h⟩ := compactSignTriangulation _ R _ (isCompact_range hf.continuous) hr
  let g := e.trans hf.toHomeomorph.symm
  apply transfer K hk g
  apply closed_subcomplex hk _ (hc.preimage g.continuous)
  have eq : g ⁻¹' P.subspace = (fun x => (e x).val) ⁻¹' (f '' P.subspace) := by
    ext x
    have hx : f (g x) = (e x).val :=
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply (e x))
    simp only [mem_preimage, ← hx, hf.injective.mem_set_image]
  rw [eq]
  exact h _ hs

variable {m n : ℕ} {K : P202.Cellular.AbstractSimplicialComplex (Fin m)}

def totalTest (i : Fin m → Index n) : MvPolynomial (Index n) ℝ :=
  ∑ j, MvPolynomial.X (i j) - 1

lemma rebuild (x : K.Realization) (i : Fin m → Index n) (y : Ambient n)
    (hz : ∀ j, x.val.weights j = 0 ↔ y (i j) = 0)
    (hn : ∀ j, 0 ≤ y (i j)) (ht : MvPolynomial.eval y (totalTest i) = 0) :
    ∃ z : K.Realization, (∀ j, z.val.weights j = y (i j)) ∧
      z.val.weights.support = x.val.weights.support := by
  have hy : ∑ j, y (i j) = 1 := by
    simpa [totalTest, MvPolynomial.eval_sum,sub_eq_zero] using ht
  let p : Convexity.StdSimplex ℝ (Fin m) :=
    { weights := Finsupp.equivFunOnFinite.symm (y ∘ i)
      nonneg := hn
      total := by rw [Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)]; exact hy }
  have he : p.weights.support = x.val.weights.support := by
    ext j
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    exact not_congr (hz j).symm
  exact ⟨⟨p,by rw [he]; exact x.property⟩,fun _ => rfl,he⟩

lemma closed {P : Pair.{0}} (hp : Polyhedral P) : IsClosed P.subspace := by
  rcases P.subspace.eq_empty_or_nonempty with h|h
  · rw [h]; exact isClosed_empty
  obtain ⟨D,rfl⟩ := Supports.good P hp h
  exact D.closed

def test (R : Finset (MvPolynomial (Index n) ℝ)) (x y : Ambient n) :=
  ∀ p ∈ R, (0 ≤ MvPolynomial.eval x p ↔ 0 ≤ MvPolynomial.eval y p) ∧
    (MvPolynomial.eval x p ≤ 0 ↔ MvPolynomial.eval y p ≤ 0)

lemma test.zero {R : Finset (MvPolynomial (Index n) ℝ)} {x y : Ambient n}
    (h : test R x y) (p) (hp : p ∈ R) :
    MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval y p = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff]
  exact and_congr (h p hp).2 (h p hp).1

lemma sign_of_forward {R : Finset (MvPolynomial (Index n) ℝ)} {S : Set (Ambient n)}
    (h : ∀ x y, test R x y → x ∈ S → y ∈ S) : IsUnionOfSignCells R S :=
  fun x y he => ⟨h x y he,h y x fun p hp => ⟨(he p hp).1.symm,(he p hp).2.symm⟩⟩

lemma change_weights {R : Finset (MvPolynomial (Index n) ℝ)} {x y : Ambient n}
    (h : test R x y) (hx : ∀ j, MvPolynomial.X j ∈ R)
    (i : Fin m → Index n) (hi : totalTest i ∈ R)
    (a : K.Realization) (he : ∀ j, x (i j) = a.val.weights j) :
    ∃ z : K.Realization, (∀ j, z.val.weights j = y (i j)) ∧
      z.val.weights.support = a.val.weights.support := by
  apply rebuild a i y
  · intro j
    simpa [he] using h.zero _ (hx (i j))
  · intro j
    have ht := (h _ (hx (i j))).1
    simp only [MvPolynomial.eval_X,he] at ht
    exact ht.mp (a.val.nonneg _)
  · apply (h.zero _ hi).mp
    have ht : ∑ j, a.val.weights j = 1 :=
      (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans a.val.total
    simp [totalTest,he,ht]

variable {l : ℕ} {L : P202.Cellular.AbstractSimplicialComplex (Fin l)}

def pack (i : (Fin m ⊕ Fin l) ↪ Index n) (a : K.Realization) (b : L.Realization) :
    Ambient n := Function.extend i (Sum.elim (fun j => a.val.weights j)
      (fun j => b.val.weights j)) (fun _ => 0)

lemma pack_left (i : (Fin m ⊕ Fin l) ↪ Index n) (a : K.Realization) (b : L.Realization)
    (j : Fin m) : pack i a b (i (.inl j)) = a.val.weights j :=
  i.injective.extend_apply (Sum.elim (fun j => a.val.weights j)
    (fun j => b.val.weights j)) (fun _ => 0) (.inl j)

lemma pack_right (i : (Fin m ⊕ Fin l) ↪ Index n) (a : K.Realization) (b : L.Realization)
    (j : Fin l) : pack i a b (i (.inr j)) = b.val.weights j :=
  i.injective.extend_apply (Sum.elim (fun j => a.val.weights j)
    (fun j => b.val.weights j)) (fun _ => 0) (.inr j)

def testsFor (i : (Fin m ⊕ Fin l) ↪ Index n) : Finset (MvPolynomial (Index n) ℝ) :=
  insert (totalTest (i ∘ Sum.inl)) (insert (totalTest (i ∘ Sum.inr))
    (Finset.univ.image MvPolynomial.X))

lemma pack_replace (i : (Fin m ⊕ Fin l) ↪ Index n) (a : K.Realization) (b : L.Realization)
    (y : Ambient n) (h : test (testsFor i) (pack i a b) y) :
    ∃ u : K.Realization, ∃ v : L.Realization, pack i u v = y ∧
      u.val.weights.support = a.val.weights.support ∧
      v.val.weights.support = b.val.weights.support := by
  have hx (j) : MvPolynomial.X j ∈ testsFor i :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  obtain ⟨u,hu,hu'⟩ := change_weights h hx (i ∘ Sum.inl) (by simp [testsFor]) a (pack_left i a b)
  obtain ⟨v,hv,hv'⟩ := change_weights h hx (i ∘ Sum.inr) (by simp [testsFor]) b (pack_right i a b)
  refine ⟨u,v,?_,hu',hv'⟩
  ext j
  by_cases hj : j ∈ range i
  · obtain ⟨k,rfl⟩ := hj
    cases k with
    | inl t => exact (pack_left i u v t).trans (hu t)
    | inr t => exact (pack_right i u v t).trans (hv t)
  · have hz := h.zero _ (hx j)
    simp only [MvPolynomial.eval_X,pack,Function.extend_apply' _ _ _ hj] at hz ⊢
    exact (hz.mp trivial).symm


lemma pack_embedding (i : (Fin m ⊕ Fin l) ↪ Index n) :
    IsEmbedding (fun z : K.Realization × L.Realization => pack i z.1 z.2) := by
  have : CompactSpace K.Realization :=
    ⟨P202.Topology.finiteRealization_compact K (Set.toFinite _)⟩
  have : CompactSpace L.Realization :=
    ⟨P202.Topology.finiteRealization_compact L (Set.toFinite _)⟩
  apply IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · apply continuous_pi
    intro j
    by_cases hj : j ∈ range i
    · obtain ⟨k,rfl⟩ := hj
      cases k with
      | inl t =>
        simp only [pack_left]
        exact (P202.Topology.continuous_realization_weight K t).comp continuous_fst
      | inr t =>
        simp only [pack_right]
        exact (P202.Topology.continuous_realization_weight L t).comp continuous_snd
    · simp only [pack,Function.extend_apply' _ _ _ hj]
      exact continuous_const
  · intro z w h
    apply Prod.ext
    · apply Subtype.ext
      ext j
      simpa only [pack_left] using congrFun h (i (.inl j))
    · apply Subtype.ext
      ext j
      simpa only [pack_right] using congrFun h (i (.inr j))

def slots (m l : ℕ) : (Fin m ⊕ Fin l) ↪ Index (m+l) where
  toFun x := ((finSumFinEquiv x).castSucc,0,false)
  inj' := by
    intro x y h
    exact finSumFinEquiv.injective (Fin.castSucc_injective _ (congrArg Prod.fst h))

theorem polyhedral_box (P Q : Pair.{0}) (hp : Polyhedral P) (hq : Polyhedral Q) :
    Polyhedral (box P Q).unionPair := by
  have hc : IsClosed (box P Q).unionPair.subspace :=
    ((closed hp).preimage (continuous_fst (Y := Q.space))).union
      ((closed hq).preimage continuous_snd)
  obtain ⟨m,K,A,e,he⟩ := hp
  obtain ⟨l,L,D,g,hg⟩ := hq
  let i := slots m l
  let f := fun z : P.space × Q.space => pack i (e z.1) (g z.2)
  have : CompactSpace K.Realization :=
    ⟨P202.Topology.finiteRealization_compact K (Set.toFinite _)⟩
  have : CompactSpace L.Realization :=
    ⟨P202.Topology.finiteRealization_compact L (Set.toFinite _)⟩
  have : CompactSpace (box P Q).unionPair.space :=
    (e.prodCongr g).symm.compactSpace
  have hf : IsEmbedding f := (pack_embedding i).comp (e.prodCongr g).isEmbedding
  apply polyhedral_of_sign hc f hf (testsFor i)
  · apply sign_of_forward
    rintro _ y h ⟨z,rfl⟩
    obtain ⟨u,v,hu,_,_⟩ := pack_replace i (e z.1) (g z.2) y h
    exact ⟨(e.symm u,g.symm v),by simpa [f] using hu⟩
  · apply sign_of_forward
    rintro _ y h ⟨z,hz,rfl⟩
    obtain ⟨u,v,hu,h₁,h₂⟩ := pack_replace i (e z.1) (g z.2) y h
    refine ⟨(e.symm u,g.symm v),?_,by simpa [f] using hu⟩
    change z.1 ∈ P.subspace ∨ z.2 ∈ Q.subspace at hz
    change e.symm u ∈ P.subspace ∨ g.symm v ∈ Q.subspace
    rw [he,hg] at hz ⊢
    simp only [mem_preimage,Homeomorph.apply_symm_apply]
    change u.val.weights.support ∈ A.complex.simplices ∨ v.val.weights.support ∈ D.complex.simplices
    rw [h₁,h₂]
    exact hz

end ProductPair

theorem productModelThm : productModel := productModel_of_polyhedral ProductPair.polyhedral_box


section Simplex
open Relative

lemma simplex_cycle {T : Type} [TopologicalSpace T] {n : ℕ} (a : T)
    (σ : Simplex (TopCat.of T) n)
    (hσ : ∀ z, simplexEquiv (TopCat.of T) n σ z = a → ∀ i, z.weights i ≠ 0) :
    Relative.Closed (rel (localPair T a)) (Finsupp.single σ 1) := by
  rintro r rfl
  let P := localPair T a
  change project (rel P) r (boundary ℚ ℚ P.space r (Finsupp.single σ 1)) = 0
  erw [P202.SingularChains.boundary_single, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : InSubspace P r (P202Specs.SingularChains.face i σ) := by
    intro x
    change simplexEquiv (TopCat.of T) r (P202Specs.SingularChains.face i σ) x ≠ a
    rw [P202.SingularChains.simplexEquiv_face]
    intro hx
    apply hσ _ hx i
    rw [P202.SingularChains.faceInclusion_weights]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j,h⟩; exact Fin.succAbove_ne i j h)
  obtain ⟨τ,hτ⟩ := (P202.RelativeSingularChains.simplex_image P r _).mpr hi
  have hm := P202.SingularChains.chainMap_single ℚ ℚ P.inclusion r τ 1
  rw [hτ] at hm
  erw [map_zsmul, ← hm,project_map _ P.inclusion
    (cokernel.condition (inclusion (ordinaryFunctor ℚ ℚ) P)),smul_zero]

lemma center_weights (d : ℕ) (a : E d) (z : Convexity.StdSimplex ℝ (Fin (2*d+1)))
    (hz : simplexEquiv (TopCat.of (E d)) (2*d) (positiveSimplex d a) z = a) :
    ∀ i, z.weights i = (2*(d : ℝ)+1)⁻¹ := by
  let b := (2*(d : ℝ)+1)⁻¹
  unfold positiveSimplex at hz
  rw [Equiv.apply_symm_apply] at hz
  have hc (i : Fin d) : z.weights ⟨2*i.val+1,by omega⟩ = b ∧
      z.weights ⟨2*i.val+2,by omega⟩ = b := by
    have he : a i + ((z.weights ⟨2*i.val+1,by omega⟩ - b : ℝ) : ℂ) +
        ((z.weights ⟨2*i.val+2,by omega⟩ - b : ℝ) : ℂ) * Complex.I = a i := congrFun hz i
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp at hr hi
    exact ⟨by linarith,by linarith⟩
  have hs (j : Fin (2*d)) : z.weights j.succ = b := by
    let i : Fin d := ⟨j.val/2,by omega⟩
    have h : j.succ = (⟨2*i.val+1,by omega⟩ : Fin (2*d+1)) ∨
        j.succ = (⟨2*i.val+2,by omega⟩ : Fin (2*d+1)) := by
      simp only [Fin.ext_iff,Fin.val_succ,i]
      omega
    rcases h with h|h
    · rw [h]; exact (hc i).1
    · rw [h]; exact (hc i).2
  have ht : ∑ j, z.weights j = 1 :=
    (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans z.total
  rw [Fin.sum_univ_succ] at ht
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat] at ht
  intro i
  refine Fin.cases ?_ hs i
  have hb : (2*(d : ℝ)+1)*b = 1 := mul_inv_cancel₀ (by positivity)
  change z.weights 0 = b
  linarith

def standardClass (d : ℕ) (a : E d) : H (localPair (E d) a) (2*d : ℕ) :=
  cls (rel (localPair (E d) a)) (2*d) (Finsupp.single (positiveSimplex d a) 1)

lemma standard_rep (d : ℕ) (a : E d) :
    Represents (localPair (E d) a) (2*d) (Finsupp.single (positiveSimplex d a) 1)
      (standardClass d a) := by
  apply rep_cls
  apply simplex_cycle
  intro z hz i
  rw [center_weights d a z hz i]
  positivity

end Simplex

namespace ComplexOrientation
open Filter
variable {d : ℕ}

-- Along a complex affine line through two nonsingular maps only finitely
-- many parameter values can be singular.
lemma linear_path (D : E d →L[ℂ] E d) (hD : Function.Injective D) :
    ∃ p : Path (0 : ℂ) 1, ∀ t (x : E d), x ≠ 0 → x - p t • (x - D x) ≠ 0 := by
  let L : Module.End ℂ (E d) := LinearMap.id - D.toLinearMap
  let S := {z : ℂ | ∃ x : E d, x ≠ 0 ∧ x - z • (x - D x) = 0}
  have sub : S ⊆ Inv.inv '' spectrum ℂ L := by
    rintro z ⟨x,hx,he⟩
    have hz : z ≠ 0 := by
      rintro rfl
      simp [hx] at he
    refine ⟨z⁻¹,Module.End.hasEigenvalue_iff_mem_spectrum.mp
      (Module.End.hasEigenvalue_of_hasEigenvector (x := x) ?_), inv_inv z⟩
    rw [Module.End.hasEigenvector_iff]
    refine ⟨?_,hx⟩
    rw [Module.End.mem_eigenspace_iff]
    change x - D x = z⁻¹ • x
    exact (inv_smul_eq_iff₀ hz).mpr (sub_eq_zero.mp he) |>.symm
  have fin : S.Finite := ((Module.End.finite_spectrum L).image _).subset sub
  have pc := fin.countable.isPathConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have h0 : (0 : ℂ) ∈ Sᶜ := by
    rintro ⟨x,hx,h⟩
    simp [hx] at h
  have h1 : (1 : ℂ) ∈ Sᶜ := by
    rintro ⟨x,hx,h⟩
    simp at h
    exact hx (hD (h.trans (map_zero D).symm))
  obtain ⟨p,hp⟩ := pc.joinedIn _ h0 _ h1
  exact ⟨p,fun t x hx he => hp t ⟨x,hx,he⟩⟩

lemma derivative_bound {f : E d → E d} {a : E d} {D : E d →L[ℂ] E d}
    (hf : HasFDerivAt f D a) (hD : Function.Injective D) :
    ∀ᶠ y in 𝓝 a, y ≠ a → ‖f y - f a - D (y-a)‖ < ‖D (y-a)‖ := by
  obtain ⟨K,hK,h⟩ := D.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hD)
  have hk : 0 < (K : ℝ) := hK
  filter_upwards [hf.isLittleO.def (show 0 < 1 / (2 * (K : ℝ)) by positivity)] with y hy
  intro hya
  have hd : 0 < ‖D (y-a)‖ := norm_pos_iff.mpr (fun e =>
    hya (sub_eq_zero.mp (hD (e.trans (map_zero D).symm))))
  have he : ‖y-a‖ ≤ (K : ℝ) * ‖D (y-a)‖ := by
    simpa [dist_eq_norm] using h.le_mul_dist (y-a) 0
  refine hy.trans_lt ?_
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  nlinarith

open P202Specs.PrismHomotopy

variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]

def centered (g : T → E d) (hg : IsOpenEmbedding g) (x : T) :
    localPair T x ⟶ localPair (E d) 0 :=
  ⟨TopCat.ofHom ⟨fun y => g y - g x,hg.continuous.sub continuous_const⟩,
    fun _ hy h => hy (hg.injective (sub_eq_zero.mp h))⟩

lemma centered_equiv [T2Space T] {g h : T → E d} (hg : IsOpenEmbedding g)
    (hh : IsOpenEmbedding h) (x : T) {f : E d → E d} {D : E d →L[ℂ] E d}
    (hf : HasFDerivAt f D (g x)) (hD : Function.Injective D)
    (he : ∀ᶠ y in 𝓝 x, h y = f (g y)) (n : ℕ) :
    Betti.push (centered g hg x) n = Betti.push (centered h hh x) n := by
  have near := hg.continuous.continuousAt (x := x) |>.eventually (derivative_bound hf hD)
  obtain ⟨V,hs,hv,hx⟩ := mem_nhds_iff.mp (he.and near)
  let a : V := ⟨x,hx⟩
  let j := openLocalInclusion V a
  let F := relativeHomologyFunctor ℚ ℚ n
  have : IsIso (F.map j) := P202.LocalOrientation.openLocalInclusion_isIso ℚ V hv a n
  suffices H : F.map (j ≫ centered g hg x) = F.map (j ≫ centered h hh x) by
    rw [F.map_comp,F.map_comp] at H
    exact congrArg ModuleCat.Hom.hom ((cancel_epi (F.map j)).mp H)
  let v := fun y : V => g y.val - g x
  have cv : Continuous v := (hg.continuous.comp continuous_subtype_val).sub continuous_const
  have nv (y : V) (hy : y ≠ a) : v y ≠ 0 :=
    fun e => hy (Subtype.ext (hg.injective (sub_eq_zero.mp e)))
  let k : localPair V a ⟶ localPair (E d) 0 :=
    ⟨TopCat.ofHom ⟨fun y => D (v y),D.continuous.comp cv⟩,
      fun y hy e => nv y hy (hD (e.trans (map_zero D).symm))⟩
  obtain ⟨p,hp⟩ := linear_path D hD
  have L : PairHomotopy (j ≫ centered g hg x) k := by
    refine ⟨⟨⟨fun z => v z.2 - p z.1 • (v z.2 - D (v z.2)),?_⟩,?_,?_⟩,?_⟩
    · exact (cv.comp continuous_snd).sub ((p.continuous.comp continuous_fst).smul
        ((cv.comp continuous_snd).sub (D.continuous.comp (cv.comp continuous_snd))))
    · intro y
      simp only [Path.source,zero_smul,sub_zero]
      rfl
    · intro y
      simp only [Path.target,one_smul,sub_sub_cancel]
      rfl
    · intro t y
      exact hp t _ (nv _ y.property)
  let r := fun y : V => h y.val - h x - D (v y)
  have cr : Continuous r := ((hh.continuous.comp continuous_subtype_val).sub
    continuous_const).sub (D.continuous.comp cv)
  have R : PairHomotopy k (j ≫ centered h hh x) := by
    refine ⟨⟨⟨fun z => D (v z.2) + (z.1 : ℝ) • r z.2,?_⟩,?_,?_⟩,?_⟩
    · exact (D.continuous.comp (cv.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (cr.comp continuous_snd))
    · intro y
      simp only [Set.Icc.coe_zero,zero_smul,add_zero]
      rfl
    · intro y
      simp only [Set.Icc.coe_one,one_smul,r,add_sub_cancel]
      rfl
    · rintro t ⟨y,hy⟩ eq
      change D (v y) + (t : ℝ) • r y = 0 at eq
      have heq : ‖D (v y)‖ = ‖(t : ℝ) • r y‖ :=
        (congrArg norm (eq_neg_of_add_eq_zero_left eq)).trans (norm_neg _)
      have hlt : ‖r y‖ < ‖D (v y)‖ := by
        dsimp only [r]
        rw [(hs y.property).1,he.self_of_nhds]
        exact (hs y.property).2 (fun h' => hy (Subtype.ext (hg.injective h')))
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1] at heq
      exact hlt.not_ge (heq.le.trans (mul_le_of_le_one_left (norm_nonneg _) t.property.2))
  exact (P202.PrismHomotopy.relativeHomology ℚ ℚ L n).1.trans
    (P202.PrismHomotopy.relativeHomology ℚ ℚ R n).1

lemma centered_change [T2Space T] {g h : T → E d} (hg : IsOpenEmbedding g)
    (hh : IsOpenEmbedding h) (x : T) {f k : E d → E d}
    (hf : AnalyticAt ℂ f (g x)) (hk : AnalyticAt ℂ k (h x))
    (he : ∀ᶠ y in 𝓝 x, h y = f (g y)) (he' : ∀ᶠ y in 𝓝 x, g y = k (h y)) (n : ℕ) :
    Betti.push (centered g hg x) n = Betti.push (centered h hh x) n := by
  have h₁ := hf.differentiableAt.hasFDerivAt
  rw [he.self_of_nhds] at hk
  have h₂ := hk.differentiableAt.hasFDerivAt
  have hinv : k ∘ f =ᶠ[𝓝 (g x)] id := by
    rw [← hg.map_nhds_eq]
    change ∀ᶠ z in Filter.map g (𝓝 x), k (f z) = z
    rw [eventually_map]
    filter_upwards [he,he'] with y hy hy'
    exact (congrArg k hy.symm).trans hy'.symm
  have hid := (h₂.comp (g x) h₁).congr_of_eventuallyEq hinv.symm
  have eq := hid.unique (hasFDerivAt_id _)
  apply centered_equiv hg hh x h₁ _ he
  exact Function.Injective.of_comp (g := fderiv ℂ f (g x))
    (f := fderiv ℂ k (f (g x))) (by
      change Function.Injective ((fderiv ℂ k (f (g x))).comp (fderiv ℂ f (g x)))
      rw [eq]
      exact Function.injective_id)

def atMap (i : T → U) (hi : IsOpenEmbedding i) (x : T) (a : U) (e : i x = a) :
    localPair T x ⟶ localPair U a :=
  ⟨TopCat.ofHom ⟨i,hi.continuous⟩,fun _ hy h => hy (hi.injective (h.trans e.symm))⟩

lemma at_bijective [T2Space U] {i : T → U} (hi : IsOpenEmbedding i)
    (x : T) (a : U) (e : i x = a) (n : ℕ) :
    Function.Bijective (Betti.push (atMap i hi x a e) n) := by
  subst a
  let F := relativeHomologyFunctor ℚ ℚ n
  let f := hi.toIsEmbedding.toHomeomorph
  let k := P202.LocalOrientation.localPairIsoOfHomeomorph f x
  let j := openLocalInclusion (range i) (f x)
  have : IsIso (F.map j) := P202.LocalOrientation.openLocalInclusion_isIso ℚ _
    hi.isOpen_range (f x) n
  have : IsIso (F.map (k.hom ≫ j)) := by rw [F.map_comp]; infer_instance
  exact (asIso (F.map (k.hom ≫ j))).toLinearEquiv.bijective

def translate (a : E d) : localPair (E d) a ⟶ localPair (E d) 0 :=
  ⟨TopCat.ofHom ⟨fun y => y - a,continuous_id.sub continuous_const⟩,
    fun _ h e => h (sub_eq_zero.mp e)⟩

lemma translate_bijective (a : E d) (n : ℕ) :
    Function.Bijective (Betti.push (translate a) n) :=
  at_bijective (i := fun y => y - a) (Homeomorph.subRight a).isOpenEmbedding a 0 (sub_self a) n

lemma translate_standard (a : E d) :
    Betti.push (translate a) (2*d : ℕ) (standardClass d a) = standardClass d 0 := by
  have h := Relative.rep_push (translate a) (standard_rep d a)
  have e : ((chainMap ℚ ℚ (translate a).map).f (2*d)).hom
      (Finsupp.single (positiveSimplex d a) 1) = Finsupp.single (positiveSimplex d 0) 1 := by
    erw [P202.SingularChains.chainMap_single]
    congr 1
    apply (simplexEquiv (TopCat.of (E d)) (2*d)).injective
    erw [P202.SingularChains.simplexEquiv_postcomp]
    simp only [positiveSimplex,Equiv.apply_symm_apply]
    ext z i : 2
    change (a i + _ + _ - a i : ℂ) = (0 : E d) i + _ + _
    simp only [Pi.zero_apply]
    abel
  rw [e] at h
  exact (Relative.cls_rep h).symm

lemma push_comp_apply {P Q S : Pair.{0}} (i : P ⟶ Q) (j : Q ⟶ S)
    (n : ℕ) (a : H P n) :
    Betti.push j n (Betti.push i n a) = Betti.push (i ≫ j) n a := by
  unfold Betti.push
  rw [CategoryTheory.Functor.map_comp]
  rfl

lemma centered_bijective {g : T → E d} (hg : IsOpenEmbedding g) (x : T) (n : ℕ) :
    Function.Bijective (Betti.push (centered g hg x) n) := by
  have eq : ⇑(Betti.push (centered g hg x) n) =
      Betti.push (translate (g x)) n ∘ Betti.push (localMap g hg x) n :=
    funext fun y => (push_comp_apply (localMap g hg x) (translate (g x)) n y).symm
  rw [eq]
  exact (translate_bijective _ _).comp (at_bijective hg x _ rfl n)

variable {M : Type} [TopologicalSpace M] {R : M → (M → ℂ) → Prop}

def Adapt (R : M → (M → ℂ) → Prop) (i : T → M) (g : T → E d) : Prop :=
  ∀ (x : T) (φ : M → ℂ) (ψ : E d → ℂ), (∀ᶠ y in 𝓝 x, φ (i y) = ψ (g y)) →
    (R (i x) φ ↔ AnalyticAt ℂ ψ (g x))

omit [TopologicalSpace M] in
lemma Adapt.comp {i : T → M} {g : T → E d} (ha : Adapt R i g)
    {k : U → T} (hk : IsOpenEmbedding k) : Adapt R (i ∘ k) (g ∘ k) := by
  intro x φ ψ h
  apply ha
  rw [← hk.map_nhds_eq,eventually_map]
  exact h

lemma transition {i : T → M} {g h : T → E d} (hi : IsOpenEmbedding i)
    (hg : IsOpenEmbedding g) (ha : Adapt R i g) (hb : Adapt R i h) (x : T) :
    ∃ f : E d → E d, AnalyticAt ℂ f (g x) ∧ ∀ᶠ y in 𝓝 x, h y = f (g y) := by
  let : Nonempty T := ⟨x⟩
  let f := h ∘ Function.invFun g
  have hf (y) : h y = f (g y) := congrArg h (Function.leftInverse_invFun hg.injective y).symm
  refine ⟨f,?_,Eventually.of_forall hf⟩
  apply AnalyticAt.pi (f := fun j y => f y j)
  intro j
  let φ := fun z => h (Function.invFun i z) j
  have hφ (y) : φ (i y) = h y j :=
    congrArg (fun u => h u j) (Function.leftInverse_invFun hi.injective y)
  apply (ha x φ (fun z => f z j) (Eventually.of_forall fun y =>
    (hφ y).trans (congrFun (hf y) j))).mp
  exact (hb x φ (fun z => z j) (Eventually.of_forall hφ)).mpr
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).analyticAt (h x))

/-- Local normalization for a parametrized chart with specified centre.
Keeping the image point explicit avoids transports in local homology. -/
def Normal (i : T → M) (hi : IsOpenEmbedding i) (g : T → E d) (hg : IsOpenEmbedding g)
    (x : T) (a : M) (e : i x = a) (z : LocalGroup ℚ M a (2*d)) : Prop :=
  ∃ w, Betti.push (atMap i hi x a e) (2*d : ℕ) w = z ∧
    Betti.push (centered g hg x) (2*d : ℕ) w = standardClass d 0

lemma normal_exists {i : T → M} (hi : IsOpenEmbedding i) {g : T → E d}
    (hg : IsOpenEmbedding g) (x : T) (a : M) (e : i x = a) :
    ∃ z, Normal i hi g hg x a e z := by
  obtain ⟨w,h⟩ := (centered_bijective hg x (2*d)).surjective (standardClass d 0)
  exact ⟨_,w,rfl,h⟩

lemma normal_comp [T2Space T] {i : T → M} (hi : IsOpenEmbedding i)
    {g : T → E d} (hg : IsOpenEmbedding g) {k : U → T} (hk : IsOpenEmbedding k)
    (y : U) (x : T) (ex : k y = x) (a : M) (e : i x = a) (z : LocalGroup ℚ M a (2*d)) :
    Normal i hi g hg x a e z ↔
      Normal (i ∘ k) (hi.comp hk) (g ∘ k) (hg.comp hk) y a ((congrArg i ex).trans e) z := by
  subst x
  let j := localMap k hk y
  constructor
  · rintro ⟨w,hw,hw'⟩
    obtain ⟨v,hv⟩ := (at_bijective hk y _ rfl (2*d)).surjective w
    change Betti.push j (2*d : ℕ) v = w at hv
    subst w
    rw [push_comp_apply] at hw hw'
    exact ⟨v,hw,hw'⟩
  · rintro ⟨v,hv,hv'⟩
    refine ⟨Betti.push j (2*d : ℕ) v,?_,?_⟩
    · rw [push_comp_apply]; exact hv
    · rw [push_comp_apply]; exact hv'

lemma normal_unique [T2Space M] {i : T → M} (hi : IsOpenEmbedding i)
    {g : T → E d} (hg : IsOpenEmbedding g) (hg' : Adapt R i g)
    {j : U → M} (hj : IsOpenEmbedding j) {h : U → E d} (hh : IsOpenEmbedding h)
    (hh' : Adapt R j h) (x : T) (y : U) (a : M) (e : i x = a) (e' : j y = a)
    {z w : LocalGroup ℚ M a (2*d)}
    (hz : Normal i hi g hg x a e z) (hw : Normal j hj h hh y a e' w) : z = w := by
  have : T2Space T := hi.toIsEmbedding.t2Space
  have : T2Space U := hj.toIsEmbedding.t2Space
  let V := i ⁻¹' range j
  let l : V → T := Subtype.val
  have hl : IsOpenEmbedding l := (hj.isOpen_range.preimage hi.continuous).isOpenEmbedding_subtypeVal
  let b : V := ⟨x,y,e'.trans e.symm⟩
  let k : V → U := fun v => hj.toIsEmbedding.toHomeomorph.symm ⟨i (l v),v.property⟩
  have eq : j ∘ k = i ∘ l := funext fun v =>
    congrArg Subtype.val (hj.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨i (l v),v.property⟩)
  have hk : IsOpenEmbedding k := hj.of_comp k (eq.symm ▸ hi.comp hl)
  have ek : k b = y := hj.injective ((congrFun eq b).trans (e.trans e'.symm))
  obtain ⟨u,hu,hu'⟩ := (normal_comp hi hg hl b x rfl a e z).mp hz
  obtain ⟨v,hv,hv'⟩ := (normal_comp hj hh hk b y ek a e' w).mp hw
  have ha := hg'.comp hl
  have hb : Adapt R (i ∘ l) (h ∘ k) := eq ▸ hh'.comp hk
  obtain ⟨f,hf,ef⟩ := transition (hi.comp hl) (hg.comp hl) ha hb b
  obtain ⟨p,hp,ep⟩ := transition (hi.comp hl) (hh.comp hk) hb ha b
  rw [centered_change (hg.comp hl) (hh.comp hk) b hf hp ef ep] at hu'
  have huv := (centered_bijective (hh.comp hk) b (2*d)).injective (hu'.trans hv'.symm)
  subst v
  have hm : atMap (i ∘ l) (hi.comp hl) b a e =
      atMap (j ∘ k) (hj.comp hk) b a ((congrArg j ek).trans e') := by
    apply PairMap.ext
    ext t
    exact congrFun eq.symm t
  rw [hm] at hu
  exact hu.symm.trans hv

open P202Specs.CompactOrientation P202.CompactOrientation

lemma euclidean_values (K : Set (E d)) (hK : IsCompact K) :
    ∃ u : SupportedGroup ℚ (E d) K (2*d), ∀ (x : E d) (hx : x ∈ K),
      Betti.push (translate x) (2*d : ℕ) (restrictPoint ℚ hx (2*d) u) = standardClass d 0 := by
  obtain ⟨r,hr,h⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let B := Metric.closedBall (0 : E d) r
  have hz : (0 : E d) ∈ B := Metric.mem_closedBall_self hr.le
  obtain ⟨v,hv⟩ := (P202.LocalOrientation.closedBall_restrictPoint_bijective ℚ hz (2*d)).2
    (standardClass d 0)
  refine ⟨Betti.push (supportMap h) (2*d : ℕ) v,?_⟩
  intro x hx
  have cs : Continuous (fun z : unitInterval × E d => z.2 - (z.1 : ℝ) • x) := by fun_prop
  have L : PairHomotopy (pointMap hz) (pointMap (h hx) ≫ translate x) := by
    refine ⟨⟨⟨_,cs⟩,?_,?_⟩,?_⟩
    · intro y
      simp only [Set.Icc.coe_zero,zero_smul,sub_zero]
      rfl
    · intro y
      simp only [Set.Icc.coe_one,one_smul]
      rfl
    · intro t y
      suffices av : ∀ b : E d, b ∉ B → b - (t : ℝ) • x ≠ 0 from av y.val y.property
      intro b hb he
      apply hb
      rw [sub_eq_zero.mp he]
      change (t : ℝ) • x ∈ Metric.closedBall (0 : E d) r
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans
        (by simpa [Metric.mem_closedBall] using h hx)
  change Betti.push _ _ (Betti.push (pointMap hx) (2*d : ℕ)
    (Betti.push (supportMap h) (2*d : ℕ) v)) = _
  rw [push_comp_apply,push_comp_apply]
  exact (congrArg (fun k => k v) (P202.PrismHomotopy.relativeHomology ℚ ℚ L (2*d : ℕ)).1.symm).trans hv

def supportIncl (f : T → U) (hf : IsOpenEmbedding f) (K : Set U) :
    supportedPair T (f ⁻¹' K) ⟶ supportedPair U K :=
  ⟨TopCat.ofHom ⟨f,hf.continuous⟩, fun _ h => h⟩

lemma support_surj {f : T → U} (hf : IsOpenEmbedding f) {K : Set U}
    (hk : IsClosed K) (h : K ⊆ range f) (n : ℕ) :
    Function.Surjective (Betti.push (supportIncl f hf K) n) := by
  let F := relativeHomologyFunctor ℚ ℚ n
  let i := P202.LocalOrientation.supportedPairIsoOfHomeomorph
    hf.toIsEmbedding.toHomeomorph (f ⁻¹' K) (Subtype.val ⁻¹' K) (fun _ => Iff.rfl)
  let j := P202.LocalOrientation.openSupportInclusion (range f) K
  have : IsIso (F.map j) := P202.LocalOrientation.openSupportInclusion_isIso ℚ _
    hf.isOpen_range _ hk h n
  have : IsIso (F.map (i.hom ≫ j)) := by rw [F.map_comp]; infer_instance
  exact (asIso (F.map (i.hom ≫ j))).toLinearEquiv.surjective

def Everywhere (R : M → (M → ℂ) → Prop) (o : LocalChoice ℚ (2*d) M) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (i : T → M) (hi : IsOpenEmbedding i)
    (g : T → E d) (hg : IsOpenEmbedding g), Adapt R i g →
    ∀ x, Normal i hi g hg x (i x) rfl (o (i x))

lemma chart_values [T2Space M] {o : LocalChoice ℚ (2*d) M} (ho : Everywhere R o)
    {i : T → M} (hi : IsOpenEmbedding i) {g : T → E d} (hg : IsOpenEmbedding g)
    (ha : Adapt R i g) (K : Set M) (hK : IsCompact K) (h : K ⊆ range i) :
    ∃ u, HasLocalValues ℚ o K u := by
  let L := i ⁻¹' K
  let S := g '' L
  have hL : IsCompact L := hi.toIsEmbedding.isInducing.isCompact_preimage' hK h
  have hs : IsCompact S := hL.image hg.continuous
  obtain ⟨u,hu⟩ := euclidean_values S hs
  obtain ⟨w,hw⟩ := support_surj hg hs.isClosed (image_subset_range _ _) (2*d) u
  have he : g ⁻¹' S = L := hg.injective.preimage_image L
  let k : supportedPair T (g ⁻¹' S) ⟶ supportedPair M K :=
    ⟨TopCat.ofHom ⟨i,hi.continuous⟩, fun y hy h' => hy (he.symm ▸ (show y ∈ L from h'))⟩
  refine ⟨Betti.push k (2*d : ℕ) w,?_⟩
  intro a hx
  obtain ⟨x,rfl⟩ := h hx
  have hx' : g x ∈ S := ⟨x,hx,rfl⟩
  obtain ⟨v,hv,hv'⟩ := ho T i hi g hg ha x
  have heq : Betti.push (pointMap (show x ∈ g ⁻¹' S from hx')) (2*d : ℕ) w = v := by
    apply (centered_bijective hg x (2*d)).1
    rw [hv',push_comp_apply]
    have hvv := hu (g x) hx'
    rw [← hw] at hvv
    unfold restrictPoint at hvv
    change Betti.push _ _ (Betti.push (pointMap hx') (2*d : ℕ)
      (Betti.push (supportIncl g hg S) (2*d : ℕ) w)) = _ at hvv
    rw [push_comp_apply,push_comp_apply] at hvv
    exact hvv
  rw [← heq,push_comp_apply] at hv
  change Betti.push (pointMap hx) (2*d : ℕ) (Betti.push k (2*d : ℕ) w) = _
  rw [push_comp_apply]
  exact hv

def Covered (R : M → (M → ℂ) → Prop) (d : ℕ) : Prop :=
  ∀ a : M, ∃ (T : Type) (_ : TopologicalSpace T) (i : T → M) (g : T → E d),
    IsOpenEmbedding i ∧ IsOpenEmbedding g ∧ Adapt R i g ∧ a ∈ range i

lemma family [T2Space M] (h : Covered R d) :
    ∃ o : LocalChoice ℚ (2*d) M, Everywhere R o := by
  have h' (a : M) : ∃ z : LocalGroup ℚ M a (2*d),
      ∀ (T : Type) [TopologicalSpace T] (i : T → M) (hi : IsOpenEmbedding i)
        (g : T → E d) (hg : IsOpenEmbedding g), Adapt R i g →
        ∀ x (e : i x = a), Normal i hi g hg x a e z := by
    obtain ⟨T,t,i,g,hi,hg,ha,x,e⟩ := h a
    obtain ⟨z,hz⟩ := normal_exists hi hg x a e
    refine ⟨z,?_⟩
    intro V v j hj f hf hb y ey
    obtain ⟨w,hw⟩ := normal_exists hj hf y a ey
    exact (normal_unique hi hg ha hj hf hb x y a e ey hz hw).symm ▸ hw
  choose o ho using h'
  exact ⟨o,fun T _ i hi g hg ha x => ho _ T i hi g hg ha x rfl⟩

lemma glue [T2Space M] (A : Manifold (2*d) M) {o : LocalChoice ℚ (2*d) M}
    (K L : Set M) (hK : IsCompact K) (hL : IsCompact L)
    (hk : ∃ u, HasLocalValues ℚ o K u) (hl : ∃ u, HasLocalValues ℚ o L u) :
    ∃ u, HasLocalValues ℚ o (K ∪ L) u := by
  obtain ⟨u,hu⟩ := hk
  obtain ⟨v,hv⟩ := hl
  have hi := localDetection ℚ (2*d) M A (K ∩ L) (hK.inter_right hL.isClosed)
  obtain ⟨w,hw,hw'⟩ := (supportGluing ℚ K L hK hL).2 (2*d) u v
    (hasLocalValues_unique ℚ hi (hasLocalValues_restrict ℚ inter_subset_left hu)
      (hasLocalValues_restrict ℚ inter_subset_right hv))
  refine ⟨w,?_⟩
  rintro x (hx|hx)
  · rw [← P202.LocalOrientation.restrictPoint_supportLinear ℚ subset_union_left hx _ w,hw]
    exact hu x hx
  · rw [← P202.LocalOrientation.restrictPoint_supportLinear ℚ subset_union_right hx _ w,hw']
    exact hv x hx

lemma compact_values [T2Space M] (A : Manifold (2*d) M) {o : LocalChoice ℚ (2*d) M}
    (h : Covered R d) (ho : Everywhere R o) (K : Set M) (hK : IsCompact K) :
    ∃ u, HasLocalValues ℚ o K u := by
  have pieces (a : M) : ∃ B : CoordinateBall A, a ∈ B.interior ∧
      ∀ S, IsCompact S → S ⊆ B.closed → ∃ u, HasLocalValues ℚ o S u := by
    obtain ⟨T,t,i,g,hi,hg,ha,hx⟩ := h a
    obtain ⟨B,hB,hB'⟩ := P202.LocalOrientation.coordinateBall_basis A a hi.isOpen_range hx
    exact ⟨B,hB,fun S hS hs => chart_values ho hi hg ha S hS (hs.trans hB')⟩
  choose B hb hv using pieces
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun a => (B a).interior)
    (fun a => P202.LocalOrientation.ball_interior_open (B a))
    (fun a _ => mem_iUnion.mpr ⟨a,hb a⟩)
  let C := fun a => K ∩ (B a).closed
  have eq : K = ⋃ a ∈ s, C a := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion₂.mpr ⟨a,ha,hx,(B a).interior_subset_closed hax⟩
    · intro hx
      obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp hx
      exact ha.1
  rw [eq]
  apply finite_compact_union (fun L => ∃ u, HasLocalValues ℚ o L u)
    ⟨0,fun _ hx => hx.elim⟩ (fun S T hS hT hs ht _ => glue A S T hS hT hs ht) s C
  · exact fun a _ => hK.inter_right (P202.LocalOrientation.ball_closed_closed _)
  · exact fun a _ L hl hsub => hv a L hl (hsub.trans inter_subset_right)

variable {X Y : Variety} {P : Pair.{0}}

open ComplexPoints ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent
lemma good_open (j : Y ⟶ X) (hj : IsOpenImmersion j.left) (hx : good X) : good Y := by
  have := hx.1
  have := hx.2.1
  have := hx.2.2
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have : TopologicalSpace.NoetherianSpace Y.left := j.left.isOpenEmbedding.toIsEmbedding.isInducing.noetherianSpace
  unfold Analytification.good
  rw [← Over.w j]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

variable [Fact (good X)]

def germs (M : Model X P) (a : Interior P.subspace) (φ : Interior P.subspace → ℂ) :=
  Analytic.represented functor ((interiorEquiv M).symm a) (φ ∘ interiorEquiv M)

lemma chart_adapted (M : Model X P) (j : Y ⟶ X) (p : Y ⟶ A d)
    (hj : IsOpenImmersion j.left) (hp : Etale p.left)
    (V : Set (Points Y)) (hv : IsOpenEmbedding (Subtype.val : V → Points Y)) :
    Adapt (germs M) (fun y : V => interiorEquiv M (Analytification.push j y.val))
      (fun y : V => coords d (Analytification.push p y.val)) := by
  have : Fact (good Y) := ⟨good_open j hj (Fact.out : good X)⟩
  obtain ⟨lj,bj⟩ := etale_comparison j inferInstance
  obtain ⟨lp,bp⟩ := etale_comparison p hp
  intro x φ ψ he
  unfold germs
  rw [Homeomorph.symm_apply_apply,Analytic.represented_pull functor j x.val lj (bj _).surjective,
    (affine_sheaf d _).2]
  change _ ↔ Analytic.represented functor (Analytification.push p x.val) (ψ ∘ coords d)
  rw [Analytic.represented_pull functor p x.val lp (bp _).surjective]
  apply Analytic.represented_congr
  rw [← hv.map_nhds_eq x]
  exact eventually_map.mpr he

lemma covered (M : Model X P) (hs : SmoothOfRelativeDimension d X.hom) :
    Covered (germs M) d := by
  intro a
  obtain ⟨x,rfl⟩ := (interiorEquiv M).surjective a
  obtain ⟨Y,j,p,hY,hj,⟨y,rfl⟩,hp⟩ := (smoothCharts X d Fact.out hs).2.2 x
  have : Fact (good Y) := ⟨hY⟩
  obtain ⟨c,hc,he⟩ := ((affineHomeomorph d).isLocalHomeomorph.comp (etale_comparison p hp).1) y
  have hv := c.open_source.isOpenEmbedding_subtypeVal
  refine ⟨c.source,inferInstance,_,_,(interiorEquiv M).isOpenEmbedding.comp
    ((ComplexPoints.openMaps j hj).comp hv),?_,chart_adapted M j p hj hp c.source hv,⟨y,hc⟩,rfl⟩
  change IsOpenEmbedding (c.source.domRestrict (affineHomeomorph d ∘ Analytification.push p))
  rw [he]
  exact c.isOpenEmbedding_restrict

lemma chartOrientation (M : Model X P) (o : LocalChoice ℚ (2*d) (Interior P.subspace))
    (ho : Everywhere (germs M) o) : ChartOrientation M d o := by
  intro Y j p hj hp V x f g hf hg
  have hv : IsOpenEmbedding (Subtype.val : V → Points Y) :=
    (M.embedding.comp (ComplexPoints.openMaps j hj)).of_comp _ hf
  let i := fun y : V => interiorEquiv M (Analytification.push j y.val)
  have hi : IsOpenEmbedding i :=
    (interiorEquiv M).isOpenEmbedding.comp ((ComplexPoints.openMaps j hj).comp hv)
  obtain ⟨w,hw,hw'⟩ := ho V i hi g hg (chart_adapted M j p hj hp V hv) x
  refine ⟨w,?_,?_⟩
  · change _ = Betti.push (interiorLocalInclusion P.subspace (i x)) (2*d : ℕ) (o (i x))
    rw [← hw,push_comp_apply]
    rfl
  · have he : Betti.push (localMap g hg x) (2*d : ℕ) w = standardClass d (g x) := by
      apply (translate_bijective _ (2*d)).1
      rw [translate_standard,push_comp_apply]
      exact hw'
    rw [he]
    exact standard_rep d _

end ComplexOrientation

theorem smoothThm : smooth := by
  intro X P M d hx hs
  have : Fact (good X) := ⟨hx⟩
  have : T2Space P.space := M.separated
  have : CompactSpace P.space := M.compact
  have hb : IsClosed P.subspace := isOpen_compl_iff.mp (M.image ▸ M.embedding.isOpen_range)
  let A := smoothManifold M d hx hs
  have cover := ComplexOrientation.covered M hs
  obtain ⟨o,ho⟩ := ComplexOrientation.family cover
  have chart := ComplexOrientation.chartOrientation M o ho
  obtain ⟨z,hz,_⟩ := class_of_compact_values hb M.finite (2*d) A o
    (ComplexOrientation.compact_values A cover ho)
  have hpos : Positive M d z := by
    intro U j p hj hp V x f g hf hg
    obtain ⟨w,hw,hr⟩ := chart U j p hj hp V x hf hg
    exact ⟨w,hw.trans (hz (interiorEquiv M (Analytification.push j x.val))).symm,hr⟩
  exact ⟨z,hpos,fun _ h => smooth_unique M d hx hs h hpos⟩


namespace SimplexLocal
open P202Specs.SpheresDisks P202.SpheresDisks P202.ComplexProjectiveRing
open P202Specs.PrismHomotopy

lemma real_bijective (n : ℕ) (j : ℤ) :
    IsIso ((relativeHomologyFunctor ℚ ℚ j).map (positiveRealLocalSimplex n)) := by
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso
  · intro k
    exact (P202.PrismHomotopy.homologyIso ℚ ℚ
      (positiveRealLocalSimplex n).restrict (TopCat.ofHom (radialBoundaryRetraction n))
      (radialBoundaryLeftHomotopy n) (radialBoundaryRightHomotopy n) k).1
  · intro k
    have := P202.SpheresDisks.simplex_contractible n
    let f : simplex n ⟶ TopCat.of (Fin n → ℝ) := (positiveRealLocalSimplex n).map
    let g : TopCat.of (Fin n → ℝ) ⟶ simplex n :=
      TopCat.ofHom (ContinuousMap.const _ (Convexity.StdSimplex.single 0))
    exact (P202.PrismHomotopy.homologyIso ℚ ℚ f g
      (Classical.choice (homotopic_of_contractible_target (g.hom.comp f.hom) (ContinuousMap.id _)))
      (Classical.choice (homotopic_of_contractible_target (f.hom.comp g.hom) (ContinuousMap.id _))) k).1

variable {n : ℕ}
abbrev Δ (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

lemma total (z : Δ n) : z.weights 0 + ∑ j : Fin n, z.weights j.succ = 1 := by
  rw [← Fin.sum_univ_succ]
  exact (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans z.total

def interpolate (a : Fin n → ℝ) (t : unitInterval) (z : Δ n) (j : Fin n) :=
  z.weights j.succ - ((1 - (t : ℝ)) * z.weights 0 + (t : ℝ) * a j)

lemma avoids (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hs : ∑ j, a j < 1)
    (t : unitInterval) (z : Δ n) (hz : ∃ i, z.weights i = 0) : interpolate a t z ≠ 0 := by
  intro h
  have he (j : Fin n) : z.weights j.succ = (1 - (t : ℝ)) * z.weights 0 + (t : ℝ) * a j :=
    sub_eq_zero.mp (congrFun h j)
  have hp : 0 < z.weights 0 := by
    by_contra! hn
    have he0 := le_antisymm hn (z.nonneg 0)
    have eq := total z
    simp only [he,he0,mul_zero,zero_add,← Finset.mul_sum] at eq
    have hle := mul_le_of_le_one_left (show 0 ≤ ∑ j, a j from
      Finset.sum_nonneg fun j _ => (ha j).le) t.property.2
    linarith
  obtain ⟨i,hi⟩ := hz
  apply ne_of_gt (show 0 < z.weights i from ?_) hi
  refine Fin.cases hp ?_ i
  intro j
  rw [he]
  by_cases ht : (t : ℝ) = 0
  · simpa [ht] using hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hp.le)
    (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (ha j))

def anchored (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hs : ∑ j, a j < 1) :
    simplexPair n ⟶ localPair (Fin n → ℝ) 0 where
  map := TopCat.ofHom ⟨fun z : Δ n => fun j : Fin n => z.weights j.succ - a j,
    continuous_pi fun j => (Convexity.StdSimplex.continuous_weights_apply ℝ j.succ).sub
      continuous_const⟩
  mapsTo := by
    intro z hz
    change (fun j : Fin n => z.weights j.succ - a j) ≠ 0
    simpa [interpolate,funext_iff] using avoids a ha hs 1 z hz

lemma anchored_iso (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hs : ∑ j, a j < 1) (j : ℤ) :
    IsIso ((relativeHomologyFunctor ℚ ℚ j).map (anchored a ha hs)) := by
  have hc : Continuous (fun z : unitInterval × Δ n => interpolate a z.1 z.2) := by
    apply continuous_pi
    intro k
    unfold interpolate
    have hw := Convexity.StdSimplex.continuous_weights_apply ℝ (M := Fin (n+1))
    exact ((hw k.succ).comp continuous_snd).sub
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((hw 0).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  have L : PairHomotopy (positiveRealLocalSimplex n) (anchored a ha hs) := by
    refine ⟨⟨⟨_,hc⟩,?_,?_⟩,fun t z => avoids a ha hs t z.val z.property⟩
    · intro z
      funext k
      simp only [interpolate,Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero]
      rfl
    · intro z
      funext k
      simp only [interpolate,Set.Icc.coe_one,sub_self,zero_mul,one_mul,zero_add]
      rfl
  rw [← (P202.PrismHomotopy.relativeHomology ℚ ℚ L j).1]
  exact real_bijective n j

lemma affine_rep (n : ℕ) (r : ℚ) :
    Represents (simplexPair n) n (Finsupp.single (affineSimplex n) r) (affineClassLinear ℚ ℚ n r) := by
  refine ⟨affineCycleMap ℚ ℚ n r,?_,rfl⟩
  change _ = (affineCycleMap ℚ ℚ n ≫ (ordinary ℚ ℚ (simplexPair n)).iCycles _) r
  rw [affineCycleMap,HomologicalComplex.liftCycles_i]
  rfl

lemma generator_of_iso {P Q : Pair.{0}} (f : P ⟶ Q) (j : ℕ) (x : H P j)
    (hf : Function.Bijective (Betti.push f j)) :
    IsGenerator ℚ (Betti.push f j x) ↔ IsGenerator ℚ x :=
  P202.LocalOrientation.generator_map_iff ℚ (LinearEquiv.ofBijective _ hf) x

lemma generator_affine (n : ℕ) : IsGenerator ℚ (affineClassLinear ℚ ℚ n 1) :=
  (P202.LocalOrientation.generator_map_iff ℚ
    (LinearEquiv.ofBijective (affineClassLinear ℚ ℚ n)
      (SimplexOrientation.affineClassLinear_ring_bijective ℚ n)) 1).mpr
      (P202.LocalOrientation.generator_one ℚ)

lemma affine_image {Q : Pair.{0}} (f : simplexPair n ⟶ Q)
    (σ : Simplex Q.space n) (he : ∀ x, f.map x = simplexEquiv Q.space n σ x) (r : ℚ) :
    Represents Q n (Finsupp.single σ r) (Betti.push f n (affineClassLinear ℚ ℚ n r)) := by
  have h := Relative.rep_push f (affine_rep n r)
  have eq : ((chainMap ℚ ℚ f.map).f n).hom (Finsupp.single (affineSimplex n) r) =
      Finsupp.single σ r := by
    erw [P202.SingularChains.chainMap_single]
    congr 1
    apply (simplexEquiv Q.space n).injective
    erw [P202.SingularChains.simplexEquiv_postcomp]
    simp only [affineSimplex]
    exact ContinuousMap.ext he
  rw [eq] at h
  exact h

theorem standard_generator (d : ℕ) (a : E d) : IsGenerator ℚ (standardClass d a) := by
  let b : Fin (2*d) → ℝ := fun _ => (2*(d : ℝ)+1)⁻¹
  have hp (j) : 0 < b j := by unfold b; positivity
  have hs : ∑ j, b j < 1 := by
    simp only [b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat,← div_eq_mul_inv]
    rw [div_lt_one (by positivity)]
    linarith
  let f := anchored b hp hs ≫ (orderedRealComplexLocalPairIso d).hom
  have hi : IsIso ((relativeHomologyFunctor ℚ ℚ (2*d : ℕ)).map f) := by
    have := anchored_iso b hp hs ((2*d : ℕ) : ℤ)
    unfold f
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  have he : ∀ x, f.map x = simplexEquiv (TopCat.of (E d)) (2*d) (positiveSimplex d 0) x := by
    intro x
    rw [positiveSimplex,Equiv.apply_symm_apply]
    funext i
    change ((x.weights ⟨2*i.val+1,by omega⟩ - (2*(d : ℝ)+1)⁻¹ : ℝ) : ℂ) +
      Complex.I * ((x.weights ⟨2*i.val+2,by omega⟩ - (2*(d : ℝ)+1)⁻¹ : ℝ) : ℂ) =
      (0 : E d) i + _ + _
    rw [Pi.zero_apply,zero_add,mul_comm Complex.I]
  have hh : standardClass d 0 = Betti.push f (2*d : ℕ) (affineClassLinear ℚ ℚ (2*d) 1) :=
    Relative.cls_rep (affine_image f (positiveSimplex d 0) he 1)
  rw [← generator_of_iso (ComplexOrientation.translate a) _ _ (ComplexOrientation.translate_bijective a _),
    ComplexOrientation.translate_standard,hh]
  exact (generator_of_iso f _ _ (asIso ((relativeHomologyFunctor ℚ ℚ (2*d : ℕ)).map f)).toLinearEquiv.bijective).mpr (generator_affine _)

lemma simplex_local_inj (z : Δ n) (hz : ∀ i, 0 < z.weights i)
    (q : simplexPair n ⟶ localPair (Δ n) z) (hq : ∀ x, q.map x = x) :
    Function.Injective (Betti.push q n) := by
  let a : Fin n → ℝ := fun j => z.weights j.succ
  have hs : ∑ j, a j < 1 := by
    unfold a
    linarith [total z,hz 0]
  let f : localPair (Δ n) z ⟶ localPair (Fin n → ℝ) 0 := by
    refine ⟨(anchored a (fun j => hz j.succ) hs).map,?_⟩
    intro x hx he
    apply hx
    have hc (j : Fin n) : x.weights j.succ = z.weights j.succ :=
      sub_eq_zero.mp (congrFun he j)
    ext i
    refine Fin.cases ?_ hc i
    have ht := total x
    simp only [hc] at ht
    exact add_right_cancel (ht.trans (total z).symm)
  have he : q ≫ f = anchored a (fun j => hz j.succ) hs := by
    apply PairMap.ext
    ext x : 1
    exact congrArg f.map (hq x)
  have : IsIso ((relativeHomologyFunctor ℚ ℚ n).map (q ≫ f)) := by
    rw [he]
    exact anchored_iso _ _ _ _
  intro x y h
  apply (asIso ((relativeHomologyFunctor ℚ ℚ n).map (q ≫ f))).toLinearEquiv.injective
  change Betti.push (q ≫ f) n x = Betti.push (q ≫ f) n y
  rw [← ComplexOrientation.push_comp_apply,← ComplexOrientation.push_comp_apply,h]
end SimplexLocal
namespace SimplexLocal
open ComplexPoints ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent ComplexOrientation
variable {X U : Variety} {P : Pair.{0}} {d n : ℕ}

lemma regular_hit (M : Model X P) (j : U ⟶ X) (hx : good X) (hj : IsOpenImmersion j.left)
    (hd : topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞))
    {V : Set (Eucl (2*d))} (ho : IsOpen V) (hn : V.Nonempty)
    {f : V → P.space} (hc : Continuous f) (hi : Function.Injective f)
    (hf : ∀ t, f t ∉ P.subspace) :
    ∃ t x, f t = M.incl (Analytification.push j x) := by
  have := hx.1
  have hr (t : V) : f t ∈ range M.incl := M.image.symm ▸ hf t
  choose g hg using hr
  by_contra! h
  have hm (t : V) : underlying (g t) ∈ ((range j.left.base)ᶜ : Set X.left) := by
    intro he
    obtain ⟨x,hx'⟩ := (ComplexPoints.mem_range j (g t)).mpr he
    exact h t x (by rw [hx',hg])
  have hc' : Continuous g := M.embedding.toIsEmbedding.isInducing.continuous_iff.mpr
    (by rw [show M.incl ∘ g = f from funext hg]; exact hc)
  have hi' : Function.Injective g := fun x y e =>
    hi ((hg x).symm.trans ((congrArg M.incl e).trans (hg y)))
  cases d with
  | zero =>
    let z : ((range j.left.base)ᶜ : Set X.left) := ⟨_,hm hn.to_subtype.some⟩
    have : Nonempty (TopologicalSpace.IrreducibleCloseds ((range j.left.base)ᶜ : Set X.left)) :=
      ⟨⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩⟩
    rw [Nat.cast_zero] at hd
    exact hd.not_ge Order.krullDim_nonneg
  | succ d =>
    rw [Nat.cast_succ,ENat.WithBot.lt_add_one_iff] at hd
    have hle := dimension_open j.left.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
      hd ho hn g hc' hi' hm
    omega


lemma domain_open {T : Type} [TopologicalSpace T] {p q : T → Eucl n}
    (hp : IsOpenEmbedding p) (hc : Continuous q) (hi : Function.Injective q) :
    IsOpenEmbedding q := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi
  by_cases hn : 1 ≤ n
  · let e := hp.toIsEmbedding.toHomeomorph
    have hh := (P202.InvarianceDomain.invarianceDomain n hn _ hp.isOpen_range (q ∘ e.symm)
      (hc.comp e.symm.continuous) (hi.comp e.symm.injective)).1
    simpa only [Function.comp_assoc,Homeomorph.symm_comp_self,Function.comp_id] using
      hh.comp e.isOpenMap
  · have : n = 0 := by omega
    subst n
    intro A _
    rcases Set.eq_empty_or_nonempty (q '' A) with h|⟨x,h⟩
    · rw [h]; exact isOpen_empty
    · rw [show q '' A = univ from Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ h]
      exact isOpen_univ

lemma local_domain {T W S : Type} [TopologicalSpace T] [TopologicalSpace W] [TopologicalSpace S]
    {p : T → Eucl n} {q : W → Eucl n} (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    {c : W → S} (he : IsOpenEmbedding c) {f : T → S} (hc : Continuous f)
    (hi : Function.Injective f) (t : T) (ht : f t ∈ range c) :
    ∃ V : Set T, t ∈ V ∧ IsOpen V ∧ IsOpenEmbedding (f ∘ (Subtype.val : V → T)) := by
  let V := f ⁻¹' range c
  let l : V → T := Subtype.val
  have ho : IsOpen V := he.isOpen_range.preimage hc
  refine ⟨V,ht,ho,?_⟩
  let k : V → W := fun v => he.toIsEmbedding.toHomeomorph.symm ⟨f (l v),v.property⟩
  have eq : c ∘ k = f ∘ l := funext fun v =>
    congrArg Subtype.val (he.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨f (l v),v.property⟩)
  have hk : Continuous k := he.toIsEmbedding.isInducing.continuous_iff.mpr
    (by rw [eq]; exact hc.comp continuous_subtype_val)
  have hik : Function.Injective k := by
    intro x y h
    exact Subtype.ext (hi ((congrFun eq x).symm.trans ((congrArg c h).trans (congrFun eq y))))
  have heb := hq.of_comp k (domain_open (hp.comp ho.isOpenEmbedding_subtypeVal)
    (hq.continuous.comp hk) (hq.injective.comp hik))
  exact eq ▸ he.comp heb

def euclidean (d : ℕ) : E d ≃ₜ Eucl (2*d) :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E d) (F := Eucl (2*d)) (by
    unfold E Eucl
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,mul_comm])).toHomeomorph

open P202Specs.SpheresDisks

lemma detect_at {S T : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T]
    {f : Δ n → S} (hc : Continuous f) (hi : Function.Injective f)
    {l : T → Δ n} (hl : IsOpenEmbedding l) (hf : IsOpenEmbedding (f ∘ l))
    (t : T) (hz : ∀ i, 0 < (l t).weights i) (a : S) (ha : f (l t) = a) :
    ∃ q : simplexPair n ⟶ localPair S a, (∀ x, q.map x = f x) ∧
      Function.Injective (Betti.push q n) := by
  subst a
  let q : simplexPair n ⟶ localPair (Δ n) (l t) :=
    ⟨𝟙 _,by
      rintro x ⟨i,hi'⟩ e
      change x = l t at e
      subst x
      exact (hz i).ne' hi'⟩
  let g : localPair (Δ n) (l t) ⟶ localPair S (f (l t)) :=
    ⟨TopCat.ofHom ⟨f,hc⟩, fun _ hy e => hy (hi e)⟩
  refine ⟨q ≫ g,fun _ => rfl,?_⟩
  intro x y e
  apply simplex_local_inj (l t) hz q (fun _ => rfl)
  obtain ⟨eD,_⟩ := P202.Topology.diskSimplexParametrization n
  have : T2Space (Δ n) := eD.symm.isEmbedding.t2Space
  obtain ⟨u,hu⟩ := (at_bijective hl t _ rfl n).surjective (Betti.push q n x)
  obtain ⟨v,hv⟩ := (at_bijective hl t _ rfl n).surjective (Betti.push q n y)
  rw [← push_comp_apply,← push_comp_apply,← hu,← hv,push_comp_apply,push_comp_apply] at e
  rw [← hu,← hv,local_injective _ hf t n e]

theorem detect_simplex (M : Model X P) (j : U ⟶ X) (hx : good X)
    (hj : IsOpenImmersion j.left) (hs : SmoothOfRelativeDimension d U.hom)
    (hd : topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞))
    {f : Δ (2*d) → P.space} (hc : Continuous f) (hi : Function.Injective f)
    (hf : ∀ t : Δ (2*d), (∀ i, 0 < t.weights i) → f t ∉ P.subspace) :
    ∃ (t : Δ (2*d)) (x : Points U), (∀ i, 0 < t.weights i) ∧
      f t = M.incl (Analytification.push j x) ∧
      ∃ q : simplexPair (2*d) ⟶ localPair P.space (M.incl (Analytification.push j x)),
        (∀ z, q.map z = f z) ∧ Function.Injective (Betti.push q (2*d : ℕ)) := by
  have : T2Space P.space := M.separated
  obtain ⟨e,he⟩ := P202.Topology.diskSimplexParametrization (2*d)
  let V := Metric.ball (0 : Eucl (2*d)) 1
  have ho : IsOpen V := Metric.isOpen_ball
  have hn : V.Nonempty := ⟨0,Metric.mem_ball_self one_pos⟩
  have hsub : V ⊆ P202.Cellular.Disk (2*d) := Metric.ball_subset_closedBall
  let b := e ∘ Set.inclusion hsub
  have hb : IsOpenEmbedding b := e.isOpenEmbedding.comp
    (.inclusion hsub (ho.preimage continuous_subtype_val))
  have hpos (v : V) : ∀ i, 0 < (b v).weights i :=
    (he (Set.inclusion hsub v)).mpr (by simpa only [V,Metric.mem_ball,dist_zero_right] using v.property)
  obtain ⟨v,x,hv⟩ := regular_hit M j hx hj hd ho hn (hc.comp hb.continuous)
    (hi.comp hb.injective) (fun v => hf _ (hpos v))
  have : Fact (good U) := ⟨good_open j hj hx⟩
  obtain ⟨c,_,hc'⟩ := Analytic.adapted_cover functor affine_sheaf etale_comparison U d hs x
  have ha := M.embedding.comp ((openMaps j hj).comp c.open_source.isOpenEmbedding_subtypeVal)
  obtain ⟨B,hvB,hB,hfB⟩ := local_domain ho.isOpenEmbedding_subtypeVal
    ((euclidean d).isOpenEmbedding.comp c.isOpenEmbedding_restrict) ha
    (hc.comp hb.continuous) (hi.comp hb.injective) v ⟨⟨x,hc'⟩,hv.symm⟩
  exact ⟨b v,x,hpos v,hv,detect_at hc hi (hb.comp hB.isOpenEmbedding_subtypeVal)
    hfB ⟨v,hvB⟩ (hpos v) _ hv⟩

open P202Specs.RelativeParametrizations.Simplicial P202Specs.OrientedSimplicialAlgebra
open P202.RelativeParametrizations.Simplicial
attribute [local instance] vertexOrder
variable {V : Type} (K : P202.Cellular.AbstractSimplicialComplex V)
    (A : Subcomplex K)
lemma param_inj (s : OrientedSimplicialAlgebra.Simplex K n) :
    Function.Injective (parametrization K n s) := by
  intro x y h
  have he := congrArg Subtype.val h
  rw [parametrization_value,parametrization_value] at he
  have hw := congrArg Convexity.StdSimplex.weights he
  rw [Convexity.StdSimplex.weights_map,Convexity.StdSimplex.weights_map] at hw
  have hxy := Finsupp.mapDomain_injective s.val.injective hw
  ext i
  exact DFunLike.congr_fun hxy i

lemma param_support (s : OrientedSimplicialAlgebra.Simplex K n)
    (x : Δ n) (hx : ∀ i, 0 < x.weights i) :
    (parametrization K n s x).val.weights.support = Finset.univ.image s.val := by
  rw [parametrization_value,Convexity.StdSimplex.weights_map,
    Finsupp.support_mapDomain_of_nonneg x.nonneg,
    show x.weights.support = Finset.univ from Finset.eq_univ_of_forall
      fun i => Finsupp.mem_support_iff.mpr (hx i).ne']

lemma param_disjoint (s r : OrientedSimplicialAlgebra.Simplex K n)
    (x y : Δ n) (hx : ∀ i, 0 < x.weights i)
    (h : parametrization K n s x = parametrization K n r y) : s = r := by
  apply (OrientedSimplicialAlgebra.simplexEquiv K n).injective
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (by
    rw [(OrientedSimplicialAlgebra.simplexEquiv K n r).property.2,
      (OrientedSimplicialAlgebra.simplexEquiv K n s).property.2])
  change Finset.univ.image s.val ⊆ Finset.univ.image r.val
  rw [← param_support K s x hx,h,parametrization_value,Convexity.StdSimplex.weights_map,
    Finsupp.support_mapDomain_of_nonneg y.nonneg]
  exact Finset.image_subset_image (Finset.subset_univ _)

open P202.SimplicialComparison HomologicalComplex
def modelPair : Pair.{0} := ⟨TopCat.of K.Realization,A.carrier K⟩

lemma simplicial_rep (z : H (modelPair K A) n) :
    ∃ c, Represents (modelPair K A) n (affineLinear K ℚ ℚ n c) z := by
  obtain ⟨F,_,hF⟩ := simplicialComparison ℚ ℚ K A
  let X := TopCat.of K.Realization
  let Y := A.carrier K
  let L := relativeComplex ℚ ℚ K A
  let B := RelativeParametrizations.singularRelativeComplex ℚ ℚ X Y
  let e := singularRelativeHomologyIso ℚ ℚ X Y n
  let g := singularRelativeCyclesIso ℚ ℚ X Y n
  have := hF n
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance
    ((asIso (homologyMap F.relative n)).inv (e.hom z))
  obtain ⟨c,hc⟩ := ((selection ℚ ℚ K A).module n).mkQ_surjective (L.iCycles n u)
  let v := g.inv (cyclesMap F.relative n u)
  have hv : g.hom v = cyclesMap F.relative n u := g.inv_hom_id_apply _
  refine ⟨c,v,?_,?_⟩
  · let D := ordinaryDegreeIso ℚ ℚ (modelPair K A) n
    let G := singularRelativeDegreeEquiv ℚ ℚ X Y n
    apply D.toLinearEquiv.injective
    apply G.injective
    let a := affineLinear K ℚ ℚ n c
    have he := congrArg (fun f => f ((ordinaryNonnegativeIso ℚ ℚ X n).inv a))
      (P202.RelativeSingularChains.ordinary_degree ℚ ℚ (modelPair K A) n)
    change D.hom ((RelativeSingularChains.projection (ordinaryFunctor ℚ ℚ) (modelPair K A)).f (n : ℤ)
      ((ordinaryNonnegativeIso ℚ ℚ X n).inv a)) =
      (RelativeSingularChains.projection (chainFunctor ℚ ℚ) (modelPair K A)).f n
      ((ordinaryNonnegativeIso ℚ ℚ X n).hom ((ordinaryNonnegativeIso ℚ ℚ X n).inv a)) at he
    rw [Iso.inv_hom_id_apply] at he
    have hi := congrArg (fun f => f v) (singularRelativeCyclesIso_iCycles ℚ ℚ X Y n)
    change B.iCycles n (g.hom v) = G (D.hom ((ordinary ℚ ℚ (modelPair K A)).iCycles _ v)) at hi
    have hf := congrArg (fun f => f u) (cyclesMap_i F.relative n)
    change B.iCycles n (cyclesMap F.relative n u) = F.relative.f n (L.iCycles n u) at hf
    rw [hv,hf,← hc] at hi
    change G (D.hom _) = G (D.hom _)
    erw [he,← hi,singularRelativeDegreeEquiv_projection]
    exact (F.relative_formula n c).symm
  · apply e.toLinearEquiv.injective
    have hp := congrArg (fun f => f v) (singularRelativeHomologyIso_homologyπ ℚ ℚ X Y n)
    change e.hom ((ordinary ℚ ℚ (modelPair K A)).homologyπ _ v) = B.homologyπ n (g.hom v) at hp
    have hf := congrArg (fun f => f u) (homologyπ_naturality F.relative n)
    change homologyMap F.relative n (L.homologyπ n u) = B.homologyπ n (cyclesMap F.relative n u) at hf
    rw [hv,← hf,hu] at hp
    exact hp.trans ((asIso (homologyMap F.relative n)).inv_hom_id_apply _)

open Relative CategoryTheory.Limits P202.SpheresDisks P202.ComplexProjectiveRing
variable {K A} {Q : Pair.{0}}
def evaluate (f : modelPair K A ⟶ Q) (n : ℕ) :=
  (cls (rel Q) n).comp (((chainMap ℚ ℚ f.map).f n).hom.comp (affineLinear K ℚ ℚ n))

lemma evaluate_rep (f : modelPair K A ⟶ Q) {z : H (modelPair K A) n}
    {c} (hc : Represents (modelPair K A) n (affineLinear K ℚ ℚ n c) z) :
    evaluate f n c = Betti.push f n z :=
  cls_rep (rep_push f hc)

lemma evaluate_apply (f : modelPair K A ⟶ Q) (n : ℕ) (c) :
    evaluate f n c = cls (rel Q) n (((chainMap ℚ ℚ f.map).f n).hom (affineLinear K ℚ ℚ n c)) := rfl

lemma evaluate_zero (f : modelPair K A ⟶ Q) (s : OrientedSimplicialAlgebra.Simplex K n)
    (h : ∀ t, f.map (parametrization K n s t) ∈ Q.subspace) (a : ℚ) :
    evaluate f n (Finsupp.single s a) = 0 := by
  rw [evaluate_apply,affineLinear_single]
  erw [P202.SingularChains.chainMap_single]
  apply cls_zero
  have hi : InSubspace Q n (((TopCat.toSSet.map f.map).app (Opposite.op ⟨n⟩)) (singularSimplex K n s)) := by
    intro t
    rw [P202.SingularChains.simplexEquiv_postcomp]
    simpa only [ContinuousMap.comp_apply,modelPair,singularSimplex,
      Equiv.apply_symm_apply] using h t
  obtain ⟨τ,hτ⟩ := (P202.RelativeSingularChains.simplex_image Q n _).mpr hi
  have hm := P202.SingularChains.chainMap_single ℚ ℚ Q.inclusion n τ a
  rw [hτ] at hm
  erw [← hm,project_map _ Q.inclusion
    (cokernel.condition (RelativeSingularChains.inclusion (ordinaryFunctor ℚ ℚ) Q))]

lemma evaluate_at (f : modelPair K A ⟶ Q) (s : OrientedSimplicialAlgebra.Simplex K n)
    (h : ∀ r, r ≠ s → ∀ t, f.map (parametrization K n r t) ∈ Q.subspace)
    (q : simplexPair n ⟶ Q) (he : ∀ t, q.map t = f.map (parametrization K n s t))
    (c : OrientedSimplicialAlgebra.Chains K ℚ n) :
    evaluate f n c = Betti.push q n (affineClassLinear ℚ ℚ n (c s)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,ha,hb,Finsupp.add_apply,map_add,map_add]
  | single r a =>
    by_cases hr : r = s
    · subst r
      rw [Finsupp.single_eq_same]
      rw [evaluate_apply,affineLinear_single]
      erw [P202.SingularChains.chainMap_single]
      apply cls_rep
      apply affine_image
      intro t
      rw [P202.SingularChains.simplexEquiv_postcomp]
      simpa only [ContinuousMap.comp_apply,modelPair,singularSimplex,Equiv.apply_symm_apply] using he t
    · rw [evaluate_zero f r (h r hr),Finsupp.single_eq_of_ne (Ne.symm hr),map_zero,map_zero]

lemma evaluate_supported (f : modelPair K A ⟶ Q) (c : OrientedSimplicialAlgebra.Chains K ℚ n)
    (h : ∀ s, s ∉ A.selected K n → c s = 0) : evaluate f n c = 0 := by
  rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hm : s ∈ A.selected K n := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  exact evaluate_zero f s (fun t => f.mapsTo (parametrization_lands K A n s hm t)) _

theorem zero_of_values_relative (M : Model X P) (j : U ⟶ X) (hx : good X)
    (hj : IsOpenImmersion j.left) (hs : SmoothOfRelativeDimension d U.hom)
    (hd : topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞))
    (V : Set P.space) (hV : P.subspace ⊆ V) (hp : Polyhedral (boundaryPair P.space V))
    (z : H (boundaryPair P.space V) (2*d : ℕ))
    (hz : ∀ x : Points U, ∀ hv : M.incl (Analytification.push j x) ∉ V,
      Betti.push (CompactGluing.atPoint hv) (2*d : ℕ) z = 0) : z = 0 := by
  obtain ⟨m,K,A,e,he⟩ := hp
  let i := Duality.pairIso (boundaryPair P.space V) (modelPair K A) e (by
    intro x
    rw [he]
    rfl)
  let n := 2*d
  let w := Betti.push i.hom n z
  have hw : Betti.push i.inv n w = z := by
    unfold w
    rw [push_comp_apply,Iso.hom_inv_id]
    unfold Betti.push
    rw [CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨c,hc⟩ := simplicial_rep K A (n := n) w
  rw [← hw,← evaluate_rep i.inv hc]
  apply evaluate_supported
  intro s h
  let f := e.symm ∘ parametrization K n s
  have hf (t : Δ n) (ht : ∀ k, 0 < t.weights k) : f t ∉ V := by
    change V = _ at he
    rw [he,Set.mem_preimage,show e (f t) = _ from e.apply_symm_apply (parametrization K n s t)]
    change (parametrization K n s t).val.weights.support ∉ A.complex.simplices
    rw [param_support K s t ht]
    exact h
  obtain ⟨t,x,ht,he',q,hq,hqi⟩ := detect_simplex M j hx hj hs hd
    (e.symm.continuous.comp (parametrization K n s).continuous)
    (e.symm.injective.comp (param_inj K s)) (fun t ht h => hf t ht (hV h))
  have hv : M.incl (Analytification.push j x) ∉ V := he' ▸ hf t ht
  let p := CompactGluing.atPoint hv
  have hr (r : OrientedSimplicialAlgebra.Simplex K n) (hr : r ≠ s) (u : Δ n) :
      (i.inv ≫ p).map (parametrization K n r u) ∈ (localPair P.space
        (M.incl (Analytification.push j x))).subspace := by
    intro heq
    exact hr (param_disjoint K s r t u ht (e.symm.injective (he'.trans heq.symm))).symm
  have ha := evaluate_rep (i.inv ≫ p) hc
  rw [evaluate_at _ s hr q hq,← push_comp_apply,hw] at ha
  apply (SimplexOrientation.affineClassLinear_ring_bijective ℚ n).injective
  apply hqi
  rw [map_zero,map_zero]
  exact ha.trans (hz x hv)

theorem zero_of_values (M : Model X P) (j : U ⟶ X) (hx : good X)
    (hj : IsOpenImmersion j.left) (hs : SmoothOfRelativeDimension d U.hom)
    (hd : topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞))
    (z : H P (2*d : ℕ)) (hz : ∀ x, valueAt M d z (Analytification.push j x) = 0) : z = 0 := by
  exact zero_of_values_relative M j hx hj hs hd P.subspace (Set.Subset.refl _) M.finite
    z (fun x _ => hz x)

end SimplexLocal

theorem detects {X U : Variety} {P : Pair.{0}} {d : ℕ} (M : Model X P) (j : U ⟶ X)
    (hx : good X) (hj : IsOpenImmersion j.left) (hs : SmoothOfRelativeDimension d U.hom)
    (hd : topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞)) :
    CompactGluing.Detects P.subspace (range (M.incl ∘ Analytification.push j)) (2*d) := by
  intro V hV hp z w h
  apply sub_eq_zero.mp
  apply SimplexLocal.zero_of_values_relative M j hx hj hs hd V hV hp
  intro x hv
  rw [map_sub,sub_eq_zero]
  exact h _ ⟨x,rfl⟩ hv

theorem determinationThm : determination := by
  intro X U j P M d hx hj hs hd z w h
  apply sub_eq_zero.mp
  apply SimplexLocal.zero_of_values M j hx hj hs hd
  intro x
  unfold valueAt
  rw [map_sub,sub_eq_zero]
  exact h x

namespace SimplexLocal
open TopologicalSpace IrreducibleCloseds
lemma closed_drop {T : Type} [TopologicalSpace T] [IrreducibleSpace T]
    {d : ℕ} (hd : topologicalKrullDim T = d)
    {S : Set T} (hc : IsClosed S) (x : T) (hx : x ∉ S) :
    topologicalKrullDim S < (d : WithBot ℕ∞) := by
  apply Order.krullDim_lt_coe_iff.mpr
  intro l
  let f := IrreducibleCloseds.map (Subtype.val : S → T) continuous_subtype_val
  let L := l.map f (map_strictMono_of_isInducing IsInducing.subtypeVal)
  let t : IrreducibleCloseds T := ⟨univ,IrreducibleSpace.isIrreducible_univ T,isClosed_univ⟩
  have hlt : L.last < t := by
    refine lt_of_le_not_ge (show (L.last : Set T) ⊆ univ from subset_univ _) ?_
    intro h
    have hm : x ∈ (f l.last : Set T) := h (show x ∈ t from mem_univ x)
    rw [show (f l.last : Set T) = _ from IrreducibleCloseds.coe_map _ _ _] at hm
    exact hx (closure_minimal (show Subtype.val '' (l.last : Set S) ⊆ S from
      fun _ ⟨a,_,e⟩ => e ▸ a.property) hc hm)
  have hh : ((l.length+1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim T :=
    Order.LTSeries.length_le_krullDim (L.snoc t hlt)
  rw [hd,Nat.cast_le] at hh
  exact hh

end SimplexLocal

variable {X U : Variety} {P : Pair.{0}} {d : ℕ}

lemma complement_drop (j : U ⟶ X) (hx : IntegralDim X d) (hj : IsOpenImmersion j.left)
    (hne : Nonempty U.left) :
    topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞) := by
  have := hx.2.1
  exact SimplexLocal.closed_drop hx.2.2 j.left.isOpenEmbedding.isOpen_range.isClosed_compl
    (j.left hne.some) (fun h => h (mem_range_self _))

theorem extension_injective (M : Model X P) (j : U ⟶ X) (hx : IntegralDim X d)
    (hj : IsOpenImmersion j.left) (hs : SmoothOfRelativeDimension d U.hom)
    (hne : Nonempty U.left) {B : Set P.space} (h : P.subspace ⊆ B)
    (N : Model U (boundaryPair P.space B))
    (e : ∀ x, N.incl x = M.incl (Analytification.push j x)) :
    Function.Injective (Betti.push (Triple.tripleProjection h) (2*d : ℕ)) := by
  intro z w he
  apply determinationThm X U j P M d hx.1 hj hs (complement_drop j hx hj hne) z w
  intro x
  have ho : M.incl (Analytification.push j x) ∉ B := e x ▸ outside N x
  let q := point (boundaryPair P.space B) _ ho
  have eq : Triple.tripleProjection h ≫ q = point P _ (outside M (Analytification.push j x)) := rfl
  unfold valueAt
  rw [← eq,← ComplexOrientation.push_comp_apply,← ComplexOrientation.push_comp_apply]
  exact congrArg (Betti.push q (2*d : ℕ)) he

theorem positive_unique_on_open (M : Model X P) (j : U ⟶ X) (hx : IntegralDim X d)
    (hj : IsOpenImmersion j.left) (hs : SmoothOfRelativeDimension d U.hom)
    (hne : Nonempty U.left) {z w : H P (2*d : ℕ)}
    (hz : Positive M d z) (hw : Positive M d w) : z = w :=
  determinationThm X U j P M d hx.1 hj hs (complement_drop j hx hj hne) z w
    (positive_agree M d j hj (ComplexOrientation.good_open j hj hx.1) hs hz hw)


section AffineModels
open CategoryTheory.Limits ComplexPoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (CoordinateIndices)

/-- A standard affine chart, with its indices converted from the complement of
the chosen homogeneous coordinate to Fin n. -/
lemma standard_affine_open (n : ℕ) :
    ∃ f : A n ⟶ projectiveSpace base n, IsOpenImmersion f.left := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts base n
  let i : Fin (n+1) := 0
  let ι := ULift.{0} (CoordinateIndices i)
  let σ : ι ≃ Fin n := Equiv.ulift.trans (finSuccAboveEquiv i).symm
  let r : AffineSpace (Fin n) base ≅ AffineSpace ι base :=
    { hom := AffineSpace.reindex σ base
      inv := AffineSpace.reindex σ.symm base
      hom_inv_id := by ext j <;> simp
      inv_hom_id := by ext j <;> simp }
  obtain ⟨e,he,_⟩ := C.affineCoordinates i
  let g := C.affineIso i ≪≫ e
  have hg : g.hom ≫ AffineSpace ι base ↘ base =
      (C.opens i).ι ≫ (projectiveSpace base n).hom := by
    unfold g
    rw [Iso.trans_hom,Category.assoc,he,C.over]
  let f := r.hom ≫ g.inv ≫ (C.opens i).ι
  have hf : f ≫ (projectiveSpace base n).hom = (A n).hom := by
    unfold f
    rw [Category.assoc,Category.assoc,← hg,Iso.inv_hom_id_assoc]
    exact AffineSpace.reindex_over σ base
  have : IsIso r.hom := ⟨r.inv,r.hom_inv_id,r.inv_hom_id⟩
  exact ⟨Over.homMk f hf,inferInstanceAs (IsOpenImmersion (r.hom ≫ g.inv ≫ (C.opens i).ι))⟩

/-- An open subscheme in an immersed scheme is cut out by some open set
in the ambient scheme. The closed part of the presentation is unchanged. -/
lemma common_closure {Y V L : Variety} (b : V ⟶ Y) (i : Y ⟶ L)
    [IsOpenImmersion b.left] [IsImmersion i.left] :
    ∃ K A B : Set L.left, IsClosed K ∧ IsClosed A ∧ IsClosed B ∧ A ⊆ B ∧
      range i.left.base = K \ A ∧ range (b ≫ i).left.base = K \ B := by
  obtain ⟨O,K,hO,hK,hi⟩ := i.left.isLocallyClosed_range
  obtain ⟨W,hW,hw⟩ := i.left.isEmbedding.isInducing.image_eq_isOpen_inter_range
    b.left.isOpenEmbedding.isOpen_range
  refine ⟨K,Oᶜ,(W ∩ O)ᶜ,hK,hO.isClosed_compl,(hW.inter hO).isClosed_compl,
    compl_subset_compl.mpr inter_subset_right,?_,?_⟩
  · rw [hi]
    ext t
    simp [and_comm]
  · change range (i.left ∘ b.left) = _
    rw [range_comp,hw,hi]
    ext t
    simp [and_comm,and_left_comm,and_assoc]

lemma affine_intersection {X Y U : Variety} (a : Y ⟶ X) (j : U ⟶ X)
    [IsOpenImmersion a.left] [IsOpenImmersion j.left] :
    ∃ (V : Variety) (b : V ⟶ Y) (c : V ⟶ U), IsOpenImmersion b.left ∧
      IsOpenImmersion c.left ∧ b ≫ a = c ≫ j ∧
      ∀ y, Analytification.push a y ∈ range (Analytification.push j) →
        y ∈ range (Analytification.push b) := by
  let p := pullback.fst a.left j.left
  let q := pullback.snd a.left j.left
  let V : Variety := Over.mk (p ≫ Y.hom)
  let b : V ⟶ Y := Over.homMk p rfl
  let c : V ⟶ U := Over.homMk q (by
    change q ≫ U.hom = p ≫ Y.hom
    rw [← Over.w j,← Over.w a,← Category.assoc,← Category.assoc,pullback.condition])
  have hb : IsOpenImmersion b.left := inferInstanceAs (IsOpenImmersion (pullback.fst a.left j.left))
  have hc : IsOpenImmersion c.left := inferInstanceAs (IsOpenImmersion (pullback.snd a.left j.left))
  refine ⟨V,b,c,hb,hc,Over.OverMorphism.ext (pullback.condition (f := a.left) (g := j.left)),?_⟩
  intro y hy
  rw [ComplexPoints.mem_range] at hy ⊢
  exact (IsOpenImmersion.range_pullbackFst j.left a.left).ge hy

/-- A compatible pair of compactifications on an affine neighborhood and on
its intersection with the given open, using the same projective ambient space. -/
theorem affineModels {X U : Variety} (j : U ⟶ X) (hx : good X) (hj : IsOpenImmersion j.left)
    (x : Points X) :
    ∃ (Y V : Variety) (a : Y ⟶ X) (b : V ⟶ Y) (c : V ⟶ U)
      (P : Pair.{0}) (M : Model Y P) (B : Set P.space) (N : Model V (boundaryPair P.space B)),
      good Y ∧ good V ∧ IsOpenImmersion a.left ∧ IsOpenImmersion b.left ∧
      IsOpenImmersion c.left ∧ b ≫ a = c ≫ j ∧ x ∈ Set.range (Analytification.push a) ∧
      (∀ y, Analytification.push a y ∈ Set.range (Analytification.push j) →
        y ∈ Set.range (Analytification.push b)) ∧ P.subspace ⊆ B ∧
      ∀ t, N.incl t = M.incl (Analytification.push b t) := by
  obtain ⟨Y,a,hY,ha,hx'⟩ := affine_neighborhood x
  obtain ⟨V,b,c,hb,hc,hbc,hr⟩ := affine_intersection a j
  have hy := good_open_affine a hx
  have hv := ComplexOrientation.good_open b hb hy
  obtain ⟨n,k,hk⟩ := affine_model Y hy
  obtain ⟨l,hl⟩ := standard_affine_open n
  let i := k ≫ l
  have hi : IsImmersion i.left := inferInstanceAs (IsImmersion (k.left ≫ l.left))
  have hbi : IsImmersion (b ≫ i).left := inferInstanceAs (IsImmersion (b.left ≫ i.left))
  obtain ⟨K,A,B,hK,hA,hB,hAB,ei,ebi⟩ := common_closure b i
  obtain ⟨M,hM⟩ := realizationThm Y n i hi K A hK hA ei
  obtain ⟨N,hN⟩ := realizationThm V n (b ≫ i) hbi K B hK hB ebi
  refine ⟨Y,V,a,b,c,algebraicPair K A,M,(algebraicPair K B).subspace,N,
    hy,hv,ha,hb,hc,hbc,hx',hr,fun _ h => hAB h,?_⟩
  intro t
  apply Subtype.ext
  exact (hN t).trans ((push_comp b i t).trans (hM _).symm)

end AffineModels

namespace Extension
open ComplexPoints ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent ComplexOrientation
variable {X Y U V : Variety} {P Q : Pair.{0}} {d : ℕ}

/-- It suffices that the discarded support embeds in the lower dimensional
complement in X. This also covers the compactifications of affine patches. -/
theorem project_bijective (j : U ⟶ X) (hx : good X) (hj : IsOpenImmersion j.left)
    (hd : topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞))
    (L : Model Y Q) (a : Y ⟶ X) (ha : IsOpenImmersion a.left)
    {B : Set Q.space} (h : Q.subspace ⊆ B) (hb : Polyhedral (boundaryPair Q.space B))
    (hm : ∀ y, Analytification.push a y ∈ range (Analytification.push j) → L.incl y ∉ B) :
    Function.Bijective (Betti.push (Triple.tripleProjection h) (2*d : ℕ)) := by
  have := hx.1
  have : CompactSpace Q.space := L.compact
  have : T2Space Q.space := L.separated
  let Z := ((range j.left.base)ᶜ : Set X.left)
  have hz : IsLocallyClosed Z := j.left.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
  have lift (y : Q.space) (hy : y ∈ B \ Q.subspace) :
      ∃ t : Points Y, L.incl t = y ∧ underlying (Analytification.push a t) ∈ Z := by
    obtain ⟨t,rfl⟩ := (show y ∈ range L.incl by rw [L.image]; exact hy.2)
    refine ⟨t,rfl,fun he => ?_⟩
    exact hm t ((ComplexPoints.mem_range j _).mpr he) hy.1
  cases d with
  | zero =>
    have he : B = Q.subspace := by
      refine Subset.antisymm (fun y hy => ?_) h
      by_contra hn
      obtain ⟨t,_,ht⟩ := lift y ⟨hy,hn⟩
      let z : Z := ⟨_,ht⟩
      have : Nonempty (TopologicalSpace.IrreducibleCloseds Z) :=
        ⟨⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩⟩
      rw [Nat.cast_zero] at hd
      exact hd.not_ge Order.krullDim_nonneg
    subst B
    have he : Triple.tripleProjection h = 𝟙 (boundaryPair Q.space Q.subspace) := rfl
    unfold Betti.push
    rw [he, CategoryTheory.Functor.map_id]
    exact Function.bijective_id
  | succ d =>
    rw [Nat.cast_succ,ENat.WithBot.lt_add_one_iff] at hd
    have small (n : ℕ) (hn : 2*d < n) : Subsingleton (H (Triple.subspacePair Q.subspace B) n) := by
      apply Boundary.boundaryVanishing h L.finite hb n
      intro W ho hw f hc hi hf
      choose g hg hZ using fun t => lift (f t) (hf t)
      have hc' : Continuous g := L.embedding.toIsEmbedding.isInducing.continuous_iff.mpr
        (by rw [show L.incl ∘ g = f from funext hg]; exact hc)
      have hi' : Function.Injective g := fun x y e =>
        hi ((hg x).symm.trans ((congrArg L.incl e).trans (hg y)))
      exact hn.not_ge (dimension_open hz hd ho hw (Analytification.push a ∘ g)
        ((openMaps a ha).continuous.comp hc') ((openMaps a ha).injective.comp hi') hZ)
    exact triple_bijective h _ ((2*d+1 : ℕ) : ℤ) (by omega)
      (small _ (by omega)) (small _ (by omega))

theorem projection_iso (M : Model X P) (j : U ⟶ X) (hx : IntegralDim X d)
    (hj : IsOpenImmersion j.left) (hne : Nonempty U.left) {B : Set P.space}
    (h : P.subspace ⊆ B) (N : Model U (boundaryPair P.space B))
    (e : ∀ x, N.incl x = M.incl (Analytification.push j x)) :
    Function.Bijective (Betti.push (Triple.tripleProjection h) (2*d : ℕ)) := by
  apply project_bijective j hx.1 hj (complement_drop j hx hj hne) M (𝟙 X)
    (inferInstanceAs (IsOpenImmersion (𝟙 X.left))) h N.finite
  intro y hy
  rw [show Analytification.push (𝟙 X) y = y from Category.comp_id _] at hy
  obtain ⟨x,rfl⟩ := hy
  rw [← e]
  exact outside N x

/-- Orientation on an abstract smooth open, before choosing any finite model. -/
def ChartValues (U : Variety) (d : ℕ) (o : LocalChoice ℚ (2*d) (Points U)) : Prop :=
  ∀ (Y : Variety) (j : Y ⟶ U) (p : Y ⟶ A d), IsOpenImmersion j.left → Etale p.left →
    ∀ (W : Set (Points Y)) (x : W),
    let f := fun y : W => Analytification.push j y.val
    let g := fun y : W => coords d (Analytification.push p y.val)
    ∀ (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g),
      ∃ w : H (localPair W x) (2*d : ℕ),
        Betti.push (localMap f hf x) (2*d : ℕ) w = o (f x) ∧
        Represents (localPair (E d) (g x)) (2*d) (Finsupp.single (positiveSimplex d (g x)) 1)
          (Betti.push (localMap g hg x) (2*d : ℕ) w)

theorem chart_family (hu : good U) (hs : SmoothOfRelativeDimension d U.hom) :
    ∃ o, ChartValues U d o := by
  have : Fact (good U) := ⟨hu⟩
  have : T2Space (Points U) := (smoothCharts U d hu hs).1
  let R := fun (x : Points U) (φ : Points U → ℂ) => Analytic.represented functor x φ
  have ha (Y : Variety) (j : Y ⟶ U) (p : Y ⟶ A d) (hj : IsOpenImmersion j.left)
      (hp : Etale p.left) (W : Set (Points Y)) (hv : IsOpenEmbedding (Subtype.val : W → Points Y)) :
      Adapt R (fun y : W => Analytification.push j y.val)
        (fun y : W => coords d (Analytification.push p y.val)) := by
    have : Fact (good Y) := ⟨good_open j hj hu⟩
    obtain ⟨lj,bj⟩ := etale_comparison j inferInstance
    obtain ⟨lp,bp⟩ := etale_comparison p hp
    intro x φ ψ he
    unfold R
    rw [Analytic.represented_pull functor j x.val lj (bj _).surjective,(affine_sheaf d _).2]
    change _ ↔ Analytic.represented functor (Analytification.push p x.val) (ψ ∘ coords d)
    rw [Analytic.represented_pull functor p x.val lp (bp _).surjective]
    apply Analytic.represented_congr
    rw [← hv.map_nhds_eq x]
    exact Filter.eventually_map.mpr he
  have cover : Covered R d := by
    intro x
    obtain ⟨Y,j,p,hY,hj,⟨y,rfl⟩,hp⟩ := (smoothCharts U d hu hs).2.2 x
    have : Fact (good Y) := ⟨hY⟩
    obtain ⟨c,hc,he⟩ := ((affineHomeomorph d).isLocalHomeomorph.comp (etale_comparison p hp).1) y
    have hv := c.open_source.isOpenEmbedding_subtypeVal
    refine ⟨c.source,inferInstance,_,_,(openMaps j hj).comp hv,?_,
      ha Y j p hj hp c.source hv,⟨y,hc⟩,rfl⟩
    change IsOpenEmbedding (c.source.domRestrict (affineHomeomorph d ∘ Analytification.push p))
    rw [he]
    exact c.isOpenEmbedding_restrict
  obtain ⟨o,ho⟩ := family cover
  refine ⟨o,?_⟩
  intro Y j p hj hp W x f g hf hg
  have hv : IsOpenEmbedding (Subtype.val : W → Points Y) := (openMaps j hj).of_comp _ hf
  obtain ⟨w,hw,hw'⟩ := ho W f hf g hg (ha Y j p hj hp W hv) x
  refine ⟨w,hw,?_⟩
  have he : Betti.push (localMap g hg x) (2*d : ℕ) w = standardClass d (g x) := by
    apply (translate_bijective _ (2*d)).1
    rw [translate_standard,push_comp_apply]
    exact hw'
  rw [he]
  exact standard_rep d _

lemma change_chart {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {n : ℕ}
    {f g : S → T} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (e : f = g)
    (o : LocalChoice ℚ n T) (s : S) (a : H (localPair S s) n)
    (h : Betti.push (localMap f hf s) n a = o (f s)) :
    Betti.push (localMap g hg s) n a = o (g s) := by
  subst g
  exact h

lemma chart_agree (N : Model V Q) (c : V ⟶ U) (hc : IsOpenImmersion c.left)
    (hv : good V) (hs : SmoothOfRelativeDimension d V.hom)
    {o : LocalChoice ℚ (2*d) (Points U)} (ho : ChartValues U d o)
    {z : H Q (2*d : ℕ)} (hz : Positive N d z) (t : Points V) :
    ∃ w : H (localPair (Points V) t) (2*d : ℕ),
      Betti.push (localMap N.incl N.embedding t) (2*d : ℕ) w = valueAt N d z t ∧
      Betti.push (localMap _ (openMaps c hc) t) (2*d : ℕ) w = o (Analytification.push c t) := by
  obtain ⟨Y,k,p,hY,hk,⟨v,rfl⟩,hp⟩ := (smoothCharts V d hv hs).2.2 t
  have : Fact (good Y) := ⟨hY⟩
  obtain ⟨g,hv,he⟩ := ((affineHomeomorph d).isLocalHomeomorph.comp (etale_comparison p hp).1) v
  have hkc : IsOpenImmersion (k ≫ c).left := inferInstanceAs (IsOpenImmersion (k.left ≫ c.left))
  have hf := (openMaps k hk).comp g.open_source.isOpenEmbedding_subtypeVal
  have hf' := (openMaps (k ≫ c) hkc).comp g.open_source.isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding (fun y : g.source => coords d (Analytification.push p y.val)) := by
    change IsOpenEmbedding (g.source.domRestrict (affineHomeomorph d ∘ Analytification.push p))
    rw [he]
    exact g.isOpenEmbedding_restrict
  let x : g.source := ⟨v,hv⟩
  obtain ⟨a,ha,ha'⟩ := hz Y k p hk hp g.source x (N.embedding.comp hf) hg
  obtain ⟨b,hb,hb'⟩ := ho Y (k ≫ c) p hkc hp g.source x hf' hg
  have hab : a = b := local_injective _ hg x (2*d)
    ((Relative.cls_rep ha').symm.trans (Relative.cls_rep hb'))
  subst b
  refine ⟨Betti.push (localMap _ hf x) (2*d : ℕ) a,?_,?_⟩
  · erw [push_comp_apply]
    exact ha
  · erw [push_comp_apply]
    have eq : (Analytification.push (k ≫ c) ∘ (Subtype.val : g.source → Points Y)) =
        Analytification.push c ∘ (Analytification.push k ∘ Subtype.val) := funext fun _ => push_comp k c _
    exact change_chart hf' ((openMaps c hc).comp hf) eq o x a hb

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {n : ℕ}
def transported {i : S → T} (hi : IsOpenEmbedding i) (o : LocalChoice ℚ n S)
    (x : T) (hx : x ∈ range i) : H (localPair T x) n :=
  Betti.push (atMap i hi hx.choose x hx.choose_spec) n (o hx.choose)

lemma transported_eq {i : S → T} (hi : IsOpenEmbedding i) (o : LocalChoice ℚ n S)
    (s : S) (x : T) (h : i s = x) :
    transported hi o x ⟨s,h⟩ = Betti.push (atMap i hi s x h) n (o s) := by
  have aux (hx : x ∈ range i) :
      transported hi o x hx = Betti.push (atMap i hi s x h) n (o s) := by
    have e : s = hx.choose := hi.injective (h.trans hx.choose_spec.symm)
    subst s
    rfl
  exact aux _

lemma restrict_patch {f : Points Y → T} (hf : IsOpenEmbedding f)
    (L : Model Y Q) {K : Set T} (hk : IsCompact K) (h : K ⊆ range f) (n : ℕ)
    (z : H Q n) :
    ∃ u : H (supportedPair T K) n, ∀ y : Points Y, ∀ hy : f y ∈ K,
      ∃ w : H (localPair (Points Y) y) n,
        Betti.push (localMap L.incl L.embedding y) n w =
          Betti.push (point Q _ (outside L y)) n z ∧
        Betti.push (localMap f hf y) n w = Betti.push (pointMap hy) n u := by
  have : T2Space Q.space := L.separated
  let J := L.incl '' (f ⁻¹' K)
  have hJ : IsCompact J :=
    (hf.toIsEmbedding.isInducing.isCompact_preimage' hk h).image L.embedding.continuous
  let r : Q ⟶ supportedPair Q.space J := ⟨𝟙 _,by
    rintro x hx ⟨y,_,ey⟩
    exact outside L y (ey.symm ▸ hx)⟩
  obtain ⟨v,hv⟩ := support_surj L.embedding hJ.isClosed (image_subset_range _ _) n
    (Betti.push r n z)
  let k : supportedPair (Points Y) (L.incl ⁻¹' J) ⟶ supportedPair T K :=
    ⟨TopCat.ofHom ⟨f,hf.continuous⟩,fun y hy h' => hy ⟨y,h',rfl⟩⟩
  refine ⟨Betti.push k n v,?_⟩
  intro y hy
  have hm : L.incl y ∈ J := ⟨y,hy,rfl⟩
  refine ⟨Betti.push (pointMap (show y ∈ L.incl ⁻¹' J from hm)) n v,?_,?_⟩
  · have he := congrArg (Betti.push (pointMap hm) n) hv
    rw [push_comp_apply,push_comp_apply] at he
    rw [push_comp_apply]
    exact he
  · rw [push_comp_apply,push_comp_apply]
    rfl

lemma transfer_patch {f : Points Y → T} {i : Points U → T} (hf : IsOpenEmbedding f)
    (hi : IsOpenEmbedding i) (L : Model Y Q)
    (b : V ⟶ Y) (c : V ⟶ U) (hb : IsOpenImmersion b.left) (hc : IsOpenImmersion c.left)
    (eq : ∀ t, f (Analytification.push b t) = i (Analytification.push c t))
    (cov : ∀ y, f y ∈ range i → y ∈ range (Analytification.push b))
    {B : Set Q.space} (h : Q.subspace ⊆ B) (N : Model V (boundaryPair Q.space B))
    (e : ∀ t, N.incl t = L.incl (Analytification.push b t))
    (hv : good V) (hs : SmoothOfRelativeDimension d V.hom)
    {o : LocalChoice ℚ (2*d) (Points U)} (ho : ChartValues U d o)
    (z : H Q (2*d : ℕ)) (hz : Positive N d (Betti.push (Triple.tripleProjection h) (2*d : ℕ) z))
    {K : Set T} (hk : IsCompact K) (hK : K ⊆ range f) :
    CompactGluing.Realizes (transported hi o) K := by
  obtain ⟨u,hu⟩ := restrict_patch hf L hk hK _ z
  refine ⟨u,?_⟩
  intro x hx hr
  obtain ⟨y,rfl⟩ := hK hx
  obtain ⟨t,rfl⟩ := cov y hr
  obtain ⟨w,hw,hw'⟩ := hu _ hx
  obtain ⟨v,hv,hv'⟩ := chart_agree N c hc hv hs ho hz t
  have : T2Space Q.space := L.separated
  have heq : w = Betti.push (localMap _ (openMaps b hb) t) (2*d : ℕ) v := by
    apply local_injective L.incl L.embedding _ (2*d)
    rw [hw,push_comp_apply]
    unfold valueAt at hv
    rw [push_comp_apply] at hv
    let r : localPair Q.space (N.incl t) ⟶ localPair Q.space (L.incl (Analytification.push b t)) :=
      ⟨𝟙 _,fun _ hy he => hy (he.trans (e t).symm)⟩
    have H := congrArg (Betti.push r (2*d : ℕ)) hv
    erw [push_comp_apply,push_comp_apply] at H
    have E : localMap N.incl N.embedding t ≫ r =
        localMap _ (openMaps b hb) t ≫ localMap L.incl L.embedding (Analytification.push b t) := by
      apply PairMap.ext
      ext t' : 1
      exact e t'
    erw [E] at H
    exact H.symm
  rw [← hw',heq,push_comp_apply,transported_eq hi o _ _ (eq t).symm,← hv',push_comp_apply]
  congr 2
  apply PairMap.ext
  ext t' : 1
  exact eq t'

lemma local_extensions (M : Model X P) (j : U ⟶ X) (hx : good X)
    (hj : IsOpenImmersion j.left) (hs : SmoothOfRelativeDimension d U.hom)
    (hd : topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞))
    {o : LocalChoice ℚ (2*d) (Points U)} (ho : ChartValues U d o) (x : P.space)
    (hx' : x ∉ P.subspace) :
    ∃ W : Set P.space, IsOpen W ∧ x ∈ W ∧ Disjoint W P.subspace ∧
      ∀ K, IsCompact K → K ⊆ W →
      CompactGluing.Realizes (transported (M.embedding.comp (openMaps j hj)) o) K := by
  obtain ⟨u,rfl⟩ := (show x ∈ range M.incl by rw [M.image]; exact hx')
  obtain ⟨Y,V,a,b,c,Q,L,B,N,_,hv,ha,hb,hc,hbc,⟨y,hy⟩,hr,h,e⟩ := affineModels j hx hj u
  let f := M.incl ∘ Analytification.push a
  let i := M.incl ∘ Analytification.push j
  have hf : IsOpenEmbedding f := M.embedding.comp (openMaps a ha)
  have hi : IsOpenEmbedding i := M.embedding.comp (openMaps j hj)
  refine ⟨range f,hf.isOpen_range,⟨y,congrArg M.incl hy⟩,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩
    exact outside M _
  intro K hk hK
  have iso := project_bijective j hx hj hd L a ha h N.finite (by
    intro t ht
    obtain ⟨v,rfl⟩ := hr t ht
    rw [← e]
    exact outside N v)
  have sv : SmoothOfRelativeDimension d V.hom := by
    rw [← Over.w c,← zero_add d]
    infer_instance
  obtain ⟨w,hw,_⟩ := smoothThm V _ N d hv sv
  obtain ⟨z,hz⟩ := iso.surjective w
  have eq (t) : f (Analytification.push b t) = i (Analytification.push c t) := by
    simp only [f,i,Function.comp_apply,← push_comp,hbc]
  have cov (t) (ht : f t ∈ range i) : t ∈ range (Analytification.push b) := by
    obtain ⟨v,hv'⟩ := ht
    exact hr t ⟨v,M.embedding.injective hv'⟩
  exact transfer_patch hf hi L b c hb hc eq cov h N e hv sv ho z (hz.symm ▸ hw) hk hK

lemma positive_from_values (M : Model X P) (j : U ⟶ X) (hj : IsOpenImmersion j.left)
    (hfactor : ∀ (Y : Variety) (a : Y ⟶ X) (p : Y ⟶ A d), IsOpenImmersion a.left →
      Etale p.left → ∃ k : Y ⟶ U, IsOpenImmersion k.left ∧ k ≫ j = a)
    {o : LocalChoice ℚ (2*d) (Points U)} (ho : ChartValues U d o)
    {z : H P (2*d : ℕ)} (hz : ∀ x (hr : x ∈ range (M.incl ∘ Analytification.push j))
      (hx : x ∉ P.subspace),
      Betti.push (CompactGluing.atPoint hx) (2*d : ℕ) z =
        transported (M.embedding.comp (openMaps j hj)) o x hr) :
    Positive M d z := by
  intro Y a p ha hp W x f g hf hg
  obtain ⟨k,hk,he⟩ := hfactor Y a p ha hp
  let i := M.incl ∘ Analytification.push j
  have hi : IsOpenEmbedding i := M.embedding.comp (openMaps j hj)
  let s := fun y : W => Analytification.push k y.val
  have eq : i ∘ s = f := by
    funext y
    exact congrArg M.incl ((push_comp k j y.val).symm.trans (by rw [he]))
  have hs : IsOpenEmbedding s := hi.of_comp _ (eq.symm ▸ hf)
  obtain ⟨w,hw,hw'⟩ := ho Y k p hk hp W x hs hg
  refine ⟨w,?_,hw'⟩
  have h := hz (f x) ⟨s x,congrFun eq x⟩ (outside M _)
  rw [transported_eq hi o _ _ (congrFun eq x),← hw,push_comp_apply] at h
  have he' : localMap s hs x ≫ atMap i hi (s x) (f x) (congrFun eq x) = localMap f hf x := by
    apply PairMap.ext
    ext y : 1
    exact congrFun eq y
  rw [he'] at h
  exact h.symm

end Extension

theorem integralThm : integral := by
  intro X P M d hx
  have : CompactSpace P.space := M.compact
  have : T2Space P.space := M.separated
  obtain ⟨U,j,hu,hj,hn,hs,hfactor⟩ := RegularOpen.smoothOpen X d hx.1 hx.2.1 hx.2.2
  have hd := complement_drop j hx hj hn
  obtain ⟨o,ho⟩ := Extension.chart_family hu hs
  have hi := M.embedding.comp (ComplexPoints.openMaps j hj)
  have hdis : Disjoint (range (M.incl ∘ Analytification.push j)) P.subspace := by
    apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩
    exact outside M _
  obtain ⟨z,hz⟩ := CompactGluing.gluingThm M.finite hi.isOpen_range hdis (2*d)
    (Extension.transported hi o) (detects M j hx.1 hj hs hd)
    (Extension.local_extensions M j hx.1 hj hs hd ho)
  have hp := Extension.positive_from_values M j hj hfactor ho (z := z) hz
  exact ⟨z,hp,fun _ h => positive_unique_on_open M j hx hj hs hn h hp⟩

theorem cyclesThm : cycles := cycles_of_integral integralThm

theorem extensionThm : extension := by
  intro X U j P M d hx hj hs hn B h N e
  have he := Extension.projection_iso M j hx hj hn h N e
  exact ⟨he,restriction_positive_iff M j hj h N e (ComplexOrientation.good_open j hj hx.1)
    hs he.injective (integralThm X P M d hx).exists⟩

namespace ProductOrientation

open ComplexPoints ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent
open ComplexOrientation

variable {X U : Variety} {P Q : Pair.{0}} {d e : ℕ}
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- The local normalization in one chart, allowing an arbitrary parameter space. -/
def Normalized (f : S → P.space) (g : S → E d) (s : S) (z : H P (2*d : ℕ)) : Prop :=
  ∃ (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hs : f s ∉ P.subspace)
      (w : H (localPair S s) (2*d : ℕ)),
    Betti.push (localMap f hf s) (2*d : ℕ) w = Betti.push (point P _ hs) (2*d : ℕ) z ∧
    Represents (localPair (E d) (g s)) (2*d) (Finsupp.single (positiveSimplex d (g s)) 1)
      (Betti.push (localMap g hg s) (2*d : ℕ) w)

lemma agree {f : S → P.space} {g : S → E d} {s : S} {z w : H P (2*d : ℕ)}
    (hz : Normalized (P := P) f g s z) (hw : Normalized (P := P) f g s w)
    {a : P.space} (he : f s = a) (ha : a ∉ P.subspace) :
    Betti.push (point P _ ha) (2*d : ℕ) z = Betti.push (point P _ ha) (2*d : ℕ) w := by
  subst a
  obtain ⟨hf,hg,_,u,hu,hu'⟩ := hz
  obtain ⟨_,_,_,v,hv,hv'⟩ := hw
  have huv : u = v := local_injective _ hg s (2*d)
    ((Relative.cls_rep hu').symm.trans (Relative.cls_rep hv'))
  exact hu.symm.trans ((congrArg _ huv).trans hv)

lemma coord_patch (p : U ⟶ A d) (hu : good U) (hp : Etale p.left) (t : Points U) :
    ∃ I : Set (Points U), IsOpen I ∧ t ∈ I ∧
      IsOpenEmbedding (fun y : I => coords d (Analytification.push p y.val)) := by
  let : Fact (good U) := ⟨hu⟩
  obtain ⟨c,hv,he⟩ := ((affineHomeomorph d).isLocalHomeomorph.comp
    (etale_comparison p hp).1) t
  refine ⟨_,c.open_source,hv,?_⟩
  change IsOpenEmbedding (c.source.domRestrict (affineHomeomorph d ∘ Analytification.push p))
  rw [he]
  exact c.isOpenEmbedding_restrict

lemma normalized_of_positive (M : Model X P) {z : H P (2*d : ℕ)} (hz : Positive M d z)
    (j : U ⟶ X) (p : U ⟶ A d) (hj : IsOpenImmersion j.left) (hp : Etale p.left)
    (a : S → Points U) (ha : IsOpenEmbedding a) (s : S)
    (hg : IsOpenEmbedding (fun y => coords d (Analytification.push p (a y)))) :
    Normalized (P := P) (fun y => M.incl (Analytification.push j (a y)))
      (fun y => coords d (Analytification.push p (a y))) s z := by
  let e := ha.toIsEmbedding.toHomeomorph
  let f := fun y : range a => M.incl (Analytification.push j y.val)
  let g := fun y : range a => coords d (Analytification.push p y.val)
  have hf : IsOpenEmbedding f :=
    M.embedding.comp ((openMaps j hj).comp ha.isOpen_range.isOpenEmbedding_subtypeVal)
  have hg' : IsOpenEmbedding g := by
    have he : g ∘ e ∘ e.symm = g := by ext y; simp
    rw [← he]
    exact hg.comp e.symm.isOpenEmbedding
  obtain ⟨w,hw,hr⟩ := hz U j p hj hp (range a) (e s) hf hg'
  have : T2Space (range a) := hg'.toIsEmbedding.t2Space
  obtain ⟨v,hv⟩ := (at_bijective e.isOpenEmbedding s _ rfl (2*d)).surjective w
  refine ⟨hf.comp e.isOpenEmbedding,hg,outside M _,v,?_,?_⟩
  · rw [← hv,push_comp_apply] at hw
    exact hw
  · rw [← hv,push_comp_apply] at hr
    exact hr

def reindex {n m : ℕ} (h : n = m) (z : H P n) : H P m := h ▸ z

lemma push_reindex {n m : ℕ} (h : n = m) (f : P ⟶ Q) (z : H P n) :
    Betti.push f m (reindex (P := P) h z) = reindex (P := Q) h (Betti.push f n z) := by
  subst m
  rfl

lemma centered (a : E d) : ComplexShuffle.Centered a (positiveSimplex d a) := by
  intro x i
  unfold positiveSimplex
  rw [Equiv.apply_symm_apply]
  rfl

def asLocal (s : S) (t : T) :
    (box (localPair S s) (localPair T t)).unionPair ⟶ localPair (S × T) (s,t) :=
  ⟨𝟙 _, by
    intro x hx he
    change x.1 ≠ s ∨ x.2 ≠ t at hx
    change (x : S × T) = (s,t) at he
    exact hx.elim (fun h => h (congrArg Prod.fst he)) (fun h => h (congrArg Prod.snd he))⟩

def paired (g : S → E d) (l : T → E e) (x : S × T) : E (d+e) :=
  Fin.append (g x.1) (l x.2)

lemma paired_open {g : S → E d} {l : T → E e}
    (hg : IsOpenEmbedding g) (hl : IsOpenEmbedding l) :
    IsOpenEmbedding (paired g l) :=
  (Fin.appendHomeomorph d e).isOpenEmbedding.comp (hg.prodMap hl)

lemma normalized_cross (C : Cross.{0}) {f : S → P.space} {g : S → E d}
    {k : T → Q.space} {l : T → E e} {s : S} {t : T}
    {z : H P (2*d : ℕ)} {w : H Q (2*e : ℕ)}
    (hz : Normalized (P := P) f g s z) (hw : Normalized (P := Q) k l t w) :
    Normalized (P := (box P Q).unionPair) (Prod.map f k) (paired g l) (s,t)
      (reindex (P := (box P Q).unionPair) (show 2*d+2*e = 2*(d+e) by omega)
        (cross C P Q (2*d) (2*e) z w)) := by
  obtain ⟨hf,hg,hs,u,hu,hu'⟩ := hz
  obtain ⟨hk,hl,ht,v,hv,hv'⟩ := hw
  let c := cross C (localPair S s) (localPair T t) (2*d) (2*e) u v
  have h : 2*d+2*e = 2*(d+e) := by omega
  refine ⟨hf.prodMap hk,paired_open hg hl,fun h => h.elim hs ht,
    reindex (P := localPair (S × T) (s,t)) h (Betti.push (asLocal s t) (2*d+2*e : ℕ) c),?_,?_⟩
  · rw [push_reindex,push_reindex,push_comp_apply]
    apply congrArg (reindex (P := localPair (box P Q).unionPair.space (f s,k t)) h)
    erw [product_value C P Q _ _ z w (f s) (k t) hs ht,← hu,← hv,← cross_natural,push_comp_apply]
    rfl
  · have hr := ComplexShuffle.productThm C d e (g s) (l t) _ _ _ (centered _) (centered _)
      (centered _) _ _ hu' hv'
    rw [← cross_natural,push_comp_apply] at hr
    rw [push_reindex,push_comp_apply]
    exact hr

lemma reindex_heq {n m : ℕ} (h : n = m) (z : H P n) : HEq z (reindex (P := P) h z) := by
  subst m
  rfl

lemma chart_product {X Y Z U V W : Variety} (p : Z ⟶ X) (q : Z ⟶ Y)
    (M : Model X P) (N : Model Y Q) (L : Model Z (box P Q).unionPair)
    (hL : ∀ t, L.incl t = (M.incl (Analytification.push p t),N.incl (Analytification.push q t)))
    (C : Cross.{0}) {x : H P (2*d : ℕ)} {y : H Q (2*e : ℕ)}
    {z : H (box P Q).unionPair (2*(d+e) : ℕ)}
    (hx : Positive M d x) (hy : Positive N e y) (hz : Positive L (d+e) z)
    (a : U ⟶ X) (b : V ⟶ Y) (c : W ⟶ Z) (u : W ⟶ U) (v : W ⟶ V)
    (f : U ⟶ A d) (g : V ⟶ A e) (h : W ⟶ A (d+e))
    (hu : good U) (hv : good V)
    (ha : IsOpenImmersion a.left) (hb : IsOpenImmersion b.left) (hc : IsOpenImmersion c.left)
    (he : IsPullback u.left v.left U.hom V.hom) (h₁ : c ≫ p = u ≫ a) (h₂ : c ≫ q = v ≫ b)
    (hf : Etale f.left) (hg : Etale g.left) (hh : Etale h.left)
    (heq : ∀ t : Points W, coords (d+e) (Analytification.push h t) =
        Fin.append (coords d (Analytification.push f (Analytification.push u t)))
          (coords e (Analytification.push g (Analytification.push v t)))) (t : Points W) :
    valueAt L (d+e) (reindex (P := (box P Q).unionPair) (show 2*d+2*e = 2*(d+e) by omega)
      (cross C P Q (2*d) (2*e) x y)) (Analytification.push c t) =
    valueAt L (d+e) z (Analytification.push c t) := by
  obtain ⟨I,hoI,htI,hI⟩ := coord_patch f hu hf (Analytification.push u t)
  obtain ⟨J,hoJ,htJ,hJ⟩ := coord_patch g hv hg (Analytification.push v t)
  let m := IsHomeomorph.homeomorph _ (ComplexPoints.products u v hu hv he)
  let i : I × J → Points W := m.symm ∘ Prod.map Subtype.val Subtype.val
  have hi : IsOpenEmbedding i :=
    m.symm.isOpenEmbedding.comp (hoI.isOpenEmbedding_subtypeVal.prodMap hoJ.isOpenEmbedding_subtypeVal)
  let s : I × J := (⟨_,htI⟩,⟨_,htJ⟩)
  have his : i s = t := m.symm_apply_apply t
  have hiuv (w : I × J) :
      (Analytification.push u (i w),Analytification.push v (i w)) = (w.1.val,w.2.val) :=
    m.apply_symm_apply _
  let F := Prod.map (fun r : I => M.incl (Analytification.push a r.val))
    (fun r : J => N.incl (Analytification.push b r.val))
  let G := paired (fun r : I => coords d (Analytification.push f r.val))
    (fun r : J => coords e (Analytification.push g r.val))
  have eqF : (fun w => L.incl (Analytification.push c (i w))) = F := by
    funext w
    obtain ⟨hw₁,hw₂⟩ := Prod.mk.inj (hiuv w)
    rw [hL,← push_comp,← push_comp,h₁,h₂,push_comp,push_comp,hw₁,hw₂]
    rfl
  have eqG : (fun w => coords (d+e) (Analytification.push h (i w))) = G := by
    funext w
    obtain ⟨hw₁,hw₂⟩ := Prod.mk.inj (hiuv w)
    rw [heq,hw₁,hw₂]
    rfl
  have hu' := normalized_of_positive M hx a f ha hf _ hoI.isOpenEmbedding_subtypeVal s.1 hI
  have hv' := normalized_of_positive N hy b g hb hg _ hoJ.isOpenEmbedding_subtypeVal s.2 hJ
  have hw' := normalized_of_positive L hz c h hc hh i hi s (by rw [eqG]; exact paired_open hI hJ)
  rw [eqF,eqG] at hw'
  have hst : F s = L.incl (Analytification.push c t) := by simp only [← eqF,his]
  exact agree (normalized_cross C hu' hv') hw' hst (outside L _)

end ProductOrientation

open ProductOrientation in
theorem product_of_integral (hi : integral) : product := by
  intro X Y Z p q P Q M N L d e hx hy hp hL C x y hpx hpy
  have hz : IntegralDim Z (d+e) := RegularOpen.productIntegral p q d e hx.1 hx.2.1 hx.2.2
    hy.1 hy.2.1 hy.2.2 hp
  obtain ⟨z,hz',_⟩ := hi Z _ L (d+e) hz
  refine ⟨z,hz',?_⟩
  have he := reindex_heq (P := (box P Q).unionPair) (show 2*d+2*e = 2*(d+e) by omega)
    (cross C P Q (2*d) (2*e) x y)
  refine he.trans (heq_of_eq ?_)
  obtain ⟨U,i,hu,hio,nu,su,_⟩ := RegularOpen.smoothOpen X d hx.1 hx.2.1 hx.2.2
  obtain ⟨V,j,hv,hjo,nv,sv,_⟩ := RegularOpen.smoothOpen Y e hy.1 hy.2.1 hy.2.2
  obtain ⟨W,k,r,s,_,hk₁,hk₂,_,hko,nw,sw,hw⟩ :=
    RegularOpen.productOpen p q i j d e hp hu hio nu su hv hjo nv sv
  apply determinationThm Z W k _ L (d+e) hz.1 hko sw (complement_drop k hz hko nw)
  intro w
  obtain ⟨U',V',W',a,b,c,u,v,f,g,h,hu',hv',_,ha,hb,hc,hpb,hc₁,hc₂,⟨t,rfl⟩,hf,hg,hh,hcoord⟩ :=
    hw w
  rw [← ComplexPoints.push_comp]
  refine chart_product p q M N L hL C hpx hpy hz' (a ≫ i) (b ≫ j) (c ≫ k) u v f g h hu' hv'
    (inferInstanceAs (IsOpenImmersion (a.left ≫ i.left)))
    (inferInstanceAs (IsOpenImmersion (b.left ≫ j.left)))
    (inferInstanceAs (IsOpenImmersion (c.left ≫ k.left))) hpb ?_ ?_ hf hg hh hcoord t
  · rw [Category.assoc,hk₁,← Category.assoc,hc₁,Category.assoc]
  · rw [Category.assoc,hk₂,← Category.assoc,hc₂,Category.assoc]

theorem productThm : product := product_of_integral integralThm

end GeoVolumeTwo.Betti.Fundamental
