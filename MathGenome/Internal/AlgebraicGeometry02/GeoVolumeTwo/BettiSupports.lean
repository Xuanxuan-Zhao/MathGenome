import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.GeometricBarycentricSubdivision
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiSupports
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiChains
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiTriangulation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open scoped OnePoint
open Set Topology Filter
namespace GeoVolumeTwo.Betti.Supports

theorem functorialThm : functorial := by
  refine ⟨?_,?_,?_⟩
  · intro T U _ _ f hf
    apply OnePoint.continuous_map hf.continuous
    rw [hasBasis_coclosedCompact.tendsto_right_iff]
    intro K hK
    exact hasBasis_coclosedCompact.mem_of_mem (i := f ⁻¹' K) ⟨hK.1.preimage hf.continuous, hf.isCompact_preimage hK.2⟩
  · intro T _ h j
    have he : induced id h = 𝟙 (based T) := by
      apply PairMap.ext
      ext x
      exact congrFun (OnePoint.map_id (X := T)) x
    unfold push
    rw [he, CategoryTheory.Functor.map_id]
    rfl
  · intro T U V _ _ _ f g h k l j
    have he : induced (g ∘ f) l = induced f h ≫ induced g k := by
      apply PairMap.ext
      ext x
      exact congrFun (OnePoint.map_comp g f) x
    unfold push
    rw [he, Functor.map_comp]
    rfl

theorem localizationThm : localization := by
  intro M _ A B h
  exact ⟨P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact ℚ h,
    P202.ChainLES.integer_index _ _⟩

open P202.Cellular P202Specs.RelativeParametrizations.Simplicial
open Thickening

/- The clipping homotopy from BettiChains preserves the open neighborhood.
To fix the subcomplex pointwise we vary its final time continuously, using
the smallest total weight outside any simplex of the subcomplex. -/
section Shrink
variable {m : ℕ} {K : P202.Cellular.AbstractSimplicialComplex (Fin m)}
  (A : Subcomplex K) [Nonempty A.complex.simplices]
open Classical

lemma small (t : unitInterval) (x : K.Realization) (v : Fin m)
    (hv : x.val.weights v < 1 / (m+1 : ℝ)) :
    (shrink t x).val.weights v < 1 / (m+1 : ℝ) := by
  have h : ∑ v, x.val.weights v = 1 :=
    (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans x.val.total
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => le_max_left (x.val.weights v - (t : ℝ) / (m+1 : ℝ)) 0)
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  change cut t x v / (∑ u, cut t x u) < _
  rw [div_lt_div_iff₀ (cut_pos t x) (by positivity), one_mul]
  change 1 - m * _ ≤ ∑ u, cut t x u at hs
  rw [cut, max_mul_of_nonneg _ _ (by positivity), max_lt_iff, zero_mul]
  rw [lt_div_iff₀ (by positivity)] at hv
  exact ⟨by nlinarith [div_nonneg t.property.1 (by positivity : (0:ℝ) ≤ m+1)], cut_pos t x⟩

def loss (s : Finset (Fin m)) (x : K.Realization) : ℝ :=
  ∑ v ∈ sᶜ, x.val.weights v

def amount (x : K.Realization) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : A.complex.simplices => loss s.val x)

lemma amount_nonneg (x : K.Realization) : 0 ≤ amount A x :=
  Finset.le_inf' _ _ (fun _ _ => Finset.sum_nonneg fun i _ => x.val.nonneg i)

def speed (x : K.Realization) : unitInterval :=
  ⟨min 1 (amount A x * (m+1 : ℝ)), le_min zero_le_one
    (mul_nonneg (amount_nonneg A x) (by positivity)), min_le_left _ _⟩

lemma speed_cont : Continuous (speed A) := by
  have h : Continuous (amount A) :=
    Continuous.finset_inf'_apply _ (fun s _ => continuous_finsetSum _ fun i _ =>
      P202.Topology.continuous_realization_weight K i)
  exact (continuous_const.min (h.mul continuous_const)).subtype_mk _

lemma speed_zero (x : K.Realization) (hx : x ∈ A.carrier K) : speed A x = 0 := by
  have h : amount A x ≤ loss x.val.weights.support x :=
    Finset.inf'_le _ (Finset.mem_univ (⟨_,hx⟩ : A.complex.simplices))
  have hz : loss x.val.weights.support x = 0 :=
    Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hi)
  have eq := le_antisymm (h.trans hz.le) (amount_nonneg A x)
  apply Subtype.ext
  simp [speed,eq]

lemma finish (x : K.Realization) (hx : x ∈ neighborhood A) :
    shrink (speed A x) x ∈ A.carrier K := by
  by_cases h : 1 ≤ amount A x * (m+1 : ℝ)
  · have e : speed A x = 1 := Subtype.ext (min_eq_left h)
    rw [e]
    exact shrink_end A x hx
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun s : A.complex.simplices => loss s.val x)
  have ht : (speed A x : ℝ) / (m+1 : ℝ) = loss s.val x := by
    change min 1 _ / _ = _
    rw [min_eq_right (le_of_not_ge h), mul_div_cancel_right₀ _ (by positivity)]
    exact hs
  apply A.complex.face s.property _ (Convexity.StdSimplex.support_weights_nonempty (clipped _ x))
  intro v hv
  by_contra hn
  have hl : x.val.weights v ≤ loss s.val x :=
    Finset.single_le_sum (f := fun i => x.val.weights i) (fun i _ => x.val.nonneg i)
      (Finset.mem_compl.mpr hn)
  apply Finsupp.mem_support_iff.mp hv
  change cut (speed A x) x v / _ = 0
  rw [cut, ht, max_eq_right (sub_nonpos.mpr hl), zero_div]
end Shrink
open P202Specs.GoodPairQuotient
lemma good (P : Pair.{0}) (hp : Polyhedral P) (hn : P.subspace.Nonempty) :
    ∃ D : Data.{0}, D.pair = P := by
  classical
  obtain ⟨m,K,A,e,he⟩ := hp
  obtain ⟨x,hx⟩ := hn
  have : Nonempty A.complex.simplices := ⟨⟨(e x).val.weights.support, by rw [he] at hx; exact hx⟩⟩
  let U := e ⁻¹' neighborhood A
  have hu : P.subspace ⊆ U := by
    rw [he]
    exact preimage_mono (neighborhood_contains A)
  let f (z : unitInterval × U) := shrink (z.1 * speed A (e z.2.val)) (e z.2.val)
  have hf : Continuous f := (continuous_shrink K).comp
    ((continuous_fst.mul ((speed_cont A).comp
      (e.continuous.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (e.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hm (z : unitInterval × U) : e.symm (f z) ∈ U := by
    change e (e.symm _) ∈ neighborhood A
    rw [e.apply_symm_apply]
    obtain ⟨s,hs,h⟩ := z.2.property
    exact ⟨s,hs,fun v hv => small _ _ _ (h v hv)⟩
  have fix (t : unitInterval) (y : U) (hy : y.val ∈ P.subspace) :
      e.symm (f (t,y)) = y.val := by
    rw [he] at hy
    simp [f, speed_zero A _ hy, shrink_zero]
  have cl : IsClosed P.subspace := by
    have eq : P.subspace = {y | speed A (e y) = 0} := by
      ext y
      rw [he]
      refine ⟨speed_zero A _, fun hy => ?_⟩
      change speed A (e y) = 0 at hy
      have h := finish A (e y)
      rw [hy,shrink_zero] at h
      by_cases hy' : e y ∈ neighborhood A
      · exact h hy'
      have ht : min 1 (amount A (e y) * (m+1 : ℝ)) = 0 := congrArg Subtype.val hy
      obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
        (fun s : A.complex.simplices => loss s.val (e y))
      exfalso
      apply hy'
      refine ⟨s.val,s.property, fun v hv => ?_⟩
      have hl : (e y).val.weights v ≤ amount A (e y) :=
        (Finset.single_le_sum (f := fun i => (e y).val.weights i)
          (fun i _ => (e y).val.nonneg i) (show v ∈ s.valᶜ from Finset.mem_compl.mpr hv)).trans hs.ge
      rw [lt_div_iff₀ (by positivity)]
      have := (min_le_iff.mp ht.le).resolve_left (by norm_num)
      nlinarith
    rw [eq]
    exact isClosed_eq ((speed_cont A).comp e.continuous) continuous_const
  refine ⟨⟨P,⟨x,hx⟩,cl,U,(neighborhood_open A).preimage e.continuous,hu,
    ⟨fun z => ⟨_,hm z⟩, (e.symm.continuous.comp hf).subtype_mk _⟩,?_,?_,
    fun t y hy => Subtype.ext (fix t y hy)⟩,rfl⟩
  · intro y
    apply Subtype.ext
    change e.symm (f (0,y)) = _
    simp [f,shrink_zero]
  · intro y
    change e.symm (f (1,y)) ∈ P.subspace
    rw [he,mem_preimage,e.apply_symm_apply]
    simp only [f,one_mul]
    exact finish A _ y.property

open P202.GoodPairQuotient P202.Homology.CoefficientExtension

lemma separated (P : Pair.{0}) [CompactSpace P.space] [T2Space P.space]
    (hc : IsClosed P.subspace) : T2Space (quotientSpace P) := by
  let q := quotientProjection P
  have hq := quotientProjection_isQuotientMap P
  have hclosed : IsClosedMap q := by
    intro s hs
    rw [← hq.isClosed_preimage]
    by_cases h : ∃ a ∈ s, a ∈ P.subspace
    · obtain ⟨a,ha,ha'⟩ := h
      have he : q ⁻¹' (q '' s) = s ∪ P.subspace := by
        ext x
        constructor
        · rintro ⟨y,hy,hyx⟩
          rcases (quotient_eq_iff P y x).mp hyx with rfl | h'
          · exact Or.inl hy
          · exact Or.inr h'.2
        · rintro (hx|hx)
          · exact ⟨x,hx,rfl⟩
          · exact ⟨a,ha,(quotient_eq_iff P a x).mpr (.inr ⟨ha',hx⟩)⟩
      exact he.symm ▸ hs.union hc
    · have he : q ⁻¹' (q '' s) = s := by
        refine Subset.antisymm ?_ (subset_preimage_image _ _)
        rintro x ⟨y,hy,hyx⟩
        rcases (quotient_eq_iff P y x).mp hyx with rfl | h'
        · exact hy
        · exact (h ⟨y,hy,h'.1⟩).elim
      rw [he]
      exact hs
  have hp : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,hclosed,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    rw [← image_singleton]
    exact ((hclosed _ isClosed_singleton).preimage hq.continuous).isCompact
  rw [t2_iff_isClosed_diagonal]
  have he : Prod.map q q '' diagonal P.space = diagonal (quotientSpace P) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,hab,he⟩
      change a = b at hab
      exact (congrArg Prod.fst he).symm.trans ((congrArg q hab).trans (congrArg Prod.snd he))
    · intro h
      change x = y at h
      subst y
      obtain ⟨a,rfl⟩ := hq.surjective x
      exact ⟨(a,a),rfl,rfl⟩
  rw [← he]
  exact (hp.prodMap hp).isClosedMap _ isClosed_diagonal

theorem comparisonThm : comparison := by
  intro P _ _ hp T _ e
  by_cases hn : P.subspace.Nonempty
  · obtain ⟨D,rfl⟩ := good P hp hn
    let P := D.pair
    let a : P.subspace := ⟨hn.choose,hn.choose_spec⟩
    let y := quotientProjection P a
    have := separated P D.closed
    have : CompactSpace (quotientSpace P) :=
      (quotientProjection_surjective P).compactSpace (quotientProjection P).hom.continuous
    let g := e.symm.trans (outsideHomeomorph P D.closed)
    let f : T → quotientSpace P := fun t => (g t).val
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp g.isEmbedding
    have hr : range f = {y}ᶜ := by
      rw [← show (quotientPair P).subspace = {y} from quotient_subspace_singleton P a]
      ext z
      refine ⟨?_,fun hz => ?_⟩
      · rintro ⟨t,rfl⟩
        exact (g t).property
      · exact ⟨g.symm ⟨z,hz⟩,congrArg Subtype.val (g.apply_symm_apply ⟨z,hz⟩)⟩
    let b := OnePoint.equivOfIsEmbeddingOfRangeEq y f hf hr
    let i := Duality.pairIso (based T) (quotientPair P) b (fun z => by
      rw [quotient_subspace_singleton P a]
      exact show b z = b ∞ ↔ z = ∞ from b.injective.eq_iff)
    refine ⟨quotientPairMap P ≫ i.inv,?_,?_⟩
    · intro x
      change b.symm (quotientProjection P x.val) = _
      apply b.symm_apply_eq.mpr
      change quotientProjection P x.val = quotientProjection P (e.symm (e x)).val
      rw [e.symm_apply_apply]
    · intro j
      rw [CategoryTheory.Functor.map_comp]
      have : IsIso ((relativeHomologyFunctor ℚ ℚ j).map (quotientPairMap P)) :=
        (ordinaryRelativeHomologyMap_isIso_iff ℚ ℚ _ j).mpr
          (relative_quotient_isIso_conditional P202.Excision.isomorphism
            P202.Excision.naturality ℚ D j)
      infer_instance
  · have h (x : P.space) : x ∉ P.subspace := fun hx => hn ⟨x,hx⟩
    let u : P.space ≃ₜ (P.subspaceᶜ : Set P.space) :=
      ⟨⟨fun x => ⟨x,h x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,
        continuous_id.subtype_mk _,continuous_subtype_val⟩
    let g := u.trans e
    have : CompactSpace T := g.surjective.compactSpace g.continuous
    have ho : IsOpen ({∞} : Set (OnePoint T)) := by
      rw [OnePoint.isOpen_iff_of_mem (mem_singleton _), OnePoint.coe_preimage_infty,
        compl_empty]
      exact ⟨isClosed_univ,isCompact_univ⟩
    let D : Excision.Data := ⟨based T,{∞},Subset.rfl,by
      change closure ({∞} : Set (OnePoint T)) ⊆ interior {∞}
      rw [OnePoint.isClosed_infty.closure_eq,ho.interior_eq]⟩
    let b : T ≃ₜ D.excised.space :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr OnePoint.compl_infty.symm)
    let i := Duality.pairIso P D.excised (g.trans b) (fun x =>
      iff_of_false (OnePoint.coe_ne_infty (g x)) (h x))
    refine ⟨i.hom ≫ D.inclusion,fun _ => rfl,fun j => ?_⟩
    rw [CategoryTheory.Functor.map_comp]
    have : IsIso ((relativeHomologyFunctor ℚ ℚ j).map D.inclusion) :=
      (ordinaryRelativeHomologyMap_isIso_iff ℚ ℚ _ j).mpr (P202.Excision.isomorphism ℚ D j)
    infer_instance


open Geometry BettiTriangulation
open RepTheorySurvey.Geometric.GeometricBarycentricSubdivision
open private mem_intrinsicInterior_iff subset_of_mem_intrinsicInterior_of_mem_hull from
  MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.GeometricBarycentricSubdivision

/- On a finite geometric complex the weighted sum map is a homeomorphism.
The positive coordinates give the unique open face containing the image. -/
section Realize
open Classical
variable {n m : ℕ} (K : ComplexOf n) (v : Fin m ↪ Ambient n)

def facesOf : P202.Cellular.AbstractSimplicialComplex (Fin m) where
  simplices := {s | s.image v ∈ K.faces}
  nonempty _ hs := Finset.image_nonempty.mp (K.nonempty_of_mem_faces hs)
  face hs ht hn := K.down_closed hs (Finset.image_subset_image ht) (hn.image _)


def face (x : (facesOf K v).Realization) := x.val.weights.support.image v

def value (x : (facesOf K v).Realization) := ∑ i, x.val.weights i • v i

def wt (x : (facesOf K v).Realization) := Function.extend v (fun i => x.val.weights i) (fun _ => 0)

lemma coords (x : (facesOf K v).Realization) :
    (∀ y ∈ face K v x, 0 < wt K v x y) ∧
    (∑ y ∈ face K v x, wt K v x y) = 1 ∧
    (∑ y ∈ face K v x, wt K v x y • y) = value K v x := by
  have he (i) : wt K v x (v i) = x.val.weights i := v.injective.extend_apply _ _ i
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    rw [he]
    exact lt_of_le_of_ne (x.val.nonneg i) (Finsupp.mem_support_iff.mp hi).symm
  · rw [face,Finset.sum_image v.injective.injOn]
    simp_rw [he]
    exact x.val.total
  · rw [face,Finset.sum_image v.injective.injOn]
    simp_rw [he]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi,zero_smul])

lemma inside (x : (facesOf K v).Realization) :
    value K v x ∈ intrinsicInterior ℝ (convexHull ℝ (face K v x : Set (Ambient n))) := by
  have h : face K v x ∈ K.faces := x.property
  obtain ⟨hp,hs,he⟩ := coords K v x
  refine (mem_intrinsicInterior_iff (K.nonempty_of_mem_faces h) (K.indep h)).mpr
    ⟨fun i => wt K v x i.val,fun i => hp _ i.property,?_,?_⟩
  · exact (Finset.sum_attach _ (wt K v x)).trans hs
  · exact (Finset.sum_attach _ (fun i => wt K v x i • i)).trans he

lemma contained {s t : Finset (Ambient n)} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    {x : Ambient n} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Ambient n))))
    (hy : x ∈ convexHull ℝ (t : Set (Ambient n))) : s ⊆ t := by
  have hi : x ∈ convexHull ℝ ((s ∩ t : Finset _) : Set (Ambient n)) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    exact ⟨intrinsicInterior_subset hx,hy⟩
  exact Finset.Subset.trans (subset_of_mem_intrinsicInterior_of_mem_hull
    (K.nonempty_of_mem_faces hs) (K.indep hs) Finset.inter_subset_left hx hi)
      Finset.inter_subset_right

lemma value_inj : Function.Injective (value K v) := by
  intro x y h
  have hx := inside K v x
  rw [h] at hx
  have hy := inside K v y
  have he : face K v x = face K v y := Finset.Subset.antisymm
    (contained K x.property y.property hx (intrinsicInterior_subset hy))
    (contained K y.property x.property hy (intrinsicInterior_subset hx))
  let s := face K v x
  have hs : s ∈ K.faces := x.property
  obtain ⟨_,hx₁,hx₂⟩ := coords K v x
  obtain ⟨_,hy₁,hy₂⟩ := coords K v y
  rw [← he] at hy₁ hy₂
  let a : s → ℝ := fun i => wt K v x i.val
  let b : s → ℝ := fun i => wt K v y i.val
  have ha : ∑ i, a i = 1 := (Finset.sum_attach s (wt K v x)).trans hx₁
  have hb : ∑ i, b i = 1 := (Finset.sum_attach s (wt K v y)).trans hy₁
  have hab : a = b := by
    apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp (K.indep hs)
      a b ha hb
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ha,
      Finset.affineCombination_eq_linear_combination _ _ _ hb]
    exact ((Finset.sum_attach s (fun i => wt K v x i • i)).trans (hx₂.trans h)).trans
      ((Finset.sum_attach s (fun i => wt K v y i • i)).trans hy₂).symm
  apply Subtype.ext
  ext i
  by_cases hi : v i ∈ s
  · have hh : wt K v x (v i) = wt K v y (v i) := congrFun hab ⟨_,hi⟩
    simpa only [wt, v.injective.extend_apply] using hh
  · have hi' : v i ∉ face K v y := he ▸ (show v i ∉ face K v x from hi)
    exact (Finsupp.notMem_support_iff.mp (fun h => hi (Finset.mem_image_of_mem v h))).trans
      (Finsupp.notMem_support_iff.mp (fun h => hi' (Finset.mem_image_of_mem v h))).symm

lemma value_mem (x : (facesOf K v).Realization) : value K v x ∈ K.space :=
  SimplicialComplex.convexHull_subset_space (show face K v x ∈ K.faces from x.property)
    (intrinsicInterior_subset (inside K v x))

def realize (hv : K.vertices ⊆ range v) : (facesOf K v).Realization ≃ₜ K.space := by
  let f : (facesOf K v).Realization → K.space := fun x => ⟨_,value_mem K v x⟩
  have hc : Continuous f := (continuous_finsetSum Finset.univ fun i _ =>
    (P202.Topology.continuous_realization_weight (facesOf K v) i).smul
      (continuous_const (y := v i))).subtype_mk _
  have hi : Function.Injective f := fun _ _ h => value_inj K v (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨s,hsk,hx⟩ := SimplicialComplex.mem_space_iff.mp x.property
    obtain ⟨w,hw,hw₁,hw₂⟩ := Finset.mem_convexHull'.mp hx
    let t := Finset.univ.filter (fun i => v i ∈ s)
    have he : t.image v = s := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hi).2
      · intro hy
        obtain ⟨i,rfl⟩ := hv (show y ∈ K.vertices from by
          rw [SimplicialComplex.vertices_eq]
          exact mem_iUnion₂.mpr ⟨s,hsk,hy⟩)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
    rw [← he,Finset.sum_image v.injective.injOn] at hw₁ hw₂
    let p : Convexity.StdSimplex ℝ (Fin m) :=
      { weights := Finsupp.equivFunOnFinite.symm (fun i => if v i ∈ s then w (v i) else 0)
        nonneg := by
          intro i
          change 0 ≤ if v i ∈ s then w (v i) else 0
          split
          · exact hw _ ‹_›
          · exact le_rfl
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          change ∑ i, (if v i ∈ s then w (v i) else 0) = 1
          rw [← Finset.sum_filter]
          exact hw₁ }
    have hp : p.weights.support.image v ∈ K.faces := by
      apply K.down_closed hsk _ (p.support_weights_nonempty.image _)
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      by_contra hn
      exact Finsupp.mem_support_iff.mp hi (ite_eq_right hn)
    refine ⟨⟨p,hp⟩,Subtype.ext ?_⟩
    change ∑ i, (if v i ∈ s then w (v i) else 0) • v i = x.val
    simp only [ite_smul,zero_smul,← Finset.sum_filter]
    exact hw₂
  have : CompactSpace (facesOf K v).Realization :=
    ⟨P202.Topology.finiteRealization_compact _ (Set.toFinite _)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩) hc
end Realize

open HomologicalComplex
/-- Above the dimension of the complement all generators are relative zeros. -/
lemma vanish {m : ℕ} (K : P202.Cellular.AbstractSimplicialComplex (Fin m))
    (A : Subcomplex K) (n : ℕ)
    (h : ∀ s ∈ K.simplices, s.card = n+1 → s ∈ A.complex.simplices) :
    Subsingleton (H (⟨TopCat.of K.Realization,A.carrier K⟩ : Pair) n) := by
  classical
  let P : Pair := ⟨TopCat.of K.Realization, A.carrier K⟩
  let S := RelativeParametrizations.Simplicial.relativeComplex ℚ ℚ K A
  have hs : A.selected K n = univ := by
    apply eq_univ_of_forall
    intro s
    apply h _ s.property
    exact ((OrientedSimplicialAlgebra.simplexEquiv K n) s).property.2
  have hz : Subsingleton (S.sc n).X₂ := by
    change Subsingleton (OrientedSimplicialAlgebra.Chains K ℚ n ⧸
      Finsupp.supported ℚ ℚ (A.selected K n))
    rw [Submodule.Quotient.subsingleton_iff, hs,Finsupp.supported_univ]
  have hH : Subsingleton (S.homology n) := ModuleCat.subsingleton_of_isZero
    ((S.sc n).isZero_homology_of_isZero_X₂ (ModuleCat.isZero_of_subsingleton _))
  obtain ⟨F,_,hf⟩ := P202.SimplicialComparison.simplicialComparison ℚ ℚ K A
  have := hf n
  let e := ordinaryRelativeHomologyIso ℚ ℚ P n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (P202.SimplicialComparison.singularRelativeIso ℚ ℚ P.space P.subspace) ≪≫
    (asIso (homologyMap F.relative n)).symm
  exact e.toLinearEquiv.injective.subsingleton

theorem algebraicThm : algebraic := by
  classical
  intro n Z B hz hc hb hclosed
  obtain ⟨K,e,hK,he⟩ := BettiTriangulation.compatible n 1 Z (fun _ => B)
    hz hc (fun _ => hb)
  obtain ⟨L,hL,hS⟩ := (he 0).2 (hclosed.preimage e.continuous)
  have hv : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hK.biUnion (fun s _ => s.finite_toSet)
  let := hv.fintype
  let m := Fintype.card K.vertices
  let v : Fin m ↪ Ambient n := (Fintype.equivFin K.vertices).symm.toEmbedding.trans
    (Function.Embedding.subtype _)
  have hv' : K.vertices ⊆ range v := by
    intro y hy
    exact ⟨(Fintype.equivFin K.vertices) ⟨y,hy⟩,congrArg Subtype.val
      ((Fintype.equivFin K.vertices).symm_apply_apply ⟨y,hy⟩)⟩
  let C := facesOf K v
  let A : Subcomplex C := ⟨facesOf L v,fun _ h => hL h⟩
  let P := algebraicPair Z B
  let Q : Pair := ⟨TopCat.of C.Realization, A.carrier C⟩
  let g : Q.space ≃ₜ P.space := (realize K v hv').trans e
  have hg (x : Q.space) : g x ∈ P.subspace ↔ x ∈ Q.subspace := by
    have eq : g x ∈ P.subspace ↔ value K v x ∈ L.space :=
      Set.ext_iff.mp hS (realize K v hv' x)
    rw [eq]
    change value K v x ∈ L.space ↔ face K v x ∈ L.faces
    constructor
    · intro hx
      obtain ⟨s,hs,hy⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact L.down_closed hs (contained K x.property (hL hs) (inside K v x) hy)
        (K.nonempty_of_mem_faces x.property)
    · intro hx
      exact SimplicialComplex.convexHull_subset_space hx
        (intrinsicInterior_subset (inside K v x))
  refine ⟨⟨m,C,A,g.symm,?_⟩,?_⟩
  · ext x
    exact (show x ∈ P.subspace ↔ g.symm x ∈ Q.subspace by
      rw [← hg,g.apply_symm_apply])
  intro d ht hd j hj
  have hz' : Subsingleton (H Q j) := by
    apply vanish C A
    intro s hs hcard
    let t := s.image v
    have htk : t ∈ K.faces := hs
    change t ∈ L.faces
    by_contra hn
    let f : openFace K t → ProjectivePoints n := fun x => (e x.val).val
    have hcont : Continuous f :=
      continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)
    have hinj : Function.Injective f :=
      Subtype.val_injective.comp (e.injective.comp Subtype.val_injective)
    have him (x : openFace K t) : f x ∈ locus (Z \ B) := by
      refine ⟨(e x.val).property,fun hx => ?_⟩
      have hmem : x.val.val ∈ L.space := (Set.ext_iff.mp hS x.val).mp hx
      obtain ⟨u,hu,hy⟩ := SimplicialComplex.mem_space_iff.mp hmem
      exact hn (L.down_closed hu (contained K htk (hL hu) x.property hy)
        (K.nonempty_of_mem_faces htk))
    have hbnd := dimensionBound n d _ ht hd K t htk f hcont hinj him
    rw [show t.card = s.card from Finset.card_image_of_injective _ v.injective] at hbnd
    omega
  have : Subsingleton ((relativeHomologyFunctor ℚ ℚ (j : ℤ)).obj Q) := hz'
  exact ((relativeHomologyFunctor ℚ ℚ j).mapIso
    (Duality.pairIso Q P g hg).symm).toLinearEquiv.injective.subsingleton

/-- The model comparison also applies to an empty locally closed locus. -/
def modelIso (P : Pair.{0}) [CompactSpace P.space] [T2Space P.space] (hp : Polyhedral P)
    (T : Type) [TopologicalSpace T] (e : (P.subspaceᶜ : Set P.space) ≃ₜ T) (j : ℕ) :
    H P j ≅ LF T j := by
  let q := (comparisonThm P hp T e).choose
  have : IsIso ((relativeHomologyFunctor ℚ ℚ j).map q) :=
    (comparisonThm P hp T e).choose_spec.2 j
  exact asIso ((relativeHomologyFunctor ℚ ℚ j).map q)

open Analytification
theorem algebraicVanishing {n d j : ℕ} (Z : Set (projectiveSpace base n).left)
    (hz : IsLocallyClosed Z) (hd : topologicalKrullDim Z ≤ d) (hj : 2*d < j) :
    Subsingleton (LF (locus Z) j) := by
  obtain ⟨U,K,hu,hk,he⟩ := hz
  let B := Uᶜ
  have hb : IsClosed B := hu.isClosed_compl
  have he' : Z = K \ B := by rw [he]; ext; simp [B, and_comm]
  rw [he'] at hd ⊢
  have : CompactSpace (ProjectivePoints n) := ComplexPoints.compact_space n
  have hc := ComplexPoints.Holomorphic.underlying_continuous (projectiveSpace base n)
  have hK : IsCompact (locus K) := (hk.preimage hc).isCompact
  let P := algebraicPair K B
  have hB : IsClosed P.subspace := (hb.preimage hc).preimage continuous_subtype_val
  have ht : IsLocallyClosed (K \ B) := ⟨U,K,hu,hk,he'.symm.trans he⟩
  obtain ⟨hp,hv⟩ := algebraicThm n K B hk.isLocallyClosed hK hb.isLocallyClosed hB
  have : CompactSpace P.space := isCompact_iff_compactSpace.mp hK
  have : T2Space P.space := by
    obtain ⟨m,C,A,e,_⟩ := hp
    exact ((P202.Topology.finiteRealization_coordinateEmbedding C (Set.toFinite _)).comp
      e.isEmbedding).t2Space
  let e : (P.subspaceᶜ : Set P.space) ≃ₜ locus (K \ B) :=
    { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : Subsingleton (H P j) := hv d ht hd j hj
  exact (modelIso P hp _ e j).symm.toLinearEquiv.injective.subsingleton


/-- Comparison with augmented singular chains, including the degree-zero term. -/
def reducedIso (T : Type) [TopologicalSpace T] (j : ℤ) :
    reducedHomology ℚ ℚ (TopCat.of (OnePoint T)) j ≅ LF T j := by
  let P := based T
  have : Nonempty P.sub := ⟨⟨∞,rfl⟩⟩
  have : Subsingleton P.sub := by
    constructor
    intro x y
    exact Subtype.ext ((show x.val = (∞ : OnePoint T) from x.property).trans
      (show y.val = (∞ : OnePoint T) from y.property).symm)
  have h := reduced_projection_isIso ℚ P
    (fun i => P202.PrismHomotopy.contractible ℚ ℚ P.sub i) j
  exact asIso (homologyMap (P202Specs.RelativeSingularChains.projection (reducedFunctor ℚ ℚ) P) j) ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso
      (P202.GoodPairQuotient.relativeComparison ℚ P)

end GeoVolumeTwo.Betti.Supports
