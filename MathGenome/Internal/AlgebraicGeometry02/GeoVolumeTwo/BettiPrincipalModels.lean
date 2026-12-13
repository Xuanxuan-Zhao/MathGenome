import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiPrincipalModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiPush
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCap
import Mathlib.Analysis.Polynomial.CauchyBound

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Topology Set Filter
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open GeoVolumeTwo.Analytification GeoVolumeTwo.BettiTriangulation
open scoped OnePoint ComplexConjugate
namespace GeoVolumeTwo.Betti.PrincipalModels
open Fundamental ProperPush ComplexPoints
open ComplexPoints.Projective

variable {n : ℕ}

/-- Retaining only the first column of the rank-one projector collapses
the hyperplane at infinity to zero. Repeat it across the matrix to use
the ambient space of the triangulation API. -/
def clip (x : Ambient n) : Ambient n := fun (i,_,b) => x (i,0,b)
def readVec (x : Ambient n) (i : Fin n) : ℂ :=
  readEntry x i.succ 0 / readEntry x 0 0

def liftVec (v : E n) : Projective.Vector n :=
  ⟨Fin.cons (α := fun _ => ℂ) 1 v,fun e => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun e 0)⟩

def embed (v : E n) := clip (encode (liftVec v).val)

lemma nonzero (v : E n) : embed v ∈ patch 0 := by
  change entry (liftVec v).val 0 0 ≠ 0
  exact div_ne_zero (by simp [liftVec]) (mass_ne _)

lemma recover (v : E n) : readVec (embed v) = v := by
  ext i : 1
  change entry (liftVec v).val i.succ 0 / entry (liftVec v).val 0 0 = v i
  have h := mass_ne (liftVec v)
  simp only [entry,show (liftVec v).val 0 = 1 from rfl,
    show (liftVec v).val i.succ = v i from rfl,map_one,mul_one]
  field_simp

lemma normalize_encode (z : Projective.Vector n) (hz : z.val 0 ≠ 0) :
    embed (readVec (clip (encode z.val))) = clip (encode z.val) := by
  let c : ℂˣ := (Units.mk0 _ hz)⁻¹
  have he : (liftVec (readVec (clip (encode z.val)))).val = c • z.val := by
    funext i
    cases i using Fin.cases with
    | zero => exact (inv_mul_cancel₀ hz).symm
    | succ i =>
      change entry z.val i.succ 0 / entry z.val 0 0 = (z.val 0)⁻¹ * z.val i.succ
      have h := mass_ne z
      have hc : conj (z.val 0) ≠ 0 := by simp [hz]
      unfold entry
      field_simp
  rw [embed,he,encode_smul]

lemma continuous_clip : Continuous (clip (n := n)) := by
  apply continuous_pi
  rintro ⟨i,j,b⟩
  exact continuous_apply (i,0,b)

lemma continuous_read : ContinuousOn (readVec (n := n)) (patch 0) := by
  have h (i : Idx n) : Continuous (fun x : Ambient n => readEntry x i 0) := by
    change Continuous (fun x : Ambient n => Complex.equivRealProdCLM.symm (x (i,0,false), x (i,0,true)))
    fun_prop
  exact continuousOn_pi.mpr fun i => (h i.succ).continuousOn.div (h 0).continuousOn (fun _ hx => hx)

def oneEmbed (x : OnePoint (E n)) : Ambient n := x.elim 0 embed

lemma oneEmbed_embedding : IsEmbedding (oneEmbed (n := n)) := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts base n
  have := compact_space n
  let f := clip ∘ projector C
  have cf : Continuous f := continuous_clip.comp (projector_embedding C).continuous
  have eq (v : E n) : f (quotient C (liftVec v)) = embed v := by
    simp only [f,Function.comp_apply,projector_quotient,embed]
  have ce : Continuous (oneEmbed (n := n)) := by
    rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
    constructor
    · change Tendsto embed (cocompact (E n)) (𝓝 0)
      rw [hasBasis_cocompact.tendsto_left_iff]
      intro N hN
      obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp hN
      let K := range f ∩ Uᶜ
      have hk : IsCompact K := (isCompact_range cf).inter_right ho.isClosed_compl
      have sub : K ⊆ patch 0 := by
        rintro _ ⟨⟨x,rfl⟩,hx⟩
        obtain ⟨z,rfl⟩ := (quotientMap C).surjective x
        by_cases h : z.val 0 = 0
        · apply False.elim (hx _)
          have e : f (quotient C z) = 0 := by
            rw [show f _ = _ from congrArg clip (projector_quotient C z)]
            funext ⟨i,j,b⟩
            simp [clip,encode,entry,h]
          rwa [e]
        · change entry ((quotientMap C).surjective (quotient C z)).choose.val 0 0 ≠ 0
          change readEntry (projector C (quotient C z)) 0 0 ≠ 0
          rw [projector_quotient,read_encode]
          exact div_ne_zero (by simp [h]) (mass_ne z)
      refine ⟨readVec '' K,hk.image_of_continuousOn (continuous_read.mono sub),?_⟩
      intro v hv
      apply hU
      by_contra hn
      exact hv ⟨embed v,⟨⟨_,eq v⟩,hn⟩,recover v⟩
    · change Continuous (embed (n := n))
      have cv : Continuous (liftVec (n := n)) := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        cases i using Fin.cases with
        | zero => exact continuous_const (y := (1 : ℂ)) (X := E n)
        | succ i => exact continuous_apply i
      rw [show embed = f ∘ quotient C ∘ liftVec from funext fun v => (eq v).symm]
      exact
        (cf.comp ((quotientMap C).continuous.comp cv))
  apply (ce.isClosedEmbedding _).isEmbedding
  have hn (v : E n) : embed v ≠ 0 := fun h => nonzero v (by rw [h]; rfl)
  intro x y
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact fun _ => rfl
  · exact fun h => (hn _ h.symm).elim
  · exact fun h => (hn _ h).elim
  · intro h
    exact congrArg OnePoint.some ((Function.LeftInverse.injective recover) h)

lemma sign_fixed_clip : SignSet {x : Ambient n | x ∈ patch 0 ∧ clip (encode (column x 0)) = x} := by
  have he (k : Idx n) : FractionOn (patch 0) (fun x => entry (column x 0) k 0) := by
    refine ⟨_,_,(pair_read k 0).mul (pair_read 0 0).conj,pair_mass 0,fun x hx => ⟨?_,rfl⟩⟩
    exact mass_ne ⟨column x 0,fun h => hx (congrFun h 0)⟩
  have h := sign_forall (fun k x => ∀ l, x ∈ patch 0 ∧
    entry (column x 0) k 0 = readEntry x k l) (fun k =>
      sign_forall _ (fun l => (he k).eq (pair_read k l).frac (sign_patch 0)))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx,h⟩ k l
    exact ⟨hx,congrArg (fun y => readEntry y k l) h⟩
  · intro hx
    refine ⟨(hx 0 0).1,?_⟩
    funext ⟨k,l,b⟩
    cases b
    · exact congrArg Complex.re (hx k l).2
    · exact congrArg Complex.im (hx k l).2

lemma sign_zero : SignSet ({0} : Set (Ambient n)) := by
  convert sign_forall (fun (i : Idx n × Idx n) (x : Ambient n) => readEntry x i.1 i.2 = 0) (fun i : Idx n × Idx n => (pair_read i.1 i.2).zero) using 1
  ext x
  constructor
  · rintro rfl i; rfl
  · intro h
    funext ⟨i,j,b⟩
    cases b
    · exact congrArg Complex.re (h (i,j))
    · exact congrArg Complex.im (h (i,j))

lemma sign_affine (Z : Set (A n).left) (hz : IsClosed Z) :
    SignSet (insert 0 (embed '' {v : E n | underlying ((affineHomeomorph n).symm v) ∈ Z})) := by
  have hv (i : Fin n) : FractionOn (patch 0) (fun x : Ambient n => readVec x i) :=
    ⟨_,_,pair_read i.succ 0,pair_read 0 0,fun _ h => ⟨h,rfl⟩⟩
  have h := sign_fixed_clip.inter (sign_locallyClosed readVec hv (sign_patch 0) Z hz.isLocallyClosed)
  convert (sign_zero.compl.inter h.compl).compl using 1
  rw [Set.compl_inter,compl_compl,compl_compl,singleton_union]
  congr 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨nonzero v,?_⟩,nonzero v,?_⟩
    · let z := liftVec v
      have hc : column (embed v) 0 = column (encode z.val) 0 := rfl
      rw [hc,column_encode]
      let c := Units.mk0 _ (div_ne_zero (show conj (z.val 0) ≠ 0 by simp [z,liftVec]) (mass_ne z))
      exact congrArg clip (encode_smul c z.val)
    · rw [recover]; exact hv
  · rintro ⟨⟨hx,he⟩,_,hz⟩
    let w : Projective.Vector n := ⟨column x 0,fun e => hx (congrFun e 0)⟩
    have h := normalize_encode w hx
    change embed (readVec (clip (encode (column x 0)))) = _ at h
    rw [he] at h
    exact ⟨_,hz,h⟩

variable {X Y Z : Variety}
open scoped NNReal
local notation "pt" => Analytification.push

def ev (x : Points X) : Γ(X.left,⊤) →+* ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp (x : origin ⟶ X).left.appTop.hom

/-- Each section upstairs satisfies a monic equation. On a compact set
its coefficient functions give a bounded continuous Cauchy bound. -/
lemma bound [IsAffine X.left] (f : Y ⟶ X) [IsFinite f.left] {K : Set (Points X)}
    (hk : IsCompact K) (s : Γ(Y.left,⊤)) :
    ∃ r : ℝ≥0, ∀ y : Points Y, pt f y ∈ K → ‖ev y s‖₊ ≤ r := by
  obtain ⟨p,hp,he⟩ := f.left.finite_appTop.to_isIntegral s
  let b (x : Points X) := (p.map (ev x)).cauchyBound
  have cb : Continuous b := by
    have h (x : Points X) : b x =
        (Finset.range p.natDegree).sup (fun i => ‖ev x (p.coeff i)‖₊) + 1 := by
      simp [b,Polynomial.cauchyBound,(hp.map (ev x)).leadingCoeff,hp.natDegree_map,
        Polynomial.coeff_map]
    simp only [funext h]
    exact (Continuous.finset_sup_apply (s := Finset.range p.natDegree) (f := fun i x => ‖ev (X := X) x (p.coeff i)‖₊) (fun i _ => (continuous_value X (p.coeff i)).nnnorm)).add
      continuous_const
  obtain ⟨r,hr⟩ := hk.bddAbove_image cb.continuousOn
  refine ⟨r,fun y hy => le_trans ?_ (hr (mem_image_of_mem b hy))⟩
  have root : (p.map (ev (pt f y))).IsRoot (ev y s) := by
    rw [Polynomial.IsRoot.def,Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ p f.left.appTop.hom (ev y) s).symm.trans (by rw [he,map_zero])
  exact (root.norm_lt_cauchyBound (hp.map _).ne_zero).le

def coordMap (i : Y ⟶ A n) := affineHomeomorph n ∘ pt i

lemma coord_closed (i : Y ⟶ A n) [IsClosedImmersion i.left] :
    IsClosedEmbedding (coordMap i) :=
  (affineHomeomorph n).isClosedEmbedding.comp (closed_embedding i)

lemma finite_proper [IsAffine X.left] [IsAffine Y.left] (f : Y ⟶ X) [IsFinite f.left]
    (hx : good X) (hy : good Y) : IsProperMap (pt f) := by
  obtain ⟨m,j,hj⟩ := affine_model X hx
  have := (coord_closed j).locallyCompactSpace
  have := hausdorff X hx
  obtain ⟨n,i,hi⟩ := affine_model Y hy
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuousMaps f,?_⟩
  intro K hk
  choose r hr using fun a : Fin n => bound f hk (i.left.appTop (AffineSpace.coord base a))
  let R := Finset.univ.sup r
  apply ((coord_closed i).isProperMap.isCompact_preimage
    (isCompact_closedBall (0 : E n) (R : ℝ))).of_isClosed_subset
      (hk.isClosed.preimage (continuousMaps f))
  intro y hy
  change coordMap i y ∈ Metric.closedBall _ _
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg R.coe_nonneg]
  intro a
  exact NNReal.coe_le_coe.mpr ((hr a y hy).trans (Finset.le_sup (f := r) (Finset.mem_univ a)))

open P202.Cellular P202Specs.RelativeParametrizations.Simplicial
open RepTheorySurvey.Geometric.RealPolynomialChartTriangulation
open RepTheorySurvey.Geometric.RealPolynomialChartTriangulationSpecs
open Geometry Classical

/-- Use one vertex numbering and one realization map for both subcomplexes. -/
lemma compatible_sign (D : Cap.Data) [CompactSpace D.space]
    (hl : IsClosed D.left) (hr : IsClosed D.right) (f : D.space → Ambient n)
    (hf : IsEmbedding f) (hs : SignSet (range f)) (ha : SignSet (f '' D.left))
    (hb : SignSet (f '' D.right)) : Compatible D := by
  obtain ⟨P,hP⟩ := hs
  obtain ⟨Q,hQ⟩ := ha
  obtain ⟨R,hR⟩ := hb
  let T := P ∪ (Q ∪ R)
  have ht : IsUnionOfSignCells T (range f) :=
    fun _ _ h => hP fun p hp => h p (Finset.mem_union_left _ hp)
  obtain ⟨K,e,hk,h⟩ := compactSignTriangulation _ T _ (isCompact_range hf.continuous) ht
  let g := e.trans hf.toHomeomorph.symm
  have finite : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hk.biUnion fun _ _ => Finset.finite_toSet _
  let := finite.fintype
  let a := (Fintype.equivFin K.vertices).symm
  let v := a.toEmbedding.trans (Function.Embedding.subtype (· ∈ K.vertices))
  have hv : K.vertices ⊆ range v := fun x hx =>
    ⟨a.symm ⟨x,hx⟩,congrArg Subtype.val (a.apply_symm_apply ⟨x,hx⟩)⟩
  let c := (Supports.realize K v hv).trans g
  have aux (S : Set D.space) (hc : IsClosed S) (hu : IsUnionOfSignCells T (f '' S)) :
      ∃ A : Subcomplex (Supports.facesOf K v), S = c.symm ⁻¹' A.carrier _ := by
    have eq : g ⁻¹' S = (fun x => (e x).val) ⁻¹' (f '' S) := by
      ext x
      have hx : f (g x) = (e x).val :=
        congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply (e x))
      simp only [mem_preimage, ← hx, hf.injective.mem_set_image]
    obtain ⟨L,hL,he⟩ := closed_subcomplex hk (S := g ⁻¹' S) (eq.symm ▸ h _ hu)
      (hc.preimage g.continuous)
    refine ⟨⟨Supports.facesOf L v,fun _ hs => hL hs⟩,?_⟩
    ext y
    obtain ⟨x,rfl⟩ := c.surjective y
    rw [mem_preimage,c.symm_apply_apply]
    change Supports.realize K v hv x ∈ g ⁻¹' S ↔ Supports.face K v x ∈ L.faces
    rw [he]
    change Supports.value K v x ∈ L.space ↔ _
    constructor
    · intro hx
      obtain ⟨s,hs,hy⟩ := SimplicialComplex.mem_space_iff.mp hx
      apply L.down_closed hs _ (K.nonempty_of_mem_faces x.property)
      exact Supports.contained K x.property (hL hs) (Supports.inside K v x) hy
    · exact fun h => SimplicialComplex.convexHull_subset_space h
        (intrinsicInterior_subset (Supports.inside K v x))
  obtain ⟨A,hA⟩ := aux _ hl fun _ _ t => hQ fun p hp =>
    t p (Finset.mem_union_right _ (Finset.mem_union_left _ hp))
  obtain ⟨B,hB⟩ := aux _ hr fun _ _ t => hR fun p hp =>
    t p (Finset.mem_union_right _ (Finset.mem_union_right _ hp))
  exact ⟨_,_,A,B,c.symm,hA,hB⟩

def data (X : Variety) (S : Set X.left) : Cap.Data :=
  ⟨TopCat.of (OnePoint (Points X)),insert ∞ (OnePoint.some '' (underlying ⁻¹' S)),{∞}⟩

lemma mem_data (S : Set X.left) (x : Points X) :
    OnePoint.some x ∈ (data X S).left ↔ underlying x ∈ S := by
  change OnePoint.some x ∈ insert ∞ (OnePoint.some '' (underlying ⁻¹' S)) ↔ _
  simp [OnePoint.coe_injective.mem_set_image]

lemma sign_subset (i : X ⟶ A n) [IsClosedImmersion i.left] (S : Set X.left)
    (hs : IsClosed S) :
    SignSet ((oneEmbed ∘ OnePoint.map (coordMap i)) '' (data X S).left) := by
  convert sign_affine _ (i.left.isClosedEmbedding.isClosedMap S hs) using 1
  change _ '' insert _ _ = _
  rw [image_insert_eq,image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨coordMap i p,?_,rfl⟩
    simp only [mem_ofPred_eq,coordMap,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact ⟨underlying p,hp,rfl⟩
  · rintro ⟨v,⟨z,hz,he⟩,rfl⟩
    obtain ⟨p,hp⟩ := closed_point_lift i _ ⟨z,he⟩
    have h : coordMap i p = v := by rw [coordMap,Function.comp_apply,hp,Homeomorph.apply_symm_apply]
    refine ⟨p,?_,congrArg embed h⟩
    have e : underlying p = z := i.left.isClosedEmbedding.injective
      ((congrArg underlying hp).trans he.symm)
    change underlying p ∈ S; rwa [e]

lemma good_data [IsAffine X.left] (hx : good X) {S : Set X.left} (hs : IsClosed S) :
    Cap.Good (data X S) := by
  obtain ⟨n,i,hi⟩ := affine_model X hx
  have := hausdorff X hx
  have := (coord_closed i).locallyCompactSpace
  have hc : IsClosed (data X S).left := by
    have ho := OnePoint.isOpenMap_coe _ (hs.isOpen_compl.preimage
      (Holomorphic.underlying_continuous X))
    change IsOpen (OnePoint.some '' (underlying ⁻¹' S : Set (Points X))ᶜ) at ho
    rw [image_compl_eq_range_sdiff_image OnePoint.coe_injective] at ho
    apply isOpen_compl_iff.mp
    change IsOpen (insert ∞ (OnePoint.some '' (underlying ⁻¹' S)))ᶜ
    rw [← singleton_union,compl_union,OnePoint.compl_infty]
    exact ho
  have hr : IsClosed (data X S).right := OnePoint.isClosed_infty
  refine ⟨inferInstanceAs (CompactSpace (OnePoint (Points X))),
    inferInstanceAs (T2Space (OnePoint (Points X))),hc,hr,?_⟩
  have hm : IsEmbedding (OnePoint.map (coordMap i)) := by
    apply ((Supports.functorialThm.1 _ (coord_closed i).isProperMap).isClosedEmbedding _).isEmbedding
    intro x y
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · exact fun _ => rfl
    · exact fun h => (OnePoint.coe_ne_infty _ h.symm).elim
    · exact fun h => (OnePoint.coe_ne_infty _ h).elim
    · exact fun h => congrArg OnePoint.some ((coord_closed i).injective (OnePoint.coe_injective h))
  have : CompactSpace (data X S).space := inferInstanceAs (CompactSpace (OnePoint (Points X)))
  refine compatible_sign _ hc hr _ (oneEmbed_embedding.comp hm) ?_ (sign_subset i S hs) ?_
  · have h : (data X univ).left = univ := by
      change insert ∞ (OnePoint.some '' (underlying ⁻¹' univ : Set (Points X))) = _
      rw [preimage_univ,image_univ,OnePoint.insert_infty_range_coe]
    have t := sign_subset i univ isClosed_univ
    rw [h,image_univ] at t
    exact t
  · change SignSet (_ '' ({∞} : Set (OnePoint (Points X))))
    rw [image_singleton]
    exact sign_zero

/-- Intersect the boundary subcomplex with the support subcomplex. -/
lemma out_polyhedral {D : Cap.Data} (h : Compatible D) : Polyhedral (Cap.out D) := by
  obtain ⟨m,K,A,B,e,ha,hb⟩ := h
  let C : P202.Cellular.AbstractSimplicialComplex (Fin m) :=
    ⟨A.complex.simplices ∩ B.complex.simplices,fun s hs => A.complex.nonempty s hs.1,
      fun hs ht hn => ⟨A.complex.face hs.1 ht hn,B.complex.face hs.2 ht hn⟩⟩
  let L : Subcomplex A.complex := ⟨C,fun _ hs => hs.1⟩
  have iffA (x : D.space) : x ∈ D.left ↔ e x ∈ A.carrier K := Set.ext_iff.mp ha x
  let i : A.complex.Realization → K.Realization := fun z => ⟨z.val,A.subset z.property⟩
  have ci : Continuous i := (P202.Topology.finiteRealization_coordinateEmbedding K (Set.toFinite _)).continuous_iff.mpr
    (continuous_pi fun v => P202.Topology.continuous_realization_weight A.complex v)
  let f : D.left ≃ₜ A.complex.Realization :=
    { toFun := fun x => ⟨(e x.val).val,(iffA _).mp x.property⟩
      invFun := fun z => ⟨e.symm (i z),(iffA _).mpr (by rw [e.apply_symm_apply]; exact z.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun z => Subtype.ext (congrArg (fun x : K.Realization => x.val) (e.apply_symm_apply (i z)))
      continuous_toFun := (P202.Topology.finiteRealization_coordinateEmbedding A.complex (Set.toFinite _)).continuous_iff.mpr
        (continuous_pi fun v => (P202.Topology.continuous_realization_weight K v).comp (e.continuous.comp continuous_subtype_val))
      continuous_invFun := (e.symm.continuous.comp ci).subtype_mk _ }
  refine ⟨m,A.complex,L,f,?_⟩
  ext x
  exact (Set.ext_iff.mp hb x.val).trans
    ⟨fun hx => ⟨(iffA _).mp x.property,hx⟩,fun hx => hx.2⟩

open GeoVolumeTwo.Analytification

lemma support_model {D : Cap.Data} (h : Cap.Good D) {X Y : Variety}
    (M : Model X D.rightPair) (j : Y ⟶ X) [IsClosedImmersion j.left]
    (hs : ∀ x, M.incl x ∈ D.left ↔ underlying x ∈ range j.left.base) :
    ∃ N : Model Y (Cap.out D), ∀ y, (N.incl y).val = M.incl (Analytification.push j y) := by
  have := h.1
  have := h.2.1
  let := isCompact_iff_compactSpace.mp h.2.2.1.isCompact
  obtain ⟨hj,hr⟩ := immersion_points j
  let f : Points Y → D.left := fun y =>
    ⟨M.incl (Analytification.push j y),(hs _).mpr (show Analytification.push j y ∈
      underlying ⁻¹' range j.left.base from hr ▸ mem_range_self _)⟩
  have he : IsEmbedding f := IsEmbedding.of_comp
    (g := Subtype.val) (M.embedding.continuous.comp hj.continuous |>.subtype_mk _)
    continuous_subtype_val (M.embedding.isEmbedding.comp hj)
  have hi : range f = (Subtype.val ⁻¹' D.right : Set D.left)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact outside M _
    · intro hx
      obtain ⟨p,hp⟩ := (show x.val ∈ range M.incl from M.image.symm ▸ hx)
      have hm : p ∈ range (Analytification.push j) := by
        rw [hr]
        exact (hs p).mp (hp.symm ▸ x.property)
      obtain ⟨y,rfl⟩ := hm
      exact ⟨y,Subtype.ext hp⟩
  have ho : IsOpen (range f) := hi.symm ▸
    (h.2.2.2.1.preimage continuous_subtype_val).isOpen_compl
  exact ⟨⟨inferInstanceAs (CompactSpace D.left),inferInstanceAs (T2Space D.left),
    out_polyhedral h.2.2.2.2,f,⟨he,ho⟩,hi⟩,fun _ => rfl⟩

def ambientModel {S : Set X.left} (h : Cap.Good (data X S)) :
    Model X (data X S).rightPair where
  compact := h.1
  separated := h.2.1
  finite := by
    obtain ⟨m,K,A,B,e,_,hb⟩ := h.2.2.2.2
    exact ⟨m,K,B,e,hb⟩
  incl := OnePoint.some
  embedding := OnePoint.isOpenEmbedding_coe
  image := OnePoint.compl_infty.symm

/-- A positive weight on the affine part vanishing at infinity. Divide
also by one plus the norm of the section to control arbitrary growth. -/
lemma decay [IsAffine X.left] (hx : good X) (t : Points X → E 1) (ht : Continuous t) :
    ∃ w : Points X → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧
      Continuous (fun x : OnePoint (Points X) => x.elim (0 : E 1) (fun y => w y • t y)) := by
  obtain ⟨n,i,hi⟩ := affine_model X hx
  let r (x : Points X) := ‖embed (coordMap i x)‖
  have hc := oneEmbed_embedding.continuous.comp
    (Supports.functorialThm.1 _ (coord_closed i).isProperMap)
  obtain ⟨h₀,h₁⟩ := (OnePoint.continuous_iff _).mp hc
  have hr : Continuous r := h₁.norm
  have hp (x : Points X) : 0 < r x := norm_pos_iff.mpr fun h =>
    nonzero (coordMap i x) (by rw [h]; rfl)
  let w (x : Points X) := r x / (1 + ‖t x‖)
  have hw : Continuous w := hr.div (continuous_const.add ht.norm) (by intro x; positivity)
  refine ⟨w,hw,fun x => div_pos (hp x) (by positivity), (OnePoint.continuous_iff _).mpr
    ⟨?_,hw.smul ht⟩⟩
  change Tendsto (fun x => w x • t x) _ (𝓝 0)
  refine squeeze_zero_norm ?_ (show Tendsto r _ (𝓝 0) from ?_)
  · intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < w x from div_pos (hp x) (by positivity))]
    rw [show w x = _ from (rfl : w x = r x / (1 + ‖t x‖)),div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 1 + ‖t x‖)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (hp x).le)
  · change Tendsto (fun x => embed (coordMap i x)) _ (𝓝 0) at h₀
    simpa using h₀.norm

abbrev plane := localPair (E 1) 0
abbrev interiorPair (X : Variety) (S : Set X.left) : Pair :=
  ⟨TopCat.of (Points X), {x | OnePoint.some x ∉ (data X S).left}⟩

lemma pairing {P Q : Pair.{0}} (f : P ⟶ Q) (a : HC Q 2) (z : H P 2) :
    Duality.evaluate P 2 (pull f 2 a) z = Duality.evaluate Q 2 a (Betti.push f 2 z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural ℚ ℚ ℚ
    (relativeMap (SingularChains.ordinaryFunctor ℚ ℚ) f) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (2 : ℤ) a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

lemma extend [IsAffine X.left] (hx : good X) (s : Γ(X.left,⊤)) (S : Set X.left)
    (hs : ∀ x : Points X, OnePoint.some x ∈ (data X S).left ↔ value (X := X) s x = 0)
    (a : HC plane 2) :
    ∃ (b : HC (Cap.co (data X S)) 2) (k : interiorPair X S ⟶ Cap.co (data X S))
      (t : interiorPair X S ⟶ plane),
      (∀ x, k.map x = OnePoint.some x) ∧ (∀ x, t.map x 0 = value (X := X) s x) ∧
      pull k 2 b = pull t 2 a := by
  let v (x : Points X) : E 1 := fun _ => value (X := X) s x
  have cv : Continuous v := continuous_pi fun _ => continuous_value X s
  have nv (x : Points X) (h : OnePoint.some x ∉ (data X S).left) : v x ≠ 0 :=
    fun e => h ((hs x).mpr (congrFun e 0))
  obtain ⟨w,cw,pw,cc⟩ := decay hx v cv
  let k : interiorPair X S ⟶ Cap.co (data X S) :=
    ⟨TopCat.ofHom ⟨OnePoint.some,OnePoint.continuous_coe⟩,fun _ h => h⟩
  let t : interiorPair X S ⟶ plane := ⟨TopCat.ofHom ⟨v,cv⟩,nv⟩
  let l : Cap.co (data X S) ⟶ plane :=
    ⟨TopCat.ofHom ⟨_,cc⟩,by
      intro x
      change OnePoint (Points X) at x
      induction x using OnePoint.rec with
      | infty => exact fun h => (h (Or.inl rfl)).elim
      | coe x => exact fun h => smul_ne_zero (pw x).ne' (nv x h)⟩
  refine ⟨pull l 2 a,k,t,fun _ => rfl,fun _ => rfl,?_⟩
  let u (z : unitInterval × Points X) := (1 - (z.1 : ℝ)) + (z.1 : ℝ) * w z.2
  have cu : Continuous u := by unfold u; fun_prop
  have H : PrismHomotopy.PairHomotopy t (k ≫ l) := by
    refine ⟨⟨⟨fun z => u z • v z.2,cu.smul (cv.comp continuous_snd)⟩,?_,?_⟩,?_⟩
    · intro x; simp only [u,Set.Icc.coe_zero,sub_zero,zero_mul,add_zero,one_smul]; rfl
    · intro x; simp only [u,Set.Icc.coe_one,sub_self,one_mul,zero_add]; rfl
    · intro r x
      have hu : 0 < u (r,x.val) := by
        change 0 < 1 - (r : ℝ) + (r : ℝ) * w x.val
        rcases r.property.1.eq_or_lt with h|h
        · rw [← h]; norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr r.property.2) (mul_pos h (pw _))
      exact smul_ne_zero hu.ne' (nv _ x.property)
  rw [Cap.pull_comp]
  apply (Duality.evaluate _ 2).injective
  ext z
  rw [pairing,pairing,Cap.push_homotopy H]

def supportMap (f : Y ⟶ X) (hf : IsProperMap (pt f)) (S : Set X.left) :
    Cap.Map (data Y (f.left ⁻¹' S)) (data X S) where
  f := Supports.induced (pt f) (Supports.functorialThm.1 _ hf)
  support := by
    intro x
    change OnePoint (Points Y) at x
    induction x using OnePoint.rec with
    | infty => exact iff_of_true (Or.inl rfl) (Or.inl rfl)
    | coe y => exact (mem_data _ y).trans (mem_data S (pt f y)).symm

def inclusion {S T : Set Y.left} (h : S ⊆ T) :
    Cap.out (data Y S) ⟶ Cap.out (data Y T) :=
  let sub : (data Y S).left ⊆ (data Y T).left :=
    insert_subset_insert (image_mono (preimage_mono h))
  ⟨TopCat.ofHom ⟨Set.inclusion sub,continuous_inclusion sub⟩,fun _ h => h⟩

/-- Use full inverse images including infinity. Each branch occupies a
closed subset of the same compactified source, so the pair map to the
target support can be taken to be the composite on the nose. -/
theorem existenceThm : existence := by
  intro X Y Z f s i hx hy _ ax ay _ _ hf _ hi _ hs I _ W j p _ _ hj sq _
  let S := range i.left.base
  let T := f.left ⁻¹' S
  let U := fun r => range (j r).left.base
  have cs : IsClosed S := i.left.isClosedEmbedding.isClosed_range
  have hd := good_data hx cs
  have he := good_data hy (cs.preimage f.left.continuous)
  have hU (r) : IsClosed (U r) := (j r).left.isClosedEmbedding.isClosed_range
  have hu (r) := good_data hy (hU r)
  have sub (r) : U r ⊆ T := by
    rintro _ ⟨w,rfl⟩
    exact ⟨(p r).left w,congrArg (fun k : (W r).left ⟶ X.left => k w) (sq r).symm⟩
  let M := ambientModel hd
  let N := ambientModel he
  let g := supportMap f (finite_proper f hx hy) S
  obtain ⟨L,hL⟩ := support_model hd M i (mem_data S)
  choose R hR using fun r => support_model (hu r) (ambientModel (hu r)) (j r) (mem_data (U r))
  let u := fun r => inclusion (sub r)
  have hz (x : Points X) : M.incl x ∈ (data X S).left ↔ value (X := X) s x = 0 := by
    rw [show M.incl x = OnePoint.some x from rfl,mem_data]
    exact (hs _).trans ((not_congr ((X.left.mem_basicOpen s _ trivial).symm.trans
      (mem_basic x s))).trans not_not)
  refine ⟨⟨data X S,data Y T,hd,he,M,N,g,fun _ => rfl,hz,fun y =>
    (g.support (N.incl y)).trans (hz (pt f y)),L,hL,fun r => Cap.out (data Y (U r)),
    R,u,?_,hR,fun r => u r ≫ g.onSupport,?_,fun _ => rfl,extend hx s S hz⟩⟩
  · intro r x _ y _ e
    exact Subtype.ext (congrArg (fun a : (data Y T).left => a.val) e)
  · intro r w
    apply Subtype.ext
    change g.f.map ((R r).incl w).val = (L.incl (pt (p r) w)).val
    rw [hR,hL]
    have eq : j r ≫ f = p r ≫ i := Over.OverMorphism.ext (sq r)
    change OnePoint.some (pt f (pt (j r) w)) = OnePoint.some (pt i (pt (p r) w))
    rw [← ComplexPoints.push_comp,← ComplexPoints.push_comp,eq]

end GeoVolumeTwo.Betti.PrincipalModels
