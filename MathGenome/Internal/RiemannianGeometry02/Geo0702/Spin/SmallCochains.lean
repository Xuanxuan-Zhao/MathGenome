import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmallCochains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SmallChainEquivalence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.SmallChainHomology P202Specs.CohomologyPairs
open Geo0702.CoverComplex.Spec
open scoped Simplicial

namespace Geo0702.SmallCochains

open Spec
open P202.SmallChainEquivalence (smallBasis smallBasis_coe smallSimplexInclusion smallSubspace_basis)

universe u v w z

section Coordinates

variable (R : Type u) [CommRing R]
variable {ι : Type v} [LinearOrder ι] {P : Pair.{w}} (U : OpenCover P.space ι)

omit [LinearOrder ι] in
private lemma generator_coe (n : ℕ) (s : SmallSimplex P U n) :
    (generator R U n s).val = Finsupp.single s.1 1 :=
  smallBasis_coe R U n s

omit [LinearOrder ι] in
private lemma subspace_small_range (n : ℕ) (s : SmallSimplex P U n) :
    (∃ t, smallSimplexInclusion U P.subspace n t = s) ↔ supported P.subspace s.1 := by
  constructor
  · rintro ⟨t, rfl⟩
    rintro _ ⟨x, rfl⟩
    exact (P202.RelativeSingularChains.simplex_image P n _).mp ⟨t.1, rfl⟩ x
  · intro hs
    obtain ⟨t, ht⟩ := (P202.RelativeSingularChains.simplex_image P n s.1).mpr (fun x => hs ⟨x, rfl⟩)
    obtain ⟨i, hi⟩ := s.2
    have hti : ∀ x, (simplexEquiv P.sub n t x).val ∈ U.sets i := by
      intro x
      apply hi
      refine ⟨x, ?_⟩
      rw [← ht]
      rfl
    let j : restrictedIndex U P.subspace :=
      ⟨i, simplexEquiv P.sub n t default, hti default⟩
    refine ⟨⟨t, j, ?_⟩, Subtype.ext ht⟩
    rintro _ ⟨x, rfl⟩
    exact hti x

omit [LinearOrder ι] in
private lemma quotientGenerator_zero (n : ℕ) (s : SmallSimplex P U n)
    (hs : supported P.subspace s.1) : quotientGenerator R U n s = 0 := by
  obtain ⟨t, rfl⟩ := (subspace_small_range U n s).mpr hs
  rw [quotientGenerator]
  change (cokernel.π (smallSubspaceInclusion R U P.subspace)).f n
    (smallBasis R U n (smallSimplexInclusion U P.subspace n t)) = 0
  rw [← smallSubspace_basis]
  exact congrArg
    (fun f : smallComplex R (restrictedCover U P.subspace) ⟶ smallRelativeComplex R U P.subspace =>
      f.f n (smallBasis R (restrictedCover U P.subspace) n t))
    (cokernel.condition (smallSubspaceInclusion R U P.subspace))

private def coordinateMap (n : ℕ) : (smallRelativeDual R U).X n →ₗ[R] Small R P U n where
  toFun a := ⟨evalSmall R U n a, by
    intro s hs
    change (show (smallRelativeComplex R U P.subspace).X n →ₗ[R] R from a)
      (quotientGenerator R U n s) = 0
    rw [quotientGenerator_zero R U n s hs, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LinearOrder ι] in
private lemma coordinateMap_injective (n : ℕ) :
    Function.Injective (coordinateMap R U n) := by
  intro a b h
  let π := (cokernel.π (smallSubspaceInclusion R U P.subspace)).f n
  have he : Epi π := by dsimp [π]; infer_instance
  change ((smallRelativeComplex R U P.subspace).X n →ₗ[R] R) at a b
  have hp : Function.Surjective π := (ModuleCat.epi_iff_surjective π).mp he
  change a = b
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := hp x
  have hh : a.comp π.hom = b.comp π.hom := by
    apply (smallBasis R U n).ext
    intro s
    exact congrArg (fun c : Small R P U n => c.1 s) h
  exact LinearMap.congr_fun hh c

omit [LinearOrder ι] in
private lemma coordinateMap_surjective (n : ℕ) :
    Function.Surjective (coordinateMap R U n) := by
  intro b
  let m := smallSubspaceInclusion R U P.subspace
  let E : ULift.{w} R ≃ₗ[R] R := ULift.moduleEquiv
  let l : (smallComplex R U).X n ⟶ ModuleCat.of R (ULift.{w} R) :=
    ModuleCat.ofHom ((smallBasis R U n).constr ℕ (E.symm ∘ b.1))
  have hl : m.f n ≫ l = 0 := by
    apply ModuleCat.hom_ext
    apply (smallBasis R (restrictedCover U P.subspace) n).ext
    intro t
    change l (m.f n (smallBasis R (restrictedCover U P.subspace) n t)) = 0
    rw [smallSubspace_basis]
    change (smallBasis R U n).constr ℕ (E.symm ∘ b.1)
      (smallBasis R U n (smallSimplexInclusion U P.subspace n t)) = 0
    rw [Module.Basis.constr_basis]
    change E.symm (b.1 _) = 0
    rw [b.property _ ((subspace_small_range U n _).mp ⟨t, rfl⟩), map_zero]
  let a := (PreservesCokernel.iso (HomologicalComplex.eval _ _ n) m).hom ≫
    cokernel.desc (m.f n) l hl
  refine ⟨E.toLinearMap.comp a.hom, Subtype.ext ?_⟩
  funext s
  have hπ : (cokernel.π m).f n ≫ a = l := by
    dsimp only [a]
    rw [← Category.assoc]
    exact (PreservesCokernel.π_iso_hom_assoc (HomologicalComplex.eval _ _ n) m _).trans
      (cokernel.π_desc _ _ _)
  change E (a ((cokernel.π m).f n (generator R U n s))) = b.1 s
  have hh := congrArg (fun f : (smallComplex R U).X n ⟶ ModuleCat.of R (ULift.{w} R) =>
      f (generator R U n s)) hπ
  change a ((cokernel.π m).f n (generator R U n s)) = l (generator R U n s) at hh
  rw [hh]
  change E ((smallBasis R U n).constr ℕ (E.symm ∘ b.1) (smallBasis R U n s)) = _
  rw [Module.Basis.constr_basis]
  exact E.apply_symm_apply _

theorem coordinates : coordinates_type.{u,v,w} := by
  intro R _ P ι _ U n
  exact ⟨LinearEquiv.ofBijective (coordinateMap R U n)
    ⟨coordinateMap_injective R U n, coordinateMap_surjective R U n⟩, fun _ _ => rfl⟩

private def faceOfSmall {n : ℕ} (s : SmallSimplex P U (n+1)) (j : Fin (n+2)) :
    SmallSimplex P U n :=
  ⟨face j s.1, by
    obtain ⟨i, hi⟩ := s.2
    exact ⟨i, face_supported hi j⟩⟩

omit [LinearOrder ι] in
private lemma smallD_apply (n : ℕ) (b : Small R P U n) (s : SmallSimplex P U (n+1)) :
    (smallD R U n b).1 s = ∑ j : Fin (n+2), (-1 : ℤ)^j.val • b.1 (faceOfSmall U s j) := by
  change ((∑ j : Fin (n+2), (-1 : R)^j.val • smallFace R U j) b).1 s = _
  rw [LinearMap.sum_apply]
  let ev : Small R P U (n+1) →ₗ[R] R :=
    (LinearMap.proj s).comp (Small R P U (n+1)).subtype
  change ev (∑ x, (-1 : R)^x.val • smallFace R U x b) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : R)^j.val * b.1 (faceOfSmall U s j) = _
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]

omit [LinearOrder ι] in
private lemma quotient_boundary (n : ℕ) (s : SmallSimplex P U (n+1)) :
    (smallRelativeComplex R U P.subspace).d (n+1) n (quotientGenerator R U (n+1) s) =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • quotientGenerator R U n (faceOfSmall U s j) := by
  let π := cokernel.π (smallSubspaceInclusion R U P.subspace)
  have h : (smallComplex R U).d (n+1) n (generator R U (n+1) s) =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • generator R U n (faceOfSmall U s j) := by
    apply Subtype.ext
    simp only [smallComplex, ChainComplex.of_d]
    change boundary R R P.space n ((generator R U (n+1) s).val) =
      (smallModule R U n).subtype (∑ j, (-1 : ℤ)^j.val • generator R U n (faceOfSmall U s j))
    rw [map_sum]
    simp only [map_zsmul, Submodule.subtype_apply, generator_coe]
    exact P202.SingularChains.boundary_single R R P.space n s.1 1
  have hc := congrArg (fun f => f (generator R U (n+1) s)) (π.comm (n+1) n)
  change (smallRelativeComplex R U P.subspace).d (n+1) n
    (π.f (n+1) (generator R U (n+1) s)) = _
  change (smallRelativeComplex R U P.subspace).d (n+1) n
    (π.f (n+1) (generator R U (n+1) s)) =
    π.f n ((smallComplex R U).d (n+1) n (generator R U (n+1) s)) at hc
  rw [hc, h]
  exact (map_sum (π.f n).hom _ _).trans
    (Finset.sum_congr rfl fun j _ => map_zsmul (π.f n).hom _ _)

theorem coboundary : Spec.coboundary_type.{u,v,w} := by
  intro R _ P ι _ U n a b h s
  rw [smallD_apply, evalSmall]
  change (smallRelativeComplex R U P.subspace).X n →ₗ[R] R at a
  change _ = a ((smallRelativeComplex R U P.subspace).d (n+1) n
    (quotientGenerator R U (n+1) s))
  rw [quotient_boundary, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h, evalSmall, map_zsmul]

theorem pullback : Spec.pullback_type.{u,v,w,z} := by
  intro R _ P Q ι κ _ _ U V f n a b h s
  exact h _

theorem coefficientChange : coefficientChange_type.{u,v,w} := by
  intro R S _ _ g P ι _ U n a
  apply Subtype.ext
  funext s
  change g ((smallD R U n a).1 s) =
    (smallD S U n (coefficientValues R g U n a)).1 s
  rw [smallD_apply, smallD_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_zsmul g _ _

end Coordinates

section Comparison

variable (R : Type u) [CommRing R]

private abbrev intDual := dualComplexFunctor R R (ComplexShape.down ℤ)

private def dualHomotopyEquiv {K L : ChainComplex (ModuleCat.{w} R) ℕ}
    (e : HomotopyEquiv K L) :
    HomotopyEquiv ((dualNat R).obj (op L)) ((dualNat R).obj (op K)) where
  hom := (dualNat R).map e.hom.op
  inv := (dualNat R).map e.inv.op
  homotopyHomInvId := by
    rw [← Functor.map_comp, ← op_comp, ← CategoryTheory.Functor.map_id (dualNat R) (op L)]
    exact (dualFunctor R R).mapHomotopy e.homotopyInvHomId.op
  homotopyInvHomId := by
    rw [← Functor.map_comp, ← op_comp, ← CategoryTheory.Functor.map_id (dualNat R) (op K)]
    exact (dualFunctor R R).mapHomotopy e.homotopyHomInvId.op

private def extendEquiv {K L : CochainComplex (ModuleCat.{max u w} R) ℕ}
    (e : HomotopyEquiv K L) :
    HomotopyEquiv (integerGrading R K) (integerGrading R L) where
  hom := extendMap e.hom ComplexShape.embeddingUpNat
  inv := extendMap e.inv ComplexShape.embeddingUpNat
  homotopyHomInvId := by
    simpa only [extendMap_comp, extendMap_id] using
      e.homotopyHomInvId.extend ComplexShape.embeddingUpNat
  homotopyInvHomId := by
    simpa only [extendMap_comp, extendMap_id] using
      e.homotopyInvHomId.extend ComplexShape.embeddingUpNat

private abbrev upDegree (n : ℕ) :
    ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl

private def gradingComponent
    {K : CochainComplex (ModuleCat.{max u w} R) ℤ}
    {L : CochainComplex (ModuleCat.{max u w} R) ℕ}
    (e : ∀ n : ℕ, K.X (n : ℤ) ≅ L.X n)
    (hz : ∀ n : ℤ, n < 0 → IsZero (K.X n)) (i : ℤ) :
    K.X i ≅ (integerGrading R L).X i :=
  match i with
  | .ofNat n => e n ≪≫ (L.extendXIso ComplexShape.embeddingUpNat (upDegree n)).symm
  | .negSucc n => (hz _ (by omega)).iso
      (L.isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro k
        change (k : ℤ) ≠ Int.negSucc n
        omega))

private def regrade
    {K : CochainComplex (ModuleCat.{max u w} R) ℤ}
    {L : CochainComplex (ModuleCat.{max u w} R) ℕ}
    (e : ∀ n : ℕ, K.X (n : ℤ) ≅ L.X n)
    (hz : ∀ n : ℤ, n < 0 → IsZero (K.X n))
    (hc : ∀ n : ℕ, (e n).hom ≫ L.d n (n+1) =
      K.d (n : ℤ) ((n+1 : ℕ) : ℤ) ≫ (e (n+1)).hom) :
    K ≅ integerGrading R L := by
  refine Hom.isoOfComponents (gradingComponent R e hz) ?_
  intro i j hij
  cases i with
  | negSucc n => exact (hz _ (by omega)).eq_of_src _ _
  | ofNat n =>
    have hj : j = ((n+1 : ℕ) : ℤ) := by simpa [ComplexShape.up_Rel] using hij.symm
    subst j
    change ((e n).hom ≫ (L.extendXIso _ (upDegree n)).inv) ≫
        (L.extend ComplexShape.embeddingUpNat).d (n : ℤ) ((n+1 : ℕ) : ℤ) =
      K.d (n : ℤ) ((n+1 : ℕ) : ℤ) ≫ (e (n+1)).hom ≫
        (L.extendXIso _ (upDegree (n+1))).inv
    rw [L.extend_d_eq ComplexShape.embeddingUpNat (upDegree n) (upDegree (n+1))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simp only [← Category.assoc, hc n]

private abbrev dualDegreeIso
    {K : ChainComplex (ModuleCat.{max u w} R) ℤ}
    {L : ChainComplex (ModuleCat.{max u w} R) ℕ}
    (e : ∀ n : ℕ, K.X (n : ℤ) ≅ L.X n) (n : ℕ) :
    ((intDual R).obj (op K)).X (n : ℤ) ≅ ((dualNat R).obj (op L)).X n :=
  (dualFunctor R R).mapIso (e n).symm.op

private def dualRegrade
    {K : ChainComplex (ModuleCat.{max u w} R) ℤ}
    {L : ChainComplex (ModuleCat.{max u w} R) ℕ}
    (e : ∀ n : ℕ, K.X (n : ℤ) ≅ L.X n)
    (hz : ∀ n : ℤ, n < 0 → IsZero (((intDual R).obj (op K)).X n))
    (hc : ∀ n : ℕ, (e (n+1)).inv ≫ K.d ((n+1 : ℕ) : ℤ) (n : ℤ) ≫ (e n).hom =
      L.d (n+1) n) :
    (intDual R).obj (op K) ≅ integerGrading R ((dualNat R).obj (op L)) :=
  regrade R (dualDegreeIso R e) hz (by
    intro n
    have hh : L.d (n+1) n ≫ (e n).inv =
        (e (n+1)).inv ≫ K.d ((n+1 : ℕ) : ℤ) (n : ℤ) := by
      rw [← hc n]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    change K.X (n : ℤ) →ₗ[R] R at a
    change a ((e n).inv (L.d (n+1) n x)) =
      a (K.d ((n+1 : ℕ) : ℤ) (n : ℤ) ((e (n+1)).inv x))
    exact congrArg (fun f : L.X (n+1) ⟶ K.X (n : ℤ) => a (f x)) hh)

private lemma comparison_component
    {K : ChainComplex (ModuleCat.{max u w} R) ℤ}
    {L M : ChainComplex (ModuleCat.{max u w} R) ℕ}
    (e : ∀ n : ℕ, K.X (n : ℤ) ≅ L.X n)
    (hz : ∀ n : ℤ, n < 0 → IsZero (((intDual R).obj (op K)).X n))
    (hc : ∀ n : ℕ, (e (n+1)).inv ≫ K.d ((n+1 : ℕ) : ℤ) (n : ℤ) ≫ (e n).hom =
      L.d (n+1) n)
    (h : HomotopyEquiv M L) (n : ℕ) (a : K.X (n : ℤ) →ₗ[R] R)
    (c : M.X n) :
    (show M.X n →ₗ[R] R from
      (((dualNat R).obj (op M)).extendXIso ComplexShape.embeddingUpNat (upDegree n)).hom
        (((HomotopyEquiv.ofIso (dualRegrade R e hz hc)).trans
          (extendEquiv R (dualHomotopyEquiv R h))).hom.f (n : ℤ) a)) c =
      a ((e n).inv (h.hom.f n c)) := by
  let N : CochainComplex (ModuleCat.{max u w} R) ℕ := (dualNat R).obj (op M)
  let B : CochainComplex (ModuleCat.{max u w} R) ℕ := (dualNat R).obj (op L)
  let φ : B ⟶ N := (dualNat R).map h.hom.op
  let j := dualRegrade R e hz hc
  have hj : j.hom.f (n : ℤ) = (dualDegreeIso R e n).hom ≫
      (B.extendXIso ComplexShape.embeddingUpNat (upDegree n)).inv := rfl
  have hh : j.hom.f (n : ℤ) ≫
      (extendMap φ ComplexShape.embeddingUpNat).f (n : ℤ) ≫
      (N.extendXIso ComplexShape.embeddingUpNat (upDegree n)).hom =
      (dualDegreeIso R e n).hom ≫ φ.f n := by
    rw [hj, extendMap_f φ ComplexShape.embeddingUpNat (upDegree n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f : ((intDual R).obj (op K)).X (n : ℤ) ⟶ N.X n =>
    (show M.X n →ₗ[R] R from f a) c) hh

theorem compareAbsolute : compareAbsolute_type.{u,v,w} := by
  intro R _ X ι _ U
  obtain ⟨⟨h, he⟩, _⟩ := P202.SmallChainEquivalence.absoluteEquivalence R X ι U
  let E := ordinaryNonnegativeIso R R X
  have hz := fun n hn => ((P202.CohomologyPairs.negative R R).1 X n hn).1
  have hc := P202.SingularChains.ordinary_boundary R R X
  let k := (HomotopyEquiv.ofIso (dualRegrade R E hz hc)).trans
      (extendEquiv R (dualHomotopyEquiv R h))
  refine ⟨k, fun n => (k.toHomologyIso n).isIso_hom, ?_⟩
  intro n a s
  refine (comparison_component R E hz hc h n a
    (generator (P := AbsolutePair X) R U n s)).trans ?_
  change (ordinaryComplex R R X).X (n : ℤ) →ₗ[R] R at a
  rw [he]
  change a ((E n).inv (generator (P := AbsolutePair X) R U n s).val) = _
  rw [generator_coe]
  rfl

theorem compareRelative : compareRelative_type.{u,v,w} := by
  intro R _ P ι _ U
  obtain ⟨⟨h, he⟩, _⟩ := P202.SmallChainEquivalence.relativeEquivalence R P.space ι U P.subspace
  let E := ordinaryDegreeIso R R P
  have hz := fun n hn => ((P202.CohomologyPairs.negative R R).2 P n hn).1
  have hc := P202.RelativeSingularChains.ordinary_boundary R R P
  let k := (HomotopyEquiv.ofIso (dualRegrade R E hz hc)).trans
      (extendEquiv R (dualHomotopyEquiv R h))
  refine ⟨k, fun n => (k.toHomologyIso n).isIso_hom, ?_⟩
  intro n a s
  refine (comparison_component R E hz hc h n a (quotientGenerator R U n s)).trans ?_
  change (ordinary R R P).X (n : ℤ) →ₗ[R] R at a
  rw [he]
  have hcomm : cokernel.π (smallSubspaceInclusion R U P.subspace) ≫
      smallRelativeInclusion R U P.subspace =
      smallInclusion R U ≫ projection (chainFunctor R R) P := by
    simp only [smallRelativeInclusion, cokernel.map, cokernel.π_desc, projection,
      nonnegative, relativeComplex]
  have hπ := congrArg (fun f : smallComplex R U ⟶ nonnegative R R P =>
    f.f n (generator R U n s)) hcomm
  change (smallRelativeInclusion R U P.subspace).f n (quotientGenerator R U n s) =
    (projection (chainFunctor R R) P).f n (generator R U n s).val at hπ
  rw [hπ, generator_coe]
  have hq := P202.CohomologyPairs.chainQuotientEquiv_projection R P n (Finsupp.single s.1 1)
  let q := chainQuotientEquiv R R P n
  change q ((projection (chainFunctor R R) P).f n (Finsupp.single s.1 1)) = _ at hq
  change a ((E n).inv ((projection (chainFunctor R R) P).f n (Finsupp.single s.1 1))) =
    a ((E n).inv (q.symm (Submodule.Quotient.mk (Finsupp.single s.1 1))))
  rw [← hq, LinearEquiv.symm_apply_apply]

end Comparison

section Naturality

variable (R : Type u) [CommRing R] {P Q : Pair.{w}}

private lemma ordinaryMap_simplex (f : P ⟶ Q) (n : ℕ) (s : Simplex P.space n) :
    ((ordinaryFunctor R R).map f.map).f (n : ℤ)
      ((ordinaryNonnegativeIso R R P.space n).inv (Finsupp.single s 1)) =
    (ordinaryNonnegativeIso R R Q.space n).inv (Finsupp.single (mapSimplex f.map s) 1) := by
  let e := degreeEmbedding 0
  have hn : e.f n = (n : ℤ) := by change (0 : ℤ) + n = n; omega
  have h := extendMap_f (chainMap R R f.map) e hn
  change (extendMap (chainMap R R f.map) e).f (n : ℤ) _ = _
  rw [h]
  simp only [ModuleCat.comp_apply]
  change (ordinaryNonnegativeIso R R Q.space n).inv
    ((chainMap R R f.map).f n ((ordinaryNonnegativeIso R R P.space n).hom
      ((ordinaryNonnegativeIso R R P.space n).inv (Finsupp.single s 1)))) = _
  rw [Iso.inv_hom_id_apply]
  exact congrArg (fun c => (ordinaryNonnegativeIso R R Q.space n).inv c)
    (P202.SingularChains.chainMap_single R R f.map n s 1)

private lemma relativeValue_pullback (f : P ⟶ Q) (n : ℕ)
    (a : (relativeCochains R R Q).X (n : ℤ)) (s : Simplex P.space n) :
    Geo0702.Cohomology.Spec.relativeSimplexValue P n
      (((relativeCochainFunctor R R).map f.op).f (n : ℤ) a) s =
    Geo0702.Cohomology.Spec.relativeSimplexValue Q n a (mapSimplex f.map s) := by
  unfold Geo0702.Cohomology.Spec.relativeSimplexValue
  rw [P202.CohomologyPairs.quotient_identification R R,
    P202.CohomologyPairs.quotient_identification R R]
  change (ordinary R R Q).X (n : ℤ) →ₗ[R] R at a
  let c := (ordinaryNonnegativeIso R R P.space n).inv (Finsupp.single s 1)
  have h := congrArg (fun g : ordinaryComplex R R P.space ⟶ ordinary R R Q =>
    g.f (n : ℤ) c) (projection_map (ordinaryFunctor R R) f)
  change (relativeMap (ordinaryFunctor R R) f).f (n : ℤ)
      ((projection (ordinaryFunctor R R) P).f (n : ℤ) c) =
    (projection (ordinaryFunctor R R) Q).f (n : ℤ)
      (((ordinaryFunctor R R).map f.map).f (n : ℤ) c) at h
  change a ((relativeMap (ordinaryFunctor R R) f).f (n : ℤ)
      ((projection (ordinaryFunctor R R) P).f (n : ℤ) c)) =
    a ((projection (ordinaryFunctor R R) Q).f (n : ℤ)
      ((ordinaryNonnegativeIso R R Q.space n).inv (Finsupp.single (mapSimplex f.map s) 1)))
  rw [h, ordinaryMap_simplex R f n s]

theorem restrictionPullback : restrictionPullback_type.{u,v,w,z} := by
  intro R _ P Q ι κ _ _ U V f n a b hb s
  exact (hb _).trans (relativeValue_pullback R f.map n a s.1).symm

theorem restrictionCoefficients : restrictionCoefficients_type.{u,v,w} := by
  intro R S _ _ g F P ι _ U n a b hb s
  exact (congrArg g (hb s)).trans (F.relative_value P n a s.1).symm

theorem grading : grading_type.{u,v,w} := by
  intro R _ P ι _ U
  constructor
  · intro n
    exact ⟨(smallRelativeDual R U).extendHomologyIso ComplexShape.embeddingUpNat (upDegree n)⟩
  · intro n hn
    apply ShortComplex.isZero_homology_of_isZero_X₂
    exact (smallRelativeDual R U).isZero_extend_X ComplexShape.embeddingUpNat n (by
      intro k
      change (k : ℤ) ≠ n
      omega)

end Naturality

end Geo0702.SmallCochains
