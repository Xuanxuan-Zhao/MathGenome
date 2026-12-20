import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Augmentation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmallCochains
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Mathlib.Algebra.Homology.TotalComplexSymmetry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ ComplexShape
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SmallChainHomology
open P202Specs.CohomologyPairs

namespace Geo0702.Augmentation

open CoverComplex.Spec
open private alternating alternating_face_sum alternating_increasing valueAt valueAt_supported
  horizontal_apply vertical_apply intersection_delete_mono zsign_mul liftLinear
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} [LinearOrder ι]
variable {P : Pair.{w}} {U : OpenCover P.space ι}

private def singleton (i : ι) : Tuple ι 0 :=
  OrderEmbedding.ofStrictMono (fun _ => i) (fun a b h => (h.ne (Subsingleton.elim (α := Fin 1) a b)).elim)

private def containing (s : SmallSimplex P U q) : ι := Classical.choose s.2

omit [LinearOrder ι] in
private lemma containing_supported (s : SmallSimplex P U q) :
    supported (U.sets (containing s)) s.1 := Classical.choose_spec s.2

private lemma support_sorted {p q : ℕ} {b : Fin (p+1) → ι} (hb : Function.Injective b)
    {s : Simplex P.space q} (hs : ∀ j, supported (U.sets (b j)) s) :
    supported (intersection U (sorted b hb)) s := by
  intro x hx
  apply Set.mem_iInter.mpr
  intro j
  obtain ⟨k, hk⟩ := (range_sorted b hb).le (Set.mem_range_self j)
  rw [← hk]
  exact hs k hx

private lemma alt_horizontal {p q : ℕ} (a : C R P U p q) (s : Simplex P.space q)
    (b : Fin (p+2) → ι) (hs : ∀ j, supported (U.sets (b j)) s) :
    alternating (valueAt (horizontal R U p q a) s) b =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val • alternating (valueAt a s) (b ∘ j.succAbove) := by
  rw [alternating_face_sum]
  classical
  by_cases hb : Function.Injective b
  · simp only [alternating, dite_eq_left hb]
    have h := support_sorted (U := U) hb hs
    rw [valueAt_supported _ _ _ h, horizontal_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [zsign_mul, valueAt_supported _ _ _ (h.trans (intersection_delete_mono _ j))]
  · simp [alternating, hb]

omit [LinearOrder ι] in
private lemma cons_face (i : ι) {k : ℕ} (b : Fin (k+1) → ι) (j : Fin (k+1)) :
    Fin.cons i b ∘ j.succ.succAbove = Fin.cons i (b ∘ j.succAbove) := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp [Function.comp_def]
  · simp [Function.comp_def]

private lemma alt_horizontal_cons {p q : ℕ} (a : C R P U p q) (s : Simplex P.space q)
    (i : ι) (b : Fin (p+1) → ι)
    (hi : supported (U.sets i) s) (hb : ∀ j, supported (U.sets (b j)) s) :
    alternating (valueAt (horizontal R U p q a) s) (Fin.cons i b) =
      alternating (valueAt a s) b -
        ∑ j : Fin (p+1), (-1 : ℤ)^j.val •
          alternating (valueAt a s) (Fin.cons i (b ∘ j.succAbove)) := by
  rw [alt_horizontal _ _ _ (Fin.cases (by simpa using hi) (fun j => by simpa using hb j)),
    Fin.sum_univ_succ]
  have hz : Fin.cons i b ∘ (0 : Fin (p+2)).succAbove = b := by
    funext j
    simp
  simp only [hz, cons_face, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_zsmul, Finset.sum_neg_distrib, sub_eq_add_neg]

private def asSmall {p q : ℕ} (t : Tuple ι p) (s : LocalSimplex P (intersection U t) q) :
    SmallSimplex P U q :=
  ⟨s.1, t 0, fun _ hx => Set.mem_iInter.mp (s.2 hx) 0⟩

private def insertVertex {p q : ℕ} (a : C R P U (p+1) q) : C R P U p q :=
  fun t => ⟨fun s => alternating (valueAt a s.1) (Fin.cons (containing (asSmall t s)) t), by
    intro s hs
    classical
    simp only [alternating]
    split
    · rw [show valueAt a s.1 _ = 0 by
            unfold valueAt
            split
            · exact (a _).property _ hs
            · rfl, smul_zero]
    · rfl⟩

private def restrictToVertex {q : ℕ} (a : C R P U 0 q) : Small R P U q :=
  ⟨fun s => a (singleton (containing s)) |>.1
    ⟨s.1, fun _ hx => Set.mem_iInter.mpr fun _ => containing_supported s hx⟩,
    fun _ hs => (a _).property _ hs⟩

theorem exactRows : Spec.exactRows_type.{u,v,w} := by
  intro R _ P ι _ U q
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    funext s
    let t : Tuple ι 0 := singleton (containing s)
    let l : LocalSimplex P (intersection U t) q :=
      ⟨s.1, fun _ hx => Set.mem_iInter.mpr fun _ => containing_supported s hx⟩
    exact congrArg (fun c : C R P U 0 q => (c t).1 l) h
  · intro a
    constructor
    · intro ha
      refine ⟨restrictToVertex a, ?_⟩
      funext t
      apply Subtype.ext
      funext s
      let l := asSmall t s
      let i := containing l
      have hb : ∀ j : Fin 1, Fin.cons i (t ∘ j.succAbove) = singleton i := by
        intro j
        funext k
        rw [show k = 0 from Subsingleton.elim (α := Fin 1) _ _]
        rw [Fin.cons_zero]
        rfl
      have hz : ∀ (b : Fin 2 → ι), alternating (valueAt (0 : C R P U 1 q) s.1) b = 0 := by
        intro b
        unfold alternating
        split
        · unfold valueAt
          split <;> simp
        · rfl
      have hc := alt_horizontal_cons a s.1 i t (containing_supported l)
        (fun j _ hx => Set.mem_iInter.mp (s.2 hx) j)
      rw [ha, hz, alternating_increasing, valueAt_supported _ _ _ s.2] at hc
      simp only [hb, alternating_increasing] at hc
      change (0 : R) = _ - ∑ j : Fin 1, (-1 : ℤ)^j.val • _ at hc
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul] at hc
      rw [valueAt_supported _ _ _ (show supported (intersection U (singleton i)) s.1 from
        fun _ hx => Set.mem_iInter.mpr fun _ => containing_supported l hx)] at hc
      exact (sub_eq_zero.mp hc.symm).symm
    · rintro ⟨b, rfl⟩
      exact congrArg (fun f : Small R P U q →ₗ[R] C R P U 1 q => f b)
        (CoverComplex.smallAugmentationLaws R U q).1
  · intro p a
    constructor
    · intro ha
      refine ⟨insertVertex a, ?_⟩
      funext t
      apply Subtype.ext
      funext s
      let l := asSmall t s
      let i := containing l
      have hc := alt_horizontal_cons a s.1 i t (containing_supported l)
        (fun j _ hx => Set.mem_iInter.mp (s.2 hx) j)
      rw [ha] at hc
      have hz : alternating (valueAt (0 : C R P U (p+2) q) s.1) (Fin.cons i t) = 0 := by
        unfold alternating
        split
        · unfold valueAt
          split <;> simp
        · rfl
      rw [hz, alternating_increasing, valueAt_supported _ _ _ s.2] at hc
      rw [horizontal_apply]
      simp only [zsign_mul]
      refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) (sub_eq_zero.mp hc.symm).symm
      rfl
    · rintro ⟨b, rfl⟩
      exact congrArg (fun f : C R P U p q →ₗ[R] C R P U (p+2) q => f b)
        (CoverComplex.horizontalSquare R U p q)


private def coverGrid (R : Type u) [CommRing R] (U : OpenCover P.space ι) :
    Spec.CoverGrid U R where
  grid := CoverComplex.coverBicomplex R U
  coords _ _ := Iso.refl _
  horizontal_eq p q := by
    simp [CoverComplex.coverBicomplex, CoverComplex.columnMap, CoverComplex.horizontal]
  vertical_eq p q := by
    change 𝟙 _ ≫ _ = (CoverComplex.column R U p).d q (q+1) ≫ 𝟙 _
    simp [CoverComplex.column]

private theorem smallQuasiIso (R : Type u) [CommRing R] (U : OpenCover P.space ι) :
    QuasiIso (CoverComplex.smallToTotal R U) := by
  let a : ∀ q, (CoverComplex.smallComplex R U).X q ⟶
      ((CoverComplex.coverBicomplex R U).X 0).X q :=
    fun q => ModuleCat.ofHom ((smallAugmentation R U q).comp ULift.moduleEquiv.toLinearMap)
  apply TotalComparison.rowAugmentation a _ (fun _ => rfl)
  intro q
  obtain ⟨hinj, hzero, hsucc⟩ := exactRows R U q
  have hd (p : ℕ) : ((CoverComplex.coverBicomplex R U).d p (p+1)).f q =
      ModuleCat.ofHom (horizontal R U p q) := by
    simp [CoverComplex.coverBicomplex, CoverComplex.columnMap, CoverComplex.horizontal]
  refine ⟨hinj.comp ULift.down_injective, ?_, fun p => ?_⟩
  · rw [hd]
    intro y
    exact (hzero y).trans ⟨fun ⟨x,h⟩ => ⟨ULift.up x,h⟩, fun ⟨x,h⟩ => ⟨x.down,h⟩⟩
  · rw [hd, hd]
    exact hsucc p

private abbrev liftModules (R : Type u) [CommRing R] :=
  ModuleCat.uliftFunctor.{v,max u w} R

private def liftedExtendedComponent (K : CochainComplex (ModuleCat.{max u w} R) ℕ) (n : ℤ) :
    (liftModules.{u,v,w} R).obj ((K.extend embeddingUpNat).X n) ≅
      ((((liftModules.{u,v,w} R).mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat).X n := by
  classical
  let F := liftModules.{u,v,w} R
  let L := (F.mapHomologicalComplex (up ℕ)).obj K
  exact if h : ∃ k : ℕ, embeddingUpNat.f k = n then
    F.mapIso (K.extendXIso embeddingUpNat h.choose_spec) ≪≫
      (L.extendXIso embeddingUpNat h.choose_spec).symm
  else
    (F.map_isZero (K.isZero_extend_X embeddingUpNat n (fun k hk => h ⟨k,hk⟩))).iso
      (L.isZero_extend_X embeddingUpNat n (fun k hk => h ⟨k,hk⟩))

private lemma liftedExtendedComponent_nat (K : CochainComplex (ModuleCat.{max u w} R) ℕ)
    (k : ℕ) :
    liftedExtendedComponent.{u,v,w} K (k : ℤ) =
      (liftModules.{u,v,w} R).mapIso (K.extendXIso embeddingUpNat (i := k) rfl) ≪≫
        ((((liftModules.{u,v,w} R).mapHomologicalComplex (up ℕ)).obj K).extendXIso
          embeddingUpNat (i := k) rfl).symm := by
  classical
  have h : ∃ l, embeddingUpNat.f l = (k : ℤ) := ⟨k,rfl⟩
  simp only [liftedExtendedComponent, dite_eq_left h]
  have aux (l : ℕ) (hl : embeddingUpNat.f l = (k : ℤ)) :
      (liftModules.{u,v,w} R).mapIso (K.extendXIso embeddingUpNat hl) ≪≫
        ((((liftModules.{u,v,w} R).mapHomologicalComplex (up ℕ)).obj K).extendXIso
          embeddingUpNat hl).symm =
      (liftModules.{u,v,w} R).mapIso (K.extendXIso embeddingUpNat (i := k) rfl) ≪≫
        ((((liftModules.{u,v,w} R).mapHomologicalComplex (up ℕ)).obj K).extendXIso
          embeddingUpNat (i := k) rfl).symm := by
    obtain rfl : l = k := embeddingUpNat.injective_f hl
    rfl
  exact aux _ h.choose_spec

private def liftedExtendedIso (K : CochainComplex (ModuleCat.{max u w} R) ℕ) :
    (((liftModules.{u,v,w} R).mapHomologicalComplex (up ℤ)).obj (K.extend embeddingUpNat)) ≅
      ((((liftModules.{u,v,w} R).mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat) := by
  let F := liftModules.{u,v,w} R
  let L := (F.mapHomologicalComplex (up ℕ)).obj K
  refine Hom.isoOfComponents (liftedExtendedComponent K) (fun i j hij => ?_)
  by_cases hi : 0 ≤ i
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hj : ((k : ℤ) + 1) = j := hij
    have hj' : j = ((k+1 : ℕ) : ℤ) := by omega
    rw [hj']
    change (liftedExtendedComponent K (k : ℤ)).hom ≫
      (L.extend embeddingUpNat).d (k : ℤ) ((k+1 : ℕ) : ℤ) =
      F.map ((K.extend embeddingUpNat).d (k : ℤ) ((k+1 : ℕ) : ℤ)) ≫
        (liftedExtendedComponent K ((k+1 : ℕ) : ℤ)).hom
    rw [liftedExtendedComponent_nat _ k, liftedExtendedComponent_nat _ (k+1),
        extend_d_eq K embeddingUpNat (i' := (k : ℤ)) (j' := ((k+1 : ℕ) : ℤ)) rfl rfl,
        extend_d_eq L embeddingUpNat (i' := (k : ℤ)) (j' := ((k+1 : ℕ) : ℤ)) rfl rfl]
    have hL : L.d k (k+1) = F.map (K.d k (k+1)) := rfl
    rw [hL]
    change (F.map (K.extendXIso embeddingUpNat (i := k) rfl).hom ≫
      (L.extendXIso embeddingUpNat (i := k) rfl).inv) ≫ _ =
      _ ≫ (F.map (K.extendXIso embeddingUpNat (i := k+1) rfl).hom ≫
        (L.extendXIso embeddingUpNat (i := k+1) rfl).inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]
    exact congrArg
      (fun f => F.map (K.extendXIso embeddingUpNat (i := k) rfl).hom ≫
        F.map (K.d k (k+1)) ≫ f)
      ((F.mapIso (K.extendXIso embeddingUpNat (i := k+1) rfl)).inv_hom_id_assoc
        (L.extendXIso embeddingUpNat (i := k+1) rfl).inv).symm
  · exact (F.map_isZero (K.isZero_extend_X embeddingUpNat i (by
      intro k hk
      change (k : ℤ) = i at hk
      omega))).eq_of_src _ _

private lemma liftedExtendedIso_f (K : CochainComplex (ModuleCat.{max u w} R) ℕ) (n : ℕ) :
    (liftedExtendedIso.{u,v,w} K).hom.f (n : ℤ) =
      (liftModules.{u,v,w} R).map (K.extendXIso embeddingUpNat (i := n) rfl).hom ≫
        ((((liftModules.{u,v,w} R).mapHomologicalComplex (up ℕ)).obj K).extendXIso
          embeddingUpNat (i := n) rfl).inv :=
  congrArg Iso.hom (liftedExtendedComponent_nat K n)

theorem relativeComparison : Spec.relativeComparison_type.{u,v,w} := by
  intro R _ P ι _ U
  let A := CoverComplex.smallComplex R U
  let e : ∀ n, A.X n ≃ₗ[R] Small R P U n := fun _ => ULift.moduleEquiv
  let D := SmallCochains.Spec.smallRelativeDual R U
  let F := liftModules.{u,v,w} R
  obtain ⟨g,hg,hres⟩ := SmallCochains.compareRelative R P ι U
  have (n : ℕ) := SmallCochains.coordinates R P ι U n
  choose coord hcoord using this
  let z : ((F.mapHomologicalComplex (up ℕ)).obj D) ≅ A :=
    Hom.isoOfComponents
      (fun n => (ULift.moduleEquiv.trans ((coord n).trans (e n).symm)).toModuleIso) (by
        intro i j hij
        obtain rfl : j = i+1 := hij.symm
        have hd : A.d i (i+1) = ModuleCat.ofHom (liftLinear (smallD R U i)) :=
          by simp [A, CoverComplex.smallComplex, CoverComplex.smallD]
        rw [hd]
        apply ModuleCat.hom_ext
        ext x : 1
        change ULift.up (smallD R U i (coord i x.down)) =
          ULift.up (coord (i+1) (D.d i (i+1) x.down))
        apply congrArg ULift.up
        apply Subtype.ext
        funext s
        exact (SmallCochains.coboundary R P ι U i x.down _ (hcoord i x.down) s).trans
          (hcoord (i+1) _ s).symm)
  let r := (F.mapHomologicalComplex (up ℤ)).map g.hom ≫ (liftedExtendedIso D).hom ≫
    extendMap z.hom embeddingUpNat
  refine ⟨coverGrid R U, A, e, CoverComplex.smallToTotal R U, r, ?_, ?_, ?_, ?_⟩
  · intro n x
    change ULift.down (A.d n (n+1) x) = _
    simp [A, CoverComplex.smallComplex]
    rfl
  · intro n
    simp only [coverGrid, Iso.refl_inv]
    rfl
  · intro n x s
    have hn : embeddingUpNat.f n = (n : ℤ) := rfl
    have hh : r.f (n : ℤ) ≫ (A.extendXIso embeddingUpNat hn).hom =
      F.map (g.hom.f (n : ℤ) ≫ (D.extendXIso embeddingUpNat hn).hom) ≫ z.hom.f n := by
      change F.map (g.hom.f (n : ℤ)) ≫ (liftedExtendedIso D).hom.f (n : ℤ) ≫
          (extendMap z.hom embeddingUpNat).f (n : ℤ) ≫
          (A.extendXIso embeddingUpNat hn).hom = _
      rw [liftedExtendedIso_f, extendMap_f _ _ hn, F.map_comp]
      dsimp only [F]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    have hv := congrArg (fun f => (e n (f x)).1 s) hh
    exact hv.trans ((hcoord n _ s).trans (hres n x.down s))
  · have : QuasiIso g.hom := ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (hg n)⟩
    have : QuasiIso (CoverComplex.smallToTotal R U) := smallQuasiIso R U
    change QuasiIso (r ≫ extendMap (CoverComplex.smallToTotal R U) embeddingUpNat)
    dsimp only [r]
    infer_instance


section GoodCover

open scoped Simplicial
open Opposite
open private inclusion_face nerveAug_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

private def constSimplex (Y : TopCat.{w}) (y : Y) (q : ℕ) : Simplex Y q :=
  (simplexEquiv Y q).symm (ContinuousMap.const _ y)

private lemma face_constSimplex (Y : TopCat.{w}) (y : Y) (q : ℕ) (j : Fin (q+2)) :
    face j (constSimplex Y y (q+1)) = constSimplex Y y q := by
  apply (simplexEquiv Y q).injective
  rw [P202.SingularChains.simplexEquiv_face]
  simp [constSimplex]

private def faceSum (Y : TopCat.{w}) (q : ℕ) (a : Simplex Y q → R) (s : Simplex Y (q+1)) : R :=
  ∑ j : Fin (q+2), (-1 : R)^j.val * a (face j s)

private lemma faceSum_boundary (Y : TopCat.{w}) (q : ℕ) (a : Simplex Y q → R)
    (s : Simplex Y (q+1)) :
    Finsupp.llift R R R (Simplex Y q) a (boundary R R Y q (Finsupp.single s 1)) =
      faceSum Y q a s := by
  rw [P202.SingularChains.boundary_single, map_sum]
  simp only [faceSum, zsign_mul, map_zsmul, Finsupp.llift_apply, Finsupp.lift_apply,
    Finsupp.sum_single_index, zero_smul, one_smul]

private lemma cocycle_annihilates_boundary (Y : TopCat.{w}) (q : ℕ)
    (a : Simplex Y q → R) (ha : ∀ s, faceSum Y q a s = 0) :
    (Finsupp.llift R R R (Simplex Y q) a).comp (boundary R R Y q) = 0 := by
  apply (Finsupp.llift R R R (Simplex Y (q+1))).symm.injective
  funext s
  change _ = (0 : R)
  exact (faceSum_boundary Y q a s).trans (ha s)

private lemma contractible_constants (Y : TopCat.{w}) [ContractibleSpace Y] :
    ∃ y : Y,
      (∀ a : Simplex Y 0 → R, (∀ s, faceSum Y 0 a s = 0) →
        ∀ s, a s = a (constSimplex Y y 0)) ∧
      (∀ q (a : Simplex Y (q+1) → R), (∀ s, faceSum Y (q+1) a s = 0) →
        ∃ b : Simplex Y q → R, ∀ s, faceSum Y q b s = a s) := by
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic Y
  let c : Y ⟶ Y := TopCat.ofHom (ContinuousMap.const _ y)
  let J := P202.PrismHomotopy.chainPrism R R (show TopCat.Homotopy c (𝟙 Y) from H.symm)
  have hconst (q : ℕ) (s : Simplex Y q) :
      ((chainMap R R c).f q) (Finsupp.single s 1) = Finsupp.single (constSimplex Y y q) 1 := by
    change ((chainMap R R c).f q).hom (Finsupp.single s 1) = _
    rw [P202.SingularChains.chainMap_single]
    congr 1
  refine ⟨y, ?_, ?_⟩
  · intro a ha s
    let A := Finsupp.llift R R R (Simplex Y 0) a
    have h := J.comm 0
    rw [dNext_eq_zero _ _ (by simp),
      prevD_eq _ (show (down ℕ).Rel 1 0 by simp), zero_add] at h
    have he := congrArg (fun f : (complex R R Y).X 0 ⟶ (complex R R Y).X 0 =>
      A (f (Finsupp.single s 1))) h
    have hz := LinearMap.congr_fun (cocycle_annihilates_boundary Y 0 a ha)
      (J.hom 0 1 (Finsupp.single s 1))
    have hid : (chainMap R R (𝟙 Y)).f 0 = 𝟙 _ := by
      rw [P202.SingularChains.chainMap_id]; rfl
    rw [hid, ModuleCat.id_apply] at he
    change A (Finsupp.single s 1) =
      A (boundary R R Y 0 (J.hom 0 1 (Finsupp.single s 1)) +
        (chainMap R R c).f 0 (Finsupp.single s 1)) at he
    rw [map_add, hconst] at he
    change A (boundary R R Y 0 (J.hom 0 1 (Finsupp.single s 1))) = 0 at hz
    rw [hz, zero_add] at he
    simpa only [A, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum_single_index,
      zero_smul, one_smul] using he
  · intro q a ha
    let A := Finsupp.llift R R R (Simplex Y (q+1)) a
    let B := A.comp (J.hom q (q+1)).hom
    let b : Simplex Y q → R := fun s => B (Finsupp.single s 1)
    have hb : Finsupp.llift R R R (Simplex Y q) b = B := by
      exact (Finsupp.llift R R R (Simplex Y q)).apply_symm_apply B
    have hsplit (s : Simplex Y (q+1)) : a s = faceSum Y q b s + a (constSimplex Y y (q+1)) := by
      have h := J.comm (q+1)
      rw [dNext_eq _ (show (down ℕ).Rel (q+1) q by simp),
        prevD_eq _ (show (down ℕ).Rel (q+2) (q+1) by simp)] at h
      have he := congrArg (fun f : (complex R R Y).X (q+1) ⟶ (complex R R Y).X (q+1) =>
        A (f (Finsupp.single s 1))) h
      have hz := LinearMap.congr_fun (cocycle_annihilates_boundary Y (q+1) a ha)
        (J.hom (q+1) (q+2) (Finsupp.single s 1))
      have hf := faceSum_boundary Y q b s
      rw [hb] at hf
      have hid : (chainMap R R (𝟙 Y)).f (q+1) = 𝟙 _ := by
        rw [P202.SingularChains.chainMap_id]; rfl
      simp only [hid, ModuleCat.id_apply, ModuleCat.hom_add, LinearMap.add_apply,
        ModuleCat.comp_apply] at he
      change A (Finsupp.single s 1) =
        A (J.hom q (q+1) (boundary R R Y q (Finsupp.single s 1)) +
          boundary R R Y (q+1) (J.hom (q+1) (q+2) (Finsupp.single s 1)) +
          (chainMap R R c).f (q+1) (Finsupp.single s 1)) at he
      change A (boundary R R Y (q+1) (J.hom (q+1) (q+2) (Finsupp.single s 1))) = 0 at hz
      rw [map_add, map_add, hz, add_zero, hconst] at he
      change _ = B (boundary R R Y q (Finsupp.single s 1)) + _ at he
      have he' : A (Finsupp.single s 1) =
          faceSum Y q b s + A (Finsupp.single (constSimplex Y y (q+1)) 1) :=
        he.trans (congrArg (fun z => z + A (Finsupp.single (constSimplex Y y (q+1)) 1)) hf)
      simpa only [A, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum_single_index,
        zero_smul, one_smul] using he'
    by_cases he : Even (q+2)
    · have ho : ¬ Even (q+3) := by simpa [Nat.even_add_one] using he
      have hz := ha (constSimplex Y y (q+2))
      simp only [faceSum, face_constSimplex, ← Finset.sum_mul, Fin.sum_neg_one_pow, ite_eq_right ho,
        one_mul] at hz
      exact ⟨b, fun s => by simpa [hz] using (hsplit s).symm⟩
    · refine ⟨fun s => b s + a (constSimplex Y y (q+1)), fun s => ?_⟩
      simpa [faceSum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Fin.sum_neg_one_pow, he]
        using (hsplit s).symm

private lemma local_empty_not_supported {X : TopCat.{w}} (s : Simplex X q) :
    ¬ supported (∅ : Set X) s :=
  fun h => h ⟨default, rfl⟩

private def localValues {X : TopCat.{w}} (S : Set X) (q : ℕ) :
    Local R (AbsolutePair X) S q ≃ (Simplex (TopCat.of S) q → R) where
  toFun a s := a.1 (CoverComplex.localSimplexEquiv (AbsolutePair X) S q s)
  invFun a := ⟨fun s => a ((CoverComplex.localSimplexEquiv (AbsolutePair X) S q).symm s),
    fun s hs => (local_empty_not_supported s.1 hs).elim⟩
  left_inv a := by apply Subtype.ext; funext s; simp
  right_inv a := by funext s; simp

private lemma localValues_vertical {X : TopCat.{w}} {U : OpenCover X ι}
    {p q : ℕ} (a : C R (AbsolutePair X) U p q) (t : Tuple ι p)
    (s : Simplex (TopCat.of (intersection (P := AbsolutePair X) U t)) (q+1)) :
    localValues _ (q+1) (vertical (P := AbsolutePair X) R U p q a t) s =
      faceSum _ q (localValues _ q (a t)) s := by
  change (vertical (P := AbsolutePair X) R U p q a t).1 _ = _
  rw [vertical_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z => (-1 : R)^j.val * (a t).1 z)
    (inclusion_face (AbsolutePair X) _ s j).symm

private theorem verticalExact (R : Type u) [CommRing R] {X : TopCat.{w}} {U : OpenCover X ι}
    (hgood : Spec.GoodCover U) (p : ℕ) :
    Function.Injective (nerveAugmentation R U p) ∧
    Function.Exact (nerveAugmentation R U p) (vertical (P := AbsolutePair X) R U p 0) ∧
    ∀ q, Function.Exact (vertical (P := AbsolutePair X) R U p q) (vertical (P := AbsolutePair X) R U p (q+1)) := by
  classical
  have localResult (t : Tuple ι p) (ht : (intersection (P := AbsolutePair X) U t).Nonempty) := by
    letI := hgood p t ht
    exact contractible_constants (R := R) (TopCat.of (intersection (P := AbsolutePair X) U t))
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    funext t
    by_cases ht : (intersection (P := AbsolutePair X) U t).Nonempty
    · let z := constSimplex _ (localResult t ht).choose 0
      exact congrArg (fun f : C R (AbsolutePair X) U p 0 =>
        (f t).1 (CoverComplex.localSimplexEquiv (AbsolutePair X) _ 0 z)) h
    · exact (a.property t ht).trans (b.property t ht).symm
  · intro a
    constructor
    · intro ha
      let c : Nerve R (AbsolutePair X) U p := ⟨fun t =>
        if ht : (intersection (P := AbsolutePair X) U t).Nonempty then
          localValues _ 0 (a t) (constSimplex _ (localResult t ht).choose 0)
        else 0, fun t ht => by simp [ht]⟩
      refine ⟨c, ?_⟩
      funext t
      apply (localValues _ 0).injective
      funext s
      have ht : (intersection (P := AbsolutePair X) U t).Nonempty :=
        ⟨(simplexEquiv _ 0 s default).1, (simplexEquiv _ 0 s default).2⟩
      have hclosed : ∀ z, faceSum _ 0 (localValues _ 0 (a t)) z = 0 := by
        intro z
        rw [← localValues_vertical, ha]
        rfl
      have he := (localResult t ht).choose_spec.1 _ hclosed s
      simpa [localValues, c, nerveAug_apply, ht] using he.symm
    · rintro ⟨b,rfl⟩
      exact congrArg (fun f : Nerve R (AbsolutePair X) U p →ₗ[R] C R (AbsolutePair X) U p 1 => f b)
        (CoverComplex.nerveAugmentationLaws R U p).1
  · intro q a
    constructor
    · intro ha
      have hprimitive (t : Tuple ι p) : ∃ b : Simplex (TopCat.of
          (intersection (P := AbsolutePair X) U t)) q → R,
          ∀ s, faceSum _ q b s = localValues _ (q+1) (a t) s := by
        by_cases ht : (intersection (P := AbsolutePair X) U t).Nonempty
        · apply (localResult t ht).choose_spec.2
          intro s
          rw [← localValues_vertical, ha]
          rfl
        · exact ⟨0, fun s => (ht ⟨(simplexEquiv _ (q+1) s default).1, (simplexEquiv _ (q+1) s default).2⟩).elim⟩
      choose b hb using hprimitive
      refine ⟨fun t => (localValues _ q).symm (b t), ?_⟩
      funext t
      apply (localValues _ (q+1)).injective
      funext s
      rw [localValues_vertical, Equiv.apply_symm_apply, hb]
    · rintro ⟨b,rfl⟩
      exact congrArg (fun f : C R (AbsolutePair X) U p q →ₗ[R] C R (AbsolutePair X) U p (q+2) => f b)
        (CoverComplex.verticalSquare (P := AbsolutePair X) R U p q)


private lemma natSign_eq_intSign (p : ℕ) :
    (-1 : ℤˣ) ^ p = (p : ℤ).negOnePow :=
  (zpow_natCast (-1 : ℤˣ) p).symm

-- Restrict the integer total-complex symmetry to nonnegative bidegrees.
private local instance flipNatSigns : TotalComplexShapeSymmetry (up ℕ) (up ℕ) (up ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := ((p : ℤ) * (q : ℤ)).negOnePow
  σ_ε₁ {p p'} hp q := by
    have h : (up ℤ).Rel (p : ℤ) (p' : ℤ) := by
      change (p : ℤ) + 1 = (p' : ℤ)
      exact_mod_cast hp
    change ((p : ℤ) * (q : ℤ)).negOnePow * 1 =
      (-1 : ℤˣ) ^ q * ((p' : ℤ) * (q : ℤ)).negOnePow
    rw [natSign_eq_intSign]
    exact ComplexShape.σ_ε₁ (up ℤ) (up ℤ) h (q : ℤ)
  σ_ε₂ p {q q'} hq := by
    have h : (up ℤ).Rel (q : ℤ) (q' : ℤ) := by
      change (q : ℤ) + 1 = (q' : ℤ)
      exact_mod_cast hq
    change ((p : ℤ) * (q : ℤ)).negOnePow * (-1 : ℤˣ) ^ p =
      1 * ((p : ℤ) * (q' : ℤ)).negOnePow
    rw [natSign_eq_intSign]
    exact ComplexShape.σ_ε₂ (up ℤ) (up ℤ) (p : ℤ) h

private theorem nerveQuasiIso (R : Type u) [CommRing R] {X : TopCat.{w}}
    (U : OpenCover X ι) (hgood : Spec.GoodCover U) :
    QuasiIso (CoverComplex.nerveToTotal R U) := by
  let K := CoverComplex.coverBicomplex (P := AbsolutePair X) R U
  let A := CoverComplex.nerveComplex (P := AbsolutePair X) R U
  let a : ∀ p, A.X p ⟶ (K.flip.X 0).X p :=
    fun p => ModuleCat.ofHom ((nerveAugmentation R U p).comp ULift.moduleEquiv.toLinearMap)
  rw [← quasiIso_iff_comp_right _ (K.totalFlipIso (up ℕ)).inv]
  apply TotalComparison.rowAugmentation (K := K.flip) a
  · intro p
    change (a p ≫ K.ιTotal (up ℕ) p 0 p rfl) ≫ (K.totalFlipIso (up ℕ)).inv.f p =
      a p ≫ K.flip.ιTotal (up ℕ) 0 p p (Nat.zero_add p)
    rw [Category.assoc, ιTotal_totalFlipIso_f_inv]
    change a p ≫ (((p : ℤ) * 0).negOnePow • _) = _
    simp
  · intro p
    obtain ⟨hi, h0, hq⟩ := verticalExact R hgood p
    have hd (q : ℕ) : ((K.flip.d q (q+1)).f p) =
        ModuleCat.ofHom (vertical (P := AbsolutePair X) R U p q) := by
      change (CoverComplex.column (P := AbsolutePair X) R U p).d q (q+1) = _
      simp [CoverComplex.column, CoverComplex.vertical]
    refine ⟨hi.comp ULift.down_injective, ?_, fun q => ?_⟩
    · rw [hd]
      intro y
      exact (h0 y).trans ⟨fun ⟨x,h⟩ => ⟨ULift.up x,h⟩, fun ⟨x,h⟩ => ⟨x.down,h⟩⟩
    · rw [hd, hd]
      exact hq q

theorem nerveComparison : Spec.nerveComparison_type.{u,v,w} := by
  intro R _ X ι _ U h
  refine ⟨coverGrid (P := AbsolutePair X) R U, CoverComplex.nerveComplex (P := AbsolutePair X) R U,
    fun _ => ULift.moduleEquiv, CoverComplex.nerveToTotal R U, ?_, ?_, ?_⟩
  · intro n x
    change ULift.down ((CoverComplex.nerveComplex (P := AbsolutePair X) R U).d n (n+1) x) = _
    simp [CoverComplex.nerveComplex]
    rfl
  · intro n
    simp only [coverGrid, Iso.refl_inv]
    rfl
  · exact nerveQuasiIso R U h

end GoodCover

end Geo0702.Augmentation
