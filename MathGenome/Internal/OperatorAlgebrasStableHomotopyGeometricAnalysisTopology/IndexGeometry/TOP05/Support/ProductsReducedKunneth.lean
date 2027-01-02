import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsReducedKunneth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsSmashComparison
noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.RelativeCupProduct (HR relativePullback)
open P202Specs.AlexanderWhitney (Diagonal)
open Top03Specs.RelativeHomologyKunneth Top03Specs.RelativeCohomologyKunneth
open scoped TensorProduct
universe u w
namespace IndexGeometry.TOP05.ProductsReducedKunneth
open ReducedSpec SmashSpec ProductSpec ScalarSpec OrdinarySpec
open P202Specs.RelativeSingularChains HomologicalComplex
open Top03.Products.Expected (productPairMap productSubspaces)
open Top03Specs.HomologyCrossProduct (homologyCrossProduct)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable (k : Type u) [Field k] (e : Comparison.{u,w} k)
variable {P Q T : Pair.{w}}

def change (K : Ch.{w}) : (cov k).obj K ≅ Chains.tensorChains K k :=
  Hom.isoOfComponents (fun i =>
    (show (cov k |>.obj K).X i ≃+ (Chains.tensorChains K k).X i from
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }).toIntLinearEquiv.toModuleIso)
    (fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

lemma pushIso {K L : Ch.{w}} (f : K ⟶ L) (h : isoOnGroups f k) (i : ℤ) :
    IsIso (homologyMap (ScalarSpec.push k f) i) := by
  have := h.1
  have sq : (change k K).hom ≫ ScalarSpec.push k f =
      (cov k).map f ≫ (change k L).hom := by
    apply Hom.ext
    funext j
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have eq : ScalarSpec.push k f = (change k K).inv ≫ (cov k).map f ≫ (change k L).hom := by
    rw [← sq, Iso.inv_hom_id_assoc]
  rw [eq, homologyMap_comp, homologyMap_comp]
  infer_instance

lemma transfer {A B C D : Type*} (a : A ≃ C) (b : B ≃ D)
    (f : A → B) (g : C → D) (h : Function.Bijective f)
    (sq : ∀ x, b (f x) = g (a x)) : Function.Bijective g := by
  have : g = b ∘ f ∘ a.symm := by
    funext x
    simp only [Function.comp_apply, sq, Equiv.apply_symm_apply]
  rw [this]
  exact b.bijective.comp (h.comp a.symm.bijective)

include e in
lemma hb (f : P ⟶ Q) (h : isoOnGroups (relativeMap sing f) k) (n : ℕ) :
    Function.Bijective (hMap k f n) := by
  exact transfer ((e.rel P).hom n).toEquiv ((e.rel Q).hom n).toEquiv
    (homologyMap (ScalarSpec.push k (relativeMap sing f)) (n : ℤ)) _
    ((ConcreteCategory.isIso_iff_bijective _).mp (pushIso k _ h n)) ((e.pair f n).2.1)

include e in
lemma cb (f : P ⟶ Q) (h : isoOnGroups (relativeMap sing f) k) (n : ℕ) :
    Function.Bijective (relativePullback k f n) := by
  have := h.2
  exact transfer ((e.rel Q).coh n).toEquiv ((e.rel P).coh n).toEquiv
    (homologyMap (relPull f k) (n : ℤ)) _
    ((ConcreteCategory.isIso_iff_bijective _).mp (by unfold relPull; infer_instance))
    ((e.pair f n).2.2)

lemma hsquare {P' : Pair.{w}} (f : P ⟶ Q) (g : Q ⟶ T) (i : P ⟶ P') (j : P' ⟶ T)
    (sq : f ≫ g = i ≫ j) (n : ℕ) (x : H k P n) :
    hMap k g n (hMap k f n x) = hMap k j n (hMap k i n x) := by
  have h := congrArg (relativeHomologyFunctor k k (n : ℤ)).map sq
  rw [Functor.map_comp, Functor.map_comp] at h
  exact congrArg (fun m => m x) h

lemma csquare {P' : Pair.{w}} (f : P ⟶ Q) (g : Q ⟶ T) (i : P ⟶ P') (j : P' ⟶ T)
    (sq : f ≫ g = i ≫ j) (n : ℕ) (x : HR k T n) :
    relativePullback k f n (relativePullback k g n x) =
      relativePullback k i n (relativePullback k j n x) := by
  have h := congrArg (P202Specs.CohomologyPairs.relativeCohomologyFunctor k k (n : ℤ)).map
    (congrArg Quiver.Hom.op sq)
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
  exact congrArg (fun m => m x) h

def shuffleSum (P Q : Pair.{w}) (n : ℕ) :
    TensorSum k P Q n →ₗ[k] H k (SmashSpec.prod P Q) n :=
  DirectSum.toModule k _ _ fun i =>
    cast (congrArg (fun m => TensorSummand k P Q i.val →ₗ[k] H k (SmashSpec.prod P Q) m)
      i.property) (homologyCrossProduct k P Q i.val.1 i.val.2)

lemma shuffle_lof (P Q : Pair.{w}) (p q : ℕ) (x : TensorSummand k P Q (p,q)) :
    shuffleSum k P Q (p+q) (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q)) x) =
      homologyCrossProduct k P Q p q x := by
  unfold shuffleSum
  rw [DirectSum.toModule_lof]
  rfl

lemma shuffle_nat (hr : ringLaws.{u,w}) {P' Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q')
    (n : ℕ) :
    (hMap k (productPairMap f g).unionMap n).comp (shuffleSum k P Q n) =
      (shuffleSum k P' Q' n).comp (tensorSumMap k f g n) := by
  apply DirectSum.linearMap_ext
  rintro ⟨⟨p,q⟩,h⟩
  change p + q = n at h
  subst n
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, tensorSumMap, DirectSum.lmap_lof]
  erw [shuffle_lof k P Q p q x, shuffle_lof k P' Q' p q]
  exact DFunLike.congr_fun (hr.2.1.homology_natural k f g p q) x

lemma shuffle_open (hh : fieldHomology.{u,w}) (P Q : OpenPair.{w}) (n : ℕ) :
    Function.Bijective (shuffleSum k P.val Q.val n) := by
  obtain ⟨E,hE⟩ := hh k P Q
  suffices (E n).toLinearMap = shuffleSum k P.val Q.val n by
    rw [← this]
    exact (E n).bijective
  apply DirectSum.linearMap_ext
  rintro ⟨⟨p,q⟩,h⟩
  change p + q = n at h
  subst n
  rw [hE]
  exact LinearMap.ext fun x => (shuffle_lof k P.val Q.val p q x).symm

lemma sum_bij {ι : Type} {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
    [∀ i, Module k (M i)] [∀ i, Module k (N i)]
    (f : ∀ i, M i →ₗ[k] N i) (h : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (DirectSum.lmap f) :=
  ⟨(DirectSum.lmap_injective _).mpr fun i => (h i).1,
   (DirectSum.lmap_surjective _).mpr fun i => (h i).2⟩

abbrev opair (X : BasedSpace.{w}) : OpenPair := ⟨thick X, SmashComparison.thick_open X⟩

variable (X Y : BasedSpace.{w}) (a : CW X) (b : CW Y)

include a b in
lemma isos :
    isoOnGroups (relativeMap sing (down X)) k ∧
    isoOnGroups (relativeMap sing (down Y)) k ∧
    isoOnGroups (relativeMap sing (downProd X Y)) k ∧
    isoOnGroups (relativeMap sing (forgetK X Y)) k ∧
    isoOnGroups (relativeMap sing (collapse X Y)) k :=
  (SmashComparison.comparison X Y a b).2.2 k

include a b e in
lemma shuffle_point (hh : fieldHomology.{u,w}) (hr : ringLaws.{u,w}) (n : ℕ) :
    Function.Bijective (shuffleSum k (pt X) (pt Y) n) := by
  obtain ⟨x,y,z,_⟩ := isos k X Y a b
  have bij : Function.Bijective (tensorSumMap k (down X) (down Y) n) :=
    sum_bij k _ fun i => TensorProduct.map_bijective (hb k e _ x _) (hb k e _ y _)
  exact transfer (Equiv.ofBijective _ bij) (Equiv.ofBijective _ (hb k e _ z n))
    _ _ (shuffle_open k hh (opair X) (opair Y) n)
    (fun t => DFunLike.congr_fun (shuffle_nat k hr (down X) (down Y) n) t)

def back (a : CW X) (b : CW Y) (n : ℕ) :=
  (LinearEquiv.ofBijective (hMap k (forgetK X Y) n)
    (hb k e _ (isos k X Y a b).2.2.2.1 n)).symm

def pointCross (a : CW X) (b : CW Y) (n : ℕ) :
    CohomologySum k (pt X) (pt Y) n →ₗ[k] HR k (fat X Y) n :=
  (LinearEquiv.ofBijective (relativePullback k (downProd X Y) n)
    (cb k e _ (isos k X Y a b).2.2.1 n)).symm.toLinearMap.comp
      ((crossSum k (opair X) (opair Y) n).comp (pullbackSum k (down X) (down Y) n))

lemma point_eq (a : CW X) (b : CW Y) (n : ℕ) (z) :
    relativePullback k (downProd X Y) n (pointCross k e X Y a b n z) =
      crossSum k (opair X) (opair Y) n (pullbackSum k (down X) (down Y) n z) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
    (cb k e _ (isos k X Y a b).2.2.1 n)) _

lemma point_bij (a : CW X) (b : CW Y) (hr : ringLaws.{u,w})
    (fin : FiniteFactor k (pt X) (pt Y)) (n : ℕ) :
    Function.Bijective (pointCross k e X Y a b n) := by
  obtain ⟨x,y,z,_⟩ := isos k X Y a b
  have ff : FiniteFactor k (thick X) (thick Y) := by
    rcases fin with h|h
    · left
      intro i
      have := h i
      exact (LinearEquiv.ofBijective _ (hb k e _ x i)).symm.finiteDimensional
    · right
      intro i
      have := h i
      exact (LinearEquiv.ofBijective _ (hb k e _ y i)).symm.finiteDimensional
  have bij : Function.Bijective (pullbackSum k (down X) (down Y) n) :=
    sum_bij k _ fun i => TensorProduct.map_bijective (cb k e _ x _) (cb k e _ y _)
  exact (LinearEquiv.ofBijective _ (cb k e _ z n)).symm.bijective.comp
    (((hr.2.2.1 k).1 (opair X) (opair Y) ff n).comp bij)

def family (hh : fieldHomology.{u,w}) (hr : ringLaws.{u,w}) : Family.{u,w} k where
  hom X Y a b n :=
    ((LinearEquiv.ofBijective _ (shuffle_point k e X Y a b hh hr n)).trans
      (back k e X Y a b n)).trans
        (LinearEquiv.ofBijective _ (hb k e _ (isos k X Y a b).2.2.2.2 n))
  coh X Y a b n :=
    (LinearEquiv.ofBijective _ (cb k e _ (isos k X Y a b).2.2.2.2 n)).symm.toLinearMap.comp
      ((relativePullback k (forgetK X Y) n).comp (pointCross k e X Y a b n))

variable (hh : fieldHomology.{u,w}) (hr : ringLaws.{u,w})

lemma back_eq (a : CW X) (b : CW Y) (n : ℕ) (z) :
    hMap k (forgetK X Y) n (back k e X Y a b n z) = z :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
    (hb k e _ (isos k X Y a b).2.2.2.1 n)) z

lemma coh_eq (a : CW X) (b : CW Y) (n : ℕ) (z) :
    relativePullback k (collapse X Y) n ((family k e hh hr).coh X Y a b n z) =
      relativePullback k (forgetK X Y) n (pointCross k e X Y a b n z) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
    (cb k e _ (isos k X Y a b).2.2.2.2 n)) _

lemma coh_bij (a : CW X) (b : CW Y) (fin : FiniteFactor k (pt X) (pt Y)) (n : ℕ) :
    Function.Bijective ((family k e hh hr).coh X Y a b n) :=
  (LinearEquiv.ofBijective _ (cb k e _ (isos k X Y a b).2.2.2.2 n)).symm.bijective.comp
    ((cb k e _ (isos k X Y a b).2.2.2.1 n).comp (point_bij k e X Y a b hr fin n))

variable {X Y} {X' Y' : BasedSpace.{w}}

lemma pull_square (f : BasedMap X X') (g : BasedMap Y Y') (n : ℕ) :
    (pullbackSum k (thickMap f) (thickMap g) n).comp
      (pullbackSum k (down X') (down Y') n) =
    (pullbackSum k (down X) (down Y) n).comp (pullbackSum k (pointed f) (pointed g) n) := by
  unfold pullbackSum
  rw [← DirectSum.lmap_comp, ← DirectSum.lmap_comp]
  congr 1
  funext i
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  congr 1
  · exact LinearMap.ext (csquare k _ _ _ _ (SmashComparison.natural f g).1 _)
  · exact LinearMap.ext (csquare k _ _ _ _ (SmashComparison.natural g f).1 _)

include hr in
lemma point_nat (f : BasedMap X X') (g : BasedMap Y Y') (a : CW X) (b : CW Y)
    (c : CW X') (d : CW Y') (n : ℕ) (z) :
    relativePullback k (fatMap f g) n (pointCross k e X' Y' c d n z) =
      pointCross k e X Y a b n (pullbackSum k (pointed f) (pointed g) n z) := by
  apply (cb k e _ (isos k X Y a b).2.2.1 n).1
  rw [← csquare k _ _ _ _ (SmashComparison.natural f g).2.1, point_eq, point_eq]
  have eq := (hr.2.2.1 k).2.1 (P := opair X) (Q := opair Y) (P' := opair X')
    (Q' := opair Y') (thickMap f) (thickMap g) n
  exact (DFunLike.congr_fun eq (pullbackSum k (down X') (down Y') n z)).trans
    (congrArg (crossSum k (opair X) (opair Y) n) (DFunLike.congr_fun (pull_square k f g n) z))

theorem natural : NaturalFamily k (family k e hh hr) := by
  intro X Y X' Y' f g a b c d
  obtain ⟨r,s,fr,cr⟩ := (SmashComparison.natural f g).2.2
  refine ⟨r,s,fr,cr,?_⟩
  intro n
  constructor
  · intro z
    change hMap k (pointed s) n (hMap k (collapse X Y) n
      (back k e X Y a b n (shuffleSum k (pt X) (pt Y) n z))) =
      hMap k (collapse X' Y') n (back k e X' Y' c d n (shuffleSum k (pt X') (pt Y') n
        (tensorSumMap k (pointed f) (pointed g) n z)))
    rw [← hsquare k _ _ _ _ cr]
    apply congrArg (hMap k (collapse X' Y') n)
    apply (hb k e _ (isos k X' Y' c d).2.2.2.1 n).1
    rw [hsquare k _ _ _ _ fr, back_eq, back_eq]
    exact DFunLike.congr_fun (shuffle_nat k hr (pointed f) (pointed g) n) z
  · intro z
    apply (cb k e _ (isos k X Y a b).2.2.2.2 n).1
    rw [← csquare k _ _ _ _ cr, coh_eq, coh_eq, csquare k _ _ _ _ fr, point_nat k e hr]

open CategoryTheory.Limits
open P202Specs.RelativeCupProduct (TwoSubspaces sumInclusion sumProjection sumQuotient sumToUnion)
open P202.RelativeCupProduct (sumChainMap sumProjection_map sumChainMap_union)

lemma splitAxes (D : TwoSubspaces.{w}) (l : D.space ⟶ D.leftPair.sub)
    (r : D.space ⟶ D.rightPair.sub)
    (hl : D.leftPair.inclusion ≫ l = 𝟙 _) (hr' : D.rightPair.inclusion ≫ r = 𝟙 _)
    (hc : (l ≫ D.leftPair.inclusion) ≫ (r ≫ D.rightPair.inclusion) =
      (r ≫ D.rightPair.inclusion) ≫ (l ≫ D.leftPair.inclusion)) :
    ∃ s : sumQuotient ℤ D ⟶ sing.obj D.space, s ≫ sumProjection ℤ D = 𝟙 _ := by
  let L := sing.map (l ≫ D.leftPair.inclusion)
  let R := sing.map (r ≫ D.rightPair.inclusion)
  have hL : sing.map D.leftPair.inclusion ≫ L = sing.map D.leftPair.inclusion := by
    unfold L
    rw [← Functor.map_comp, ← Category.assoc, hl, Category.id_comp]
  have hR : sing.map D.rightPair.inclusion ≫ R = sing.map D.rightPair.inclusion := by
    unfold R
    rw [← Functor.map_comp, ← Category.assoc, hr', Category.id_comp]
  have comm : L ≫ R = R ≫ L := by
    unfold L R
    rw [← Functor.map_comp, hc, Functor.map_comp]
  let t := (𝟙 _ - L) ≫ (𝟙 _ - R)
  have ht : sumInclusion ℤ D ≫ t = 0 := by
    apply biprod.hom_ext'
    · rw [sumInclusion, biprod.inl_desc_assoc, comp_zero]
      change sing.map D.leftPair.inclusion ≫ ((𝟙 _ - L) ≫ (𝟙 _ - R)) = 0
      rw [← Category.assoc]
      simp only [Preadditive.comp_sub, Category.comp_id, hL, sub_self, zero_comp]
    · rw [sumInclusion, biprod.inr_desc_assoc, comp_zero]
      have rev : t = (𝟙 _ - R) ≫ (𝟙 _ - L) := by
        simp only [t, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
          Category.comp_id, comm]
        abel
      change sing.map D.rightPair.inclusion ≫ t = 0
      rw [rev, ← Category.assoc]
      simp only [Preadditive.comp_sub, Category.comp_id, hR, sub_self, zero_comp]
  refine ⟨cokernel.desc _ _ ht,?_⟩
  apply (cancel_epi (sumProjection ℤ D)).mp
  rw [← Category.assoc, Category.comp_id]
  have eq : sumProjection ℤ D ≫ cokernel.desc _ _ ht = t := cokernel.π_desc _ _ _
  rw [eq]
  have hz := cokernel.condition (sumInclusion ℤ D)
  have zl := congrArg (fun m => biprod.inl ≫ m) hz
  have zr := congrArg (fun m => biprod.inr ≫ m) hz
  simp only [sumInclusion, biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero] at zl zr
  have zL : L ≫ sumProjection ℤ D = 0 := by
    rw [show L = sing.map l ≫ inclusion sing D.leftPair from Functor.map_comp _ _ _,
      Category.assoc, show inclusion sing D.leftPair ≫ sumProjection ℤ D = 0 from zl, comp_zero]
  have zR : R ≫ sumProjection ℤ D = 0 := by
    rw [show R = sing.map r ≫ inclusion sing D.rightPair from Functor.map_comp _ _ _,
      Category.assoc, show inclusion sing D.rightPair ≫ sumProjection ℤ D = 0 from zr, comp_zero]
  unfold t
  rw [Category.assoc]
  simp only [Preadditive.sub_comp, Category.id_comp, zR, sub_zero, zL]

abbrev axes (X Y : BasedSpace.{w}) := productSubspaces (pt X) (pt Y)

lemma splitPoint (X Y : BasedSpace.{w}) :
    ∃ s : sumQuotient ℤ (axes X Y) ⟶ sing.obj (axes X Y).space,
      s ≫ sumProjection ℤ (axes X Y) = 𝟙 _ := by
  let l : (axes X Y).space ⟶ (axes X Y).leftPair.sub :=
    TopCat.ofHom ⟨fun p => ⟨(X.point,p.2),rfl⟩,
      (continuous_const.prodMk continuous_snd).subtype_mk _⟩
  let r : (axes X Y).space ⟶ (axes X Y).rightPair.sub :=
    TopCat.ofHom ⟨fun p => ⟨(p.1,Y.point),rfl⟩,
      (continuous_fst.prodMk continuous_const).subtype_mk _⟩
  refine splitAxes _ l r ?_ ?_ rfl
  · apply TopCat.ext
    intro p
    exact Subtype.ext (Prod.ext (Eq.symm p.property) rfl)
  · apply TopCat.ext
    intro p
    exact Subtype.ext (Prod.ext rfl (Eq.symm p.property))

abbrev dualH (n : ℕ) := contra.{w,u} k ⋙ homologyFunctor _ _ (n : ℤ)
abbrev dm (X Y : BasedSpace.{w}) := productPairMap (down X) (down Y)

lemma sumMono (X Y : BasedSpace.{w}) (a : CW X) (b : CW Y) (n : ℕ) :
    Mono ((dualH k n).map (sumChainMap ℤ (dm X Y)).op) := by
  obtain ⟨r,hr⟩ := SmashComparison.retract X a
  obtain ⟨s,hs⟩ := SmashComparison.retract Y b
  let R : SmashComparison.Ret X := ⟨r,hr⟩
  let S : SmashComparison.Ret Y := ⟨s,hs⟩
  let u := (SmashComparison.pm R.lift S.lift).map
  obtain ⟨v,hv⟩ := splitPoint X Y
  let F := dualH k n
  have eq : F.map (sing.map (u ≫ (dm X Y).map)).op = 𝟙 _ := by
    have h : F.map (sing.map (𝟙 (axes X Y).space)).op =
        F.map (sing.map (u ≫ (dm X Y).map)).op :=
      ((Ordinary.homotopy k).1 (SmashComparison.ph R.small S.small).homotopy n).2
    rw [← h, CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  let t := v ≫ sing.map u ≫ sumProjection ℤ (productSubspaces (thick X) (thick Y))
  have sec : F.map (sumChainMap ℤ (dm X Y)).op ≫ F.map t.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp]
    unfold t
    rw [Category.assoc, Category.assoc, sumProjection_map, ← Category.assoc (sing.map u),
      ← Functor.map_comp, op_comp, op_comp, Functor.map_comp, Functor.map_comp, eq,
      Category.comp_id, ← Functor.map_comp, ← op_comp, hv, op_id, CategoryTheory.Functor.map_id]
  exact mono_of_mono_fac sec

lemma pointedIso (ho : openComparison.{u,w}) (X Y : BasedSpace.{w})
    (a : CW X) (b : CW Y) (n : ℕ) : IsIso (toSum (axes X Y) k n) := by
  let F := dualH k n
  let D := productSubspaces (thick X) (thick Y)
  have opn : D.IsOpen := ⟨(SmashComparison.thick_open X).preimage continuous_fst,
    (SmashComparison.thick_open Y).preimage continuous_snd⟩
  have hu := (ho D opn k).2
  have hd := (isos k X Y a b).2.2.1.2
  have h₁ : IsIso (F.map (sumToUnion ℤ D).op) := by
    change IsIso (homologyMap ((contra k).map (sumToUnion ℤ D).op) (n : ℤ))
    infer_instance
  have h₂ : IsIso (F.map (relativeMap sing (downProd X Y)).op) := by
    change IsIso (homologyMap ((contra k).map (relativeMap sing (downProd X Y)).op) (n : ℤ))
    infer_instance
  have sq : F.map (sumToUnion ℤ (axes X Y)).op ≫ F.map (sumChainMap ℤ (dm X Y)).op =
      F.map (relativeMap sing (downProd X Y)).op ≫ F.map (sumToUnion ℤ D).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      sumChainMap_union]
    rfl
  have hm := sumMono k X Y a b n
  have he := epi_of_epi_fac sq
  have hi : IsIso (F.map (sumChainMap ℤ (dm X Y)).op) := isIso_of_mono_of_epi _
  exact IsIso.of_isIso_fac_right sq

lemma scalarPull (f : P ⟶ Q) (n : ℕ) (x) :
    relativePullback k f n ((e.rel Q).coh n x) =
      (e.rel P).coh n (hPull f k n x) :=
  ((e.pair f n).2.2 x).symm

lemma cross_lof (P Q : OpenPair.{w}) (p q : ℕ) (x : CohomologySummand k P.val Q.val (p,q)) :
    crossSum k P Q (p+q) (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q)) x) =
      Top03Specs.CohomologyCrossProduct.product k P.val Q.val P.property Q.property p q x := by
  unfold crossSum
  rw [DirectSum.toModule_lof]
  rfl

lemma pointedCross (hc : Crosses k e) (cc : crossClasses.{u,u,w,u})
    (cn : crossClassNatural.{u,u,w,u}) (a : CW X) (b : CW Y) (p q : ℕ)
    (μ : CrossOp (pt X) (pt Y) k k k p q)
    (hm : RepresentsCross (pt X) (pt Y) (times k) p q μ) (x y) :
    pointCross k e X Y a b (p+q)
      (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q))
        ((e.rel (pt X)).coh p x ⊗ₜ[k] (e.rel (pt Y)).coh q y)) =
      (e.rel (fat X Y)).coh ((p+q : ℕ) : ℤ) (μ x y) := by
  have hx := SmashComparison.thick_open X
  have hy := SmashComparison.thick_open Y
  obtain ⟨ν,hn,_⟩ := cc (thick X) (thick Y) k k k (times k) p q (.inl ⟨hx,hy⟩)
  have nat := cn (down X) (down Y) k k k (times k) p q ν μ (.inl ⟨hx,hy⟩) hn hm x y
  apply (cb k e _ (isos k X Y a b).2.2.1 (p+q)).1
  rw [point_eq, scalarPull, show hPull (downProd X Y) k (p+q) (μ x y) = _ from nat]
  unfold pullbackSum
  rw [DirectSum.lmap_lof]
  erw [cross_lof k (opair X) (opair Y) p q, TensorProduct.map_tmul,
    scalarPull k e (down X) p, scalarPull k e (down Y) q]
  exact (hc _ _ hx hy p q ν hn (hPull (down X) k p x) (hPull (down Y) k q y)).1.symm

lemma laws (hs : Shuffles k e) (hc : Crosses k e) (ho : openComparison.{u,w})
    (sc : shuffleClasses.{u,u,w,u}) (cc : crossClasses.{u,u,w,u})
    (cn : crossClassNatural.{u,u,w,u}) : Laws k e (family k e hh hr) := by
  intro X Y a b
  refine ⟨coh_bij k e X Y hh hr a b,?_⟩
  intro p q
  constructor
  · obtain ⟨μ,hm,_⟩ := sc (pt X) (pt Y) k k k (times k) p q
    refine ⟨μ,hm,?_⟩
    intro x y
    let z := shuffleSum k (pt X) (pt Y) (p+q)
      (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q))
        ((e.rel (pt X)).hom p x ⊗ₜ[k] (e.rel (pt Y)).hom q y))
    refine ⟨back k e X Y a b (p+q) z,?_,rfl⟩
    rw [back_eq]
    exact (shuffle_lof k (pt X) (pt Y) p q _).trans ((hs _ _ p q μ hm).1 x y).symm
  · obtain ⟨μ,hm,_⟩ := cc (pt X) (pt Y) k k k (times k) p q
      (.inr (pointedIso k ho X Y a b (p+q)))
    refine ⟨μ,hm,?_⟩
    intro x y
    rw [coh_eq, pointedCross k e hc cc cn a b p q μ hm x y]

theorem reduced : ReducedSpec.reduced.{u,w} := by
  intro hh hr comp ho sc cc cn K _
  obtain ⟨e,_,hc,hs⟩ := ProductsCoefficients.scalarComparison comp K
  exact ⟨e,family K e hh hr,hs,hc,laws K e hh hr hs hc ho sc cc cn,natural K e hh hr⟩

end IndexGeometry.TOP05.ProductsReducedKunneth
