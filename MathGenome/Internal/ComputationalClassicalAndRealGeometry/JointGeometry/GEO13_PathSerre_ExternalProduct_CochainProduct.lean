import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct_CochainProduct
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set

universe u

namespace JointGeometry.PathSerre.ExternalProduct

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs (Cochains pathCochains cochainRestriction)
open JointGeometry.PathSerre.ExternalProductSpecs
open JointGeometry.PathSerre.CochainProductSpecs (exteriorCupCochain ExteriorCochainFormula)
open JointGeometry.PathSerre.FilteredInverseSpecs (RectangularInverse AmbientChains)
open JointGeometry.PathSerre.RectangularStageSpecs (rectangularChains fullStageChains)
open JointGeometry.PathSerre.SkeletalSpecs (skeletalFiltration)
open P202Specs.CohomologyPairs (cochainSequence ordinaryCochainsEquiv dualComplexFunctor dualFunctor)
open P202Specs.SingularChains (simplexEquiv chainMap Chains degreeEmbedding ordinaryNonnegativeIso)
open P202Specs.CupProduct (Cochain pullback delta castCochain)
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier sign mem_carrier_kernel)
open scoped Simplicial

def exteriorCupCochain_conditional : CochainProductSpecs.Expected.exteriorCupCochain_type.{u} :=
  @CochainProductSpecs.exteriorCupCochain.{u}

def ExteriorCochainFormula_conditional : CochainProductSpecs.Expected.ExteriorCochainFormula_type.{u} :=
  @CochainProductSpecs.ExteriorCochainFormula.{u}

/-- The relative class in the layer is determined by the specified cochain
restriction, because relative cochains inject into ordinary cochains. -/
theorem representsOn_unique_conditional {X : TopCat.{u}} {Q : Pair.{u}} {i : Q.space ⟶ X} {k : ℤ}
    {x : (Cochains X).X k} {a b : HCR F₂ Q k}
    (ha : RepresentsOn Q i k x a) (hb : RepresentsOn Q i k x b) : a = b := by
  obtain ⟨za,hza,rfl⟩ := ha
  obtain ⟨zb,hzb,rfl⟩ := hb
  have hS := P202.CohomologyPairs.short_exact F₂ F₂ Q k
  let : Mono ((cochainSequence F₂ F₂ Q).f.f k) := hS.mono_f
  have he := (ModuleCat.mono_iff_injective ((cochainSequence F₂ F₂ Q).f.f k)).mp
    inferInstance (hza.trans hzb.symm)
  have hz := (ModuleCat.mono_iff_injective
    (((relativeCochains F₂).obj (op Q)).iCycles k)).mp inferInstance he
  rw [hz]

/-- A cochain that vanishes on the preceding stage and is closed on the
current stage defines a relative class in that layer. -/
theorem representsOn_exists_conditional {X : TopCat.{u}} (Q : Pair.{u}) (i : Q.space ⟶ X)
    (k : ℤ) (x : (Cochains X).X k)
    (hzero : ((cochains F₂).map (Q.inclusion ≫ i).op).f k x = 0)
    (hclosed : ((cochains F₂).map i.op).f (k+1) ((Cochains X).d k (k+1) x) = 0) :
    ∃! a, RepresentsOn Q i k x a := by
  let S := cochainSequence F₂ F₂ Q
  let ρ := (cochains F₂).map i.op
  let y := ρ.f k x
  have hy : S.g.f k y = 0 := by
    have e : ρ ≫ S.g = (cochains F₂).map (Q.inclusion ≫ i).op := by
      change ρ ≫ (cochains F₂).map Q.inclusion.op = _
      rw [op_comp, Functor.map_comp]
    change ((ρ ≫ S.g).f k) x = 0
    rw [e]
    exact hzero
  have hk := P202.CohomologyPairs.short_exact F₂ F₂ Q k
  have hj := P202.CohomologyPairs.short_exact F₂ F₂ Q (k+1)
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp hk.exact y hy
  let : Mono (S.f.f (k+1)) := hj.mono_f
  have hdy : S.X₂.d k (k+1) y = 0 := by
    exact (ConcreteCategory.congr_hom (ρ.comm k (k+1)) x).trans hclosed
  have hd : S.X₁.d k (k+1) v = 0 := by
    apply (ModuleCat.mono_iff_injective (S.f.f (k+1))).mp inferInstance
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (S.f.comm k (k+1)) v).symm.trans (hv ▸ hdy :
      S.X₂.d k (k+1) (S.f.f k v) = 0)
  let m : ModuleCat.of F₂ (ULift.{u} F₂) ⟶ S.X₁.X k :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton F₂ _ v).comp
      (ULift.moduleEquiv : ULift.{u} F₂ ≃ₗ[F₂] F₂).toLinearMap)
  have hm : m ≫ S.X₁.d k (k+1) = 0 := by
    ext t
    change S.X₁.d k (k+1) (t.down • v) = 0
    simp [hd]
  let ℓ := S.X₁.liftCycles' m (k+1) (by simp) hm
  let z := ℓ (ULift.up (1 : F₂))
  have hz : S.X₁.iCycles k z = v := by
    have e := S.X₁.liftCycles_i m (k+1) (by simp) hm
    exact (ConcreteCategory.congr_hom e (ULift.up (1 : F₂))).trans (one_smul F₂ v)
  have hrep : RepresentsOn Q i k x (S.X₁.homologyπ k z) := by
    refine ⟨z, ?_, rfl⟩
    change S.f.f k (S.X₁.iCycles k z) = y
    rw [hz]
    exact hv
  exact ⟨_, hrep, fun _ h => representsOn_unique_conditional h hrep⟩

private theorem pullback_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (x : Cochain F₂ Z n) :
    pullback F₂ f n (pullback F₂ g n x) = pullback F₂ (f ≫ g) n x := by
  apply LinearMap.ext
  intro c
  change x ((chainMap F₂ F₂ g).f n ((chainMap F₂ F₂ f).f n c)) =
    x ((chainMap F₂ F₂ (f ≫ g)).f n c)
  have h := HomologicalComplex.congr_hom (P202.SingularChains.chainMap_comp F₂ F₂ f g) n
  exact congrArg (fun t : ModuleCat.of F₂ (Chains F₂ X n) ⟶
    ModuleCat.of F₂ (Chains F₂ Z n) => x (t c)) h.symm

private theorem stageToTotal_factor {B : BasedCW.{u}} (i p : ℕ) (h : i ≤ p) :
    stageInclusion (endpoint B) h ≫ stageToTotal (endpoint B) p =
      stageToTotal (endpoint B) i := by
  apply ConcreteCategory.hom_ext
  intro z
  rfl

private theorem pullback_stageToTotal_zero {B : BasedCW.{u}} {n i p : ℕ} (h : i ≤ p)
    (x : Cochain F₂ (pathSpace B) n)
    (hx : pullback F₂ (stageToTotal (endpoint B) p) n x = 0) :
    pullback F₂ (stageToTotal (endpoint B) i) n x = 0 := by
  rw [← stageToTotal_factor i p h, ← pullback_comp, hx, map_zero]

/-- The cup of the two projection pullbacks vanishes on the subcomplex
generated by single-rectangle simplices in the lower sum stage. -/
private theorem exteriorCupCochain_vanishes (B : BasedCW.{u})
    (p s a b : ℕ) (x : Cochain F₂ (pathSpace B) a) (y : Cochain F₂ (pathSpace B) b)
    (hx : pullback F₂ (stageToTotal (endpoint B) p) a x = 0)
    (hy : pullback F₂ (stageToTotal (endpoint B) s) b y = 0)
    (k : ℕ) (hk : k ≤ p+s)
    {c : Chains F₂ (total B) (a+b)} (hc : c ∈ rectangularChains B k (a+b)) :
    exteriorCupCochain B a b x y c = 0 := by
  classical
  change c ∈ Finsupp.supported F₂ F₂ _ at hc
  rw [Finsupp.supported_eq_span_single] at hc
  apply (Submodule.span_le.mpr ?_ : _ ≤ LinearMap.ker (exteriorCupCochain B a b x y)) hc
  rintro _ ⟨z,⟨i,j,hij,hz⟩,rfl⟩
  let U := stage (endpoint B) (i+1)
  let V := stage (endpoint B) (j+1)
  let X := P202Specs.AlexanderWhitney.productSpace U V
  let f : X ⟶ total B := TopCat.ofHom
    ⟨fun w => (w.1.val,w.2.val), (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  let σ := simplexEquiv (total B) (a+b) z
  let τ : C(Convexity.StdSimplex ℝ (Fin (a+b+1)),X) :=
    ⟨fun w => (⟨(σ w).1,(hz (mem_range_self w)).1⟩,⟨(σ w).2,(hz (mem_range_self w)).2⟩),
      (σ.continuous.fst.subtype_mk _).prodMk (σ.continuous.snd.subtype_mk _)⟩
  let r := (simplexEquiv X (a+b)).symm τ
  have hr : (TopCat.toSSet.map f).app (op ⦋a+b⦌) r = z := by
    apply (simplexEquiv (total B) (a+b)).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    apply ContinuousMap.ext
    intro w
    change f ((simplexEquiv X (a+b) r) w) = σ w
    rw [Equiv.apply_symm_apply]
    rfl
  have hc' : ((chainMap F₂ F₂ f).f (a+b)).hom (Finsupp.single r 1) = Finsupp.single z 1 := by
    rw [P202.SingularChains.chainMap_single, hr]
  change exteriorCupCochain B a b x y (Finsupp.single z 1) = 0
  rw [← hc']
  change (pullback F₂ f (a+b) (exteriorCupCochain B a b x y)) (Finsupp.single r 1) = 0
  rw [exteriorCupCochain, P202.CupProduct.cup_natural]
  have h₁ : f ≫ firstProjection (pathSpace B) (pathSpace B) =
      firstProjection U V ≫ stageToTotal (endpoint B) (i+1) := rfl
  have h₂ : f ≫ secondProjection (pathSpace B) (pathSpace B) =
      secondProjection U V ≫ stageToTotal (endpoint B) (j+1) := rfl
  rcases (show i+1 ≤ p ∨ j+1 ≤ s by omega) with hi | hj
  · have hz₁ : pullback F₂ f a
        (pullback F₂ (firstProjection (pathSpace B) (pathSpace B)) a x) = 0 := by
      rw [pullback_comp, h₁, ← pullback_comp, pullback_stageToTotal_zero hi x hx, map_zero]
    rw [hz₁, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · have hz₂ : pullback F₂ f b
        (pullback F₂ (secondProjection (pathSpace B) (pathSpace B)) b y) = 0 := by
      rw [pullback_comp, h₂, ← pullback_comp, pullback_stageToTotal_zero hj y hy, map_zero]
    rw [hz₂, map_zero, LinearMap.zero_apply]


theorem exteriorCupCochain_vanishes_on_rectangularChains_conditional :
    CochainProductSpecs.Expected.exteriorCupCochain_vanishes_on_rectangularChains.{u} := by
  intro B p s a b x y hx hy c hc
  exact exteriorCupCochain_vanishes B p s a b x y hx hy (p+s) le_rfl hc

private abbrev values (X : TopCat.{u}) (a : ℕ) :=
  ordinaryCochainsEquiv F₂ F₂ X a

private def ordinaryMul (B : BasedCW.{u}) (a b : ℤ) :
    (pathCochains B).X a →ₗ[F₂] (pathCochains B).X b →ₗ[F₂] (Cochains (total B)).X (a+b) :=
  match a, b with
  | .ofNat i, .ofNat j =>
    let f := pullback F₂ (firstProjection (pathSpace B) (pathSpace B)) i ∘ₗ
      (values (pathSpace B) i).toLinearMap
    let g := pullback F₂ (secondProjection (pathSpace B) (pathSpace B)) j ∘ₗ
      (values (pathSpace B) j).toLinearMap
    LinearMap.compr₂ₛₗ (((P202Specs.CupProduct.cup F₂ (total B) i j).compl₂ g).comp f)
      (values (total B) (i+j)).symm.toLinearMap
  | .negSucc _, _ => 0
  | .ofNat _, .negSucc _ => 0

private theorem ordinaryMul_values (B : BasedCW.{u}) (a b : ℕ)
    (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ)) :
    values (total B) (a+b) (ordinaryMul B a b x y) =
      exteriorCupCochain B a b (values (pathSpace B) a x) (values (pathSpace B) b y) := by
  change values (total B) (a+b) ((values (total B) (a+b)).symm _) = _
  exact LinearEquiv.apply_symm_apply _ _

private abbrev cochainInverse {B : BasedCW.{u}} (r : AmbientChains B ⟶ AmbientChains B) :
    Cochains (total B) ⟶ Cochains (total B) :=
  (dualComplexFunctor F₂ F₂ (.down ℤ)).map
    (HomologicalComplex.extendMap r (degreeEmbedding 0)).op

private theorem cochainInverse_values {B : BasedCW.{u}}
    (r : AmbientChains B ⟶ AmbientChains B) (a : ℕ) (x : (Cochains (total B)).X (a : ℤ)) :
    values (total B) a ((cochainInverse r).f (a : ℤ) x) =
      (values (total B) a x).comp (r.f a).hom := by
  apply LinearMap.ext
  intro c
  change (P202Specs.SingularChains.ordinaryComplex F₂ F₂ (total B)).X (a : ℤ) →ₗ[F₂] F₂ at x
  change x ((HomologicalComplex.extendMap r (degreeEmbedding 0)).f (a : ℤ)
    ((ordinaryNonnegativeIso F₂ F₂ (total B) a).inv c)) =
      x ((ordinaryNonnegativeIso F₂ F₂ (total B) a).inv (r.f a c))
  let e := ordinaryNonnegativeIso F₂ F₂ (total B) a
  have h : e.inv ≫ (HomologicalComplex.extendMap r (degreeEmbedding 0)).f (a : ℤ) =
      r.f a ≫ e.inv := by
    rw [HomologicalComplex.extendMap_f _ _
      (show (degreeEmbedding 0).f a = (a : ℤ) by simp [degreeEmbedding])]
    change e.inv ≫ e.hom ≫ r.f a ≫ e.inv = _
    simp
  exact congrArg x (ConcreteCategory.congr_hom h c)


private theorem cochainInverse_homology {B : BasedCW.{u}}
    (r : AmbientChains B ⟶ AmbientChains B) (h : Homotopy r (𝟙 (AmbientChains B))) (a : ℤ) :
    HomologicalComplex.homologyMap (cochainInverse r) a = 𝟙 _ := by
  have hh := (((dualFunctor F₂ F₂).mapHomotopy (h.extend (degreeEmbedding 0)).op).homologyMap_eq a)
  exact hh.trans (by
    change HomologicalComplex.homologyMap
      ((dualComplexFunctor F₂ F₂ (.down ℤ)).map
        (HomologicalComplex.extendMap (𝟙 (AmbientChains B)) (degreeEmbedding 0)).op) a = _
    rw [HomologicalComplex.extendMap_id, op_id,
      (dualComplexFunctor F₂ F₂ (.down ℤ)).map_id, HomologicalComplex.homologyMap_id]
    rfl)

private def filteredMul {B : BasedCW.{u}} (r : AmbientChains B ⟶ AmbientChains B) (a b : ℤ) :
    (pathCochains B).X a →ₗ[F₂] (pathCochains B).X b →ₗ[F₂] (Cochains (total B)).X (a+b) :=
  (ordinaryMul B a b).compr₂ₛₗ ((cochainInverse r).f (a+b)).hom

private theorem filteredMul_values {B : BasedCW.{u}}
    (r : AmbientChains B ⟶ AmbientChains B) (a b : ℕ)
    (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ)) :
    values (total B) (a+b) (filteredMul r a b x y) =
      (exteriorCupCochain B a b (values (pathSpace B) a x) (values (pathSpace B) b y)).comp
        (r.f (a+b)).hom := by
  change values (total B) (a+b) ((cochainInverse r).f _ (ordinaryMul B a b x y)) = _
  rw [cochainInverse_values, ordinaryMul_values]

private theorem negative_cochain_eq_zero (X : TopCat.{u}) (n : ℤ) (hn : n < 0)
    (x : (Cochains X).X n) : x = 0 := by
  have hz := (P202.CohomologyPairs.negative F₂ F₂).1 X n hn
  exact (ModuleCat.subsingleton_of_isZero hz.1).elim x 0

private theorem filteredMul_filtered {B : BasedCW.{u}}
    (r : AmbientChains B ⟶ AmbientChains B) (hr : RectangularInverse r)
    (p n s m : ℤ) (x : (pathCochains B).X n) (y : (pathCochains B).X m)
    (hx : x ∈ carrier ((skeletalFiltration (endpoint B)).piece p n))
    (hy : y ∈ carrier ((skeletalFiltration (endpoint B)).piece s m)) :
    filteredMul r n m x y ∈ carrier ((productFiltration B).piece (p+s) (n+m)) := by
  cases n with
  | negSucc n =>
    rw [negative_cochain_eq_zero _ _ (by omega) x]
    simp
  | ofNat a =>
    cases m with
    | negSucc m =>
      rw [negative_cochain_eq_zero _ _ (by omega) y]
      simp
    | ofNat b =>
      have hx₀ := (mem_carrier_kernel ((cochainRestriction (endpoint B) p).f (a : ℤ)) x).mp hx
      have hy₀ := (mem_carrier_kernel ((cochainRestriction (endpoint B) s).f (b : ℤ)) y).mp hy
      have hx' : pullback F₂ (stageToTotal (endpoint B) p.toNat) a
          (values (pathSpace B) a x) = 0 := by
        rw [← P202.CupProduct.ordinaryCochainsEquiv_pullback, ← show
          (cochainRestriction (endpoint B) p).f (a : ℤ) x = _ from rfl, hx₀, map_zero]
      have hy' : pullback F₂ (stageToTotal (endpoint B) s.toNat) b
          (values (pathSpace B) b y) = 0 := by
        rw [← P202.CupProduct.ordinaryCochainsEquiv_pullback, ← show
          (cochainRestriction (endpoint B) s).f (b : ℤ) y = _ from rfl, hy₀, map_zero]
      apply (mem_carrier_kernel ((productRestriction B (p+s)).f ((a+b : ℕ) : ℤ)) _).mpr
      apply (values (productStageSpace B (p+s).toNat) (a+b)).injective
      rw [map_zero]
      change values _ (a+b)
        (((cochains F₂).map (productStageInclusion B (p+s).toNat).op).f
          ((a+b : ℕ) : ℤ) (filteredMul r a b x y)) = _
      rw [P202.CupProduct.ordinaryCochainsEquiv_pullback, filteredMul_values]
      apply LinearMap.ext
      intro c
      let f := chainMap F₂ F₂ (productStageInclusion B (p+s).toNat)
      have hc : f.f (a+b) c ∈ fullStageChains B (p+s).toNat (a+b) := by
        rw [← RectangularStageSpecs.productStageInclusion_range]
        exact ⟨c, rfl⟩
      exact exteriorCupCochain_vanishes B p.toNat s.toNat a b _ _ hx' hy'
        (p+s).toNat (by omega) (hr.1 _ _ _ hc)

private theorem cast_values {X : TopCat.{u}} {a b : ℕ} (h : a = b)
    (x : (Cochains X).X (a : ℤ)) :
    values X b ((eqToHom (congrArg (fun n : ℕ => (Cochains X).X (n : ℤ)) h)) x) =
      castCochain F₂ h (values X a x) := by
  subst b
  rfl

private theorem values_d (X : TopCat.{u}) (n : ℕ) (x : (Cochains X).X (n : ℤ)) :
    values X (n+1) ((Cochains X).d (n : ℤ) ((n : ℤ)+1) x) =
      delta F₂ X n (values X n x) :=
  P202.CupProduct.ordinaryCochainsEquiv_d F₂ X n x

private theorem delta_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (x : Cochain F₂ Y n) :
    delta F₂ X n (pullback F₂ f n x) = pullback F₂ f (n+1) (delta F₂ Y n x) := by
  obtain ⟨v, rfl⟩ := (values Y n).surjective x
  rw [← P202.CupProduct.ordinaryCochainsEquiv_pullback, ← values_d, ← values_d,
    ← P202.CupProduct.ordinaryCochainsEquiv_pullback]
  apply congrArg (values X (n+1))
  exact (ConcreteCategory.congr_hom
    (((cochains F₂).map f.op).comm (n : ℤ) ((n : ℤ)+1)) v)

private theorem ordinaryMul_leibniz (B : BasedCW.{u})
    (n m : ℤ) (x : (pathCochains B).X n) (y : (pathCochains B).X m) :
    (Cochains (total B)).d (n+m) (n+m+1) (ordinaryMul B n m x y) =
      (eqToHom (congrArg (Cochains (total B)).X (by omega : (n+1)+m = n+m+1)))
        (ordinaryMul B (n+1) m ((pathCochains B).d n (n+1) x) y) +
      (eqToHom (congrArg (Cochains (total B)).X (by omega : n+(m+1) = n+m+1)))
        (ordinaryMul B n (m+1) x ((pathCochains B).d m (m+1) y)) := by
  cases n with
  | negSucc n =>
    rw [negative_cochain_eq_zero _ _ (by omega) x]
    simp
  | ofNat a =>
    cases m with
    | negSucc m =>
      rw [negative_cochain_eq_zero _ _ (by omega) y]
      simp
    | ofNat b =>
      let X := Cochains (total B)
      let K := pathCochains B
      let h₁ : (a+1)+b = (a+b)+1 := by omega
      let h₂ : a+(b+1) = (a+b)+1 := by omega
      change X.d ((a+b : ℕ) : ℤ) (((a+b : ℕ) : ℤ)+1) (ordinaryMul B a b x y) =
        (eqToHom (congrArg (fun n : ℕ => X.X (n : ℤ)) h₁))
          (ordinaryMul B (a+1 : ℕ) b (K.d (a : ℤ) ((a : ℤ)+1) x) y) +
        (eqToHom (congrArg (fun n : ℕ => X.X (n : ℤ)) h₂))
          (ordinaryMul B a (b+1 : ℕ) x (K.d (b : ℤ) ((b : ℤ)+1) y))
      apply (values (total B) (a+b+1)).injective
      rw [values_d (total B) (a+b), ordinaryMul_values B a b, map_add,
        cast_values h₁, cast_values h₂,
        ordinaryMul_values B (a+1) b, ordinaryMul_values B a (b+1),
        values_d (pathSpace B) a, values_d (pathSpace B) b]
      unfold exteriorCupCochain
      rw [← delta_pullback, ← delta_pullback]
      have h := P202.CupProduct.cup_leibniz F₂ (total B) a b
        (pullback F₂ (firstProjection (pathSpace B) (pathSpace B)) a (values (pathSpace B) a x))
        (pullback F₂ (secondProjection (pathSpace B) (pathSpace B)) b (values (pathSpace B) b y))
      have hsign : ∀ v : Cochain F₂ (total B) (a+b+1), (-1 : ℤ)^a • v = v := by
        intro v
        rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one,
          ZMod.neg_eq_self_mod_two 1, one_pow, one_smul]
      rw [hsign] at h
      exact h

private theorem cochainMap_reindex {X : TopCat.{u}} (q : Cochains X ⟶ Cochains X)
    {a b : ℤ} (h : a = b) (x : (Cochains X).X a) :
    q.f b ((eqToHom (congrArg (Cochains X).X h)) x) =
      (eqToHom (congrArg (Cochains X).X h)) (q.f a x) := by
  subst b
  simp

private def exteriorPairing {B : BasedCW.{u}}
    (r : AmbientChains B ⟶ AmbientChains B) (hr : RectangularInverse r) :
    ExteriorPairing B where
  mul := filteredMul r
  filtered := filteredMul_filtered r hr
  leibniz n m x y := by
    let q := cochainInverse r
    let X := Cochains (total B)
    let K := pathCochains B
    let h₁ : (n+1)+m = n+m+1 := by omega
    let h₂ : n+(m+1) = n+m+1 := by omega
    change X.d (n+m) (n+m+1) (q.f (n+m) (ordinaryMul B n m x y)) =
      (eqToHom (congrArg X.X h₁))
        (q.f ((n+1)+m) (ordinaryMul B (n+1) m (K.d n (n+1) x) y)) +
      sign (R := F₂) n • (eqToHom (congrArg X.X h₂))
        (q.f (n+(m+1)) (ordinaryMul B n (m+1) x (K.d m (m+1) y)))
    have hsign : sign (R := F₂) n = 1 := by
      unfold sign
      rw [ZMod.neg_eq_self_mod_two 1, one_pow]
    rw [hsign, one_smul]
    have hcomm : X.d (n+m) (n+m+1) (q.f (n+m) (ordinaryMul B n m x y)) =
        q.f (n+m+1) (X.d (n+m) (n+m+1) (ordinaryMul B n m x y)) :=
      ConcreteCategory.congr_hom (q.comm (n+m) (n+m+1)) _
    rw [hcomm, ordinaryMul_leibniz, map_add, cochainMap_reindex q h₁, cochainMap_reindex q h₂]

private theorem exteriorPairing_induces {B : BasedCW.{u}}
    (r : AmbientChains B ⟶ AmbientChains B) (hr : RectangularInverse r) :
    InducesExteriorCup (exteriorPairing r hr) := by
  intro a b x y
  let f := firstProjection (pathSpace B) (pathSpace B)
  let g := secondProjection (pathSpace B) (pathSpace B)
  let x' := HomologicalComplex.cyclesMap ((cochains F₂).map f.op) (a : ℤ) x
  let y' := HomologicalComplex.cyclesMap ((cochains F₂).map g.op) (b : ℤ) y
  obtain ⟨w, hw, hwπ⟩ := P202.CupProduct.hCup_represents F₂ (total B) a b x' y'
  let z := HomologicalComplex.cyclesMap (cochainInverse r) ((a+b : ℕ) : ℤ) w
  refine ⟨z, ?_, ?_⟩
  · apply heq_of_eq
    have hw' : (Cochains (total B)).iCycles ((a+b : ℕ) : ℤ) w =
        ordinaryMul B a b ((pathCochains B).iCycles (a : ℤ) x)
          ((pathCochains B).iCycles (b : ℤ) y) := by
      apply (values (total B) (a+b)).injective
      change P202Specs.CupProduct.cocycleValue F₂ (total B) (a+b) w = _
      rw [hw, ordinaryMul_values, exteriorCupCochain]
      rw [P202.CupProduct.cocycleValue_pullback, P202.CupProduct.cocycleValue_pullback]
      rfl
    have hz := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (cochainInverse r) ((a+b : ℕ) : ℤ)) w
    change (Cochains (total B)).iCycles ((a+b : ℕ) : ℤ) z =
      (cochainInverse r).f ((a+b : ℕ) : ℤ)
        (ordinaryMul B a b ((pathCochains B).iCycles (a : ℤ) x)
          ((pathCochains B).iCycles (b : ℤ) y))
    have hz' : (Cochains (total B)).iCycles ((a+b : ℕ) : ℤ) z =
        (cochainInverse r).f ((a+b : ℕ) : ℤ) ((Cochains (total B)).iCycles ((a+b : ℕ) : ℤ) w) := hz
    rw [hz', hw']
  · obtain ⟨h, _⟩ := hr.2.1
    have hz := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (cochainInverse r) ((a+b : ℕ) : ℤ)) w
    have hz' : (Cochains (total B)).homologyπ ((a+b : ℕ) : ℤ) z =
        HomologicalComplex.homologyMap (cochainInverse r) ((a+b : ℕ) : ℤ)
          ((Cochains (total B)).homologyπ ((a+b : ℕ) : ℤ) w) := hz.symm
    rw [hz', cochainInverse_homology r h, ModuleCat.id_apply, ← hwπ]
    change _ = P202.CupProduct.hCup F₂ (total B) a b
      (P202Specs.CupProduct.hPullback F₂ f a ((pathCochains B).homologyπ (a : ℤ) x))
      (P202Specs.CupProduct.hPullback F₂ g b ((pathCochains B).homologyπ (b : ℤ) y))
    rw [P202.CupProduct.hPullback_homologyπ, P202.CupProduct.hPullback_homologyπ]

theorem exists_exteriorPairing_conditional : CochainProductSpecs.Expected.exists_exteriorPairing.{u} := by
  intro B r hr
  refine ⟨exteriorPairing r hr, ?_, exteriorPairing_induces r hr⟩
  intro a b x y
  exact filteredMul_values r a b x y

end JointGeometry.PathSerre.ExternalProduct

universe v8_closure_a4fa2bcdb8b870e7_u0
def _root_.«JointGeometry».«PathSerre».«ExternalProduct».«ExteriorCochainFormula» : _root_.«JointGeometry».«PathSerre».«CochainProductSpecs».«Expected».«ExteriorCochainFormula_type».{v8_closure_a4fa2bcdb8b870e7_u0} :=
  @_root_.«JointGeometry».«PathSerre».«ExternalProduct».«ExteriorCochainFormula_conditional».{v8_closure_a4fa2bcdb8b870e7_u0}
theorem _root_.«JointGeometry».«PathSerre».«ExternalProduct».«exists_exteriorPairing» : _root_.«JointGeometry».«PathSerre».«CochainProductSpecs».«Expected».«exists_exteriorPairing».{v8_closure_a4fa2bcdb8b870e7_u0} :=
  @_root_.«JointGeometry».«PathSerre».«ExternalProduct».«exists_exteriorPairing_conditional».{v8_closure_a4fa2bcdb8b870e7_u0}
noncomputable def _root_.«JointGeometry».«PathSerre».«ExternalProduct».«exteriorCupCochain» : _root_.«JointGeometry».«PathSerre».«CochainProductSpecs».«Expected».«exteriorCupCochain_type».{v8_closure_a4fa2bcdb8b870e7_u0} :=
  @_root_.«JointGeometry».«PathSerre».«ExternalProduct».«exteriorCupCochain_conditional».{v8_closure_a4fa2bcdb8b870e7_u0}
theorem _root_.«JointGeometry».«PathSerre».«ExternalProduct».«exteriorCupCochain_vanishes_on_rectangularChains» : _root_.«JointGeometry».«PathSerre».«CochainProductSpecs».«Expected».«exteriorCupCochain_vanishes_on_rectangularChains».{v8_closure_a4fa2bcdb8b870e7_u0} :=
  @_root_.«JointGeometry».«PathSerre».«ExternalProduct».«exteriorCupCochain_vanishes_on_rectangularChains_conditional».{v8_closure_a4fa2bcdb8b870e7_u0}
theorem _root_.«JointGeometry».«PathSerre».«ExternalProduct».«representsOn_exists» : _root_.«JointGeometry».«PathSerre».«CochainProductSpecs».«Expected».«representsOn_exists».{v8_closure_a4fa2bcdb8b870e7_u0} :=
  @_root_.«JointGeometry».«PathSerre».«ExternalProduct».«representsOn_exists_conditional».{v8_closure_a4fa2bcdb8b870e7_u0}
theorem _root_.«JointGeometry».«PathSerre».«ExternalProduct».«representsOn_unique» : _root_.«JointGeometry».«PathSerre».«CochainProductSpecs».«Expected».«representsOn_unique».{v8_closure_a4fa2bcdb8b870e7_u0} :=
  @_root_.«JointGeometry».«PathSerre».«ExternalProduct».«representsOn_unique_conditional».{v8_closure_a4fa2bcdb8b870e7_u0}
