import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeExternalProducts
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct

open P202Specs.SingularChains (degreeEmbedding ordinaryFunctor chainFunctor)
open P202Specs.RelativeSingularChains (Pair ordinary nonnegative projection inclusion)
open P202Specs.CohomologyPairs (relativeCochains)
open P202Specs.AlexanderWhitney (Diagonal)
open P202.ThomClass (Chain totalTensorComplex)
open P202.Homology.CoefficientExtension (ordinaryRelativeExtensionIso
  ordinaryRelativeExtensionIso_projection)
open Top03Specs.QuotientEZ (Comparison relativeTensor)
open Top03Specs.TensorQuotient (relativeTotal)
open Top03Specs.RelativeEZ (dualMap toUnion)
open Top03Specs.HomologyCrossProduct (unionPair homologyIso tensorEntry shuffleNonnegative)
open Top03Specs.CohomologyCrossProduct (product degreeIso
  relativeTensorCochain tensorDual lowerCochain)
open Top03Specs.RelativeExternalProducts (Pairing kronecker relativeExternalProducts_type)
open P202Specs.UniversalCoefficients (dualChain evaluation)

namespace Top03.Products

universe u v

open private cycleTensor cycleTensor_i class_surjective from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct

private theorem cyclesMap_apply_iCycles {ι : Type*} {c : ComplexShape ι}
    {R : Type u} [CommRing R] {K L : HomologicalComplex (ModuleCat.{v} R) c}
    (f : K ⟶ L) (n : ι) (z : K.cycles n) :
    L.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) :=
  congrArg (fun g : K.cycles n ⟶ L.X n => g z) (cyclesMap_i f n)

private theorem homologyMap_apply_homologyπ {ι : Type*} {c : ComplexShape ι}
    {R : Type u} [CommRing R] {K L : HomologicalComplex (ModuleCat.{v} R) c}
    (f : K ⟶ L) (n : ι) (z : K.cycles n) :
    homologyMap f n (K.homologyπ n z) = L.homologyπ n (cyclesMap f n z) :=
  congrArg (fun g : K.cycles n ⟶ L.homology n => g z) (homologyπ_naturality f n)

variable (R : Type u) [CommRing R]

/-- The identifications used by the two upstream representative formulas
are inverse by the cokernel projection laws. -/
private theorem relativeExtension_inv (P : Pair.{v}) :
    (ordinaryRelativeExtensionIso R R P).inv =
      (P202.CohomologyExcisionMV.relativeExtensionIso R P).hom := by
  let e := ordinaryRelativeExtensionIso R R P
  let f := P202.CohomologyExcisionMV.relativeExtensionIso R P
  let _ := P202.CohomologyExcisionMV.extend_preserves_colimits
    (degreeEmbedding 0) WalkingParallelPair
    (C := ModuleCat.{max u v} R)
  have hf : extendMap (projection (chainFunctor R R) P) (degreeEmbedding 0) ≫ f.hom =
      projection (ordinaryFunctor R R) P :=
    PreservesCokernel.π_iso_hom ((degreeEmbedding 0).extendFunctor _)
      (inclusion (chainFunctor R R) P)
  have he : projection (ordinaryFunctor R R) P ≫ e.hom ≫ f.hom =
      projection (ordinaryFunctor R R) P := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g => g ≫ f.hom)
        (ordinaryRelativeExtensionIso_projection R R P)).trans hf)
  have h : e.hom ≫ f.hom = 𝟙 _ := by
    apply (cancel_epi (projection (ordinaryFunctor R R) P)).mp
    rw [Category.comp_id]
    exact he
  calc
    e.inv = e.inv ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = f.hom := by rw [← h, Iso.inv_hom_id_assoc]

private theorem degreeCast (n : ℕ) : (degreeEmbedding 0).f n = (n : ℤ) := by
  change (0 : ℤ) + n = n
  exact zero_add _

/-- Lift a cycle into the extension in the same nonnegative degree. -/
private abbrev extendCycle (K : Chain.{u,v} R) (n : ℕ) (z : K.cycles n) :=
  (K.extendCyclesIso (degreeEmbedding 0) (degreeCast n)).inv z

private theorem extendCycle_value (K : Chain.{u,v} R) (n : ℕ) (z : K.cycles n) :
    (K.extend (degreeEmbedding 0)).iCycles (n : ℤ) (extendCycle R K n z) =
      (degreeIso R K n).inv (K.iCycles n z) :=
  congrArg (fun f : K.cycles n ⟶ (K.extend (degreeEmbedding 0)).X (n : ℤ) => f z)
    (K.extendCyclesIso_inv_iCycles (degreeEmbedding 0)
      (degreeCast n))

private theorem extendCycle_class (K : Chain.{u,v} R) (n : ℕ) (z : K.cycles n) :
    (K.extendHomologyIso (degreeEmbedding 0) (degreeCast n)).inv
      (K.homologyπ n z) =
    (K.extend (degreeEmbedding 0)).homologyπ (n : ℤ) (extendCycle R K n z) :=
  congrArg (fun f : K.cycles n ⟶ (K.extend (degreeEmbedding 0)).homology (n : ℤ) => f z)
    (K.homologyπ_extendHomologyIso_inv (degreeEmbedding 0)
      (degreeCast n))

private theorem homologyIso_inv_class (P : Pair.{v}) (n : ℕ)
    (z : (nonnegative R R P).cycles n) :
    (homologyIso R P n).inv ((nonnegative R R P).homologyπ n z) =
    homologyMap (ordinaryRelativeExtensionIso R R P).inv (n : ℤ)
      (((nonnegative R R P).extend (degreeEmbedding 0)).homologyπ (n : ℤ)
        (extendCycle R (nonnegative R R P) n z)) := by
  change homologyMap (ordinaryRelativeExtensionIso R R P).inv (n : ℤ)
    (((nonnegative R R P).extendHomologyIso _ _).inv
      ((nonnegative R R P).homologyπ n z)) = _
  rw [extendCycle_class]

/-- The elementary tensor of two cycles, in the nonnegative total complex. -/
private abbrev tensorCycle (K L : Chain.{u,v} R) (p q : ℕ)
    (a : K.cycles p) (b : L.cycles q) :=
  cycleTensor R K L p q (a ⊗ₜ[R] b)

private theorem tensorCycle_value (K L : Chain.{u,v} R) (p q : ℕ)
    (a : K.cycles p) (b : L.cycles q) :
    (totalTensorComplex R K L).iCycles (p+q) (tensorCycle R K L p q a b) =
      tensorEntry R p q (K.iCycles p a) (L.iCycles q b) :=
  cycleTensor_i R p q a b

private abbrev relativeTensorCycle (P Q : Pair.{v}) (p q : ℕ)
    (x : (nonnegative R R P).cycles p) (y : (nonnegative R R Q).cycles q) :=
  extendCycle R (relativeTotal R P Q) (p+q)
    (tensorCycle R (nonnegative R R P) (nonnegative R R Q) p q x y)

/-- The shuffle class from the nonnegative representative formula is the
image under the integer-graded shuffle on the same tensor cycle. -/
private theorem shuffle_class
    (hrep : Top03Specs.HomologyCrossProduct.homologyCrossProduct_represents_type.{u,v})
    (e : Comparison.{u,v} R) (P Q : Pair.{v}) (p q : ℕ)
    (x : (nonnegative R R P).cycles p) (y : (nonnegative R R Q).cycles q) :
    Top03Specs.HomologyCrossProduct.homologyCrossProduct R P Q p q
      ((homologyIso R P p).inv ((nonnegative R R P).homologyπ p x) ⊗ₜ[R]
       (homologyIso R Q q).inv ((nonnegative R R Q).homologyπ q y)) =
    homologyMap (Top03Specs.RelativeEZ.relativeShuffle R e P Q) ((p+q : ℕ) : ℤ)
      ((relativeTensor R P Q).homologyπ ((p+q : ℕ) : ℤ)
        (relativeTensorCycle R P Q p q x y)) := by
  let T := relativeTotal R P Q
  let U := nonnegative R R (unionPair P Q)
  let n := p+q
  let w := tensorCycle R (nonnegative R R P) (nonnegative R R Q) p q x y
  let E := ordinaryRelativeExtensionIso R R (unionPair P Q)
  let f := shuffleNonnegative R e P Q
  let F := (degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} R)
  obtain ⟨z, hz, hprod⟩ := hrep R e P Q p q x y
  have hcoord : cyclesMap (F.map f) (n : ℤ) (extendCycle R T n w) =
      extendCycle R U n z := by
    apply (ModuleCat.mono_iff_injective ((F.obj U).iCycles (n : ℤ))).mp inferInstance
    erw [cyclesMap_apply_iCycles]
    change (extendMap f (degreeEmbedding 0)).f (n : ℤ)
        ((T.extend (degreeEmbedding 0)).iCycles (n : ℤ) (extendCycle R T n w)) =
      (U.extend (degreeEmbedding 0)).iCycles (n : ℤ) (extendCycle R U n z)
    rw [extendCycle_value, extendCycle_value,
      extendMap_f f _ (degreeCast n)]
    change (degreeIso R U n).inv (f.f n
        ((degreeIso R T n).hom ((degreeIso R T n).inv (T.iCycles n w)))) =
      (degreeIso R U n).inv (U.iCycles n z)
    rw [ModuleCat.hom_inv_apply, hz]
    congr 2
    exact tensorCycle_value R _ _ p q x y
  have hchain : F.map f ≫ E.inv = Top03Specs.RelativeEZ.relativeShuffle R e P Q := by
    have hf : F.map f = Top03Specs.RelativeEZ.relativeShuffle R e P Q ≫ E.hom :=
      F.map_preimage _
    erw [hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  erw [hprod, homologyIso_inv_class, ← hcoord, ← homologyMap_apply_homologyπ,
    ← ModuleCat.comp_apply, ← homologyMap_comp, hchain]
  rfl

private theorem shuffle_class_cast
    (hrep : Top03Specs.HomologyCrossProduct.homologyCrossProduct_represents_type.{u,v})
    (e : Comparison.{u,v} R) (P Q : Pair.{v}) (r t n : ℕ) (h : r+t = n)
    (x : (nonnegative R R P).cycles r) (y : (nonnegative R R Q).cycles t) :
    (h ▸ Top03Specs.HomologyCrossProduct.homologyCrossProduct R P Q r t
      ((homologyIso R P r).inv ((nonnegative R R P).homologyπ r x) ⊗ₜ[R]
       (homologyIso R Q t).inv ((nonnegative R R Q).homologyπ t y))) =
    homologyMap (Top03Specs.RelativeEZ.relativeShuffle R e P Q) (n : ℤ)
      ((relativeTensor R P Q).homologyπ (n : ℤ)
        (h ▸ relativeTensorCycle R P Q r t x y)) := by
  subst n
  exact shuffle_class R hrep e P Q r t x y

private theorem relativeTensorCycle_value_cast (P Q : Pair.{v}) (r t n : ℕ) (h : r+t = n)
    (x : (nonnegative R R P).cycles r) (y : (nonnegative R R Q).cycles t) :
    (degreeIso R (relativeTotal R P Q) n).hom
      ((relativeTensor R P Q).iCycles (n : ℤ)
        (h ▸ relativeTensorCycle R P Q r t x y)) =
      (by
        classical
        exact (Pi.single (⟨(r,t), h⟩ : Diagonal n)
          ((nonnegative R R P).iCycles r x ⊗ₜ[R] (nonnegative R R Q).iCycles t y))) := by
  subst n
  rw [extendCycle_value, ModuleCat.hom_inv_apply]
  exact tensorCycle_value R _ _ r t x y

/-- Evaluation of categorical homology classes uses the same representatives
as evaluation in the algebraic quotient. -/
private theorem evaluate_cycles (K : ChainComplex (ModuleCat.{max u v} R) ℤ) (n : ℤ)
    (a : (dualChain R R K).cycles n) (x : K.cycles n) :
    evaluation R R K n ((dualChain R R K).homologyπ n a) (K.homologyπ n x) =
      (show K.X n →ₗ[R] R from (dualChain R R K).iCycles n a) (K.iCycles n x) := by
  let D := dualChain R R K
  let a' := (D.sc n).moduleCatCyclesIso.hom a
  let x' := (K.sc n).moduleCatCyclesIso.hom x
  have ha : a'.val = D.iCycles n a :=
    congrArg (fun f => f a) (D.sc n).moduleCatCyclesIso_hom_i
  have hx : x'.val = K.iCycles n x :=
    congrArg (fun f => f x) (K.sc n).moduleCatCyclesIso_hom_i
  have h := P202.UniversalCoefficientsCohomology.evaluation_formula R R K n a' x'
  erw [P202.UniversalCoefficientsCohomology.cycleClass_eq,
    P202.UniversalCoefficientsCohomology.cycleClass_eq] at h
  change evaluation R R K n
    (D.homologyπ n ((D.sc n).moduleCatCyclesIso.inv ((D.sc n).moduleCatCyclesIso.hom a)))
    (K.homologyπ n ((K.sc n).moduleCatCyclesIso.inv ((K.sc n).moduleCatCyclesIso.hom x))) =
    (show K.X n →ₗ[R] R from a'.val) x'.val at h
  rw [ModuleCat.inv_hom_apply, ModuleCat.inv_hom_apply, ha, hx] at h
  exact h

private theorem evaluate_pullback {K L : ChainComplex (ModuleCat.{max u v} R) ℤ}
    (f : K ⟶ L) (n : ℤ) (a : (dualChain R R L).homology n) (x : K.homology n) :
    evaluation R R K n (homologyMap (dualMap f) n a) x =
      evaluation R R L n a (homologyMap f n x) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural
    R R R f LinearMap.id n a x
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

/-- The Kronecker pairing on a nonnegative cycle is evaluation of the
cochain pulled back to those nonnegative chain coordinates. -/
private theorem evaluate_relative_cycle (P : Pair.{v}) (n : ℕ)
    (a : (relativeCochains R R P).cycles (n : ℤ)) (x : (nonnegative R R P).cycles n) :
    kronecker R P n ((relativeCochains R R P).homologyπ (n : ℤ) a)
      ((homologyIso R P n).inv ((nonnegative R R P).homologyπ n x)) =
    lowerCochain R P n ((relativeCochains R R P).iCycles (n : ℤ) a)
      ((nonnegative R R P).iCycles n x) := by
  rw [homologyIso_inv_class, homologyMap_apply_homologyπ]
  erw [evaluate_cycles, cyclesMap_apply_iCycles, extendCycle_value]
  rw [relativeExtension_inv]
  rfl

set_option maxHeartbeats 800000 in
/-- Precomposing evaluation first with the quotient and then with the
shuffle uses the actual shuffle–Alexander–Whitney homotopy on the tensor total. -/
private theorem evaluate_product_on_shuffle
    (hrep : Top03Specs.CohomologyCrossProduct.represents_type.{u,v})
    (e : Comparison.{u,v} R) (P Q : Pair.{v})
    (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) (p q : ℕ)
    (a : (relativeCochains R R P).cycles (p : ℤ)) (b : (relativeCochains R R Q).cycles (q : ℤ))
    (z : (relativeTensor R P Q).cycles ((p+q : ℕ) : ℤ)) :
    kronecker R (unionPair P Q) (p+q)
      (product R P Q hP hQ p q
        ((relativeCochains R R P).homologyπ (p : ℤ) a ⊗ₜ[R]
         (relativeCochains R R Q).homologyπ (q : ℤ) b))
      (homologyMap (Top03Specs.RelativeEZ.relativeShuffle R e P Q) ((p+q : ℕ) : ℤ)
        ((relativeTensor R P Q).homologyπ ((p+q : ℕ) : ℤ) z)) =
    (show (relativeTensor R P Q).X ((p+q : ℕ) : ℤ) →ₗ[R] R from
      relativeTensorCochain R P Q p q
        ((relativeCochains R R P).iCycles (p : ℤ) a)
        ((relativeCochains R R Q).iCycles (q : ℤ) b))
      ((relativeTensor R P Q).iCycles ((p+q : ℕ) : ℤ) z) := by
  obtain ⟨c, hc, hprod⟩ := hrep R e P Q hP hQ p q a b
  let n : ℤ := ((p+q : ℕ) : ℤ)
  let x := (relativeTensor R P Q).homologyπ n z
  let A := product R P Q hP hQ p q
    ((relativeCochains R R P).homologyπ (p : ℤ) a ⊗ₜ[R]
     (relativeCochains R R Q).homologyπ (q : ℤ) b)
  let s := e.shuffle P Q
  let w := e.aw P Q
  let f := toUnion R P Q
  let ec := (tensorDual R P Q).homologyπ n c
  have hhom : homologyMap w n (homologyMap s n x) = x := by
    rw [← ModuleCat.comp_apply, ← homologyMap_comp, (e.shuffle_aw P Q).homologyMap_eq,
      homologyMap_id]
    rfl
  calc
    evaluation R R _ n A (homologyMap (s ≫ f) n x) =
        evaluation R R _ n A (homologyMap f n (homologyMap s n x)) := by
      rw [homologyMap_comp, ModuleCat.comp_apply]
    _ = evaluation R R _ n (homologyMap (dualMap f) n A) (homologyMap s n x) :=
      (evaluate_pullback R f n A (homologyMap s n x)).symm
    _ = evaluation R R _ n (homologyMap (dualMap w) n ec) (homologyMap s n x) := by
      exact congrArg (fun b => evaluation R R _ n b (homologyMap s n x)) hprod
    _ = evaluation R R _ n ec x := by rw [evaluate_pullback, hhom]
    _ = _ := (evaluate_cycles R (relativeTensor R P Q) n c z).trans
      (congrArg (fun g : (tensorDual R P Q).X n =>
        (show (relativeTensor R P Q).X n →ₗ[R] R from g)
          ((relativeTensor R P Q).iCycles n z)) hc)

private abbrev relativeCycleClass (P : Pair.{v}) (n : ℕ) (x : (nonnegative R R P).cycles n) :=
  (homologyIso R P n).inv ((nonnegative R R P).homologyπ n x)

private theorem relativeCycleClass_surjective (P : Pair.{v}) (n : ℕ) :
    Function.Surjective (relativeCycleClass R P n) :=
  class_surjective R P n

set_option maxHeartbeats 800000 in
private theorem evaluate_product_cycles
    (hH : Top03Specs.HomologyCrossProduct.homologyCrossProduct_represents_type.{u,v})
    (hC : Top03Specs.CohomologyCrossProduct.represents_type.{u,v})
    (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace)
    (p q r t : ℕ) (h : r+t = p+q)
    (a : (relativeCochains R R P).cycles (p : ℤ)) (b : (relativeCochains R R Q).cycles (q : ℤ))
    (x : (nonnegative R R P).cycles r) (y : (nonnegative R R Q).cycles t) :
    kronecker R (unionPair P Q) (p+q)
      (product R P Q hP hQ p q
        ((relativeCochains R R P).homologyπ (p : ℤ) a ⊗ₜ[R]
         (relativeCochains R R Q).homologyπ (q : ℤ) b))
      (h ▸ Top03Specs.HomologyCrossProduct.homologyCrossProduct R P Q r t
        (relativeCycleClass R P r x ⊗ₜ[R] relativeCycleClass R Q t y)) =
    Top03Specs.CohomologyCrossProduct.tensorCochain R (nonnegative R R P) (nonnegative R R Q) p q (p+q) rfl
      (lowerCochain R P p ((relativeCochains R R P).iCycles (p : ℤ) a))
      (lowerCochain R Q q ((relativeCochains R R Q).iCycles (q : ℤ) b))
      (by
        classical
        exact Pi.single (⟨(r,t), h⟩ : Diagonal (p+q))
          ((nonnegative R R P).iCycles r x ⊗ₜ[R] (nonnegative R R Q).iCycles t y)) := by
  obtain ⟨e⟩ := quotientEZ_exists.{u,v} R
  rw [shuffle_class_cast R hH e P Q r t (p+q) h x y,
    evaluate_product_on_shuffle R hC e P Q hP hQ]
  unfold relativeTensorCochain
  rw [LinearMap.comp_apply]
  exact congrArg (Top03Specs.CohomologyCrossProduct.tensorCochain R (nonnegative R R P) (nonnegative R R Q) p q (p+q) rfl
      (lowerCochain R P p ((relativeCochains R R P).iCycles (p : ℤ) a))
      (lowerCochain R Q q ((relativeCochains R R Q).iCycles (q : ℤ) b)))
    (relativeTensorCycle_value_cast R P Q r t (p+q) h x y)

private theorem tensorCochain_single (K L : Chain.{u,v} R) (p q : ℕ)
    (a : K.X p →ₗ[R] R) (b : L.X q →ₗ[R] R) (x : K.X p) (y : L.X q) :
    Top03Specs.CohomologyCrossProduct.tensorCochain R K L p q (p+q) rfl a b (tensorEntry R p q x y) = a x * b y := by
  classical
  unfold Top03Specs.CohomologyCrossProduct.tensorCochain tensorEntry
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, TensorProduct.map_tmul]
  rfl

private theorem tensorCochain_single_offDiagonal (K L : Chain.{u,v} R) (p q r t : ℕ)
    (h : r+t = p+q) (hne : (r,t) ≠ (p,q))
    (a : K.X p →ₗ[R] R) (b : L.X q →ₗ[R] R) (x : K.X r) (y : L.X t) :
    Top03Specs.CohomologyCrossProduct.tensorCochain R K L p q (p+q) rfl a b
      (by classical exact Pi.single (⟨(r,t), h⟩ : Diagonal (p+q)) (x ⊗ₜ[R] y)) = 0 := by
  classical
  have hi : (⟨(p,q), rfl⟩ : Diagonal (p+q)) ≠ ⟨(r,t), h⟩ :=
    fun he => hne (congrArg Subtype.val he.symm)
  unfold Top03Specs.CohomologyCrossProduct.tensorCochain
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hi, map_zero]

set_option maxHeartbeats 800000 in
private theorem relative_pairing
    (hH : Top03Specs.HomologyCrossProduct.homologyCrossProduct_represents_type.{u,v})
    (hC : Top03Specs.CohomologyCrossProduct.represents_type.{u,v}) : Pairing.{u,v} where
  matching R _ P Q hP hQ p q a b x y := by
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((relativeCochains R R P).homologyπ (p : ℤ))).mp inferInstance a
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((relativeCochains R R Q).homologyπ (q : ℤ))).mp inferInstance b
    obtain ⟨x, rfl⟩ := relativeCycleClass_surjective R P p x
    obtain ⟨y, rfl⟩ := relativeCycleClass_surjective R Q q y
    have h := evaluate_product_cycles R hH hC P Q hP hQ p q p q rfl a b x y
    rw [evaluate_relative_cycle, evaluate_relative_cycle]
    exact h.trans (tensorCochain_single R _ _ p q _ _ _ _)
  offDiagonal R _ P Q hP hQ p q r t h hne a b x y := by
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((relativeCochains R R P).homologyπ (p : ℤ))).mp inferInstance a
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((relativeCochains R R Q).homologyπ (q : ℤ))).mp inferInstance b
    obtain ⟨x, rfl⟩ := relativeCycleClass_surjective R P r x
    obtain ⟨y, rfl⟩ := relativeCycleClass_surjective R Q t y
    exact (evaluate_product_cycles R hH hC P Q hP hQ p q r t h a b x y).trans
      (tensorCochain_single_offDiagonal R _ _ p q r t h hne _ _ _ _)

/-- Relative external products and their Kronecker pairing, TOP-03 Theorem 1.2. -/
theorem relativeExternalProducts : relativeExternalProducts_type.{u,v} :=
  ⟨homologyCrossProduct_represents, homologyCrossProduct_natural, homologyCrossProduct_absolute,
    cohomologyCrossProduct_represents, cohomologyCrossProduct_natural, cohomologyCrossProduct_absolute,
    relative_pairing homologyCrossProduct_represents cohomologyCrossProduct_represents⟩

end Top03.Products
