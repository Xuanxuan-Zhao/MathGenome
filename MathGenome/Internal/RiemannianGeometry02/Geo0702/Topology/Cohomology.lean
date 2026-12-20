import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs

namespace Geo0702.Cohomology

universe u v w t

abbrev Absolute := @Spec.Absolute
abbrev Relative := @Spec.Relative
def pullback : Spec.pullback_type.{u,w} := @Spec.pullback
def relativePullback : Spec.relativePullback_type.{u,w} := @Spec.relativePullback
def forgetRelative : Spec.forgetRelative_type.{u,w} := @Spec.forgetRelative
def eval : Spec.eval_type.{u,w} := @Spec.eval
def relativeEval : Spec.relativeEval_type.{u,w} := @Spec.relativeEval
def exterior : Spec.exterior_type.{u,w} := @Spec.exterior
def relativeExterior : Spec.relativeExterior_type.{u,w} := @Spec.relativeExterior
def absoluteCoefficientMap : Spec.absoluteCoefficientMap_type.{u,w} := @Spec.absoluteCoefficientMap
def relativeCoefficientMap : Spec.relativeCoefficientMap_type.{u,w} := @Spec.relativeCoefficientMap

theorem negativeDegrees : Spec.negativeDegrees_type.{u,w} :=
  fun R _ => P202.CohomologyPairs.negative R R

theorem cohomologyRing : Spec.cohomologyRing_type.{u,w} :=
  P202.CupProduct.cohomologyRing

theorem relativeCupProduct : Spec.relativeCupProduct_type.{u,w} :=
  P202.RelativeCupProduct.product

theorem pullbackOnCochains : Spec.pullbackOnCochains_type.{u,v,w} :=
  fun R _ A _ _ => P202.CohomologyPairs.pullback R A

theorem evaluationOnCycles : Spec.evaluationOnCycles_type.{u,v,t} :=
  fun R _ A _ _ => P202.UniversalCoefficients.evaluation_formula R A

theorem fieldDuality : Spec.fieldDuality_type.{u,w} :=
  P202.UniversalCoefficients.field_duality

section Products

open P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
variable (R : Type u) [CommRing R]

/-- The natural graded algebra built from the P202 front/back cup. -/
def ring : P202Specs.CupProduct.NaturalCohomologyRing.{u,w} R :=
  P202.CupProduct.naturalCupRing R P202.EilenbergZilber.equivalence

abbrev cochainCup := @P202Specs.CupProduct.cup

def cup (X : TopCat.{w}) (p q : ℕ) :
    Absolute R X p →ₗ[R] Absolute R X q →ₗ[R] Absolute R X ((p + q : ℕ) : ℤ) :=
  ((ring R).ring X).product p q

def exteriorProduct {X Y : TopCat.{w}} (p q : ℕ) (a : Absolute R X p)
    (b : Absolute R Y q) : Absolute R (productSpace X Y) ((p + q : ℕ) : ℤ) :=
  exterior R (ring R) p q a b

def relativeProduct : NaturalRelativeCupProduct.{u,w} R :=
  P202.RelativeCupProduct.cupProductOfComparison R P202.RelativeCupProduct.comparison

def relativeCup (P : TwoSubspaces.{w}) (h : P.IsOpen) (p q : ℕ)
    (a : Relative R P.leftPair p) (b : Relative R P.rightPair q) :
    Relative R P.unionPair ((p + q : ℕ) : ℤ) :=
  (relativeProduct R).product P h p q (a ⊗ₜ[R] b)

def relativeExteriorProduct {P Q : Pair.{w}} (h : (Spec.productSubspaces P Q).IsOpen)
    (p q : ℕ) (a : Relative R P p) (b : Relative R Q q) :
    Relative R (Spec.productSubspaces P Q).unionPair ((p + q : ℕ) : ℤ) :=
  relativeExterior R (relativeProduct R) h p q a b

end Products

section Coefficients

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S]

private theorem absolute_ext {X : TopCat.{w}} {n : ℕ}
    {a b : (ordinaryCochains R R X).X (n : ℤ)}
    (h : ∀ s, Spec.simplexValue X n a s = Spec.simplexValue X n b s) : a = b := by
  apply (ordinaryCochainsEquiv R R X n).injective
  exact Finsupp.basisSingleOne.ext h

private def absoluteOnSimplices (g : R →+ S) (X : TopCat.{w}) (n : ℕ)
    (a : (ordinaryCochains R R X).X (n : ℤ)) : (ordinaryCochains S S X).X (n : ℤ) :=
  (ordinaryCochainsEquiv S S X n).symm
    (Finsupp.llift S S S _ (fun s => g (Spec.simplexValue X n a s)))

private theorem absoluteOnSimplices_value (g : R →+ S) (X : TopCat.{w}) (n : ℕ)
    (a : (ordinaryCochains R R X).X (n : ℤ)) (s : Simplex X n) :
    Spec.simplexValue X n (absoluteOnSimplices g X n a) s = g (Spec.simplexValue X n a s) := by
  simp [Spec.simplexValue, absoluteOnSimplices]

private def absoluteAt (g : R →+ S) (X : TopCat.{w}) :
    ∀ n : ℤ, (Spec.asAb R (ordinaryCochains R R X)).X n ⟶
      (Spec.asAb S (ordinaryCochains S S X)).X n
  | .ofNat n => AddCommGrpCat.ofHom {
      toFun := absoluteOnSimplices g X n
      map_zero' := by
        apply absolute_ext
        intro s
        rw [absoluteOnSimplices_value]
        change g (Spec.simplexValue X n (0 : (ordinaryCochains R R X).X (n : ℤ)) s) =
          Spec.simplexValue X n (0 : (ordinaryCochains S S X).X (n : ℤ)) s
        unfold Spec.simplexValue
        rw [(ordinaryCochainsEquiv R R X n).map_zero, (ordinaryCochainsEquiv S S X n).map_zero]
        exact g.map_zero
      map_add' := by
        intro a b
        apply absolute_ext
        intro s
        rw [absoluteOnSimplices_value]
        change g (Spec.simplexValue X n (a + b) s) =
          Spec.simplexValue X n (absoluteOnSimplices g X n a + absoluteOnSimplices g X n b) s
        have addValue (T : Type u) [CommRing T] (a b : (ordinaryCochains T T X).X (n : ℤ)) :
            Spec.simplexValue X n (a + b) s =
              Spec.simplexValue X n a s + Spec.simplexValue X n b s := by
          simp [Spec.simplexValue]
        simp only [addValue, map_add, absoluteOnSimplices_value] }
  | .negSucc _ => 0

private theorem d_simplexValue (X : TopCat.{w}) (n : ℕ)
    (a : (ordinaryCochains R R X).X (n : ℤ)) (s : Simplex X (n + 1)) :
    Spec.simplexValue X (n+1) ((ordinaryCochains R R X).d (n : ℤ) ((n+1 : ℕ) : ℤ) a) s =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Spec.simplexValue X n a (face i s) := by
  unfold Spec.simplexValue
  have h := P202.CohomologyPairs.natural_coboundary R R X n (ordinaryCochainsEquiv R R X n a)
    (Finsupp.single s 1)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h, P202.SingularChains.boundary_single]
  simp only [map_sum, map_zsmul]

private def absoluteCochainMap (g : R →+ S) (X : TopCat.{w}) :
    Spec.asAb R (ordinaryCochains R R X) ⟶ Spec.asAb S (ordinaryCochains S S X) where
  f := absoluteAt g X
  comm' i j hij := by
    have h : j = i + 1 := hij.symm
    subst j
    cases i with
    | ofNat n =>
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      apply absolute_ext
      intro s
      change Spec.simplexValue X (n+1)
        ((ordinaryCochains S S X).d (n : ℤ) ((n+1 : ℕ) : ℤ) (absoluteOnSimplices g X n a)) s =
        Spec.simplexValue X (n+1)
          (absoluteOnSimplices g X (n+1) ((ordinaryCochains R R X).d (n : ℤ) ((n+1 : ℕ) : ℤ) a)) s
      simp only [d_simplexValue, absoluteOnSimplices_value, map_sum, map_zsmul]
    | negSucc n =>
      have hz := (P202.CohomologyPairs.negative R R).1 X (Int.negSucc n) (by omega)
      have he : IsZero ((Spec.asAb R (ordinaryCochains R R X)).X (Int.negSucc n)) :=
        Functor.map_isZero (forget₂ _ Ab) hz.1
      exact he.eq_of_src _ _

private theorem pullback_simplexValue {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (a : (ordinaryCochains R R Y).X (n : ℤ)) (s : Simplex X n) :
    Spec.simplexValue X n (((ordinaryCochainFunctor R R).map f.op).f (n : ℤ) a) s =
      Spec.simplexValue Y n a ((TopCat.toSSet.map f).app _ s) := by
  let eX := ordinaryNonnegativeIso R R X n
  let eY := ordinaryNonnegativeIso R R Y n
  have h :
      eX.inv ≫ ((ordinaryFunctor R R).map f).f (n : ℤ) ≫ eY.hom =
        (chainMap R R f).f n := by
    change eX.inv ≫ (HomologicalComplex.extendMap (chainMap R R f) (degreeEmbedding 0)).f
      (n : ℤ) ≫ eY.hom = _
    rw [HomologicalComplex.extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n
      simp)]
    simp [eX, eY, ordinaryNonnegativeIso]
  change (show (ordinaryComplex R R Y).X (n : ℤ) →ₗ[R] R from a)
    (((ordinaryFunctor R R).map f).f (n : ℤ) (eX.inv (Finsupp.single s 1))) =
    (show (ordinaryComplex R R Y).X (n : ℤ) →ₗ[R] R from a)
      (eY.inv (Finsupp.single ((TopCat.toSSet.map f).app _ s) 1))
  congr 1
  apply (ModuleCat.mono_iff_injective eY.hom).mp (inferInstance : Mono eY.hom)
  have eh := congrArg (fun k : (complex R R X).X n ⟶ (complex R R Y).X n =>
    k (Finsupp.single s 1)) h
  rw [Iso.inv_hom_id_apply]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, P202.SingularChains.chainMap_single] at eh
  exact eh

private abbrev abMap {T : Type u} [CommRing T]
    {K L : CochainComplex (ModuleCat.{max u w} T) ℤ} (f : K ⟶ L) :
    Spec.asAb T K ⟶ Spec.asAb T L :=
  ((forget₂ (ModuleCat.{max u w} T) Ab).mapHomologicalComplex _).map f

private theorem absoluteCochainMap_natural (g : R →+ S) {X Y : TopCat.{w}} (f : X ⟶ Y) :
    absoluteCochainMap g Y ≫ abMap ((ordinaryCochainFunctor S S).map f.op) =
      abMap ((ordinaryCochainFunctor R R).map f.op) ≫ absoluteCochainMap g X := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | ofNat n =>
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    apply absolute_ext
    intro s
    change Spec.simplexValue X n (((ordinaryCochainFunctor S S).map f.op).f (n : ℤ)
      (absoluteOnSimplices g Y n a)) s =
      Spec.simplexValue X n (absoluteOnSimplices g X n
        (((ordinaryCochainFunctor R R).map f.op).f (n : ℤ) a)) s
    simp only [pullback_simplexValue, absoluteOnSimplices_value]
  | negSucc n =>
    have hz := ((P202.CohomologyPairs.negative R R).1 Y (Int.negSucc n) (by omega)).1
    exact (Functor.map_isZero (forget₂ _ Ab) hz).eq_of_src _ _

private abbrev pairSequence (T : Type u) [CommRing T] (P : Pair.{w}) (n : ℤ) :=
  ((cochainSequence T T P).map (HomologicalComplex.eval _ _ n)).map (forget₂ _ Ab)

private theorem pairSequence_shortExact (T : Type u) [CommRing T] (P : Pair.{w}) (n : ℤ) :
    (pairSequence T P n).ShortExact :=
  (P202.CohomologyPairs.short_exact T T P n).map_of_exact (forget₂ _ Ab)

private lemma relativeInput_annihilated (g : R →+ S) (P : Pair.{w}) (n : ℤ) :
    (pairSequence R P n).f ≫ (absoluteCochainMap g P.space).f n ≫
      (pairSequence S P n).g = 0 := by
  have h := congrArg (fun f => HomologicalComplex.Hom.f f n)
    (absoluteCochainMap_natural g P.inclusion)
  change (absoluteCochainMap g P.space).f n ≫ (pairSequence S P n).g =
      (pairSequence R P n).g ≫ (absoluteCochainMap g P.sub).f n at h
  rw [h, ← Category.assoc, ShortComplex.zero, zero_comp]

private def relativeAt (g : R →+ S) (P : Pair.{w}) (n : ℤ) :
    (Spec.asAb R (relativeCochains R R P)).X n ⟶ (Spec.asAb S (relativeCochains S S P)).X n := by
  haveI := (pairSequence_shortExact S P n).mono_f
  exact (pairSequence_shortExact S P n).exact.lift
    ((pairSequence R P n).f ≫ (absoluteCochainMap g P.space).f n)
    (by rw [Category.assoc, relativeInput_annihilated])

private theorem relativeAt_fac (g : R →+ S) (P : Pair.{w}) (n : ℤ) :
    relativeAt g P n ≫ (pairSequence S P n).f =
      (pairSequence R P n).f ≫ (absoluteCochainMap g P.space).f n := by
  unfold relativeAt
  simp only [ShortComplex.Exact.lift_f]

private def relativeCochainMap (g : R →+ S) (P : Pair.{w}) :
    Spec.asAb R (relativeCochains R R P) ⟶ Spec.asAb S (relativeCochains S S P) where
  f := relativeAt g P
  comm' i j _ := by
    have := (pairSequence_shortExact S P j).mono_f
    apply (cancel_mono (pairSequence S P j).f).mp
    have hS := (abMap (relativeToAbsolute S S P)).comm i j
    have hR := (abMap (relativeToAbsolute R R P)).comm i j
    change (pairSequence S P i).f ≫ (Spec.asAb S (ordinaryCochains S S P.space)).d i j =
      _ ≫ (pairSequence S P j).f at hS
    change (pairSequence R P i).f ≫ (Spec.asAb R (ordinaryCochains R R P.space)).d i j =
      _ ≫ (pairSequence R P j).f at hR
    rw [Category.assoc, Category.assoc, relativeAt_fac, ← hS,
      ← Category.assoc, relativeAt_fac, Category.assoc,
      (absoluteCochainMap g P.space).comm, ← Category.assoc, hR, Category.assoc]

private theorem relativeCochainMap_value (g : R →+ S) (P : Pair.{w}) (n : ℕ)
    (a : (relativeCochains R R P).X (n : ℤ)) (s : Simplex P.space n) :
    Spec.relativeSimplexValue P n ((relativeCochainMap g P).f (n : ℤ) a) s =
      g (Spec.relativeSimplexValue P n a s) := by
  unfold Spec.relativeSimplexValue
  rw [P202.CohomologyPairs.quotient_identification S S,
    P202.CohomologyPairs.quotient_identification R R]
  have h := congrArg (fun f => f a) (relativeAt_fac g P (n : ℤ))
  change (relativeToAbsolute S S P).f (n : ℤ) ((relativeCochainMap g P).f (n : ℤ) a) =
    absoluteOnSimplices g P.space n ((relativeToAbsolute R R P).f (n : ℤ) a) at h
  rw [h]
  exact absoluteOnSimplices_value g P.space n _ s

/-- The coefficient map on both absolute and relative complexes. -/
def coefficientMaps (g : R →+ S) : Spec.CoefficientMaps.{u,w} g where
  absolute := absoluteCochainMap g
  relative := relativeCochainMap g
  absolute_value := absoluteOnSimplices_value g
  relative_value := relativeCochainMap_value g

theorem coefficientChange : Spec.coefficientChange_type.{u,w} :=
  fun _ _ _ _ g => ⟨coefficientMaps g⟩

def changeCoefficients (g : R →+ S) (X : TopCat.{w}) (n : ℤ) :
    Absolute R X n →+ Absolute S X n :=
  absoluteCoefficientMap g (coefficientMaps g) X n

def relativeChangeCoefficients (g : R →+ S) (P : Pair.{w}) (n : ℤ) :
    Relative R P n →+ Relative S P n :=
  relativeCoefficientMap g (coefficientMaps g) P n

private theorem relativeCochainMap_natural (g : R →+ S) {P Q : Pair.{w}} (f : P ⟶ Q) :
    relativeCochainMap g Q ≫ abMap ((relativeCochainFunctor S S).map f.op) =
      abMap ((relativeCochainFunctor R R).map f.op) ≫ relativeCochainMap g P := by
  apply HomologicalComplex.Hom.ext
  funext n
  have := (pairSequence_shortExact S P n).mono_f
  apply (cancel_mono (pairSequence S P n).f).mp
  have mapSquare (T : Type u) [CommRing T] :
      (abMap ((relativeCochainFunctor T T).map f.op)).f n ≫ (pairSequence T P n).f =
        (pairSequence T Q n).f ≫ (abMap ((ordinaryCochainFunctor T T).map f.map.op)).f n := by
    exact congrArg (fun k => (abMap k).f n) (cochainSequenceMap T T f).comm₁₂
  have hn := congrArg (fun k => HomologicalComplex.Hom.f k n)
    (absoluteCochainMap_natural g f.map)
  change (absoluteCochainMap g Q.space).f n ≫
      (abMap ((ordinaryCochainFunctor S S).map f.map.op)).f n =
    (abMap ((ordinaryCochainFunctor R R).map f.map.op)).f n ≫
      (absoluteCochainMap g P.space).f n at hn
  simp only [HomologicalComplex.comp_f, Category.assoc]
  change relativeAt g Q n ≫ (abMap ((relativeCochainFunctor S S).map f.op)).f n ≫
      (pairSequence S P n).f =
    (abMap ((relativeCochainFunctor R R).map f.op)).f n ≫ relativeAt g P n ≫
      (pairSequence S P n).f
  rw [mapSquare S, ← Category.assoc, relativeAt_fac, Category.assoc, hn,
    ← Category.assoc, ← mapSquare R, Category.assoc, relativeAt_fac]

private lemma abHomology_natural {T : Type u} [CommRing T]
    {K L : CochainComplex (ModuleCat.{max u w} T) ℤ} (f : K ⟶ L) (n : ℤ) :
    homologyMap (abMap f) n ≫ (Spec.homologyAbIso T L n).hom =
      (Spec.homologyAbIso T K n).hom ≫ (forget₂ _ Ab).map (homologyMap f n) := by
  let U := forget₂ (ModuleCat.{max u w} T) Ab.{max u w}
  let φ : K.sc n ⟶ L.sc n := (shortComplexFunctor _ _ n).map f
  change ShortComplex.homologyMap (U.mapShortComplex.map φ) ≫ ((L.sc n).mapHomologyIso U).hom = _
  exact ShortComplex.mapHomologyIso_hom_naturality φ U

private theorem inducedCoefficientMap_natural
    {K K' : CochainComplex (ModuleCat.{max u w} R) ℤ}
    {L L' : CochainComplex (ModuleCat.{max u w} S) ℤ}
    (F : Spec.asAb R K ⟶ Spec.asAb S L) (F' : Spec.asAb R K' ⟶ Spec.asAb S L')
    (f : K ⟶ K') (g : L ⟶ L') (h : F ≫ abMap g = abMap f ≫ F') (n : ℤ)
    (a : K.homology n) :
    homologyMap g n (Spec.inducedCoefficientMap F n a) =
      Spec.inducedCoefficientMap F' n (homologyMap f n a) := by
  have lhs := abHomology_natural g n
  have rhs := abHomology_natural f n
  have hinv : (Spec.homologyAbIso R K n).inv ≫ homologyMap (abMap f) n =
      (forget₂ _ Ab).map (homologyMap f n) ≫ (Spec.homologyAbIso R K' n).inv := by
    rw [← cancel_mono (Spec.homologyAbIso R K' n).hom, Category.assoc, rhs,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have comm :
      (Spec.homologyAbIso R K n).inv ≫ homologyMap F n ≫
          (Spec.homologyAbIso S L n).hom ≫ (forget₂ _ Ab).map (homologyMap g n) =
        (forget₂ _ Ab).map (homologyMap f n) ≫
          (Spec.homologyAbIso R K' n).inv ≫ homologyMap F' n ≫ (Spec.homologyAbIso S L' n).hom := by
    rw [← lhs, ← homologyMap_comp_assoc, h, homologyMap_comp_assoc, ← Category.assoc,
      hinv, Category.assoc]
  exact congrArg (fun k => k a) comm

theorem changeCoefficients_pullback (g : R →+ S) {X Y : TopCat.{w}}
    (f : X ⟶ Y) (n : ℤ) (a : Absolute R Y n) :
    pullback S f n (changeCoefficients g Y n a) =
      changeCoefficients g X n (pullback R f n a) :=
  inducedCoefficientMap_natural _ _ _ _ (absoluteCochainMap_natural g f) n a

theorem relativeChangeCoefficients_pullback (g : R →+ S) {P Q : Pair.{w}}
    (f : P ⟶ Q) (n : ℤ) (a : Relative R Q n) :
    relativePullback S f n (relativeChangeCoefficients g Q n a) =
      relativeChangeCoefficients g P n (relativePullback R f n a) :=
  inducedCoefficientMap_natural _ _ _ _ (relativeCochainMap_natural g f) n a

end Coefficients

end Geo0702.Cohomology
