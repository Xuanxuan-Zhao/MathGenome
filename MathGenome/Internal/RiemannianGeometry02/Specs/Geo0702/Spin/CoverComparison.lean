import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Augmentation

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂ ComplexShape
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SmallChainHomology
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec

namespace Geo0702.CoverComparison.Spec

universe u v w
variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι κ : Type v} [LinearOrder ι] [LinearOrder κ]
variable {P Q : Pair.{w}} {U : OpenCover P.space ι} {V : OpenCover Q.space κ}

abbrev Tot (K : CoverGrid U R) := CoverComplex.Spec.total K.grid

abbrev Extend (K : CC.{u,v,w} R) := K.extend embeddingUpNat

abbrev lift (R : Type u) [CommRing R] := ModuleCat.uliftFunctor.{v,max u w} R

abbrev liftCochain (R : Type u) [CommRing R] := (lift.{u,v,w} R).mapHomologicalComplex (up ℤ)

def summand (K : CoverGrid U R) (p q : ℕ) :
    ModuleCat.of R (C R P U p q) ⟶ (Tot K).X (p+q) :=
  (K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q (p+q) rfl

def extendComponent (K : CC.{u,v,w} R) (n : ℕ) :
    (Extend K).X (n : ℤ) ≅ K.X n :=
  K.extendXIso embeddingUpNat (i := n) rfl

structure Relative (K : CoverGrid U R) where
  comparison : liftedRelative.{u,v,w} R P ⟶ Extend.{u,v,w} (Tot K)
  quasiIso : QuasiIso comparison
  values : ∀ (n : ℕ) (x : (liftedRelative.{u,v,w} R P).X (n : ℤ)),
    ∃ z : C R P U 0 n,
      (∀ t s, (z t).1 s = Geo0702.Cohomology.Spec.relativeSimplexValue P n x.down s.1) ∧
      (extendComponent.{u,v,w} (Tot K) n).hom (comparison.f (n : ℤ) x) =
        ((K.coords 0 n).inv ≫ K.grid.ιTotal (up ℕ) 0 n n (Nat.zero_add n)) z

structure NerveModel {X : TopCat.{w}} {U : OpenCover X ι}
    (K : CoverGrid (P := AbsolutePair X) U R) where
  complex : CC.{u,v,w} R
  coords : ∀ n, complex.X n ≃ₗ[R] Nerve R (AbsolutePair X) U n
  differential : ∀ n x, coords (n+1) (complex.d n (n+1) x) = nerveD (P := AbsolutePair X) R U n (coords n x)
  comparison : complex ⟶ Tot K
  quasiIso : QuasiIso comparison
  values : ∀ n x, comparison.f n x = summand K n 0 (nerveAugmentation R U n (coords n x))

def singularIso {K : CoverGrid U R} (B : Relative K) (n : ℤ) :
    (lift.{u,v,w} R).obj (Geo0702.Cohomology.Spec.Relative R P n) ≅ (Extend.{u,v,w} (Tot K)).homology n :=
  (((relativeCochains R R P).sc n).mapHomologyIso (lift.{u,v,w} R)).symm ≪≫
    @asIso _ _ _ _ (homologyMap B.comparison n)
      ((quasiIsoAt_iff_isIso_homologyMap _ _).mp (B.quasiIso.quasiIsoAt n))

def emptyToAbsolute (R : Type u) [CommRing R] (X : TopCat.{w}) :
    relativeCochains R R (AbsolutePair X) ⟶ ordinaryCochains R R X :=
  relativeToAbsolute R R (AbsolutePair X)

def ordinaryToNerve {X : TopCat.{w}} {U : OpenCover X ι}
    {K : CoverGrid (P := AbsolutePair X) U R} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R X)] (n : ℤ) :
    (lift.{u,v,w} R).obj (Geo0702.Cohomology.Spec.Absolute R X n) ≅ (Extend N.complex).homology n :=
  letI := N.quasiIso
  letI : QuasiIso ((embeddingUpNat.extendFunctor _).map N.comparison) :=
    (quasiIso_extendMap_iff N.comparison embeddingUpNat).2 N.quasiIso
  (lift.{u,v,w} R).mapIso (asIso (homologyMap (emptyToAbsolute R X) n)).symm ≪≫
    singularIso B n ≪≫ (asIso (homologyMap
      ((embeddingUpNat.extendFunctor _).map N.comparison) n)).symm

def relativeComparison_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (K : CoverGrid U R), Nonempty (Relative K)

def nerveComparison_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X : TopCat.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover X ι) (K : CoverGrid (P := AbsolutePair X) U R), GoodCover U →
    Nonempty (NerveModel K)

def absoluteBridge_type : Prop :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}), IsIso (emptyToAbsolute R X)

def pullbackModel {K : CoverGrid U R} {L : CoverGrid V R} (f : Subordinate U V) (F : L.grid ⟶ K.grid) :
    Prop :=
  ∀ p q x, (K.coords p q).hom ((F.f p).f q x) =
    CoverComplex.Spec.pullback R f p q ((L.coords p q).hom x)

def pullbackComparison_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (K : CoverGrid U R) (L : CoverGrid V R) (B : Relative K) (E : Relative L)
    (f : Subordinate U V),
    ∃ F : L.grid ⟶ K.grid, pullbackModel f F ∧
      (liftCochain.{u,v,w} R).map ((relativeCochainFunctor R R).map f.map.op) ≫ B.comparison =
        E.comparison ≫ (embeddingUpNat.extendFunctor _).map (HomologicalComplex₂.total.map F (up ℕ))

def refinementIndependence_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (K : CoverGrid U R) (L : CoverGrid V R) (f g : Subordinate U V) (h : f.map = g.map)
    (F G : L.grid ⟶ K.grid), pullbackModel f F → pullbackModel g G →
      ∀ n : ℕ, homologyMap (HomologicalComplex₂.total.map F (up ℕ)) n =
        homologyMap (HomologicalComplex₂.total.map G (up ℕ)) n

def nerveNaturality_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X Y : TopCat.{w}} {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover Y κ}
    (K : CoverGrid (P := AbsolutePair X) U R) (L : CoverGrid (P := AbsolutePair Y) V R)
    (A : NerveModel K) (B : NerveModel L)
    (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
    (F : L.grid ⟶ K.grid), pullbackModel f F →
    ∃ g : B.complex ⟶ A.complex,
      (∀ p x, A.coords p (g.f p x) = nervePullback R f p (B.coords p x)) ∧
      g ≫ A.comparison = B.comparison ≫ HomologicalComplex₂.total.map F (up ℕ)

def forgotten (P : Pair.{w}) : AbsolutePair P.space ⟶ P :=
  ⟨𝟙 P.space, Set.empty_subset _⟩

def forgetSubordinate (U : OpenCover P.space ι) :
    Subordinate (P := AbsolutePair P.space) (Q := P) U U :=
  ⟨forgotten P, id, fun _ _ hx => hx⟩

def forgetComparison_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (K : CoverGrid U R)
    (L : CoverGrid (P := AbsolutePair P.space) U R) (B : Relative K) (E : Relative L),
    ∃ (F : K.grid ⟶ L.grid) (e : relativeCochains R R (AbsolutePair P.space) ≅
          ordinaryCochains R R P.space),
      e.hom = emptyToAbsolute R P.space ∧ pullbackModel (forgetSubordinate U) F ∧
      B.comparison ≫ (embeddingUpNat.extendFunctor _).map (HomologicalComplex₂.total.map F (up ℕ)) =
        (liftCochain.{u,v,w} R).map (relativeToAbsolute R R P ≫ e.inv) ≫ E.comparison


abbrev NatAb (K : CC.{u,v,w} R) :=
  ((forget₂ (ModuleCat.{max u v w} R) Ab.{max u v w}).mapHomologicalComplex (up ℕ)).obj K

abbrev IntAb (K : CochainComplex (ModuleCat.{max u v w} R) ℤ) :=
  Geo0702.Cohomology.Spec.asAb R K

def coefficientComparison_type : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] (g : R →+ S)
    (M : Geo0702.Cohomology.Spec.CoefficientMaps.{u,w} g)
    {P : Pair.{w}} {ι : Type v} [LinearOrder ι] (U : OpenCover P.space ι)
    (K : CoverGrid U R) (L : CoverGrid U S) (B : Relative K) (E : Relative L),
    ∃ F : NatAb.{u,v,w} (Tot K) ⟶ NatAb.{u,v,w} (Tot L),
    ∃ H : IntAb.{u,v,w} (liftedRelative.{u,v,w} R P) ⟶ IntAb.{u,v,w} (liftedRelative.{u,v,w} S P),
    ∃ J : IntAb.{u,v,w} (Extend.{u,v,w} (Tot K)) ⟶ IntAb.{u,v,w} (Extend.{u,v,w} (Tot L)),
      (∀ p q x, F.f (p+q) (summand K p q x) =
        summand L p q (fun t => ⟨fun s => g ((x t).1 s), fun s hs => by
          change g ((x t).1 s) = 0
          rw [(x t).property s hs, map_zero]⟩)) ∧
      (∀ n x, (H.f n x).down = (M.relative P).f n x.down) ∧
      (∀ (n : ℕ) x, (extendComponent.{u,v,w} (Tot L) n).hom (J.f (n : ℤ) x) =
        F.f n ((extendComponent.{u,v,w} (Tot K) n).hom x)) ∧
      ((forget₂ _ _).mapHomologicalComplex (up ℤ)).map B.comparison ≫ J =
        H ≫ ((forget₂ _ _).mapHomologicalComplex (up ℤ)).map E.comparison

def nerveCoefficientComparison_type : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] (g : R →+ S)
    {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] (U : OpenCover X ι)
    (K : CoverGrid (P := AbsolutePair X) U R) (L : CoverGrid (P := AbsolutePair X) U S)
    (B : NerveModel K) (E : NerveModel L),
    ∃ (F : NatAb.{u,v,w} (Tot K) ⟶ NatAb.{u,v,w} (Tot L))
      (G : NatAb.{u,v,w} B.complex ⟶ NatAb.{u,v,w} E.complex),
      (∀ p q x, F.f (p+q) (summand K p q x) =
        summand L p q (fun t => ⟨fun s => g ((x t).1 s), fun s hs => by
          change g ((x t).1 s) = 0
          rw [(x t).property s hs, map_zero]⟩)) ∧
      (∀ n x t, (E.coords n (G.f n x)).1 t = g ((B.coords n x).1 t)) ∧
      ((forget₂ _ _).mapHomologicalComplex (up ℕ)).map B.comparison ≫ F =
        G ≫ ((forget₂ _ _).mapHomologicalComplex (up ℕ)).map E.comparison

def front {p r : ℕ} (t : Tuple ι (p+r)) : Tuple ι p :=
  (Fin.castLEOrderEmb (by omega)).trans t

def back {p r : ℕ} (t : Tuple ι (p+r)) : Tuple ι r :=
  (Fin.natAddOrderEmb p).trans t

def SimplexValueProduct {X : TopCat.{w}} {q s : ℕ}
    (a : Simplex X q → R) (b : Simplex X s → R) (σ : Simplex X (q+s)) : R :=
  a (interval σ 0 q (by omega)) * b (interval σ q s (by omega))

/-- A finite-diagonal total product is characterized by its values on each pair
of summands. The support condition covers absolute, relative, and mixed cups. -/
structure TotalProduct {X : TopCat.{w}} {U : OpenCover X ι} {A B D : Set X}
    (K : CoverGrid (P := ⟨X,A⟩) U R) (L : CoverGrid (P := ⟨X,B⟩) U R)
    (M : CoverGrid (P := ⟨X,D⟩) U R) where
  product : ∀ m n, (Tot K).X m →ₗ[R] (Tot L).X n →ₗ[R] (Tot M).X (m+n)
  summands : ∀ p q r s (x : C R ⟨X,A⟩ U p q) (y : C R ⟨X,B⟩ U r s),
    ∃ z : C R ⟨X,D⟩ U (p+r) (q+s),
      (∀ (t : Tuple ι (p+r)) (σ : LocalSimplex ⟨X,D⟩ (intersection U t) (q+s)),
        ∃ (hx : supported (intersection U (front (p := p) (r := r) t))
              (interval σ.1 0 q (by omega)))
          (hy : supported (intersection U (back (p := p) (r := r) t))
              (interval σ.1 q s (by omega))),
          (z t).1 σ = (-1 : R)^(q*r) *
            (x (front (p := p) (r := r) t)).1 ⟨_, hx⟩ *
            (y (back (p := p) (r := r) t)).1 ⟨_, hy⟩) ∧
      product (p+q) (r+s) (summand K p q x) (summand L r s y) =
        ((Tot M).XIsoOfEq (show (p+r)+(q+s) = (p+q)+(r+s) by omega)).hom
          (summand M (p+r) (q+s) z)
  leibniz : ∀ m n x y,
    (Tot M).d (m+n) (m+n+1) (product m n x y) =
      ((Tot M).XIsoOfEq (show (m+1)+n = m+n+1 by omega)).hom
        (product (m+1) n ((Tot K).d m (m+1) x) y) +
      (-1 : R)^m • product m (n+1) x ((Tot L).d n (n+1) y)
  onHomology : ∀ m n, (Tot K).homology m →ₗ[R] (Tot L).homology n →ₗ[R] (Tot M).homology (m+n)
  represents : ∀ m n (x : (Tot K).cycles m) (y : (Tot L).cycles n),
    ∃ z : (Tot M).cycles (m+n),
      (Tot M).iCycles (m+n) z = product m n ((Tot K).iCycles m x) ((Tot L).iCycles n y) ∧
      onHomology m n ((Tot K).homologyπ m x) ((Tot L).homologyπ n y) =
        (Tot M).homologyπ (m+n) z

def totalCup_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X : TopCat.{w}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι} {A B D : Set X}
    (K : CoverGrid (P := ⟨X,A⟩) U R) (L : CoverGrid (P := ⟨X,B⟩) U R)
    (M : CoverGrid (P := ⟨X,D⟩) U R),
    (D ⊆ A ∨ D ⊆ B) → Nonempty (TotalProduct K L M)

def relativeValue {P : Pair.{w}} {n : ℕ} (x : (liftedRelative.{u,v,w} R P).X (n : ℤ)) :=
  Geo0702.Cohomology.Spec.relativeSimplexValue P n x.down

def relativeProduct_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X : TopCat.{w}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι} {A B D : Set X}
    (K : CoverGrid (P := ⟨X,A⟩) U R) (L : CoverGrid (P := ⟨X,B⟩) U R)
    (M : CoverGrid (P := ⟨X,D⟩) U R) (a : Relative K) (b : Relative L) (c : Relative M),
    (D ⊆ A ∨ D ⊆ B) → ∀ (T : TotalProduct K L M) (m n : ℕ)
      (x : (liftedRelative.{u,v,w} R (⟨X,A⟩ : Pair)).X (m : ℤ))
      (y : (liftedRelative.{u,v,w} R (⟨X,B⟩ : Pair)).X (n : ℤ)),
      ∃ z : (liftedRelative.{u,v,w} R (⟨X,D⟩ : Pair)).X ((m+n : ℕ) : ℤ),
        (∀ σ, relativeValue.{u,v,w} (P := ⟨X,D⟩) (n := m+n) z σ =
          SimplexValueProduct (relativeValue.{u,v,w} (P := ⟨X,A⟩) (n := m) x)
            (relativeValue.{u,v,w} (P := ⟨X,B⟩) (n := n) y) σ) ∧
        (extendComponent.{u,v,w} (Tot M) (m+n)).hom (c.comparison.f ((m+n : ℕ) : ℤ) z) =
          T.product m n ((extendComponent.{u,v,w} (Tot K) m).hom (a.comparison.f (m : ℤ) x))
            ((extendComponent.{u,v,w} (Tot L) n).hom (b.comparison.f (n : ℤ) y))

def nerveProduct_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X : TopCat.{w}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι} (K : CoverGrid (P := AbsolutePair X) U R)
    (N : NerveModel K) (T : TotalProduct K K K) p r (x : N.complex.X p) (y : N.complex.X r),
    ∃ z : N.complex.X (p+r),
      (∀ t : Tuple ι (p+r), (N.coords (p+r) z).1 t =
        @ite R (intersection (P := AbsolutePair X) U t).Nonempty (Classical.propDecidable _) (
          (N.coords p x).1 (front (p := p) (r := r) t) *
          (N.coords r y).1 (back (p := p) (r := r) t)) 0) ∧
      N.comparison.f (p+r) z = T.product p r (N.comparison.f p x) (N.comparison.f r y)

def cohomologyPullbackCup_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X Y : TopCat.{w}} {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover Y κ}
    (K : CoverGrid (P := AbsolutePair X) U R) (L : CoverGrid (P := AbsolutePair Y) V R)
    (TK : TotalProduct K K K) (TL : TotalProduct L L L)
    (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
    (F : L.grid ⟶ K.grid), pullbackModel f F →
    ∀ m n x y,
      let map := HomologicalComplex₂.total.map F (up ℕ)
      homologyMap map (m+n) (TL.onHomology m n x y) =
        TK.onHomology m n (homologyMap map m x) (homologyMap map n y)

/-- In nonnegative degrees the comparison carries the shared P202
ordinary singular cup to the product on the actual total homology. -/
def ordinaryCup_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X : TopCat.{w}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι} (K : CoverGrid (P := AbsolutePair X) U R)
    (B : Relative K) (T : TotalProduct K K K)
    (G : P202Specs.CupProduct.NaturalCohomologyRing.{u,w} R)
    (e : relativeCochains R R (AbsolutePair X) ≅ ordinaryCochains R R X),
    e.hom = emptyToAbsolute R X →
      ∀ (m n : ℕ) (x : Geo0702.Cohomology.Spec.Absolute R X m)
        (y : Geo0702.Cohomology.Spec.Absolute R X n),
        let compare (k : ℕ) :=
          (lift.{u,v,w} R).map (homologyMap e.inv (k : ℤ)) ≫ (singularIso B (k : ℤ)).hom ≫
            ((Tot K).extendHomologyIso embeddingUpNat (j := k)
              (show embeddingUpNat.f k = (k : ℤ) from rfl)).hom
        compare (m+n) (ULift.up ((G.ring X).product m n x y)) =
          T.onHomology m n (compare m (ULift.up x)) (compare n (ULift.up y))

/-- The class map for the relative comparison in a nonnegative degree. -/
def relativeClassIso {K : CoverGrid U R} (B : Relative K) (n : ℕ) :
    (lift.{u,v,w} R).obj (Geo0702.Cohomology.Spec.Relative R P n) ≅ (Tot K).homology n :=
  singularIso B (n : ℤ) ≪≫ (Tot K).extendHomologyIso embeddingUpNat (j := n)
    (show embeddingUpNat.f n = (n : ℤ) from rfl)

def mixedCup_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover P.space ι} (K : CoverGrid U R) (L : CoverGrid (P := AbsolutePair P.space) U R)
    (B : Relative K) (E : Relative L) (T : TotalProduct K L K)
    (e : relativeCochains R R (AbsolutePair P.space) ≅ ordinaryCochains R R P.space),
    e.hom = emptyToAbsolute R P.space →
    ∃ product : ∀ m n : ℕ, Geo0702.Cohomology.Spec.Relative R P m →ₗ[R]
      Geo0702.Cohomology.Spec.Absolute R P.space n →ₗ[R]
        Geo0702.Cohomology.Spec.Relative R P ((m+n : ℕ) : ℤ),
      (∀ (m n : ℕ) x y, (relativeClassIso B (m+n)).hom (ULift.up (product m n x y)) =
        T.onHomology m n ((relativeClassIso B m).hom (ULift.up x))
          ((relativeClassIso E n).hom (ULift.up (homologyMap e.inv (n : ℤ) y)))) ∧
      ∀ (m n : ℕ) (x : (relativeCochains R R P).cycles (m : ℤ))
        (y : (ordinaryCochains R R P.space).cycles (n : ℤ)),
        ∃ z : (relativeCochains R R P).cycles ((m+n : ℕ) : ℤ),
          let xval := Geo0702.Cohomology.Spec.relativeSimplexValue P m
            ((relativeCochains R R P).iCycles (m : ℤ) x)
          let yval := Geo0702.Cohomology.Spec.simplexValue P.space n
            ((ordinaryCochains R R P.space).iCycles (n : ℤ) y)
          (∀ σ, Geo0702.Cohomology.Spec.relativeSimplexValue P (m+n)
            ((relativeCochains R R P).iCycles ((m+n : ℕ) : ℤ) z) σ = SimplexValueProduct xval yval σ) ∧
          product m n ((relativeCochains R R P).homologyπ (m : ℤ) x)
            ((ordinaryCochains R R P.space).homologyπ (n : ℤ) y) =
              (relativeCochains R R P).homologyπ ((m+n : ℕ) : ℤ) z

def absoluteSubordinate (f : Subordinate U V) :
    Subordinate (P := AbsolutePair P.space) (Q := AbsolutePair Q.space) U V :=
  ⟨⟨f.map.map, fun _ h => h⟩, f.index, f.mapsTo⟩

def mixedPullbackCup_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover P.space ι} {V : OpenCover Q.space κ}
    (K : CoverGrid U R) (K₀ : CoverGrid (P := AbsolutePair P.space) U R)
    (L : CoverGrid V R) (L₀ : CoverGrid (P := AbsolutePair Q.space) V R)
    (TK : TotalProduct K K₀ K) (TL : TotalProduct L L₀ L)
    (f : Subordinate U V) (F : L.grid ⟶ K.grid) (G : L₀.grid ⟶ K₀.grid),
    pullbackModel f F → pullbackModel (absoluteSubordinate f) G →
    ∀ m n x y,
      let relativeMap := HomologicalComplex₂.total.map F (up ℕ)
      let absoluteMap := HomologicalComplex₂.total.map G (up ℕ)
      homologyMap relativeMap (m+n) (TL.onHomology m n x y) =
        TK.onHomology m n (homologyMap relativeMap m x) (homologyMap absoluteMap n y)

end Geo0702.CoverComparison.Spec
