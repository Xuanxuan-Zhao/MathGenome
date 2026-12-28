import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSystems
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains

noncomputable section
open CategoryTheory Opposite Classical
open scoped Simplicial DirectSum
open P202Specs.SingularChains (Simplex face chainMap)
open P202Specs.RelativeSingularChains (Pair chainQuotient)
open P202Specs.CohomologyPairs (quotientCochains)
open Top03Specs.LocalSingular (vertex postcompose chainDegree cochainDegree)
open JointTopology.LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JointTopology.Compare
universe u v w
variable {R : Type u} [CommRing R] {X Y Z : TopCat.{w}}

abbrev forgetSystem (L : System.{u,v} R X) : integral.{v,w} X :=
  L ⋙ ModuleCat.restrictScalars (Int.castRingHom R)

def differentials (L : System.{u,v} R X) (n : ℕ) : Prop :=
  (∀ c, (chainDegree (forgetSystem L) n).inv (boundary L n c) =
    (Top03Specs.LocalSingular.chains (forgetSystem L)).d ((n+1 : ℕ) : ℤ) n
      ((chainDegree (forgetSystem L) (n+1)).inv c)) ∧
  (∀ b, (cochainDegree (forgetSystem L) (n+1)).inv (coboundary L n b) =
    (Top03Specs.LocalSingular.cochains (forgetSystem L)).d n ((n+1 : ℕ) : ℤ)
      ((cochainDegree (forgetSystem L) n).inv b)) ∧
  (∀ c, boundary L n (boundary L (n+1) c) = 0) ∧
  (∀ b, coboundary L (n+1) (coboundary L n b) = 0)

variable {L : System.{u,v} R X} {K : System.{u,v} R Y} {N : System.{u,v} R Z}

def naturality (f : X ⟶ Y) (a : L ⟶ pullback f K) (n : ℕ) : Prop :=
  (∀ c, push f a n c = Top03Specs.LocalSingular.chainsPostcomposeTerm f (forgetSystem K) (op ⦋n⦌)
    (Top03Specs.LocalSingular.chainsCoeffTerm
      (Functor.whiskerRight a (ModuleCat.restrictScalars (Int.castRingHom R))) (op ⦋n⦌) c)) ∧
  ∀ c, boundary K n (push f a (n+1) c) = push f a n (boundary L n c)

def dualNaturality (f : X ⟶ Y) (a : pullback f K ⟶ L) (n : ℕ) : Prop :=
  (∀ b, pull f a n b = Top03Specs.LocalSingular.cochainsCoeffTerm
    (Functor.whiskerRight a (ModuleCat.restrictScalars (Int.castRingHom R))) (op ⦋n⦌)
    (Top03Specs.LocalSingular.cochainsRestrictTerm f (forgetSystem K) (op ⦋n⦌) b)) ∧
  ∀ b, coboundary L n (pull f a n b) = pull f a (n+1) (coboundary K n b)

def unitIso (L : System.{u,v} R X) : L ≅ pullback (𝟙 X) L :=
  NatIso.ofComponents (fun x => Iso.refl (L.obj x)) (by
    rintro x y ⟨p⟩
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

def compIso (f : X ⟶ Y) (g : Y ⟶ Z) (N : System.{u,v} R Z) :
    pullback f (pullback g N) ≅ pullback (f ≫ g) N :=
  NatIso.ofComponents (fun x => Iso.refl ((pullback f (pullback g N)).obj x)) (by
    rintro x y ⟨p⟩
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

def identities (L : System.{u,v} R X) (n : ℕ) : Prop :=
  (∀ c, push (𝟙 X) (L := L) (K := L) (unitIso L).hom n c = c) ∧
  (∀ b, pull (𝟙 X) (L := L) (K := L) (unitIso L).inv n b = b)

def composition (f : X ⟶ Y) (g : Y ⟶ Z) (a : L ⟶ pullback f K)
    (b : K ⟶ pullback g N) (n : ℕ) : Prop :=
  ∀ c, push g b n (push f a n c) =
    push (f ≫ g) (K := N) (a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.hom) b ≫ (compIso f g N).hom) n c

def dualComposition (f : X ⟶ Y) (g : Y ⟶ Z) (a : pullback f K ⟶ L)
    (b : pullback g N ⟶ K) (n : ℕ) : Prop :=
  ∀ c, pull f a n (pull g b n c) =
    pull (f ≫ g) (K := N) ((compIso f g N).inv ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.hom) b ≫ a) n c

variable {P Q D : Pair.{w}} {A : System.{u,v} R P.space} {B : System.{u,v} R Q.space}
  {E : System.{u,v} R D.space}

def relative (P : Pair.{w}) (A : System.{u,v} R P.space) (n : ℕ) : Prop :=
  (∀ c, c ∈ supported P A n ↔ (chainDegree (forgetSystem A) n).inv c ∈
    ((Top03Specs.LocalSingular.chainInclusion P (forgetSystem A)).f (n : ℤ)).hom.range) ∧
  (∀ b, b ∈ vanishing P A n ↔ ∃ z,
    (Top03Specs.LocalSingular.cochainInclusion P (forgetSystem A)).f (n : ℤ) z =
      (cochainDegree (forgetSystem A) n).inv b) ∧
  (∀ c, relativeBoundary P A n (relativeBoundary P A (n+1) c) = 0) ∧
  (∀ b, relativeCoboundary P A (n+1) (relativeCoboundary P A n b) = 0) ∧
  (∀ c, relativePush (𝟙 P) (L := A) (K := A) (unitIso A).hom n c = c) ∧
  (∀ b, relativePull (𝟙 P) (L := A) (K := A) (unitIso A).inv n b = b)

def relativeNaturality (f : P ⟶ Q) (a : A ⟶ pullback f.map B) (n : ℕ) : Prop :=
  (∀ c, relativeBoundary Q B n (relativePush f a (n+1) c) =
    relativePush f a n (relativeBoundary P A n c)) ∧
  ∀ {D : Pair.{w}} {E : System.{u,v} R D.space} (g : Q ⟶ D) (b : B ⟶ pullback g.map E) c,
    relativePush g b n (relativePush f a n c) =
      relativePush (f ≫ g) (K := E) (a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫ (compIso f.map g.map E).hom) n c

def relativeDualNaturality (f : P ⟶ Q) (a : pullback f.map B ⟶ A) (n : ℕ) : Prop :=
  (∀ c, relativeCoboundary P A n (relativePull f a n c) =
    relativePull f a (n+1) (relativeCoboundary Q B n c)) ∧
  ∀ {D : Pair.{w}} {E : System.{u,v} R D.space} (g : Q ⟶ D) (b : pullback g.map E ⟶ B) c,
    relativePull f a n (relativePull g b n c) =
      relativePull (f ≫ g) (K := E) ((compIso f.map g.map E).inv ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫ a) n c

abbrev coordinates (X : TopCat.{w}) (M : ModuleCat.{v} R) (n : ℕ) :
    Chain (constant X M) n ≃ₗ[R] (Simplex X n →₀ M) :=
  (finsuppLEquivDirectSum R M (Simplex X n)).symm

abbrev evaluate (X : TopCat.{w}) (M : ModuleCat.{v} R) (n : ℕ) :
    Cochain (constant X M) n ≃ₗ[R] ((Simplex X n →₀ R) →ₗ[R] M) :=
  Finsupp.llift M R R (Simplex X n)

def constantComparison (X : TopCat.{w}) (M : ModuleCat.{v} R) (n : ℕ) : Prop :=
  (∀ s : Simplex X n, ∀ a : M, coordinates X M n (generator (constant X M) s a) =
    Finsupp.single s a) ∧
  (∀ b (s : Simplex X n), evaluate X M n b (Finsupp.single s 1) = b s) ∧
  (∀ c, coordinates X M n (boundary (constant X M) n c) =
    P202Specs.SingularChains.boundary R M X n (coordinates X M (n+1) c)) ∧
  ∀ b c, evaluate X M (n+1) (coboundary (constant X M) n b) c =
    evaluate X M n b (P202Specs.SingularChains.boundary R R X n c)

def constantRelative (P : Pair.{w}) (M : ModuleCat.{v} R) (n : ℕ) : Prop :=
  (∃ e : RelativeChain P (constant P.space M) n ≃ₗ[R] chainQuotient R M P n,
    ∀ c, e ((supported P (constant P.space M) n).mkQ c) =
      Submodule.Quotient.mk (coordinates P.space M n c)) ∧
  ∃ e : RelativeCochain P (constant P.space M) n ≃ₗ[R] quotientCochains R M P n,
    ∀ b c, e b (Submodule.Quotient.mk c) = evaluate P.space M n b.val c

def constantMap (f : X ⟶ Y) {M W : ModuleCat.{v} R} (g : M ⟶ W) :
    constant X M ⟶ pullback f (constant Y W) where
  app _ := g
  naturality := by intros; exact (Category.id_comp g).trans (Category.comp_id g).symm

def constantDualMap (f : X ⟶ Y) {M W : ModuleCat.{v} R} (g : W ⟶ M) :
    pullback f (constant Y W) ⟶ constant X M where
  app _ := g
  naturality := by intros; exact (Category.id_comp g).trans (Category.comp_id g).symm

def constantNaturality (f : X ⟶ Y) {M W : ModuleCat.{v} R} (g : M ⟶ W) (n : ℕ) : Prop :=
  (∀ c, coordinates Y W n (push f (constantMap f g) n c) =
    (Finsupp.mapRange.linearMap g.hom) (((chainMap R M f).f n).hom (coordinates X M n c))) ∧
  ∀ b c, evaluate X W n (pull f (constantDualMap f g) n b) c =
    g.hom (evaluate Y M n b (((chainMap R R f).f n).hom c))

def absoluteType : Prop :=
  ∀ {R : Type u} [CommRing R] {X : TopCat.{w}} (L : System.{u,v} R X) (n : ℕ),
    differentials L n ∧ identities L n

def mapsType : Prop :=
  ∀ {R : Type u} [CommRing R] {X Y : TopCat.{w}} {L : System.{u,v} R X}
    {K : System.{u,v} R Y} (f : X ⟶ Y) (n : ℕ),
    (∀ a : L ⟶ pullback f K, naturality f a n ∧
      ∀ {Z : TopCat.{w}} {N : System.{u,v} R Z} (g : Y ⟶ Z) (b : K ⟶ pullback g N),
        composition f g a b n) ∧
    (∀ a : pullback f K ⟶ L, dualNaturality f a n ∧
      ∀ {Z : TopCat.{w}} {N : System.{u,v} R Z} (g : Y ⟶ Z) (b : pullback g N ⟶ K),
        dualComposition f g a b n)

def pairsType : Prop :=
  ∀ {R : Type u} [CommRing R] (P : Pair.{w}) (A : System.{u,v} R P.space) (n : ℕ),
    relative P A n ∧ ∀ {Q : Pair.{w}} {B : System.{u,v} R Q.space} (f : P ⟶ Q),
      (∀ a : A ⟶ pullback f.map B, relativeNaturality f a n) ∧
      (∀ a : pullback f.map B ⟶ A, relativeDualNaturality f a n)

def constantsType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : ModuleCat.{v} R) (n : ℕ),
    (∀ X : TopCat.{w}, constantComparison X M n) ∧
    (∀ P : Pair.{w}, constantRelative P M n) ∧
    (∀ {X Y : TopCat.{w}} (f : X ⟶ Y) {W : ModuleCat.{v} R} (g : M ⟶ W),
      constantNaturality f g n)


open Top03Specs.LocalSingular (relativeChains relativeCochains chainProjection cochainInclusion)

def relativeEquivalencesType : Prop :=
  ∀ {R : Type u} [CommRing R] (P : Pair.{w}) (A : System.{u,v} R P.space),
  ∃ (e : ∀ n : ℕ, RelativeChain P A n ≃+ (relativeChains P (forgetSystem A)).X (n : ℤ))
    (d : ∀ n : ℕ, RelativeCochain P A n ≃+ (relativeCochains P (forgetSystem A)).X (n : ℤ)),
  ∀ n : ℕ,
    (∀ c, e n ((supported P A n).mkQ c) = (chainProjection P (forgetSystem A)).f (n : ℤ)
      ((chainDegree (forgetSystem A) n).inv c)) ∧
    (∀ b, (cochainInclusion P (forgetSystem A)).f (n : ℤ) (d n b) =
      (cochainDegree (forgetSystem A) n).inv b.val) ∧
    (∀ c, e n (relativeBoundary P A n c) =
      (relativeChains P (forgetSystem A)).d ((n+1 : ℕ) : ℤ) n (e (n+1) c)) ∧
    ∀ b, d (n+1) (relativeCoboundary P A n b) =
      (relativeCochains P (forgetSystem A)).d n ((n+1 : ℕ) : ℤ) (d n b)

/- Applies also to families indexed by intersections and to shifted terms. -/
universe t
def familiesType : Prop :=
  ∀ {ι : Type t} {U V : ι → Type v} [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
    (e : ∀ i, U i ≃+ V i),
    (∃ p : (∀ i, U i) ≃+ (∀ i, V i), ∀ x i, p x i = e i (x i)) ∧
    (∃ s : (⨁ i, U i) ≃+ (⨁ i, V i), ∀ i x, s (DirectSum.of U i x) =
      DirectSum.of V i (e i x))

end JointTopology.Compare
