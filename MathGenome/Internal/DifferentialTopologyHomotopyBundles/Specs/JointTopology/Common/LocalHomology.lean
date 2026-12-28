import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSmall
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped DirectSum Classical
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems JointTopology.Compare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JointTopology.LocalHomology
universe u v w t
variable (h : pairsType.{u,v,w}) {R : Type u} [CommRing R]
  (P : Pair.{w}) (L : System.{u,v} R P.space)

def chains : ChainComplex (ModuleCat.{max v w} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (RelativeChain P L n))
    (fun n => ModuleCat.ofHom (relativeBoundary P L n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (h P L n).1.2.2.1))

def cochains : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (RelativeCochain P L n))
    (fun n => ModuleCat.ofHom (relativeCoboundary P L n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (h P L n).1.2.2.2.1))

variable {P L} {Q : Pair.{w}} {K : System.{u,v} R Q.space}

def cov (f : P ⟶ Q) (a : L ⟶ pullback f.map K) : chains h P L ⟶ chains h Q K :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (relativePush f a n)) (by
    intro n
    simp only [chains, ChainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (((h P L n).2 f).1 a).1))

def contra (f : P ⟶ Q) (a : pullback f.map K ⟶ L) : cochains h Q K ⟶ cochains h P L :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (relativePull f a n)) (by
    intro n
    simp only [cochains, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (((h P L n).2 f).2 a).1))

variable (P L)
def cut (U : Set P.space) : Pair.{w} :=
  ⟨TopCat.of U, Subtype.val ⁻¹' P.subspace⟩

def incl (U : Set P.space) : cut P U ⟶ P :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩, fun _ hx => hx⟩

abbrev res (U : Set P.space) := pullback (incl P U).map L

def enter (U : Set P.space) : chains h (cut P U) (res P L U) ⟶ chains h P L :=
  cov h (incl P U) (𝟙 _)

def restrict (U : Set P.space) : cochains h P L ⟶ cochains h (cut P U) (res P L U) :=
  contra h (incl P U) (𝟙 _)

def enlarge (U : Set P.space) : Pair.{w} := ⟨P.space, P.subspace ∪ U⟩

def project (U : Set P.space) : P ⟶ enlarge P U :=
  ⟨𝟙 _, fun _ hx => Or.inl hx⟩

def quotientMap (U : Set P.space) : chains h P L ⟶ chains h (enlarge P U) L :=
  cov h (project P U) (unitIso L).hom

def forgetMap (U : Set P.space) : cochains h (enlarge P U) L ⟶ cochains h P L :=
  contra h (project P U) (unitIso L).inv

section
variable {c : ComplexShape ℕ}

/-- The six-term windows include all three positions of exactness.
At a missing adjacent degree we include exactness against zero.
The connecting maps are natural for every morphism of the sequences. -/
def longExact {A B C : HomologicalComplex (ModuleCat.{v} R) c} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∃ z : f ≫ g = 0, ∃ e : (ShortComplex.mk f g z).ShortExact,
    (∀ i j (r : c.Rel i j), (HomologySequence.composableArrows₅ e i j r).Exact) ∧
    (∀ i, (∀ j, ¬ c.Rel i j) → Epi (homologyMap g i)) ∧
    (∀ j, (∀ i, ¬ c.Rel i j) → Mono (homologyMap f j)) ∧
    ∀ (S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)) (e' : S.ShortExact) (φ : ShortComplex.mk f g z ⟶ S)
      (i j) (r : c.Rel i j),
      e.δ i j r ≫ homologyMap φ.τ₁ j = homologyMap φ.τ₃ i ≫ e'.δ i j r
end

def triples (U : Set P.space) : Prop :=
  longExact (enter h P L U) (quotientMap h P L U) ∧
  longExact (forgetMap h P L U) (restrict h P L U)

def subIncl {U V : Set P.space} (a : U ⊆ V) : cut P U ⟶ cut P V :=
  ⟨TopCat.ofHom ⟨Set.inclusion a, continuous_inclusion a⟩, fun _ hx => hx⟩

def subEnter {U V : Set P.space} (a : U ⊆ V) :
    chains h (cut P U) (res P L U) ⟶ chains h (cut P V) (res P L V) :=
  cov h (subIncl P a) (compIso (subIncl P a).map (incl P V).map L).inv

def subRestrict {U V : Set P.space} (a : U ⊆ V) :
    cochains h (cut P V) (res P L V) ⟶ cochains h (cut P U) (res P L U) :=
  contra h (subIncl P a) (compIso (subIncl P a).map (incl P V).map L).hom

/-- Present the union by a quasi-isomorphic complex. Homology preserves
the binary biproduct, and the equations specify the maps to the union. -/
def mayerVietoris (U V : Set P.space) : Prop :=
  (∃ (C : ChainComplex (ModuleCat.{max v w} R) ℕ) (q : C ⟶ chains h P L)
    (p : chains h (cut P U) (res P L U) ⊞ chains h (cut P V) (res P L V) ⟶ C),
    QuasiIso q ∧ p ≫ q = biprod.desc (enter h P L U) (enter h P L V) ∧
    longExact (biprod.lift (subEnter h P L (Set.inter_subset_left (s := U) (t := V)))
      (-subEnter h P L Set.inter_subset_right)) p) ∧
  ∃ (C : CochainComplex (ModuleCat.{max v w} R) ℕ) (q : cochains h P L ⟶ C)
    (p : C ⟶ cochains h (cut P U) (res P L U) ⊞ cochains h (cut P V) (res P L V)),
    QuasiIso q ∧ q ≫ p = biprod.lift (restrict h P L U) (restrict h P L V) ∧
    longExact p (biprod.desc (subRestrict h P L (Set.inter_subset_left (s := U) (t := V)))
      (-subRestrict h P L Set.inter_subset_right))

def homotopyType : Prop :=
  ∀ (h : pairsType.{u,v,w}) {R : Type u} [CommRing R] {P Q : Pair.{w}}
    (L : System.{u,v} R P.space) (K : System.{u,v} R Q.space)
    (f g : P ⟶ Q) (H : ContinuousMap.Homotopy f.map.hom g.map.hom),
    (∀ t (x : P.subspace), H (t, x.val) ∈ Q.subspace) → ∀ n : ℕ,
    (∀ a : L ⟶ pullback f.map K, homologyMap (cov h f a) n =
      homologyMap (cov h g (a ≫ (homotopyIso H K).hom)) n) ∧
    (∀ b : pullback g.map K ⟶ L, homologyMap (contra h f ((homotopyIso H K).hom ≫ b)) n =
      homologyMap (contra h g b) n)

def tripleType : Prop :=
  ∀ (h : pairsType.{u,v,w}) {R : Type u} [CommRing R] (P : Pair.{w})
    (L : System.{u,v} R P.space) (U : Set P.space), P.subspace ⊆ U → triples h P L U

def excisionType : Prop :=
  ∀ (h : pairsType.{u,v,w}) {R : Type u} [CommRing R] (P : Pair.{w})
    (L : System.{u,v} R P.space) (Z : Set P.space), closure Z ⊆ interior P.subspace →
    QuasiIso (enter h P L Zᶜ) ∧ QuasiIso (restrict h P L Zᶜ)

def coverType : Prop :=
  ∀ (h : pairsType.{u,v,w}) {R : Type u} [CommRing R] (P : Pair.{w})
    (L : System.{u,v} R P.space) (U V : Set P.space), IsOpen U → IsOpen V →
    U ∪ V = Set.univ → mayerVietoris h P L U V

def unionType : Prop :=
  ∀ (h : pairsType.{u,v,w}) {R : Type u} [CommRing R] (P : Pair.{w})
    (L : System.{u,v} R P.space) {ι : Type t} (U : ι → Set P.space),
    (∀ i, IsOpen (U i)) → Pairwise (fun i j => Disjoint (U i) (U j)) → (⋃ i, U i) = Set.univ →
    ∀ n : ℕ,
    Function.Bijective (DirectSum.toModule R ι _ fun i => (homologyMap (enter h P L (U i)) n).hom) ∧
    Function.Bijective (LinearMap.pi fun i => (homologyMap (restrict h P L (U i)) n).hom)


section Naturality
variable {P L} {U : Set P.space} {V : Set Q.space} (f : P ⟶ Q) (m : Set.MapsTo f.map U V)

def onCut : cut P U ⟶ cut Q V :=
  ⟨TopCat.ofHom ⟨fun x => ⟨f.map x.val,m x.property⟩,
    (f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ hx => f.mapsTo hx⟩

def onEnlarge : enlarge P U ⟶ enlarge Q V :=
  ⟨f.map, fun _ hx => hx.imp (fun h => f.mapsTo h) (fun h => m h)⟩

def cutCov (a : L ⟶ pullback f.map K) :
    res P L U ⟶ pullback (onCut f m).map (res Q K V) :=
  Functor.whiskerLeft (FundamentalGroupoid.map (incl P U).map.hom) a ≫
    (compIso (incl P U).map f.map K).hom ≫ (compIso (onCut f m).map (incl Q V).map K).inv

def cutContra (b : pullback f.map K ⟶ L) :
    pullback (onCut f m).map (res Q K V) ⟶ res P L U :=
  (compIso (onCut f m).map (incl Q V).map K).hom ≫ (compIso (incl P U).map f.map K).inv ≫
    Functor.whiskerLeft (FundamentalGroupoid.map (incl P U).map.hom) b

/-- These squares give the morphisms of short complexes to which the
naturality clause of longExact applies, including changes of coefficients. -/
def tripleNaturalityType : Prop :=
  ∀ (h : pairsType.{u,v,w}) {R : Type u} [CommRing R] {P Q : Pair.{w}}
    (L : System.{u,v} R P.space) (K : System.{u,v} R Q.space)
    {U : Set P.space} {V : Set Q.space} (f : P ⟶ Q) (m : Set.MapsTo f.map U V),
  (∀ a : L ⟶ pullback f.map K,
    cov h (onCut f m) (K := res Q K V) (cutCov f m a) ≫ enter h Q K V =
      enter h P L U ≫ cov h f a ∧
    cov h f a ≫ quotientMap h Q K V =
      quotientMap h P L U ≫ cov h (P := enlarge P U) (Q := enlarge Q V) (onEnlarge f m) (K := K) a) ∧
  (∀ b : pullback f.map K ⟶ L,
    contra h (P := enlarge P U) (Q := enlarge Q V) (onEnlarge f m) (K := K) (L := L) b ≫ forgetMap h P L U =
      forgetMap h Q K V ≫ contra h f b ∧
    contra h f b ≫ restrict h P L U =
      restrict h Q K V ≫ contra h (onCut f m) (K := res Q K V) (cutContra f m b))
end Naturality
end JointTopology.LocalHomology
