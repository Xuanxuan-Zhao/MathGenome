import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreEvaluation

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular CategoryTheory
open scoped unitInterval
namespace IndexGeometry.TOP08
open FibreEvaluationSpec ThomFamily TOP05.Couples
universe u
namespace SectionModel
variable {X U V : TopCat.{u}} (D E : Sectioned X)

abbrev PathTotal := {z : E.total × C(I,X) // E.proj z.1 = z.2 0}

def paths : Sectioned X where
  total := TopCat.of (PathTotal E)
  proj := ⟨fun z => z.val.2 1, (continuous_eval_const _).comp continuous_subtype_val.snd⟩
  sec := ⟨fun x => ⟨(E.sec x,.const _ x),E.law x⟩,
    (E.sec.continuous.prodMk (ContinuousMap.continuous_const')).subtype_mk _⟩
  law _ := rfl

def unitMap : MapRel E (paths E) ∅ where
  map := ⟨fun z => ⟨(z,.const _ (E.proj z)),rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp E.proj.continuous)).subtype_mk _⟩
  over _ := rfl
  based x := Subtype.ext (Prod.ext rfl (congrArg (ContinuousMap.const I) (E.law x)))
  vanishes _ h := h.elim

def replace : Prop := ∀ {X : TopCat.{u}} (E : Sectioned X),
  Fibration (paths E).proj ∧
  ∃ H : C(I × (paths E).total,(paths E).total),
    (∀ z, H (0,z) = (unitMap E).map z.val.1) ∧ (∀ z, H (1,z) = z) ∧
    ∀ t z, H (t,(unitMap E).map z) = (unitMap E).map z

def transport : Prop := ∀ {X U Y : TopCat.{u}} (p : C(U,X)), Fibration p →
  ∀ {f g : C(Y,X)} (K : f.Homotopy g),
  ∃ (s : Square (pull p f) (pull p g)) (t : Square (pull p g) (pull p f)),
    s.base = .id _ ∧ t.base = .id _ ∧
    (∃ L : C(I × pullTotal p f,U), (∀ z, L (0,z) = z.val.2) ∧
      (∀ i z, p (L (i,z)) = K (i,z.val.1)) ∧ (∀ z, L (1,z) = (s.total z).val.2)) ∧
    (t.total.comp s.total).HomotopicWith (.id _) (fun w => ∀ z, (w z).val.1 = z.val.1) ∧
    (s.total.comp t.total).HomotopicWith (.id _) (fun w => ∀ z, (w z).val.1 = z.val.1)

/-- The free end of a cylinder on a restriction can move while the original
map stays fixed. Z can already contain arbitrary parameter factors. -/
def prism : Prop := ∀ {X Z : TopCat.{u}} (E : Sectioned X) (r : C(Z,X))
    (A : Set Z) (F G : C(I × Z,E.total)),
    (∀ z, F (1,z) = G (0,z)) →
    (∀ t z, E.proj (F (t,z)) = r z) → (∀ t z, E.proj (G (t,z)) = r z) →
    (∀ t z, z ∈ A → F (t,z) = E.sec (r z)) →
    (∀ t z, z ∈ A → G (t,z) = E.sec (r z)) →
    ∃ H : C(I × I × Z,E.total), (∀ s z, H (0,s,z) = F (s,z)) ∧
      (∀ t z, H (t,0,z) = F (0,z)) ∧ (∀ t z, H (t,1,z) = G (t,z)) ∧
      (∀ t s z, E.proj (H (t,s,z)) = r z) ∧
      ∀ t s z, z ∈ A → H (t,s,z) = E.sec (r z)

abbrev Maps := MapRel D E ∅

abbrev LoopTotal := {γ : C(I,E.total) //
  γ 0 = E.sec (E.proj (γ 0)) ∧ γ 1 = γ 0 ∧ ∀ t, E.proj (γ t) = E.proj (γ 0)}

def loops : Sectioned X where
  total := TopCat.of (LoopTotal E)
  proj := ⟨fun z => E.proj (z.val 0),
    E.proj.continuous.comp ((continuous_eval_const _).comp continuous_subtype_val)⟩
  sec := ⟨fun x => ⟨.const _ (E.sec x), (congrArg E.sec (E.law x)).symm,rfl,fun _ => rfl⟩,
    (ContinuousMap.continuous_const'.comp E.sec.continuous).subtype_mk _⟩
  law := E.law

def iter : Sectioned X → ℕ → Sectioned X
  | E, 0 => E
  | E, n+1 => iter (loops E) n

open FibreCone in
def fibre : Prop := ∀ {X : TopCat.{u}} (D F E : Sectioned X) (v : Maps D F),
  ∃ e : Maps (cone v) E ≃ (Σ f : Maps F E, {H : C(I × D.total,E.total) //
    (∀ z, H (0,z) = f.map (v.map z)) ∧ (∀ z, H (1,z) = E.sec (D.proj z)) ∧
    (∀ t z, E.proj (H (t,z)) = D.proj z) ∧ ∀ t x, H (t,D.sec x) = E.sec x}),
    (∀ g z, (e g).1.map z = g.map ((incl v).map z)) ∧
    ∀ g t z, (e g).2.val (t,z) = g.map (cyl v (t,z))

variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

def generic : Prop :=
  ∀ (X : TopCat.{u}) [CWStructure X] [Finite (Σ n, Cell X n)] (D E : Sectioned X),
    let T := sectionDiagram O P L D E
    T.Laws ∧ T.Converges

abbrev source (p : C(U,X)) (l : ℕ) (B : BasedSpace.{u}) :=
  stage (tensor (fibreCone p) B) l
abbrev target (q : C(V,X)) (k : ℕ) := stage (paths (fibreCone q)) k

abbrev normalized (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u}) (i : ℤ) :=
  SectionDegree.ab O (stage (tensor (fibreCone p) B) (l+i.toNat))
    (stage (paths (fibreCone q)) (k+(-i).toNat))

structure Adjunction where
  e : ∀ {X : TopCat.{u}} (D E : Sectioned X) (n : ℕ),
    Maps (stage D n) E ≃ Maps D (iter E n)
  zero : ∀ {X : TopCat.{u}} (D E : Sectioned X) (f : Maps D E), e D E 0 f = f
  succ : ∀ {X : TopCat.{u}} (D E : Sectioned X) n (f : Maps (stage D (n+1)) E),
    ∃ g : Maps (stage D n) (loops E), e D E (n+1) f = e D (loops E) n g ∧
      ∀ z t, (g.map z).val t = f.map ((stage D n).latitude (t,z))
  natural : ∀ {X : TopCat.{u}} (D F E : Sectioned X) n (v : Maps D F)
      (f : Maps (stage F n) E) (g : Maps (stage D n) E),
      (∀ z, g.map z = f.map ((O.liftMap v n).map z)) →
      ∀ z, (e D E n g).map z = (e F E n f).map (v.map z)

def adjunction : Prop := ∀ O : Operations.{u}, Nonempty (Adjunction O)

/-- The restriction is null after choosing a finite representative and
moving its source suspension coordinates to based loops. -/
def filtered (J : Adjunction O) (A : Set X) (n : ℤ) (x : SectionDegree.degree O D E n) : Prop :=
  ∃ (m : ℕ) (f : Maps (stage (stage D (-n).toNat) m) (stage (stage E n.toNat) m)),
    x = cls (D := stage D (-n).toNat) (E := stage E n.toNat) m f ∧
    Nonempty (Trivialization
      (J.e D (iter (stage (stage E n.toNat) m) m) (-n).toNat
        (J.e (stage D (-n).toNat) (stage (stage E n.toNat) m) m f)) A)

open Relative in
def restrictionModel : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X),
    ∃ e : Maps (obj D A) E ≃ (Σ f : Maps D E, Trivialization f A),
      (∀ g z, (e g).1.map z = g.map ((includeBase D A).map z)) ∧
      (∀ g t z, (e g).2.H (t,z) = g.map (cylinder D A (t,z))) ∧
      ∀ (B : Set X) (h : B ⊆ A) (g : Maps (obj D A) E) (f : Maps (obj D B) E),
        (∀ z, f.map z = g.map ((change D h).map z)) ↔
        (∀ z, f.map ((includeBase D B).map z) = (e g).1.map z) ∧
        ∀ t z, f.map (cylinder D B (t,z)) = (e g).2.H (t,⟨z.val,h z.property⟩)

end SectionModel
open SectionModel
variable {X U V : TopCat.{u}} [CWStructure X]
  (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
  (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u})

structure SectionTower where
  J : Adjunction O
  laws : (sectionDiagram O P L (source p l B) (target q k)).Laws
  C : Couple.{u}
  T : Target C
  S : Sequence C
  presents : (sectionDiagram O P L (source p l B) (target q k)).Presents C T
  limit : ∀ a n, (T.f (a+1) n).range ≤ (T.f a n).range ∧
    ∃ N : ℕ, ∀ t ≥ N,
      ∃ π : (T.f a n).range →+ (S.page t a n).G, Function.Surjective π ∧
        (∀ x, π x = 0 ↔ x.val ∈ (T.f (a+1) n).range) ∧
        ∀ y hy, π ⟨T.f a n y,y,rfl⟩ = (S.page t a n).cls (TOP05.Couples.j C a n y) hy
  shift : ∀ a b : ℤ, (sectionDiagram O P L (source p l B) (target q k)).total (a-b) ≃+
    normalized O p q k l B (b-a)
  filtration : ∀ a n x,
    x ∈ ((sectionDiagram O P L (source p l B) (target q k)).forget a n).range ↔
      filtered (source p l B) (target q k) O J (skeleton X (a-1)) n x

def SectionModel.tower : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O), generic O P L →
  ∀ {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u}),
    Nonempty (SectionTower O P L p q k l B)

end IndexGeometry.TOP08

namespace IndexGeometry.TOP08.SectionModel
open ThomFamily FibreEvaluationSpec Relative
universe u
variable {X : TopCat.{u}} (D : Sectioned X) (A : Set X)

/-- Uncollapsed source replacement of the inclusion over A. -/
inductive Seam : D.total ⊕ (I × part D A) → D.total ⊕ (I × part D A) → Prop
  | bottom (z : part D A) : Seam (.inr (0,z)) (.inl z.val)
  | axis (t : I) (x : A) : Seam (.inr (t,axisPoint D A x)) (.inl (D.sec x.val))

def collar : Sectioned X where
  total := TopCat.of (Quot (Seam D A))
  proj := ⟨Quot.lift (Sum.elim D.proj (fun z => D.proj z.2.val)) (by
    intro _ _ h
    cases h <;> rfl),continuous_quot_lift _ (continuous_sumElim.mpr
      ⟨D.proj.continuous,D.proj.continuous.comp (continuous_subtype_val.comp continuous_snd)⟩)⟩
  sec := ⟨fun x => Quot.mk (Seam D A) (.inl (D.sec x)),
    continuous_quot_mk.comp (continuous_inl.comp D.sec.continuous)⟩
  law := D.law

def root : Maps D (collar D A) :=
  ⟨⟨fun z => Quot.mk _ (.inl z),continuous_quot_mk.comp continuous_inl⟩,
    fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩

def strip : C(I × part D A,(collar D A).total) :=
  ⟨fun z => Quot.mk _ (.inr z),continuous_quot_mk.comp continuous_inr⟩

def cylinders : Prop :=
  ∀ {X : TopCat.{u}} (D : Sectioned X) (A : Set X),
  (∃ H : C(I × (collar D A).total,(collar D A).total),
    (∀ t z, H (t,(root D A).map z) = (root D A).map z) ∧
    (∀ t s z, H (t,strip D A (s,z)) = strip D A (min t s,z)) ∧
    (∀ t z, (collar D A).proj (H (t,z)) = (collar D A).proj z) ∧
    (∀ z, H (1,z) = z) ∧ ∀ z, H (0,z) ∈ Set.range (root D A).map) ∧
  ∀ (E : Sectioned X),
    (∃ e : Maps (obj D A) E ≃ {f : Maps (collar D A) E //
      ∀ z, f.map (strip D A (1,z)) = E.sec (D.proj z.val)},
      (∀ f z, (e f).val.map ((root D A).map z) = f.map ((includeBase D A).map z)) ∧
      ∀ f t z, (e f).val.map (strip D A (t,z)) = f.map (cylinder D A (t,z))) ∧
    ∀ (f : Maps (collar D A) E) (K : C(I × part D A,E.total)),
      (∀ z, K (0,z) = f.map (strip D A (1,z))) →
      (∀ t z, E.proj (K (t,z)) = D.proj z.val) →
      (∀ t x, K (t,axisPoint D A x) = E.sec x.val) →
      ∃ H : C(I × (collar D A).total,E.total),
        (∀ z, H (0,z) = f.map z) ∧ (∀ t z, H (t,strip D A (1,z)) = K (t,z)) ∧
        (∀ t z, H (t,(root D A).map z) = f.map ((root D A).map z)) ∧
        ∀ t z, E.proj (H (t,z)) = (collar D A).proj z

/-- Applied also to a restriction times any parameter space. -/
def diskTest : Prop :=
  ∀ {X Z Y : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (a : ℤ) (r : C(Z,X)), (∀ z, r z ∈ skeleton X a) →
    ∀ f : Z → Y, Continuous f ↔ ∀ (n : ℕ), (n : ℤ) ≤ a → ∀ c : Cell X n,
      Continuous (fun w : {w : Disk n × Z // characteristic X n c w.1 = r w.2} => f w.val.2)
end IndexGeometry.TOP08.SectionModel

namespace IndexGeometry.TOP08.SectionModel
open ThomFamily FibreEvaluationSpec Relative FibreCone SectionDegree
universe u
variable {X : TopCat.{u}} (D : Sectioned X) {A B : Set X} (h : A ⊆ B)

/-- Extend the relative source on (B,A) by the section alone outside B. -/
inductive LocalRel (h : A ⊆ B) :
    (X ⊕ part D B) ⊕ (I × part D A) → (X ⊕ part D B) ⊕ (I × part D A) → Prop
  | based (x : B) : LocalRel h (.inl (.inr (axisPoint D B x))) (.inl (.inl x.val))
  | bottom (z : part D A) : LocalRel h (.inr (0,z)) (.inl (.inr ⟨z.val,h z.property⟩))
  | top (z : part D A) : LocalRel h (.inr (1,z)) (.inl (.inl (D.proj z.val)))
  | axis (t : I) (x : A) : LocalRel h (.inr (t,axisPoint D A x)) (.inl (.inl x.val))

def localObj : Sectioned X where
  total := TopCat.of (Quot (LocalRel D h))
  proj := ⟨Quot.lift (Sum.elim (Sum.elim id (fun z => D.proj z.val))
    (fun z => D.proj z.2.val)) (by
      intro _ _ e
      cases e with
      | based x | axis _ x => exact D.law x.val
      | _ => rfl),continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨continuous_sumElim.mpr ⟨continuous_id,D.proj.continuous.comp continuous_subtype_val⟩,
          D.proj.continuous.comp continuous_snd.subtype_val⟩)⟩
  sec := ⟨fun x => Quot.mk _ (.inl (.inl x)),continuous_quot_mk.comp
    (continuous_inl.comp continuous_inl)⟩
  law _ := rfl

def piece : C(part D B,(localObj D h).total) :=
  ⟨fun z => Quot.mk _ (.inl (.inr z)),continuous_quot_mk.comp
    (continuous_inl.comp continuous_inr)⟩

def edge : C(I × part D A,(localObj D h).total) :=
  ⟨fun z => Quot.mk _ (.inr z),continuous_quot_mk.comp continuous_inr⟩

def Word : ℕ → Type
  | 0 => Unit
  | m+1 => I × Word m

def atWord : ∀ m, Word m → D.total → (stage D m).total
  | 0, _, z => z
  | m+1, w, z => (stage D m).latitude (w.1, atWord m w.2 z)

structure Comparison (O : Operations.{u}) (P : Precomposition O)
    (L : Cancellation O) (D E : Sectioned X) {A B : Set X} (h : A ⊆ B) (n : ℤ) where
  res : Maps (localObj D h) (obj D A)
  res_piece : ∀ z, res.map (piece D h z) = (includeBase D A).map z.val
  res_edge : ∀ t z, res.map (edge D h (t,z)) = cylinder D A (t,z)
  delta : Maps (stage (obj D B) (-(n+1)).toNat) (stage (localObj D h) (-(n+1)).toNat).suspend
  delta_base : ∀ w z, delta.map (atWord (obj D B) _ w ((includeBase D B).map z)) =
    (stage (localObj D h) (-(n+1)).toNat).suspend.sec (D.proj z)
  delta_cyl : ∀ w t z, delta.map (atWord (obj D B) _ w (cylinder D B (t,z))) =
    (stage (localObj D h) (-(n+1)).toNat).latitude
      (unitInterval.symm t,atWord (localObj D h) _ w (piece D h z))
  iso : degree O (localObj D h) E n ≃+ layer O E (change D h) n
  j : ∀ x, iso (restriction O P E res n x) = toLayer O P L E (change D h) n x
  k : ∀ x, connecting O P E (change D h) n (iso x) =
    pull O P (stage E (n+1).toNat) delta
      (align O L (localObj D h) E _ _ _ _ (indices n) x)

def layers : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X : TopCat.{u}} (D E : Sectioned X) {A B : Set X} (h : A ⊆ B) (n : ℤ),
      Nonempty (Comparison O P L D E h n)

end IndexGeometry.TOP08.SectionModel

namespace IndexGeometry.TOP08.SectionModel
open ThomFamily
universe u

/-- A homotopy on the old stage lifts through the double mapping cylinder.
Z is the entire pulled back boundary including parameters, with no injectivity
condition on the attaching map a. -/
def attachment : Prop :=
  ∀ {X Z U V : TopCat.{u}} (E : Sectioned X)
    (a : C(Z,U)) (b : C(Z,V)) (r : C(U,X)) (s : C(V,X))
    (A : Set Z) (G : C(I × U,E.total)) (f : C(V,E.total)) (H : C(I × Z,E.total)),
    (∀ z, r (a z) = s (b z)) →
    (∀ t u, E.proj (G (t,u)) = r u) → (∀ v, E.proj (f v) = s v) →
    (∀ t z, E.proj (H (t,z)) = r (a z)) →
    (∀ z, H (0,z) = f (b z)) → (∀ z, H (1,z) = G (0,a z)) →
    (∀ t z, z ∈ A → H (t,z) = E.sec (r (a z))) →
    (∀ t z, z ∈ A → G (t,a z) = E.sec (r (a z))) →
    ∃ K : C(I × I × Z,E.total), (∀ i z, K (0,i,z) = H (i,z)) ∧
      (∀ t z, K (t,0,z) = f (b z)) ∧ (∀ t z, K (t,1,z) = G (t,a z)) ∧
      (∀ t i z, E.proj (K (t,i,z)) = r (a z)) ∧
      ∀ t i z, z ∈ A → K (t,i,z) = E.sec (r (a z))
end IndexGeometry.TOP08.SectionModel
