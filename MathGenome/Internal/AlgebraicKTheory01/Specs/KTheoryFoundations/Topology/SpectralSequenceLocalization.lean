import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.RepresentationTheory.Rep.Iso

open CategoryTheory CategoryTheory.Limits Category Opposite
open scoped Simplicial MonoidAlgebra

namespace KTheoryFoundations.SpectralSequenceLocalization

universe u v

noncomputable section

abbrev homologicalShape (r : ℤ) : ComplexShape (ℕ × ℕ) :=
  ComplexShape.spectralSequenceNat (-r, r - 1)

abbrev FirstQuadrant (C : Type*) [Category* C] [Abelian C] :=
  SpectralSequence C homologicalShape 1

section ExactFunctor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (L : C ⥤ D) [L.PreservesZeroMorphisms] [L.PreservesHomology]

/-- Apply an exact functor to the page complexes and compare their homology
before applying it to the original transition. -/
noncomputable abbrev mapSequence {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) : SpectralSequence D c r₀ where
  page r hr := (L.mapHomologicalComplex (c r)).obj (E.page r hr)
  iso r r' pq hrr' hr :=
    ((E.page r hr).sc pq).mapHomologyIso L ≪≫ L.mapIso (E.iso r r' pq hrr' hr)

/-- The map of sequences acts on each complex by the given functor. -/
noncomputable def mapSequenceFunctor {κ : Type*} (c : ℤ → ComplexShape κ) (r₀ : ℤ) :
    SpectralSequence C c r₀ ⥤ SpectralSequence D c r₀ where
  obj := mapSequence L
  map {E E'} f :=
    { hom := fun r hr => (L.mapHomologicalComplex (c r)).map (f.hom r hr)
      comm := by
        intro r r' pq hrr' hr
        have h := ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor C (c r) pq).map (f.hom r hr)) L
        change ShortComplex.homologyMap
            (L.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor C (c r) pq).map
              (f.hom r hr))) ≫ _ ≫ L.map (E'.iso r r' pq hrr' hr).hom =
          (_ ≫ L.map (E.iso r r' pq hrr' hr).hom) ≫ L.map ((f.hom r').f pq)
        erw [← Category.assoc, h, Category.assoc, ← L.map_comp]
        change _ ≫ L.map (HomologicalComplex.homologyMap (f.hom r hr) pq ≫
          (E'.iso r r' pq hrr' hr).hom) = _
        erw [f.comm r r' pq hrr' hr, L.map_comp]
        exact (Category.assoc (((E.page r hr).sc pq).mapHomologyIso L).hom
          (L.map (E.iso r r' pq hrr' hr).hom) (L.map ((f.hom r').f pq))).symm }
  map_id E := by apply SpectralSequence.hom_ext; intro r hr; exact (L.mapHomologicalComplex (c r)).map_id _
  map_comp f g := by apply SpectralSequence.hom_ext; intro r hr; exact (L.mapHomologicalComplex (c r)).map_comp _ _

end ExactFunctor

section Modules

variable {R : Type u} [CommRing R] [Small.{v} R]

abbrev localize (D : Submonoid R) := ModuleCat.localizedModuleFunctor.{v} D

abbrev localizeSequence (D : Submonoid R) (E : FirstQuadrant (ModuleCat.{v} R)) :=
  mapSequence (localize D) E

/-- Each localized morphism uses the map of the original page complex. -/
def MapsLocalizedPages : Prop :=
  ∀ {R : Type u} [CommRing R] [Small.{v} R],
  ∀ (D : Submonoid R) {E E' : FirstQuadrant (ModuleCat.{v} R)} (f : E ⟶ E'),
    ∃ g : localizeSequence D E ⟶ localizeSequence D E',
      ∀ r hr, g.hom r hr = ((localize D).mapHomologicalComplex _).map (f.hom r hr)

/-- A localized E² isomorphism gives isomorphisms on all subsequent localized pages. -/
def PagesIsoFromTwo : Prop :=
  ∀ {R : Type u} [CommRing R] [Small.{v} R],
  ∀ (D : Submonoid R) {E E' : FirstQuadrant (ModuleCat.{v} R)} (f : E ⟶ E'),
    (∀ pq, IsIso ((localize D).map ((f.hom 2 (by decide)).f pq))) →
    ∀ (r : ℤ) (hr : 2 ≤ r) pq,
      IsIso ((localize D).map ((f.hom r (by omega)).f pq))

variable {H K : ModuleCat.{v} R}

/-- Level zero is bottom, and column p has quotient F(p+1) / F(p). -/
structure FiniteFiltration (H : ModuleCat.{v} R) (n : ℕ) where
  level : ℕ → Submodule R H
  mono : Monotone level
  bottom : level 0 = ⊥
  top : level (n + 1) = ⊤

abbrev levelModule (P : Submodule R H) : ModuleCat.{v} R := ModuleCat.of R P

abbrev step {n : ℕ} (F : FiniteFiltration H n) (p : ℕ) :
    levelModule (F.level p) ⟶ levelModule (F.level (p + 1)) :=
  ModuleCat.ofHom (Submodule.inclusion (F.mono (Nat.le_succ p)))

abbrev graded {n : ℕ} (F : FiniteFiltration H n) (p : ℕ) := cokernel (step F p)

abbrev atLevel {n : ℕ} {F : FiniteFiltration H n} {G : FiniteFiltration K n}
    (f : H ⟶ K) (hf : ∀ p x, x ∈ F.level p → f x ∈ G.level p) (p : ℕ) :
    levelModule (F.level p) ⟶ levelModule (G.level p) :=
  ModuleCat.ofHom ((f.hom.comp (F.level p).subtype).codRestrict _ (fun x => hf p x x.property))

/-- The graded map is induced by the given map on the abutments. -/
noncomputable def gradedMap {n : ℕ} {F : FiniteFiltration H n} {G : FiniteFiltration K n}
    (f : H ⟶ K) (hf : ∀ p x, x ∈ F.level p → f x ∈ G.level p) (p : ℕ) :
    graded F p ⟶ graded G p :=
  cokernel.map (step F p) (step G p) (atLevel f hf p) (atLevel f hf (p + 1)) rfl

/-- The localized graded is the quotient by the image of the localized inclusion.
The equation fixes the map on the actual quotient projection. -/
def LocalizedGradedQuotient : Prop :=
  ∀ {R : Type u} [CommRing R] [Small.{v} R],
  ∀ (D : Submonoid R) (H : ModuleCat.{v} R) (n : ℕ) (F : FiniteFiltration H n) (p : ℕ),
    let i := (localize D).map (step F p)
    ∃ e : (localize D).obj (graded F p) ≅
        ModuleCat.of (Localization D) (_ ⧸ LinearMap.range i.hom),
      (localize D).map (cokernel.π (step F p)) ≫ e.hom =
        ModuleCat.ofHom (LinearMap.range i.hom).mkQ

/-- The stable comparison uses unlocalized gradeds and the original filtered
map in total degree n, at one common stable page for each bidegree. -/
def StableCompatibility {n : ℕ} {E E' : FirstQuadrant (ModuleCat.{v} R)} (a : E ⟶ E')
    {F : FiniteFiltration H n} {G : FiniteFiltration K n}
    (f : H ⟶ K) (hf : ∀ p x, x ∈ F.level p → f x ∈ G.level p) : Prop :=
  ∀ p ≤ n, ∃ (r : ℤ) (hr : 2 ≤ r)
    (e : (E.page r (by omega)).X (p, n - p) ≅ graded F p)
    (e' : (E'.page r (by omega)).X (p, n - p) ≅ graded G p),
    (a.hom r (by omega)).f (p, n - p) ≫ e'.hom = e.hom ≫ gradedMap f hf p

def LocalizedAbutmentIso : Prop :=
  ∀ {R : Type u} [CommRing R] [Small.{v} R],
  ∀ (D : Submonoid R) {E E' : FirstQuadrant (ModuleCat.{v} R)} (a : E ⟶ E')
    (n : ℕ) (H K : ModuleCat.{v} R) (F : FiniteFiltration H n) (G : FiniteFiltration K n)
    (f : H ⟶ K) (hf : ∀ p x, x ∈ F.level p → f x ∈ G.level p),
    StableCompatibility a f hf →
    (∀ pq, IsIso ((localize D).map ((a.hom 2 (by decide)).f pq))) →
    IsIso ((localize D).map f)

/-- For a source concentrated in column zero, positive columns only require
vanishing of the localized target E². -/
def ColumnZeroAbutmentIso : Prop :=
  ∀ {R : Type u} [CommRing R] [Small.{v} R],
  ∀ (D : Submonoid R) {E E' : FirstQuadrant (ModuleCat.{v} R)} (a : E ⟶ E')
    (n : ℕ) (H K : ModuleCat.{v} R) (F : FiniteFiltration H n) (G : FiniteFiltration K n)
    (f : H ⟶ K) (hf : ∀ p x, x ∈ F.level p → f x ∈ G.level p),
    StableCompatibility a f hf →
    (∀ p q : ℕ, 0 < p → IsZero ((E.page 2 (by decide)).X (p, q))) →
    (∀ p q : ℕ, 0 < p → IsZero ((localizeSequence D E').page 2 (by decide) |>.X (p, q))) →
    (∀ q : ℕ, IsIso ((localize D).map ((a.hom 2 (by decide)).f (0, q)))) →
    IsIso ((localize D).map f)

def LocalizedDirectSum : Prop :=
  ∀ {R : Type u} [CommRing R] [Small.{v} R],
  ∀ (D : Submonoid R) (ι : Type v) (A : ι → ModuleCat.{v} R),
    ∃ e : (∐ fun i => (localize D).obj (A i)) ≅ (localize D).obj (∐ A),
      ∀ i, Sigma.ι (fun j => (localize D).obj (A j)) i ≫ e.hom =
        (localize D).map (Sigma.ι A i)

end Modules

section Action

variable (k : Type u) (M : Type v) [CommRing k] [CommMonoid M]

abbrev monomials : Submonoid k[M] := MonoidHom.mrange (MonoidAlgebra.of k M)

abbrev restrictMonoidAlgebra :=
  ModuleCat.restrictScalars.{max u v} (algebraMap k k[M])

/-- The underlying natural comparison is a spectral-sequence isomorphism, and
monomial multiplication induces the supplied action. -/
def MonoidAlgebraSequence : Prop :=
  ∀ (k : Type u) (M : Type v) [CommRing k] [CommMonoid M],
  ∃ (F : Action (FirstQuadrant (ModuleCat.{max u v} k)) M ⥤
      FirstQuadrant (ModuleCat.{max u v} k[M]))
    (e : F ⋙ mapSequenceFunctor (restrictMonoidAlgebra k M) homologicalShape 1 ≅
      Action.forget _ M),
    ∀ (E : Action (FirstQuadrant (ModuleCat.{max u v} k)) M) m r hr pq
      (x : ((F.obj E).page r hr).X pq),
      ((e.hom.app E).hom r hr).f pq (MonoidAlgebra.of k M m • x) =
        (((E.ρ m).asHom.hom r hr).f pq) (((e.hom.app E).hom r hr).f pq x)

end Action

section Nerve

variable {C : Type u} [SmallCategory C] {R : Type v} [Ring R]
  (A : ModuleCat.{u} R) {o : C}

/-- The constant-coefficient simplicial module of the actual nerve. -/
noncomputable abbrev nerveModule : SimplicialObject (ModuleCat.{u} R) :=
  nerve C ⋙ (sigmaConst.obj A)

noncomputable abbrev nerveRow : ChainComplex (ModuleCat.{u} R) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (nerveModule (C := C) A)

/-- The augmentation sums the coefficients at all vertices. -/
noncomputable def nerveAugmented : SimplicialObject.Augmented (ModuleCat.{u} R) :=
  (nerveModule (C := C) A).augment A (Sigma.desc fun _ => 𝟙 A) (by
    intro i g₁ g₂
    apply Sigma.hom_ext
    intro s
    simp [nerveModule, sigmaConst])

noncomputable abbrev initialVertexMap : (ChainComplex.single₀ (ModuleCat.{u} R)).obj A ⟶
    nerveRow (C := C) A :=
  (ChainComplex.fromSingle₀Equiv _ _).symm
    (Sigma.ι (fun _ : ComposableArrows C 0 => A) (ComposableArrows.mk₀ o))

/-- The contraction prepends the unique arrow from the initial vertex. -/
def InitialNerveContraction : Prop :=
  ∀ {C : Type u} [SmallCategory C] {R : Type v} [Ring R]
    (A : ModuleCat.{u} R) {o : C} (ho : IsInitial o),
    ∃ ed : (nerveAugmented (C := C) A).ExtraDegeneracy,
      ed.s' = Sigma.ι (fun _ : ComposableArrows C 0 => A) (ComposableArrows.mk₀ o) ∧
      (∀ n (s : ComposableArrows C n),
        Sigma.ι (fun _ : ComposableArrows C n => A) s ≫ ed.s n =
          Sigma.ι (fun _ : ComposableArrows C (n + 1) => A) (s.precomp (ho.to s.left))) ∧
      IsIso (HomologicalComplex.homologyMap (initialVertexMap (o := o) A) 0) ∧
      ∀ n : ℕ, 0 < n → IsZero ((nerveRow (C := C) A).homology n)

end Nerve

end

end KTheoryFoundations.SpectralSequenceLocalization
