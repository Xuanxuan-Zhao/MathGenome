import MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.MultiplicativePages

/-! Cohomological pages for the bounded filtration argument in GEO13-D01-A06.
The indices of the library pages are filtration and total degree. Thus
`(p,n) ↦ (p+r,n+1)` in these coordinates is `(p,q) ↦ (p+r,q+1-r)`
when `n = p+q`. Degreewise bounds allow the finite-range argument in each
total degree. Pairings can have three different filtered cochain complexes. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier reindex sign)

universe u v

namespace JointGeometry.FilteredPages.Specs

/-- Every decreasing filtered cochain complex has its quotient pages, their
differentials on representatives, and the canonical first and successive
page identifications. -/
def Pages : Prop := F04Specs.FullStatement.{v,u}

/-- Filtered cochain maps induce page maps, compatible with identities,
composition, differentials and passage to cohomology. -/
def Naturality : Prop := F06Specs.FullStatement.{v,u}

/-- The actual page quotients stabilize to the graded pieces of the image
filtration on cohomology, with natural identifications on closed classes. -/
def Convergence : Prop := S01Specs.FullStatement.{v,u}

open FiniteFiltrationConvergence in
/-- When the filtration bounds are uniform in cochain degree, all bidegrees
have stabilized by the same page. The stable identification is induced by
sending closed representatives to their classes in the image filtration. -/
def BoundedConvergence : Prop := ∀ {A : Type u} [Category.{v} A] [Abelian A]
    {K : CochainComplex A ℤ} (F : Filtration K) (a b : ℤ),
    (∀ p n, p ≤ a → F.piece p n = ⊤) →
    (∀ p n, b ≤ p → F.piece p n = ⊥) →
    ∀ (D : F03Specs.PageData F) r, max 1 (b-a) ≤ r →
    ∀ p n, Stabilized F r p n ∧ Nonempty (LimitIso F D r p n) ∧
      ∀ hr, D.differential r hr p n = 0

/-- In the internal algebra case the pairings agree with the products on
successive page cohomology and on the associated graded of total cohomology. -/
def MultiplicativeConvergence : Prop := S06Specs.FullStatement.{u,v}

variable {R : Type u} [CommRing R]
variable {K L M : CochainComplex (ModuleCat.{v} R) ℤ}

/-- A bilinear cochain pairing preserving filtration and obeying the
cochain Leibniz rule with sign given by the total degree of the first input. -/
structure FilteredPairing (F : Filtration K) (G : Filtration L) (H : Filtration M) where
  mul : ∀ n m, K.X n →ₗ[R] L.X m →ₗ[R] M.X (n+m)
  filtered : ∀ p n s m (x : K.X n) (y : L.X m),
    x ∈ carrier (F.piece p n) → y ∈ carrier (G.piece s m) →
      mul n m x y ∈ carrier (H.piece (p+s) (n+m))
  leibniz : ∀ n m (x : K.X n) (y : L.X m),
    M.d (n+m) (n+m+1) (mul n m x y) =
      (eqToHom (congrArg M.X (by omega : (n+1)+m = n+m+1)))
        (mul (n+1) m (K.d n (n+1) x) y) +
      sign (R := R) n •
        (eqToHom (congrArg M.X (by omega : n+(m+1) = n+m+1)))
          (mul n (m+1) x (L.d m (m+1) y))

abbrev object {J : CochainComplex (ModuleCat.{v} R) ℤ}
    {F : Filtration J} (D : F03Specs.PageData F) (r p n : ℤ) :=
  PageCohomology.object F D r p n

abbrev classOf {J : CochainComplex (ModuleCat.{v} R) ℤ}
    {F : Filtration J} (D : F03Specs.PageData F) (r p n : ℤ) :=
  toPage F r p n (D.containment r p n)

variable {F : Filtration K} {G : Filtration L} {H : Filtration M}

/-- The induced pairing on the actual quotient pages. The representative
equation identifies the output as the class of the cochain product. -/
structure PagePairing (P : FilteredPairing F G H)
    (D : F03Specs.PageData F) (E : F03Specs.PageData G) (I : F03Specs.PageData H) where
  mul : ∀ r (_hr : 0 ≤ r) p n s m,
    object D r p n →ₗ[R] object E r s m →ₗ[R] object I r (p+s) (n+m)
  representative : ∀ r hr p n s m
    (x : (almost F r p n : ModuleCat R)) (y : (almost G r s m : ModuleCat R)),
    ∃ z : (almost H r (p+s) (n+m) : ModuleCat R),
      (almost H r (p+s) (n+m)).arrow z =
        P.mul n m ((almost F r p n).arrow x) ((almost G r s m).arrow y) ∧
      mul r hr p n s m (classOf D r p n x) (classOf E r s m y) =
        classOf I r (p+s) (n+m) z
  leibniz : ∀ r hr p n s m (x : object D r p n) (y : object E r s m),
    I.differential r hr (p+s) (n+m) (mul r hr p n s m x y) =
      reindex (object I r) (by omega : (p+r)+s = (p+s)+r)
        (by omega : (n+1)+m = (n+m)+1)
        (mul r hr (p+r) (n+1) s m (D.differential r hr p n x) y) +
      sign (R := R) n •
      reindex (object I r) (by omega : p+(s+r) = (p+s)+r)
        (by omega : n+(m+1) = (n+m)+1)
        (mul r hr p n (s+r) (m+1) x (E.differential r hr s m y))

def Pairings : Prop := ∀ {R : Type u} [CommRing R]
    {K L M : CochainComplex (ModuleCat.{v} R) ℤ}
    {F : Filtration K} {G : Filtration L} {H : Filtration M}
    (P : FilteredPairing F G H)
    (D : F03Specs.PageData F) (E : F03Specs.PageData G) (I : F03Specs.PageData H),
    Nonempty (PagePairing P D E I)

end JointGeometry.FilteredPages.Specs
