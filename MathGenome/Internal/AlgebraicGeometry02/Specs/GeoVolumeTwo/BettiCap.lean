import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiSupports

noncomputable section
open CategoryTheory P202Specs P202Specs.RelativeSingularChains
open P202Specs.RelativeCupProduct
open scoped TensorProduct
namespace GeoVolumeTwo.Betti.Cap

/-- The left set is the support, the right set the compactification boundary. -/
abbrev Data := TwoSubspaces.{0}
def Good (D : Data) : Prop :=
  CompactSpace D.space ∧ T2Space D.space ∧ IsClosed D.left ∧ IsClosed D.right ∧ Compatible D

abbrev co (D : Data) : Pair := ⟨D.space,D.leftᶜ⟩
abbrev out (D : Data) : Pair := ⟨TopCat.of D.left,Subtype.val ⁻¹' D.right⟩
abbrev Operation := ∀ D : Data, Good D → ∀ (p : ℕ) (j : ℤ),
  HC (co D) p →ₗ[ℚ] H D.rightPair j →ₗ[ℚ] H (out D) (j-p)

/-- Allow either open or closed support neighborhoods. The boundary is
thickened independently, so the two relative sets in the mixed cap are open. -/
structure Window (D : Data) where
  U : Set D.space
  V : Set D.space
  inside : D.left ⊆ interior U
  boundary : D.right ⊆ V
  opened : IsOpen V

variable {D E : Data}

abbrev large (W : Window D) : Pair := ⟨D.space,D.leftᶜ ∪ W.V⟩
abbrev localData (W : Window D) : Data :=
  ⟨TopCat.of W.U,Subtype.val ⁻¹' D.leftᶜ,Subtype.val ⁻¹' W.V⟩

def expand (W : Window D) : D.rightPair ⟶ large W :=
  ⟨𝟙 _,fun _ h => Or.inr (W.boundary h)⟩
def exc (W : Window D) : (localData W).unionPair ⟶ large W :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
def restrict (W : Window D) : (localData W).leftPair ⟶ co D :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
def inc (W : Window D) : out D ⟶ (localData W).rightPair :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val,interior_subset (W.inside x.property)⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ h => W.boundary h⟩

def formula (M : Mixed.{0}) (c : Operation) : Prop :=
  ∀ D h (W : Window D), Excisive (localData W) ∧
    ∀ j : ℤ, Function.Bijective (push (exc W) j) ∧
    ∀ (e : Excisive (localData W)) (p : ℕ) a x y, push (exc W) j y = push (expand W) j x →
      push (inc W) (j-p) (c D h p j a x) =
        M.cap (localData W) e p j (pull (restrict W) p a) y

structure Map (D E : Data) where
  f : D.rightPair ⟶ E.rightPair
  support : ∀ x, x ∈ D.left ↔ f.map x ∈ E.left

def Map.back (g : Map D E) : co D ⟶ co E :=
  ⟨g.f.map,fun x h k => h ((g.support x).mpr k)⟩
def Map.onSupport (g : Map D E) : out D ⟶ out E :=
  ⟨TopCat.ofHom ⟨fun x => ⟨g.f.map x.val,(g.support _).mp x.property⟩,
    (g.f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ h => g.f.mapsTo h⟩

/-- Includes proper maps extending to compact pairs, and open restriction
by the identity map with enlarged boundary. -/
def natural (c : Operation) : Prop :=
  ∀ D E h k (g : Map D E) (p : ℕ) (j : ℤ) a x,
    push g.onSupport (j-p) (c D h p j (pull g.back p a) x) =
      c E k p j a (push g.f j x)

def includeSupport (D : Data) : out D ⟶ D.rightPair :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩

def forgetLaw (c : Operation) : Prop :=
  ∀ (A : CapProducts.PairProducts.{0,0} ℚ) D h (p : ℕ) (j : ℤ) a x,
    push (includeSupport D) (j-p) (c D h p j a x) =
      A.absolute D.rightPair p j (forget ℚ (co D) p a ⊗ₜ[ℚ] x)

abbrev onF (D : Data) (G : Set D.space) : Data :=
  ⟨(out D).space,Subtype.val ⁻¹' G,(out D).subspace⟩
abbrev both (D : Data) (G : Set D.space) : Data :=
  ⟨D.space,(D.leftᶜ ∪ Gᶜ)ᶜ,D.right⟩
abbrev other (D : Data) (G : Set D.space) : Data := ⟨D.space,G,D.right⟩
abbrev complements (D : Data) (G : Set D.space) : Data := ⟨D.space,D.leftᶜ,Gᶜ⟩
def toOther (D : Data) (G : Set D.space) : co (onF D G) ⟶ co (other D G) :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
def toBoth (D : Data) (G : Set D.space) : co (both D G) ⟶ (complements D G).unionPair :=
  ⟨𝟙 _, fun _ h => not_not.mp h⟩
def flatten (D : Data) (G : Set D.space) : out (onF D G) ⟶ out (both D G) :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,fun h => h.elim (fun a => a x.val.property)
    (fun b => b x.property)⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ h => h⟩

def iterate (c : Operation) : Prop :=
  ∀ (C : RelativeCup.{0}) (D : Data) (G : Set D.space), IsClosed G →
    ∀ h k l, Excisive (complements D G) ∧
    ∀ e (p q : ℕ) (j : ℤ) a b x,
      HEq (c (both D G) l (p+q) j
        (pull (toBoth D G) (p+q) (C.cup (complements D G) e p q a b)) x)
        (push (flatten D G) (j-p-q) (c (onF D G) k q (j-p)
          (pull (toOther D G) q b) (c D h p j a x)))

/-- Local zero locus calculation. Take the chart domain to be a compact disk
with its boundary, and Z the origin in the target, or use a tuple of equations. -/
def chart (M : Mixed.{0}) (c : Operation) : Prop :=
  ∀ (D : Data) h (Y : TopCat.{0}) (Z : Set Y) (t : D.space ⟶ Y)
    (ht : D.left = t ⁻¹' Z) (W : Window D) (e : Excisive (localData W))
    (p : ℕ) (j : ℤ) (a : HC ⟨Y,Zᶜ⟩ p) x y, push (exc W) j y = push (expand W) j x →
    let f : co D ⟶ (⟨Y,Zᶜ⟩ : Pair) := ⟨t,by intro x hx hz; apply hx; rw [ht]; exact hz⟩
    push (inc W) (j-p) (c D h p j (pull f p a) x) =
      M.cap (localData W) e p j (pull (restrict W ≫ f) p a) y

/-- On a transverse disk whose boundary avoids the zero set, the image of
the supported answer is the ordinary relative cap with the local class.
For a single zero the image determines the answer by retraction to the point. -/
def disk (c : Operation) : Prop :=
  ∀ (D : Data) h (hd : Disjoint D.left D.right)
    (A : CapProducts.PairProducts.{0,0} ℚ) (p : ℕ) (j : ℤ) (a : HC (co D) p) x,
    let i : out D ⟶ (⟨D.space,∅⟩ : Pair) :=
      ⟨(includeSupport D).map,fun z hz => (Set.disjoint_left.mp hd z.property hz).elim⟩
    let f : D.rightPair ⟶ co D := ⟨𝟙 _,fun _ hb ha => Set.disjoint_left.mp hd ha hb⟩
    push i (j-p) (c D h p j a x) =
      HomologicalComplex.homologyMap
        (RelativeSingularChains.projection (SingularChains.ordinaryFunctor ℚ ℚ) ⟨D.space,∅⟩)
        (j-p) (A.relative (co D) p j (a ⊗ₜ[ℚ] push f j x))

def construction : Prop :=
  Nonempty Mixed.{0} ∧ ∀ M : Mixed.{0}, ∃! c : Operation,
    formula M c ∧ natural c ∧ forgetLaw c ∧ iterate c ∧ chart M c ∧ disk c

end GeoVolumeTwo.Betti.Cap
