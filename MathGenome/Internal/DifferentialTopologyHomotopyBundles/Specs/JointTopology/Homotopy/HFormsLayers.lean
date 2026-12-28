import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimplices
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimpCochain

noncomputable section
open CategoryTheory Opposite SSet SSet.relativeCellComplexOfMono
open scoped Simplicial
namespace JointTopology.Homotopy.Layers
open PL SimpCochain
universe u
variable {X Y : SSet.{u}} {S : SimplexSystem}

abbrev Forms (P : PolynomialForms.{u} S) (q : ℕ) (K : SSet.{u}) :=
  ↥((P.obj K).A.grade q)

def fp (P : PolynomialForms.{u} S) (q : ℕ) (f : X ⟶ Y) :
    Forms P q Y →ₗ[ℚ] Forms P q X where
  toFun a := ⟨(P.pull f).toAlgHom a.val, (P.pull f).graded a.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

abbrev absSub (K : SSet.{u}) : K.Subcomplex := ⊥

def normalized (q : ℕ) (K : SSet.{u}) : Submodule ℚ (C (absSub K) q) where
  carrier := {a | Normal (absSub K) a}
  zero_mem' := by intro x _; rfl
  add_mem' := by
    intro a b ha hb x h
    exact (congrArg₂ (· + ·) (ha x h) (hb x h)).trans (zero_add _)
  smul_mem' := by
    intro r a ha x h
    exact (congrArg (r • ·) (ha x h)).trans (smul_zero _)

abbrev NC (q : ℕ) (K : SSet.{u}) := ↥(normalized q K)

def cp (q : ℕ) (f : X ⟶ Y) : NC q Y →ₗ[ℚ] NC q X where
  toFun a := ⟨⟨a.val.val ∘ f.app _, fun _ h => False.elim h⟩,
    fun _ h => a.property _ (degenerate_app_apply h f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Stage 0 is the image of i. Stage m+1 adds all cells through dimension m.
The middle conjunct describes the kernel by its canonical linear projections.
The final conjunct gives the inverse limit by its degreewise universal property. -/
def Tower (F : SSet.{u} → Type u) [∀ K, AddCommGroup (F K)] [∀ K, Module ℚ (F K)]
    (p : ∀ {A B : SSet.{u}}, (A ⟶ B) → F B →ₗ[ℚ] F A) : Prop :=
  ∀ {L K : SSet.{u}} (i : L ⟶ K) [Mono i],
    Function.Surjective (p i) ∧
    (∀ m : ℕ, Function.Surjective (p (r i m)) ∧
      (∀ a, p (r i m) a = 0 → ∀ c : Cell i m,
        p (boundary m).ι (p (c.ιSigmaStdSimplex ≫ b i m) a) = 0) ∧
      ∀ z : Cell i m → F Δ[m], (∀ c, p (boundary m).ι (z c) = 0) →
        ∃! a, p (r i m) a = 0 ∧ ∀ c, p (c.ιSigmaStdSimplex ≫ b i m) a = z c) ∧
    ((∀ a : F K, ∀ m, p (r i m) (p (skeletonOfMono i (m+1)).ι a) =
      p (skeletonOfMono i m).ι a) ∧
    ∀ z : ∀ m, F (skeletonOfMono i m), (∀ m, p (r i m) (z (m+1)) = z m) →
      ∃! a : F K, ∀ m, p (skeletonOfMono i m).ι a = z m)

def formTower : Prop := ∀ {T : SimplexSystem} (P : PolynomialForms.{u} T) (q : ℕ),
  Tower (Forms P q) (fp P q)

def cochainTower : Prop := (∀ q, Tower.{u} (NC q) (cp q)) ∧
  (∀ (K : SSet.{u}) (q : ℕ) (a : NC q K),
    Normal (absSub K) ((complex (absSub K)).d q (q+1) a.val)) ∧
  ∀ {A B : SSet.{u}} (f : A ⟶ B), ∃ g : complex (absSub B) ⟶ complex (absSub A),
    ∀ q (a : NC q B), g.f q a.val = (cp q f a).val

end JointTopology.Homotopy.Layers
