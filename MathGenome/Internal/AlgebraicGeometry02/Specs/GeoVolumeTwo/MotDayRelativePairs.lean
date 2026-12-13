import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionSection
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRelativeInterpolation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Mot SSet Mot.SmallCategories MotYonedaFree MotYonedaFree.Transport Operations Mot.Day Transitions
variable {n : SimplexCategory} {i j k : Index n} {A B D : SSet.{v}}
abbrev proposals (p : A ⟶ B) := fiberProduct p (evalAt B 1 1)
abbrev direct (p : A ⟶ B) := second p (evalAt B 1 1) ≫ evalAt B 1 0

def line (p : i ≤ j) : ⦋1⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun a => if a = 0 then i else j,by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | exact p | exact le_rfl | exact (by contradiction)⟩

abbrev testMap {A B D : SSet.{v}} (f : A ⟶ B) (P : Vertex (Mapping B D) → Prop) :=
  (fullPart (Mapping B D) P).ι ≫ (MonoidalClosed.pre f).app D

def allowed (G : SymmetricMonoidal.{v}) (D : SSet.{v}) (r : ℕ)
    (x : Vertex (Mapping (value G.val r) D)) : Prop :=
  Linear.{u,v} (chart G r ≫ unname x)

abbrev bundle (f : A ⟶ B) (P : Vertex (Mapping B D) → Prop) :=
  proposals (Core.induced (testMap f P))

abbrev readAction (f : A ⟶ B) (P : Vertex (Mapping B D) → Prop) :=
  first (Core.induced (testMap f P)) (evalAt _ 1 1) ≫ Core.induced (fullPart _ P).ι

abbrev Cube (i j k : Index n) := Core.flags.{v} j k ⊗ Δ[1] ≅ Core.flags i k

def Coordinates (C : Cube.{v} i j k) : Prop :=
  ∀ (m : SimplexCategory) (s : (Core.flags.{v} j k).obj (op m))
    (t : (Δ[1] : SSet.{v}).obj (op m)) (a : Index m),
    (C.hom.app _ (s,t)).down.val a =
      insert i {x | x ∈ s.down.val a ∧ (x ≠ j ∨ stdSimplex.asOrderHom t a = 1)}

def Expected.flagCube : Prop :=
  ∀ {n : SimplexCategory} (i j k : Index n), i.val + 1 = j.val → j < k →
    ∃ C : Cube.{v} i j k, Coordinates C ∧
      ∀ (m : SimplexCategory) (s : (Core.flags.{v} j k).obj (op m)) (a : Index m),
        ((ι₁ ≫ C.hom).app _ s).down.val a = insert i (s.down.val a) ∧
        ((ι₀ ≫ C.hom).app _ s).down.val a = insert i (s.down.val a \ {j})

def Reads (X : cell.{v} n) (i j : Index n)
    (d : Core.flags i j ⟶ (core (Mapping (X.ob i).val (X.ob j).val)).toSSet) : Prop :=
  ∀ (m : SimplexCategory) (s : (Core.flags.{v} i j).obj (op m)),
    (d.app _ s).val = Core.encode (X.act i j m _ s.down.property)

def Paired (X : cell.{v} n) (C : Cube.{v} i j k)
    {f : A ⟶ B} {P : Vertex (Mapping B D) → Prop}
    (a : Core.flags j k ⟶ bundle f P) : Prop :=
  ∃ (s : (X.ob i).val = A) (t : (X.ob j).val = B) (u : (X.ob k).val = D)
    (d : Core.flags j k ⟶ (core (Mapping (X.ob j).val (X.ob k).val)).toSSet)
    (e : Core.flags i k ⟶ (core (Mapping (X.ob i).val (X.ob k).val)).toSSet),
    Reads X j k d ∧ Reads X i k e ∧
    a ≫ readAction f P = d ≫ eqToHom (congrArg (fun Y => (core Y).toSSet) (congrArg₂ Mapping t u)) ∧
    a ≫ second _ _ = curry ((β_ _ _).hom ≫ C.hom ≫ e ≫
      eqToHom (congrArg (fun Y => (core Y).toSSet) (congrArg₂ Mapping s u))) ∧
    a ≫ direct _ = ι₀ ≫ C.hom ≫ e ≫
      eqToHom (congrArg (fun Y => (core Y).toSSet) (congrArg₂ Mapping s u))

abbrev arityEdge {r l : ℕ} (φ : Fin r → Option (Fin l)) : base.{v} _⦋1⦌ :=
  (nerve.edgeMk (x := (⟨r⟩ : PointedArity.{v+1})) (y := ⟨l⟩) φ).edge

def Expected.pairedFlags : Prop :=
  ∀ {n : SimplexCategory} {i j k : Index n}
    {T : SSet.{v+1}} {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
    {b : T ⟶ strong F E}
    (hc : Compatible.{u,v} E)
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) J f)
    (r : ℕ) (hy : CategoricalEquivalence (Operations.restriction.{u,v} f (value E.val 1) r))
    (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (p : i ≤ j) (q : j ≤ k)
    (l : line p ≫ t = SimplexCategory.δ 2) (m : line q ≫ t = SimplexCategory.δ 0)
    (o : line (p.trans q) ≫ t = SimplexCategory.δ 1)
    (a : base.map (line p).op x = (arityEdge (some : Fin r → Option (Fin r))))
    (c : base.map (line q).op x = (arityEdge (collapse r)))
    (e : base.map (line (p.trans q)).op x = (arityEdge (collapse r)))
    (adj : i.val + 1 = j.val) (lt : j < k) (C : Cube.{v} i j k), Coordinates C →
    ∃ w : value F.val r ⟶ value G.val r,
      Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) J (some : Fin r → Option (Fin r))) w ∧
      Mot.Kan.Trivial (direct (Core.induced (testMap w (allowed.{u,v} G (value E.val 1) r)))) ∧
      ∀ h, Family.{u,v} J b h →
        ∃ d : Core.flags j k ⟶ bundle w (allowed.{u,v} G (value E.val 1) r),
          Paired (tile h x t z) C d

def Expected.extendPairs : Prop :=
  ∀ {U A B D : SSet.{v}} {f : A ⟶ B} {P : Vertex (Mapping B D) → Prop},
    Mot.Kan.Trivial (direct (Core.induced (testMap f P))) →
    ∀ (S : U.Subcomplex) (a b : U ⟶ bundle f P)
      (K : (S : SSet) ⊗ Δ[1] ⟶ bundle f P)
      (L : U ⊗ Δ[1] ⟶ (core (Mapping A D)).toSSet),
      ι₀ ≫ K = S.ι ≫ a → ι₁ ≫ K = S.ι ≫ b →
      ι₀ ≫ L = a ≫ direct _ → ι₁ ≫ L = b ≫ direct _ →
      (S.ι ▷ _) ≫ L = K ≫ direct _ →
      ∃ H : U ⊗ Δ[1] ⟶ bundle f P, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
        (S.ι ▷ _) ≫ H = K ∧ H ≫ direct _ = L

end GeoVolumeTwo.MotDay.Restriction.Relative.Long
