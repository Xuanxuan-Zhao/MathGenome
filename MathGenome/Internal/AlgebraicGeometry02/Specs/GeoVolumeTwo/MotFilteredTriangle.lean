import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.FilteredTriangle
open SSet

variable {K : SSet.{u+1}} {A : K ⟶ Spaces.{u}} {X Y : Vertex Spaces.{u}}
abbrev Leg (A : K ⟶ Spaces.{u}) (X : Vertex Spaces.{u}) :=
  MappingCore.Prism (𝟙_ SSet) A (SSet.const X)

abbrev Cell (K : SSet.{u+1}) := K ⊗ (Δ[1] ⊗ 𝟙_ SSet)
abbrev tick {n : SimplexCategory} (z : (Cell K).obj (op n)) :=
  (stdSimplex.objEquiv z.2.1).toOrderHom

def SameAfter {B : SSet.{u}} (H : Leg A X) (p : Diagram.objectSpace X ⟶ B)
    (G : Leg A Y) (q : Diagram.objectSpace Y ⟶ B) : Prop :=
  ∀ {n : SimplexCategory} (z : (Cell K).obj (op n)) {a b : Index n}
    {m : SimplexCategory} {s : Flag n m} (d : Admissible a b s),
    tick z a = 0 → tick z b = 1 →
    ∃ (f : ((A.app _ z.1).ob a).val.obj (op m) → (Diagram.objectSpace X).obj (op m))
      (g : ((A.app _ z.1).ob a).val.obj (op m) → (Diagram.objectSpace Y).obj (op m)),
      HEq f (run ((H.val.app _ z).act a b m s d)) ∧
      HEq g (run ((G.val.app _ z).act a b m s d)) ∧
      ∀ x, p.app _ (f x) = q.app _ (g x)

def Post (H : Leg A X) (p : Diagram.objectSpace X ⟶ Diagram.objectSpace Y)
    (G : Leg A Y) : Prop := SameAfter H p G (𝟙 _)

abbrev Obj (x : Vertex Spaces.{u}) := Diagram.objectSpace x

def action {x y : Vertex Spaces.{u}} (e : SSet.Edge x y) : Obj x ⟶ Obj y :=
  let E : CoherentSimplex SSet.KanComplex false ⦋1⦌ := e.edge
  let a : (E.ob 0).val = Obj x := congrArg Obj e.src_eq
  let b : (E.ob 1).val = Obj y := congrArg Obj e.tgt_eq
  eqToHom a.symm ≫ lift (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _) ≫
    E.act 0 1 ⦋0⦌ (fun _ => Set.univ) (by
      refine ⟨monotone_const, fun t => ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩⟩
      intro z _
      exact ⟨Fin.zero_le _, Fin.le_last _⟩) ≫ eqToHom b

/-- The path from the long side to the composite of the short sides. -/
def track (T : CoherentSimplex SSet.KanComplex.{u} false ⦋2⦌)
    (x : Vertex (T.ob 0).val) : Δ[1] ⟶ (T.ob 2).val :=
  lift (𝟙 _) (SSet.const x) ≫
    T.act 0 2 ⦋1⦌ (fun t => {z | z = 0 ∨ z = 2 ∨ 0 < t}) (by
      refine ⟨fun i j h z hz => ?_, fun t => ⟨Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩⟩
      · exact hz.imp_right fun g => g.imp_right fun l => l.trans_le h
      · intro z _
        exact ⟨Fin.zero_le _, Fin.le_last _⟩)

def side (T : K ⊗ Δ[2] ⟶ Spaces.{u}) (i : Fin 3) : Cell K ⟶ Spaces.{u} :=
  (K ◁ (fst _ _ ≫ stdSimplex.δ i)) ≫ T

def vertical (j : Vertex K) : (Cell K) _⦋1⦌ :=
  (K.σ 0 j,stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),PUnit.unit)

def marked (T : K ⊗ Δ[2] ⟶ Spaces.{u}) (j : Vertex K) : Spaces.{u} _⦋2⦌ :=
  T.app _ ((SSet.const (X := Δ[2]) j).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)),
    stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))

def Expected.triangle : Prop :=
  ∀ {K : SSet.{u+1}}, Small.{u} K.N → ∀ {A : K ⟶ Spaces.{u}} {X Y : Vertex Spaces.{u}}
    (T : K ⊗ Δ[2] ⟶ Spaces.{u}) (h : Edge X Y) (H : Leg A X) (G : Leg A Y),
    H.val = side T 2 → G.val = side T 1 →
    side T 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm h.edge →
    ∀ (j : Vertex K) (x : Vertex (Obj (A.app _ j))),
    ∃ (Z : Vertex Spaces.{u}) (e : Obj Z = Mapping Δ[1] (Obj Y)) (R : Leg A Z),
      Post R (eqToHom e ≫ evalAt _ 1 0) G ∧
      SameAfter R (eqToHom e ≫ evalAt _ 1 1) H (action h) ∧
      ∃ (v : Edge (A.app _ j) Z) (r : Vertex ((marked T j).ob 0).val)
        (p : Δ[1] ⟶ Obj Y), v.edge = R.val.app _ (vertical j) ∧
        HEq r x ∧ HEq p (track (marked T j) r) ∧
        (action v ≫ eqToHom e).app _ x = Named p

end GeoVolumeTwo.Mot.FilteredTriangle
