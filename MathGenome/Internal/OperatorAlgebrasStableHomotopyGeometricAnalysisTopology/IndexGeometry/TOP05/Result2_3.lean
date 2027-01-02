import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseStableTriangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EuclideanSphereUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TwistedDualCriterion

noncomputable section
open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open JointGeometry.Spectra.Specs
open scoped OnePoint
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.Atiyah
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec DualTestSpec DiagonalSpec
open AtiyahSpec

lemma compactSuspension (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M] :
    AtiyahSpec.Suspension M := CollapseStableTriangles.susp M

/-- Both pointed homotopies use the same embedding tube and diagonal tube. -/
lemma bothTriangles {n q : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M)
    (U : SmoothManifold q .euclidean (Euclidean q))
    (hu : euclideanChart q ∈ U.smoothStructure.val)
    (j : M → Euclidean q) (hj : IsSmoothEmbedding S U j) :
    ∃ D : Tubes S j, normalSign D ∧ Continuous (coev D) ∧ Continuous (evalMap D) ∧
      coev D ∞ = ∞ ∧ evalMap D ∞ = ∞ ∧
      (∃ F G : C(OnePoint (M × Euclidean q),OnePoint (Euclidean q × M)),
        ⇑F = triangle D ∧ ⇑G = OnePoint.map Prod.swap ∧ F.HomotopicRel G {∞}) ∧
      ∃ F G : C(OnePoint (Euclidean q × NormalTotal S j),OnePoint (NormalTotal S j × Euclidean q)),
        ⇑F = TwistedSpec.composite D ∧ ⇑G = OnePoint.map (fun p => (p.2,-p.1)) ∧
          F.HomotopicRel G {∞} := by
  obtain ⟨D,h,c,e,b,r,t⟩ := Diagonal.firstTriangle S U hu j hj
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun x => (hj.1 x).1
  exact ⟨D,h,c,e,b,r,t,TwistedTriangle.secondTriangle D cj⟩

section
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X T R I : C}

set_option maxHeartbeats 1000000 in
/-- Move the inverse sphere past the final copy of X in coevaluation.
After interchange the new composite is the first twisted triangle tensored
with I, up to isomorphisms. -/
private lemma desuspend (i : R ⊗ I ≅ 𝟙_ C) (c : R ⟶ T ⊗ X) (e : X ⊗ T ⟶ R)
    (hx : IsIso (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X)) :
    ∃ d : 𝟙_ C ⟶ (T ⊗ I) ⊗ X, IsIso (X ◁ d ≫ (α_ _ _ _).inv ≫
      ((α_ X T I).inv ≫ e ▷ I ≫ i.hom) ▷ X) := by
  let d := i.inv ≫ c ▷ I ≫ (α_ T X I).hom ≫ T ◁ (β_ X I).hom ≫ (α_ T I X).inv
  refine ⟨d,?_⟩
  have eq : X ◁ d ≫ (α_ _ _ _).inv ≫ ((α_ X T I).inv ≫ e ▷ I ≫ i.hom) ▷ X =
      X ◁ i.inv ≫ (α_ X R I).inv ≫ (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X) ▷ I ≫
        (α_ R X I).hom ≫ R ◁ (β_ X I).hom ≫ (α_ R I X).inv ≫ i.hom ▷ X := by
    unfold d
    calc
      _ = (X ◁ i.inv) ⊗≫ (X ◁ c) ▷ I ⊗≫
          ((X ⊗ T) ◁ (β_ X I).hom ≫ e ▷ (I ⊗ X)) ⊗≫ i.hom ▷ X := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [eq]
  infer_instance

omit [SymmetricCategory C] in
/-- Correct coevaluation on its X factor, leaving evaluation unchanged. -/
private lemma normalize {A : C} (d : 𝟙_ C ⟶ A ⊗ X) (p : X ⊗ A ⟶ 𝟙_ C)
    (h : IsIso (X ◁ d ≫ (α_ _ _ _).inv ≫ p ▷ X)) :
    ∃ d' : 𝟙_ C ⟶ A ⊗ X,
      X ◁ d' ≫ (α_ _ _ _).inv ≫ p ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  let L := X ◁ d ≫ (α_ _ _ _).inv ≫ p ▷ X
  let u := (λ_ X).inv ≫ inv L ≫ (ρ_ X).hom
  refine ⟨d ≫ A ◁ u,?_⟩
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange, ← Category.assoc ((α_ X A X).inv), ← Category.assoc]
  change L ≫ (𝟙_ C) ◁ u = _
  rw [Iso.eq_comp_inv, Category.assoc, leftUnitor_naturality]
  simp only [u, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]

variable [MonoidalClosed C]

/-- The desuspended collapse is the evaluation of an exact duality.
The first triangle is normalized above, and the second follows by
adjunction for the function spectrum. We display evaluation in the
order DX ⊗ X used in the statement of stable duality. -/
lemma assemble (i : R ⊗ I ≅ 𝟙_ C) (c : R ⟶ T ⊗ X) (e : X ⊗ T ⟶ R)
    (hx : IsIso (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X))
    (ht : IsIso (c ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ e)) :
    ∃ (a : T ⊗ I ≅ dual X) (p : ExactPairing X (dual X)),
      a.hom = curry ((α_ X T I).inv ≫ e ▷ I ≫ i.hom) ∧
      p.evaluation' = FiniteDualSpec.evaluation X ∧
      a.hom ▷ X ≫ p.evaluation' = (β_ (T ⊗ I) X).hom ≫ (α_ X T I).inv ≫ e ▷ I ≫ i.hom := by
  let f := (α_ X T I).inv ≫ e ▷ I ≫ i.hom
  have hf : IsIso (curry f) := TwistedDualCriterion.result i c e hx ht
  obtain ⟨d,hd⟩ := desuspend i c e hx
  obtain ⟨d',hd'⟩ := normalize d f hd
  let b := d' ≫ curry f ▷ X
  have hb : X ◁ b ≫ (α_ _ _ _).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
    unfold b
    rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, whiskerLeft_curry_ihom_ev_app]
    exact hd'
  let p : ExactPairing (dual X) X := ⟨b,_,hb,FiniteDual.snake X b hb⟩
  refine ⟨asIso (curry f), BraidedCategory.exactPairing_swap (dual X) X, rfl, rfl, ?_⟩
  change curry f ▷ X ≫ (β_ (dual X) X).hom ≫ (ihom.ev X).app (𝟙_ C) =
    (β_ (T ⊗ I) X).hom ≫ f
  rw [BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_curry_ihom_ev_app]

end

/-- Two identifications with the common dual give an equivalence between
the desuspended Thom spectra intertwining their collapse pairings.
The two ambient spheres can have different dimensions. -/
lemma independence [MonoidalCategory Ho.{0}] [MonoidalClosed Ho.{0}]
    {X T T' R R' : Ho.{0}} {e : X ⊗ T ⟶ R} {e' : X ⊗ T' ⟶ R'}
    (h : identifies X T R e) (h' : identifies X T' R' e') :
    ∃ (I I' : Ho.{0}) (i : R ⊗ I ≅ 𝟙_ Ho.{0}) (i' : R' ⊗ I' ≅ 𝟙_ Ho.{0})
      (u : T ⊗ I ≅ T' ⊗ I'),
      X ◁ u.hom ≫ (α_ X T' I').inv ≫ e' ▷ I' ≫ i'.hom =
        (α_ X T I).inv ≫ e ▷ I ≫ i.hom := by
  obtain ⟨I,i,a,ha⟩ := h
  obtain ⟨I',i',a',ha'⟩ := h'
  refine ⟨I,I',i,i',a ≪≫ a'.symm,?_⟩
  apply curry_injective
  rw [curry_natural_left, ← ha', ← ha]
  simp

/-- The switch followed by negation is invertible in every dimension.
Use a single derived smash product and a single suspension spectrum of M₊
for all ambient dimensions and embeddings. -/
theorem result : AtiyahSpec.result := by
  obtain ⟨model,tensor,sym,closed,cm,d,s,base,act,maps,hw,hc,mon,braid,loc,cl,lift⟩ :=
    CollapseStableTriangles.result
  have sphereInv := EuclideanSphereUnit.result model tensor sym closed cm d s base act maps
    hw hc mon braid loc cl
  refine ⟨model,tensor,sym,closed,cm,d,s,base,act,maps,hw,hc,mon,braid,loc,cl,?_⟩
  intro n M _ _ S
  letI := S.topologicalManifold.hausdorff
  have X := compactSuspension M
  refine ⟨X,?_⟩
  intro q U hu j hj
  obtain ⟨D,h,c,e,b,r,t,v⟩ := bothTriangles S U hu j hj
  obtain ⟨T,R,f,g,hf,hx,ht⟩ := lift S U hu j hj X D c e b r t v
  obtain ⟨I,⟨i⟩⟩ := sphereInv q R
  obtain ⟨a,_,ha,_⟩ := assemble i g f hx ht
  exact ⟨D,T,R,f,h,hf,I,i,a,ha⟩

end IndexGeometry.TOP05.Atiyah
