import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Barratt

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.EInfinity
open IndexGeometry.TOP05.EInfinity.Tree OrthogonalSpec ConvolutionSpec EMSpec Barratt
universe u v

theorem allArities (r : ℕ) : ∃ t, Nonempty (slots t ≃ Fin r) := by
  induction r with
  | zero => exact ⟨nil, ⟨finZeroEquiv.symm⟩⟩
  | succ r ih =>
    obtain ⟨t, ⟨e⟩⟩ := ih
    exact ⟨node t leaf, ⟨(Equiv.sumCongr e finOneEquiv.symm).trans finSumFinEquiv⟩⟩

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : C}
variable (η : 𝟙_ C ⟶ R) (μ : R ⊗ R ⟶ R)

def prod : ∀ t, power R t ⟶ R
  | nil => η
  | leaf => 𝟙 R
  | node a b => (prod a ⊗ₘ prod b) ≫ μ

theorem prod_graft (t : Tree) (b : slots t → Tree) :
    prod η μ (graft t b) = blocks R t b (fun i => prod η μ (b i)) ≫ prod η μ t := by
  induction t with
  | nil => exact (Category.id_comp _).symm
  | leaf => exact (Category.comp_id _).symm
  | node l r hl hr =>
    simp only [graft, prod, blocks, hl, hr]
    erw [tensorHom_comp_tensorHom_assoc]
    rfl

variable [SymmetricCategory C]
theorem prod_invariant
    (hl : (η ⊗ₘ 𝟙 R) ≫ μ = (λ_ R).hom)
    (hr : (𝟙 R ⊗ₘ η) ≫ μ = (ρ_ R).hom)
    (ha : (μ ⊗ₘ 𝟙 R) ≫ μ = (α_ R R R).hom ≫ (𝟙 R ⊗ₘ μ) ≫ μ)
    (hc : (β_ R R).hom ≫ μ = μ)
    {s t} {f : power R s ⟶ power R t} (h : Structural R f) :
    f ≫ prod η μ t = prod η μ s := by
  induction h with
  | refl => exact Category.id_comp _
  | comp _ _ ih ik => rw [Category.assoc, ik, ih]
  | inverse _ eq _ ih => rw [← ih, ← Category.assoc, eq, Category.id_comp]
  | tensor _ _ ih ik =>
    simp only [prod]
    erw [tensorHom_comp_tensorHom_assoc, ih, ik]
    rfl
  | swap a b =>
    simp only [prod]
    erw [← BraidedCategory.braiding_naturality_assoc, hc]
    rfl
  | left a =>
    simp only [prod]
    erw [← leftUnitor_naturality, ← hl, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
    rfl
  | right a =>
    simp only [prod]
    erw [← rightUnitor_naturality, ← hr, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
    rfl
  | assoc a b c =>
    have e := congrArg (fun k => ((prod η μ a ⊗ₘ prod η μ b) ⊗ₘ prod η μ c) ≫ k) ha
    simp only [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id] at e
    exact e.symm
end

def pullback [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    (o : Operations) (R : Sp.{u}) (η : 𝟙_ Sp.{u} ⟶ R) (μ : R ⊗ R ⟶ R)
    (hl : (η ⊗ₘ 𝟙 R) ≫ μ = (λ_ R).hom)
    (hr : (𝟙 R ⊗ₘ η) ≫ μ = (ρ_ R).hom)
    (ha : (μ ⊗ₘ 𝟙 R) ≫ μ = (α_ R R R).hom ≫ (𝟙 R ⊗ₘ μ) ≫ μ)
    (hc : (β_ R R).hom ≫ μ = μ) : Action o R η μ where
  op t _ := prod η μ t
  continuous t n := ((show Map _ _ from prod η μ t).level n).hom.continuous.comp continuous_snd
  zero _ := rfl
  one := rfl
  two _ := by
    change (𝟙 R ⊗ₘ 𝟙 R) ≫ μ = μ
    rw [id_tensorHom_id, Category.id_comp]
  equivariant _ h _ _ := prod_invariant η μ hl hr ha hc h
  substitution t b _ _ := prod_graft η μ t b

theorem result : expected.{u} := by
  obtain ⟨⟨o,ho⟩,ht,hc,hz,hw⟩ := barrattEccles
  obtain ⟨m,s,d,e,he,hj,hd,H⟩ := EM.result.{u}
  refine ⟨allArities,o,ho,ht,hc,hz,hw,m,s,d,e,he,hj,hd,?_⟩
  intro A inst
  obtain ⟨h,η,μ,p,hg,hp,hη,hμ,hl,hr,ha,hs,_⟩ := H A
  exact ⟨h,η,μ,p,hg,hp,hη,hμ,⟨pullback o _ η μ hl hr ha (hs mul_comm)⟩⟩
end IndexGeometry.TOP05.EInfinity
