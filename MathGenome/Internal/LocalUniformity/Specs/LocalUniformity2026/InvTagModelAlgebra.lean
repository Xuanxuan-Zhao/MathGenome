import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTags
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPetal
import Mathlib.Algebra.Lie.Prod

open scoped BigOperators

namespace LocalUniformity.InvTagModelSpec

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvExtensionSpec InvSizeSpec
open InvRankDataSpec.Filtration
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)
open Classical

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.checkUnivs false

universe u v

/-- The four types of generators used in the restriction of the product. -/
inductive GeneratorKind
  | constant
  | tagged
  | petal
  | kernel
  deriving DecidableEq

/-- The vanishing property of the petal spaces, stated for all bracketings. -/
def PetalCondition {N : NilpotentLieGroup.{u,v}} {t l : ℕ} (F : FilteredLieGroup N t)
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i)) : Prop :=
  ∀ (w : Fin l → ℕ), (∀ j, 0 < w j) → (∑ j, w j) = t →
    ∀ (b : Word (Fin l)), (InvPetalSpec.slots b).Perm (List.finRange l) →
    ∀ (x : ∀ j, lieLayerSpace F (w j)),
      (∀ j, coefficientProjection F (w j) (x j) ∈ W (w j)) →
      ((∃ j, coefficientProjection F (w j) (x j) ∈ P (w j)) ∨
        (∃ j k, j ≠ k ∧ coefficientProjection F (w j) (x j) ∈ L (w j) ∧
          coefficientProjection F (w k) (x k) ∈ L (w k))) →
      ∀ hx : b.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈ lastBracketSpace F l,
        η ⟨_, hx⟩ = 0

def GeneratorSpace {N : NilpotentLieGroup.{u,v}} {t : ℕ} (F : FilteredLieGroup N t)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i)) (i : ℕ) :
    GeneratorKind → Submodule ℝ (CoefficientSpace F i)
  | .constant => W i
  | .tagged => L i
  | .petal => P i
  | .kernel => ⊥

/-- The scalar remaining in the tagged model. A petal or kernel input is zero in
the second entry, as is a bracket with two tagged inputs. In all other cases
the sole surviving tag is evaluated by the extension of the original frequency. -/
def generatorCancellationStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (t l : ℕ) (F : FilteredLieGroup N t)
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i)),
    0 < l → RankAtMost F l → (∀ Z : lastBracketSpace F l, ηplus (Z : N.Algebra) = η Z) →
    (∀ i, L i ≤ W i) → (∀ i, P i ≤ W i) → PetalCondition F η W L P →
    ∀ (w : Fin l → ℕ), (∀ j, 0 < w j) → (∑ j, w j) = t →
      ∀ (b : Word (Fin l)), (InvPetalSpec.slots b).Perm (List.finRange l) →
        ∀ (x : ∀ j, lieLayerSpace F (w j)) (kind : Fin l → GeneratorKind),
          (∀ j, coefficientProjection F (w j) (x j) ∈ GeneratorSpace F W L P (w j) (kind j)) →
          ∀ hx : b.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈ lastBracketSpace F l,
            η ⟨_, hx⟩ =
              if (∃ j, kind j = .petal ∨ kind j = .kernel) ∨
                  (∃ j k, j ≠ k ∧ kind j = .tagged ∧ kind k = .tagged) then 0
              else ηplus (b.eval (k := ℝ) (fun j => (x j : N.Algebra)))

/-- Controlledness of the three rational spaces in the coordinates of the
original integral basis after applying the specified rational section. -/
def ControlledLiftedSpace {N : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {X : FilteredNilmanifold N t} {B : AdaptedIntegralBasis X d} {A : ℝ} {c : ℕ}
    (s : CoefficientLifts B A c) (i : Fin (t + 1))
    (V : Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i)) : Prop :=
  ControlledSubspace A c
    (V.map (B.basis.equivFun.toLinearMap.comp
      ((lieLayerSpace X.toFilteredLieGroup i).subtype.comp (s.lift i))))

/-- The component basis in the chosen tagged grid and the integral basis
used to measure the observable have a controlled coordinate comparison. -/
def HasControlledComponentCoordinates {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _)) (A : ℝ) (c : ℕ) : Prop :=
  ∀ (a : Tag (totalDegreeSet 2 t)) (ha : index a ∈ squareZeroSupport)
    (j : Fin (b.dim a)) (k : Fin G.dim),
    let v : supported D (squareZeroSupport : Set _) := ⟨Pi.single a (b.basis a j), by
      change project D ((squareZeroSupport : Set _)ᶜ) (Pi.single a (b.basis a j)) = 0
      funext x
      by_cases hx : x = a
      · subst x
        simp [project, ha]
      · by_cases hs : index x ∈ squareZeroSupport <;> simp [project, hs, Pi.single_eq_of_ne hx]⟩
    RationalEntryHeightAtMost (G.basis.basis.repr (G.coordinates v) k) (Q A c)

end

end LocalUniformity.InvTagModelSpec

namespace LocalUniformity.InvTagModelAlgebraSpec

open Classical GradedSpec InvTagsSpec InvMultidegreeDataSpec InvPolySpec InvSizeSpec
open InvRankDataSpec.Filtration InvPetalSpec InvTagModelSpec GridsSpec RationalOpsSpec
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)

noncomputable section

universe u v e f a b

section Generation

variable {E : Type e} [LieRing E] [LieAlgebra ℝ E]

def generatorWordWeight : Word (ℕ × E) → ℕ
  | .letter a => a.1
  | .bracket a b => generatorWordWeight a + generatorWordWeight b

def IsGeneratorWord (S : ℕ → Set E) : Word (ℕ × E) → Prop
  | .letter a => 0 < a.1 ∧ a.2 ∈ S a.1
  | .bracket a b => IsGeneratorWord S a ∧ IsGeneratorWord S b

/-- Bracket span with lower bounds on both length and total generator weight. -/
def generatedBracketSpan (S : ℕ → Set E) (j i : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ {z | ∃ w : Word (ℕ × E), IsGeneratorWord S w ∧ j ≤ w.length ∧
    i ≤ generatorWordWeight w ∧ z = w.eval (k := ℝ) Prod.snd}

private theorem span_antitone (S : ℕ → Set E)
    {j j' i i' : ℕ} (hj : j ≤ j') (hi : i ≤ i') :
    generatedBracketSpan S j' i' ≤ generatedBracketSpan S j i := by
  apply Submodule.span_le.mpr
  rintro z ⟨w, ha, hlen, hw, rfl⟩
  exact Submodule.subset_span ⟨w, ha, hj.trans hlen, hi.trans hw, rfl⟩

private theorem span_bracket (S : ℕ → Set E) {j k i h : ℕ}
    {x y : E} (hx : x ∈ generatedBracketSpan S j i) (hy : y ∈ generatedBracketSpan S k h) :
    ⁅x,y⁆ ∈ generatedBracketSpan S (j + k) (i + h) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, hla, hwa, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, hlb, hwb, rfl⟩ := hy
      exact Submodule.subset_span ⟨.bracket a b, ⟨ha,hb⟩, Nat.add_le_add hla hlb,
        Nat.add_le_add hwa hwb, rfl⟩
    | zero => simp
    | add x y hx hy ihx ihy => rw [lie_add]; exact add_mem ihx ihy
    | smul a x hx ih => rw [lie_smul]; exact SMulMemClass.smul_mem _ ih
  | zero => simp
  | add x y hx hy ihx ihy => rw [add_lie]; exact add_mem ihx ihy
  | smul a x hx ih => rw [smul_lie]; exact SMulMemClass.smul_mem _ ih

/-- The weighted ordinary filtration on the generated Lie algebra. -/
def generatedLayer (S : ℕ → Set E) (i : ℕ) : LieSubalgebra ℝ E where
  toSubmodule := generatedBracketSpan S 1 i
  lie_mem' {x y} hx hy :=
    span_antitone S (by omega : 1 ≤ 1 + 1) (by omega : i ≤ i + i)
      (span_bracket S hx hy)

end Generation

section PairedGenerators

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ}
variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))

abbrev gridModelCoordinates (x : G.group.Algebra) : Model D :=
  G.coordinates.symm x

def gridCoordinateMap : G.group.Algebra →ₗ[ℝ] Model D where
  toFun := gridModelCoordinates G
  map_add' x y := congrArg Subtype.val (map_add G.coordinates.symm x y)
  map_smul' c x := congrArg Subtype.val (map_smul G.coordinates.symm c x)


def generatorTag (i : ℕ) (k : GeneratorKind) : Fin 2 → ℕ :=
  if k = .tagged then ![i - 1, 1] else ![i, 0]

private theorem generatorTag_degree {i : ℕ} (hi : 0 < i) (k : GeneratorKind) :
    totalDegree (generatorTag i k) = i := by
  by_cases h : k = .tagged
  · simpa [generatorTag, h, totalDegree, Fin.sum_univ_two] using Nat.sub_add_cancel hi
  · simp [generatorTag, h, totalDegree, Fin.sum_univ_two]

def tagVector {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    {i : ℕ} (hi : 0 < i) (k : GeneratorKind) (x : lieLayerSpace F i) :
    supported D (squareZeroSupport : Set _) :=
  ⟨fun a => if h : index a = generatorTag i k then
      ⟨x, by
        rw [hD _ a.property.1]
        change (x : N.Algebra) ∈ lieLayerSpace F (totalDegree (index a))
        rw [h, generatorTag_degree hi]
        exact x.property⟩ else 0,
    by
      change project D ((squareZeroSupport : Set _)ᶜ) _ = 0
      funext a
      by_cases hs : index a ∈ squareZeroSupport
      · simp [project, hs]
      · have hne : index a ≠ generatorTag i k := fun h => hs (by
          rw [h]
          change generatorTag i k 1 ≤ 1
          by_cases hk : k = .tagged <;> simp [generatorTag, hk])
        simp [project, hs, hne]⟩

/-- The model component paired with one of the four original generators. -/
def pairedGridGenerator {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    {i : ℕ} (hi : 0 < i) (k : GeneratorKind) (x : lieLayerSpace F i) :
    G.group.Algebra :=
  if k = .petal ∨ k = .kernel then 0 else G.coordinates (tagVector hD hi k x)


variable {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
variable (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
variable (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))

/-- The exact generators in (S.2), embedded in the product of the two algebras. -/
def pairedGenerators (i : ℕ) : Set (N.Algebra × G.group.Algebra) :=
  {z | ∃ (hi : 0 < i) (ht : i ≤ t) (kind : GeneratorKind) (x : lieLayerSpace F i),
    coefficientProjection F i x ∈ GeneratorSpace F W L P i kind ∧
      (kind = .kernel ∨ x = s ⟨i, Nat.lt_succ_of_le ht⟩ (coefficientProjection F i x)) ∧
      z = ((x : N.Algebra), pairedGridGenerator G hD hi kind x)}

/-- The signed product frequency extends linearly to the ambient product. -/
def pairedFrequency (ηplus : N.Algebra →ₗ[ℝ] ℝ) :
    (N.Algebra × G.group.Algebra) →ₗ[ℝ] ℝ :=
  let eval : G.group.Algebra →ₗ[ℝ] N.Algebra := (evaluate D).comp (gridCoordinateMap G)
  ηplus.comp (LinearMap.fst ℝ _ _) - (ηplus.comp eval).comp (LinearMap.snd ℝ _ _)


end PairedGenerators

def generatorWordWeightType := type_of% @generatorWordWeight
def IsGeneratorWordType := type_of% @IsGeneratorWord
def generatedBracketSpanType := type_of% @generatedBracketSpan
def generatedLayerType := type_of% @generatedLayer
def gridModelCoordinatesType := type_of% @gridModelCoordinates
def pairedGridGeneratorType := type_of% @pairedGridGenerator
def pairedGeneratorsType := type_of% @pairedGenerators
def pairedFrequencyType := type_of% @pairedFrequency

def generatorCancellationStatement : Prop :=
  InvTagModelSpec.generatorCancellationStatement.{u,v}

def generatedBracketSpan_antitoneStatement : Prop :=
  ∀ {E : Type e} [LieRing E] [LieAlgebra ℝ E]
    (S : ℕ → Set E)
    {j j' i i' : ℕ} (hj : j ≤ j') (hi : i ≤ i'),
  generatedBracketSpan S j' i' ≤ generatedBracketSpan S j i

def generator_mem_spanStatement : Prop :=
  ∀ {E : Type e} [LieRing E] [LieAlgebra ℝ E]
    (S : ℕ → Set E) {i : ℕ} (hi : 0 < i)
    {z : E} (hz : z ∈ Submodule.span ℝ (S i)),
  z ∈ generatedBracketSpan S 1 i

def generatedBracketSpan_bracketStatement : Prop :=
  ∀ {E : Type e} [LieRing E] [LieAlgebra ℝ E]
    (S : ℕ → Set E) {j k i h : ℕ}
    {x y : E} (hx : x ∈ generatedBracketSpan S j i) (hy : y ∈ generatedBracketSpan S k h),
  ⁅x,y⁆ ∈ generatedBracketSpan S (j + k) (i + h)

def eval_mem_generatedBracketSpan_of_permStatement : Prop :=
  ∀ {l : ℕ} {E : Type e} [LieRing E] [LieAlgebra ℝ E]
    (S : ℕ → Set E) (i : Fin l → ℕ)
    (x : Fin l → E) (b : Word (Fin l)) (hb : (slots b).Perm (List.finRange l))
    (h : ∀ k, x k ∈ generatedBracketSpan S 1 (i k)),
  b.eval (k := ℝ) x ∈ generatedBracketSpan S l (∑ k, i k)

def generatedLayer_antitoneStatement : Prop :=
  ∀ {E : Type e} [LieRing E] [LieAlgebra ℝ E] (S : ℕ → Set E), Antitone (generatedLayer S)

def generatedLayer_zeroStatement : Prop :=
  ∀ {E : Type e} [LieRing E] [LieAlgebra ℝ E]
    (S : ℕ → Set E),
  generatedLayer S 0 = generatedLayer S 1

def generatorWord_length_leStatement : Prop :=
  ∀ {E : Type e}
    (S : ℕ → Set E) {w : Word (ℕ × E)}
    (h : IsGeneratorWord S w),
  w.length ≤ generatorWordWeight w

def generatedBracketSpan_rational_basisStatement : Prop :=
  ∀ {E : Type e} [LieRing E] [LieAlgebra ℝ E]
    {d M t : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (hM : 1 ≤ M)
    (hb : ∀ i j r, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ r) M)
    (S T : ℕ → Set E)
    (hTS : ∀ i, T i ⊆ S i) (hST : ∀ i, S i ⊆ Submodule.span ℝ (T i))
    (hT : ∀ i x, x ∈ T i → ∀ r, RationalEntryHeightAtMost (b.repr x r) M)
    (hzero : ∀ w, IsGeneratorWord S w → t < generatorWordWeight w → w.eval (k := ℝ) Prod.snd = 0)
    (j i : ℕ),
  ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (generatedBracketSpan S j i)),
      ∀ k r, RationalEntryHeightAtMost (b.repr (a k : E) r) (budget d M (2*t))

def coefficientKernel_ambient_rationalStatement : Prop :=
  ∀ (t : ℕ),
  ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
      (X : FilteredNilmanifold N t) (B : AdaptedIntegralBasis X d),
      1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ i,
        let F := X.toFilteredLieGroup
        let S := lieLayerSpace F (i + 1) ⊔ weightBracketSpace F i
        S ≤ lieLayerSpace F i ∧
        S = (coefficientKernel F i).map (lieLayerSpace F i).subtype ∧
        ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ S),
          ∀ j k, RationalEntryHeightAtMost (B.basis.repr (a j : N.Algebra) k) (budget d M C)

def pairedGenerator_frequencyStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t}
    (hD : UsesOriginalLayers F D) (η : lastBracketSpace F l →ₗ[ℝ] ℝ)
    (ηplus : N.Algebra →ₗ[ℝ] ℝ) (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hl : 0 < l) (hr : RankAtMost F l)
    (hext : ∀ Z : lastBracketSpace F l, ηplus (Z : N.Algebra) = η Z)
    (hLW : ∀ i, L i ≤ W i) (hPW : ∀ i, P i ≤ W i) (hpetal : PetalCondition F η W L P)
    (w : Fin l → ℕ) (hw : ∀ j, 0 < w j) (ht : ∑ j, w j = t)
    (b : Word (Fin l)) (hb : (slots b).Perm (List.finRange l))
    (x : ∀ j, lieLayerSpace F (w j)) (kind : Fin l → GeneratorKind)
    (hx : ∀ j, coefficientProjection F (w j) (x j) ∈ GeneratorSpace F W L P (w j) (kind j))
    (hm : b.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈ lastBracketSpace F l),
  η ⟨_, hm⟩ = ηplus (evaluate D (gridModelCoordinates G
      (b.eval (k := ℝ) (fun j => pairedGridGenerator G hD (hw j) (kind j) (x j)))))

def pairedWord_zeroStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hr : RankAtMost F l)
    (w : Word (ℕ × (N.Algebra × G.group.Algebra)))
    (hw : IsGeneratorWord (pairedGenerators G hD s W L P) w)
    (ht : t < generatorWordWeight w ∨ (generatorWordWeight w = t ∧ l < w.length)),
  w.eval (k := ℝ) Prod.snd = 0

def pairedSpan_rankStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hr : RankAtMost F l),
  generatedBracketSpan (pairedGenerators G hD s W L P) (l + 1) t = ⊥

def pairedLayer_trivialStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hr : RankAtMost F l) {j : ℕ} (hj : t < j),
  generatedLayer (pairedGenerators G hD s W L P) j = ⊥

def pairedSpan_frequencyStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (hl : 0 < l) (hr : RankAtMost F l)
    (hext : ∀ z : lastBracketSpace F l, ηplus (z : N.Algebra) = η z)
    (hLW : ∀ i, L i ≤ W i) (hPW : ∀ i, P i ≤ W i)
    (hpetal : PetalCondition F η W L P),
  generatedBracketSpan (pairedGenerators G hD s W L P) l t ≤ (pairedFrequency G ηplus).ker

def pairedSpan_top_projectionsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hr : RankAtMost F l),
  generatedBracketSpan (pairedGenerators G hD s W L P) l t ≤
      (lastBracketSpace F l).prod (lieLayerSpace G.space.toFilteredLieGroup t)

def realized_rank_and_frequencyStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    {J : NilpotentLieGroup.{a,b}} (Y : FilteredLieGroup J t)
    (φ : J.Algebra →ₗ⁅ℝ⁆ (N.Algebra × G.group.Algebra))
    (hι : Function.Injective φ)
    (hφ : ∀ i, 0 < i → ∀ z ∈ lieLayerSpace Y i,
      φ z ∈ generatedBracketSpan (pairedGenerators G hD s W L P) 1 i)
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (hl : 0 < l) (hr : RankAtMost F l)
    (hext : ∀ z : lastBracketSpace F l, ηplus (z : N.Algebra) = η z)
    (hLW : ∀ i, L i ≤ W i) (hPW : ∀ i, P i ≤ W i) (hpetal : PetalCondition F η W L P),
  RankAtMost Y l ∧ ∀ z ∈ lastBracketSpace Y l, pairedFrequency G ηplus (φ z) = 0

def petalCondition_of_signedNullStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    (F : FilteredLieGroup N t) (η : lastBracketSpace F l →ₗ[ℝ] ℝ)
    (J : ∀ i, Submodule ℝ (Fin 4 → CoefficientSpace F i))
    (L : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hl : 0 < l) (hr : RankAtMost F l) (hη : SignedNull F J η)
    (hL : ∀ i, L i ≤ doubleSpace (J i)),
  PetalCondition F η (fun i => firstImage (J i)) L (fun i => petalSpace (J i))

def grid_model_coefficientsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (c d : ∀ i : Fin (t + 1), CoefficientSpace F i)
    (v : G.space.AdaptedPolynomial)
    (h : ∀ (n : ℝ) (a : Tag (totalDegreeSet 2 t)), index a ∈ squareZeroSupport →
      ((gridModelCoordinates G (∑ i : Fin (t + 1), n ^ i.val • v.coefficient i)) a : N.Algebra) =
        n ^ (tagDegree a).val •
          (if index a 1 = 0 then (s (tagDegree a) (c (tagDegree a)) : N.Algebra)
           else (s (tagDegree a) (d (tagDegree a)) : N.Algebra))),
  ∀ (i : Fin (t + 1)) (hi : 0 < i.val),
      v.coefficient i = pairedGridGenerator G hD hi .constant (s i (c i)) +
        pairedGridGenerator G hD hi .tagged (s i (d i))

def paired_model_coefficients_memStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (hs : ∀ i, Function.RightInverse (s i) (coefficientProjection F i))
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    {m : ℕ} (β : Fin m → ℝ) (h : ℤ)
    (c p : ∀ i : Fin (t + 1), CoefficientSpace F i)
    (a : ∀ i : Fin (t + 1), Fin m → CoefficientSpace F i)
    (hc : ∀ i : Fin (t + 1), c i ∈ W i)
    (ha : ∀ (i : Fin (t + 1)) j, a i j ∈ L i)
    (hp : ∀ i : Fin (t + 1), p i ∈ P i)
    (u : F.AdaptedPolynomial) (v : G.space.AdaptedPolynomial)
    (hu : ∀ i : Fin (t + 1), 0 < i.val → projectedCoefficient u i =
      c i + (∑ j, Int.fract (β j * (h : ℝ)) • a i j) + p i)
    (hv : ∀ (n : ℝ) (z : Tag (totalDegreeSet 2 t)), index z ∈ squareZeroSupport →
      ((gridModelCoordinates G (∑ i : Fin (t + 1), n ^ i.val • v.coefficient i)) z : N.Algebra) =
        n ^ (tagDegree z).val •
          (if index z 1 = 0 then (s (tagDegree z) (c (tagDegree z)) : N.Algebra)
           else ∑ j, Int.fract (β j * (h : ℝ)) •
             (s (tagDegree z) (a (tagDegree z) j) : N.Algebra))),
  ∀ i : Fin (t + 1), 0 < i.val →
      (u.coefficient i, v.coefficient i) ∈ generatedBracketSpan (pairedGenerators G hD s W L P) 1 i

def image_coordinate_heightStatement : Prop :=
  ∀ {E : Type e} {F : Type f} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {d e M : ℕ}
    (a : Module.Basis (Fin d) ℝ E) (b : Module.Basis (Fin e) ℝ F)
    (f : E →ₗ[ℝ] F) (hM : 1 ≤ M)
    (hf : ∀ j k, RationalEntryHeightAtMost (b.repr (f (a j)) k) M)
    (x : E) (hx : ∀ j, RationalEntryHeightAtMost (a.repr x j) M) (k : Fin e),
  RationalEntryHeightAtMost (b.repr (f x) k) (sumBound d (M * M) : ℕ)

def preimage_coordinate_heightStatement : Prop :=
  ∀ {E : Type e} {F : Type f} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {d e M : ℕ}
    (a : Module.Basis (Fin e) ℝ E) (b : Module.Basis (Fin d) ℝ F)
    (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (hM : 1 ≤ M)
    (h : ∀ j k, RationalEntryHeightAtMost (b.repr (f (a j)) k) M)
    (x : E) (hx : ∀ k, RationalEntryHeightAtMost (b.repr (f x) k) M),
  ∀ j, RationalEntryHeightAtMost (a.repr x j) (budget (d + e) M 2 : ℕ)

def pairedGridGenerator_coordinate_heightStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {X : FilteredNilmanifold N t} {d : ℕ} (B : AdaptedIntegralBasis X d)
    {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {A : ℝ} {c M i : ℕ}
    (hM : 1 ≤ M) (hQ : Q A c ≤ M)
    (hD : UsesOriginalLayers X.toFilteredLieGroup D)
    (hB : IsControlledBasis b B A c)
    (hG : HasControlledComponentCoordinates G A c)
    (hi : 0 < i) (ht : i ≤ t) (k : GeneratorKind)
    (x : lieLayerSpace X.toFilteredLieGroup i)
    (hx : ∀ j, RationalEntryHeightAtMost (B.basis.repr (x : N.Algebra) j) M),
  ∀ j, RationalEntryHeightAtMost (G.basis.basis.repr (pairedGridGenerator G hD hi k x) j)
      (budget (d + ∑ a, b.dim a) M 3 : ℕ)

def pairedGenerator_rational_spanStatement : Prop :=
  ∀ (t : ℕ),
  ∃ C : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
      {X : FilteredNilmanifold N t} (B : AdaptedIntegralBasis X d)
      {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
      (G : GridModel b q (squareZeroSupport : Set _))
      (hD : UsesOriginalLayers X.toFilteredLieGroup D)
      {A : ℝ} {c M : ℕ} (s : CoefficientLifts B A c)
      (W L P : ∀ i, Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i)),
      1 ≤ M → Q A c ≤ M → ChartSpec.RationalBasis B.basis M →
      IsControlledBasis b B A c → HasControlledComponentCoordinates G A c →
      (∀ i : Fin (t + 1), 0 < i.val →
        ControlledLiftedSpace s i (W i) ∧ ControlledLiftedSpace s i (L i) ∧
          ControlledLiftedSpace s i (P i)) →
      ∀ i : ℕ,
        let H := budget (d + ∑ a, b.dim a) M C
        let S := pairedGenerators G hD s.lift W L P i
        let T := {z ∈ S | (∀ j, RationalEntryHeightAtMost (B.basis.repr z.1 j) H) ∧
          ∀ j, RationalEntryHeightAtMost (G.basis.basis.repr z.2 j) H}
        S ⊆ Submodule.span ℝ T

end

end LocalUniformity.InvTagModelAlgebraSpec
