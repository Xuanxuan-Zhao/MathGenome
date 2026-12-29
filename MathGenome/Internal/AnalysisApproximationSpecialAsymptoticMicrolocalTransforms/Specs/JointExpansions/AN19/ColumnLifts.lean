import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FiltrationData

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.Columns
open OperatorSpec AnalyticSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {U V : Opens X} {r m : ℕ}

abbrev Vec (U : Opens X) (r : ℕ) := Fin r → ↥(operators O U)

def res (l : V ≤ U) (a : Vec O U r) : Vec O V r :=
  fun i => restrictOp O (homOfLE l) (a i)

def comb (a : Fin m → Vec O U r) (b : Vec O U m) : Vec O U r :=
  fun i => ∑ j, b j * a j i

abbrev ord (d : Fin r → ℤ) (k : ℤ) (a : Vec O U r) : Prop :=
  ∀ i, a i ∈ filtration O U (k - d i)

def boundsType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {U : Opens X} {r m : ℕ} (d : Fin r → ℤ) (a : Fin m → Vec O U r)
    (x : X), x ∈ U → ∃ (V : Opens X) (l : V ≤ U), x ∈ V ∧
      ∃ q : Fin m → ℤ, ∀ j, ord O d (q j) (res O l (a j))

/-- Generation at x in the induced filtration of the local image of a.
All germs of this image admit a representative comb a b. -/
def strictAt (x : X) (d : Fin r → ℤ) (a : Fin m → Vec O U r)
    {p : ℕ} (q : Fin p → ℤ) (c : Fin p → Vec O U r) : Prop :=
  ∀ (V : Opens X) (l : V ≤ U), x ∈ V → ∀ (k : ℤ) (b : Vec O V m),
    ord O d k (comb O (res O l ∘ a) b) →
    ∃ (W : Opens X) (w : W ≤ V), x ∈ W ∧ ∃ f : Vec O W p,
      ord O q k f ∧ comb O (res O (w.trans l) ∘ c) f =
        res O w (comb O (res O l ∘ a) b)

/-- Exact corrected lifts. Their classes generate the homogeneous kernel
in every degree, expressed by congruence modulo the previous piece. -/
def relations (d : Fin r → ℤ) (q : Fin m → ℤ) (c : Fin m → Vec O U r) : Prop :=
  ∃ (p : ℕ) (t : Fin p → ℤ) (v : Fin p → Vec O U m),
    (∀ j, ord O q (t j) (v j) ∧ comb O c (v j) = 0) ∧
    ∀ (V : Opens X) (l : V ≤ U) (k : ℤ) (b : Vec O V m), ord O q k b →
      ord O d (k-1) (comb O (res O l ∘ c) b) →
      ∀ y ∈ V, ∃ (W : Opens X) (w : W ≤ V), y ∈ W ∧ ∃ f : Vec O W p,
        ord O t k f ∧ ord O q (k-1) (res O w b - comb O (res O (w.trans l) ∘ v) f)

/-- Work on any chart subopen with any valid bounds on the original
generators. The inclusion preserves even columns with zero top class. -/
def liftsType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A n) {U : Opens X}, U ≤ chartDomain e →
    ∀ {r m : ℕ} (d : Fin r → ℤ) (a : Fin m → Vec O U r) (b : Fin m → ℤ),
    (∀ j, ord O d (b j) (a j)) → ∀ x ∈ U,
    ∃ (V : Opens X) (l : V ≤ U), x ∈ V ∧
    ∃ (p : ℕ) (q : Fin p → ℤ) (c : Fin p → Vec O V r) (ι : Fin m ↪ Fin p),
      (∀ j, q (ι j) = b j ∧ c (ι j) = res O l (a j)) ∧
      (∀ j, ord O d (q j) (c j) ∧ ∃ f, c j = comb O (res O l ∘ a) f) ∧
      strictAt O x d (res O l ∘ a) q c ∧ relations O d q c

end JointExpansions.AN19.Columns
