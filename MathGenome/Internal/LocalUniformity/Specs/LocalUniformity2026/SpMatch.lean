import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpSupport
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpReach
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TriangleCompletion

namespace LocalUniformity.SpMatchSpec

open SpRecordsSpec SpRelationSpec SpFailuresSpec SpSupportSpec SpExpandSpec SpReachSpec
open Filter
open scoped Classical

noncomputable section

section

universe u v w z

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph X d V E C)

/-- The actual matched incidences, with one chosen record per surviving source
pair. Its image is the target cluster and its second-coordinate image counts
the distinct matched labels. -/
def Matched (U : Finset V) (ell : ℕ) (e : E) (F Q : Finset (V × ℕ))
    (D : ℝ) (m : ℕ) : Prop :=
  let I := G.incidence
  IsCluster G.windows G.basis G.lattice G.T D Q ∧
  Q ⊆ members G U ∧ (I.dst e, ell) ∈ Q ∧
  (m : ℝ) ≤ 2 * (G.J₀ : ℝ) * Q.card ∧
  ∃ P : Finset (V × ℕ), ∃ r : V × ℕ → E,
    P ⊆ F ∧ (I.src e, ell) ∈ P ∧ r (I.src e, ell) = e ∧
    (∀ b ∈ P, r b ∈ recordsBetween I U U ∧
      I.src (r b) = b.1 ∧ I.p (r b) = I.p e ∧ I.q (r b) = I.q e) ∧
    Q = P.image (fun b => (I.dst (r b), b.2)) ∧
    (m : ℝ) ≤ 2 * (D + 2) * (Q.image Prod.snd).card

/-- The size hypotheses express the two failure cutoffs and the number of
common neighbour labels needed for triangle completion. -/
def LargeMatch (G : ComparisonGraph X d V E C) (H D K : ℝ) (r : ℕ) (m : ℝ) : Prop :=
  0 < m ∧ (primeCount G.T : ℝ) ^ (1 / 2 : ℝ) ≤ m / 4 ∧
  (primeCount G.T : ℝ) ^ (3 / 2 : ℝ) ≤ m ^ 2 / 8 ∧
  2 * (D + 2) * (H * (K * D)) ^ r < m

end

def MatchEdgeAt.{u,v,w,z} (k d r s : ℕ) : Prop :=
    ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (U : Finset V)
      (H ζ D Dcover K Dnext α B : ℝ) (ell : Label G.T) (e : E)
      (cover : Finset (Finset (V × ℕ))) (F : Finset (V × ℕ)),
      GridDSpec.ControlledModel X G.lattice G.basis H →
      G.diameter ≤ Dcover → 1 ≤ K → H ^ s * (K * Dcover) ≤ Dnext →
      (H * (K * Dcover)) ^ r * G.T ^ 3 ≤ G.windows.length →
      coverAt G U ζ D Dcover B cover →
      F ∈ eligible G U ζ D → (G.incidence.src e, (ell : ℕ)) ∈ F →
      e ∈ recordsBetween G.incidence U U →
      e ∉ supportDiscarded G U ({0} : Finset ℕ) (fun _ => cover) α ell →
      e ∉ discarded G ({0} : Finset ℕ) (fun _ => Dcover) K ell →
      LargeMatch G H Dcover K r (⌈α * (F.card : ℝ)⌉₊ : ℝ) →
      ∃ F' ∈ cover, (G.incidence.src e, (ell : ℕ)) ∈ F' ∧ F.card ≤ F'.card ∧
        ∃ Q, Matched G U ell e F' Q Dnext ⌈α * (F.card : ℝ)⌉₊

def matchEdgeStatement.{u,v,w,z} : Prop :=
  ∀ k d : ℕ, ∃ r s : ℕ, MatchEdgeAt.{u,v,w,z} k d r s

/-- One fine step from all the coarsely reached vertices. The two terms in
the bound are the normalized deletion loss and the square-root mixing error. -/
def fineStepStatement.{u,v,w,z} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C) (U A : Finset V) (R : Finset E)
    (c₁ cStar dStar Cmix t₀ loss : ℝ),
    expandingSet G c₁ cStar dStar U → mixingEstimate G Cmix →
    0 < density G U → 0 < (primeCount G.T : ℝ) → 0 ≤ Cmix →
    0 < graphScale G → A ⊆ U → c₁ * graphScale G ≤ (A.card : ℝ) →
    ((U \ A).card : ℝ) ≤ t₀ * (U.card : ℝ) →
    2 * Cmix * t₀ * (U.card : ℝ) / graphScale G ≤ density G U / 4 →
    R ⊆ recordsBetween G.incidence U U →
    (∀ e ∈ R, G.incidence.reverse e ∈ R) →
    ((recordsBetween G.incidence U U).card : ℝ) - R.card ≤
      loss * (U.card : ℝ) * (primeCount G.T : ℝ) ^ 2 →
    ((U \ reached G.incidence U R A 1).card : ℝ) ≤
      (2 * loss / density G U +
        8 * Cmix ^ 2 * (Real.log (graphScale G) ^ (-40 : ℝ)) ^ 2 /
          density G U ^ 2) * U.card

/-- For each selected label, propagate the seed clusters through the coarse
layers, extend once in the fine graph, and match every assigned fine edge.
The finite scale tests use the smallest source size at each stage. -/
def MatchLayersAt.{u,v,w,z} (k d r s : ℕ) : Prop :=
    ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (U seeds : Finset V)
      (coarse fine : Finset E) (ell : Label G.T) (L : ℕ)
      (D Dout : ℕ → ℝ) (cover : ℕ → Finset (Finset (V × ℕ)))
      (exceptional : Finset (V × ℕ))
      (H K ζ θ α c₂ c₀ c₁ cStar dStar Cmix t₀ loss Dstar B : ℝ),
      let I := Finset.range (L + 2)
      let m : ℝ := primeCount G.T
      let b := fun j : ℕ => c₂ * (θ / (2 * G.J₀)) ^ j * m
      let f := α * b L / (2 * G.J₀)
      GridDSpec.ControlledModel X G.lattice G.basis H →
      0 < (G.J₀ : ℝ) → 0 < m → 0 < θ → θ ≤ 1 → 0 < α → α ≤ 1 → 1 ≤ K →
      expandingSet G c₁ cStar dStar U → mixingEstimate G Cmix →
      0 < density G U → 0 ≤ Cmix → 0 < graphScale G →
      layerBounds G U c₀ t₀ c₁ L →
      c₁ * graphScale G ≤ c₀ * (U.card : ℝ) →
      2 * Cmix * t₀ * (U.card : ℝ) / graphScale G ≤ density G U / 4 →
      seeds ⊆ U → c₀ * (U.card : ℝ) ≤ (seeds.card : ℝ) →
      (∀ v ∈ seeds, ∃ F ∈ eligible G U ζ (D 0),
        (v, (ell : ℕ)) ∈ F ∧ b 0 ≤ (F.card : ℝ)) →
      (∀ j ∈ I, coverAt G U ζ (D j) (Dout j) B
        (cover j) ∧ G.diameter ≤ Dout j ∧ D j ≤ D (j + 1) ∧
        H ^ s * (K * Dout j) ≤ D (j + 1) ∧
        (H * (K * Dout j)) ^ r * G.T ^ 3 ≤ G.windows.length) →
      (∀ j < L, ζ * m ≤ b j ∧ LargeMatch G H (Dout j) K r (θ * b j)) →
      ζ * m ≤ b L → ζ * m ≤ f →
      LargeMatch G H (Dout L) K r (α * b L) →
      LargeMatch G H (Dout (L + 1)) K r (α * f) →
      ζ * m ≤ α * f / (2 * G.J₀) →
      Dout (L + 1) ≤ Dstar → D (L + 2) ≤ Dstar →
      goodRecords G U I cover Dout exceptional K θ ell coarse →
      goodRecords G U I cover Dout exceptional K α ell fine →
      ((recordsBetween G.incidence U U).card : ℝ) - coarse.card ≤
        cutConstant * density G U * c₁ * graphScale G * m ^ 2 / 4 →
      ((recordsBetween G.incidence U U).card : ℝ) - fine.card ≤ loss * U.card * m ^ 2 →
      let A := reached G.incidence U coarse seeds L
      let assigned := reached G.incidence U fine A 1
      ((U \ A).card : ℝ) ≤ t₀ * U.card ∧
      (∀ v ∈ A, ∃ F ∈ eligible G U ζ (D L), (v, (ell : ℕ)) ∈ F ∧ b L ≤ F.card) ∧
      ((U \ assigned).card : ℝ) ≤
        (2 * loss / density G U + 8 * Cmix ^ 2 *
          (Real.log (graphScale G) ^ (-40 : ℝ)) ^ 2 / density G U ^ 2) * U.card ∧
      (∀ v ∈ assigned, ∃ F ∈ eligible G U ζ (D (L + 1)), (v, (ell : ℕ)) ∈ F ∧ f ≤ F.card) ∧
      ∀ e ∈ fine, G.incidence.src e ∈ assigned → G.incidence.dst e ∈ assigned →
        ∃ F ∈ cover (L + 1), F ∈ eligible G U ζ Dstar ∧
          ∃ Q ∈ eligible G U ζ Dstar,
            Matched G U ell e F Q (D (L + 2)) ⌈α * f⌉₊ ∧
            α * f ≤ 2 * (D (L + 2) + 2) * (Q.image Prod.snd).card

def matchLayersStatement.{u,v,w,z} : Prop :=
  ∀ k d : ℕ, ∃ r s : ℕ, MatchLayersAt.{u,v,w,z} k d r s

/-- Matching and the two retained graphs, on a single maximizing set. -/
def SupportedMatching.{u,v,w,z}
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C) (U : Finset V)
    (H D₀ c₀ c₂ β t₀ P : ℝ) (L : ℕ) (labels : Finset ℕ) (seeds : ℕ → Finset V) : Prop :=
  let n : ℝ := U.card
  let m : ℝ := primeCount G.T
  let S := SpScaleSpec.S G.Y G.windows.length
  let ζ := S ^ (-(30 : ℝ))
  let α := S ^ (-(10 : ℝ))
  ∃ q c a : ℕ, ∃ θ : ℝ, P⁻¹ ≤ θ ∧ θ ≤ 1 ∧
  let D := fun j : ℕ => D₀ * (H ^ q) ^ j
  let Dstar := H ^ c * D (L + 2)
  let Dout := fun j => H ^ c * D j
  ∃ (cover : ℕ → Finset (Finset (V × ℕ))) (exceptional : Finset (V × ℕ))
    (good : Finset ℕ),
    good ⊆ labels ∧ m / P ≤ (good.card : ℝ) ∧ H ^ q ≤ P ∧ H ^ c * Dstar ≤ P ∧
    (∀ b ∈ members G U, b ∉ exceptional →
      IsCluster G.windows G.basis G.lattice G.T (H ^ c * Dstar)
        (((eligible G U ζ Dstar).filter fun F => b ∈ F).biUnion id)) ∧
    ∀ ell ∈ good, ∃ he : ell ∈ bandPrimes G.T, ∃ coarse fine : Finset E,
      let J := Finset.range (L + 2)
      let regularSeeds := (seeds ell).filter fun v => (v,ell) ∉ exceptional
      let A := reached G.incidence U coarse regularSeeds L
      let assigned := reached G.incidence U fine A 1
      c₀ * n ≤ (regularSeeds.card : ℝ) ∧
      goodRecords G U J cover Dout exceptional (H ^ a) θ ⟨ell, he⟩ coarse ∧
      goodRecords G U J cover Dout exceptional (H ^ a) α ⟨ell, he⟩ fine ∧
      ((recordsBetween G.incidence U U).card : ℝ) - coarse.card ≤ β * n * m^2 ∧
      (∀ (τ : ℝ) (R : Finset E), ((τ = θ ∧ R = coarse) ∨ (τ = α ∧ R = fine)) →
        ∀ j ≤ L + 1, ∀ e ∈ R, ∀ F ∈ eligible G U ζ (D j),
          (G.incidence.src e, ell) ∈ F → α^2*m/P ≤ (⌈τ * (F.card : ℝ)⌉₊ : ℝ) →
          ∃ F' ∈ cover j, (G.incidence.src e, ell) ∈ F' ∧ F.card ≤ F'.card ∧
            ∃ Q, Matched G U ell e F' Q (D (j+1)) ⌈τ * (F.card : ℝ)⌉₊) ∧
      ((recordsBetween G.incidence U U).card : ℝ) - fine.card ≤
        P * α * n * m^2 ∧
      ((U \ A).card : ℝ) ≤ t₀ * n ∧
      (∀ v ∈ A, ∃ F ∈ eligible G U ζ (D L),
        (v,ell) ∈ F ∧ c₂*(θ/(2*G.J₀))^L*m ≤ (F.card : ℝ) ∧ m/P ≤ (F.card : ℝ)) ∧
      ((U \ assigned).card : ℝ) ≤ P * α * n ∧
      (∀ v ∈ assigned, ∃ F ∈ eligible G U ζ (D (L+1)),
        (v,ell) ∈ F ∧ α*m/P ≤ (F.card : ℝ)) ∧
      ∀ e ∈ fine, G.incidence.src e ∈ assigned → G.incidence.dst e ∈ assigned →
        ∃ F ∈ cover (L+1), F ∈ eligible G U ζ Dstar ∧
          ∃ Q ∈ eligible G U ζ Dstar,
            Matched G U ell e F Q (D (L+2)) ⌈α^2*m/P⌉₊ ∧
            α^2*m/P ≤ ((Q.image Prod.snd).card : ℝ)

/-- Section 8 matching with support selection. The spectral budget is made
explicit as a power of the input envelope with a quadratic exponent in the
number of layers. -/
def matchSupportedStatement.{u,v,w,z} : Prop :=
  ∀ k d : ℕ, ∃ A : ℕ, 0 < A ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (U : Finset V)
      (H D₀ R c₀ c₂ β c₁ cStar dStar Cmix t₀ : ℝ) (L : ℕ)
      (labels : Finset ℕ) (seeds : ℕ → Finset V),
      let n : ℝ := U.card
      let m : ℝ := primeCount G.T
      let S := SpScaleSpec.S G.Y G.windows.length
      let P := R ^ (A * (L + 3)^2)
      GridDSpec.ControlledModel X G.lattice G.basis H →
      U.Nonempty → 1 ≤ G.T → 2 ≤ R → H ≤ R → G.diameter ≤ D₀ → D₀ ≤ R →
      (G.J₀ : ℝ) ≤ R → (Fintype.card V : ℝ) ≤ R * n →
      R⁻¹ ≤ c₀ → R⁻¹ ≤ c₂ → R⁻¹ ≤ β →
      P ≤ S → S ^ (1000 : ℕ) ≤ m → P * G.T ^ 3 ≤ G.windows.length →
      labels ⊆ bandPrimes G.T → m / R ≤ (labels.card : ℝ) →
      (∀ ell ∈ labels, seeds ell ⊆ U ∧ 2 * c₀ * n ≤ ((seeds ell).card : ℝ) ∧
        ∀ v ∈ seeds ell, ∃ F : Finset (V × ℕ),
          F ⊆ members G U ∧ (v, ell) ∈ F ∧ c₂ * m ≤ (F.card : ℝ) ∧
            IsCluster G.windows G.basis G.lattice G.T D₀ F) →
      expandingSet G c₁ cStar dStar U → mixingEstimate G Cmix →
      R⁻¹ ≤ density G U → 0 ≤ Cmix → Cmix ≤ R →
      layerBounds G U c₀ t₀ c₁ L →
      c₁ * graphScale G ≤ c₀ * n →
      2 * Cmix * t₀ * n / graphScale G ≤ density G U / 4 →
      β * n * m ^ 2 ≤ cutConstant * density G U * c₁ * graphScale G * m ^ 2 / 4 →
      SupportedMatching G U H D₀ c₀ c₂ β t₀ P L labels seeds

/-- Uniform matching in a structural branch of §8, with the model and lattice
allowed to vary at every index. The maximizing and layer hypotheses are the
outputs of the expansion and reachability estimates on each selected set. -/
def matchSpectralStatement.{i,u,v,w,z} : Prop :=
  ∀ k d : ℕ, ∃ A : ℕ, 0 < A ∧
    ∀ {ι : Type i} (l : Filter ι) (x : ι → ℝ)
      {N : ι → NilpotentLieGroup.{u,v}} {X : ∀ j, FilteredNilmanifold (N j) k}
      {V : ι → Type w} {E : ι → Type z} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
      {C : PositionBounds} (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) C)
      (R : ι → ℝ) (p : ℝ),
      Tendsto x l atTop → SpScaleSpec.IsSpectralBound l x R → 0 < p →
      (∀ᶠ j in l,
        let S := SpScaleSpec.S (G j).Y (G j).windows.length
        2 ≤ R j ∧ Real.exp (Real.exp (SpScaleSpec.tStar (x j)) / 2) ≤ S ∧
          S ≤ (G j).T ∧ (G j).T ^ (10 : ℕ) ≤ (G j).windows.length ∧
          S ^ (1000 : ℕ) ≤ (primeCount (G j).T : ℝ)) →
      ∃ Q : ℝ, 0 < Q ∧ ∀ᶠ j in l,
        ∀ (U : Finset (V j)) (H D₀ c₀ c₂ β c₁ cStar dStar Cmix t₀ : ℝ)
          (L : ℕ) (labels : Finset ℕ) (seeds : ℕ → Finset (V j)),
          let n : ℝ := U.card
          let m : ℝ := primeCount (G j).T
          let P := R j ^ (A * (L + 3)^2)
          (L : ℝ) ≤ SpScaleSpec.tStar (x j) ^ p →
          GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis H →
          U.Nonempty → H ≤ R j → (G j).diameter ≤ D₀ → D₀ ≤ R j →
          ((G j).J₀ : ℝ) ≤ R j → (Fintype.card (V j) : ℝ) ≤ R j * n →
          (R j)⁻¹ ≤ c₀ → (R j)⁻¹ ≤ c₂ → (R j)⁻¹ ≤ β →
          labels ⊆ bandPrimes (G j).T → m / R j ≤ (labels.card : ℝ) →
          (∀ ell ∈ labels, seeds ell ⊆ U ∧ 2 * c₀ * n ≤ ((seeds ell).card : ℝ) ∧
            ∀ v ∈ seeds ell, ∃ F : Finset (V j × ℕ),
              F ⊆ members (G j) U ∧ (v, ell) ∈ F ∧ c₂ * m ≤ (F.card : ℝ) ∧
                IsCluster (G j).windows (G j).basis (G j).lattice (G j).T D₀ F) →
          expandingSet (G j) c₁ cStar dStar U → mixingEstimate (G j) Cmix →
          (R j)⁻¹ ≤ density (G j) U → 0 ≤ Cmix → Cmix ≤ R j →
          layerBounds (G j) U c₀ t₀ c₁ L →
          c₁ * graphScale (G j) ≤ c₀ * n →
          2 * Cmix * t₀ * n / graphScale (G j) ≤ density (G j) U / 4 →
          β * n * m ^ 2 ≤ cutConstant * density (G j) U * c₁ * graphScale (G j) * m ^ 2 / 4 →
          P ≤ SpScaleSpec.spectralEnvelope Q (x j) ∧
            SupportedMatching (G j) U H D₀ c₀ c₂ β t₀ P L labels seeds

end

end LocalUniformity.SpMatchSpec
