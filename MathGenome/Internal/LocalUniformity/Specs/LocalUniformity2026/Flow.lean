import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Transport

open Filter

namespace LocalUniformity.FlowSpec

open SpInvariantSpec SpKernelSpec SpRecordsSpec

noncomputable section

/-- The common root expression, uniform on every fixed enlargement of the root window. -/
def RootFlow.{a,u,v} {ι : Type a} (l : Filter ι) (R : RootData.{a,u,v} ι)
    (Cgroup Cvector : ℕ) (Cleft : ℕ → ℕ) : Prop :=
  ∃ (K : (i : ι) → Subgroup (R.group i).G)
    (Vstar : (i : ι) → (R.group i).Algebra)
    (L : (i : ι) → ℝ → (R.group i).G),
    ControlledWith l R Cleft (fun i (_ : Unit) => L i) ∧
    (∀ᶠ i in l,
      (R.basis i).subgroupHeightAtMost (K i) (logScale R i ^ Cgroup) ∧
      (∀ x y : K i, x * y = y * x) ∧
      (∀ x : ℝ, (R.group i).exp (x • Vstar i) ∈ K i) ∧
      ‖(R.basis i).basis.equivFun (Vstar i)‖ ≤ R.scale i ^ Cvector) ∧
    ∀ C : ℝ, 0 < C → ∀ᶠ i in l, ∀ t ∈ window R i C,
      R.trajectory i t = L i t * (R.group i).exp (Real.log (t / R.root i) • Vstar i)

/-- Start the descent in the ambient group, with centre zero and the original
orientation. The prime hypothesis and the initial record density use the full band. -/
def rootFlowStatement.{a,u,v} : Prop :=
  ∀ (D d k m H : ℕ) (Δ : ℝ) (b : ℕ → ℕ),
    1 ≤ D → d ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta →
    Monotone b → 1 ≤ b 0 →
    ∃ Cgroup Cvector : ℕ, ∃ Cleft : ℕ → ℕ,
    ∀ Cg : ℝ, 1 ≤ Cg →
    ∀ {ι : Type a} (l : Filter ι) (R : RootData.{a,u,v} ι)
      (E : (i : ι) → SpGapsSpec.Record (R.vertices i) → ℝ → (R.group i).G)
      (η : (i : ι) → SpGapsSpec.Record (R.vertices i) → (R.group i).G),
      R.dimension = d → R.filtrationDegree = k →
      Tendsto R.scale l atTop →
      SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale →
      (∀ᶠ i in l,
        SpGapsSpec.IsRetainedList Cg (R.scale i) (R.primeScale i) (R.radius i)
          (R.positions i) (R.records i) ∧
        R.scale i / Cg ≤ R.root i ∧ R.root i ≤ Cg * R.scale i ∧
        (logScale R i)⁻¹ * (R.vertices i : ℝ) * (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2
          ≤ ((R.records i).card : ℝ)) →
      LogPolynomialWith l R m H R.trajectory →
      ControlledWith l R b (fun i (e : ↥(R.records i)) => E i e) →
      (∀ᶠ i in l,
        (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b 0) ∧
        ‖ChartSpec.logCoords (R.basis i).basis (R.trajectory i (R.root i))‖ ≤ logScale R i ^ b 0) →
      (∀ᶠ i in l, ∀ e ∈ R.records i, η i e ∈ (R.model i).lattice ∧
        ∀ t, R.trajectory i (dilation R i 0 1 e * t) = E i e t * R.trajectory i t * η i e) →
      RootFlow l R Cgroup Cvector Cleft

/-- The output on a single ball. The transported factors exhibit the same root
expression for every vertex, including vertices absent from the descent sublists. -/
def OnTransportedBall.{u,v,w,z} {L : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold L k} {V : Type w} {E : Type z}
    [Fintype V] [Fintype E] {F : PositionBounds}
    (G : ComparisonGraph X d V E F) (J : Lift G) (B : Finset V) (root : V)
    (T₁ ρ : V → ℝ → L.G) (mstar : ℕ) (Cgrid Cgroup Cvector Cleft : ℕ) : Prop :=
  let N := TransportSpec.scale G
  let S := Real.log N
  let H := liftLength J
  let y := TransportSpec.position G
  ∃ (K : Subgroup L.G) (Vstar : L.Algebra)
    (h₀ L₀ : ℝ → L.G) (R : V → ℝ) (P : V → ℝ → L.G) (κ : V → G.lattice),
    IsRationalAbelianAtHeight X.lattice K G.basis (S ^ Cgroup) ∧
    (∀ s : ℝ, L.exp (s • Vstar) ∈ K) ∧
    (∀ j, |G.basis.repr Vstar j| ≤ N ^ Cvector) ∧
    R root = 1 ∧ 0 < mstar ∧ (mstar : ℝ) ≤ S ^ Cgrid ∧
    ∀ x ∈ B,
      (∀ t, T₁ x (H * t) = P x t * h₀ (R x * t) * (κ x : L.G)) ∧
      let c := R x / (H * y root)
      let Lstar := fun t => P x (t / H) * L₀ (R x * (t / H))
      let ρstar := fun t => (κ x : L.G) * ρ x t
      0 < c ∧ HasControlledLeftFactor G.basis (liftWindow J x) (S ^ Cleft) Lstar ∧
      X.OnGrid (mstar : ℝ) G.lattice ρstar ∧
      ∀ t ∈ (liftWindow J x).points,
        h₀ (R x * (t / H)) = L₀ (R x * (t / H)) * L.exp (Real.log (c * t) • Vstar) ∧
        J.trajectory x t = Lstar t * L.exp (Real.log (c * t) • Vstar) * ρstar t

/-- Equation (flow6) for the entire ball of a split graph, with the supplied
common sampling integer and with exponents fixed before the moving data. -/
def flowStatement.{a,u,v,w,z} : Prop :=
  ∀ (D d k Csplit Cmodel Cgrid : ℕ) (Δ : ℝ),
    1 ≤ D → d ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ Cgroup Cvector Cleft : ℕ,
    ∀ (Cball : ℝ) (F : PositionBounds), 0 < Cball →
    ∀ {ι : Type a} (l : Filter ι) (L : ι → NilpotentLieGroup.{u,v})
      (X : (i : ι) → FilteredNilmanifold (L i) k)
      (V : ι → Type w) (E : ι → Type z) [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
      (G : (i : ι) → ComparisonGraph (X i) d (V i) (E i) F)
      (J : (i : ι) → Lift (G i))
      (retained : (i : ι) → Finset (E i)) (root : (i : ι) → V i) (r mstar : ι → ℕ)
      (T₁ ρ : (i : ι) → V i → ℝ → (L i).G) (edgeConstant : (i : ι) → E i → (G i).lattice),
      let N := fun i => TransportSpec.scale (G i)
      let S := fun i => Real.log (N i)
      let B := fun i => SpBallSpec.ball (G i).incidence (retained i) (root i) (r i)
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D Δ S (fun i => (G i).T) →
      (∀ᶠ i in l,
        1 ≤ r i ∧ (r i : ℝ) ≤ Cball * S i ∧
        (∀ e ∈ retained i, (G i).incidence.reverse e ∈ retained i) ∧
        (S i)⁻¹ * ((B i).card : ℝ) * (SpRecordsSpec.primeCount (G i).T : ℝ)^2 ≤
          (SpBallSpec.distinctInternalCount (G i).incidence (retained i) (B i) : ℝ) ∧
        GridDSpec.ControlledModel (X i) (G i).lattice (G i).basis (S i ^ Cmodel) ∧
        (G i).diameter ≤ S i ^ Cmodel ∧
        (∀ x, HasRescaledHeightAtMost (X i).toFilteredLieGroup (G i).basis
          (liftLength (J i)) (N i ^ Csplit) (T₁ i x)) ∧
        (∀ e t, T₁ i ((G i).incidence.src e) (((G i).incidence.q e : ℕ) * t) =
          liftError (J i) e t * T₁ i ((G i).incidence.dst e) (((G i).incidence.p e : ℕ) * t) *
            (edgeConstant i e : (L i).G)) ∧
        0 < mstar i ∧ (mstar i : ℝ) ≤ S i ^ Cgrid ∧
        (∀ x ∈ B i, (X i).OnGrid (mstar i : ℝ) (G i).lattice (ρ i x) ∧
          ∀ t, (J i).trajectory x t = T₁ i x t * ρ i x t)) →
      ∀ᶠ i in l,
        OnTransportedBall (G i) (J i) (B i) (root i) (T₁ i) (ρ i) (mstar i)
          Cgrid Cgroup Cvector Cleft

end

end LocalUniformity.FlowSpec
