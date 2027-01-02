import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_01

noncomputable section
namespace IndexGeometry.GEO12.D01_02
open IndexGeometry.TOP05 RelativeKSpec SymbolSpec BundleKSpec GluingSpec
open scoped OnePoint Manifold

abbrev Covectors (U : Manifold) := Σ x : U, Cotangent U x

/-- An open inclusion up to smooth change of coordinates. -/
structure Inclusion (U M : Manifold) where
  f : U → M
  smooth : Smooth U M f
  embedding : Topology.IsOpenEmbedding f
  regular : ∀ x, Function.Bijective (mfderiv U.model M.model f x)

variable {U M : Manifold}

def lift (C : SymbolSpec.Model M) (i : Inclusion U M) (p : Covectors U) : C.V.Total :=
  let L := LinearEquiv.ofBijective (mfderiv U.model M.model i.f p.1).toLinearMap
    (i.regular p.1)
  C.V.point (i.f p.1) ((C.dual _).symm (p.2.comp L.symm.toLinearMap))

def ExtendsByZero {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] [T2Space Y] [LocallyCompactSpace Z] [T2Space Z]
    (j : Y → Z) (e : compactSupport 0 Y →+ compactSupport 0 Z) : Prop :=
  ∃ (c : C(OnePoint Z,OnePoint Y)) (p : K0 (OnePoint Y) →+ K0 (OnePoint Z)),
    (∀ y, c ↑(j y) = ↑y) ∧
    (∀ x, x ∉ Set.range (fun y => (↑(j y) : OnePoint Z)) → c x = ∞) ∧
    BundleGroup.Pulls c p ∧ ∀ z, (e z).val = p z.val

/-- The D01.01 index with the disk comparison fixed by radial compression
and descent, including the case of empty sphere bundle. -/
structure Ambient (M : Manifold) (C : SymbolSpec.Model M) where
  [haus : T2Space C.V.Total]
  [localCompact : LocallyCompactSpace C.V.Total]
  [compact : CompactSpace (Ball C)]
  closed : IsClosed (A C)
  radial : C.V.Total → Ball C
  formula : ∀ p, (radial p).val = C.V.point (C.V.proj p)
    ((1 + Real.sqrt (Thom.normSq C.V C.g p))⁻¹ • C.V.vector p)
  d : pairSpace (A C) closed ≃ₜ OnePoint C.V.Total
  e : compactSupport 0 C.V.Total ≃+ RelativeKSpec.relative (A C) closed
  t : Classes (A C) ≃ RelativeKSpec.relative (A C) closed
  infinity : d (pairSpace (A C) closed).point = ∞
  interior : ∀ y, d (collapse (A C) closed (radial y)) = ↑y
  pull : ∀ (z : compactSupport 0 C.V.Total) E F, z.val = ofBundle E - ofBundle F →
    (e z).val = ofBundle (E.pullback ⟨d,d.continuous⟩) -
      ofBundle (F.pullback ⟨d,d.continuous⟩)
  additive : ∀ a b, t (add a b) = t a + t b
  descent : ∀ a z, t (RelativeKSpec.mk a) = z ↔ ∃ G r, Descends closed a G r ∧
    z.val = ofBundle G - ofBundle (.trivial ℂ (pairSpace (A C) closed) r)
  index : compactSupport 0 C.V.Total →+ ℤ
  computes : ∀ {D T : SmoothBundle M ℂ} {m : ℝ} {P : Psi.Action D T} {σ : Psi.Symbol D T},
    Psi.Elliptic m P → Psi.PrincipalSymbol m P σ →
    (∃ a, D01_01.Clutches C σ a) ∧ ∀ a, D01_01.Clutches C σ a →
      D01_01.HasIndex m P (index (e.symm (t (RelativeKSpec.mk a))))

abbrev FamilyIndex := ∀ (M : Manifold), Closed M → ∀ C : SymbolSpec.Model M, Ambient M C

def excision : Prop :=
  ∃ I : FamilyIndex, ∀ U : Manifold, (∃ M : Manifold, Closed M ∧ Nonempty (Inclusion U M)) →
    ∃ (_ : TopologicalSpace (Covectors U)) (_ : T2Space (Covectors U))
      (_ : LocallyCompactSpace (Covectors U)) (ind : compactSupport 0 (Covectors U) →+ ℤ),
    ∀ (M : Manifold) (hm : Closed M) (C : SymbolSpec.Model M) (i : Inclusion U M),
      let B := I M hm C
      letI := B.haus
      letI := B.localCompact
      Topology.IsOpenEmbedding (lift C i) ∧
      ∃ e, ExtendsByZero (lift C i) e ∧ ∀ a, B.index (e a) = ind a
end IndexGeometry.GEO12.D01_02
