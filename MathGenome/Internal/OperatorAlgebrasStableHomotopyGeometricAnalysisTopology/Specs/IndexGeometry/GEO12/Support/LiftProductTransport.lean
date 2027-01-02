import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalizationTools

noncomputable section
open scoped Manifold ContDiff
open Set JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization.ProductTransport
open Psi LiftApproximation LiftBundleGeometry

def trivialBundle (M : Manifold) (r : ℕ) : SmoothBundle M ℂ where
  rank := r
  fiber _ := Fin r → ℂ
  patch _ := univ
  opened _ := isOpen_univ
  covers _ := trivial
  coord _ _ := LinearEquiv.refl _ _
  transition _ _ _ _ := contMDiffOn_const

variable {M X Y : Manifold} {G H : SmoothBundle X ℂ} {S T : SmoothBundle Y ℂ}
  (C : Presentation G H) (D : Presentation S T)

def rectangle (U : Set (X × Y)) (i : C.atlas.Index) (b : D.atlas.Index) :=
  U ∩ ((C.base ⁻¹' (C.atlas.chart i).source) ×ˢ (D.base ⁻¹' (D.atlas.chart b).source))

def pairCoord (i : C.atlas.Index) (b : D.atlas.Index) (p : X × Y) :=
  (C.atlas.chart i (C.base p.1), D.atlas.chart b (D.base p.2))

/-- Independent of the local matrix entry. The auxiliary bundles have arbitrary
ranks. Smooth maps into and out of them can be composed via Spatial.factors. -/
structure Realization (U : Set (X × Y)) (f : X × Y → M)
    (i j : C.atlas.Index) (b : D.atlas.Index)
    (A : ProductChart M.dim X.dim Y.dim) (K : Set M) (r s : ℕ) where
  N : Manifold
  closed : Closed N
  axes : ProductChart N.dim X.dim Y.dim
  same : HEq axes A
  change : Transport (trivialBundle M r) (trivialBundle M s)
    (trivialBundle N r) (trivialBundle N s)
  left : ∀ x u, change.left x u = u
  right : ∀ x u, change.right x u = u
  compatible : change.Compatible
  atlas : Presentation (trivialBundle N r) (trivialBundle N s)
  outIdx : atlas.atlas.Index
  inIdx : atlas.atlas.Index
  diagonal : j = i → inIdx = outIdx
  charts : ∀ a l, (a = i ∧ l = outIdx) ∨ (a = j ∧ l = inIdx) →
    (∀ m, atlas.base (change.e m) ∈ (atlas.atlas.chart l).source ↔
      m ∈ f '' rectangle C D U a b) ∧
    ∀ p ∈ rectangle C D U a b,
      atlas.atlas.chart l (atlas.base (change.e (f p))) =
        axes.coord.symm (pairCoord C D a b p) ∧
      ∀ ξ : Cotangent M (f p),
        axes.active (WithLp.toLp 2 fun k =>
          ξ ((mfderiv M.model N.model change.e (f p)).inverse
            (chartBasis (atlas.center l) (change.e (f p)) k))) =
          WithLp.toLp 2 (fun k => ξ (mfderiv X.model M.model
            (fun t => f (t,p.2)) p.1 (chartBasis (C.center a) p.1 k)))
  withinPatch : ∀ (u : TestSpace (patch C.atlas j)) (v : TestSpace (patch D.atlas b)),
    tsupport u ×ˢ tsupport v ⊆ pairCoord C D j b '' rectangle C D U j b →
    axes.coord.symm '' (tsupport u ×ˢ tsupport v) ⊆ patch atlas.atlas inIdx
  cuts : BundleCalculus.Cutoffs atlas.atlas
  count : ℕ
  slot : Fin count → cuts.I
  index : ∀ k, cuts.idx (slot k) = outIdx
  unity : ∀ x ∈ K, ∑ k, BundleCalculus.liftCut atlas.atlas (cuts.idx (slot k))
    (cuts.outCut (slot k)) (atlas.base (change.e x)) = 1

def Available (U : Set (X × Y)) (f : X × Y → M) (A : ProductChart M.dim X.dim Y.dim) :=
  ∀ (i j : C.atlas.Index) (b : D.atlas.Index),
    (rectangle C D U i b).Nonempty → (rectangle C D U j b).Nonempty →
    ∀ K : Set M, IsCompact K → K ⊆ f '' rectangle C D U i b →
    ∀ r s, Nonempty (Realization C D U f i j b A K r s)

def horizontal : Prop := ∀ (d : BundleData) (g : ProductFrames d) (a : Fin d.P.n)
    {G H : SmoothBundle d.X ℂ} {S T : SmoothBundle d.F ℂ}
    (C : Presentation G H) (D : Presentation S T),
    Available C D (d.P.U a ×ˢ univ) (d.Z.enter a) g.horizontal

def vertical : Prop := ∀ (d : BundleData) (g : ProductFrames d) (a : Fin d.P.n)
    {G H : SmoothBundle d.F ℂ} {S T : SmoothBundle d.X ℂ}
    (C : Presentation G H) (D : Presentation S T),
    Available C D (univ ×ˢ d.P.U a) (d.Z.enter a ∘ Prod.swap) g.vertical

end IndexGeometry.GEO12.LiftLocalization.ProductTransport
