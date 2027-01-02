import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyHorizontal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyVertical
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyCommute

noncomputable section
namespace IndexGeometry.GEO12.ProductEnergy
open CompactProduct LiftBundleGeometry Set Sobolev.Scale
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

section
variable {M : Manifold} {δ : PositiveDensity M} {D : SmoothBundle M ℂ}
    (μ : Sobolev.DensityMeasure δ) (h : D.Metric)

def pair (x y : D.sections) := Sobolev.l2Pair μ h univ x.val y.val

lemma flipPair (x y : D.sections) : conj (pair μ h x y) = pair μ h y x :=
  OrderChange.conjugatePair μ h x y

lemma addLeft (hm : Closed M) (x y z : D.sections) :
    pair μ h (x+y) z = pair μ h x z + pair μ h y z := by
  obtain ⟨U⟩ := partition_exists hm D
  obtain ⟨Z⟩ := model_exists (d := δ) hm U 0
  obtain ⟨W,hw⟩ := CalkinSymbol.l2Model hm μ h Z
  obtain ⟨j,_,hj⟩ := Quantize.smoothMap hm μ Z
  have e (a : D.sections) : pair μ h a z = inner ℂ (W (j z)) (W (j a)) :=
    (hw a z (j a) (j z) ((hj a _).mpr rfl) ((hj z _).mpr rfl)).symm
  rw [e,e,e,map_add,map_add,inner_add_right]

lemma addRight (hm : Closed M) (x y z : D.sections) :
    pair μ h x (y+z) = pair μ h x y + pair μ h x z := by
  rw [← flipPair,addLeft μ h hm,map_add,flipPair,flipPair]

lemma negLeft (hm : Closed M) (x y : D.sections) :
    pair μ h (-x) y = -pair μ h x y :=
  map_neg (show D.sections →+ ℂ from AddMonoidHom.mk' (fun t => pair μ h t y)
    (fun a b => addLeft μ h hm a b y)) x

lemma negRight (hm : Closed M) (x y : D.sections) :
    pair μ h x (-y) = -pair μ h x y := by
  rw [← flipPair,negLeft μ h hm,map_neg,flipPair]

lemma square (hm : Closed M) (x y : D.sections) :
    Grid.normSq μ h (x+y) = Grid.normSq μ h x + Grid.normSq μ h y +
      2 * (pair μ h x y).re := by
  change (pair μ h (x+y) (x+y)).re = (pair μ h x x).re + (pair μ h y y).re + _
  rw [addLeft μ h hm,addRight μ h hm,addRight μ h hm,← flipPair μ h x y]
  simp only [Complex.add_re,Complex.conj_re]
  ring

lemma squareNeg (hm : Closed M) (x y : D.sections) :
    Grid.normSq μ h (x + -y) = Grid.normSq μ h x + Grid.normSq μ h y -
      2 * (pair μ h x y).re := by
  have e : Grid.normSq μ h (-y) = Grid.normSq μ h y := by
    change (pair μ h (-y) (-y)).re = (pair μ h y y).re
    rw [negLeft μ h hm,negRight μ h hm,neg_neg]
  rw [square μ h hm,e,negRight μ h hm,Complex.neg_re]
  ring
end

theorem assemble {d : BundleData} {c : Corners d} (p : Grid c)
    {δ : PositiveDensity d.M} (μ : Sobolev.DensityMeasure δ)
    (u : d.D.total.Metric) (v : c.fourth.total.Metric)
    (h : d.H.total.Metric) (k : d.W.total.Metric)
    (a : ∀ x y, pair μ h (p.pp.hor x) y = pair μ u x (p.mp.hor y))
    (b : ∀ x y, pair μ k (p.pp.ver x) y = pair μ u x (p.pm.ver y))
    (e : ∀ x y, pair μ h (p.mm.ver x) y = pair μ v x (p.mp.ver y))
    (f : ∀ x y, pair μ k (p.mm.hor x) y = pair μ v x (p.pm.hor y))
    (mm : ∀ y, p.mp.hor (p.mm.ver y) = p.pm.ver (p.mm.hor y))
    (pm : ∀ y, p.pp.hor (p.pm.ver y) = p.mm.ver (p.pm.hor y)) :
    p.Energy := by
  have hm := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  refine ⟨δ,μ,u,v,h,k,?_,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨z,w⟩
    change pair μ h (p.pp.hor x + -(show d.H.total.sections from p.mm.ver y)) z +
        pair μ k (p.pp.ver x + (show d.W.total.sections from p.mm.hor y)) w =
      pair μ u x ((show d.D.total.sections from p.mp.hor z) + - -(show d.D.total.sections from p.pm.ver w)) +
        pair μ v y (-(show c.fourth.total.sections from p.mp.ver z) + (show c.fourth.total.sections from p.pm.hor w))
    erw [neg_neg,addLeft μ h hm,negLeft μ h hm,addLeft μ k hm,
      addRight μ u hm,addRight μ v hm,negRight μ v hm,a,b,e,f]
    abel
  · intro x y
    change Grid.normSq μ h (p.pp.hor x + -(show d.H.total.sections from p.mm.ver y)) +
      Grid.normSq μ k (p.pp.ver x + (show d.W.total.sections from p.mm.hor y)) = _
    erw [squareNeg μ h hm,square μ k hm,a,b,mm]
    ring
  · intro x y
    change Grid.normSq μ u ((show d.D.total.sections from p.mp.hor x) + - -(show d.D.total.sections from p.pm.ver y)) +
      Grid.normSq μ v (-(show c.fourth.total.sections from p.mp.ver x) + (show c.fourth.total.sections from p.pm.hor y)) = _
    have cross : (pair μ u ((show d.D.total.sections from p.mp.hor x)) ((show d.D.total.sections from p.pm.ver y))).re =
        (pair μ v ((show c.fourth.total.sections from p.pm.hor y)) ((show c.fourth.total.sections from p.mp.ver x))).re := by
      erw [← flipPair μ u,Complex.conj_re,← a,pm,e]
    erw [neg_neg,add_comm (-(show c.fourth.total.sections from p.mp.ver x)),square μ u hm,squareNeg μ v hm,cross]
    ring

section
variable {M : Manifold} {δ : PositiveDensity M} {D T : SmoothBundle M ℂ}
    (μ : Sobolev.DensityMeasure δ) (h : D.Metric) (k : T.Metric)

lemma sumAdjoint (hm : Closed M) {ι : Type} [Fintype ι] (x : D.sections) (y : T.sections)
    (s : ι → T.sections) (t : ι → D.sections)
    (localAdj : ∀ i, pair μ k (s i) y = pair μ h x (t i)) :
    pair μ k (∑ i, s i) y = pair μ h x (∑ i, t i) := by
  let L : T.sections →+ ℂ := AddMonoidHom.mk' (fun z => pair μ k z y)
    (fun a b => addLeft μ k hm a b y)
  let R : D.sections →+ ℂ := AddMonoidHom.mk' (pair μ h x) (addRight μ h hm x)
  change L (∑ i, s i) = R (∑ i, t i)
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => localAdj i)
end

theorem assembleLocal {d : BundleData} {c : Corners d} (p : Grid c)
    {δ : PositiveDensity d.M} (μ : Sobolev.DensityMeasure δ)
    (u : d.D.total.Metric) (v : c.fourth.total.Metric)
    (h : d.H.total.Metric) (k : d.W.total.Metric)
    (a : ∀ i x y s t, HorizontalFormula d d.A x s i →
      HorizontalFormula c.mp c.a.op y t i → pair μ h s y = pair μ u x t)
    (b : ∀ x y, pair μ k (p.pp.ver x) y = pair μ u x (p.pm.ver y))
    (e : ∀ x y, pair μ h (p.mm.ver x) y = pair μ v x (p.mp.ver y))
    (f : ∀ i x y s t, HorizontalFormula c.mm c.a.op x s i →
      HorizontalFormula c.pm d.A y t i → pair μ k s y = pair μ v x t)
    (mm : ∀ y, p.mp.hor (p.mm.ver y) = p.pm.ver (p.mm.hor y))
    (pm : ∀ y, p.pp.hor (p.pm.ver y) = p.mm.ver (p.pm.hor y)) :
    p.Energy := by
  have hm := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  refine assemble p μ u v h k ?_ b e ?_ mm pm
  · intro x y
    obtain ⟨s,hs,ls⟩ := p.pp.actions.1 x
    obtain ⟨t,ht,lt⟩ := p.mp.actions.1 y
    erw [hs,ht]
    exact sumAdjoint μ u h hm x y s t (fun i => a i x y _ _ (ls i) (lt i))
  · intro x y
    obtain ⟨s,hs,ls⟩ := p.mm.actions.1 x
    obtain ⟨t,ht,lt⟩ := p.pm.actions.1 y
    erw [hs,ht]
    exact sumAdjoint μ v k hm x y s t (fun i => f i x y _ _ (ls i) (lt i))

/-- The same product measure and four tensor metrics realize both chiral identities. -/
theorem energy : Spec.energy := by
  intro d c hc p
  obtain ⟨δ, μ, hμ⟩ := EnergyDensity.existsProduct c hc
  obtain ⟨u, v, h, k, hu, hv, hh, hk⟩ := EnergyMetric.metrics d c hc
  obtain ⟨a, f⟩ := EnergyHorizontal.localized c hc p μ hμ u v h k hu hv hh hk
  obtain ⟨b, e⟩ := EnergyVertical.adjunction c hc p μ hμ u v h k hu hv hh hk
  obtain ⟨mm, pm⟩ := EnergyCommute.commute c hc p μ hμ u v h k hu hv hh hk
  exact assembleLocal p μ u v h k a b e f mm pm

end IndexGeometry.GEO12.ProductEnergy
