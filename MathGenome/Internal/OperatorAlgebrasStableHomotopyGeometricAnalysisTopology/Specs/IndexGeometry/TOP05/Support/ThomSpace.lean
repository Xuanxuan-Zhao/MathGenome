import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces

noncomputable section
open JointGeometry.Spectra.Specs JointTopology Bundle
namespace IndexGeometry.TOP05.Thom

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y]

def pullMetric (V : VBundle 𝕜 X) (g : V.Metric) (f : C(Y,X)) :
    (V.pullback f).Metric where
  inner x := g.inner (f x)
  symm x := g.symm (f x)
  add x := g.add (f x)
  smul x := g.smul (f x)
  pos x := g.pos (f x)
  continuous := by
    let W := V.pullback f
    let p : (W.sum W).Total → (V.sum V).Total := fun z => ⟨f z.1,z.2⟩
    have hp : Continuous p := by
      apply (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
      have hd := (FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous
      have hl := Pullback.continuous_lift V.F V.E (f : Y → X)
      exact (hl.comp hd.fst).prodMk (hl.comp hd.snd)
    exact g.continuous.comp hp

variable (V : PlaneBundle 𝕜 X) (g : V.Metric)

def levelMap (f : C(Y,X)) (n : ℕ) : C(Level (V.pullback f).rank n, Level V.rank n) :=
  ⟨fun y => ⟨f y.val,y.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pullbackMetric (f : C(Y,X)) : (V.pullback f).Metric :=
  fun n => pullMetric (V.part n) (g n) (levelMap V f n)

def pullbackTotal (f : C(Y,X)) : C((V.pullback f).Total, V.Total) where
  toFun z := ⟨z.1, ⟨levelMap V f z.1 z.2.1,z.2.2⟩⟩
  continuous_toFun := by
    apply continuous_sigma_iff.mpr
    intro n
    exact continuous_sigmaMk.comp (Pullback.continuous_lift (V.part n).F
      (V.part n).E (levelMap V f n : _ → _))

def normSq (p : V.Total) : ℝ :=
  RCLike.re ((g p.1).inner p.2.1 p.2.2 p.2.2)

abbrev Disk := {p : V.Total // normSq V g p ≤ 1}
def boundary : Set (Disk V g) := {p | normSq V g p.val = 1}
abbrev Sphere := ↥(boundary V g)

abbrev Augmented := Disk V g ⊕ (PUnit : Type u)
def atInfinity : Augmented V g → Prop := Sum.elim (· ∈ boundary V g) (fun _ => True)

def space : BasedSpace.{u} :=
  based (Quot (collapseRel (atInfinity V g))) (Quot.mk _ (Sum.inr PUnit.unit))

def mk : C(Disk V g, space V g) :=
  ⟨fun p => Quot.mk _ (Sum.inl p), continuous_quot_mk.comp continuous_inl⟩

variable {Z : Type u} [TopologicalSpace Z]
  (W : PlaneBundle 𝕜 Z) (h : W.Metric)

def diskMap (F : C(V.Total, W.Total))
    (e : ∀ p, normSq W h (F p) = normSq V g p) : C(Disk V g, Disk W h) :=
  ⟨fun p => ⟨F p.val, (e p.val).symm ▸ p.property⟩,
    (F.continuous.comp continuous_subtype_val).subtype_mk _⟩

def sphereMap (F : C(V.Total, W.Total))
    (e : ∀ p, normSq W h (F p) = normSq V g p) : C(Sphere V g, Sphere W h) :=
  ⟨fun p => ⟨diskMap V g W h F e p.val, (e p.val.val).trans p.property⟩,
    ((diskMap V g W h F e).continuous.comp continuous_subtype_val).subtype_mk _⟩

def map (F : C(V.Total, W.Total))
    (e : ∀ p, normSq W h (F p) = normSq V g p) :
    BasedMap (space V g) (space W h) := by
  let d := diskMap V g W h F e
  let a : Augmented V g → Augmented W h := Sum.map d id
  have ha : ∀ p, atInfinity V g p → atInfinity W h (a p) := by
    rintro (p|p) hp
    · exact (e p.val).trans hp
    · trivial
  exact ⟨⟨Quot.lift (fun p => Quot.mk (collapseRel (atInfinity W h)) (a p))
    (fun p q r => Quot.sound ⟨ha p r.1,ha q r.2⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp (d.continuous.sumMap continuous_id))⟩,rfl⟩

def pullbackMap (f : C(Z,X)) :
    BasedMap (space (V.pullback f) (pullbackMetric V g f)) (space V g) :=
  map _ _ _ _ (pullbackTotal V f) (fun _ => rfl)

def isometryMap {f : C(X,Z)} (A : V.MapOver W f)
    (iso : ∀ x v, W.inner h (f x) (A.linear x v) (A.linear x v) = V.inner g x v v) :
    BasedMap (space V g) (space W h) :=
  map V g W h ⟨fun p => W.point (f (V.proj p)) (A.linear (V.proj p) (V.vector p)),
    A.continuous⟩ (by
      rintro ⟨n,⟨⟨x,hx⟩,v⟩⟩
      subst n
      exact congrArg RCLike.re (iso x v))

end IndexGeometry.TOP05.Thom
namespace IndexGeometry.TOP05.ThomSpec

def pullbackMetricType.{u,v} := BundleSpec.signature (@Thom.pullbackMetric.{u,v})
def pullbackTotalType.{u,v} := BundleSpec.signature (@Thom.pullbackTotal.{u,v})
def normSqType.{u} := BundleSpec.signature (@Thom.normSq.{u})
def DiskType.{u} := BundleSpec.signature (@Thom.Disk.{u})
def boundaryType.{u} := BundleSpec.signature (@Thom.boundary.{u})
def SphereType.{u} := BundleSpec.signature (@Thom.Sphere.{u})
def spaceType.{u} := BundleSpec.signature (@Thom.space.{u})
def mkType.{u} := BundleSpec.signature (@Thom.mk.{u})
def diskMapType.{u} := BundleSpec.signature (@Thom.diskMap.{u})
def sphereMapType.{u} := BundleSpec.signature (@Thom.sphereMap.{u})
def mapType.{u} := BundleSpec.signature (@Thom.map.{u})
def pullbackMapType.{u} := BundleSpec.signature (@Thom.pullbackMap.{u})
def isometryMapType.{u} := BundleSpec.signature (@Thom.isometryMap.{u})

end IndexGeometry.TOP05.ThomSpec
