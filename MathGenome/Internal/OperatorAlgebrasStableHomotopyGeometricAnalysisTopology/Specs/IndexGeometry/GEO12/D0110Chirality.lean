import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open Geometry Forms Spin Kahler C0504 Total
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}
  {C : FirstOrderComplex M ℂ (A.n+1)}

abbrev Coordinates (A : ComplexAtlas M) (W : SmoothBundle M ℂ)
    (C : FirstOrderComplex M ℂ (A.n+1)) :=
  ∀ (j : Fin (A.n+1)) (x : M), (C.B j).fiber x ≃ₗ[ℂ] ↥(Fiber A W j.val x)

def readForm (e : Coordinates A W C) (j : Fin (A.n+1)) (s : Sec (C.B j)) :
    BundleForm W j.val := fun x => (e j x (s x)).val

def induced (h : W.Metric) (e : Coordinates A W C) (j : Fin (A.n+1))
    (x : M) (b : Frame M x) (u v : (C.B j).fiber x) : ℂ :=
  (j.val.factorial : ℂ)⁻¹ * ∑ t : Fin j.val → Fin M.dim,
    h.h x ((e j x u).val (b ∘ t)) ((e j x v).val (b ∘ t))

structure Presentation (H : HolomorphicBundle A W) (g : RiemannianMetric M)
    (h : W.Metric) (C : FirstOrderComplex M ℂ (A.n+1)) where
  e : Coordinates A W C
  smooth : ∀ j s, (C.B j).SectionOn Set.univ s ↔ SmoothForm (readForm e j s)
  pairing : ∀ (b : ∀ x : M, Frame M x), (∀ x, orthonormal g x (b x)) →
    ∀ j U, IsOpen U → ∀ s t, (C.B j).SectionOn U s → (C.B j).SectionOn U t →
      ScalarOn M U (fun x => induced h e j x (b x) (s x) (t x))
  differential : ∀ i j : Fin (A.n+1), ∀ (a : i.val + 1 = j.val) (s : (C.B i).sections),
    Dolbeault H (Direct.bi (readForm e i s.val))
      (Direct.bi (a.symm ▸ readForm e j ((C.d i j a).act s).val : BundleForm W (i.val+1)))

def chiralResult : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W)
    (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
    Represents H D (fun a => form A (gramH H h a)) →
    ∀ (T : CanonicalExterior A g h D) (μ : Heat.Volume g), C05_02.Volume g μ.ν →
    ∀ C : FirstOrderComplex M ℂ (A.n+1), C.Elliptic → ∀ P : Presentation H g h C,
    ∃ B : C.Adjoints, B.density = μ.d ∧
      (∀ j x b, orthonormal g x b → ∀ u v, (B.metric j).h x u v = induced h P.e j x b u v) ∧
      ∀ (J : Module.End ℂ T.E.sections), (∀ s x, (J s).val x = T.G.gamma x (s.val x)) →
      ∀ p : Fin 2, ∃ parts : Module.End.eigenspace J ((-1 : ℂ)^p.val) ≃ₗ[ℂ] C01_05.Forms C p,
        ∀ s : Module.End.eigenspace J ((-1 : ℂ)^p.val), dirac T.K s.val.val = 0 ↔ C01_05.D C B p (1-p) (parts s) = 0
end IndexGeometry.GEO12.D01_10
