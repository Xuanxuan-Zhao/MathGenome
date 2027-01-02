import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_10
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_07
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Roots
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110Chirality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110Todd
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110Radial
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open Forms Geometry Kahler SupertraceDensity C0504.Direct.Local MeasureTheory
open Support.DolbeaultSquare
attribute [local instance] C05_05.meas
variable {M : Manifold} {A : ComplexAtlas M} {W : SmoothBundle M ℂ}
  {g : RiemannianMetric M} {H : HolomorphicBundle A W}


open private coeffDiff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
set_option maxHeartbeats 800000
variable {q : ℕ} {u v : BiForm W 0 q} {s t : BiForm W 0 (q+1)}

lemma smooth_add (hu : SmoothBiForm A u) (hv : SmoothBiForm A v) :
    SmoothBiForm A (u+v) := by
  constructor
  · intro U ho X Y hx hy a i
    simp only [Pi.add_apply, AlternatingMap.add_apply, map_add]
    exact ContMDiffOn.add (hu.1 U ho X Y hx hy a i) (hv.1 U ho X Y hx hy a i)
  · intro x w z
    refine ⟨fun i => ?_, fun j => Fin.elim0 j⟩
    simp only [Pi.add_apply, AlternatingMap.add_apply, smul_add,
      (hu.2 x w z).1 i, (hv.2 x w z).1 i]

lemma smooth_smul (c : ℂ) (hu : SmoothBiForm A u) : SmoothBiForm A (c • u) := by
  constructor
  · intro U ho X Y hx hy a i
    simp only [Pi.smul_apply, AlternatingMap.smul_apply, map_smul, smul_eq_mul]
    exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ c))
      (hu.1 U ho X Y hx hy a i)
  · intro x w z
    refine ⟨fun i => ?_, fun j => Fin.elim0 j⟩
    simp only [Pi.smul_apply, AlternatingMap.smul_apply, (hu.2 x w z).1 i]
    exact smul_comm _ _ _

lemma graph_zero : Dolbeault H (0 : BiForm W 0 q) 0 := by
  refine ⟨zeroSmooth, zeroSmooth, ?_⟩
  intros
  unfold antiDerivative coefficient
  simp

lemma graph_add (hu : Dolbeault H u s) (hv : Dolbeault H v t) :
    Dolbeault H (u+v) (s+t) := by
  refine ⟨smooth_add hu.1 hv.1, smooth_add hu.2.1 hv.2.1, ?_⟩
  intro a b x hx r w z
  have add {k} (l m : BiForm W 0 k) (p : Fin k → Space A.n) :
      coefficient H (l+m) a b r p z =
        coefficient H l a b r p z + coefficient H m a b r p z := by
    funext
    simp [coefficient]
  rw [add, Pi.add_apply, hu.2.2 a b x hx, hv.2.2 a b x hx, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add, ← mul_add]
  congr 1
  unfold antiDerivative
  rw [fderiv_add ((coeffDiff H u hu.1 a b x hx.1 hx.2 r _ z).differentiableAt (by simp))
    ((coeffDiff H v hv.1 a b x hx.1 hx.2 r _ z).differentiableAt (by simp))]
  simp only [add_apply]
  ring

lemma graph_smul (c : ℂ) (hu : Dolbeault H u s) : Dolbeault H (c • u) (c • s) := by
  refine ⟨smooth_smul c hu.1, smooth_smul c hu.2.1, ?_⟩
  intro a b x hx r w z
  have mul {k} (l : BiForm W 0 k) (p : Fin k → Space A.n) (y : Space A.n) :
      coefficient H (c • l) a b r p z y = c * coefficient H l a b r p z y := by
    simp [coefficient]
  rw [mul, hu.2.2 a b x hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [antiScale ((coeffDiff H u hu.1 a b x hx.1 hx.2 r (fun j => w (i.succAbove j)) z).differentiableAt
    (by simp)) c (Filter.Eventually.of_forall (mul u _))]
  ring


theorem mem_cycles : u ∈ cycles H q ↔ Dolbeault H u 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  exact Submodule.span_induction (p := fun x _ => Dolbeault H x 0)
    (fun _ hx => hx) graph_zero (fun _ _ _ _ hx hy => by simpa using graph_add hx hy)
    (fun c _ _ hx => by simpa using graph_smul c hx) h

theorem mem_boundaries : u ∈ boundaries H q ↔ exactForm H q u := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  cases q with
  | zero =>
    simp [boundaries, exactForm] at h
    exact h
  | succ k =>
    simp only [boundaries, exactForm] at h ⊢
    refine Submodule.span_induction (p := fun x _ => ∃ y, Dolbeault H y x)
      (fun _ hx => hx) ⟨0, graph_zero⟩ ?_ ?_ h
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a+b, graph_add ha hb⟩
    · rintro c _ _ ⟨a, ha⟩
      exact ⟨c • a, graph_smul c ha⟩

theorem boundaries_le_cycles : boundaries H q ≤ cycles H q := by
  intro x hx
  rw [mem_cycles]
  rw [mem_boundaries] at hx
  cases q with
  | zero =>
    rw [exactForm] at hx
    rw [hx]
    exact graph_zero
  | succ k =>
    rw [exactForm] at hx
    obtain ⟨_, h⟩ := hx
    exact zeroSquare h

open Characteristic Roots Polynomial in
theorem todd_diagonal (n k : ℕ) (a : Fin n → ℂ) :
    toddPoly k (Matrix.diagonal a) =
    ((∏ i, ah k (z (normFactor * a i))) *
      expSeries k (z (chernPoly 1 (Matrix.diagonal a) / 2))).coeff k := by
  rw [(complexRoots n k a).2.2, (chernExpansion n k a).1]
  exact (spinProducts n k (fun i => normFactor * a i)).2.1.symm


open Spin C05_05 C01_05 Sobolev.Scale
open private squareD vanishing alternating from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
open private harmonicZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02

abbrev Harmonics {n : ℕ} (C : FirstOrderComplex M ℂ n) (B : C.Adjoints) (p : Fin 2) :=
  ∀ i : Degree n p, ↥(C.harmonic B i.val)

/-- A common geometric realization of the elliptic complex and the local index formula. -/
structure Model (H : HolomorphicBundle A W) (g : RiemannianMetric M) (D : W.Connection) where
  μ : Heat.Volume g
  vol : C05_02.Volume g μ.ν
  C : FirstOrderComplex M ℂ (A.n+1)
  elliptic : C.Elliptic
  adj : C.Adjoints
  ν : Sobolev.DensityMeasure adj.density
  closedForms : ∀ i, C.cycles i ≃ₗ[ℂ] cycles H i.val
  exactForms : ∀ i, (C.boundaries i).map (closedForms i).toLinearMap =
    (boundaries H i.val).comap (cycles H i.val).subtype
  E : SmoothBundle M ℂ
  K : CliffordModule g E
  G : Grading K
  balls : ∀ x, LocalSpin G A.n W.rank x
  localFormula : ∀ (F : Adapted A g) x, x ∈ F.U →
    density (balls x).Q (balls x).s = integrand D F x
  parts : ∀ (J : Module.End ℂ E.sections), (∀ s x, (J s).val x = G.gamma x (s.val x)) →
    ∀ p : Fin 2, Module.End.eigenspace J ((-1 : ℂ)^p.val) ≃ₗ[ℂ] C01_05.Forms C p
  diracZero : ∀ (J : Module.End ℂ E.sections) hJ (p : Fin 2)
    (s : Module.End.eigenspace J ((-1 : ℂ)^p.val)),
    dirac K s.val.val = 0 ↔ C01_05.D C adj p (1-p) (parts J hJ p s) = 0

variable {D : W.Connection}

def Model.decompose (R : Model H g D) (P J : Module.End ℂ R.E.sections)
    (hP : ∀ s, (P s).val = dirac R.K s.val)
    (hJ : ∀ s x, (J s).val x = R.G.gamma x (s.val x)) (p : Fin 2) :
    nullSpace P J ((-1 : ℂ)^p.val) ≃ₗ[ℂ] Harmonics R.C R.adj p := by
  let Z := nullSpace P J ((-1 : ℂ)^p.val)
  let L := R.parts J hJ p
  let incl : Z →ₗ[ℂ] Module.End.eigenspace J ((-1 : ℂ)^p.val) :=
    Submodule.inclusion inf_le_right
  let T : Parts R.C := fun j => Classical.choice (partition_exists R.K.closed (R.C.B j))
  have hz (s : Z) : C01_05.D R.C R.adj p (1-p) (L (incl s)) = 0 := by
    apply (R.diracZero J hJ p (incl s)).mp
    change dirac R.K s.val.val = 0
    rw [← hP, show P s.val = 0 from s.property.1]
    rfl
  have hh (s : Z) (i : Degree (A.n+1) p) : L (incl s) i ∈ R.C.harmonic R.adj i.val := by
    change R.C.laplacian R.adj i.val (L (incl s) i) = 0
    rw [← squareD R.K.closed R.ν T R.elliptic (q := 1-p) rfl (L (incl s)) i, hz]
    have zero : C01_05.extend R.C (1-p) 0 = 0 := by
      funext j
      simp [C01_05.extend]
    change R.C.parityOperator R.adj (C01_05.extend R.C (1-p) 0) i.val = 0
    rw [zero, map_zero]
    rfl
  let F : Z →ₗ[ℂ] Harmonics R.C R.adj p :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp (L.toLinearMap.comp incl)).codRestrict
      (R.C.harmonic R.adj i.val) (fun s => hh s i)
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a b hab
    have he : L (incl a) = L (incl b) :=
      funext fun i => congrArg Subtype.val (congrFun hab i)
    exact Submodule.inclusion_injective inf_le_right (L.injective he)
  · intro f
    let v : C01_05.Forms R.C p := fun i => (f i).val
    let s := L.symm v
    have he : L s = v := L.apply_symm_apply _
    have hk : P s.val = 0 := by
      apply Subtype.ext
      rw [hP]
      apply (R.diracZero J hJ p s).mpr
      change C01_05.D R.C R.adj p (1-p) (L s) = 0
      rw [he]
      exact vanishing R.K.closed R.ν T R.elliptic rfl v (fun i => (f i).property)
    exact ⟨⟨s.val, hk, s.property⟩, funext fun i => Subtype.ext (congrFun he i)⟩

private def quotientEquiv {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (P : Submodule ℂ V) (Q : Submodule ℂ U)
    (L : V ≃ₗ[ℂ] U) (h : P.map L.toLinearMap = Q) : (V ⧸ P) ≃ₗ[ℂ] (U ⧸ Q) :=
  Submodule.Quotient.equiv P Q L h

def Model.classes (R : Model H g D) (i : Fin (A.n+1)) :
    R.C.Cohomology i ≃ₗ[ℂ] Cohomology H i.val :=
  by
    let e := quotientEquiv (V := ↥(R.C.cycles i)) (U := ↥(cycles H i.val))
      (R.C.boundaries i) ((boundaries H i.val).comap (cycles H i.val).subtype)
      (R.closedForms i) (R.exactForms i)
    exact e

theorem harmonic_equiv (hM : Closed M) (R : Model H g D) (i : Fin (A.n+1)) :
    Nonempty (R.C.harmonic R.adj i ≃ₗ[ℂ] Cohomology H i.val) := by
  let P : Parts R.C := fun j => Classical.choice (partition_exists hM (R.C.B j))
  let X : Scale R.C R.adj P 1 := fun j => Classical.choice (model_exists hM (P j) 1)
  let Y : Scale R.C R.adj P 0 := fun j => Classical.choice (model_exists hM (P j) 0)
  obtain ⟨_,_,h⟩ := C02_02.hodge hM R.C R.elliptic R.adj R.ν P X Y
  obtain ⟨e⟩ := C02_03.harmonicClasses (C := R.C) (A := R.adj) i
    (fun f hf => (harmonicZero hM R.ν P i f hf).1) (h i).2.2
  exact ⟨e.trans (R.classes i)⟩

theorem finite_classes (hM : Closed M) (R : Model H g D) (i : Fin (A.n+1)) :
    FiniteDimensional ℂ (Cohomology H i.val) := by
  have := (C02_03.cohomologyIndex hM R.C R.elliptic R.adj R.ν).1 i
  exact Module.Finite.equiv (R.classes i)

theorem euler_integral (hM : Closed M) (R : Model H g D) :
    ∃ f : M → ℂ, (∀ (E : Adapted A g) x, x ∈ E.U → f x = integrand D E x) ∧
      Integrable f R.μ.ν.μ ∧ (euler H : ℂ) = ∫ x, f x ∂R.μ.ν.μ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hint,P,J,hP,hJ,_,_,eq⟩ :=
    D01_07.localIndex R.G A.dimension R.balls R.μ R.vol
  refine ⟨_, R.localFormula, hint, Eq.trans ?_ eq⟩
  have e (i : Fin (A.n+1)) := Classical.choice (harmonic_equiv hM R i)
  have hf : ∀ i, FiniteDimensional ℂ ↥(R.C.harmonic R.adj i) := by
    intro i
    have := finite_classes hM R i
    exact Module.Finite.equiv (e i).symm
  have rank (p : Fin 2) : Module.finrank ℂ (nullSpace P J ((-1 : ℂ)^p.val)) =
      ∑ i : Degree (A.n+1) p, Module.finrank ℂ (Cohomology H i.val.val) := by
    rw [(R.decompose P J hP hJ p).finrank_eq]
    unfold Harmonics
    have : ∀ i : Degree (A.n+1) p, FiniteDimensional ℂ ↥(R.C.harmonic R.adj i.val) :=
      fun i => hf i.val
    have free : ∀ i : Degree (A.n+1) p, Module.Free ℂ ↥(R.C.harmonic R.adj i.val) :=
      fun i => Module.Free.of_divisionRing ℂ ↥(R.C.harmonic R.adj i.val)
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => (e i.val).finrank_eq
  have hp := rank 0
  have hn := rank 1
  have p0 : (-1 : ℂ)^((0 : Fin 2).val) = 1 := pow_zero _
  have p1 : (-1 : ℂ)^((1 : Fin 2).val) = -1 := pow_one _
  rw [p0] at hp
  rw [p1] at hn
  rw [hp, hn]
  exact congrArg (Int.cast (R := ℂ))
    (alternating (n := A.n+1) (fun i => Module.finrank ℂ (Cohomology H i.val))).symm

theorem of_model (build : ∀ {M : Manifold}, Closed M →
    ∀ (A : ComplexAtlas M) (g : RiemannianMetric M), IsKahler A g →
    ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W) (h : W.Metric) (D : W.Connection),
    Integration.Compatible D h → Represents H D (fun a => form A (gramH H h a)) →
    Nonempty (Model H g D)) : result := by
  intro M hM A g hk W H
  obtain ⟨h⟩ := metricExists W
  obtain ⟨D,hd,hr⟩ := (chern H h).1
  obtain ⟨R⟩ := build hM A g hk H h D hd hr
  exact ⟨finite_classes hM R, R.μ, R.vol, h, D, hd, hr, euler_integral hM R⟩

end IndexGeometry.GEO12.D01_10

namespace IndexGeometry.GEO12.D01_10.DegreeBundle
open Geometry Forms Support.DolbeaultSquare Function
open scoped _root_.Manifold ContDiff Topology
open private chartField from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
set_option maxHeartbeats 1000000

variable {M : Manifold} {A : ComplexAtlas M} {W : SmoothBundle M ℂ}
  {q n r : ℕ} {a b x : M}

open Total (Fiber Standard Slot samples samples_injective dim encode patch opened chart
  chart_apply coords smooth_value smooth_coords)
open private split_injection from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110Exterior

/-- The degree summand in the coordinates of the canonical exterior bundle. -/
def bundle (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (q : ℕ) : SmoothBundle M ℂ where
  rank := dim A.n W.rank q
  fiber x := Fiber A W q x
  patch := patch A W
  opened := opened A W
  covers a := ⟨A.cover a, W.covers a⟩
  coord := coords A W q
  transition := by
    intro a b v i x hx
    let u : Total.Field A W q := fun y => (coords A W q b y).symm v
    have hs : ContMDiffAt M.model 𝓘(ℝ, Space (dim A.n W.rank q)) ∞
        (fun y => coords A W q b y (u y)) x := by
      simp only [u, LinearEquiv.apply_symm_apply]
      exact contMDiffAt_const
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_pi_module_iff.mp (smooth_coords (u := u) hx.1 ?_) i
    intro w
    exact smooth_value (X := fun j y => chartVector A a y (w j)) hx.2 hs
      (A.chart a).open_source hx.1.1 hx.1.2 (fun j => chartField a (w j))


open C0504.Direct C0504.Direct.Local Kahler Set

def underlying (s : Total.Field A W q) : BundleForm W q := fun x => (s x).val

lemma section_iff (s : Total.Field A W q) :
    (bundle A W q).SectionOn Set.univ s ↔ SmoothForm (underlying s) := by
  constructor
  · intro hs U ho X hX a i x hx
    have he : ContMDiffAt M.model 𝓘(ℝ, Space (dim A.n W.rank q)) ∞
        (fun y => coords A W q x y (s y)) x :=
      contMDiffAt_pi_module_iff.mpr fun j =>
        (hs x j).contMDiffAt ((isOpen_univ.inter (opened A W x)).mem_nhds
          ⟨Set.mem_univ _, A.cover x, W.covers x⟩)
    exact (contMDiffAt_pi_module_iff.mp
      (smooth_value (u := s) (b := x) ⟨A.cover x, W.covers x⟩ he ho hx.1 hx.2 hX) i).contMDiffWithinAt
  · intro hs a i x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_pi_module_iff.mp (smooth_coords (u := s) (a := a) hx.2 ?_) i
    intro v
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    exact (hs _ (A.chart a).open_source (fun i y => chartVector A a y (v i))
      (fun i => chartField a (v i)) a j).contMDiffAt ((opened A W a).mem_nhds hx.2)

def formMap (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (q : ℕ) :
    (bundle A W q).sections →ₗ[ℂ] BiForm W 0 q where
  toFun s := bi (underlying (A := A) (W := W) (q := q) s.val)
  map_add' s t := by funext x; ext v z; rfl
  map_smul' c s := by funext x; ext v z; rfl

lemma formMap_injective : Injective (formMap A W q) := by
  intro s t h
  apply Subtype.ext
  funext x
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  exact congrArg (fun f : BiForm W 0 q => f x v Fin.elim0) h

lemma formMap_smooth (s : (bundle A W q).sections) :
    SmoothBiForm A (formMap A W q s) := by
  apply biSm
  · exact (section_iff (A := A) (W := W) (q := q) s.val).mp s.property
  · exact fun x => (s.val x).property

lemma unpack_eval (u : BiForm W 0 q) (x : M) (v : Fin q → Tangent M x)
    (z : Fin 0 → Tangent M x) : unpack u x v = u x v z :=
  congrArg (fun f : BiForm W 0 q => f x v z) (bi_unpack u)

lemma unpack_anti {u : BiForm W 0 q} (hu : SmoothBiForm A u) : anti A (unpack u) := by
  intro x v i
  rw [unpack_eval u x _ Fin.elim0, unpack_eval u x v Fin.elim0]
  exact (hu.2 x v Fin.elim0).1 i

lemma formMap_range (u : BiForm W 0 q) : u ∈ LinearMap.range (formMap A W q) ↔ SmoothBiForm A u := by
  constructor
  · rintro ⟨s,rfl⟩
    exact formMap_smooth s
  · intro hu
    let s : Total.Field A W q := fun x => ⟨unpack u x, unpack_anti hu x⟩
    have hs : SmoothForm (underlying s) := by
      intro U ho X hX
      change W.SectionOn U (fun x => unpack u x (fun i => X i x))
      let Y : Fin 0 → TangentField M := Fin.elim0
      have e : (fun x => unpack u x (fun i => X i x)) =
          fun x => u x (fun i => X i x) (fun j => Y j x) :=
        funext fun x => unpack_eval u x _ _
      rw [e]
      exact hu.1 U ho X Y hX (fun i => Fin.elim0 i)
    exact ⟨⟨s, (section_iff s).mpr hs⟩, bi_unpack u⟩

lemma above_top {g : RiemannianMetric M} (hk : IsKahler A g) (hq : A.n < q)
    {u : BiForm W 0 q} (hu : SmoothBiForm A u) : u = 0 := by
  have ha : anti A (unpack u) := unpack_anti hu
  have hz (x : M) (z : Fin q → Tangent M x) : unpack u x z = 0 := by
    obtain ⟨E,hE⟩ := (localFrames A g hk).1 x
    apply (coordinateRule (E := E) hE E q (unpack u) ha).1 _ z
    intro r
    apply AlternatingMap.map_eq_zero_of_not_injective
    intro hinj
    have h := Fintype.card_le_of_injective r
      (show Injective r from fun i j e => hinj (congrArg (fun k => axisE E k x) e))
    simp only [Idx, Fintype.card_fin] at h
    have := A.dimension
    omega
  rw [← bi_unpack u]
  funext x
  ext v w
  exact hz x v


variable (hM : Closed M) (H : HolomorphicBundle A W)
include hM in
lemma exists_image (s : (bundle A W q).sections) :
    ∃ t : (bundle A W (q+1)).sections,
      Dolbeault H (formMap A W q s) (formMap A W (q+1) t) := by
  obtain ⟨u,⟨hu,_⟩,_⟩ := Support.DolbeaultSquare.square hM H _ (formMap_smooth s)
  obtain ⟨t,ht⟩ := (formMap_range u).mpr hu.2.1
  exact ⟨t, ht.symm ▸ hu⟩

def differential (hM : Closed M) (H : HolomorphicBundle A W) (q : ℕ) :
    (bundle A W q).sections →ₗ[ℂ] (bundle A W (q+1)).sections where
  toFun s := (exists_image hM H s).choose
  map_add' s t := by
    apply formMap_injective (A := A) (W := W) (q := q+1)
    rw [map_add (formMap A W (q+1))]
    apply Support.DolbeaultSquare.unique (exists_image hM H (s+t)).choose_spec
    rw [map_add]
    exact graph_add (exists_image hM H s).choose_spec (exists_image hM H t).choose_spec
  map_smul' c s := by
    apply formMap_injective (A := A) (W := W) (q := q+1)
    change _ = formMap A W (q+1) (c • _)
    rw [map_smul (formMap A W (q+1))]
    apply Support.DolbeaultSquare.unique (exists_image hM H (c • s)).choose_spec
    rw [map_smul]
    exact graph_smul c (exists_image hM H s).choose_spec

lemma differential_spec (s : (bundle A W q).sections) :
    Dolbeault H (formMap A W q s) (formMap A W (q+1) (differential hM H q s)) :=
  (exists_image hM H s).choose_spec

theorem differential_square :
    (differential hM H (q+1)).comp (differential hM H q) = 0 := by
  apply LinearMap.ext
  intro s
  apply formMap_injective (A := A) (W := W) (q := q+2)
  rw [LinearMap.zero_apply, map_zero]
  exact Support.DolbeaultSquare.unique (differential_spec hM H _) (zeroSquare (differential_spec hM H s))


open SymbolRules TensorCalculus
variable {U : Set M} {E : SmoothBundle M ℂ} {m : ℕ}

lemma expr_linear {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : M → (ι → ℂ) →ₗ[ℂ] ℂ) (f : E.sections → M → ι → ℂ)
    (hs : ∀ j x, x ∈ U → ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞
      (fun y => L y (Pi.single j 1)) x)
    (hf : ∀ j, Expr E a U m (fun s y => f s y j)) :
    Expr E a U m (fun s y => L y (f s y)) := by
  refine (Expr.sum Finset.univ fun j _ => (hf j).mul (hs j)).congr ?_
  intro s y _
  have e := congrArg (L y) ((Pi.basisFun ℂ ι).sum_repr (f s y))
  simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at e
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans e

def evaluateAt (v : Fin q → Space n) (i : Fin r) :
    Space (dim n r q) →ₗ[ℂ] ℂ where
  toFun z := ((encode n r q).symm z).val v i
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

lemma expr_slot (ha : U ⊆ chartDomain a ∩ patch A W a) (v : Fin q → Space A.n) (i : Fin W.rank) :
    Expr (bundle A W q) a U 0 (fun s y =>
      W.coord a y (underlying (A := A) (W := W) (q := q) s.val y (chartVector A a y ∘ v)) i) := by
  refine (expr_linear (fun _ => evaluateAt v i)
    (fun (s : (bundle A W q).sections) y => (bundle A W q).coord a y (s.val y))
    (fun _ _ _ => contMDiffAt_const) (Expr.coordinates (E := bundle A W q) (fun _ h => (ha h).1))).congr ?_
  intro s y hy
  change ((encode A.n W.rank q).symm (encode A.n W.rank q
    (chart A W q a y (s.val y)))).val v i = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrFun (chart_apply (W := W) (q := q) (ha hy).2.1 (s.val y) v) i

def holSlot (H : HolomorphicBundle A W) (a b : M) (v : Fin q → Space A.n)
    (s : (bundle A W q).sections) (y : M) :=
  H.coord b y (underlying (A := A) (W := W) (q := q) s.val y (chartVector A a y ∘ v))

lemma expr_holSlot (ha : U ⊆ chartDomain a ∩ patch A W a) (hb : U ⊆ H.patch b)
    (v : Fin q → Space A.n) (i : Fin W.rank) :
    Expr (bundle A W q) a U 0 (fun s y => holSlot H a b v s y i) := by
  let L := fun y => (LinearMap.proj i : Space W.rank →ₗ[ℂ] ℂ).comp
    ((W.coord a y).symm.trans (H.coord b y)).toLinearMap
  refine (expr_linear L _ ?_ (expr_slot ha v)).congr ?_
  · intro j x hx
    exact (H.smooth b a (Pi.single j 1) i).contMDiffAt
      (((H.opened b).inter (W.opened a)).mem_nhds ⟨hb hx,(ha hx).2.2⟩)
  · intro s y _
    simp [L, holSlot]

include hM in
lemma expr_dir (ho : IsOpen U) (ha : U ⊆ chartDomain a ∩ E.patch a)
    {p : E.sections → M → ℂ} (hp : Expr E a U 0 p)
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    Expr E a U 1 (fun s y => Spin.diff (p s) y (X y)) := by
  have ht (k : Fin M.dim) (x : M) (hx : x ∈ U) :
      ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => (coframe a k y (X y) : ℂ)) x :=
    Complex.ofRealCLM.contMDiff.contMDiffAt.comp x
      ((coframe_smooth k U ho (fun _ h => (ha h).1) X hX).contMDiffAt (ho.mem_nhds hx))
  refine (Expr.sum Finset.univ fun k _ =>
    (hp.diff hM ho ha (fun _ h => (ha h).1) k).mul (ht k)).congr ?_
  intro s y hy
  exact (C05_02.diffPart hM (ha hy).1 (hp.smoothAt hM ho ha s hy) (X y)).symm


include hM in
lemma expr_output (ho : IsOpen U) (ha : U ⊆ chartDomain a ∩ patch A W a) (hb : U ⊆ H.patch b)
    (v : Fin (q+1) → Space A.n) (i : Fin W.rank) :
    Expr (bundle A W q) a U 1
      (fun s y => holSlot H a b v (differential hM H q s) y i) := by
  have he (w : Fin q → Space A.n) (z : Space A.n) :
      Expr (bundle A W q) a U 1 (fun s y =>
        Spin.diff (fun t => holSlot H a b w s t i) y (chartVector A a y z)) :=
    expr_dir hM ho ha (expr_holSlot H ha hb w i)
      (X := fun y => chartVector A a y z)
      (ContMDiffOn.mono (chartField a z) (fun _ h => (ha h).2.1))
  refine (Expr.sum Finset.univ fun (j : Fin (q+1)) _ =>
    ((he (j.removeNth v) (v j)).add
      ((he (j.removeNth v) (Complex.I • v j)).mul
        (fun _ _ => contMDiffAt_const (c := Complex.I)))).mul
      (fun _ _ => contMDiffAt_const (c := (-1 : ℂ)^j.val / 2))).congr ?_
  intro s y hy
  have h := (differential_spec hM H s).2.2 a b y ⟨(ha hy).2.1,hb hy⟩ i v Fin.elim0
  have hv : coefficient H (formMap A W (q+1) (differential hM H q s)) a b i v Fin.elim0
      (A.chart a y) = holSlot H a b v (differential hM H q s) y i := by
    unfold coefficient
    rw [(A.chart a).left_inv (ha hy).2.1]
    rfl
  refine Eq.trans ?_ (h.symm.trans hv)
  apply Finset.sum_congr rfl
  intro j _
  let u := underlying (A := A) (W := W) (q := q) s.val
  have hs : SmoothForm u := (section_iff (A := A) (W := W) (q := q) s.val).mp s.property
  have hu : anti A u := fun x => (s.val x).property
  have e (w : Space A.n) :
      Spin.diff (fun t => holSlot H a b (j.removeNth v) s t i) y (chartVector A a y w) =
      fderiv ℝ (coefficient H (formMap A W q s) a b i (fun l => v (j.succAbove l)) Fin.elim0)
        (A.chart a y) w :=
    C0504.Direct.coordDeriv H u hs hu (ha hy).2.1 (hb hy) (j.removeNth v) Fin.elim0 i w
  rw [e, e]
  unfold antiDerivative
  ring

include hM in
lemma expr_outputSlot (ho : IsOpen U) (ha : U ⊆ chartDomain a ∩ patch A W a)
    (hb : U ⊆ H.patch b) (v : Fin (q+1) → Space A.n) (i : Fin W.rank) :
    Expr (bundle A W q) a U 1 (fun s y =>
      (chart A W (q+1) a y ((differential hM H q s).val y)).val v i) := by
  let L := fun y => (LinearMap.proj i : Space W.rank →ₗ[ℂ] ℂ).comp
    ((H.coord b y).symm.trans (W.coord a y)).toLinearMap
  refine (expr_linear L _ ?_ (expr_output hM H ho ha hb v)).congr ?_
  · intro j x hx
    exact (H.inverseSmooth b a (Pi.single j 1) i).contMDiffAt
      (((H.opened b).inter (W.opened a)).mem_nhds ⟨hb hx,(ha hx).2.2⟩)
  · intro s y hy
    refine Eq.trans ?_ (congrFun (chart_apply (W := W) (q := q+1) (ha hy).2.1
      ((differential hM H q s).val y) v) i).symm
    simp [L, holSlot, underlying]

lemma expr_encode (u : E.sections → M → Standard n r q)
    (hu : ∀ v i, Expr E a U m (fun s y => (u s y).val v i)) (j : Fin (dim n r q)) :
    Expr E a U m (fun s y => encode n r q (u s y) j) := by
  obtain ⟨L,hL⟩ := split_injection (V := ↥(Standard n r q)) (U := Slot n q → Space r)
    (samples n r q) samples_injective
  let T : (Slot n q × Fin r → ℂ) →ₗ[ℂ] (Slot n q → Space r) :=
    { toFun := fun f t i => f (t,i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let F := (LinearMap.proj j : Space (dim n r q) →ₗ[ℂ] ℂ).comp
    ((encode n r q).toLinearMap.comp (L.comp T))
  let f := fun s y (i : Slot n q × Fin r) => samples n r q (u s y) i.1 i.2
  refine (expr_linear (fun _ => F) f (fun _ _ _ => contMDiffAt_const)
    (fun i => hu (fun k => Module.finBasis ℝ (Space n) (i.1 k)) i.2)).congr ?_
  intro s y _
  exact congrArg (fun z => encode n r q z j) (LinearMap.congr_fun hL (u s y))

include hM in
theorem exists_operator (k : ℕ) :
    ∃ P : DifferentialOperator (bundle A W k) (bundle A W (k+1)) 1,
      P.act = differential hM H k := by
  apply operatorOfExpressions hM (differential hM H k) H.patch H.opened H.cover
  intro a b i
  apply expr_encode (fun s y => chart A W (k+1) a y ((differential hM H k s).val y)) _ i
  intro v j
  exact expr_outputSlot hM H ((patchOpen _ _ a).inter (H.opened b))
    (fun _ h => h.1.1) (fun _ h => h.2) v j


open Operators

def op (hM : Closed M) (H : HolomorphicBundle A W) (k : ℕ) :=
  (exists_operator hM H k).choose

lemma op_act (k : ℕ) : (op hM H k).act = differential hM H k :=
  (exists_operator hM H k).choose_spec

def edge (hM : Closed M) (H : HolomorphicBundle A W) {k l : ℕ} (h : k+1 = l) :
    DifferentialOperator (bundle A W k) (bundle A W l) 1 := h ▸ op hM H k

abbrev family (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (i : Fin (A.n+1)) :=
  bundle A W i.val

def arrows (hM : Closed M) (H : HolomorphicBundle A W) : Arrows (family A W) :=
  fun _ _ h => edge hM H h

lemma edge_zero {k l : ℕ} (h : k+1 = l) (s : (bundle A W k).sections) :
    (edge hM H h).act s = 0 ↔ Dolbeault H (formMap A W k s) 0 := by
  subst l
  change (op hM H k).act s = 0 ↔ _
  rw [op_act]
  constructor
  · intro e
    have h := differential_spec hM H s
    rw [e, map_zero] at h
    exact h
  · intro h
    apply formMap_injective (A := A) (W := W) (q := k+1)
    rw [map_zero]
    exact Support.DolbeaultSquare.unique (differential_spec hM H s) h

lemma edge_range {k l : ℕ} (h : k+1 = l) (s : (bundle A W l).sections) :
    s ∈ LinearMap.range (edge hM H h).act ↔ exactForm H l (formMap A W l s) := by
  subst l
  change s ∈ LinearMap.range (op hM H k).act ↔ _
  rw [op_act, exactForm]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,differential_spec hM H t⟩
  · rintro ⟨u,hu⟩
    obtain ⟨t,rfl⟩ := (formMap_range u).mpr hu.1
    exact ⟨t,formMap_injective (A := A) (W := W) (q := k+1)
      (Support.DolbeaultSquare.unique (differential_spec hM H t) hu)⟩

lemma incoming (j : Fin (A.n+1)) (s : (family A W j).sections) :
    s ∈ LinearMap.range (block (arrows hM H) (prev j) j) ↔
      formMap A W j.val s ∈ boundaries H j.val := by
  rw [mem_boundaries,block]
  split
  · exact edge_range hM H _ s
  · obtain ⟨k,hk⟩ := j
    cases k with
    | zero =>
      change s ∈ LinearMap.range (0 : _ →ₗ[ℂ] (bundle A W 0).sections) ↔ exactForm H 0 _
      rw [LinearMap.range_zero, Submodule.mem_bot, exactForm]
      exact (map_eq_zero_iff (formMap A W 0) formMap_injective).symm
    | succ k => simp [prev] at *

variable {g : RiemannianMetric M}
lemma outgoing (hk : IsKahler A g) (j : Fin (A.n+1)) (s : (family A W j).sections) :
    block (arrows hM H) j (nextDeg j) s = 0 ↔ formMap A W j.val s ∈ cycles H j.val := by
  rw [mem_cycles, block]
  split
  · exact edge_zero hM H _ s
  · rename_i hn
    have ht : A.n < j.val+1 := by
      by_contra! h
      exact hn (by simp [nextDeg, show j.val + 1 < A.n+1 by omega])
    have h := differential_spec hM H s
    rw [above_top hk ht h.2.1] at h
    exact iff_of_true rfl h

def complex (hM : Closed M) (H : HolomorphicBundle A W) (hk : IsKahler A g) :
    FirstOrderComplex M ℂ (A.n+1) where
  B := family A W
  d := arrows hM H
  square j := by
    apply LinearMap.ext
    intro s
    exact (outgoing hM H hk j _).mpr (boundaries_le_cycles
      ((incoming hM H j _).mp ⟨s,rfl⟩))


def cycleEquiv (hM : Closed M) (H : HolomorphicBundle A W) (hk : IsKahler A g)
    (j : Fin (A.n+1)) : (complex hM H hk).cycles j ≃ₗ[ℂ] cycles H j.val := by
  let Z := (complex hM H hk).cycles j
  let F : Z →ₗ[ℂ] cycles H j.val :=
    ((formMap A W j.val).comp Z.subtype).codRestrict _ fun s =>
      (outgoing hM H hk j s.val).mp s.property
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro s t e
    apply Subtype.ext
    apply formMap_injective (A := A) (W := W) (q := j.val)
    exact congrArg (fun z : cycles H j.val => z.val) e
  · intro u
    have hs := (mem_cycles.mp u.property).1
    obtain ⟨s,he⟩ := (formMap_range u.val).mpr hs
    have h : formMap A W j.val s ∈ cycles H j.val := he.symm ▸ u.property
    exact ⟨⟨s, (outgoing hM H hk j s).mpr h⟩, Subtype.ext he⟩

theorem cycleEquiv_boundaries (hk : IsKahler A g) (j : Fin (A.n+1)) :
    ((complex hM H hk).boundaries j).map (cycleEquiv hM H hk j).toLinearMap =
      (boundaries H j.val).comap (cycles H j.val).subtype := by
  apply Submodule.ext
  intro u
  obtain ⟨s,rfl⟩ := (cycleEquiv hM H hk j).surjective u
  constructor
  · rintro ⟨t,ht,e⟩
    have : t = s := (cycleEquiv hM H hk j).injective e
    subst t
    exact (incoming hM H j s.val).mp ht
  · intro h
    exact ⟨s, (incoming hM H j s.val).mpr h, rfl⟩

lemma value_section (E : SmoothBundle M ℂ) (x : M) (v : E.fiber x) :
    ∃ s : E.sections, s.val x = v := by
  obtain ⟨s,hs⟩ := extendScalarColumn E x v (fun _ => 1)
    (Filter.Eventually.of_forall fun _ => contMDiffAt_const)
  exact ⟨s, by simpa using hs.self_of_nhds⟩

def times {f : M → ℂ} (hf : ScalarOn M Set.univ f) (s : E.sections) : E.sections := by
  refine ⟨fun y => f y • s.val y, ?_⟩
  intro a i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
    (hf.mono inter_subset_left)).clm_apply (s.property a i)

include hM in
lemma symbol_phase {F : SmoothBundle M ℂ} (P : DifferentialOperator E F 1)
    {ξ : Cotangent M x} {f : M → ℂ} (hf : Exterior.Phase f ξ) (s : E.sections) :
    P.symbol x ξ (s.val x) = (P.act (times hf.1 s)).val x := by
  let e := extChartAt M.model x
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have h : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ f x := hf.1.contMDiffAt (by simp)
  have hz : (f ∘ e.symm) (e x) = 0 := by rw [comp_apply, e.left_inv hx,hf.2.1]
  let u := fun (j : Fin E.rank) y => E.coord x (e.symm y) (s.val (e.symm y)) j
  have hu (j) : ContDiffAt ℝ ∞ (u j) (e x) :=
    inChart hM hx (coordSmooth s (E.covers x) j)
  have hd (k : Fin M.dim) : fderiv ℝ (f ∘ e.symm) (e x) (Pi.single k 1) =
      Complex.I * (ξ (chartBasis x x k) : ℂ) :=
    (Heat.Spectrum.part_eq_mfderiv hM hx h k).trans (hf.2.2 _)
  apply (F.coord x x).injective
  funext i
  have he := testFormula P x x ⟨⟨hx,E.covers x⟩,F.covers x⟩ (times hf.1 s)
    (f ∘ e.symm) u (inChart hM hx h) hu hz (by
      intro j
      apply Filter.Eventually.of_forall
      intro y
      simp only [pow_one]
      exact congrFun (map_smul (E.coord x (e.symm y)) (f (e.symm y)) (s.val (e.symm y))) j) i
  change F.coord x x ((F.coord x x).symm
    (Matrix.toLin' (P.symbolMatrix x ξ) (E.coord x x (s.val x)))) i = _
  rw [LinearEquiv.apply_symm_apply, he, Matrix.toLin'_apply]
  change (P.symbolMatrix x ξ).mulVec (E.coord x x (s.val x)) i =
    ∑ w : Fin 1 → Fin M.dim, ∑ j, P.coeff x x 1 w i j *
      ((Nat.factorial 1 : ℂ) * u j (e x) * ∏ l, fderiv ℝ (f ∘ e.symm) (e x) (Pi.single (w l) 1))
  simp only [DifferentialOperator.symbolMatrix, Matrix.mulVec, dotProduct, Finset.sum_mul,
    hd, Nat.factorial_one, Nat.cast_one, one_mul, RCLike.re_to_complex, RCLike.im_to_complex,
    Complex.re_add_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
  have hu' : u j (e x) = E.coord x x (s.val x) j :=
    congrArg (fun y => E.coord x y (s.val y) j) (e.left_inv hx)
  rw [hu']
  ring

include hM in
lemma symbol_apply {ξ : Cotangent M x} (v : Fiber A W q x)
    (w : Fin (q+1) → Tangent M x) :
    ((op hM H q).symbol x ξ v).val w = ∑ i : Fin (q+1),
      ((-1 : ℂ)^i.val * (Complex.I * antiPart A ξ (w i))) •
        (@id (W.fiber x) (v.val (i.removeNth w))) := by
  obtain ⟨s,hs⟩ := value_section (bundle A W q) x v
  obtain ⟨f,hf⟩ := Support.phases hM x ξ
  subst v
  rw [symbol_phase hM _ hf s, op_act]
  have e : formMap A W q (times hf.1 s) = fun y => f y • formMap A W q s y := by
    funext y
    ext z t
    rfl
  have hd := differential_spec hM H (times hf.1 s)
  rw [e] at hd
  exact Support.dolbeaultSymbol hf H _ _ hd (formMap_smooth s) w Fin.elim0


lemma nonzero_part (A : ComplexAtlas M) {ξ : Cotangent M x} (hξ : ξ ≠ 0) :
    ∃ w, Complex.I * antiPart A ξ w ≠ 0 := by
  by_contra! h
  apply hξ
  apply LinearMap.ext
  intro w
  have hw := (mul_eq_zero.mp (h w)).resolve_left Complex.I_ne_zero
  change (2 : ℂ)⁻¹ * ((ξ w : ℂ) + Complex.I * (ξ (complexStructure A x w) : ℂ)) = 0 at hw
  have he := congrArg Complex.re ((mul_eq_zero.mp hw).resolve_left (by norm_num))
  simpa using he

include hM in
lemma contraction_identity (ξ : Cotangent M x) (w : Tangent M x)
    (u : Fiber A W (q+1) x) :
    Total.insert (A := A) (W := W) (q := q+1) w ((op hM H (q+1)).symbol x ξ u) =
      (Complex.I * antiPart A ξ w) • u - (@id ↥(Fiber A W (q+1) x) ((op hM H q).symbol x ξ (Total.insert w u))) := by
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  change ((op hM H (q+1)).symbol x ξ u).val (Fin.cons w v) =
    (Complex.I * antiPart A ξ w) • (@id (W.fiber x) (u.val v)) -
      ((op hM H q).symbol x ξ (Total.insert w u)).val v
  rw [symbol_apply hM H u, symbol_apply hM H (Total.insert w u), Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.zero_succAbove,
    Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg, Fin.removeNth_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t => ((-1 : ℂ)^i.val * (Complex.I * antiPart A ξ (v i))) •
    (@id (W.fiber x) (u.val t))) (Fin.cons_comp_succ_succAbove w v i)

include hM in
lemma first_injective {ξ : Cotangent M x} (hξ : ξ ≠ 0) (u : Fiber A W 0 x)
    (hu : (op hM H 0).symbol x ξ u = 0) : u = 0 := by
  obtain ⟨w,hw⟩ := nonzero_part A hξ
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  have e := symbol_apply hM H (ξ := ξ) u (Fin.cons w v)
  rw [hu, Fin.sum_univ_succ] at e
  have he : (Complex.I * antiPart A ξ w) • (@id (W.fiber x) (u.val v)) = 0 := by
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.zero_succAbove, Fin.removeNth_apply, Fin.cons_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at e
    exact e.symm
  exact (smul_eq_zero.mp he).resolve_left hw

include hM in
lemma symbol_preimage {ξ : Cotangent M x} (hξ : ξ ≠ 0) (u : Fiber A W (q+1) x)
    (hu : (op hM H (q+1)).symbol x ξ u = 0) :
    ∃ v, (op hM H q).symbol x ξ v = u := by
  obtain ⟨w,hw⟩ := nonzero_part A hξ
  have e := contraction_identity hM H ξ w u
  rw [hu] at e
  have he := (sub_eq_zero.mp (show _ = (0 : ↥(Fiber A W (q+1) x)) from
    e.symm.trans (by apply Subtype.ext; apply AlternatingMap.ext; intro; rfl))).symm
  exact ⟨(Complex.I * antiPart A ξ w)⁻¹ • Total.insert w u, by
    exact (map_smul ((op hM H q).symbol x ξ) _ (Total.insert w u)).trans
      ((congrArg (fun v : ↥(Fiber A W (q+1) x) => (Complex.I * antiPart A ξ w)⁻¹ • v)
        he).trans (inv_smul_smul₀ hw u))⟩


lemma column_symbol {F : SmoothBundle M ℂ} (P : DifferentialOperator E F 1)
    (ξ : Cotangent M x) (v : E.fiber x) :
    F.coord x x (P.symbol x ξ v) = Matrix.toLin' (P.symbolMatrix x ξ) (E.coord x x v) :=
  (F.coord x x).apply_symm_apply _

abbrev Col (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (k : ℕ) :=
  Fin (bundle A W k).rank → ℂ

def decode (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (k : ℕ) (x : M) :=
  ((bundle A W k).coord x x).symm

include hM in
lemma edge_symbol_ker {k l : ℕ} (e : k+1=l) (ξ : Cotangent M x) (v : Col A W k)
    (hv : Matrix.toLin' ((edge hM H e).symbolMatrix x ξ) v = 0) :
    (op hM H k).symbol x ξ (decode A W k x v) = 0 := by
  subst l
  apply ((bundle A W (k+1)).coord x x).injective
  rw [column_symbol, decode, LinearEquiv.apply_symm_apply, map_zero]
  exact hv

include hM in
lemma edge_symbol_range {k l : ℕ} (e : k+1=l) {ξ : Cotangent M x} (hξ : ξ ≠ 0)
    (v : Col A W l) (hv : (op hM H l).symbol x ξ (decode A W l x v) = 0) :
    v ∈ LinearMap.range (Matrix.toLin' ((edge hM H e).symbolMatrix x ξ)) := by
  subst l
  obtain ⟨u,hu⟩ := symbol_preimage hM H hξ (q := k) _ hv
  refine ⟨(bundle A W k).coord x x u, ?_⟩
  change Matrix.toLin' ((op hM H k).symbolMatrix x ξ) _ = _
  rw [← column_symbol, hu, decode, LinearEquiv.apply_symm_apply]

theorem elliptic (hk : IsKahler A g) : (complex hM H hk).Elliptic := by
  intro x ξ hξ j
  let C := complex hM H hk
  apply le_antisymm
  · exact LinearMap.range_le_ker_iff.mpr (C.symbolSquare hM x ξ j)
  intro v hv
  have hv' : (op hM H j.val).symbol x ξ (decode A W j.val x v) = 0 := by
    rw [LinearMap.mem_ker, FirstOrderComplex.symbolBlock] at hv
    split at hv
    · rename_i e
      exact edge_symbol_ker hM H e ξ v hv
    · rename_i hn
      have ht : A.n < j.val+1 := by
        by_contra! h
        exact hn (by simp [nextDeg, show j.val + 1 < A.n+1 by omega])
      exact Total.fiber_zero (A := A) (W := W) ht _
  rw [FirstOrderComplex.symbolBlock]
  split
  · rename_i e
    exact edge_symbol_range hM H e hξ v hv'
  · rename_i hn
    obtain ⟨k,hk'⟩ := j
    cases k with
    | zero =>
      have hz := first_injective hM H hξ (decode A W 0 x v) hv'
      have he : v = 0 := (decode A W 0 x).injective (hz.trans (map_zero _).symm)
      rw [he]
      exact Submodule.zero_mem _
    | succ k => simp [prev] at hn


def adjoints (hM : Closed M) (H : HolomorphicBundle A W) (hk : IsKahler A g)
    (d : PositiveDensity M) (h : ∀ i, (family A W i).Metric) : (complex hM H hk).Adjoints where
  density := d
  metric := h
  starD i j e := (SymbolRules.adjoints hM d (h i) (h j) (arrows hM H i j e)).1.choose
  adjoint i j e := (SymbolRules.adjoints hM d (h i) (h j) (arrows hM H i j e)).1.choose_spec

def cohomologyEquiv (hM : Closed M) (H : HolomorphicBundle A W)
    (hk : IsKahler A g) (j : Fin (A.n+1)) :
    (complex hM H hk).Cohomology j ≃ₗ[ℂ] Cohomology H j.val := by
  let e := quotientEquiv (V := ↥((complex hM H hk).cycles j)) (U := ↥(cycles H j.val))
    ((complex hM H hk).boundaries j) ((boundaries H j.val).comap (cycles H j.val).subtype)
    (cycleEquiv hM H hk j) (cycleEquiv_boundaries hM H hk j)
  exact e

include hM in
theorem finite_of_measure (hk : IsKahler A g) {d : PositiveDensity M}
    (ν : Sobolev.DensityMeasure d) (j : Fin (A.n+1)) :
    FiniteDimensional ℂ (Cohomology H j.val) := by
  let h := fun i => Classical.choice (Kahler.metricExists (family A W i))
  let B := adjoints hM H hk d h
  have := (C02_03.cohomologyIndex hM (complex hM H hk) (elliptic hM H hk) B ν).1 j
  exact Module.Finite.equiv (cohomologyEquiv hM H hk j)

end IndexGeometry.GEO12.D01_10.DegreeBundle

namespace IndexGeometry.GEO12.D01_10.Volume
open Geometry Transport Transport.Native TensorCalculus Sobolev.Scale MeasureTheory
open Set SmoothManifolds P202.Geometry.RiemannianVolume
open scoped _root_.Manifold ContDiff Topology CompactlySupported ENNReal
attribute [local instance] C05_05.meas
local instance borelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} (g : RiemannianMetric M)
set_option maxHeartbeats 1200000

lemma gram_change (x : M) (b c : Frame M x) :
    gram g x c = (b.toMatrix c).transpose * gram g x b * b.toMatrix c := by
  ext i j
  have h (k : Fin M.dim) :
      ∑ l, b.toMatrix c l i * g.g x (b l) (b k) = g.g x (c i) (b k) := by
    have he := congrArg (fun z => g.g x z (b k)) (b.sum_repr (c i))
    simpa only [Module.Basis.toMatrix_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul] using he
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gram, Matrix.of_apply, h]
  have he := congrArg (g.g x (c i)) (b.sum_repr (c j))
  simpa only [Module.Basis.toMatrix_apply, map_sum, map_smul, smul_eq_mul,
    mul_comm] using he.symm

def density : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (gramPositive g x b).det_pos
  change x b c := by
    unfold volumeDensity
    rw [gram_change, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show (b.toMatrix c).det * (gram g x b).det * (b.toMatrix c).det =
        (b.toMatrix c).det ^ 2 * (gram g x b).det by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  smooth U ho b hb := by
    intro x hx
    have h := smooth_det (fun y => gram g y (b y)) (x := x)
      (fun i j => (g.smooth U ho _ _ (hb i) (hb j)).contMDiffAt (ho.mem_nhds hx))
    let f : M → ℝ := fun y => (gram g y (b y)).det
    have hf : ContMDiffWithinAt M.model 𝓘(ℝ, ℝ) ∞ f U x := h.contMDiffWithinAt
    exact ((contDiffAt_id (𝕜 := ℝ) (x := f x) (n := ∞)).sqrt
      (gramPositive g x (b x)).det_pos.ne').comp_contMDiffWithinAt hf

lemma weight_eq (a x : M) (hx : x ∈ chartDomain a) :
    Sobolev.rho (density g) a x = Integration.weight g a x := by
  rw [rho_adapted _ _ hx]
  have e (i : Fin M.dim) : adaptedBasis a x i = chartFrame a x i := by
    have he : x ∈ (tangentTriv a).baseSet := by rw [tangentBase]; exact hx
    change adaptedBasis a x i = coordField a i x
    rw [HeatCoordinateConnection.coord_eq a i x hx]
    erw [adaptedBasis, dite_eq_left he, chartBasis, dite_eq_left he]
    rfl
  change Real.sqrt (gram g x (adaptedBasis a x)).det = _
  simp only [gram, e, Integration.weight]

lemma map_density {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → Y} (ht : MeasurableEmbedding T) (ν : Measure Y)
    (w : X → ℝ≥0∞) (f : Y → ℝ≥0∞) (hw : ∀ x, w x = f (T x)) :
    Measure.map T ((ν.comap T).withDensity w) = (ν.restrict (range T)).withDensity f := by
  apply Measure.ext
  intro s hs
  rw [ht.map_apply, withDensity_apply _ (ht.measurable hs), withDensity_apply _ hs,
    ← ht.map_comap, ht.restrict_map, ht.lintegral_map]
  exact lintegral_congr (fun x => hw x)

open private chartEmbedding chartWeight chartEmbedding_measurableEmbedding measure_chart_local from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

lemma chart_map (μ : Measure M) [μ.Regular]
    (he : ∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral (metric g) f) (a : M) :
    Measure.map (Sobolev.chart a) (μ.restrict (Sobolev.chart a).source) =
      (volume.restrict (Sobolev.chart a).target).withDensity
        (fun y => ENNReal.ofReal (Sobolev.rho (density g) a ((Sobolev.chart a).symm y))) := by
  let c := Atlas.chart M a
  let e := Sobolev.chart a
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hm := M.compatible (chart_mem_atlas _ a)
  have hs : e.source = c.source := extChartAt_source M.model a
  have ht : range (chartEmbedding c) = e.target := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      rw [show chartEmbedding c p = e p.val from (Support.AtlasComparison.extValue M a p.val).symm]
      exact e.map_source (hs.symm ▸ p.property)
    · intro hy
      exact ⟨⟨e.symm y,hs ▸ e.map_target hy⟩,
        (Support.AtlasComparison.extValue M a (e.symm y)).symm.trans (e.right_inv hy)⟩
  have hae : AEMeasurable e (μ.restrict c.source) := by
    rw [← hs]
    exact (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have eq : e ∘ (Subtype.val : c.source → M) = chartEmbedding c :=
    funext fun p => Support.AtlasComparison.extValue M a p.val
  rw [show (Sobolev.chart a).source = c.source from hs, ← map_comap_subtype_coe c.open_source.measurableSet]
  rw [← map_comap_subtype_coe c.open_source.measurableSet] at hae
  rw [hae.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable, eq,
    measure_chart_local (metric g) μ he K c hm, ← ht]
  apply map_density (chartEmbedding_measurableEmbedding c)
  intro p
  have hx : p.val ∈ e.source := hs.symm ▸ p.property
  rw [show chartEmbedding c p = e p.val from (Support.AtlasComparison.extValue M a p.val).symm]
  change ENNReal.ofReal _ = ENNReal.ofReal (Sobolev.rho (density g) a (e.symm (e p.val)))
  rw [e.left_inv hx, weight_eq g a p.val hx, chartWeight,
    (density_coordinates (metric g) K c hm p).1]
  simp only [Integration.weight, P202.VolumeData.gramMatrix, c,
    Support.Integration.frameCoords, pairing_eq g p.val]


lemma matches_unique {G : P202.MetricData.RiemannianMetric M.presentation}
    (hG : Matches g G) : G = metric g := by
  have eq : G.form = (metric g).form := by
    funext x
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := (Atlas.tangentEquiv M x).surjective v
    obtain ⟨w,rfl⟩ := (Atlas.tangentEquiv M x).surjective w
    exact (hG x v w).trans (pairing_eq g x v w).symm
  generalize metric g = G' at eq ⊢
  cases G
  cases G'
  cases eq
  rfl

theorem exists_volume (hM : Closed M) : ∃ μ : Heat.Volume g, C05_02.Volume g μ.ν := by
  obtain ⟨μ,hr,_,he,_⟩ := measure_chart_exists (metric g)
  letI : μ.Regular := hr
  let ν : Sobolev.DensityMeasure (density g) := ⟨μ,chart_map g μ he⟩
  refine ⟨⟨density g,rfl,ν⟩, Heat.Spectrum.finiteDensity hM ν, ?_⟩
  intro G hG f
  rw [matches_unique g hG]
  exact he f

theorem finite_cohomology (hM : Closed M) {A : Forms.ComplexAtlas M}
    (hk : Kahler.IsKahler A g) {W : SmoothBundle M ℂ} (H : Forms.HolomorphicBundle A W)
    (j : Fin (A.n+1)) : FiniteDimensional ℂ (Cohomology H j.val) := by
  obtain ⟨μ,_⟩ := exists_volume g hM
  exact DegreeBundle.finite_of_measure hM H hk μ.ν j

end IndexGeometry.GEO12.D01_10.Volume

namespace IndexGeometry.GEO12.D01_10.DegreeBundle
open Geometry Forms Kahler Support.HodgeAdjoint
open scoped _root_.Manifold ContDiff Topology
set_option maxHeartbeats 1000000

variable {M : Manifold} {A : ComplexAtlas M} {W : SmoothBundle M ℂ}
  {g : RiemannianMetric M} {q : ℕ} {U : Set M}

/-- The normalized contraction is smooth even if the chosen orthonormal frames
do not vary smoothly. Extend the sections near each point and use invariance
of the contraction under a change of orthonormal frame. -/
lemma pairing_smooth (h : W.Metric) (b : ∀ x : M, Frame M x)
    (hb : ∀ x, orthonormal g x (b x)) (ho : IsOpen U)
    (s t : Total.Field A W q) (hs : (bundle A W q).SectionOn U s)
    (ht : (bundle A W q).SectionOn U t) :
    ScalarOn M U (fun y => (q.factorial : ℂ)⁻¹ *
      contraction h (underlying s) (underlying t) y (b y)) := by
  intro x hx
  obtain ⟨S,hS⟩ := ParallelFrames.globalGerm ho hx hs
  obtain ⟨T,hT⟩ := ParallelFrames.globalGerm ho hx ht
  have h₁ := (section_iff (A := A) (W := W) (q := q) S.val).mp S.property
  have h₂ := (section_iff (A := A) (W := W) (q := q) T.val).mp T.property
  have hc := contractionSmooth h h₁ h₂ b hb
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffAt.clm_apply
    (contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ (q.factorial : ℂ)⁻¹))
  apply (hc.contMDiffAt (x := x) (by simp)).congr_of_eventuallyEq
  filter_upwards [hS, hT] with y hy hz
  unfold contraction underlying
  rw [hy,hz]

/-- In the degree bundle the fiber coordinate is already the alternating
antiholomorphic tensor. Each arrow realizes the holomorphic-frame graph. -/
def presentation (hM : Closed M) (H : HolomorphicBundle A W)
    (hk : IsKahler A g) (h : W.Metric) :
    Presentation H g h (complex hM H hk) where
  e j x := LinearEquiv.refl ℂ ↥(Total.Fiber A W j.val x)
  smooth j s := section_iff (A := A) (W := W) (q := j.val) s
  pairing b hb j _ ho s t hs ht :=
    pairing_smooth (A := A) (q := j.val) h b hb ho s t hs ht
  differential i j a s := by
    obtain ⟨k,hk'⟩ := i
    obtain ⟨l,hl⟩ := j
    change k+1 = l at a
    subst l
    change Dolbeault H (formMap A W k s) (formMap A W (k+1) ((op hM H k).act s))
    rw [op_act]
    exact differential_spec hM H s

end IndexGeometry.GEO12.D01_10.DegreeBundle

namespace IndexGeometry.GEO12.D01_10
open Forms Kahler
set_option maxHeartbeats 1400000

/-- Use the same exterior module, Chern connection and volume for the
chiral comparison and for the normal-coordinate index density. -/
theorem model_exists {M : Manifold} (hM : Closed M) (A : ComplexAtlas M)
    (g : RiemannianMetric M) (hk : IsKahler A g) {W : SmoothBundle M ℂ}
    (H : HolomorphicBundle A W) (h : W.Metric) (D : W.Connection)
    (hc : Integration.Compatible D h) (hd : Represents H D (fun a => form A (gramH H h a))) :
    Nonempty (Model H g D) := by
  obtain ⟨μ,hμ⟩ := Volume.exists_volume g hM
  obtain ⟨T⟩ := D0110Exterior.canonicalExterior_exists hM A g hk H h D hc hd
  have he := DegreeBundle.elliptic hM H hk
  obtain ⟨B,hB,_,hp⟩ := chiralComparison hM A g hk H h D hc hd T μ hμ
    (DegreeBundle.complex hM H hk) he (DegreeBundle.presentation hM H hk h)
  have hr := D0110Radial.canonicalLocalSpin hM A g hk H h D hc hd T
  refine ⟨{
    μ := μ
    vol := hμ
    C := DegreeBundle.complex hM H hk
    elliptic := he
    adj := B
    ν := hB.symm ▸ μ.ν
    closedForms := DegreeBundle.cycleEquiv hM H hk
    exactForms := DegreeBundle.cycleEquiv_boundaries hM H hk
    E := T.E
    K := T.K
    G := T.G
    balls := fun x => (hr x).choose
    localFormula := ?_
    parts := fun J hJ p => (hp J hJ p).choose
    diracZero := fun J hJ p => (hp J hJ p).choose_spec }⟩
  intro F x hx
  rw [(hr x).choose_spec.1]
  exact canonicalDensity hM A g hk H h D hc hd x _ (hr x).choose_spec.2 F hx

/-- Hirzebruch–Riemann–Roch for the Dolbeault cohomology of a holomorphic
vector bundle on a closed Kähler manifold. -/
theorem hirzebruchRiemannRoch : result := of_model model_exists

end IndexGeometry.GEO12.D01_10
