import Mathlib.Analysis.Normed.Module.HahnBanach
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDObstruction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSlice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDModuliBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSlicedRegularity

noncomputable section
open scoped Manifold ContDiff Matrix Topology
namespace IndexGeometry.GEO12.ASD.Moduli
open Geometry Gauge Obstruction Filter
open Obstruction.Bootstrap.ProductEstimate
set_option maxHeartbeats 4000000
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1}
  {P : ChartPartition M} {p : ℝ}

theorem coulombChart (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (hp : 2 < p) (h4 : p < 4) :
    ∃ (X : Completion g P G (forms B 1) (wOne g A P p G))
      (Y : Completion g P G (plusForms B g o dim) (lp g P p G)),
      Nonempty (Chart B g o dim A (dPlus g o dim asd.1) (codiff g asd.1)
        (plusAdjoint g o dim asd.1) X Y) := by
  obtain ⟨ops,R,gr,inv,est⟩ := boundedSliceInverse hc asd
  obtain ⟨d⟩ := (est P p hp).2
  let T := dPlus g o dim asd.1
  let S := codiff g asd.1
  let Q := plusAdjoint g o dim asd.1
  let J := Params g A T S d.X
  let K := Obstructions g Q d.Y
  letI : FiniteDimensional ℝ (LinearMap.ker T ⊓ LinearMap.ker S : Submodule ℝ (forms B 1)) :=
    ops.2.2.2.2.2.2.2.1
  letI : CompleteSpace J := FiniteDimensional.complete ℝ _
  obtain ⟨N,eN⟩ := liftProduct hc asd hp hp (Bootstrap.gain_gt hp).le d.X d.Y
  have diag (b) : ∃ z, N (d.X.inc b) (d.X.inc b) = d.Y.inc z ∧
      Quadratic B g o dim b.val z.val :=
    ⟨_,eN b b,fun _ _ hx => quadraticPlus_formula g o dim asd.1 b hx⟩
  have curv (b) : d.t (d.X.inc b) + N (d.X.inc b) (d.X.inc b) = 0 ↔
      AntiSelfDual B g o dim (A + b.val) := by
    rw [(d.ext b).2,eN,← map_add,← map_zero d.Y.inc,d.Y.inj.eq_iff]
    exact curvatureCriterion asd b
  have harm (h : J) : d.proj h.val = h ∧ d.s h.val = 0 ∧ d.t h.val = 0 := by
    refine ⟨d.fixes h,?_⟩
    obtain ⟨b,hb,e⟩ := h.property
    rw [← e,(d.ext b).1,(d.ext b).2,LinearMap.mem_ker.mp hb.1,LinearMap.mem_ker.mp hb.2,
      map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨x,k,ρ,U,pos,op,zero,x0,_,cx,k0,dk,ck,sol,uniq,equiv⟩ :=
    projectedSlice J.subtypeL d.proj K.subtypeL d.π d.s d.t d.L N harm d.right d.left
  let b := fun h : J => h.val + x h
  have cb : ContDiffOn ℝ ∞ b (Metric.ball 0 ρ) := J.subtypeL.contDiff.contDiffOn.add cx
  have eqn (h : J) (hh : ‖h‖ < ρ) : d.s (b h) = 0 ∧
      d.t (b h) + N (b h) (b h) = (k h).val := by
    exact ⟨by unfold b; rw [map_add,(harm h).2.1,(sol h hh).2.1,add_zero],(sol h hh).2.2.2⟩
  obtain ⟨a,ha,joint⟩ := familyBootstrap hc B g o dim A asd _ _ _ _ _ _ _ ops P
    (fun q hq => (est P q hq).1) p hp h4 d.X d.Y d.F d.s d.t N d.ext diag
    _ b k Metric.isOpen_ball cb ck (fun h hh => eqn h (by simpa using hh))
  have rep (h : J) (hh : ‖h‖ < ρ) : d.X.inc (a h) = b h :=
    ha h (by simpa using hh)
  have proj (h : J) (hh : ‖h‖ < ρ) : d.proj (b h) = h := by
    unfold b
    rw [map_add,d.fixes,(sol h hh).1,add_zero]
  refine ⟨d.X,d.Y,⟨⟨ρ,pos,a,k,d.proj,?_,cb.congr (fun _ hh => ha _ hh),joint,
    ck,k0,dk,?_,⟨U,op,zero,?_⟩,?_⟩⟩⟩
  · apply d.X.inj
    rw [rep 0 (by simpa using pos),map_zero]
    simp [b,x0]
  · intro h hh
    refine ⟨by rw [rep h hh,proj h hh],d.F.inj ?_,?_⟩
    · rw [map_zero,← (d.ext _).1,rep h hh,(eqn h hh).1]
    · rw [← curv,rep h hh,(eqn h hh).2]
      exact ⟨fun e => by rw [e]; rfl,fun e => Subtype.ext e⟩
  · intro v hv sv av
    have vs : d.s (d.X.inc v) = 0 := by rw [(d.ext v).1,sv,map_zero]
    obtain ⟨h,hh,e⟩ := (uniq _ hv vs).mp (by rw [(curv v).mpr av,map_zero])
    change b h = d.X.inc v at e
    rw [← e,proj h hh]
    exact ⟨hh,d.X.inj ((rep h hh).trans e)⟩
  · intro σ hσ
    obtain ⟨u,v,w,hu,hv,hw,cv,cw⟩ := d.equivariant gr inv (coexact_closed hc g o dim asd.1)
      (parallelAction hc asd) hp h4 N diag quadraticUnique σ hσ
    refine ⟨u,w,?_,cw,?_⟩
    · intro y z h ey ez
      exact cv y z (by rw [ez,ey,hu])
    · intro h hh
      obtain ⟨m,xe,ke⟩ := equiv u v w hu hv hw h hh
      refine ⟨cv _ _ ?_,ke⟩
      rw [rep _ m,rep _ hh]
      unfold b
      rw [hu,xe,map_add]

open scoped Matrix.Norms.Elementwise in
lemma central_lie {z : Mat r} (hz : ∀ v ∈ G.carrier, v*z = z*v)
    {b : Mat r} (hb : b ∈ G.lie) : b*z = z*b := by
  obtain ⟨c,_,mem,der⟩ := (G.velocity b).mp hb
  have d : BundleConstruction.AtZero c b := der
  have e : (fun t => c t * z) = (fun t => z * c t) := funext fun t => hz _ (mem t)
  have left := d.mul (BundleConstruction.AtZero.const z)
  rw [e] at left
  simpa using left.deriv.unique ((BundleConstruction.AtZero.const z).mul d).deriv

lemma transform_add (b : Loc M r 1) {σ : M → M → Mat r}
    (hs : Stabilizes B A σ) (i x : M) (hx : x ∈ B.patch i) (v : Tangent M x) :
    transform ((A + b) i) (σ i) x v =
    part (A i) x v + (σ i x)ᴴ * part (b i) x v * σ i x := by
  rw [← ((hs.1 i).2 x hx).2 v]
  change (σ i x)ᴴ * (part (A i) x v + part (b i) x v) * σ i x + _ = _ + _
  simp only [transform]
  rw [mul_add,add_mul,add_right_comm]

lemma sameGauge (A : Loc M r 1) (B : Principal M G) :
    Stabilizes B A (fun _ _ => 1) := by
  refine ⟨fun i => ⟨fun _ _ => contMDiffOn_const,fun x hx => ⟨G.one,?_⟩⟩,?_⟩
  · intro v
    have e : diff (fun _ : M => (1 : Mat r)) x v = 0 := by
      ext
      simp [diff,mfderiv_const] <;> rfl
    simp [transform,e]
  · intro i j x hx
    rw [mul_one,(G.unitary _ (B.group i j x hx)).1]

variable {U : Submodule ℝ (Loc M r 0)} {W : Submodule ℝ (Loc M r 2)}
  {T : forms B 1 →ₗ[ℝ] W} {S : forms B 1 →ₗ[ℝ] U} {Q : W →ₗ[ℝ] forms B 1}
  {X : Completion g P G (forms B 1) (wOne g A P p G)}
  {Y : Completion g P G W (lp g P p G)}
  (d : Chart B g o dim A T S Q X Y)

local notation "J" => Params g A T S X

lemma centralOrbit (hc : Central B A) (h k : J) :
    Orbit B g A T S X h k ↔ h = k := by
  constructor
  · rintro ⟨σ,hs,b,c,eb,ec,act⟩
    have eq : c = b := by
      apply sections_ext
      intro i x hx v
      rw [act i x hx v,mul_assoc,central_lie (hc σ hs i x hx) ((b.property.1.1 i).2 x hx v),
        ← mul_assoc,(G.unitary _ ((hs.1 i).2 x hx).1).1,one_mul]
    exact Subtype.ext (eb.symm.trans (eq ▸ ec : X.inc b = k.val))
  · rintro rfl
    obtain ⟨b,_,e⟩ := h.property
    exact ⟨_,sameGauge A B,b,b,e,e,fun _ _ _ _ => by simp⟩

lemma orbitIff (h k : J) (hh : ‖h‖ < d.radius) (hk : ‖k‖ < d.radius)
    (sep : ∀ σ, Carries B (A + (d.a h).val) (A + (d.a k).val) σ → Stabilizes B A σ) :
    Equivalent B g o dim A T S Q X Y d h k ↔ Orbit B g A T S X h k := by
  constructor
  · rintro ⟨σ,carry⟩
    have hs := sep σ carry
    obtain ⟨u,w,hu,_,act⟩ := d.action σ hs
    have eq : d.a (u h) = d.a k := by
      apply sections_ext
      intro i x hx v
      have e := ((carry.1 i).2 x hx).2 (v 0)
      rw [transform_add _ hs i x hx] at e
      have ev : (fun _ : Fin 1 => v 0) = v := funext fun j => congrArg v (Subsingleton.elim _ _)
      rw [(act h hh).1 i x hx v,← ev]
      change _ = part (A i) x (v 0) + part ((d.a k).val i) x (v 0) at e
      exact add_left_cancel e
    have uh : ‖u h‖ < d.radius := by simpa using hh
    have uk : u h = k := by
      have t := (d.graph (u h) uh).1
      rw [eq,(d.graph k hk).1] at t
      exact t.symm
    obtain ⟨b,_,eb⟩ := h.property
    obtain ⟨c,_,ec⟩ := (u h).property
    exact ⟨σ,hs,b,c,eb,ec.trans (congrArg Subtype.val uk),hu b c h eb ec⟩
  · rintro ⟨σ,hs,b,c,eb,ec,hbc⟩
    obtain ⟨u,w,hu,_,act⟩ := d.action σ hs
    obtain ⟨z,_,ez⟩ := (u h).property
    have eq : z = c := sections_ext fun i x hx v =>
      (hu b z h eb ez i x hx v).trans (hbc i x hx v).symm
    have uk : u h = k := Subtype.ext (ez.symm.trans (by rw [eq,ec] : X.inc z = k.val))
    subst k
    refine ⟨σ,fun i => ⟨(hs.1 i).1,fun x hx => ⟨((hs.1 i).2 x hx).1,?_⟩⟩,hs.2⟩
    intro v
    rw [transform_add _ hs i x hx]
    exact congrArg (part (A i) x v + ·) ((act h hh).1 i x hx (fun _ => v)).symm


/-- Intrinsic formulation of what must be transferred from the patchwise
slice. The conversion must identify both smooth transports and weak equations. -/
def IntrinsicSlice (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1) (S : forms B 1 →ₗ[ℝ] U)
    (X : Completion g P G (forms B 1) (wOne g A P p G)) :=
  ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (π : X.space.E →L[ℝ] H) (V : Set X.space.E), IsOpen V → 0 ∈ V →
  ∃ (L R : Set X.space.E) (f : X.space.E → H),
    IsOpen L ∧ 0 ∈ L ∧ IsOpen R ∧ 0 ∈ R ∧ f 0 = 0 ∧ ContDiffOn ℝ ∞ f L ∧
    (∀ b, X.inc b ∈ L → AntiSelfDual B g o dim (A + b.val) →
      ∃ c, X.inc c ∈ V ∧ π (X.inc c) = f (X.inc b) ∧ S c = 0 ∧ AntiSelfDual B g o dim (A + c.val) ∧
        ∃ σ, Carries B (A + b.val) (A + c.val) σ) ∧
    ∀ b c, X.inc b ∈ R → X.inc c ∈ R → S b = 0 → S c = 0 →
      ∀ σ, Carries B (A + b.val) (A + c.val) σ → Stabilizes B A σ

theorem quotientOfSlice [FiniteDimensional ℝ J] (slice : IntrinsicSlice B g o dim A S X) :
    QuotientChart B g o dim A T S Q X Y d := by
  obtain ⟨V,ov,zv,cover⟩ := d.cover
  obtain ⟨L,R,f,ol,zl,orr,zr,f0,cf,fixing,sep⟩ := slice J d.proj V ov zv
  have a0 : X.inc (d.a 0) = 0 := by rw [d.base,map_zero]
  have ca := d.smooth.continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self d.positive))
  have sm : ∀ᶠ h in 𝓝 (0 : J), X.inc (d.a h) ∈ R :=
    ca.eventually (orr.mem_nhds (a0.symm ▸ zr : X.inc (d.a 0) ∈ R))
  obtain ⟨ε,pos,small⟩ := Metric.eventually_nhds_iff.mp sm
  let δ := min ε d.radius
  have pd : 0 < δ := lt_min pos d.positive
  have sub : δ ≤ d.radius := min_le_right _ _
  have mem (h : J) (hh : ‖h‖ < δ) : X.inc (d.a h) ∈ R :=
    small (by simpa only [dist_zero_right] using hh.trans_le (min_le_left _ _))
  have orbit (h k : J) (hh : ‖h‖ < δ) (hk : ‖k‖ < δ) :=
    orbitIff d h k (hh.trans_le sub) (hk.trans_le sub)
      (sep _ _ (mem h hh) (mem k hk) (d.graph h (hh.trans_le sub)).2.1
        (d.graph k (hk.trans_le sub)).2.1)
  refine ⟨δ,pd,sub,?_,fun h k hh hk _ _ => orbit h k hh hk,?_⟩
  · have c0 : ContinuousAt f 0 := cf.continuousOn.continuousAt (ol.mem_nhds zl)
    have ne : ∀ᶠ x in 𝓝 (0 : X.space.E), x ∈ L ∧ ‖f x‖ < δ :=
      Filter.Eventually.and (ol.mem_nhds zl) (c0.norm.eventually (gt_mem_nhds (by simp [f0,pd])))
    obtain ⟨Z,hZ,op,z⟩ := mem_nhds_iff.mp ne
    refine ⟨Z,op,z,f,f0,cf.mono (fun _ h => (hZ h).1),?_⟩
    intro b hb ab
    obtain ⟨l,sm'⟩ := hZ hb
    obtain ⟨c,v,e,sc,ac,σ,tr⟩ := fixing b l ab
    obtain ⟨small',inv⟩ := cover c v sc ac
    rw [← e,inv]
    refine ⟨by rwa [e],(d.graph _ small').2.2.mpr ?_,σ,tr⟩
    rwa [inv]
  · intro central unobstructed
    have unob (h : J) (hh : ‖h‖ < δ) : AntiSelfDual B g o dim (A + (d.a h).val) := by
      apply (d.graph h (hh.trans_le sub)).2.2.mp
      apply Subtype.ext
      have m := (d.κ h).property
      change (d.κ h).val ∈ (LinearMap.ker Q).map Y.inc at m
      rw [unobstructed,Submodule.map_bot] at m
      exact m
    exact ⟨(Submodule.equivMapOfInjective X.inc X.inj _).finrank_eq.symm,
      unob,fun h k hh hk => (orbit h k hh hk).trans (centralOrbit central h k)⟩

theorem resultOfIntrinsicSlice
    (bridge : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1) (asd : AntiSelfDual B g o dim A)
      (P : ChartPartition M) (p : ℝ), 2 < p → p < 4 →
      ∀ X : Completion g P G (forms B 1) (wOne g A P p G),
        IntrinsicSlice B g o dim A (codiff g asd.1) X) : result := by
  intro M hc r G B g o dim A asd
  have split := combined_splitting hc asd
  refine ⟨_,_,_,grad asd.1,dPlus g o dim asd.1,codiff g asd.1,plusAdjoint g o dim asd.1,
    (boundedSliceInverse hc asd).1,elliptic_symbols hc g o dim asd.1,descent_zero hc g asd.1,
    descent_middle hc asd split,descent_last hc asd split,?_⟩
  intro P p hp h4
  obtain ⟨X,Y,⟨d⟩⟩ := coulombChart hc asd P hp h4
  letI : FiniteDimensional ℝ (LinearMap.ker (dPlus g o dim asd.1) ⊓
      LinearMap.ker (codiff g asd.1) : Submodule ℝ (forms B 1)) :=
    (boundedSliceInverse hc asd).1.2.2.2.2.2.2.2.1
  exact ⟨X,Y,d,quotientOfSlice d (bridge hc B g o dim A asd P p hp h4 X)⟩

section
open GaugeBundleAtlas ASDSlice
open scoped ENNReal Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

/-- Extend only the finitely many harmonic coordinates. No density of
smooth gauge-compatible perturbations in the patch model is needed. -/
lemma extendCoordinates {E F H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (j : E →ₗ[ℝ] F) (f : E →ₗ[ℝ] H)
    (bound : ∃ C : ℝ, ∀ b, ‖f b‖ ≤ C * ‖j b‖) :
    ∃ π : F →L[ℝ] H, ∀ b, π (j b) = f b := by
  let e := (Module.finBasis ℝ H).equivFun.toContinuousLinearEquiv
  let L := e.toContinuousLinearMap.comp (f.compLeftInverse j)
  choose v hv using fun i => exists_extension_norm_eq (LinearMap.range j)
    ((ContinuousLinearMap.proj i).comp L)
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi v),fun b => ?_⟩
  change e.symm (fun i => v i (j b)) = f b
  apply e.symm_apply_eq.mpr
  funext i
  have eq := (hv i).1 (⟨j b,b,rfl⟩ : LinearMap.range j)
  change v i (j b) = e (f.compLeftInverse j ⟨j b,b,rfl⟩) i at eq
  rw [LinearMap.compLeftInverse_apply_of_bdd f j bound b (j b) rfl] at eq
  exact eq

set_option backward.isDefEq.respectTransparency false
/-- Pull the patchwise implicit gauge and local separation through coordinate
comparison maps. Only the output of the slice operation needs regularity. -/
theorem transferSlice {q : ℝ≥0∞} [Fact (1 ≤ q)] {Z : Presentation B q}
    {a : Forms Z} (m : ASDSlice.Model Z g a)
    (sl : Slice Z m) (loc : LocalQuotient Z m)
    (read : X.space.E →L[ℝ] m.C)
    (lower : ∃ C : ℝ, ∀ b, ‖X.inc b‖ ≤ C * ‖read (X.inc b)‖)
    (adj : ∀ b, S b = 0 → m.S (read (X.inc b)) = 0)
    (transport : ∀ (b c : forms B 1) σ, Carries B (A + b.val) (A + c.val) σ →
      ∃ u, Transports Z (a + (read (X.inc b)).val) (a + (read (X.inc c)).val) u ∧
        (Transports Z a a u → Stabilizes B A σ))
    (regular : ∀ b : forms B 1, AntiSelfDual B g o dim (A + b.val) →
      ∀ z : m.C, m.S z = 0 → ∀ u, Transports Z (a + (read (X.inc b)).val) (a + z.val) u →
      ∃ c, read (X.inc c) = z ∧ S c = 0 ∧ AntiSelfDual B g o dim (A + c.val) ∧
        ∃ σ, Carries B (A + b.val) (A + c.val) σ) :
    IntrinsicSlice B g o dim A S X := by
  intro H _ _ _ π W opw zw
  obtain ⟨C,hC⟩ := lower
  let j : forms B 1 →ₗ[ℝ] m.C := read.toLinearMap.comp X.inc
  let F : forms B 1 →ₗ[ℝ] H := π.toLinearMap.comp X.inc
  have bd (b : forms B 1) : ‖F b‖ ≤ ‖π‖ * C * ‖j b‖ := by
    change ‖π (X.inc b)‖ ≤ ‖π‖ * C * ‖read (X.inc b)‖
    rw [mul_assoc]
    exact (π.le_opNorm (X.inc b)).trans (mul_le_mul_of_nonneg_left (hC b) (norm_nonneg _))
  obtain ⟨write,hw⟩ := extendCoordinates (E := ↥(forms B 1)) (F := ↥m.C) (H := H) j F ⟨‖π‖ * C, fun b => by exact bd b⟩
  obtain ⟨l,e,hl,sol,_⟩ := sl
  obtain ⟨L,sub,ol,zl⟩ := mem_nhds_iff.mp (hl.and sol)
  obtain ⟨R,V,orr,zr,ov,zv,sep⟩ := mem_nhds_prod_iff'.mp loc
  let t := fun x => m.T (read x,l (read x))
  have t0 : t 0 = 0 := by unfold t; rw [map_zero,e,m.identity]
  have smooth : ContDiffOn ℝ ∞ t (read ⁻¹' L) := by
    intro x hx
    have h : ContDiffAt ℝ ∞ l (read x) := (sub hx).1
    have hr : ContDiffAt ℝ ∞ read x := read.contDiff.contDiffAt
    exact (m.smooth.contDiffAt.comp x (hr.prodMk (h.comp x hr))).contDiffWithinAt
  have near : read ⁻¹' L ∈ 𝓝 (0 : X.space.E) :=
    (ol.preimage read.continuous).mem_nhds (by simpa using zl)
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp (opw.mem_nhds zw)
  have cont : ContinuousAt (fun x => C * ‖t x‖) 0 :=
    (smooth.continuousOn.continuousAt near).norm.const_mul C
  have ne : ∀ᶠ x in 𝓝 (0 : X.space.E), read x ∈ L ∧ C * ‖t x‖ < ε :=
    Filter.Eventually.and near (cont.eventually (gt_mem_nhds (by simp [t0,pos])))
  obtain ⟨D,subD,od,zd⟩ := mem_nhds_iff.mp ne
  refine ⟨D,read ⁻¹' (R ∩ V),write ∘ t,od,zd,(orr.inter ov).preimage read.continuous,
    by simpa using And.intro zr zv,by simp [t0],
    write.contDiff.comp_contDiffOn (smooth.mono (fun _ h => (subD h).1)),?_,?_⟩
  · intro b hb ab
    obtain ⟨h,small⟩ := subD hb
    obtain ⟨c,eq,sc,ac,tr⟩ := regular b ab _ (sub h).2.1 _ (sub h).2.2
    change read (X.inc c) = t (X.inc b) at eq
    refine ⟨c,ball ?_,?_,sc,ac,tr⟩
    · rw [Metric.mem_ball,dist_zero_right]
      exact (hC c).trans_lt (by rwa [eq])
    · rw [Function.comp_apply,← eq]
      exact (hw c).symm
  · intro b c hb hc sb sc σ carry
    obtain ⟨u,tr,h⟩ := transport b c σ carry
    exact h (sep  (show (read (X.inc b),read (X.inc c)) ∈ R ×ˢ V from ⟨hb.1,hc.2⟩)
      (adj b sb) (adj c sc) u tr)
end
section
open MeasureTheory GaugeBundleAtlas ASDSlice GaugeSpaces P102.U4
open scoped ENNReal Matrix.Norms.Operator
open private det_regular from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

/-- A smooth Coulomb representative satisfies the actual patchwise slice
equation. Test against a local section extended by zero, and use the global
adjoint formula before converting the resulting zero integral to coordinates. -/
theorem readCoulomb (hc : Closed M) (dim : M.dim = 4) (hA : PrincipalConnection B A)
    (P : ChartPartition M) {q : ℝ≥0∞} [Fact (1 ≤ q)] {Z : Presentation B q}
    {a : Forms Z} (ha : Background Z A a) (m : ASDSlice.Model Z g a)
    (v : forms B 1) (b : m.C)
    (hb : ∀ i j, value (b.val i j) =ᵐ[μ] localCoefficient v.val (Z.patch i) j)
    (sv : codiff g hA v = 0) : m.S b = 0 := by
  have hm := metricSmooth (P := Z) g
  have hp : ∀ i {x}, x ∈ (Z.patch i).D → (metric Z g i x).PosDef := metricPositive (P := Z) g
  apply Subtype.ext
  refine adjoint_unique Z g hm hp a b.val _ _ ((m.data _).mp (m.S b).property)
    ((m.data _).mp m.Y.zero_mem) (m.adjoint b) ?_
  intro i φ ht
  let u := testSection Z i ht
  let F := paired g (grad hA u) v
  let f := fun x => F ((Z.patch i).param x) * Real.sqrt (metric Z g i x).det
  have int : IntegrableOn f Ω := by
    have cont : Continuous F := (contMDiffOn_univ.mp (pair1_smooth g (grad hA u) v)).continuous
    exact ((((cont.comp_continuousOn (Z.patch i).smooth.continuousOn).mul
      (det_regular _ (hm i)).continuousOn.sqrt).mono (Z.patch i).large).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have vanish : ∫ x, f x ∂μ = 0 := by
    have supp (y : M) (hy : y ∉ (Z.patch i).region) : F y = 0 := by
      have eq : (grad hA u).val y y = 0 := (test_vanishes Z hA i ht y hy).2
      simp [F,paired,formPair,eq]
    refine (patch_integral Z dim g P i F supp int).symm.trans ((grad_adjoint hc g hA P u v).trans ?_)
    rw [sv]
    exact (zeroPair P _).2
  have ez : ∀ᵐ x ∂μ, readData Z 0 i x = 0 := by
    have h := dataMatrix_ae (P := Z) 0 i
    rw [map_zero] at h
    exact h.symm.trans (Lp.coeFn_zero (Mat r) q μ)
  suffices ∀ t : GaugeSpaces.X → ℝ, t =ᵐ[μ] f → vanishes Ω t by
    apply this
    filter_upwards [ez,ae_all_iff.mpr (hb i),ae_all_iff.mpr (test_cov Z ha hA i ht),
      ae_restrict_mem Ω.isOpen.measurableSet] with x z ev et hx
    dsimp only [f,F,Submodule.coe_zero]
    rw [pair_in_patch Z dim _ _ i x hx (hp i ((Z.patch i).large (Metric.ball_subset_closedBall hx))),z]
    simp only [u,ev,et,map_zero,LinearMap.zero_apply,sub_zero]
    ring
  intro t et
  exact ⟨int.congr et.symm,(integral_congr_ae et).trans vanish⟩
end

section
open MeasureTheory GaugeBundleAtlas ASDSlice GaugeSpaces
open scoped NNReal ENNReal Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

section
open P102.U4 P102.Sobolev
open private smoothSecond from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
open private scalar frames inside region_sub from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
open private value_add_ae from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
variable {q : ℝ≥0∞} [Fact (1 ≤ q)] (Z : Presentation B q)

/-- Vanishing in the sampled frames detects the whole smooth section. -/
theorem detectedByPatches (g : RiemannianMetric M) (dim : M.dim = 4)
    (b : forms B 1) (h : ∀ i j, ∀ᵐ x ∂μ, localCoefficient b.val (Z.patch i) j x = 0) :
    b = 0 := by
  apply diagonal_zero
  intro y
  apply (one_square g b y).2
  obtain ⟨i,x,hx,rfl⟩ := Z.cover y
  let f := paired g b b ∘ (Z.patch i).param
  have cont : ContinuousOn f Ω :=
    ((contMDiffOn_univ.mp (pair1_smooth g b b)).continuous.comp_continuousOn
      (Z.patch i).smooth.continuousOn).mono (inside _)
  have ez : f =ᵐ[μ] fun _ => 0 := by
    filter_upwards [ae_all_iff.mpr (h i),ae_restrict_mem Ω.isOpen.measurableSet] with z e hz
    unfold f
    rw [Function.comp_apply,pair_in_patch Z dim _ _ i z hz (metricPositive (P := Z) g i (inside _ hz))]
    simp [e]
  exact Measure.eqOn_open_of_ae_eq ez Ω.isOpen cont continuousOn_const hx

/-- Realize a smooth matrix in W^{2,p} with its first derivative in the local frame. -/
lemma gaugeOnPatch (d : Patch B) (σ : M → Mat r) (hs : SmoothMatrix (B.patch d.frame) σ) :
    ∃ w : Coeff Ω q r 2, value w =ᵐ[μ] σ ∘ d.param ∧
      ∀ᵐ x ∂μ, ∀ k : I, Matrix.of (fun l m => sobolevDerivative (w l m)
        (⟨{k},by simp⟩ : SobolevIndex 4 2) x) =
          diff σ (d.param x) (mfderiv 𝓘(ℝ,GaugeSpaces.X) M.model d.param x (coordinateVector 4 k)) := by
  have sm (l m : Fin r) : ContDiffOn ℝ ∞ (fun x => σ (d.param x) l m) d.D :=
    ((hs l m).comp d.smooth (fun _ hx => d.sub (d.forward hx))).contDiffOn
  choose w hw using fun l m => smoothSecond q Ω (U := ⟨d.D,d.openD⟩)
    (isCompact_closedBall 0 1) Metric.ball_subset_closedBall d.large _ (sm l m)
  have jet (l m : Fin r) (k : I) : ∀ᵐ x ∂μ, sobolevDerivative (w l m)
      (⟨{k},by simp⟩ : SobolevIndex 4 2) x =
      fderiv ℝ (fun z => σ (d.param z) l m) x (coordinateVector 4 k) := by
    obtain ⟨v,hv⟩ := scalar q Ω d.openD (isCompact_closedBall 0 1)
      Metric.ball_subset_closedBall d.large _ (sm l m)
    have same : sobolevUnderlying v = sobolevUnderlying (w l m) :=
      Lp.ext ((hw l m).trans (hv.mono fun _ a => a.1.symm)).symm
    have eq : sobolevDerivative (w l m) (⟨{k},by simp⟩ : SobolevIndex 4 2) =
        sobolevDerivative v (firstIndex k) := by
      apply sobolev_derivative_unique
      change distributionPartial {k} (regularDistribution Ω (sobolevUnderlying v)) = _
      rw [same]
      exact sobolev_derivative_distribution Ω 2 q (w l m) ⟨{k},by simp⟩
    rw [eq]
    exact hv.mono fun _ a => a.2 k
  refine ⟨w,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun l => ae_all_iff.mpr (hw l))] with x e
    exact Matrix.ext fun l m => e l m
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,ae_all_iff.mpr (fun l =>
    ae_all_iff.mpr (fun m => ae_all_iff.mpr (jet l m)))] with x hx e
  intro k
  ext l m
  have hd := inside d hx
  have H := mfderiv_comp x
    (((hs l m).contMDiffAt ((B.opened _).mem_nhds (d.sub (d.forward hd)))).mdifferentiableAt (by simp))
    ((d.smooth.contMDiffAt (d.openD.mem_nhds hd)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at H
  exact (e l m k).trans (DFunLike.congr_fun H (coordinateVector 4 k))

theorem sampleGauge {σ : M → M → Mat r} (hs : Parallel.GaugeField B σ) :
    ∃ w : Maps Z, Gauges Z.pieces w ∧
      (∀ i, value (w i) =ᵐ[μ] σ (Z.patch i).frame ∘ (Z.patch i).param) ∧
      ∀ i, ∀ᵐ x ∂μ, ∀ k : I, Matrix.of (fun l m => sobolevDerivative (w i l m)
        (⟨{k},by simp⟩ : SobolevIndex 4 2) x) =
          diff (σ (Z.patch i).frame) ((Z.patch i).param x)
            (mfderiv 𝓘(ℝ,GaugeSpaces.X) M.model (Z.patch i).param x (coordinateVector 4 k)) := by
  choose w hw using fun i => gaugeOnPatch (q := q) (Z.patch i) _ (hs.1 _).1
  refine ⟨w,⟨?_,?_⟩,fun i => (hw i).1,fun i => (hw i).2⟩
  · intro i
    filter_upwards [(hw i).1,ae_restrict_mem Ω.isOpen.measurableSet] with x e hx
    rw [e]
    exact (hs.1 _).2 _ ((Z.patch i).sub ((Z.patch i).forward (inside _ hx)))
  intro i j d hd
  have valid := Z.valid i j d hd
  filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hw i).1),
    ae_restrict_of_ae_restrict_of_subset d.subV (hw j).1,valid.2.2,
    ae_restrict_mem d.V.isOpen.measurableSet] with x ei ej et hx
  have hy := frames (Z.patch i) (Z.patch j) (valid.1 hx)
  have he := (congrArg (Z.patch i).param (valid.2.1 hx)).trans
    ((Z.patch i).right (region_sub _ (valid.1 hx).2))
  rw [ei,ej,et.1]
  simp only [transition,Function.comp_apply,he]
  rw [hs.2 _ _ _ hy,← mul_assoc,← mul_assoc,(G.unitary _ (B.group _ _ _ hy)).2,one_mul]

/-- Passing to finitely many patches preserves smooth gauge identifications.
If the very same sampled gauge fixes the reference connection, it fixes it
in all original frames. -/
theorem smoothTransport (g : RiemannianMetric M) (dim : M.dim = 4)
    {a : Forms Z} (ha : Background Z A a)
    (b c : forms B 1) (v w : Forms Z)
    (hb : ∀ i j, value (v i j) =ᵐ[μ] localCoefficient b.val (Z.patch i) j)
    (hc : ∀ i j, value (w i j) =ᵐ[μ] localCoefficient c.val (Z.patch i) j)
    (σ : M → M → Mat r) (carry : Carries B (A + b.val) (A + c.val) σ) :
    ∃ u, (∀ i, value (u i) =ᵐ[μ] σ (Z.patch i).frame ∘ (Z.patch i).param) ∧
      Transports Z (a + v) (a + w) u ∧
      (Transports Z a a u → Stabilizes B A σ) := by
  have hs : Parallel.GaugeField B σ :=
    ⟨fun i => ⟨(carry.1 i).1,fun x hx => ((carry.1 i).2 x hx).1⟩,carry.2⟩
  obtain ⟨u,hu,e,jet⟩ := sampleGauge Z hs
  have vals (i : Fin Z.n) (k : I) :
      ∀ᵐ x ∂μ, value ((a + v) i k) x = localCoefficient (A + b.val) (Z.patch i) k x ∧
        value ((a + w) i k) x = localCoefficient (A + c.val) (Z.patch i) k x := by
    filter_upwards [ha.2 i k,hb i k,hc i k,value_add_ae (a i k) (v i k),
      value_add_ae (a i k) (w i k)] with x ea eb ec ev ew
    rw [ea,eb] at ev
    rw [ea,ec] at ew
    exact ⟨ev,ew⟩
  refine ⟨u,e,⟨hu,?_⟩,?_⟩
  · intro i
    filter_upwards [ae_all_iff.mpr (vals i),e i,jet i,ae_restrict_mem Ω.isOpen.measurableSet]
      with x en es ej hx
    intro k
    rw [(en k).1,(en k).2,es,ej k]
    exact (((carry.1 (Z.patch i).frame).2 _ ((Z.patch i).sub
      ((Z.patch i).forward (inside _ hx)))).2 _).symm
  intro fixA
  let t : forms B 1 := ⟨Parallel.act σ b.val,Parallel.act_mem hs b.property⟩
  have diffEq (i : M) (x : M) (hx : x ∈ B.patch i) (y : Tangent M x) :
      transform (A i) (σ i) x y + part (t.val i) x y =
      part (A i) x y + part (c.val i) x y := by
    have eq := ((carry.1 i).2 x hx).2 y
    change (σ i x)ᴴ * (part (A i) x y + part (b.val i) x y) * σ i x + _ = _ at eq
    rw [mul_add,add_mul,add_right_comm] at eq
    exact eq
  have tc : t = c := by
    apply sub_eq_zero.mp
    apply detectedByPatches Z g dim
    intro i k
    filter_upwards [fixA.2 i,ha.2 i k,e i,jet i,ae_restrict_mem Ω.isOpen.measurableSet]
      with x ex ea es ej hx
    have iden := ex k
    rw [ea,es,ej k] at iden
    let d := Z.patch i
    let y := mfderiv 𝓘(ℝ,GaugeSpaces.X) M.model d.param x (coordinateVector 4 k)
    have eq := diffEq d.frame (d.param x) (d.sub (d.forward (inside d hx))) y
    change part (A d.frame) (d.param x) y = transform (A d.frame) (σ d.frame) (d.param x) y at iden
    rw [← iden] at eq
    exact sub_eq_zero.mpr (add_left_cancel eq)
  refine ⟨fun i => ⟨(hs.1 i).1,fun x hx => ⟨(hs.1 i).2 x hx,?_⟩⟩,hs.2⟩
  intro y
  have eq := diffEq i x hx y
  rw [tc] at eq
  exact add_right_cancel eq
end

section
open P102.U4 P102.Sobolev
open private value_add_ae from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {Z : Presentation B q}
  {a : Forms Z}

def Samples (v : forms B 1) (b : Forms Z) :=
  ∀ i j, value (b i j) =ᵐ[μ] localCoefficient v.val (Z.patch i) j

lemma Samples.unique {v : forms B 1} {b c : Forms Z} (hb : Samples v b)
    (hc : Samples v c) : b = c := by
  funext i k
  exact coeff_ext ((hb i k).trans (hc i k).symm)

lemma Samples.add {u v : forms B 1} {b c : Forms Z} (hb : Samples u b)
    (hc : Samples v c) : Samples (u + v) (b + c) := by
  intro i k
  filter_upwards [value_add_ae (b i k) (c i k),hb i k,hc i k] with x e e₁ e₂
  rw [e₁,e₂] at e
  exact e

lemma Samples.smul {v : forms B 1} {b : Forms Z} (hb : Samples v b) (s : ℝ) :
    Samples (s • v) (s • b) := by
  intro i k
  filter_upwards [hb i k,ae_all_iff.mpr fun l => ae_all_iff.mpr fun m =>
    Lp.coeFn_smul s (sobolevUnderlying (b i k l m))] with x e h
  change value (s • b i k) x = s • localCoefficient v.val (Z.patch i) k x
  rw [← e]
  exact Matrix.ext fun l m => h l m

lemma smoothCoordinates (ha : Background Z A a) (hA : PrincipalConnection B A)
    (m : ASDSlice.Model Z g a) :
    ∃ j : forms B 1 →ₗ[ℝ] m.C, ∀ b, Samples b (j b).val := by
  choose f hf using fun b : forms B 1 => show ∃ v : m.C, Samples b v.val from by
    obtain ⟨v,hv,ev⟩ := smooth_perturbation Z ha hA b
    exact ⟨⟨v,(m.forms v).mpr hv⟩,ev⟩
  exact ⟨{ toFun := f
           map_add' := fun b c => Subtype.ext ((hf _).unique ((hf b).add (hf c)))
           map_smul' := fun s b => Subtype.ext ((hf _).unique ((hf b).smul s)) },hf⟩

/-- These inequalities involve smooth sections only. -/
def PatchBounds (A : Loc M r 1) (P : ChartPartition M) (g : RiemannianMetric M)
    (p : ℝ) (Z : Presentation B q) :=
  ∃ C D : ℝ, ∀ (b : forms B 1) (v : Forms Z), Samples b v →
    ‖v‖ ≤ C * wOne g A P p G b.val ∧ wOne g A P p G b.val ≤ D * ‖v‖

/-- Recover a smooth representative of a sliced, gauge-transformed ASD
connection. This statement does not mention any abstract Banach completion. -/
def SmoothRecovery (asd : AntiSelfDual B g o dim A) (m : ASDSlice.Model Z g a) :=
  ∀ (b : forms B 1) (v : Forms Z), Samples b v → AntiSelfDual B g o dim (A + b.val) →
    ∀ z : m.C, m.S z = 0 → ∀ u, Transports Z (a + v) (a + z.val) u →
    ∃ c, Samples c z.val ∧ codiff g asd.1 c = 0 ∧ AntiSelfDual B g o dim (A + c.val) ∧
      ∃ σ, Carries B (A + b.val) (A + c.val) σ
end

section

private lemma curvatureLocal {D E : Form M r 1} {x : M}
    (eq : ∀ᶠ y in 𝓝 x, ∀ v, part D y v = part E y v) (v w : Tangent M x) :
    curvatureAt D x v w = curvatureAt E x v w := by
  have same (Y : TangentField M) (s : M → Mat r) :
      derivative D Y s =ᶠ[𝓝 x] derivative E Y s :=
    eq.mono fun y h => by simp only [derivative,h]
  have twice (Y Z : TangentField M) (s : M → Mat r) :
      derivative D Y (derivative D Z s) x = derivative E Y (derivative E Z s) x := by
    rw [(same Y _).self_of_nhds]
    exact congrArg₂ (· + ·) (C601.dir_congr (X := Y) (same Z s))
      (congrArg (part E x (Y x) * ·) (same Z s).self_of_nhds)
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (twice _ _ _) (twice _ _ _))
    (same _ _).self_of_nhds

/-- Gauge covariance in the full smooth gauge relation used in the target. -/
theorem carriesASD {D E : Loc M r 1} {σ : M → M → Mat r}
    (hd : AntiSelfDual B g o dim D) (he : PrincipalConnection B E)
    (tr : Carries B D E σ) : AntiSelfDual B g o dim E := by
  refine ⟨he,fun i => ⟨_,curvatureSpec he i,?_⟩⟩
  intro x hx
  obtain ⟨F,hF,asd⟩ := hd.2 i
  have frame : FrameChange (B.patch i) (σ i) :=
    ⟨(tr.1 i).1,fun y hy => G.unitary _ (((tr.1 i).2 y hy).1)⟩
  have eq : ∀ᶠ y in 𝓝 x, ∀ v,
      part (C601.transformed (D i) (σ i)) y v = part (E i) y v :=
    ((B.opened i).eventually_mem hx).mono fun y hy => ((tr.1 i).2 y hy).2
  let L := BundleConstruction.conjMap (σ i x)
  have act (v : Fin 2 → Tangent M x) : curvatureForm he i x v = L (F x v) := by
    rw [(curvatureSpec he i).2 x hx,← curvatureLocal eq,C601.cov (B.opened i)
      (hd.1.1 i).1 hx frame]
    have same : C601.F (B.opened i) (hd.1.1 i).1 x ![v 0,v 1] = F x v := by
      exact ((curvatureSpec hd.1 i).2 x hx ![v 0,v 1]).trans (hF.2 x hx v).symm
    rw [same]
    rfl
  intro b hb
  simp only [AlternatingMap.neg_apply,act,← map_neg,← map_smul]
  exact congrArg L (asd x hx b hb)
end

/-- Remaining comparison obligations between the two Sobolev models. -/
structure Comparison (asd : AntiSelfDual B g o dim A)
    (X : Completion g P G (forms B 1) (wOne g A P p G))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Z : Presentation B q}
    {a : Forms Z} (m : ASDSlice.Model Z g a) where
  read : X.space.E →L[ℝ] m.C
  lower : ∃ C : ℝ, ∀ b, ‖X.inc b‖ ≤ C * ‖read (X.inc b)‖
  coeff : ∀ b i j, value ((read (X.inc b)).val i j) =ᵐ[μ] localCoefficient b.val (Z.patch i) j
  regular : ∀ b : forms B 1, AntiSelfDual B g o dim (A + b.val) →
      ∀ z : m.C, m.S z = 0 → ∀ u, Transports Z (a + (read (X.inc b)).val) (a + z.val) u →
      ∃ c, read (X.inc c) = z ∧ codiff g asd.1 c = 0 ∧ AntiSelfDual B g o dim (A + c.val) ∧
        ∃ σ, Carries B (A + b.val) (A + c.val) σ


private theorem completeRead {V E F : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (i : V →ₗ[ℝ] E) (j : V →ₗ[ℝ] F) (dense : DenseRange i)
    (bd : ∃ C : ℝ, ∀ b, ‖j b‖ ≤ C * ‖i b‖) :
    ∃ read : E →L[ℝ] F, ∀ b, read (i b) = j b :=
  ⟨j.extendOfNorm i,LinearMap.extendOfNorm_eq dense bd⟩

set_option backward.isDefEq.respectTransparency false in
theorem comparisonOfEstimates (asd : AntiSelfDual B g o dim A)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Z : Presentation B q} {a : Forms Z}
    (ha : Background Z A a) (m : ASDSlice.Model Z g a)
    (bounds : PatchBounds A P g p Z) (smooth : SmoothRecovery asd m)
    (X : Completion g P G (forms B 1) (wOne g A P p G)) :
    Nonempty (Comparison asd X m) := by
  obtain ⟨j,hj⟩ := smoothCoordinates ha asd.1 m
  obtain ⟨C,D,hd⟩ := bounds
  letI : CompleteSpace m.C := m.closedC.isComplete.completeSpace_coe
  obtain ⟨read,eq⟩ := completeRead (F := ↥m.C) X.inc j X.dense ⟨C,fun v => by
    rw [X.norm]
    exact (hd v _ (hj v)).1⟩
  refine ⟨⟨read,⟨D,?_⟩,?_,?_⟩⟩
  · intro b
    rw [eq,X.norm]
    exact (hd b _ (hj b)).2
  · intro b
    rw [eq]
    exact hj b
  · intro b ab z sz u tr
    rw [eq] at tr
    obtain ⟨c,ec,sc,ac,carry⟩ := smooth b _ (hj b) ab z sz u tr
    exact ⟨c,(eq c).trans (Subtype.ext ((hj c).unique ec)),sc,ac,carry⟩

theorem ofComparison
    (compareModels : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1) (asd : AntiSelfDual B g o dim A)
      (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
      ∀ (X : Completion g P G (forms B 1) (wOne g A P q G))
        (Z : Presentation B q) (a : Forms Z), Background Z A a →
        ∀ m : ASDSlice.Model Z g a, Nonempty (Comparison asd X m)) : Moduli.result := by
  apply resultOfIntrinsicSlice
  intro M hc r G B g o dim A asd P p hp h4 X
  let q : ℝ≥0 := ⟨p,by linarith⟩
  have lo : 2 < q := by exact_mod_cast (show (2 : ℝ) < (q : ℝ) from hp)
  have hi : q < 4 := by exact_mod_cast (show (q : ℝ) < 4 from h4)
  letI : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast (show (1 : ℝ≥0) ≤ q by linarith)⟩
  obtain ⟨Z,a,ha,_,m,sl,loc⟩ := relativeSlice hc B g o dim A asd q lo hi
  obtain ⟨c⟩ := compareModels hc B g o dim A asd P q lo hi X Z a ha m
  exact transferSlice m sl loc c.read c.lower
    (fun b => readCoulomb hc dim asd.1 P ha m b _ (c.coeff b))
    (fun b v σ h => by
      obtain ⟨u,_,tr⟩ := smoothTransport Z g dim ha b v _ _ (c.coeff b) (c.coeff v) σ h
      exact ⟨u,tr⟩) c.regular
/-- The weak and smooth slice equations agree on smooth perturbations.
Use the degree-zero Green operator twice so the potential is a smooth
Laplacian, hence orthogonal to the parallel logarithms. -/
lemma smoothOfWeakCoulomb (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {Z : Presentation B q} {a : Forms Z} (ha : Background Z A a)
    (m : ASDSlice.Model Z g a) (b : forms B 1) (z : m.C)
    (hb : Samples b z.val) (sz : m.S z = 0) : codiff g asd.1 b = 0 := by
  obtain ⟨_,_,_,R,_,_,hr,inv⟩ := smoothInverses hc asd
  let w := R (codiff g asd.1 b)
  let v := R w
  have ew : smoothLaplace g asd.1 v = w := by
    obtain ⟨t,ht⟩ := hr.1 (codiff g asd.1 b)
    change codiff g asd.1 (grad asd.1 (R w)) = w
    rw [← show codiff g asd.1 t = w from ht,inv]
  have hp : ∀ i {x}, x ∈ (Z.patch i).D → (metric Z g i x).PosDef := metricPositive (P := Z) g
  have perp : Perp Z g a (fun i => value (lifted Z w i)) := by
    obtain ⟨y,hy,ey⟩ := smooth_perturbation Z ha asd.1 (grad asd.1 v)
    have adj := smooth_weak Z hc dim asd.1 ha (metricSmooth (P := Z) g) hp v y ey
    rw [ew] at adj
    exact adjoint_perp hc g o dim A asd hq h4 Z hp a y ha hy _ adj
      (sample_log Z w (lifted_value Z w)).1
  let l : m.L := ⟨lifted Z w,(m.logs _).mpr ⟨sample_log Z w (lifted_value Z w),perp⟩⟩
  have sampled : Samples (grad asd.1 w) (m.D l).val := by
    intro i k
    exact (show value ((m.D l).val i k) =ᵐ[μ] cov Z a l.val i k from m.derivative l i k).trans
      (lifted_cov Z ha asd.1 w i k)
  have rem : Samples (grad asd.1 w + (-1 : ℝ) • b) (m.D l + (-1 : ℝ) • z).val :=
    sampled.add (hb.smul (-1))
  have cancel : codiff g asd.1 (grad asd.1 w + (-1 : ℝ) • b) = 0 := by
    let d := codiff g asd.1
    exact (map_add d _ _).trans ((congrArg₂ (· + ·)
      (show d (grad asd.1 w) = d b from inv b)
      ((map_smul d (-1 : ℝ) b).trans (neg_one_smul ℝ (d b)))).trans (add_neg_cancel _))
  have hz := readCoulomb hc dim asd.1 P ha m _ _ rem cancel
  rw [map_add,map_smul,sz,smul_zero,add_zero] at hz
  obtain ⟨e,he⟩ := m.inverse
  have zero : l = 0 := by
    apply e.injective
    rw [map_zero]
    change e.toContinuousLinearMap l = 0
    rw [he]
    exact hz
  have vanish : grad asd.1 w = 0 := by
    apply detectedByPatches Z g dim
    rw [zero,map_zero] at sampled
    intro i k
    filter_upwards [sampled i k,ae_all_iff.mpr (fun _ : Fin r =>
      ae_all_iff.mpr (fun _ : Fin r => Lp.coeFn_zero ℂ (q : ℝ≥0∞) μ))] with x h ez
    rw [← h]
    exact Matrix.ext fun s t => ez s t
  exact (inv b).symm.trans ((congrArg (codiff g asd.1) vanish).trans (map_zero _))

/-- The two remaining analytic steps are uniform norm comparison on smooth
forms and smooth lifting for the relative gauge equation. -/
theorem ofPatchEstimates
    (analysis : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
      ∀ (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
      ∀ (Z : Presentation B q) (a : Forms Z), Background Z A a →
        PatchBounds A P g q Z ∧
        ∀ (b : forms B 1) (v z : Forms Z), Samples b v → AntiSelfDual B g o dim (A + b.val) →
          Adjoint Z g a z 0 → ∀ u, Transports Z (a + v) (a + z) u →
          ∃ c : forms B 1, Samples c z ∧ ∃ σ, Carries B (A + b.val) (A + c.val) σ) :
    Moduli.result := by
  apply ofComparison
  intro M hc r G B g o dim A asd P q _ hq h4 X Z a ha m
  obtain ⟨bd,lift⟩ := analysis hc B g o dim A asd P q hq h4 Z a ha
  refine comparisonOfEstimates asd ha m bd ?_ X
  intro b v hb ab z sz u tr
  have adj := m.adjoint z
  rw [sz,Submodule.coe_zero] at adj
  obtain ⟨c,ec,σ,carry⟩ := lift b v z.val hb ab adj u tr
  exact ⟨c,ec,smoothOfWeakCoulomb hc asd P hq h4 ha m c z ec sz,
    carriesASD ab (addPotential asd.1 c) carry,σ,carry⟩
end

section
open C601
open private entryDeriv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

lemma tangentGauge (hc : Closed M) {x : M} {f : M → Mat r} (s : C601.S x f)
    (m : ∀ᶠ y in 𝓝 x, f y ∈ G.carrier) (v : Tangent M x) :
    (f x)ᴴ * diff f x v ∈ G.lie := by
  let e := extChartAt M.model x
  have hint : M.model.IsInteriorPoint x := by
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ M.model.boundary M
    rw [hc.2]
    simp
  have he : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
    (M.model.isInteriorPoint_iff.mp hint)
  let V := tangentSpaceCastModel M.model x v
  let line := fun t : ℝ => e x + t • V
  have line0 : line 0 = e x := by simp [line]
  have dl : HasDerivAt line V 0 := by
    simpa [line] using (((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add (e x))
  let c := f ∘ e.symm ∘ line
  have c0 : c 0 = f x := by simp [c,line0,e]
  have near : Tendsto (e.symm ∘ line) (𝓝 0) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm (I := M.model) x).tendsto
    rw [extChartAt_to_inv] at h
    exact h.comp (line0 ▸ dl.continuousAt.tendsto : Tendsto line (𝓝 0) (𝓝 (e x)))
  rw [← c0]
  apply GaugeSpaces.logDeriv_mem G (c := c) (near.eventually m)
  apply entryDeriv
  intro i j
  let h := (fun y => f y i j) ∘ e.symm
  have hr : Set.range M.model ∈ 𝓝 (e x) := Filter.mem_of_superset he (by
    intro z hz
    rw [show e = extChartAt M.model x from rfl,extChartAt_target] at hz
    exact hz.2)
  have dh : DifferentiableWithinAt ℝ h (Set.range M.model) (e x) :=
    ((mdifferentiableAt_iff _ _).mp (s.md i j)).2
  have de := (dh.hasFDerivWithinAt.hasFDerivAt hr).comp_hasDerivAt_of_eq 0 dl line0.symm
  exact de.congr_deriv (chartD (s.md i j) v).symm

private lemma transformProduct {x : M} {f h : M → Mat r}
    (sf : C601.S x f) (sh : C601.S x h) (uf : Unitary (f x)) (D : Form M r 1) (v : Tangent M x) :
    transform (transformed D f) h x v = transform D (f*h) x v := by
  have der : diff (f*h) x v = diff f x v * h x + f x * diff h x v := by
    simpa only [dir,ext_self] using dir_mul (X := extend x v) sf sh
  change (h x)ᴴ * transform D f x v * h x + _ = _
  unfold transform
  rw [der,Pi.mul_apply,Matrix.conjTranspose_mul]
  have cancel (k : Mat r) : (f x)ᴴ * (f x * k) = k := by rw [← mul_assoc,uf.1,one_mul]
  simp only [mul_add,add_mul,mul_assoc,cancel,add_assoc]

private lemma transformCongr {x : M} {f h : M → Mat r}
    (e : f =ᶠ[𝓝 x] h) (D : Form M r 1) (v : Tangent M x) :
    transform D f x v = transform D h x v := by
  have eq : diff f x v = diff h x v := by
    simpa only [dir,ext_self] using dir_congr (X := extend x v) e
  rw [transform,transform,e.self_of_nhds,eq]

lemma transformPrincipal (hc : Closed M) {D : Loc M r 1} (hd : PrincipalConnection B D)
    {σ : M → M → Mat r} (hs : Parallel.GaugeField B σ) :
    PrincipalConnection B (fun i => transformed (D i) (σ i)) := by
  have sm (i x : M) (hx : x ∈ B.patch i) : C601.S x (σ i) := fun l m =>
    ((hs.1 i).1 l m).contMDiffAt ((B.opened i).mem_nhds hx)
  refine ⟨fun i => ⟨?_,?_⟩,?_⟩
  · intro V hv sub Y hy l m x hx
    have hY : ∀ᶠ y in 𝓝 x, VF y (Y 0) := (hv.eventually_mem hx).mono fun y h =>
      (hy 0).contMDiffAt (hv.mem_nhds h)
    have s := sm i x (sub hx)
    have h := evS (B.opened i) (hd.1 i).1 (sub hx) hY
    exact ((((s.star.times h).times s).plus (s.star.times (s.along hY.self_of_nhds))) l m).contMDiffWithinAt
  · intro x hx v
    exact G.lie.add_mem (GaugeSpaces.conjugate_mem G ((hs.1 i).2 x hx) ((hd.1 i).2 x hx v))
      (tangentGauge hc (sm i x hx) (((B.opened i).eventually_mem hx).mono
        (fun y h => (hs.1 i).2 y h)) v)
  intro i j x hx v
  have op := (B.opened i).inter (B.opened j)
  have st : C601.S x (B.t i j) := fun l m => (B.smooth i j l m).contMDiffAt (op.mem_nhds hx)
  have ut := G.unitary _ (B.group i j x hx)
  have e : B.t i j * σ j =ᶠ[𝓝 x] σ i * B.t i j := by
    filter_upwards [op.mem_nhds hx] with y hy
    rw [Pi.mul_apply,hs.2 _ _ _ hy,← mul_assoc,← mul_assoc,(G.unitary _ (B.group _ _ _ hy)).2,one_mul]
    rfl
  change transform (D j) (σ j) x v = _
  rw [transformProduct (sm i x hx.1) st (G.unitary _ ((hs.1 i).2 x hx.1)),
    ← transformCongr e,← transformProduct st (sm j x hx.2) ut]
  unfold transform
  rw [hd.2 i j x hx v]
  rfl
end

section
open C601
lemma differenceForm {D : Loc M r 1} (ha : PrincipalConnection B A) (hd : PrincipalConnection B D) :
    ∃ c : forms B 1, ∀ i x, x ∈ B.patch i → ∀ v, part ((A + c.val) i) x v = part (D i) x v := by
  have h : AdjointForm B (D - A) := by
    refine ⟨fun i => ⟨?_,?_⟩,?_⟩
    · intro V hv sub Y hy l m
      exact ((hd.1 i).1 V hv sub Y hy l m).sub ((ha.1 i).1 V hv sub Y hy l m)
    · intro x hx v
      change D i x v - A i x v ∈ G.lie
      rw [alt1,alt1]
      exact G.lie.sub_mem ((hd.1 i).2 x hx _) ((ha.1 i).2 x hx _)
    · intro i j x hx v
      change D j x v - A j x v = _ * (D i x v - A i x v) * _
      rw [alt1,alt1,alt1,alt1,hd.2 i j x hx,ha.2 i j x hx]
      simp only [transform,mul_sub,sub_mul,add_sub_add_right_eq_sub]
  refine ⟨⟨_,normalized_mem h⟩,?_⟩
  intro i x hx v
  change part (A i) x v + normalize B (D-A) i x (fun _ => v) = _
  simp only [ASD.normalize,hx,↓reduceIte,Pi.sub_apply,sub_apply,part,add_sub_cancel]

lemma gaugeOutput (hc : Closed M) (ha : PrincipalConnection B A)
    (b : forms B 1) {σ : M → M → Mat r} (hs : Parallel.GaugeField B σ) :
    ∃ c : forms B 1, Carries B (A + b.val) (A + c.val) σ := by
  obtain ⟨c,ec⟩ := differenceForm ha (transformPrincipal hc (addPotential ha b) hs)
  exact ⟨c,fun i => ⟨(hs.1 i).1,fun x hx =>
    ⟨(hs.1 i).2 x hx,fun v => (ec i x hx v).symm⟩⟩,hs.2⟩
end

section
open MeasureTheory GaugeBundleAtlas ASDSlice GaugeSpaces
open scoped NNReal ENNReal Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

def SmoothGauge {q : ℝ≥0∞} [Fact (1 ≤ q)] (Z : Presentation B q) (u : Maps Z) :=
  ∃ σ, Parallel.GaugeField B σ ∧ ∀ i, value (u i) =ᵐ[μ] σ (Z.patch i).frame ∘ (Z.patch i).param

theorem recoverFromGauge (hc : Closed M) (g : RiemannianMetric M) (dim : M.dim = 4)
    (hA : PrincipalConnection B A) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Z : Presentation B q} {a : Forms Z} (ha : Background Z A a)
    {b : forms B 1} {v z : Forms Z} (hb : Samples b v) {u : Maps Z}
    (tr : Transports Z (a + v) (a + z) u) (hu : SmoothGauge Z u) :
    ∃ c : forms B 1, Samples c z ∧ ∃ σ, Carries B (A + b.val) (A + c.val) σ := by
  obtain ⟨σ,hs,eu⟩ := hu
  obtain ⟨c,carry⟩ := gaugeOutput hc hA b hs
  obtain ⟨w,_,ew⟩ := smooth_perturbation Z ha hA c
  obtain ⟨u',eu',tr',_⟩ := smoothTransport Z g dim ha b c v w hb ew σ carry
  have eq : u' = u := funext fun i => coeff_ext ((eu' i).trans (eu i).symm)
  subst u'
  have wz : w = z := add_left_cancel (tr'.unique tr)
  subst w
  exact ⟨c,ew,σ,carry⟩

theorem ofGaugeRegularity
    (analysis : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
      ∀ (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
      ∀ (Z : Presentation B q) (a : Forms Z), Background Z A a →
        PatchBounds A P g q Z ∧
        ∀ (b : forms B 1) (v z : Forms Z), Samples b v → AntiSelfDual B g o dim (A + b.val) →
          Adjoint Z g a z 0 → ∀ u, Transports Z (a + v) (a + z) u →
          SmoothGauge Z u) : Moduli.result := by
  apply ofPatchEstimates
  intro M hc r G B g o dim A asd P q _ hq h4 Z a ha
  obtain ⟨bounds,reg⟩ := analysis hc B g o dim A asd P q hq h4 Z a ha
  exact ⟨bounds,fun b v z hb ab adj u tr =>
    recoverFromGauge hc g dim asd.1 ha hb tr (reg b v z hb ab adj u tr)⟩

open private region_sub coord_mem inside from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas

/-- Local regularity of the Sobolev gauge suffices. The compatible continuous
representatives supply pointwise group membership and all overlap identities. -/
theorem glueGauge {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {Z : Presentation B q} {u : Maps Z} (hu : Gauges Z.pieces u)
    (reg : ∀ i, ∃ f : GaugeSpaces.X → Mat r, ContDiffOn ℝ ∞ f Ω ∧ value (u i) =ᵐ[μ] f) :
    SmoothGauge Z u := by
  obtain ⟨F,hF,compat⟩ := Gauges.continuousRepresentatives Z hu hq h4
  have smooth (i) : ContDiffOn ℝ ∞ (F i) Ω := by
    obtain ⟨f,hf,e⟩ := reg i
    exact hf.congr (Measure.eqOn_open_of_ae_eq ((hF i).2.2.symm.trans e) Ω.isOpen
      ((hF i).1.mono subset_closure) hf.continuousOn)
  let U := fun i y => F i ((Z.patch i).coord y)
  have mem (i) {y} (hy : y ∈ (Z.patch i).region) :
      y ∈ B.patch (Z.patch i).frame := (Z.patch i).sub (region_sub _ hy)
  have changeFrame (i j) {y} (hi : y ∈ (Z.patch i).region) (hj : y ∈ (Z.patch j).region) :
      let t := B.t (Z.patch i).frame (Z.patch j).frame y
      U j y = tᴴ * U i y * t := by
    intro t
    have e := (Z.patch j).right (region_sub _ hj)
    have eq := compat i j ((Z.patch j).coord y) ⟨coord_mem _ hj,by
      change (Z.patch j).param ((Z.patch j).coord y) ∈ (Z.patch i).region
      rwa [e]⟩
    unfold transition at eq
    simp only [Function.comp_apply,e] at eq
    change U i y * t = t * U j y at eq
    have un : tᴴ * t = 1 := (G.unitary _ (B.group _ _ _ ⟨mem i hi,mem j hj⟩)).1
    rw [mul_assoc,eq,← mul_assoc,un,one_mul]
  choose k hk using Z.cover
  let extendAt := fun i a y =>
    let t := B.t (Z.patch i).frame a y
    tᴴ * U i y * t
  let σ := fun a y => extendAt (k y) a y
  have localEq (i a y) (hi : y ∈ (Z.patch i).region) (ha : y ∈ B.patch a) :
      σ a y = extendAt i a y := by
    have e := changeFrame i (k y) hi (hk y)
    dsimp only [σ,extendAt]
    rw [e,← B.cocycle _ (Z.patch (k y)).frame a y ⟨⟨mem i hi,mem _ (hk y)⟩,ha⟩,
      Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  refine ⟨σ,⟨fun a => ⟨?_,?_⟩,?_⟩,?_⟩
  · intro l m y hy
    let i := k y
    let b := Z.patch i
    have hi : y ∈ b.region := hk y
    have st : C601.S y (B.t b.frame a) := fun j n =>
      (B.smooth _ _ j n).contMDiffAt
        (((B.opened _).inter (B.opened _)).mem_nhds ⟨mem i hi,hy⟩)
    have sf : C601.S y (U i) := by
      intro j n
      let L := (Matrix.entryLinearMap ℝ ℂ j n).toContinuousLinearMap
      exact (L.contDiff.comp_contDiffOn (smooth i)).contMDiffOn.contMDiffAt
        (Ω.isOpen.mem_nhds (coord_mem b hi)) |>.comp y
          (b.inverse.contMDiffAt (b.openW.mem_nhds (region_sub b hi)))
    apply ContMDiffAt.contMDiffWithinAt
    apply ((st.star.times sf).times st l m).congr_of_eventuallyEq
    filter_upwards [(Z.opened i).mem_nhds hi,(B.opened a).mem_nhds hy] with x h h'
    exact congrArg (fun v : Mat r => v l m) (localEq i a x h h')
  · intro y hy
    have ht := B.group _ a y ⟨mem _ (hk y),hy⟩
    exact G.mul _ (G.mul _ (G.inv _ ht) _ ((hF (k y)).2.1
      (subset_closure (coord_mem _ (hk y))))) _ ht
  · intro a b y hy
    dsimp only [σ,extendAt]
    rw [← B.cocycle _ a b y ⟨⟨mem _ (hk y),hy.1⟩,hy.2⟩,Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  · intro i
    filter_upwards [(hF i).2.2,ae_restrict_mem Ω.isOpen.measurableSet] with x e hx
    have hi : (Z.patch i).param x ∈ (Z.patch i).region := ⟨x,hx,rfl⟩
    rw [e,Function.comp_apply,localEq i _ _ hi (mem i hi)]
    simp [extendAt,U,B.diagonal _ _ (mem i hi),(Z.patch i).left (inside _ hx)]

theorem ofLocalRegularity
    (analysis : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
      ∀ (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
      ∀ (Z : Presentation B q) (a : Forms Z), Background Z A a →
        PatchBounds A P g q Z ∧
        ∀ (b : forms B 1) (v z : Forms Z), Samples b v → AntiSelfDual B g o dim (A + b.val) →
          Adjoint Z g a z 0 → ∀ u, Transports Z (a + v) (a + z) u →
          ∀ i, ∃ f : GaugeSpaces.X → Mat r, ContDiffOn ℝ ∞ f Ω ∧ value (u i) =ᵐ[μ] f) : Moduli.result := by
  apply ofGaugeRegularity
  intro M hc r G B g o dim A asd P q _ hq h4 Z a ha
  obtain ⟨bounds,reg⟩ := analysis hc B g o dim A asd P q hq h4 Z a ha
  exact ⟨bounds,fun b v z hb ab adj u tr =>
    glueGauge hq h4 tr.1 (reg b v z hb ab adj u tr)⟩
end

section
open MeasureTheory GaugeBundleAtlas ASDSlice GaugeSpaces
open scoped NNReal ENNReal Matrix.Norms.Operator
open P102.U4 P102.Sobolev
open private columns weak_classical weakColumns_of_sobolev from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceParallel
open private smoothPart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
open private inside from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
open private value_add_ae from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

/-- No boundary regularity of the right hand side is needed. Its weak
derivative identity already supplies integrability on the open ball. -/
private lemma interiorDerivative {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : P102.U4.Sobolev ℂ Ω 2 q) {v : GaugeSpaces.X → ℂ} {w : I → GaugeSpaces.X → ℂ}
    (hv : ContinuousOn v Ω) (hw : ∀ k, ContinuousOn (w k) Ω)
    (ev : v =ᵐ[μ] sobolevUnderlying u)
    (ew : ∀ k, w k =ᵐ[μ] sobolevDerivative u (⟨{k}, by simp⟩ : SobolevIndex 4 2))
    (x : GaugeSpaces.X) (hx : x ∈ Ω) : HasFDerivAt v (columns (fun k => w k x)) x := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_ball (x := (0 : GaugeSpaces.X)) (r := 1)).measure_lt_top.ne
  let cut := fun f : GaugeSpaces.X → ℂ => (Ω : Set GaugeSpaces.X).indicator f
  have eq (f : GaugeSpaces.X → ℂ) : Set.EqOn (cut f) f Ω :=
    fun _ hy => Set.indicator_of_mem hy _
  have ae (f : GaugeSpaces.X → ℂ) : cut f =ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact eq _ hy
  have int {f : GaugeSpaces.X → ℂ} {a : Lp ℂ q μ} (e : f =ᵐ[μ] a) :
      Integrable (cut f) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
      (((Lp.memLp a).integrable Fact.out).congr e.symm)
  have h := weak_classical (int ev) (w := fun k => cut (w k)) (fun k => int (ew k))
    (hv.congr (eq v)) (fun k => (hw k).congr (eq _))
    (weakColumns_of_sobolev u ((ae v).trans ev) (fun k => (ae _).trans (ew k))) x hx
  rw [show (fun k => cut (w k) x) = fun k => w k x from funext fun k => eq _ hx] at h
  exact h.congr_of_eventuallyEq ((eq v).symm.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx))


/-- A Sobolev intertwiner between two connections smooth in the interior
is itself smooth there, even for different left and right coefficients. -/
theorem smoothIntertwiner {q : ℝ≥0∞} [Fact (1 ≤ q)] {Z : Presentation B q}
    {v z : Forms Z} {u : Maps Z} (tr : Transports Z v z u) (i : Fin Z.n)
    (L R : I → GaugeSpaces.X → Mat r)
    (sl : ∀ k, ContDiffOn ℝ ∞ (L k) Ω) (sr : ∀ k, ContDiffOn ℝ ∞ (R k) Ω)
    (el : ∀ k, value (v i k) =ᵐ[μ] L k) (er : ∀ k, value (z i k) =ᵐ[μ] R k)
    (f : GaugeSpaces.X → Mat r) (cf : ContinuousOn f Ω) (ef : value (u i) =ᵐ[μ] f) :
    ContDiffOn ℝ ∞ f Ω := by
  let W := fun k x => f x * R k x - L k x * f x
  let E := fun j l : Fin r => (Matrix.entryLinearMap ℝ ℂ j l).toContinuousLinearMap
  have reg (n : ℕ) (hf : ContDiffOn ℝ n f Ω) (k : I) : ContDiffOn ℝ n (W k) Ω :=
    (hf.mul (contDiffOn_infty.mp (sr k) n)).sub ((contDiffOn_infty.mp (sl k) n).mul hf)
  have deriv (j l : Fin r) (x) (hx : x ∈ Ω) : HasFDerivAt (fun y => f y j l)
      (columns fun k => W k x j l) x := by
    apply interiorDerivative (u i j l) (w := fun k y => W k y j l)
      ((E j l).continuous.comp_continuousOn cf)
      (fun k => (E j l).continuous.comp_continuousOn
        (reg 0 (by simpa using cf) k).continuousOn) _ _ x hx
    · filter_upwards [ef] with y e
      exact congrArg (E j l) e.symm
    · intro k
      filter_upwards [tr.1.1 i,tr.2 i,el k,er k,ef] with y hy h a b c
      have e := congrArg (value (u i) y * ·) (h k)
      rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,(G.unitary _ hy).2,
        one_mul,one_mul,a,b,c] at e
      exact congrArg (E j l) (sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _)))
  let F : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using cf
  | succ n ih =>
    apply F.contDiff.comp_contDiffOn (f := fun x j l => f x j l)
    refine contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun l => ?_
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
    refine ⟨fun x hx => (deriv j l x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have h : ContDiffOn ℝ n (fun x k => W k x j l) Ω :=
      contDiffOn_pi.mpr fun k => (E j l).contDiff.comp_contDiffOn (reg n ih k)
    exact (columns.contDiff.comp_contDiffOn h).congr fun x hx => (deriv j l x hx).fderiv

theorem ofSlicedRegularity
    (analysis : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
      ∀ (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
      ∀ (Z : Presentation B q) (a : Forms Z), Background Z A a →
        PatchBounds A P g q Z ∧
        ∀ (b : forms B 1) (v z : Forms Z), Samples b v → AntiSelfDual B g o dim (A + b.val) →
          Adjoint Z g a z 0 → ∀ u, Transports Z (a + v) (a + z) u →
          ∀ i k, ∃ f : GaugeSpaces.X → Mat r, ContDiffOn ℝ ∞ f Ω ∧ value (z i k) =ᵐ[μ] f) :
    Moduli.result := by
  apply ofLocalRegularity
  intro M hc r G B g o dim A asd P q _ hq h4 Z a ha
  obtain ⟨bounds,reg⟩ := analysis hc B g o dim A asd P q hq h4 Z a ha
  refine ⟨bounds,?_⟩
  intro b v z hb ab adj u tr i
  obtain ⟨F,hF,_⟩ := Gauges.continuousRepresentatives Z tr.1 hq h4
  choose f sf ef using reg b v z hb ab adj u tr i
  have smooth (D : Loc M r 1) (hD : PrincipalConnection B D) (k : I) :
      ContDiffOn ℝ ∞ (localCoefficient D (Z.patch i) k) Ω := by
    let H : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have h : ContDiffOn ℝ ∞ (fun x j l => localCoefficient D (Z.patch i) k x j l) Ω :=
      contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun l =>
        (smoothPart D (Z.patch i) hD k j l).mono (fun _ hx => inside _ hx)
    exact H.contDiff.comp_contDiffOn h
  refine ⟨F i, smoothIntertwiner tr i _ (fun k x => localCoefficient A (Z.patch i) k x + f k x)
    (smooth _ ab.1) (fun k => (smooth _ asd.1 k).add (sf k)) ?_ ?_ _
    ((hF i).1.mono subset_closure) (hF i).2.2, (hF i).2.2⟩
  · intro k
    filter_upwards [value_add_ae (a i k) (v i k),ha.2 i k,hb i k] with x e ea ev
    rw [ea,ev] at e
    exact e
  · intro k
    filter_upwards [value_add_ae (a i k) (z i k),ha.2 i k,ef k] with x e ea ez
    rw [ea,ez] at e
    exact e
end

/-- D03.05. The relative slice and the harmonic obstruction chart describe
the same local moduli problem in the intrinsic Sobolev topology. -/
theorem asdModuli : Moduli.result := by
  apply ofSlicedRegularity
  intro M hc r G B g o dim A asd P q _ hq h4 Z a ha
  obtain ⟨C,D,bounds⟩ := samplingBounds hc B g o dim A asd P q hq h4 Z a ha
  constructor
  · exact ⟨C,D,fun b v hv => bounds b.val b.property v hv⟩
  · intro b v z hv ab adj u tr
    exact slicedRegularity hc B g o dim A asd P q hq h4 Z a ha
      b.val b.property v z hv ab adj u tr

end IndexGeometry.GEO12.ASD.Moduli
