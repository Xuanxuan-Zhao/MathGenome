import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SurfaceHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Products
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CharacterOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectiveK

/-!
# The dual Hopf class on the ordered suspension square

The difference of the two affine triangles detects rational classes in degree two
on the torus. The Alexander–Whitney product of the two normalized loops evaluates
to one on this difference. The same pair of triangles occurs in the ordered
shuffle defining the integral local orientation.

For the Chern class, evaluate a Thom cocycle on the zero section and deform
to the section with coordinate z in the finite chart and 1 at infinity, up to
a common nonzero frame vector. The first homotopy uses an absolute cycle.
The next two homotopies keep the boundary away from the zero section. They
shrink the square into the finite chart and contract its base coordinate
while retaining the fibre coordinate. The resulting radial chain is positive
in the ordered real frame of the complex line.
-/

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.CharacterOrientation
open CharacterSpec
open PeriodicTheory (S0)
open ConnectiveSpec (square)
set_option backward.isDefEq.respectTransparency false

def arc (s : I) : CharacterSpec.Loop := suspMk S0 s (Sum.inl ())

private theorem descend {Y : Type} [TopologicalSpace Y] (f : C(I,Y)) (h : f 0 = f 1) :
    ∃ g : C(CharacterSpec.Loop,Y), ∀ t, g (arc t) = f t := by
  let a : C(S0,C(I,Y)) := ⟨Sum.elim (fun _ => f) (fun _ => .const I (f 0)),
    continuous_sumElim.mpr ⟨continuous_const,continuous_const⟩⟩
  let b : C(I × S0,Y) := a.uncurry.comp ⟨Prod.swap,continuous_swap⟩
  have e : ∀ p : I × S0, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = S0.point → b p = f 0 := by
    rintro ⟨t,⟨⟩|⟨⟩⟩ ht
    · change t = 0 ∨ t = 1 ∨ (Sum.inl () : S0) = Sum.inr PUnit.unit at ht
      rcases ht with rfl|rfl|ht
      · rfl
      · exact h.symm
      · contradiction
    · rfl
  exact ⟨(suspDesc (X := S0) (Y := based Y (f 0)) b e).hom,fun _ => rfl⟩

theorem descend_square {Y : Type} [TopologicalSpace Y] (f : C(I × I,Y))
    (hs : ∀ t, f (0,t) = f (1,t)) (ht : ∀ s, f (s,0) = f (s,1)) :
    ∃ F : C(Loop × Loop,Y), ∀ s t, F (arc s, arc t) = f (s,t) := by
  obtain ⟨g,hg⟩ := descend f.curry (ContinuousMap.ext hs)
  let b : C(I × Loop,Y) := g.uncurry.comp ⟨Prod.swap,continuous_swap⟩
  have e : b.curry 0 = b.curry 1 := by
    ext x
    change g x 0 = g x 1
    induction x using Quot.inductionOn with
    | h p =>
      obtain ⟨s,⟨⟩|⟨⟩⟩ := p
      · change g (arc s) 0 = g (arc s) 1
        rw [hg]
        exact ht s
      · have h : suspMk S0 s S0.point = arc 0 :=
          (suspMk_eq_point (.inr (.inr rfl))).trans (suspMk_eq_point (.inl rfl)).symm
        change g (suspMk S0 s S0.point) 0 = g (suspMk S0 s S0.point) 1
        rw [h,hg]
        exact ht 0
  obtain ⟨k,hk⟩ := descend b.curry e
  let : CompactSpace S0 := inferInstanceAs (CompactSpace (Unit ⊕ PUnit))
  let : T2Space S0 := inferInstanceAs (T2Space (Unit ⊕ PUnit))
  let D : Set (I × S0) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = S0.point}
  have hd : IsClosed D := (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const))
  let : T2Space Loop := Gluing.hausdorffQuot hd
  let : CompactSpace Loop := inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ D))))
  refine ⟨k.uncurry.comp ⟨Prod.swap,continuous_swap⟩,fun s t => ?_⟩
  exact (DFunLike.congr_fun (hk t) (arc s)).trans (DFunLike.congr_fun (hg s) t)

theorem square_map : ∃ F : C(Loop × Loop,BottSpec.S2), ∀ s t, F (arc s,arc t) = square s t := by
  apply descend_square (⟨_,ConnectiveK.square_continuous⟩ : C(I × I,BottSpec.S2))
  · exact fun t => (ConnectiveK.square_boundary 0 t (.inl rfl)).trans
      (ConnectiveK.square_boundary 1 t (.inr (.inl rfl))).symm
  · exact fun s => (ConnectiveK.square_boundary s 0 (.inr (.inr (.inl rfl)))).trans
      (ConnectiveK.square_boundary s 1 (.inr (.inr (.inr rfl)))).symm


open P202Specs.CupProduct P202Specs.SingularChains P202Specs.CohomologyPairs
open P202.Homology.SurfaceHomology.CircleChains
open JointTopology.ProjectiveFormula JointTopology.Homotopy
open Top03Specs.AbsoluteProductAlgebra
open scoped Simplicial TensorProduct
set_option maxHeartbeats 1600000
set_option backward.defeqAttrib.useBackward true

theorem arc_cont : Continuous arc :=
  (continuous_suspMk S0).comp (continuous_id.prodMk continuous_const)

theorem arc_zero : arc 0 = Loop.point := suspMk_eq_point (.inl rfl)
theorem arc_one : arc 1 = Loop.point := suspMk_eq_point (.inr (.inl rfl))

theorem arc_surj : Function.Surjective arc := by
  intro z
  induction z using Quot.inductionOn with
  | h a =>
    obtain ⟨t,x⟩ := a
    rcases x with ⟨⟩|⟨⟩
    · exact ⟨t,rfl⟩
    · exact ⟨0,arc_zero.trans (suspMk_eq_point (X := S0) (t := t)
        (x := S0.point) (.inr (.inr rfl))).symm⟩

theorem loopSphere : Nonempty (Loop ≃ₜ C1_1.Spec.Sphere 1) := by
  obtain ⟨e,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented 0
  let a : I → Fin 1 → I := fun t _ => t
  let v : C(I,C1_1.Spec.Sphere 1) := ⟨fun t => q (a t),
    q.continuous.comp (continuous_pi fun _ => continuous_id)⟩
  have pole (t : I) : v t = e ∞ ↔ t = 0 ∨ t = 1 := by
    exact (hb (a t)).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩
  obtain ⟨f,he⟩ := descend v (((pole 0).mpr (.inl rfl)).trans ((pole 1).mpr (.inr rfl)).symm)
  have hp (t : I) (h : v t = e ∞) : arc t = Loop.point := by
    rcases (pole t).mp h with rfl|rfl
    · exact arc_zero
    · exact arc_one
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      obtain ⟨s,rfl⟩ := arc_surj x
      obtain ⟨t,rfl⟩ := arc_surj y
      rw [he,he]
      intro h
      rcases hf (a s) (a t) h with eq|eq
      · exact congrArg arc (congrFun eq 0)
      · exact (hp s eq).trans (hp t (h.symm.trans eq)).symm
    · intro z
      obtain ⟨s,rfl⟩ := hq.surjective z
      refine ⟨arc (s 0),(he _).trans (congrArg q ?_)⟩
      funext i
      exact congrArg s (Subsingleton.elim 0 i)
  let : CompactSpace Loop := arc_surj.compactSpace arc_cont
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) f.continuous⟩

theorem loopHomology (n : ℕ) (h : n ≤ 1) :
    Nonempty (homology ℚ ℚ (TopCat.of Loop) (n : ℤ) ≃ₗ[ℚ] ℚ) := by
  cases n with
  | zero =>
    obtain ⟨f⟩ := loopSphere
    let : PathConnectedSpace (C1_1.Spec.Sphere 1) := P202.SpheresDisks.sphere_pathConnected 0
    let : PathConnectedSpace Loop := f.symm.pathConnectedSpace
    obtain ⟨e⟩ := P202.SingularDegreeZero.degreeZero ℚ ℚ (TopCat.of Loop)
    let := (pathConnectedSpace_iff_zerothHomotopy.mp (inferInstance : PathConnectedSpace Loop)).2
    exact ⟨e.trans (Finsupp.uniqueLinearEquiv ℚ ℚ (ZerothHomotopy.mk Loop.point))⟩
  | succ n =>
    have hn : n = 0 := by omega
    subst n
    obtain ⟨f⟩ := loopSphere
    let S := P202Specs.SpheresDisks.sphere 1
    let e : homology ℚ ℚ (TopCat.of Loop) 1 ≃ₗ[ℚ] homology ℚ ℚ S 1 :=
      ((homologyFunctor ℚ ℚ 1).mapIso (TopCat.isoOfHomeo f)).toLinearEquiv
    obtain ⟨g⟩ := (P202.SpheresDisks.sphere_ring_homology ℚ 1 1).1 rfl
    exact ⟨(e.trans (P202.SingularDegreeZero.reducedPositiveIso ℚ ℚ S 1
      (by decide)).toLinearEquiv.symm).trans g⟩

theorem loopRank (n : ℕ) (h : n ≤ 1) :
    Module.finrank ℚ (H ℚ (TopCat.of Loop) n) = 1 := by
  obtain ⟨e⟩ := loopHomology n h
  let := e.symm.finiteDimensional
  let g : H ℚ (TopCat.of Loop) n ≃ₗ[ℚ] Module.Dual ℚ (homology ℚ ℚ (TopCat.of Loop) (n : ℤ)) :=
    LinearEquiv.ofBijective _ (P202.UniversalCoefficients.evaluation_bijective ℚ
      (ordinaryComplex ℚ ℚ (TopCat.of Loop)) (n : ℤ))
  rw [g.finrank_eq,Subspace.dual_finrank_eq,e.finrank_eq,Module.finrank_self]

theorem loopAbove (n : ℕ) (hn : 1 < n) : Subsingleton (H ℚ (TopCat.of Loop) n) := by
  obtain ⟨f⟩ := loopSphere
  let := f.symm.t2Space
  obtain ⟨C,_,s⟩ := C4_7.sphereCells (r := 0) f
  have : IsEmpty (P202.Cellular.Cell Loop n) := s.1 n (by omega) (by omega)
  have : Subsingleton (homology ℚ ℚ (TopCat.of Loop) (n : ℤ)) :=
    ModuleCat.isZero_iff_subsingleton.mp (P202.Homology.EulerPoincare.singularZero Loop ℚ n)
  exact (P202.UniversalCoefficients.evaluation_bijective ℚ
    (ordinaryComplex ℚ ℚ (TopCat.of Loop)) (n : ℤ)).injective.subsingleton

abbrev L := TopCat.of Loop
abbrev T := TopCat.of (Loop × Loop)
abbrev ν : ChernSpec.QRing := cupRing ℚ

/-- Künneth leaves only bidegree (1,1) in total degree two. -/
lemma spans (v : H ℚ L 1) (hv : v ≠ 0) (w : H ℚ T 2) :
    ∃ c : ℚ, w = c • cross ℚ L L 1 1 (v ⊗ₜ[ℚ] v) := by
  have hf : JointTopology.ProductsSpec.FiniteDegrees ℚ L := by
    intro n
    by_cases h : n ≤ 1
    · obtain ⟨e⟩ := loopHomology n h
      exact Or.inl e.symm.finiteDimensional
    · let := loopAbove n (by omega)
      exact Or.inr (by infer_instance)
  obtain ⟨t,rfl⟩ := ((JointTopology.Products.fieldCohomology ℚ L L (.inl hf)).1 2).surjective w
  induction t using DirectSum.induction_on with
  | zero => exact ⟨0,by rw [map_zero,zero_smul]⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,by rw [map_add,hx,hy,add_smul]⟩
  | of k t =>
    rcases k with ⟨⟨i,j⟩,hk⟩
    change i+j = 2 at hk
    let F := fun l : P202Specs.AlexanderWhitney.Diagonal 2 => Bidegree ℚ L L l.val
    let k : P202Specs.AlexanderWhitney.Diagonal 2 := ⟨(i,j),hk⟩
    change H ℚ L i ⊗[ℚ] H ℚ L j at t
    change ∃ c : ℚ, crossGrade ℚ L L 2 (DirectSum.lof ℚ _ F k t) = _
    induction t using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x+y,by rw [map_add,map_add,hx,hy,add_smul]⟩
    | tmul a b =>
      by_cases hi : 1 < i
      · exact ⟨0, by rw [(loopAbove i hi).elim a 0,TensorProduct.zero_tmul,map_zero,map_zero,zero_smul]⟩
      by_cases hj : 1 < j
      · exact ⟨0, by rw [(loopAbove j hj).elim b 0,TensorProduct.tmul_zero,map_zero,map_zero,zero_smul]⟩
      have ei : i = 1 := by omega
      have ej : j = 1 := by omega
      subst i j
      obtain ⟨x,rfl⟩ := exists_smul_eq_of_finrank_eq_one (loopRank 1 le_rfl) hv a
      obtain ⟨y,rfl⟩ := exists_smul_eq_of_finrank_eq_one (loopRank 1 le_rfl) hv b
      refine ⟨x*y,?_⟩
      rw [crossGrade,DirectSum.toModule_lof]
      change cross ℚ L L 1 1 _ = _
      rw [TensorProduct.smul_tmul,TensorProduct.tmul_smul,TensorProduct.tmul_smul,map_smul,map_smul,smul_smul]

def lower : Simplex T 2 :=
  (simplexEquiv _ 2).symm ⟨fun x => (arc (triangleParameterU x),arc (triangleParameterV x)),
    (arc_cont.comp triangleParameterU_continuous).prodMk
      (arc_cont.comp triangleParameterV_continuous)⟩

def upper : Simplex T 2 :=
  (simplexEquiv _ 2).symm ⟨fun x => (arc (triangleParameterV x),arc (triangleParameterU x)),
    (arc_cont.comp triangleParameterV_continuous).prodMk
      (arc_cont.comp triangleParameterU_continuous)⟩

lemma paired_faces : face 0 lower = face 2 upper ∧ face 1 lower = face 1 upper ∧
    face 2 lower = face 0 upper := by
  refine ⟨?_,?_,?_⟩ <;> apply (simplexEquiv _ 1).injective <;>
    rw [P202.SingularChains.simplexEquiv_face,P202.SingularChains.simplexEquiv_face] <;>
    apply ContinuousMap.ext <;> intro x <;>
    simp only [lower,upper,ContinuousMap.comp_apply,Equiv.apply_symm_apply,
      ContinuousMap.coe_mk,triangleParameterU_face0,triangleParameterU_face1,
      triangleParameterU_face2,triangleParameterV_face0,triangleParameterV_face1,
      triangleParameterV_face2,arc_zero,arc_one]

lemma eval_eq {w : H ℚ T 2} {f g} (hf : Rep w f) (hg : Rep w g) :
    f lower - f upper = g lower - g upper := by
  obtain ⟨a,rfl,ha⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  obtain ⟨c,hc⟩ := (P202.CupProduct.homologyπ_eq_zero_iff_positive ℚ T 1 (a-b)).mp
    (by rw [map_sub,hb,sub_self])
  have h : boundary ℚ ℚ T 1 (Finsupp.single lower 1) =
      boundary ℚ ℚ T 1 (Finsupp.single upper 1) := by
    rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]
    simp [Fin.sum_univ_three,paired_faces.1,paired_faces.2.1,paired_faces.2.2]
    abel
  have eq : delta ℚ T 1 c (Finsupp.single lower 1) =
      delta ℚ T 1 c (Finsupp.single upper 1) := congrArg c h
  rw [hc,P202.CupProduct.cocycleValue_sub,LinearMap.sub_apply,LinearMap.sub_apply,
    ha,ha,hb',hb'] at eq
  linarith

def fixedEdge : Simplex L 1 := (simplexEquiv _ 1).symm (.const _ Loop.point)

lemma rep_fixed {v : H ℚ L 1} {f} (hf : Rep v f) : f fixedEdge = 0 := by
  obtain ⟨a,rfl,ha⟩ := hf
  let s : Simplex L 2 := (simplexEquiv _ 2).symm (.const _ Loop.point)
  have hf' (i : Fin 3) : face i s = fixedEdge := by
    apply (simplexEquiv _ 1).injective
    rw [P202.SingularChains.simplexEquiv_face]
    simp only [s,fixedEdge,Equiv.apply_symm_apply]
    rfl
  have e := LinearMap.congr_fun (P202.CupProduct.cocycleValue_delta ℚ L 1 a) (Finsupp.single s 1)
  change cocycleValue ℚ L 1 a (boundary ℚ ℚ L 1 _) = 0 at e
  rw [P202.SingularChains.boundary_single] at e
  simpa [Fin.sum_univ_three,hf',ha] using e

open P202Specs.AlexanderWhitney P202.AlexanderWhitney
open CategoryTheory Opposite

def edge (g : C(Loop × Loop,Loop)) (s : Simplex T 1) : Simplex L 1 :=
  (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋1⦌) s

lemma cross_rep {v : H ℚ L 1} {f} (hf : Rep v f) :
    Rep (cross ℚ L L 1 1 (v ⊗ₜ[ℚ] v)) (fun s =>
      f (edge .fst (face 2 s)) * f (edge .snd (face 0 s))) := by
  rw [JointTopology.Products.crossCup]
  obtain ⟨a,ea,ha⟩ := rep_pullback (TopCat.ofHom (ContinuousMap.fst : C(Loop × Loop,Loop))) hf
  obtain ⟨b,eb,hb⟩ := rep_pullback (TopCat.ofHom (ContinuousMap.snd : C(Loop × Loop,Loop))) hf
  obtain ⟨c,hc,he⟩ := (ν.ring T).represents 1 1 a b
  rw [ea,eb] at he
  refine ⟨c,he.symm,fun s => ?_⟩
  have front := face_interval_front_last 1 0 s
  have back := face_interval_back_zero 0 1 s
  rw [interval_self] at front back
  erw [hc,P202.CupProduct.cup_single,one_mul,← front,← back,ha,hb]
  rfl

/-- The lower triangle contributes the two positively traversed edges. The upper front edge is constant. -/
lemma cross_unit {v : H ℚ L 1} {f} (hf : Rep v f) (s : Simplex L 1)
    (hs : ∀ t : I, simplexEquiv L 1 s (Convexity.StdSimplex.homeomorphI.symm t) = arc t)
    (he : f s = 1) :
    ∃ g, Rep (cross ℚ L L 1 1 (v ⊗ₜ[ℚ] v)) g ∧ g lower - g upper = 1 := by
  have ht (x) : simplexEquiv L 1 s x = arc (intervalParameter x) := by
    simpa only [Homeomorph.symm_apply_apply] using! hs (Convexity.StdSimplex.homeomorphI x)
  have e : edge .fst (face 2 lower) = s ∧ edge .snd (face 0 lower) = s ∧
      edge .fst (face 2 upper) = fixedEdge := by
    refine ⟨?_,?_,?_⟩ <;> apply (simplexEquiv _ 1).injective <;>
      unfold edge <;>
      rw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_face] <;>
      apply ContinuousMap.ext <;> intro x <;>
      simp only [lower,upper,fixedEdge,ContinuousMap.comp_apply,Equiv.apply_symm_apply,
        ContinuousMap.coe_mk,triangleParameterU_face0,triangleParameterV_face0,
        triangleParameterU_face2,triangleParameterV_face2,arc_zero,arc_one,ht] <;> rfl
  refine ⟨_,cross_rep hf,?_⟩
  simp only [e.1,e.2.1,e.2.2,he,rep_fixed hf,one_mul,zero_mul,sub_zero]

lemma normalized {v : H ℚ L 1} {f} (hf : Rep v f) (s : Simplex L 1)
    (hs : ∀ t : I, simplexEquiv L 1 s (Convexity.StdSimplex.homeomorphI.symm t) = arc t)
    (he : f s = 1) {w : H ℚ T 2} {g} (hg : Rep w g) (h : g lower - g upper = 1) :
    w = cross ℚ L L 1 1 (v ⊗ₜ[ℚ] v) := by
  obtain ⟨k,hk,ek⟩ := cross_unit hf s hs he
  have hv : v ≠ 0 := by
    intro e
    rw [e,TensorProduct.zero_tmul,map_zero] at hk
    have hz : Rep (0 : H ℚ T 2) (fun _ => 0) := ⟨0,map_zero _,by intro x; rw [P202.CupProduct.cocycleValue_zero]; rfl⟩
    exact zero_ne_one ((sub_zero (0 : ℚ)).symm.trans ((eval_eq hk hz).symm.trans ek))
  obtain ⟨c,rfl⟩ := spans v hv w
  have hr : Rep (c • cross ℚ L L 1 1 (v ⊗ₜ[ℚ] v)) (fun x => c * k x) := by
    obtain ⟨a,ha,ha'⟩ := hk
    refine ⟨c • a,by rw [map_smul,ha],fun x => ?_⟩
    rw [P202.CupProduct.cocycleValue_smul,LinearMap.smul_apply,ha',smul_eq_mul]
  have ec := (eval_eq hr hg).trans h
  rw [← mul_sub,ek,mul_one] at ec
  rw [ec,one_smul]

abbrev S := TopCat.of BottSpec.S2

def bottom : Simplex S 2 :=
  (simplexEquiv _ 2).symm ⟨fun x => square (triangleParameterU x) (triangleParameterV x),
    ConnectiveK.square_continuous.comp
      (triangleParameterU_continuous.prodMk triangleParameterV_continuous)⟩

def top : Simplex S 2 :=
  (simplexEquiv _ 2).symm ⟨fun x => square (triangleParameterV x) (triangleParameterU x),
    ConnectiveK.square_continuous.comp
      (triangleParameterV_continuous.prodMk triangleParameterU_continuous)⟩

lemma of_integral_evaluation (μ : ChernSpec.ZRing)
    (h : ∃ f, Rep (JointTopology.Characteristic.chern μ BottSpec.line.dual 1) f ∧
      f bottom - f top = 1) {u : Q Loop} (hu : Positive u) :
    CharacterOrientationSpec.Square μ ν u := by
  obtain ⟨F,hF⟩ := square_map
  obtain ⟨v,k,s,rfl,hk,hs,he⟩ := hu
  obtain ⟨f,hf,ef⟩ := h
  refine ⟨F,hF,fun z hz => ?_⟩
  have hz2 : Rep (z 2) (fun t => (f t : ℚ)) := by
    apply hz
    unfold ChernSpec.root
    change Rep ((DirectSum.of (H ℤ S) 2 (JointTopology.Characteristic.chern μ BottSpec.line.dual 1)) 2) f
    rw [DirectSum.of_eq_same]
    exact hf
  have ez : z = DirectSum.of (H ℚ S) 2 (z 2) := by
    ext n
    by_cases h : 2 = n
    · subst n
      rw [DirectSum.of_eq_same]
    rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    have h0 : Rep ((ChernSpec.root μ BottSpec.line.dual) n) (fun _ => 0) := by
      unfold ChernSpec.root
      rw [DirectSum.of_eq_of_ne _ _ _ (by omega)]
      exact ⟨0,map_zero _,by intro x; rw [P202.CupProduct.cocycleValue_zero]; rfl⟩
    apply rep_unique (hz n _ h0)
    exact ⟨0,map_zero _,by intro x; rw [P202.CupProduct.cocycleValue_zero]; simp⟩
  have hb : (TopCat.toSSet.map (TopCat.ofHom F)).app (op ⦋2⦌) lower = bottom := by
    apply (simplexEquiv _ 2).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    simp only [lower,bottom,Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun x => hF _ _
  have ht : (TopCat.toSSet.map (TopCat.ofHom F)).app (op ⦋2⦌) upper = top := by
    apply (simplexEquiv _ 2).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    simp only [upper,top,Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun x => hF _ _
  have eq := normalized hk s hs he (rep_pullback (TopCat.ofHom F) hz2)
    (by simp only [hb,ht,← Int.cast_sub,ef,Int.cast_one])
  let := (ν.ring T).gradedRing
  let := (ν.ring L).gradedRing
  rw [ez]
  unfold box times pb
  dsimp only
  rw [ν.pullback_homogeneous,ν.pullback_homogeneous,ν.pullback_homogeneous,
    DirectSum.of_mul_of,(ν.ring _).product_eq,eq,JointTopology.Products.crossCup]
  rfl

open JointTopology Characteristic ThomSpec ThomClassSpec EulerSpec
open Top03Specs.LocalSingular (vertex postcompose)
attribute [-instance] AddCommGroup.toIntModule

abbrev W := BottSpec.line.dual
abbrev V := W.underlyingReal

lemma rank_one : W.rank = 1 :=
  Bundles.LineEuler.dualRank BottSpec.line (Module.finrank_self ℂ)

lemma rank_two : V.rank = 2 := (TopEuler.realRank W).trans (by rw [rank_one])
lemma rank_pos : 0 < V.rank := rank_two.symm ▸ (show 0 < 2 by decide)

abbrev CoeffMap (O : BOrientationSpec.Orientation V) :=
  O.system ⟶ LocalSystems.constant S (ModuleCat.of ℤ ℤ)

abbrev ThomCycle (O : BOrientationSpec.Orientation V) :=
  cycles ℤ (punctured V) (coeff V O) V.rank

def scalar {O : BOrientationSpec.Orientation V} (φ : CoeffMap O) (a : ThomCycle O)
    (s : Simplex (punctured V).space V.rank) : ℤ :=
  φ.app ⟨V.proj (vertex s 0)⟩
    (collapse.hom.app (O.system.obj ⟨V.proj (vertex s 0)⟩) (a.val.val s))

def zeroValue {O : BOrientationSpec.Orientation V} (φ : CoeffMap O) (a : ThomCycle O)
    (s : Simplex S V.rank) : ℤ := scalar φ a (postcompose (sectionMap V).map s)

/-- Read the top Chern class using the integral Euler class and the actual coefficient system. -/
lemma chern_thom (μ : ChernSpec.ZRing) (O : BOrientationSpec.Orientation V) :
    ∃ φ : CoeffMap O,
      (∀ x b, ComplexFrame W (TopEuler.realRank W) x b →
        ∀ z, LinearSignSpec.Oriented ℤ b 1 z → φ.app ⟨x⟩ (O.fiber x z) = (1 : ℤ)) ∧
      ∀ a : ThomCycle O, Submodule.Quotient.mk a = ThomClass.thomClass V O rank_pos →
        Rep (n := V.rank) (rank_two.symm ▸ chern μ W 1) (zeroValue φ a) := by
  obtain ⟨r,_,ht⟩ := topComplex μ W
  obtain ⟨φ,hφ,he⟩ := ht rank_pos O
  refine ⟨φ,hφ,fun a ha => ?_⟩
  have hl : ∀ x, BundleOrientationSpec.LiftCompatible V x (ThomClass.canonicalLift V x) :=
    fun x => (BundleOrientation.bridge V x).1.choose_spec
  obtain ⟨b,hb,hb'⟩ := (Euler.restriction V O rank_pos).1 _ hl _
    (ThomClass.normalized_thomClass V O rank_pos _ hl)
    (dropCycles ℤ (punctured V) (coeff V O) V.rank a)
    (congrArg (forgetLocal ℤ (punctured V) (coeff V O) V.rank) ha)
  have h := he b hb
  have eq : (fun s => φ.app ⟨vertex s 0⟩ (b.val.val s)) = zeroValue φ a := by
    funext s
    rw [hb']
    rfl
  rw [eq] at h
  convert h using 1
  have aux (n : ℕ) (e : n = 1) (r : V.rank = 2*n) :
      (rank_two.symm ▸ chern μ W 1 : H ℤ S V.rank) = (r.symm ▸ chern μ W n) := by
    subst n
    rfl
  exact aux _ rank_one r

def inTwo {X : TopCat.{0}} {n : ℕ} (h : n = 2)
    (f : Simplex X n → ℤ) (s : Simplex X 2) : ℤ := f (h.symm ▸ s)

lemma rep_two {n : ℕ} (e : n = 2) {f : Simplex S n → ℤ} {w : H ℤ S 2}
    (h : Rep (n := n) (e.symm ▸ w) f) : Rep w (inTwo e f) := by
  subst n
  exact h

def PositiveFrameMap {O : BOrientationSpec.Orientation V} (φ : CoeffMap O) : Prop :=
  ∀ x b, ComplexFrame W (TopEuler.realRank W) x b →
    ∀ z, LinearSignSpec.Oriented ℤ b 1 z → φ.app ⟨x⟩ (O.fiber x z) = (1 : ℤ)

theorem orientation_of_thom
    (test : ∀ (O : BOrientationSpec.Orientation V) (φ : CoeffMap O), PositiveFrameMap φ →
      ∃ a : ThomCycle O, Submodule.Quotient.mk a = ThomClass.thomClass V O rank_pos ∧
        inTwo rank_two (zeroValue φ a) bottom - inTwo rank_two (zeroValue φ a) top = 1) :
    CharacterOrientationSpec.orientation := by
  intro u hu
  let μ : ChernSpec.ZRing := cupRing ℤ
  obtain ⟨O⟩ := BOrientation.assembly V
  obtain ⟨φ,hφ,he⟩ := chern_thom μ O
  obtain ⟨a,ha,h⟩ := test O φ hφ
  exact ⟨μ,of_integral_evaluation μ ⟨_,rep_two rank_two (he a ha),h⟩ hu⟩

abbrev E := (punctured V).space

def scalarMapTotal {O : BOrientationSpec.Orientation V} (φ : CoeffMap O) :
    coeff V O ⟶ LocalSystems.constant E (ModuleCat.of ℤ ℤ) where
  app x := collapse.hom.app (O.system.obj ⟨V.proj x.as⟩) ≫ φ.app ⟨V.proj x.as⟩
  naturality := by
    intro x y p
    let q := (FundamentalGroupoid.map (projection V).hom).map p
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ φ.app _) (collapse.hom.naturality (O.system.map q))).trans
        ((Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) (φ.naturality q)).trans
          (Category.assoc _ _ _).symm)))

lemma scalar_cycle {O : BOrientationSpec.Orientation V} (φ : CoeffMap O) (a : ThomCycle O) :
    ∃ c : Cochain ℤ E 2, delta ℤ E 2 c = 0 ∧
      (∀ s, c (Finsupp.single s 1) = inTwo rank_two (scalar φ a) s) ∧
      ∀ s, LocalSystems.inside (punctured V) s → c (Finsupp.single s 1) = 0 := by
  suffices h : ∃ c : Cochain ℤ E V.rank, delta ℤ E V.rank c = 0 ∧
      (∀ s, c (Finsupp.single s 1) = scalar φ a s) ∧
      ∀ s, LocalSystems.inside (punctured V) s → c (Finsupp.single s 1) = 0 by
    have aux (n : ℕ) (h : n = 2) (f : Simplex E n → ℤ)
        (c : Cochain ℤ E n) (hc : delta ℤ E n c = 0)
        (he : ∀ s, c (Finsupp.single s 1) = f s)
        (hz : ∀ s, LocalSystems.inside (punctured V) s → c (Finsupp.single s 1) = 0) :
        ∃ d : Cochain ℤ E 2, delta ℤ E 2 d = 0 ∧
          (∀ s, d (Finsupp.single s 1) = inTwo h f s) ∧
          ∀ s, LocalSystems.inside (punctured V) s → d (Finsupp.single s 1) = 0 := by
      subst n
      exact ⟨c,hc,he,hz⟩
    obtain ⟨c,hc,he,hz⟩ := h
    exact aux _ rank_two _ c hc he hz
  let b := dropCycles ℤ (punctured V) (coeff V O) V.rank a
  let ψ := scalarMapTotal φ
  refine ⟨imageCochain ψ _ b.val,?_,fun s => image_single ψ _ b.val s,fun s hs => ?_⟩
  · rw [image_delta,LinearMap.mem_ker.mp b.property]
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ E (V.rank+1))).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,image_single]
    exact map_zero _
  · rw [image_single]
    change ψ.app _ (a.val.val s) = 0
    rw [a.val.property s hs]
    exact map_zero _

namespace Ordered
open DiskSpec P202Specs.ShuffleModel

def early : Fin 3 →o Fin 2 := ⟨![0,1,1],by decide⟩
def late : Fin 3 →o Fin 2 := ⟨![0,0,1],by decide⟩
def hv : LatticePath 1 1 := ⟨(early,late),by intro i; fin_cases i <;> rfl⟩
def vh : LatticePath 1 1 := ⟨(late,early),by intro i; fin_cases i <;> rfl⟩

lemma paths (s : LatticePath 1 1) : s = hv ∨ s = vh := by
  have h := s.rank 1
  have h₀ := s.rank 0
  have h₂ := s.rank 2
  norm_num at h h₀ h₂
  by_cases e : (s.horizontal 1).val = 1
  · left
    apply Subtype.ext
    apply Prod.ext
    · apply OrderHom.ext
      funext i
      change s.horizontal i = early i
      fin_cases i <;> apply Fin.ext <;> simp [early,h₀] <;> omega
    · apply OrderHom.ext
      funext i
      change s.vertical i = late i
      fin_cases i <;> apply Fin.ext <;> simp [late,h₀] <;> omega
  · right
    apply Subtype.ext
    apply Prod.ext
    · apply OrderHom.ext
      funext i
      change s.horizontal i = late i
      fin_cases i <;> apply Fin.ext <;> simp [late,h₀] <;> omega
    · apply OrderHom.ext
      funext i
      change s.vertical i = early i
      fin_cases i <;> apply Fin.ext <;> simp [early,h₀] <;> omega

lemma signs : hv.sign = 1 ∧ vh.sign = -1 := by
  have e : hv.permutation = 1 := by ext i; fin_cases i <;> rfl
  have d : vh.permutation = Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  simp [LatticePath.sign,e,d]

lemma early_apply (x : Triangle) :
    Convexity.StdSimplex.homeomorphI (x.map early) = triangleParameterU x := by
  apply Subtype.ext
  change (x.map early).weights 1 = x.weights 1 + x.weights 2
  simp [Convexity.StdSimplex.weights_map,Finsupp.mapDomain_fintype,
    Fin.sum_univ_three,early]

lemma late_apply (x : Triangle) :
    Convexity.StdSimplex.homeomorphI (x.map late) = triangleParameterV x := by
  apply Subtype.ext
  change (x.map late).weights 1 = x.weights 2
  simp [Convexity.StdSimplex.weights_map,Finsupp.mapDomain_fintype,
    Fin.sum_univ_three,late]

lemma push_single {P Q : P202Specs.RelativeSingularChains.Pair.{0}} (f : P ⟶ Q) {n : ℕ}
    (s : Simplex P.space n) : push ℤ f (Finsupp.single s 1) =
      Finsupp.single (postcompose f.map s) 1 :=
  P202.SingularChains.chainMap_single ℤ ℤ f.map n s 1

lemma box_one : boxChain ℤ 1 = Finsupp.single DiskSpec.edge 1 := by
  rw [boxChain,boxChain]
  unfold DiskSpec.cross
  erw [P202.ShuffleModel.component_zero_left,push_single]
  congr 1
  apply (simplexEquiv _ 1).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  apply ContinuousMap.ext
  intro x
  erw [ContinuousMap.comp_apply,P202.ShuffleModel.simplex_formula]
  funext i
  fin_cases i
  change simplexEquiv _ 1 DiskSpec.edge (x.map (zeroLeft 1).vertical) 0 = _
  rw [show ⇑(zeroLeft 1).vertical = id from rfl, Convexity.StdSimplex.map_id]
  rfl

def tri (s : LatticePath 1 1) : Simplex (cube 2).space 2 :=
  postcompose (joinCube 1 1).map (shuffleSimplex s DiskSpec.edge DiskSpec.edge)

lemma tri_apply (s : LatticePath 1 1) (x : Triangle) :
    simplexEquiv _ 2 (tri s) x =
      Fin.append (fun _ : Fin 1 => Convexity.StdSimplex.homeomorphI (x.map s.horizontal))
        (fun _ : Fin 1 => Convexity.StdSimplex.homeomorphI (x.map s.vertical)) := by
  unfold tri
  rw [P202.SingularChains.simplexEquiv_postcomp,ContinuousMap.comp_apply]
  erw [P202.ShuffleModel.simplex_formula]
  simp only [DiskSpec.edge,Equiv.apply_symm_apply]
  rfl

/-- Horizontal then vertical has sign +1 in the reference order of the shuffle. -/
lemma box_two : boxChain ℤ 2 = Finsupp.single (tri hv) 1 - Finsupp.single (tri vh) 1 := by
  classical
  have e : (Finset.univ : Finset (LatticePath 1 1)) = {hv,vh} := by
    ext s
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact paths s
  have h : hv ≠ vh := fun h => (show (1 : Fin 2) ≠ 0 by decide)
    (congrArg (fun s : LatticePath 1 1 => s.horizontal 1) h)
  rw [boxChain,box_one]
  unfold DiskSpec.cross
  erw [P202.ShuffleModel.component_basis,shuffleGenerator,e,Finset.sum_pair h,
    signs.1,signs.2,one_smul,neg_one_smul,← sub_eq_add_neg]
  unfold push
  rw [map_sub]
  exact congrArg₂ (· - ·) (push_single _ _) (push_single _ _)

def chart : C(Cube 2,BottSpec.S2) :=
  ⟨fun x => square (x 0) (x 1),ConnectiveK.square_continuous.comp
    (f := fun x : Cube 2 => (x 0,x 1)) ((continuous_apply 0).prodMk (continuous_apply 1))⟩

lemma chart_tri :
    postcompose (TopCat.ofHom chart) (tri hv) = bottom ∧
    postcompose (TopCat.ofHom chart) (tri vh) = top := by
  constructor <;> apply (simplexEquiv _ 2).injective <;>
    rw [P202.SingularChains.simplexEquiv_postcomp] <;>
    apply ContinuousMap.ext <;> intro x <;>
    simp only [bottom,top,Equiv.apply_symm_apply,ContinuousMap.comp_apply]
  · erw [tri_apply]
    exact congrArg₂ square (early_apply x) (late_apply x)
  · erw [tri_apply]
    exact congrArg₂ square (late_apply x) (early_apply x)

end Ordered

def includeAt (x : BottSpec.S2) : C(V.E x,V.Total) :=
  ⟨fun v => ⟨x,v⟩, FiberBundle.continuous_totalSpaceMk V.F V.E x⟩

lemma raised (x : BottSpec.S2) (n : ℕ) (s : Simplex (TopCat.of (V.E x)) n) :
    postcompose (fiberIn V x).map (BundleOrientationSpec.raiseSimplex V x n s) =
      postcompose (TopCat.ofHom (includeAt x)) s := by
  apply (simplexEquiv _ n).injective
  refine (P202.SingularChains.simplexEquiv_postcomp (fiberIn V x).map n (BundleOrientationSpec.raiseSimplex V x n s)).trans ?_
  refine Eq.trans ?_ (P202.SingularChains.simplexEquiv_postcomp (TopCat.ofHom (includeAt x)) n s).symm
  simp only [BundleOrientationSpec.raiseSimplex,Equiv.trans_apply]
  apply ContinuousMap.ext; intro u; rfl

lemma fibre_value {O : BOrientationSpec.Orientation V} {φ : CoeffMap O}
    (hφ : PositiveFrameMap φ) (a : ThomCycle O)
    (ha : Submodule.Quotient.mk a = ThomClass.thomClass V O rank_pos)
    (x : BottSpec.S2) (b : BOrientationSpec.Frame V x)
    (hb : ComplexFrame W (TopEuler.realRank W) x b)
    (f : DiskSpec.cube V.rank ⟶ P202Specs.SpheresDisks.diskPair V.rank)
    (hf : DiskSpec.Radial V.rank f) :
    let p := f ≫ DiskSpec.intoLocal V.rank ≫ LinearSignSpec.induced b
    let z := DiskSpec.push ℤ p (DiskSpec.boxChain ℤ V.rank)
    φ.app ⟨x⟩ (collapse.hom.app (O.system.obj ⟨x⟩)
      (ThomSum.evalAt V O x V.rank a.val.val z)) = (1 : ℤ) := by
  obtain ⟨z,⟨hz,_⟩,_⟩ := DLinearSign.generators ℤ V.rank (V.E x) b 1
  have hn : ThomSumSpec.Thom V O a := by
    intro e he
    rw [ha]
    exact ThomClass.normalized_thomClass V O rank_pos e he
  have hr := hz f hf
  simp only [LinearSignSpec.orientedChain,Units.val_one,one_smul] at hr
  dsimp only
  rw [ThomSum.eval_thom V O x a hn hr]
  have eq : collapse.hom.app (O.system.obj ⟨x⟩) (BundleOrientationSpec.image V O ℤ x z) =
      O.fiber x z := TopEuler.Pairing.collapseImage V O ⟨x⟩ (O.fiber x z)
  rw [eq]
  exact hφ x b hb z hz

lemma fibre_single {O : BOrientationSpec.Orientation V} (φ : CoeffMap O) (a : ThomCycle O)
    (x : BottSpec.S2) (s : Simplex (TopCat.of (V.E x)) V.rank) :
    φ.app ⟨x⟩ (collapse.hom.app (O.system.obj ⟨x⟩)
      (ThomSum.evalAt V O x V.rank a.val.val (Finsupp.single s 1))) =
    scalar φ a (postcompose (TopCat.ofHom (includeAt x)) s) := by
  rw [ThomSum.evalAt_single,← raised]
  rfl

open DiskSpec (cube Cube boxChain)
open Ordered (hv vh tri)
def boxValue (c : Simplex E 2 → ℤ) (p : C(Cube 2,V.Total)) : ℤ :=
  c (postcompose (TopCat.ofHom p) (tri hv)) - c (postcompose (TopCat.ofHom p) (tri vh))

def zeroSquare : C(Cube 2,V.Total) := (sectionMap V).map.hom.comp Ordered.chart

lemma zero_box {O : BOrientationSpec.Orientation V} (φ : CoeffMap O) (a : ThomCycle O) :
    inTwo rank_two (zeroValue φ a) bottom - inTwo rank_two (zeroValue φ a) top =
      boxValue (inTwo rank_two (scalar φ a)) zeroSquare := by
  have aux {n : ℕ} (e : n = 2) (g : Simplex E n → ℤ) (s : Simplex S 2) :
      inTwo e (fun u => g (postcompose (sectionMap V).map u)) s =
        inTwo e g (postcompose (sectionMap V).map s) := by subst n; rfl
  rw [← Ordered.chart_tri.1,← Ordered.chart_tri.2]
  unfold zeroValue
  rw [aux,aux]
  rfl

def reindexCube {n : ℕ} (h : n = 2) (p : C(Cube n,V.Total)) : C(Cube 2,V.Total) :=
  h ▸ p

lemma box_transport {P : P202Specs.RelativeSingularChains.Pair.{0}}
    {n : ℕ} (e : n = 2) (p : cube n ⟶ P) (j : C(P.space,V.Total))
    (l : Chains ℤ P.space n →+ ℤ) (g : Simplex E n → ℤ)
    (h : ∀ s, l (Finsupp.single s 1) = g (postcompose (TopCat.ofHom j) s)) :
    boxValue (inTwo e g) (reindexCube e (j.comp p.map.hom)) =
      l (DiskSpec.push ℤ p (boxChain ℤ n)) := by
  subst n
  rw [Ordered.box_two]
  have hp : ∀ u v : Chains ℤ (cube 2).space 2, DiskSpec.push ℤ p (u-v) =
      DiskSpec.push ℤ p u - DiskSpec.push ℤ p v := fun u v => map_sub _ _ _
  rw [hp,Ordered.push_single,Ordered.push_single,map_sub,h,h]
  rfl

def radialSquare (x : BottSpec.S2) (b : BOrientationSpec.Frame V x)
    (f : cube V.rank ⟶ P202Specs.SpheresDisks.diskPair V.rank) : C(Cube 2,V.Total) :=
  reindexCube rank_two ((includeAt x).comp
    (f ≫ DiskSpec.intoLocal V.rank ≫ LinearSignSpec.induced b).map.hom)

lemma radial_box {O : BOrientationSpec.Orientation V} {φ : CoeffMap O}
    (hφ : PositiveFrameMap φ) (a : ThomCycle O)
    (ha : Submodule.Quotient.mk a = ThomClass.thomClass V O rank_pos)
    (x : BottSpec.S2) (b : BOrientationSpec.Frame V x)
    (hb : ComplexFrame W (TopEuler.realRank W) x b)
    (f : cube V.rank ⟶ P202Specs.SpheresDisks.diskPair V.rank)
    (hf : DiskSpec.Radial V.rank f) :
    boxValue (inTwo rank_two (scalar φ a)) (radialSquare x b f) = 1 := by
  let l : Chains ℤ (TopCat.of (V.E x)) V.rank →+ ℤ :=
    (φ.app ⟨x⟩).hom.toAddMonoidHom.comp
      ((collapse.hom.app (O.system.obj ⟨x⟩)).hom.toAddMonoidHom.comp
        (ThomSum.evalAt V O x V.rank a.val.val).toAddMonoidHom)
  exact (box_transport rank_two (f ≫ DiskSpec.intoLocal V.rank ≫ LinearSignSpec.induced b)
    (includeAt x) l (scalar φ a) (fibre_single φ a x)).trans (fibre_value hφ a ha x b hb f hf)

open HomologicalComplex P202.PrismHomotopy P202Specs.PrismHomotopy

lemma prism_eq {X : TopCat.{0}} (c : Cochain ℤ E 2) (hc : delta ℤ E 2 c = 0)
    {f g : X ⟶ E} (H : TopCat.Homotopy f g) (z : Chains ℤ X 2)
    (hz : c ((chainPrism ℤ ℤ H).hom 1 2 (boundary ℤ ℤ X 1 z)) = 0) :
    c ((chainMap ℤ ℤ f).f 2 z) = c ((chainMap ℤ ℤ g).f 2 z) := by
  have h := (chainPrism ℤ ℤ H).comm 2
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 2 1 by decide),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 3 2 by decide)] at h
  have hb : c (boundary ℤ ℤ E 2 ((chainPrism ℤ ℤ H).hom 2 3 z)) = 0 :=
    LinearMap.congr_fun hc _
  rw [h]
  change _ = c (((chainPrism ℤ ℤ H).hom 1 2 (boundary ℤ ℤ X 1 z) +
    boundary ℤ ℤ E 2 ((chainPrism ℤ ℤ H).hom 2 3 z)) + (chainMap ℤ ℤ f).f 2 z)
  rw [map_add,map_add,hb,hz,zero_add,zero_add]

lemma on_pair (c : Cochain ℤ E 2)
    (hz : ∀ s, LocalSystems.inside (punctured V) s → c (Finsupp.single s 1) = 0)
    (z : Chains ℤ (TopCat.of (punctured V).subspace) 2) :
    c ((chainMap ℤ ℤ (punctured V).inclusion).f 2 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | single s r =>
    have hs : LocalSystems.inside (punctured V) (postcompose (punctured V).inclusion s) :=
      fun x => (Top03Specs.LocalSingular.realize s x).property
    have he : Finsupp.single s r = r • Finsupp.single s (1 : ℤ) := by simp
    rw [he,map_zsmul,map_zsmul]
    change r • c (((chainMap ℤ ℤ (punctured V).inclusion).f 2).hom _) = _
    rw [P202.SingularChains.chainMap_single,hz _ hs,smul_zero]

open private box_support lateral_support from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

lemma relative_box (c : Cochain ℤ E 2) (hc : delta ℤ E 2 c = 0)
    (hz : ∀ s, LocalSystems.inside (punctured V) s → c (Finsupp.single s 1) = 0)
    {f g : cube 2 ⟶ punctured V} (h : PairHomotopy f g) :
    boxValue (fun s => c (Finsupp.single s 1)) f.map.hom =
      boxValue (fun s => c (Finsupp.single s 1)) g.map.hom := by
  have he (p : cube 2 ⟶ punctured V) :
      boxValue (fun s => c (Finsupp.single s 1)) p.map.hom =
        c ((chainMap ℤ ℤ p.map).f 2 (boxChain ℤ 2)) := by
    rw [Ordered.box_two,map_sub,map_sub]
    exact congrArg₂ (· - ·) (congrArg c (Ordered.push_single p (tri hv)).symm)
      (congrArg c (Ordered.push_single p (tri vh)).symm)
  rw [he,he]
  apply prism_eq c hc h.homotopy
  obtain ⟨w,hw⟩ := box_support ℤ 1 (lateral_support ℤ 1)
  change (chainMap ℤ ℤ (cube 2).inclusion).f 1 w =
    boundary ℤ ℤ (cube 2).space 1 (boxChain ℤ 2) at hw
  rw [← hw,← ModuleCat.comp_apply,chainPrism_subspace,ModuleCat.comp_apply]
  exact on_pair c hz _

lemma absolute_box (c : Cochain ℤ E 2) (hc : delta ℤ E 2 c = 0)
    {f g : S ⟶ E} (h : TopCat.Homotopy f g) :
    boxValue (fun s => c (Finsupp.single s 1)) (f.hom.comp Ordered.chart) =
    boxValue (fun s => c (Finsupp.single s 1)) (g.hom.comp Ordered.chart) := by
  let z : Chains ℤ S 2 := Finsupp.single bottom 1 - Finsupp.single top 1
  have hz : boundary ℤ ℤ S 1 z = 0 := by
    obtain ⟨F,hF⟩ := square_map
    have hb : postcompose (TopCat.ofHom F) lower = bottom := by
      apply (simplexEquiv _ 2).injective
      rw [P202.SingularChains.simplexEquiv_postcomp]
      simp only [lower,bottom,Equiv.apply_symm_apply]
      exact ContinuousMap.ext fun x => hF _ _
    have ht : postcompose (TopCat.ofHom F) upper = top := by
      apply (simplexEquiv _ 2).injective
      rw [P202.SingularChains.simplexEquiv_postcomp]
      simp only [upper,top,Equiv.apply_symm_apply]
      exact ContinuousMap.ext fun x => hF _ _
    have eq : boundary ℤ ℤ T 1 (Finsupp.single lower 1) =
        boundary ℤ ℤ T 1 (Finsupp.single upper 1) := by
      rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]
      simp [Fin.sum_univ_three,paired_faces.1,paired_faces.2.1,paired_faces.2.2]
      abel
    let p := chainMap ℤ ℤ (TopCat.ofHom F)
    have ec (s : Simplex T 2) : boundary ℤ ℤ S 1 (Finsupp.single (postcompose (TopCat.ofHom F) s) 1) =
        p.f 1 (boundary ℤ ℤ T 1 (Finsupp.single s 1)) := by
      have hp := ConcreteCategory.congr_hom (p.comm 2 1) (Finsupp.single s 1)
      change boundary ℤ ℤ S 1 (((chainMap ℤ ℤ (TopCat.ofHom F)).f 2).hom _) = _ at hp
      rw [P202.SingularChains.chainMap_single] at hp
      exact hp
    unfold z
    rw [map_sub,← hb,← ht,ec,ec,eq,sub_self]
  have e (p : S ⟶ E) : boxValue (fun s => c (Finsupp.single s 1)) (p.hom.comp Ordered.chart) =
      c ((chainMap ℤ ℤ p).f 2 z) := by
    unfold z
    rw [map_sub,map_sub,← Ordered.chart_tri.1,← Ordered.chart_tri.2]
    exact congrArg₂ (· - ·) (congrArg c (P202.SingularChains.chainMap_single ℤ ℤ p 2 (postcompose (TopCat.ofHom Ordered.chart) (tri hv)) 1).symm)
      (congrArg c (P202.SingularChains.chainMap_single ℤ ℤ p 2 (postcompose (TopCat.ofHom Ordered.chart) (tri vh)) 1).symm)
  rw [e,e]
  exact prism_eq c hc h z (by rw [hz,map_zero,map_zero])

namespace Section
open BottSpec Bundle Topology Filter
open PlaneBundle (chart)

def origin : S2 := ↑(0 : ℂ)
def center (i : Bool) : S2 := if i then ∞ else origin

lemma chart_mem (i : Bool) (p : S2) (h : p ∈ domain i) :
    p ∈ (chart line (center i)).baseSet := by cases i <;> exact h

lemma dual_mem (i : Bool) (p : S2) (h : p ∈ domain i) :
    p ∈ (chart W (center i)).baseSet := ⟨chart_mem i p h,Set.mem_univ _⟩

def coord (i : Bool) (p : S2) (h : p ∈ domain i) :=
  (chart W (center i)).continuousLinearEquivAt ℂ p (dual_mem i p h)

def prim (i : Bool) (p : S2) (h : p ∈ domain i) : line.E p ≃L[ℂ] ℂ :=
  (chart line (center i)).continuousLinearEquivAt ℂ p (chart_mem i p h)

lemma dual_eval (i : Bool) (p : S2) (h : p ∈ domain i) (l : W.E p) (v : ℂ) :
    (show ℂ →L[ℂ] ℂ from coord i p h l) v =
      (show line.E p →L[ℂ] ℂ from l) ((prim i p h).symm v) := by
  let a := chart line (center i)
  let b := chart (VBundle.scalar ℂ S2) (center i)
  let m : line.E p →L[ℂ] ℂ := l
  change b.continuousLinearMapAt ℂ p (m (a.symmL ℂ p v)) = m ((prim i p h).symm v)
  erw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ b (show p ∈ b.baseSet from Set.mem_univ _)]
  have e : (prim i p h).symm v = a.symmL ℂ p v :=
    congrFun (a.symm_continuousLinearEquivAt_eq (R := ℂ) (chart_mem i p h)) v
  exact congrArg m e.symm

lemma finite_mem (z : ℂ) : (↑z : S2) ∈ domain false := OnePoint.coe_ne_infty z

/-- A functional transforms by precomposition with the inverse primal coordinate map. -/
lemma overlap_coord (z : ℂ) (h : (↑z : S2) ∈ domain true) (l : W.E (↑z)) :
    coord false _ (finite_mem z) l = z • coord true _ h l := by
  apply ContinuousLinearMap.ext
  intro v
  let m : line.E (↑z) →L[ℂ] ℂ := l
  have e : (prim false _ (finite_mem z)).symm v = z • (prim true _ h).symm v := by
    apply (prim true _ h).injective
    rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]
    have h0 := (prim false _ (finite_mem z)).apply_symm_apply v
    change (1 : ℂ) * (show ℂ from (prim false _ (finite_mem z)).symm v) = v at h0
    rw [one_mul] at h0
    exact congrArg (fun w : ℂ => z * w) h0
  exact (dual_eval false _ (finite_mem z) l v).trans ((congrArg m e).trans
    ((map_smul m z _).trans (congrArg (fun w : ℂ => z • w) (dual_eval true _ h l v).symm)))

def sheet (z : ℂ) (v : W.F) : V.Total := ⟨↑z,(coord false _ (finite_mem z)).symm v⟩

lemma continuous_sheet : Continuous (fun q : ℂ × W.F => sheet q.1 q.2) := by
  let e := chart W origin
  let g := fun q : ℂ × W.F => sheet q.1 q.2
  have he (q) : (e (g q)).2 = q.2 :=
    (coord false _ (finite_mem q.1)).apply_symm_apply _
  rw [continuous_iff_continuousAt]
  intro q
  have hy : g q ∈ e.source := e.mem_source.mpr (dual_mem false _ (finite_mem q.1))
  apply (e.tendsto_nhds_iff (f := g) (l := 𝓝 q) hy).mpr
  constructor
  · exact (OnePoint.continuous_coe.comp continuous_fst).continuousAt
  · simp_rw [he]
    exact continuous_snd.continuousAt

def sec (v : W.F) (p : S2) : W.E p := by
  cases p using OnePoint.rec with
  | infty => exact (coord true ∞ (OnePoint.infty_ne_coe _)).symm v
  | coe z => exact (coord false _ (finite_mem z)).symm (z • v)

lemma sec_true (v : W.F) (p : S2) (h : p ∈ domain true) :
    coord true p h (sec v p) = v := by
  cases p using OnePoint.rec with
  | infty => exact ContinuousLinearEquiv.apply_symm_apply _ _
  | coe z =>
    apply smul_right_injective W.F (show z ≠ 0 from fun e => h (congrArg OnePoint.some e))
    dsimp only
    rw [← overlap_coord]
    exact ContinuousLinearEquiv.apply_symm_apply _ _

lemma sec_cont : Continuous (fun q : S2 × W.F => (⟨q.1,sec q.2 q.1⟩ : V.Total)) := by
  let g := fun q : S2 × W.F => (⟨q.1,sec q.2 q.1⟩ : V.Total)
  rw [continuous_iff_continuousAt]
  rintro ⟨p,v⟩
  cases p using OnePoint.rec with
  | infty =>
    let e := chart W ∞
    have hy : g (∞,v) ∈ e.source := e.mem_source.mpr (dual_mem true ∞ (OnePoint.infty_ne_coe _))
    apply (e.tendsto_nhds_iff (f := g) (l := 𝓝 (∞,v)) hy).mpr
    refine ⟨continuousAt_fst,?_⟩
    have hh : ∀ᶠ q : S2 × W.F in 𝓝 (∞,v), q.1 ∈ domain true :=
      continuousAt_fst ((lineCore.isOpen_baseSet true).mem_nhds (OnePoint.infty_ne_coe _))
    exact continuousAt_snd.congr (hh.mono fun q h => (sec_true q.2 q.1 h).symm)
  | coe z =>
    have hh : ∀ᶠ q : S2 × W.F in 𝓝 (↑z,v), q.1 ∈ domain false :=
      continuousAt_fst ((lineCore.isOpen_baseSet false).mem_nhds (finite_mem z))
    have ha : ContinuousAt affine (↑z) := OnePoint.continuousAt_coe.mpr continuousAt_id
    have hb : ContinuousAt (fun q : S2 × W.F => affine q.1) (↑z,v) :=
      ContinuousAt.comp (g := affine) (f := (Prod.fst : S2 × W.F → S2)) (x := ((↑z : S2),v)) ha continuousAt_fst
    apply (continuous_sheet.continuousAt.comp (hb.prodMk (hb.smul continuousAt_snd))).congr
    filter_upwards [hh] with q h
    obtain ⟨p,w⟩ := q
    cases p using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe => rfl

def sectionMap' (v : W.F) : C(S2,V.Total) :=
  ⟨fun p => ⟨p,sec v p⟩,sec_cont.comp (f := fun p : S2 => (p,v))
    (continuous_id.prodMk continuous_const)⟩

def sectionHomotopy (v : W.F) : TopCat.Homotopy (sectionMap V).map
    (TopCat.ofHom (sectionMap' v)) where
  toFun q := ⟨q.2,sec ((q.1.val : ℂ) • v) q.2⟩
  continuous_toFun := sec_cont.comp (f := fun q : I × S2 => (q.2,(q.1.val : ℂ) • v))
    (continuous_snd.prodMk ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst)).smul continuous_const))
  map_zero_left p := by
    change (⟨p,sec (((0 : I).val : ℂ) • v) p⟩ : V.Total) = ⟨p,0⟩
    cases p using OnePoint.rec with
    | infty => simp [sec]; rfl
    | coe z => simp [sec]; rfl
  map_one_left p := by
    change (⟨p,sec (((1 : I).val : ℂ) • v) p⟩ : V.Total) = ⟨p,sec v p⟩
    simp

lemma away (v : W.F) (hv : v ≠ 0) (p : S2) (hp : p ≠ origin) :
    sectionMap' v p ∈ (punctured V).subspace := by
  change sec v p ≠ 0
  intro h
  have he := sec_true v p hp
  rw [h,map_zero] at he
  exact hv he.symm

lemma sheet_away (z : ℂ) (v : W.F) (hv : v ≠ 0) : sheet z v ∈ (punctured V).subspace :=
  fun h => hv ((coord false _ (finite_mem z)).symm.injective (h.trans (map_zero _).symm))

end Section

lemma deform_box (c : Cochain ℤ E 2) (hc : delta ℤ E 2 c = 0)
    (hz : ∀ s, LocalSystems.inside (punctured V) s → c (Finsupp.single s 1) = 0)
    (p q : C(Cube 2,V.Total)) (H : C(I × Cube 2,V.Total))
    (h0 : ∀ x, H (0,x) = p x) (h1 : ∀ x, H (1,x) = q x)
    (hs : ∀ t x, x ∈ (cube 2).subspace → H (t,x) ∈ (punctured V).subspace) :
    boxValue (fun s => c (Finsupp.single s 1)) p =
      boxValue (fun s => c (Finsupp.single s 1)) q := by
  let f : cube 2 ⟶ punctured V := ⟨TopCat.ofHom p,fun x h => h0 x ▸ hs 0 x h⟩
  let g : cube 2 ⟶ punctured V := ⟨TopCat.ofHom q,fun x h => h1 x ▸ hs 1 x h⟩
  exact relative_box c hc hz (f := f) (g := g) ⟨⟨H,h0,h1⟩,fun t x => hs t x x.property⟩

namespace Geometry
open Section BottSpec
open Assembly (timeOf)
open private rad chartC chartR from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectiveK

lemma time_cont : Continuous timeOf := by
  have h := (orderIsoIooNegOneOne ℝ).continuous
  exact ((continuous_subtype_val.comp h).add continuous_const |>.div_const (2 : ℝ)).subtype_mk _

lemma chart_time (r : ℝ) : rad (timeOf r) = chartR r := by
  unfold rad timeOf chartR
  dsimp
  ring

lemma square_time (z : ℂ) : square (timeOf z.re) (timeOf z.im) = (↑z : S2) :=
  (ConnectiveK.square_finite _ _ _).mpr (Prod.ext (chart_time _) (chart_time _))

def blend (t x y : I) : I :=
  ⟨(1 - t.val)*x.val + t.val*y.val,add_nonneg
    (mul_nonneg (sub_nonneg.mpr t.property.2) x.property.1)
    (mul_nonneg t.property.1 y.property.1),by
      nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr x.property.2),
        mul_nonneg t.property.1 (sub_nonneg.mpr y.property.2)]⟩

lemma blend_cont : Continuous (fun q : I × I × I => blend q.1 q.2.1 q.2.2) := by
  unfold blend
  fun_prop

/-- A boundary coordinate stays strictly on its original side of the midpoint. -/
lemma not_mid (t x : I) (r : ℝ) (hr : 0 < r) (hx : x = 0 ∨ x = 1) :
    rad (blend t x (timeOf (r * rad x))) ≠ 0 := by
  have e (a : ℝ) : rad (blend t x (timeOf a)) = (1-t.val)*rad x + t.val*chartR a := by
    rw [← chart_time]
    unfold rad blend
    dsimp
    ring
  rw [e]
  have hm : StrictMono chartR := fun _ _ h => (orderIsoIooNegOneOne ℝ).strictMono h
  have h0 : chartR 0 = 0 := by
    have he (x : ℝ) : chartR x = x / (1 + |x|) := by unfold chartR orderIsoIooNegOneOne; rfl
    simp [he]
  rcases hx with rfl|rfl
  · have h : chartR (r * rad 0) < 0 := by
      rw [← h0]
      apply hm
      simp [rad,hr]
    have a : rad 0 = -1 := by simp [rad]
    rw [a] at h ⊢
    rcases t.property.1.eq_or_lt with ht|ht
    · simp [← ht]
    · linarith [mul_neg_of_pos_of_neg ht h,t.property.2]
  · have h : 0 < chartR (r * rad 1) := by
      rw [← h0]
      apply hm
      simp [rad,hr]
    have a : rad 1 = 1 := by norm_num [rad]
    rw [a] at h ⊢
    rcases t.property.1.eq_or_lt with ht|ht
    · simp [← ht]
    · linarith [mul_pos ht h,t.property.2]

def xy (z : ℂ) : Fin 2 → ℝ := ![z.re,z.im]

def PositiveRadial (d : C(Cube 2,ℂ)) : Prop :=
  ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ i, xy (d x) i = r * rad (x i)

def shrink (d : C(Cube 2,ℂ)) : C(I × Cube 2,S2) :=
  ⟨fun p => square (blend p.1 (p.2 0) (timeOf (d p.2).re))
      (blend p.1 (p.2 1) (timeOf (d p.2).im)),
    ConnectiveK.square_continuous.comp
      (f := fun p : I × Cube 2 =>
        (blend p.1 (p.2 0) (timeOf (d p.2).re),blend p.1 (p.2 1) (timeOf (d p.2).im)))
      ((blend_cont.comp (f := fun p : I × Cube 2 => (p.1,p.2 0,timeOf (d p.2).re))
        (continuous_fst.prodMk (((continuous_apply 0).comp continuous_snd).prodMk
          (time_cont.comp (Complex.continuous_re.comp (d.continuous.comp continuous_snd)))))).prodMk
       (blend_cont.comp (f := fun p : I × Cube 2 => (p.1,p.2 1,timeOf (d p.2).im))
        (continuous_fst.prodMk (((continuous_apply 1).comp continuous_snd).prodMk
          (time_cont.comp (Complex.continuous_im.comp (d.continuous.comp continuous_snd)))))))⟩

lemma shrink_away {d : C(Cube 2,ℂ)} (hd : PositiveRadial d) (t : I)
    (x : Cube 2) (hx : x ∈ (cube 2).subspace) : shrink d (t,x) ≠ origin := by
  intro h
  obtain ⟨i,hi⟩ := hx
  obtain ⟨r,hr,he⟩ := hd x
  have e := (ConnectiveK.square_finite _ _ 0).mp h
  have h0 : chartC 0 = (0,0) := by
    have he (x : ℝ) : chartR x = x / (1 + |x|) := by unfold chartR orderIsoIooNegOneOne; rfl
    simp [chartC,he]
  rw [h0] at e
  apply not_mid t (x i) r hr hi
  rw [← he]
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

lemma shrink_zero (d : C(Cube 2,ℂ)) (x : Cube 2) : shrink d (0,x) = Ordered.chart x := by
  have e (u v : I) : blend 0 u v = u := Subtype.ext (by simp [blend])
  simp only [shrink,Ordered.chart,ContinuousMap.coe_mk,e]

lemma shrink_one (d : C(Cube 2,ℂ)) (x : Cube 2) : shrink d (1,x) = ↑(d x) := by
  have e (u v : I) : blend 1 u v = v := Subtype.ext (by simp [blend])
  simp only [shrink,ContinuousMap.coe_mk,e,square_time]

def slide (d : C(Cube 2,ℂ)) (v : W.F) : C(I × Cube 2,V.Total) :=
  ⟨fun p => sheet ((1 - (p.1.val : ℂ)) * d p.2) (d p.2 • v),
    continuous_sheet.comp
      (f := fun p : I × Cube 2 => ((1 - (p.1.val : ℂ)) * d p.2,d p.2 • v))
      (((continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst))).mul (d.continuous.comp continuous_snd)).prodMk
         ((d.continuous.comp continuous_snd).smul continuous_const))⟩

/-- Move the zero section to the dual section, shrink into the affine chart, then slide into the fibre. -/
lemma comparison (c : Cochain ℤ E 2) (hc : delta ℤ E 2 c = 0)
    (hz : ∀ s, LocalSystems.inside (punctured V) s → c (Finsupp.single s 1) = 0)
    (d : C(Cube 2,ℂ)) (hd : PositiveRadial d) (v : W.F) (hv : v ≠ 0)
    (p : C(Cube 2,V.Total)) (hp : ∀ x, p x = sheet 0 (d x • v)) :
    boxValue (fun s => c (Finsupp.single s 1)) zeroSquare =
      boxValue (fun s => c (Finsupp.single s 1)) p := by
  let q : C(Cube 2,V.Total) := (sectionMap' v).comp
    (⟨fun x => ↑(d x),OnePoint.continuous_coe.comp d.continuous⟩ : C(Cube 2,S2))
  refine (absolute_box c hc (sectionHomotopy v)).trans (Eq.trans
    (deform_box c hc hz _ q ((sectionMap' v).comp (shrink d)) ?_ ?_ ?_)
    (deform_box c hc hz q p (slide d v) ?_ ?_ ?_))
  · exact fun x => congrArg (sectionMap' v) (shrink_zero d x)
  · exact fun x => congrArg (sectionMap' v) (shrink_one d x)
  · exact fun t x hx => away v hv _ (shrink_away hd t x hx)
  · intro x
    change sheet ((1 - ((0 : I).val : ℂ)) * d x) (d x • v) = sheet (d x) (d x • v)
    simp
  · intro x
    rw [hp]
    simp [slide]
  · intro t x hx
    have hn : d x ≠ 0 := by
      intro he
      apply shrink_away hd 1 x hx
      rw [shrink_one,he]
      rfl
    exact sheet_away _ _ (smul_ne_zero hn hv)

def complexCoord {n : ℕ} (e : n = 2) (y : DiskSpec.E n) : ℂ :=
  (y ⟨0,by omega⟩ : ℂ) + Complex.I * y ⟨1,by omega⟩

lemma radial_model {n : ℕ} (e : n = 2)
    (f : cube n ⟶ P202Specs.SpheresDisks.diskPair n) (hf : DiskSpec.Radial n f)
    (v : W.F) (p : C(Cube n,V.Total))
    (hp : ∀ x, p x = sheet 0 (complexCoord e (f.map x).val • v)) :
    ∃ d : C(Cube 2,ℂ), PositiveRadial d ∧ ∀ x, reindexCube e p x = sheet 0 (d x • v) := by
  subst n
  have h : Continuous (fun x : Cube 2 => complexCoord rfl (f.map x).val) := by
    have h0 : Continuous (fun x : Cube 2 => (f.map x).val) :=
      continuous_subtype_val.comp f.map.hom.continuous
    unfold complexCoord
    fun_prop
  refine ⟨⟨_,h⟩,fun x => ?_,hp⟩
  obtain ⟨r,hr,he⟩ := hf.2 x
  refine ⟨r,hr,fun i => ?_⟩
  fin_cases i
  · simpa [xy,complexCoord,rad] using he 0
  · simpa [xy,complexCoord,rad] using he 1

lemma frame_sheet (b : BOrientationSpec.Frame V origin)
    (hb : ComplexFrame W (TopEuler.realRank W) origin b) :
    ∃ v : W.F, v ≠ 0 ∧ ∀ y, includeAt origin (b y) =
      sheet 0 (complexCoord rank_two y • v) := by
  obtain ⟨a,ha⟩ := hb
  have hr := rank_one
  let j : Fin W.rank := ⟨0,by omega⟩
  let e := coord false _ (finite_mem 0)
  refine ⟨e (a j),fun h => a.ne_zero j (e.injective (h.trans (map_zero _).symm)),fun y => ?_⟩
  have he : b y = complexCoord rank_two y • a j := by
    rw [ha,Finset.sum_eq_single j]
    · rfl
    · intro i _ hi
      exact (hi (Fin.ext (by dsimp [j]; omega))).elim
    · simp
  have eq : e.symm (complexCoord rank_two y • e (a j)) = b y := by
    rw [map_smul,ContinuousLinearEquiv.symm_apply_apply,he]
  exact congrArg (includeAt origin) eq.symm

lemma model_exists :
    ∃ (b : BOrientationSpec.Frame V origin)
      (f : cube V.rank ⟶ P202Specs.SpheresDisks.diskPair V.rank)
      (v : W.F) (d : C(Cube 2,ℂ)),
      ComplexFrame W (TopEuler.realRank W) origin b ∧ DiskSpec.Radial V.rank f ∧
      v ≠ 0 ∧ PositiveRadial d ∧ ∀ x, radialSquare origin b f x = sheet 0 (d x • v) := by
  let b := TopEuler.orderedFrame W (TopEuler.realRank W) origin origin
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hb : ComplexFrame W (TopEuler.realRank W) origin b :=
    TopEuler.orderedPositive W (TopEuler.realRank W) origin origin _
  obtain ⟨v,hv,he⟩ := frame_sheet b hb
  obtain ⟨f,hf⟩ := DiskProduct.radial V.rank
  obtain ⟨d,hd,eq⟩ := radial_model rank_two f hf v
    ((includeAt origin).comp (f ≫ DiskSpec.intoLocal V.rank ≫ LinearSignSpec.induced b).map.hom)
    (fun x => he _)
  exact ⟨b,f,v,d,hb,hf,hv,hd,eq⟩

end Geometry

/-- The positive dual Hopf root pulls back to the ordered exterior square of the loop class. -/
theorem orientation : CharacterOrientationSpec.orientation := by
  apply orientation_of_thom
  intro O φ hφ
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (ThomClass.thomClass V O rank_pos)
  refine ⟨a,ha,?_⟩
  obtain ⟨c,hc,he,hz⟩ := scalar_cycle φ a
  obtain ⟨b,f,v,d,hb,hf,hv,hd,hp⟩ := Geometry.model_exists
  have h := Geometry.comparison c hc hz d hd v hv _ hp
  rw [show (fun s => c (Finsupp.single s 1)) = inTwo rank_two (scalar φ a) from funext he] at h
  exact (zero_box φ a).trans (h.trans (radial_box hφ a ha _ b hb f hf))

end IndexGeometry.TOP05.CharacterOrientation
