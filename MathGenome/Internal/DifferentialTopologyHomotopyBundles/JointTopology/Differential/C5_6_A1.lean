import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_6_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSphereOne

noncomputable section
namespace JointTopology.Differential.C5_6_A1
open JointTopology.Homotopy C1_1.Spec HDiskClass.Spec Spec
open P202Specs.Topology CategoryTheory Submodule
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def Null {X : Type} [TopologicalSpace X] (g : C(X,X)) : Prop :=
  ∃ p, Nonempty (ContinuousMap.Homotopy g (ContinuousMap.const X p))

private theorem transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (g : C(X,X)) (c : (H n).obj (TopCat.of X)) (hc : c ≠ 0)
    (hz : (H n).map (TopCat.ofHom g) c = 0) (a : Y ≃ₜ X) (b : X ≃ₜ Y)
    (h : ∀ u : (H n).obj (TopCat.of Y), u ≠ 0 →
      (H n).map (TopCat.ofHom ((⟨b,b.continuous⟩ : C(X,Y)).comp (g.comp (⟨a,a.continuous⟩ : C(Y,X))))) u = 0 →
      Null ((⟨b,b.continuous⟩ : C(X,Y)).comp (g.comp (⟨a,a.continuous⟩ : C(Y,X))))) : Null g := by
  let u := (H n).map (TopCat.ofHom (⟨a.symm,a.symm.continuous⟩ : C(X,Y))) c
  have hu : (H n).map (TopCat.ofHom (⟨a,a.continuous⟩ : C(Y,X))) u = c := by
    have eq : TopCat.ofHom (⟨a.symm,a.symm.continuous⟩ : C(X,Y)) ≫ TopCat.ofHom (⟨a,a.continuous⟩ : C(Y,X)) =
        𝟙 (TopCat.of X) := by ext x; exact a.apply_symm_apply x
    unfold u
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, eq, (H n).map_id]
    rfl
  have hn : u ≠ 0 := fun e => hc (hu.symm.trans (by rw [e, map_zero]))
  have he : (H n).map (TopCat.ofHom (⟨a,a.continuous⟩ : C(Y,X)) ≫ TopCat.ofHom g ≫
      TopCat.ofHom (⟨b,b.continuous⟩ : C(X,Y))) u = 0 := by
    rw [Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply,
      hu, hz, map_zero]
  obtain ⟨p, ⟨K⟩⟩ := h u hn he
  refine ⟨b.symm p, ⟨{
    toFun := fun z => b.symm (K (z.1, a.symm z.2))
    continuous_toFun := b.symm.continuous.comp (K.continuous.comp
      (continuous_fst.prodMk (a.symm.continuous.comp continuous_snd)))
    map_zero_left := fun x => by
      rw [K.apply_zero]
      change b.symm (b (g (a (a.symm x)))) = _
      rw [a.apply_symm_apply, b.symm_apply_apply]
    map_one_left := fun x => congrArg b.symm (K.apply_one (a.symm x))
  }⟩⟩

private theorem higher (n : ℕ) (p : Sphere (n+2))
    (g : C(Sphere (n+2), Sphere (n+2))) (hp : g p = p)
    (c : (H (n+2)).obj (TopCat.of (Sphere (n+2)))) (hc : c ≠ 0)
    (hz : (H (n+2)).map (TopCat.ofHom g) c = 0) : Null g := by
  obtain ⟨⟨q,hq⟩,h⟩ := C2_6.degree n p
  obtain ⟨e,d,_,formula⟩ := h q hq
  let f : PointedMap _ _ p p := ⟨g,hp⟩
  let k : PointedMap _ _ p p := ⟨ContinuousMap.const _ p,rfl⟩
  have he : e c ≠ 0 := fun h => hc (e.injective (h.trans (map_zero e).symm))
  have gen : e c • e.symm 1 = c := by
    apply e.injective
    rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one]
  have z : e c • d (Additive.ofMul (cubeClass (cubeMap f q))) = 0 := by
    rw [formula, ← map_zsmul, ← map_zsmul, gen]
    exact (congrArg e hz).trans (map_zero e)
  rw [smul_eq_mul] at z
  have zero := d.injective ((mul_eq_zero.mp z).resolve_left he |>.trans (map_zero d).symm)
  have one : cubeClass (cubeMap f q) = 1 := congrArg Additive.toMul zero
  obtain ⟨F,hF,_,_,iff⟩ := HCubeSphere.descent (n+1) p q.val hq.1 hq.2.1 hq.2.2 _ p
  have eq : cubeClass (F f) = cubeClass (F k) := by
    rw [show F f = cubeMap f q from Subtype.ext (hF f),
        show F k = GenLoop.const from Subtype.ext (hF k), one]
    exact (C1_1.operations.1 (n+1) _ p).2.1.symm
  obtain ⟨K⟩ := (iff f k).1.mp eq
  exact ⟨p, ⟨K.toHomotopy⟩⟩

set_option synthInstance.maxHeartbeats 100000 in
private theorem cone {d : ℕ} (p : Sphere d) (g : C(Sphere d, Sphere d))
    (K : ContinuousMap.Homotopy g (ContinuousMap.const _ p)) :
    ∃ F : C(Ball d, Sphere d), ∀ z, F (inclusion z) = g z := by
  let Q : C(I × Sphere d, Ball d) := ⟨fun z => ⟨(z.1 : ℝ) • z.2.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere z.2,
      mul_one, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
    exact z.1.property.2⟩, by fun_prop⟩
  have rad (t : I) (x : Sphere d) : ‖(Q (t,x)).val‖ = (t : ℝ) := by
    change ‖(t : ℝ) • x.val‖ = _
    rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
  have hQ : Topology.IsQuotientMap Q := by
    refine .of_surjective_continuous ?_ Q.continuous
    intro x
    by_cases hx : x.val = 0
    · exact ⟨(0,p), Subtype.ext (by change (0 : ℝ) • p.val = x.val; rw [zero_smul, hx])⟩
    let t : I := ⟨‖x.val‖, norm_nonneg _, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩
    let y : Sphere d := ⟨(‖x.val‖⁻¹ : ℝ) • x.val, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm hx⟩
    exact ⟨(t,y), Subtype.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x.val)⟩
  let A : C(I × Sphere d, Sphere d) := ⟨K.symm, K.symm.continuous⟩
  have hA : Function.FactorsThrough A Q := by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    have e : s = t := Subtype.ext (by rw [← rad s x, ← rad t y, h])
    subst t
    by_cases hs : (s : ℝ) = 0
    · have e : s = 0 := Subtype.ext hs
      subst s
      exact (K.symm.apply_zero x).trans (K.symm.apply_zero y).symm
    have eq : x = y := Subtype.ext (smul_right_injective _ hs (congrArg Subtype.val h))
    rw [eq]
  refine ⟨hQ.lift A hA, fun z => ?_⟩
  have eq : inclusion z = Q (1,z) := Subtype.ext (by change z.val = (1 : ℝ) • z.val; simp)
  rw [eq]
  exact (ContinuousMap.congr_fun (hQ.lift_comp A hA) (1,z)).trans (K.symm.apply_one z)

theorem extension : Spec.extensionType := by
  intro d hd g c hc hz
  suffices Null g by
    obtain ⟨p, ⟨K⟩⟩ := this
    exact cone p g K
  match d with
  | 0 => omega
  | 1 =>
    let L := Complex.orthonormalBasisOneI.repr
    let e : Circle ≃ₜ Sphere 1 := L.toHomeomorph.subtype fun z => by
      change z ∈ Metric.sphere 0 1 ↔ L z ∈ Metric.sphere 0 1
      simp
    apply transport 1 g c hc hz e e.symm
    intro u hu he
    obtain ⟨K,_⟩ := (DSphereOne.extension _ u hu he).2.1 1
    exact ⟨_, ⟨K⟩⟩
  | n+2 =>
    obtain ⟨p,_⟩ := C1_1.spheres.{0} (n+1)
    let R := (ℝ ∙ ((g p).val - p.val))ᗮ.reflection
    let e : Sphere (n+2) ≃ₜ Sphere (n+2) :=
      R.toHomeomorph.subtype fun z => by
        change z ∈ Metric.sphere 0 1 ↔ R z ∈ Metric.sphere 0 1
        simp
    have hp : e (g p) = p := Subtype.ext (reflection_sub
      ((norm_eq_of_mem_sphere (g p)).trans (norm_eq_of_mem_sphere p).symm))
    apply transport (n+2) g c hc hz (Homeomorph.refl _) e
    exact higher n p _ hp

/-- Specialization to the generator condition of Orientation.top and the
equation of OrientationSpec.Degree over the integers, unfolded. -/
theorem extensionOfDegreeZero (d : ℕ) (hd : 1 ≤ d) (g : C(Sphere d, Sphere d))
    (x y : (H d).obj (TopCat.of (Sphere d)))
    (hx : Function.Bijective (fun r : ℤ => r • x))
    (hz : (H d).map (TopCat.ofHom g) x = (0 : ℤ) • y) :
    ∃ F : C(Ball d, Sphere d), ∀ z, F (inclusion z) = g z := by
  apply extension d hd g x
  · intro e
    exact one_ne_zero (hx.1 (show (1 : ℤ) • x = (0 : ℤ) • x by simp [e]))
  · exact hz.trans (zero_smul ℤ y)

end JointTopology.Differential.C5_6_A1
