import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEulerComplexTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4

noncomputable section
open CategoryTheory P202Specs.CupProduct Bundle
namespace JointTopology.Characteristic.ComplexTransport
open BOrientationSpec LocalSystems LinearSignSpec DiskSpec
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
universe w
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pair consecutive real coordinates as the real and imaginary parts. -/
private def interleave {n m : ℕ} (e : n = 2*m) : DiskSpec.E n ≃L[ℝ] (Fin m → ℂ) := by
  let f : DiskSpec.E n →ₗ[ℝ] (Fin m → ℂ) := {
    toFun := fun z j => (z ⟨2*j.val,by omega⟩ : ℂ) + Complex.I * z ⟨2*j.val+1,by omega⟩
    map_add' := by intro x y; ext j; simp; ring
    map_smul' := by intro r x; ext j; simp [Complex.real_smul]; ring }
  have hi : Function.Injective f := by
    intro x y he
    ext i
    let j : Fin m := ⟨i.val/2,by omega⟩
    have a := congrArg Complex.re (congrFun he j)
    have b := congrArg Complex.im (congrFun he j)
    simp [f] at a b
    rcases show i = ⟨2*j.val,by omega⟩ ∨ i = ⟨2*j.val+1,by omega⟩ from by
      dsimp [j]; simp only [Fin.ext_iff]; omega with r|r
    · rw [r]; exact a
    · rw [r]; exact b
  have dim : Module.finrank ℝ (DiskSpec.E n) = Module.finrank ℝ (Fin m → ℂ) := by
    simp [DiskSpec.E,finrank_real_of_complex,e]
  exact (LinearEquiv.ofBijective f ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩).toContinuousLinearEquiv

private lemma positive (V : VBundle ℂ X) (h : V.underlyingReal.rank = 2 * V.rank)
    (x : X) : ∃ b, ComplexFrame V h x b := by
  let i := BOrientation.center V.underlyingReal x
  let := i.property
  let hx := BOrientation.mem V.underlyingReal x
  let t := (interleave h).trans
    (V.standard.symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  let e := ((trivializationAt V.F V.E x).continuousLinearEquivAt ℂ x hx).symm
  let b := Module.finBasis ℂ V.F
  refine ⟨t.trans (i.val.continuousLinearEquivAt ℝ x hx).symm, b.map e.toLinearEquiv, ?_⟩
  intro z
  change e (b.equivFun.symm (interleave h z)) = _
  rw [Module.Basis.equivFun_symm_apply,map_sum]
  simp only [map_smul,Module.Basis.map_apply]
  rfl

theorem unique : uniqueType.{w} := by
  intro X _ V h O φ ψ hφ hψ x z
  obtain ⟨b,hb⟩ := positive V h x
  have ha := BOrientation.oriented V.underlyingReal b
  have hg := BundleOrientation.send_gen (O.fiber x)
    (((BOrientation.fiber V.underlyingReal x).1 b).choose_spec.1.2)
  exact DFunLike.congr_fun (BundleOrientation.ext_gen hg
    (f := (φ.app ⟨x⟩).hom) (g := (ψ.app ⟨x⟩).hom)
    ((hφ x b hb _ ha).trans (hψ x b hb _ ha).symm)) z

private def realMap (V : VBundle ℂ X) (W : VBundle ℂ Y) (x : X) (y : Y)
    (a : V.E x ≃ₗ[ℂ] W.E y) : V.underlyingReal.E x ≃L[ℝ] W.underlyingReal.E y where
  toFun := a
  invFun := a.symm
  left_inv := a.symm_apply_apply
  right_inv := a.apply_symm_apply
  map_add' := a.map_add
  map_smul' := fun r v => a.map_smul (r : ℂ) v
  continuous_toFun := a.toContinuousLinearEquiv.continuous
  continuous_invFun := a.symm.toContinuousLinearEquiv.continuous

private lemma mapBasis {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {n m p q : ℕ}
    (h : n = 2*p) (k : m = 2*q) (e : n = m)
    (a : A ≃ₗ[ℂ] B) (v : Module.Basis (Fin p) ℂ A) :
    ∃ u : Module.Basis (Fin q) ℂ B, ∀ z : E m,
      a (∑ j : Fin p, interleave h ((ThomClass.changeDegree e).symm z) j • v j) =
        ∑ j : Fin q, interleave k z j • u j := by
  have pq : p = q := by omega
  subst q m
  refine ⟨v.map a,fun z => ?_⟩
  rw [map_sum]
  simp only [map_smul,Module.Basis.map_apply]
  rfl

private lemma sentFrame (V : VBundle ℂ X) (W : VBundle ℂ Y)
    (h : V.underlyingReal.rank = 2 * V.rank) (k : W.underlyingReal.rank = 2 * W.rank)
    (e : V.underlyingReal.rank = W.underlyingReal.rank)
    (x : X) (y : Y) (a : V.E x ≃ₗ[ℂ] W.E y)
    (b : Frame V.underlyingReal x) (hb : ComplexFrame V h x b) :
    ComplexFrame W k y ((ThomClass.changeDegree e).symm.trans
      (b.trans (realMap V W x y a))) := by
  obtain ⟨v,hv⟩ := hb
  obtain ⟨u,hu⟩ := mapBasis h k e a v
  refine ⟨u,fun z => ?_⟩
  change a (b ((ThomClass.changeDegree e).symm z)) = _
  rw [hv]
  exact hu z

/-- For a frame and its direct image the degree correction cancels. -/
private lemma directSign {n m : ℕ} {A : Type} [TopologicalSpace A] [AddCommGroup A]
    [Module ℝ A] (e : n = m) (b : E n ≃L[ℝ] A) :
    sign (b.trans ((ThomClass.changeDegree e).trans
      ((ThomClass.changeDegree e).symm.trans b)).symm) = 1 := by
  have he : (ThomClass.changeDegree e).trans ((ThomClass.changeDegree e).symm.trans b) = b := by
    apply ContinuousLinearEquiv.ext
    funext z
    simp
  rw [he,ContinuousLinearEquiv.self_trans_symm]
  unfold sign
  rw [show (ContinuousLinearEquiv.refl ℝ (E n)).toLinearEquiv = LinearEquiv.refl ℝ _ from rfl,
    LinearEquiv.det_refl]
  simp

theorem transport : transportType.{w} := by
  intro X Y _ _ V W h k O D φ ψ hφ hψ f a hc hv hw n r s v hread
  let u := fun x => realMap V W x (f x) (a x)
  refine ProjectiveFormula.image_of_bundle_map V.underlyingReal O W.underlyingReal D
    φ ψ f u hc hv hw r s ?_ (v := v) hread
  intro x z
  let e := r.trans s.symm
  let F := ThomClass.forward V.underlyingReal W.underlyingReal f u e x
  rw [← ThomClass.forward_eq]
  obtain ⟨b,hb⟩ := positive V h x
  let c := (ThomClass.changeDegree e).symm.trans (b.trans (u x))
  have hpos : ComplexFrame W k (f x) c := sentFrame V W h k e x (f x) (a x) b hb
  have ha := BOrientation.oriented V.underlyingReal b
  have hd := BOrientation.oriented W.underlyingReal c
  have hf : F (BOrientation.gen V.underlyingReal b) = BOrientation.gen W.underlyingReal c := by
    have eq := ThomClass.sign_on_frames e b c (u x) _ _ ha hd
    unfold c at eq
    rw [directSign,one_smul] at eq
    exact eq
  have hg := ((BOrientation.fiber V.underlyingReal x).1 b).choose_spec.1.2
  refine DFunLike.congr_fun (BundleOrientation.ext_gen hg
    (f := (φ.app ⟨x⟩).hom.comp (O.fiber x).toLinearMap)
    (g := (ψ.app ⟨f x⟩).hom.comp (F.trans (D.fiber (f x))).toLinearMap) ?_) z
  change φ.app ⟨x⟩ (O.fiber x (BOrientation.gen V.underlyingReal b)) =
    ψ.app ⟨f x⟩ (D.fiber (f x) (F (BOrientation.gen V.underlyingReal b)))
  rw [hf]
  exact (hφ x b hb _ ha).trans (hψ _ c hpos _ hd).symm

end JointTopology.Characteristic.ComplexTransport
