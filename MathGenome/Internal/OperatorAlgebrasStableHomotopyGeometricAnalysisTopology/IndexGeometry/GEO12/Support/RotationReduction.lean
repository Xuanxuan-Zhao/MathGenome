import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationSphere
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrderChange

noncomputable section
namespace IndexGeometry.GEO12.RotationReduction
open Equivariant Equivariant.Relative Psi.Summand
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

lemma lineIndex {V W E F : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : V →ₗ[ℂ] W} {T : E →L[ℂ] F} (R : RegularModel Circle P T)
    (e : LinearMap.ker P ≃ₗ[ℂ] ℂ)
    (fix : ∀ g u, P u = 0 → R.src g u = u) (sur : Function.Surjective P) :
    index R.A R.B T R.fred R.inter = RotationBlock.trivial := by
  rw [← (smoothComparison R).2.2]
  have : Subsingleton (W ⧸ LinearMap.range P) := by
    rw [LinearMap.range_eq_top.mpr sur]
    infer_instance
  funext g z
  have hf (v : LinearMap.ker P) : R.onKer g v = v := Subtype.ext (fix g v v.property)
  unfold RegularModel.smoothIndex RotationBlock.trivial
  have hz : Module.finrank ℂ (Module.End.eigenspace (R.onCoker g) z) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hz, Nat.cast_zero, sub_zero]
  split
  next h =>
    subst z
    have ht : Module.End.eigenspace (R.onKer g) 1 = ⊤ := by
      ext v
      simp [hf]
    rw [ht,finrank_top,e.finrank_eq,Module.finrank_self, Nat.cast_one]
  next h =>
    have hb : Module.End.eigenspace (R.onKer g) z = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      have he := Module.End.mem_eigenspace_iff.mp hv
      rw [hf] at he
      exact (smul_eq_zero.mp (show (z-1) • v = 0 by
        rw [sub_smul,one_smul,← he,sub_self])).resolve_left (sub_ne_zero.mpr h)
    rw [hb]; simp

variable {M : Manifold} [MulAction Circle M] [ContMDiffSMul (𝓡 1) M.model ∞ Circle M]
  {D T : Psi.Summand M} {a : SummandAction (G := Circle) (𝓡 1) D}
  {b : SummandAction (G := Circle) (𝓡 1) T}

omit [ContMDiffSMul (𝓡 1) M.model ∞ Circle M] in
lemma translatesUnique {A B : Representation ℂ Circle D.sections}
    (ha : Translates a A) (hb : Translates a B) : A = B := by
  apply MonoidHom.ext
  intro g
  exact LinearMap.ext fun s => Subtype.ext (Subtype.ext (funext fun x =>
    (ha g s x).trans (hb g s x).symm))

lemma closedOfLine (hm : Closed M) (r : Seam a b) (P : D.Op T)
    (hp : Principal 0 P (r.s 1))
    {A : Representation ℂ Circle D.sections} {B : Representation ℂ Circle T.sections}
    (ha : Translates a A) (hb : Translates b B)
    (he : ∀ g u, P (A g u) = B g (P u))
    (e : LinearMap.ker P ≃ₗ[ℂ] ℂ)
    (fix : ∀ g u, P u = 0 → A g u = u) (sur : Function.Surjective P) :
    ClosedValue r RotationBlock.trivial := by
  obtain ⟨d,ν,H⟩ := commonDensity (G := Circle) unitarize hm (𝓡 1)
  obtain ⟨X⟩ := H D a
  obtain ⟨Y⟩ := H T b
  obtain ⟨l,hl⟩ := liftSpecified X Y hm hp (by
    rw [translatesUnique X.translates ha, translatesUnique Y.translates hb]
    exact he)
  have hv : l.value = RotationBlock.trivial := by
    apply lineIndex l.model
    · rw [hl]; exact e
    · rw [l.src,translatesUnique X.translates ha,hl]; exact fix
    · rw [hl]; exact sur
  obtain ⟨C,K,f,_,_,hf,hr⟩ := hp
  exact ⟨r,Relative.Path.refl r,⟨C,f,hf.1,hr⟩,hv ▸ l.computes perturbation hm⟩

lemma closedOfCorrection (hm : Closed M) (r : Seam a b) (P : D.Op T)
    {A : Representation ℂ Circle D.sections} {B : Representation ℂ Circle T.sections}
    (ha : Translates a A) (hb : Translates b B)
    (he : ∀ g u, P (A g u) = B g (P u))
    (e : LinearMap.ker P ≃ₗ[ℂ] ℂ)
    (fix : ∀ g u, P u = 0 → A g u = u) (sur : Function.Surjective P)
    (Q : D.sections ≃ₗ[ℂ] D.sections) (eq : ∀ g u, Q (A g u) = A g (Q u))
    (hp : Principal 0 (P.comp Q.toLinearMap) (r.s 1)) :
    ClosedValue r RotationBlock.trivial := by
  refine closedOfLine hm r _ hp ha hb (fun g u => ?_) ?_ (fun g u hu => ?_)
    (sur.comp Q.surjective)
  · change P (Q (A g u)) = B g (P (Q u))
    rw [eq,he]
  · exact (Q.submoduleMap (LinearMap.ker (P.comp Q.toLinearMap))).trans
      ((LinearEquiv.ofEq _ _ (by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩; exact hx
        · intro hy
          refine ⟨Q.symm y,?_,Q.apply_symm_apply y⟩
          change P (Q (Q.symm y)) = 0
          rw [Q.apply_symm_apply]; exact hy)).trans e)
  · exact Q.injective ((eq g u).trans (fix g _ hu))

open Psi OrderChange
open JointExpansions.AN19
section Calculus
variable {U : Manifold} {E F : SmoothBundle U ℂ} {m : ℝ}

lemma smoothingSymbol {P : Psi.Action E F} (h : Psi.Smoothing P) (m : ℝ) :
    PrincipalSymbol m P 0 := by
  obtain ⟨C,K,hk,hs⟩ := h
  have hc : ClassicalKernel m K :=
    ⟨hs.1,fun i u v => (Bolker.smooth_classical (hs.2 i u v) m).1⟩
  obtain ⟨f,hf⟩ := BundleCalculus.principal_conditional hc
  refine ⟨C,K,f,hk,hc,hf,?_⟩
  intro i x hx ξ hn v
  have he : f i (C.atlas.chart i (C.base x),LocalCalculus.covector C i x ξ) = 0 := by
    ext a b
    have hy := (C.atlas.chart i).map_source hx
    exact ((hf.2 i _ hy _ (LocalCalculus.covector_ne C i hn) a b 0).mp
      ((Bolker.smooth_classical (hs.2 i a b) m).2 (_,_) hy)).symm
  unfold LocalCalculus.covector at he
  rw [he]
  simp

lemma principalAdd (hm : Closed U) {P Q : Psi.Action E F} {σ τ υ : Psi.Symbol E F}
    (hp : PrincipalSymbol m P σ) (hq : PrincipalSymbol m Q τ)
    (he : ∀ x ξ, ξ ≠ 0 → υ x ξ = σ x ξ + τ x ξ) :
    PrincipalSymbol m (P+Q) υ := by
  have hz : PrincipalSymbol m (Q-Q) (0 : Psi.Symbol E F) :=
    LocalTriple.principalSub hm hq hq (fun _ _ _ => (sub_self _).symm)
  have hn : PrincipalSymbol m (Q-Q-Q) (-τ) :=
    LocalTriple.principalSub hm hz hq (fun _ _ _ => (zero_sub _).symm)
  rw [show P + Q = P - (Q-Q-Q) by abel]
  apply LocalTriple.principalSub hm hp hn
  intro x ξ hξ
  rw [he x ξ hξ]
  exact (sub_neg_eq_add _ _).symm

/-- Read the reciprocal symbol from the parametrix identity modulo smoothing. -/
lemma inverseSymbol (hm : Closed U) (g : RiemannianMetric U)
    {Q G R : Psi.Action E E} (hq : PrincipalSymbol 1 Q (radial g E 1))
    (hg : IsClassical (-1) G) (hf : Psi.Smoothing (Q.comp G - LinearMap.id))
    (hr : Psi.Smoothing (R-G)) : PrincipalSymbol (-1) R (radial g E (-1)) := by
  obtain ⟨C,K,hK,hc⟩ := hg
  obtain ⟨L,f,σ,hL,cl,hl,hs,_⟩ := LocalCalculus.transport hm ⟨C,K,hK,hc⟩ C
  have hp : PrincipalSymbol (-1) G σ := ⟨C,L,f,hL,cl,hl,hs⟩
  have h := LocalCalculus.composition hm hp hq
  rw [add_neg_cancel] at h
  have hi := D01_02.Completion.principalId hm E
  have hj : PrincipalSymbol 0 (Q.comp G) (fun _ _ => LinearMap.id) := by
    rw [← sub_add_cancel (Q.comp G) LinearMap.id]
    exact principalAdd hm (smoothingSymbol hf 0) hi (fun _ _ _ => (zero_add _).symm)
  obtain ⟨C',J,_,hJ,cJ,_⟩ := id h
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := LocalCalculus.transport hm ⟨C',J,hJ,cJ⟩ C'
  rw [← sub_add_cancel R G]
  apply principalAdd hm (smoothingSymbol hr (-1)) hp
  intro x ξ hn
  have hh := ((eq _).mp h x ξ hn).trans ((eq _).mp hj x ξ hn).symm
  let z : ℂ := ↑(Real.sqrt (ξ (Geometry.sharp g x ξ)))
  have nz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (dualPos g hn)).ne'
  apply LinearMap.ext
  intro v
  have hval := LinearMap.congr_fun hh v
  simp only [radial,Real.rpow_one,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.id_apply] at hval
  change z • σ x ξ v = v at hval
  simp only [radial,Real.rpow_neg_one,Complex.ofReal_inv,LinearMap.smul_apply,
    LinearMap.id_apply,Pi.zero_apply,zero_add]
  change z⁻¹ • v = σ x ξ v
  exact (inv_smul_eq_iff₀ nz).mpr hval.symm

end Calculus

open C01_04 Sobolev.Scale Set
section Inverse
variable {U : Manifold} {E : SmoothBundle U ℂ} {d : PositiveDensity U}
  {ν : Sobolev.DensityMeasure d} {h : E.Metric}

/-- Correct a symmetric first-order operator by its kernel projection. The projection
commutes with rotations since it fixes the kernel and kills the image, which together
span all smooth sections by corrected invertibility. -/
lemma equivariantInverse (hm : Closed U) (g : RiemannianMetric U)
    (Q : Psi.Action E E) (hq : PrincipalSymbol 1 Q (radial g E 1))
    (hs : OrderChange.Symmetric ν h Q)
    (A : Circle → Module.End ℂ E.sections) (ha : ∀ k u, Q (A k u) = A k (Q u)) :
    ∃ R : E.sections ≃ₗ[ℂ] E.sections, PrincipalSymbol (-1) R.toLinearMap (radial g E (-1)) ∧
      ∀ k u, R (A k u) = A k (R u) := by
  have he : Elliptic 1 Q := by
    refine ⟨_,hq,fun x ξ hn => ?_⟩
    have nz : ((Real.sqrt (ξ (Geometry.sharp g x ξ)) ^ (1:ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (dualPos g hn)) _).ne'
    exact (LinearEquiv.smulOfNeZero ℂ (E.fiber x) _ nz).bijective
  obtain ⟨V⟩ := partition_exists hm E
  obtain ⟨_,_,J,_,_,⟨n,b,hb,hj⟩,_⟩ := classicalCorrection hm ν h V he hs
  have proj : Projects ν h b J := hj
  let R := (LinearEquiv.ofBijective (Q+J) (smoothBijective hm h
    (fun s => correctedIso (A := V) (s := s) hm he hs hb proj))).symm
  obtain ⟨G,_,hg,_,hf⟩ := classicalInverse hm he
  have hr : ∀ u, (Q+J) (R u) = u := fun u => R.symm_apply_apply u
  have err := smoothInverseError hm V hs hb proj hr (fun u => R.apply_symm_apply u) hg hf
  refine ⟨R,inverseSymbol hm g hq hg hf err,?_⟩
  have im (u) : Q (J u) = 0 := by
    rw [hj,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,show Q (b i).val = 0 from
      (b i).property,smul_zero]
  have vanish (u) : J (Q u) = 0 := by
    rw [hj]
    apply Finset.sum_eq_zero
    intro i _
    have hz : Null ν h Q (b i).val := (nullEq hm V hs _).mpr (b i).property
    rw [hz u,zero_smul]
  have fixed (u) (hu : Q u = 0) : J u = u := by
    obtain ⟨Y⟩ := model_exists (d := d) hm V 0
    obtain ⟨W⟩ := model_exists (d := d) hm V (-0)
    obtain ⟨p⟩ := dualData hm ν h Y W
    have eq := congrArg (LinearMap.ker Q).subtype (coeff_left p hb ⟨u,hu⟩)
    rw [hj]
    simpa only [coeff_apply,map_sum,map_smul,p.pair,Submodule.subtype_apply] using eq
  intro k u
  apply R.symm.injective
  rw [R.symm_apply_apply]
  change A k u = Q (A k (R u)) + J (A k (R u))
  rw [ha]
  have decomp : Q (R (R u)) + J (R (R u)) = R u := hr _
  have comm : J (A k (R u)) = A k (J (R u)) := by
    conv => lhs; rw [← decomp,map_add,← ha,map_add,vanish,zero_add,fixed _ (by rw [ha,im,map_zero])]
    conv => rhs; rw [← decomp,map_add,vanish,zero_add,fixed _ (im _)]
  rw [comm,← map_add,← LinearMap.add_apply,hr]

end Inverse

section Volume
open Filter Topology MeasureTheory Sobolev RotationSphere
open scoped ENNReal
variable (S : RotationSphere.Model)

lemma chartDifferential {U : Manifold} {a x : U} (hx : x ∈ (Sobolev.chart a).source) :
    mfderiv U.model 𝓘(ℝ,Model U) (Sobolev.chart a) x = tangentCoordChange U.model x a x := by
  have h : MDifferentiableAt U.model 𝓘(ℝ,Model U) (Sobolev.chart a) x :=
    mdifferentiableAt_extChartAt (by simpa using hx)
  rw [MDifferentiableAt.mfderiv h]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id]
  rfl

def localRot (g : Circle) (a b : S.M) :=
  (Sobolev.chart b) ∘ (fun x : S.M => g • x) ∘ (Sobolev.chart a).symm

lemma rotSmooth (g : Circle) {a b x : S.M} (ha : x ∈ (Sobolev.chart a).source)
    (hb : g • x ∈ (Sobolev.chart b).source) :
    DifferentiableAt ℝ (localRot S g a b) (Sobolev.chart a x) := by
  have hr : ContMDiff S.M.model S.M.model ∞ (fun y : S.M => g • y) :=
    ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
    ((openTarget S.closed a).mem_nhds ((Sobolev.chart a).map_source ha))
  have hc : MDifferentiableAt S.M.model 𝓘(ℝ,Model S.M) (Sobolev.chart b)
      (g • (Sobolev.chart a).symm (Sobolev.chart a x)) := by
    rw [(Sobolev.chart a).left_inv ha]
    exact mdifferentiableAt_extChartAt (by simpa using hb)
  exact (hc.comp (Sobolev.chart a x) (f := (fun y : S.M => g • y) ∘ (Sobolev.chart a).symm) ((hr.mdifferentiableAt (by simp)).comp (Sobolev.chart a x)
    (hi.mdifferentiableAt (by simp)))).differentiableAt

lemma jac (g : Circle) {a b x : S.M} (ha : x ∈ (Sobolev.chart a).source)
    (hb : g • x ∈ (Sobolev.chart b).source) :
    |(fderiv ℝ (localRot S g a b) (Sobolev.chart a x)).det| *
      rho S.density b (g • x) = rho S.density a x := by
  let r := fun y : S.M => g • y
  have hr : ContMDiff S.M.model S.M.model ∞ r :=
    ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g
  have e : localRot S g a b ∘ Sobolev.chart a =ᶠ[𝓝 x] Sobolev.chart b ∘ r := by
    filter_upwards [(isOpen_extChartAt_source (I := S.M.model) a).mem_nhds ha] with y hy
    simp only [localRot,Function.comp_apply,(Sobolev.chart a).left_inv hy,r]
  have hh := e.mfderiv_eq (I := S.M.model) (I' := 𝓘(ℝ,Model S.M))
  rw [mfderiv_comp x (rotSmooth S g ha hb).mdifferentiableAt (mdifferentiableAt_extChartAt (I := S.M.model) (x := a) (by simpa using ha)),
    mfderiv_comp x (mdifferentiableAt_extChartAt (I := S.M.model) (x := b) (y := r x) (by simpa [r] using hb)) (hr.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,chartDifferential ha,chartDifferential hb] at hh
  have det := congrArg (fun L : Model S.M →L[ℝ] Model S.M => |L.toLinearMap.det|) hh
  change |LinearMap.det ((fderiv ℝ (localRot S g a b) (Sobolev.chart a x)).toLinearMap ∘ₗ
    (tangentCoordChange S.M.model x a x).toLinearMap)| =
    |LinearMap.det ((tangentCoordChange S.M.model (g • x) b (g • x)).toLinearMap ∘ₗ
    (mfderiv S.M.model S.M.model r x).toLinearMap)| at det
  rw [LinearMap.det_comp,LinearMap.det_comp,abs_mul,abs_mul] at det
  let B := Pi.basisFun ℝ (Fin S.M.dim)
  let f := (Diffeomorph.smul (𝓡 1) S.M.model ∞ g).mfderivToContinuousLinearEquiv (by simp) x
  have hd := S.toBase.density_invariant g x B (B.map f.toLinearEquiv) (fun _ => rfl)
  have mat : B.toMatrix (B.map f.toLinearEquiv) = LinearMap.toMatrix B B f.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply,Module.Basis.map_apply]
    rfl
  erw [S.density.change _ B,mat,LinearMap.det_toMatrix] at hd
  have na : |(tangentCoordChange S.M.model x a x).toLinearMap.det| ≠ 0 :=
    fun hz => (rho_pos S.density a ha).ne' (by unfold Sobolev.rho; rw [hz,div_zero])
  have nb : |(tangentCoordChange S.M.model (g • x) b (g • x)).toLinearMap.det| ≠ 0 :=
    fun hz => (rho_pos S.density b hb).ne' (by unfold Sobolev.rho; rw [hz,div_zero])
  unfold Sobolev.rho
  erw [← hd]
  field_simp
  rw [mul_right_comm _ (S.density.value _ _) _]
  exact congrArg (fun t => t * S.density.value (g • x) B) det

local instance baseMeas (U : Manifold) : MeasurableSpace U := borel U
local instance (U : Manifold) : BorelSpace U := ⟨rfl⟩

/-- Transport the local Jacobian identity through the density chart formulas. -/
lemma rotatedMeasure (ν : DensityMeasure S.density) (g : Circle) :
    Measure.map (fun x : S.M => g⁻¹ • x) ν.μ = ν.μ := by
  let := S.closed.1
  have cont (k : Circle) : Continuous (fun x : S.M => k • x) :=
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := S.M.model) (n := ∞) k).continuous
  let U := fun a : S.M => (Sobolev.chart a).source ∩
    (fun x : S.M => g • x) ⁻¹' (Sobolev.chart (g • a)).source
  have ho (a) : IsOpen (U a) := (isOpen_extChartAt_source a).inter
    ((isOpen_extChartAt_source _).preimage (cont g))
  obtain ⟨t,ht⟩ := finite_cover_nhds_interior (U := U)
    (fun a => (ho a).mem_nhds ⟨mem_extChartAt_source _,mem_extChartAt_source _⟩)
  simp only [fun a => (ho a).interior_eq] at ht
  apply Measure.ext_of_biUnion_eq_univ t.countable_toSet ht
  intro a _
  ext s hs
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,
    Measure.map_apply (cont _).measurable (hs.inter (ho a).measurableSet)]
  let b := g • a
  let w := s ∩ U a
  let v := (fun x : S.M => g⁻¹ • x) ⁻¹' w
  have hw : MeasurableSet w := hs.inter (ho a).measurableSet
  have hv : MeasurableSet v := hw.preimage (cont _).measurable
  have ha : w ⊆ (Sobolev.chart a).source := fun _ h => h.2.1
  have hb : v ⊆ (Sobolev.chart b).source := by
    intro y hy
    have hy' : g • (g⁻¹ • y) ∈ (Sobolev.chart b).source := hy.2.2
    simpa using hy'
  have eq (x) (hx : x ∈ w) :
      localRot S g a b (Sobolev.chart a x) = Sobolev.chart b (g • x) := by
    simp only [localRot,Function.comp_apply,(Sobolev.chart a).left_inv (ha hx)]
  have im : Sobolev.chart b '' v = localRot S g a b '' (Sobolev.chart a '' w) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨_,hz,rfl⟩,by rw [eq _ hz,smul_inv_smul]⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨g • z,show g⁻¹ • (g • z) ∈ w by simpa, (eq _ hz).symm⟩
  have inj : InjOn (localRot S g a b) (Sobolev.chart a '' w) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [eq x hx,eq y hy] at e
    exact congrArg _ (MulAction.injective g ((Sobolev.chart b).injOn hx.2.2 hy.2.2 e))
  have der : ∀ u ∈ Sobolev.chart a '' w, HasFDerivWithinAt (localRot S g a b)
      (fderiv ℝ (localRot S g a b) u) (Sobolev.chart a '' w) u := by
    rintro _ ⟨x,hx,rfl⟩
    exact (rotSmooth S g (ha hx) hx.2.2).hasFDerivAt.hasFDerivWithinAt
  have me := D01_02.Density.measurableImage (openTarget S.closed) a w hw ha
  change ν.μ v = ν.μ w
  rw [Energy.chart_measure S.closed ν b v hv hb,Energy.chart_measure S.closed ν a w hw ha,im,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume me der inj]
  apply setLIntegral_congr_fun me
  rintro _ ⟨x,hx,rfl⟩
  unfold D01_02.Density.weight
  dsimp only
  rw [eq _ hx,(Sobolev.chart b).left_inv hx.2.2,(Sobolev.chart a).left_inv (ha hx),
    ← ENNReal.ofReal_mul (abs_nonneg _),jac S g (ha hx) hx.2.2]

end Volume

section Adjoint
open scoped InnerProductSpace ComplexConjugate
variable {U : Manifold} {E F : SmoothBundle U ℂ} {d : PositiveDensity U}
  (ν : Sobolev.DensityMeasure d)

def pairing (h : E.Metric) (u v : E.sections) := Sobolev.l2Pair ν h univ u.val v.val

lemma dualModel (hm : Closed U) (h : E.Metric) :
    ∃ (A : Sobolev.Partition E univ) (X : Sobolev.Scale.Model d A 0)
      (Y : Sobolev.Scale.Model d A (-0)), Nonempty (DualData ν h X Y) := by
  obtain ⟨A⟩ := partition_exists hm E
  obtain ⟨X⟩ := model_exists (d := d) hm A 0
  obtain ⟨Y⟩ := model_exists (d := d) hm A (-0)
  exact ⟨A,X,Y,dualData hm ν h X Y⟩

lemma formal (hm : Closed U) (h : E.Metric) (k : F.Metric)
    {m : ℝ} {P : Psi.Action E F} {σ : Psi.Symbol E F} (hp : PrincipalSymbol m P σ) :
    ∃ Q τ, PrincipalSymbol m (Q : Psi.Action F E) τ ∧
      (∀ x ξ, ξ ≠ 0 → ∀ v w, k.h x (σ x ξ v) w = h.h x v (τ x ξ w)) ∧
      ∀ u v, pairing ν k (P u) v = pairing ν h u (Q v) := by
  obtain ⟨Q,τ,hq,ht,adj⟩ := LocalCalculus.adjointIndependentCharts hm d h k hp
  refine ⟨Q,τ,hq,ht,fun u v => ?_⟩
  obtain ⟨_,_,_,⟨p⟩⟩ := dualModel ν hm h
  obtain ⟨_,_,_,⟨q⟩⟩ := dualModel ν hm k
  obtain ⟨C⟩ := LocalCalculus.frames hm E E
  obtain ⟨B⟩ := LocalCalculus.frames hm F F
  obtain ⟨I,s,hs,_,es⟩ := LocalCalculus.section_decomposition C hm u
  obtain ⟨J,t,ht,_,et⟩ := LocalCalculus.section_decomposition B hm v
  unfold pairing
  rw [← es,← et,← p.pair,← q.pair]
  simp only [map_sum,sum_inner,inner_sum,p.pair,q.pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : sectionSupport (s i) ⊆ chartDomain (C.center i.val) :=
    fun x hx => (C.domain i.val x (hs i hx)).1.1
  have hj : sectionSupport (t j) ⊆ chartDomain (B.center j.val) :=
    fun x hx => (B.domain j.val x (ht j hx)).1.1
  rw [pairChart hm ν k _ _ _ (.inr hj),pairChart hm ν h _ _ _ (.inl hi)]
  exact adj _ _ _ _ hi hj

def Unitary (h : E.Metric) (A : Circle → Module.End ℂ E.sections) : Prop :=
  ∀ g u v, pairing ν h (A g u) v = pairing ν h u (A g⁻¹ v)

lemma adjointCommutes (hm : Closed U) {h : E.Metric} {k : F.Metric}
    {A : Circle → Module.End ℂ E.sections} {B : Circle → Module.End ℂ F.sections}
    {P : Psi.Action E F} {Q : Psi.Action F E} (ha : Unitary ν h A) (hb : Unitary ν k B)
    (he : ∀ g u, P (A g u) = B g (P u))
    (had : ∀ u v, pairing ν k (P u) v = pairing ν h u (Q v)) :
    ∀ g v, Q (B g v) = A g (Q v) := by
  intro g v
  obtain ⟨V,_,_,⟨p⟩⟩ := dualModel ν hm h
  apply sub_eq_zero.mp
  apply (positivePair hm ν h V _).2
  suffices ∀ u, pairing ν h u (Q (B g v) - A g (Q v)) = 0 from this _
  intro u
  have eq : pairing ν h u (Q (B g v)) = pairing ν h u (A g (Q v)) := by
    rw [← had,← inv_inv g,← hb,← he,had,ha]
  unfold pairing at *
  rw [← p.pair,map_sub,map_sub,inner_sub_left,p.pair,p.pair,eq,sub_self]
end Adjoint

section Symmetrize
open scoped InnerProductSpace ComplexConjugate
variable {U : Manifold} {E : SmoothBundle U ℂ} {d : PositiveDensity U}
  {ν : Sobolev.DensityMeasure d} {h : E.Metric}

lemma symmetrize (hm : Closed U) (g : RiemannianMetric U)
    {A : Circle → Module.End ℂ E.sections} (ha : Unitary ν h A)
    (P : Psi.Action E E) (hp : PrincipalSymbol 1 P (radial g E 1))
    (he : ∀ k u, P (A k u) = A k (P u)) :
    ∃ R : E.sections ≃ₗ[ℂ] E.sections, PrincipalSymbol (-1) R.toLinearMap (radial g E (-1)) ∧
      ∀ k u, R (A k u) = A k (R u) := by
  obtain ⟨Q,τ,hq,ht,had⟩ := formal ν hm h h hp
  have ec := adjointCommutes ν hm ha ha he had
  have eq (x) (ξ : Cotangent U x) (hn : ξ ≠ 0) : τ x ξ = radial g E 1 x ξ := by
    ext v : 1
    apply SymbolRules.metric_ext d h x x
    intro j
    rw [← ht x ξ hn]
    simp only [radial,LinearMap.smul_apply,LinearMap.id_apply,h.linear]
    rw [h.hermitian x (_ • v) (SymbolRules.frameVector E x j x),h.linear,star_mul,
      ← h.hermitian,Complex.star_def,Complex.conj_ofReal,mul_comm]
  let c : ℂ := 2⁻¹
  let H := c • (P + Q)
  have ph : PrincipalSymbol 1 H (radial g E 1) := by
    have pp : PrincipalSymbol 1 (P+Q) (radial g E 1 + τ) :=
      principalAdd hm hp hq (fun _ _ _ => rfl)
    obtain ⟨L,J,hl,hj,hs,_⟩ := LocalCalculus.cutoff hm pp (fun _ => c) (fun _ => 1)
      contMDiffOn_const contMDiffOn_const
    have idj (u) : J u = u := Subtype.ext (funext fun x => by rw [hj,one_smul])
    have el : L.comp ((P+Q).comp J) = H := by
      apply LinearMap.ext
      intro u
      exact Subtype.ext (funext fun x => by rw [LinearMap.comp_apply,LinearMap.comp_apply,idj,hl]; rfl)
    rw [el] at hs
    obtain ⟨C,K,f,hK,hc,hf,hr⟩ := hs
    refine ⟨C,K,f,hK,hc,hf,?_⟩
    intro i x hx ξ hn v
    rw [← hr i x hx ξ hn v]
    simp only [Pi.add_apply,eq x ξ hn,← two_smul ℂ,smul_smul,c,mul_one,inv_mul_cancel₀
      (two_ne_zero : (2:ℂ) ≠ 0),one_smul]
  apply equivariantInverse hm g H ph (ν := ν) (h := h) _ A
  · intro k u
    simp only [H,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,he,ec]
  · obtain ⟨_,_,_,⟨p⟩⟩ := dualModel ν hm h
    intro u v
    have rev : pairing ν h (Q u) v = pairing ν h u (P v) := by
      unfold pairing at *
      rw [← conjugatePair ν h v (Q u),← had,conjugatePair]
    unfold pairing at rev had
    rw [← p.pair,← p.pair]
    simp only [H,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,
      inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,p.pair,rev,had]
    simp [c,add_comm,map_ofNat]
end Symmetrize

section Full
open RotationSphere MeasureTheory
open scoped ComplexConjugate
variable {S : RotationSphere.Model}

def fullEquiv {U : Manifold} (D : Psi.Summand U) (hd : ∀ x, D.p x = LinearMap.id) :
    D.sections ≃ₗ[ℂ] D.B.sections where
  toLinearMap := D.sections.subtype
  invFun := D.proj
  left_inv := LocalTriple.section_fixed
  right_inv s := Subtype.ext (funext fun x => (D.point s x).trans
    (LinearMap.congr_fun (hd x) _))

def ambient {U : Manifold} {D : Psi.Summand U} (A : Representation ℂ Circle D.sections)
    (g : Circle) : Module.End ℂ D.B.sections := extendOp (A g)

lemma ambientCommute {U : Manifold} {D T : Psi.Summand U}
    {A : Representation ℂ Circle D.sections} {B : Representation ℂ Circle T.sections}
    {P : D.Op T} (he : ∀ g u, P (A g u) = B g (P u)) :
    ∀ g u, extendOp P (ambient A g u) = ambient B g (extendOp P u) := by
  intro g u
  change (P (D.proj (A g (D.proj u)).val)).val = (B g (T.proj (P (D.proj u)).val)).val
  rw [LocalTriple.section_fixed,LocalTriple.section_fixed,he]

lemma unitDiag {a b : ℂ} (ha : conj a * a = 1) (hb : conj b * b = 1) (u v : Pair) :
    (diag a b u).1 * conj (diag a b v).1 + (diag a b u).2 * conj (diag a b v).2 =
    u.1 * conj v.1 + u.2 * conj v.2 := by
  simp only [diag,LinearMap.coe_mk,AddHom.coe_mk,map_mul]
  linear_combination u.1 * conj v.1 * ha + u.2 * conj v.2 * hb

local instance baseMeas' (U : Manifold) : MeasurableSpace U := borel U
local instance (U : Manifold) : BorelSpace U := ⟨rfl⟩

lemma unitaryAction (S : RotationSphere.Model) (ν : Sobolev.DensityMeasure S.density)
    {D : Psi.Summand S.M} (hd : ∀ x, D.p x = LinearMap.id)
    {a : SummandAction (G := Circle) (𝓡 1) D} {A : Representation ℂ Circle D.sections}
    (ha : Translates a A) (h : D.B.Metric)
    (hu : ∀ g x u v, h.h x (a.act g x u).val (a.act g x v).val =
      h.h (g⁻¹ • x) u.val v.val) : Unitary ν h (ambient A) := by
  have inv (g : Circle) (u v : D.B.sections) :
      pairing ν h (ambient A g u) (ambient A g v) = pairing ν h u v := by
    let F := fun x => h.h x (u.val x) (v.val x)
    have cf : Continuous F :=
      continuousOn_univ.mp (h.smooth _ isOpen_univ _ _ u.property v.property).continuousOn
    have cg : Continuous (fun x : S.M => g⁻¹ • x) :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := S.M.model) (n := ∞) g⁻¹).continuous
    have eq := integral_map (μ := ν.μ) cg.measurable.aemeasurable cf.aestronglyMeasurable
    rw [rotatedMeasure S ν g] at eq
    unfold pairing Sobolev.l2Pair
    rw [setIntegral_univ,setIntegral_univ]
    refine Eq.trans ?_ eq.symm
    apply integral_congr_ae
    filter_upwards with x
    change h.h x ((A g (D.proj u)).val.val x) ((A g (D.proj v)).val.val x) = _
    rw [ha,ha,hu]
    have e (u : D.B.sections) (x : S.M) :
        (D.project x ((D.proj u).val.val x)).val = u.val x := by
      change D.p x ((D.e.act u).val x) = _
      rw [hd,LinearMap.id_apply,D.point]; exact LinearMap.congr_fun (hd x) _
    rw [e,e]
  intro g u v
  have hg : ambient A g (ambient A g⁻¹ v) = v := by
    change (A g (D.proj (A g⁻¹ (D.proj v)).val)).val = _
    rw [LocalTriple.section_fixed,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact (fullEquiv D hd).apply_symm_apply v
  simpa only [hg] using inv g u (ambient A g⁻¹ v)

lemma circleUnit (g : Circle) : conj (g : ℂ) * ↑g = 1 := by rw [Complex.conj_mul']; simp

lemma sourceUnitary (S : RotationSphere.Model) (ν : Sobolev.DensityMeasure S.density)
    {A : Representation ℂ Circle S.D.sections} (ha : Translates S.a A) :
    Unitary ν S.hD (ambient A) := by
  apply unitaryAction S ν S.fullD ha
  intro g x u v
  let i := S.pick x
  have hi := S.mem_pick x
  have hj := (S.rotate i g⁻¹ x hi).1
  rw [(S.E i).unitary x hi,(S.E i).unitary _ hj,S.weightD i g x hi,S.weightD i g x hi]
  apply unitDiag (by simp)
  split <;> first | exact circleUnit _ | simp

lemma targetUnitary (S : RotationSphere.Model) (ν : Sobolev.DensityMeasure S.density)
    {B : Representation ℂ Circle S.T.sections} (hb : Translates S.b B) :
    Unitary ν S.hT (ambient B) := by
  apply unitaryAction S ν S.fullT hb
  intro g x u v
  let i := S.pick x
  have hi := S.mem_pick x
  have hj := (S.rotate i g⁻¹ x hi).1
  rw [(S.F i).unitary x hi,(S.F i).unitary _ hj,S.weightT i g x hi,S.weightT i g x hi]
  apply unitDiag <;> split <;> first | exact circleUnit _ | simp

end Full

section Normalize
open RotationSphere
open scoped ComplexConjugate
variable (S : RotationSphere.Model) (r : Seam S.a S.b)
  (hr : ∀ x ξ, ξ ≠ 0 → r.s 1 x ξ = S.symbol x ξ)
  {P : S.D.Op S.T} {σ : S.D.Symb S.T}
  (hp : Principal 1 P σ)
  (hs : ∀ x (ξ : Cotangent S.M x), ξ ≠ 0 → σ x ξ =
    (Real.sqrt (ξ (Geometry.sharp S.metric x ξ)) : ℂ) • S.symbol x ξ)

include hr hp hs in
lemma normalized {R : Psi.Action S.D.B S.D.B}
    (hR : PrincipalSymbol (-1) R (radial S.metric S.D.B (-1))) :
    PrincipalSymbol 0 ((extendOp P).comp R) (extendSym (r.s 1)) := by
  have h := LocalCalculus.composition S.closed hR hp
  rw [add_neg_cancel] at h
  obtain ⟨C,K,f,hk,hc,hf,he⟩ := h
  refine ⟨C,K,f,hk,hc,hf,?_⟩
  intro i x hx ξ hn v
  have nz : (Real.sqrt (ξ (Geometry.sharp S.metric x ξ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (dualPos S.metric hn)).ne'
  rw [← he i x hx ξ hn v]
  simp only [extendSym,hr x ξ hn,LinearMap.comp_apply,hs x ξ hn,radial,Real.rpow_neg_one,
    Complex.ofReal_inv,LinearMap.smul_apply,LinearMap.id_apply,map_smul,smul_smul,
    inv_mul_cancel₀ nz,one_smul]

include hr in
lemma unitarySymbol (x : S.M) (ξ : Cotangent S.M x) (hn : ξ ≠ 0) (u v : S.D.B.fiber x) :
    S.hT.h x (extendSym (r.s 1) x ξ u) (extendSym (r.s 1) x ξ v) = S.hD.h x u v := by
  let i := S.pick x
  have hi := S.mem_pick x
  have eq := (hr x ξ hn).trans (compatible S i x hi ξ)
  let z := (S.c i).coeff x ξ
  have nz : z ≠ 0 := by
    intro hz
    have inj := (r.boundaryInvertible x ξ hn).1
    rw [eq] at inj
    have e : (1,0) = (0 : Pair) := by
      apply ((S.E i).e x).symm.injective
      apply inj
      change (S.c i).coeff x ξ = 0 at hz
      simp [RotationSphere.Model.localSymbol,hz,phase,diag]
    exact one_ne_zero (congrArg Prod.fst e : (1:ℂ) = 0)
  have aux (w : S.D.B.fiber x) : (S.D.project x w).val = w := LinearMap.congr_fun (S.fullD x) w
  change S.hT.h x (r.s 1 x ξ (S.D.project x u)).val (r.s 1 x ξ (S.D.project x v)).val = _
  rw [eq,(S.F i).unitary x hi]
  refine Eq.trans ?_ (show _ = S.hD.h x u v from
    ((S.E i).unitary x hi (S.D.project x u) (S.D.project x v)).symm.trans (by rw [aux,aux]))
  simp only [RotationSphere.Model.localSymbol, LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  apply unitDiag <;> rw [Complex.conj_mul'] <;> simp [phase,show (S.c i).coeff x ξ ≠ 0 from nz]


include hr hp hs in
lemma radialOperator (ν : Sobolev.DensityMeasure S.density)
    {A : Representation ℂ Circle S.D.sections} {B : Representation ℂ Circle S.T.sections}
    (ha : Translates S.a A) (hb : Translates S.b B)
    (he : ∀ g u, P (A g u) = B g (P u)) :
    ∃ H : Psi.Action S.D.B S.D.B, PrincipalSymbol 1 H (radial S.metric S.D.B 1) ∧
      ∀ g u, H (ambient A g u) = ambient A g (H u) := by
  obtain ⟨R,hR,_⟩ := OrderChange.quantization S.closed S.D.B S.metric ν S.hD (-1)
  have hom : HomogeneousSymbol 0 (extendSym (r.s 1)) := by
    obtain ⟨C,K,f,_,_,hf,hr'⟩ := normalized S r hr hp hs hR
    exact ⟨C,f,hf.1,hr'⟩
  obtain ⟨_,_,ex⟩ := commonDensity (G := Circle) unitarize S.closed (𝓡 1)
  obtain ⟨X⟩ := ex S.D S.a
  obtain ⟨Y⟩ := ex S.T S.b
  obtain ⟨l⟩ := liftExists X Y strongAverage path perturbation S.closed (p := r) hom
  have eq : ∀ g u, l.P (A g u) = B g (l.P u) := by
    rw [translatesUnique ha X.translates,translatesUnique hb Y.translates,← l.src,← l.dst]
    exact l.model.commutes
  obtain ⟨Q,τ,hq,ht,had⟩ := formal ν S.closed S.hD S.hT l.principal
  have ec := adjointCommutes ν S.closed (sourceUnitary S ν ha) (targetUnitary S ν hb)
    (ambientCommute eq) had
  refine ⟨Q.comp (extendOp P),?_,fun g u => ?_⟩
  · have comp := LocalCalculus.composition S.closed hp hq
    rw [zero_add] at comp
    obtain ⟨C,K,f,hk,hc,hf,hf'⟩ := comp
    refine ⟨C,K,f,hk,hc,hf,?_⟩
    intro i x hx ξ hn v
    rw [← hf' i x hx ξ hn v]
    dsimp only [LinearMap.comp_apply]
    apply congrArg
    symm
    apply SymbolRules.metric_ext S.density S.hD x x
    intro j
    rw [← ht x ξ hn]
    let z := (Real.sqrt (ξ (Geometry.sharp S.metric x ξ)) : ℂ)
    have ev : extendSym σ x ξ v = z • extendSym (r.s 1) x ξ v := by
      simp only [extendSym,LinearMap.comp_apply,hs x ξ hn,hr x ξ hn,LinearMap.smul_apply,map_smul,z]
    rw [ev]
    simp only [radial,Real.rpow_one,LinearMap.smul_apply,LinearMap.id_apply]
    rw [S.hT.hermitian,S.hD.hermitian,S.hT.linear,S.hD.linear,unitarySymbol S r hr x ξ hn]
  · rw [LinearMap.comp_apply,ambientCommute he,ec]; rfl

end Normalize

/-- The inverse of the corrected symmetric part of L*P lowers order by one,
where L is an equivariant quantization of the normalized symbol. Precomposition
by this inverse preserves the smooth kernel representation and surjectivity. -/
theorem result : Spec.result := by
  intro S r hr P σ hp hs A B ha hb he line fix sur
  let := S.closed.1
  obtain ⟨ν⟩ := D01_02.Density.existsMeasure S.density (openTarget S.closed)
    (fun hx hy => rho_change S.density hx hy)
  obtain ⟨H,hH,eH⟩ := radialOperator S r hr hp hs ν ha hb he
  obtain ⟨R,hR,eR⟩ := symmetrize S.closed S.metric (sourceUnitary S ν ha) H hH eH
  let F := fullEquiv S.D S.fullD
  let Q := (F.trans R).trans F.symm
  have eq (g u) : Q (A g u) = A g (Q u) := by
    have e (v) : F (A g v) = ambient A g (F v) := by
      change (A g v).val = (A g (S.D.proj v.val)).val
      rw [LocalTriple.section_fixed]
    apply F.injective
    rw [e (Q u)]
    simp only [Q,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,e,eR]
  obtain ⟨l⟩ := line
  apply closedOfCorrection S.closed r P ha hb he l fix sur Q eq
  have ep : extendOp (P.comp Q.toLinearMap) = (extendOp P).comp R.toLinearMap := by
    apply LinearMap.ext
    intro u
    change (P (F.symm (R (F (F.symm u))))).val = (P (F.symm (R u))).val
    rw [F.apply_symm_apply]
  unfold Principal
  rw [ep]
  exact normalized S r hr hp hs hR

end IndexGeometry.GEO12.RotationReduction
