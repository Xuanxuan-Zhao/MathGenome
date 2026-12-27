import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D01_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SectionGlue

noncomputable section
open TopologicalSpace MeasureTheory Filter
open scoped ContDiff Distributions Matrix Topology
namespace JointAnalysis.AN11.D01_03
open ManifoldTestsSpec FrameChangeSpec SectionGlueSpec FrameChange SectionGlue D01_03Spec
universe u
theorem coordinates : Coordinates.{u} :=
  ⟨cocycle, coordinateChange, extension, representation, duality, regular, regularAction, bundleGlue⟩

section
variable {A H : Atlas} {R S : Type} [Fintype R] [Fintype S]
  {B : Transitions A R} {C : Transitions H S}

lemma stepJoint (C : Transitions H S) (K : Compacts H.M) (i : H.I) (x : H.X)
    (hx : x ∈ (H.chart i).target) :
    Joint (fun a : step C K => localColumn a.val.val i) x := by
  apply joint_of_jets (u := id) _ hx
  have h : Continuous (id : step C K → step C K) := continuous_id
  simp only [continuous_iInf_rng, continuous_induced_rng] at h
  exact h i

lemma liftColumns (L : tests C →ₗ[ℂ] Columns A R)
    (hz : ∀ f i p, p ∉ (A.chart i).source → L f i p = 0)
    (ht : ∀ f i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
      L f j p = (B i j p).mulVec (L f i p))
    (hs : ∀ K : Compacts H.M, ∃ W : Compacts A.M,
      ∀ f : step C K, ∀ p, p ∉ W → ∀ i, L f.val i p = 0)
    (hj : ∀ (K : Compacts H.M) i x, x ∈ (A.chart i).target →
      Joint (fun f : step C K => localColumn (L f.val) i) x) :
    ∃ T : tests C →L[ℂ] tests B, ∀ f, (T f).val = L f := by
  have hm : ∀ f, L f ∈ tests B := by
    intro f
    obtain ⟨K,hK⟩ := f.property.2.2.2
    obtain ⟨W,hW⟩ := hs K
    exact ⟨hz f, fun i x hx => (hj K i x hx).1.self_of_nhds ⟨f,hK⟩,
      ht f,W,hW ⟨f,hK⟩⟩
  let T := L.codRestrict (tests B) hm
  refine ⟨⟨T,continuousTests T ?_⟩,fun _ => rfl⟩
  intro K
  obtain ⟨W,hW⟩ := hs K
  let v : step C K → step B W := fun f => ⟨T f.val,hW f⟩
  have hv : Continuous v := continuous_step_of_joint (hj K)
  have hi : Continuous (step B W).subtype := by
    rw [continuous_iff_coinduced_le]
    exact le_sInf fun t ht => ht.1 W
  exact hi.comp hv

def rectAction (R S : Type) [Fintype R] [Fintype S] :
    (R → S → ℂ) →L[ℝ] (S → ℂ) →L[ℝ] (R → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => ((Matrix.of m).mulVecLin.toContinuousLinearMap).restrictScalars ℝ
    map_add' := by
      intro m n
      ext v : 1
      exact Matrix.add_mulVec (Matrix.of m) (Matrix.of n) v
    map_smul' := by
      intro c m
      ext v : 1
      exact Matrix.smul_mulVec c (Matrix.of m) v }

theorem transposeAction : TransposeAction.{u} := by
  intro A R S _ _ _ _ B C _ _ m hm
  let L : tests (dualDensity C) →ₗ[ℂ] Columns A R :=
    { toFun := fun f i p => (m i p)ᵀ.mulVec (f.val i p)
      map_add' := by intro f g; funext i p; exact Matrix.mulVec_add _ _ _
      map_smul' := by intro c f; funext i p; exact Matrix.mulVec_smul (m i p)ᵀ c (f.val i p) }
  suffices ∃ T : tests (dualDensity C) →L[ℂ] tests (dualDensity B),
      ∀ f, (T f).val = L f by
    obtain ⟨T,hT⟩ := this
    exact ⟨T,fun f i p => by rw [hT]; rfl, fun _ _ _ _ U => ⟨U.comp T, fun _ => rfl⟩⟩
  apply liftColumns L
  · intro f i p hp
    change (m i p)ᵀ.mulVec (f.val i p) = 0
    rw [f.property.1 i p hp, Matrix.mulVec_zero]
  · intro f i j p hi hj
    change (m j p)ᵀ.mulVec (f.val j p) = _ 
    rw [f.property.2.2.1 i j p hi hj, dualDensity, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hm.1 j i p hj hi,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, dualDensity, Matrix.smul_mulVec]
    rfl
  · exact fun K => ⟨K,fun f p hp i => by
      change (m i p)ᵀ.mulVec (f.val.val i p) = 0
      rw [f.property p hp i, Matrix.mulVec_zero]⟩
  · intro K i x hx
    apply (stepJoint (dualDensity C) K i x hx).weighted (F := id)
      (Eventually.of_forall fun _ => contDiffAt_id)
      (L := fun y => rectAction R S (fun r s => m i ((A.chart i).symm y) s r))
    filter_upwards [(A.chart i).open_target.eventually_mem hx] with y hy
    apply (rectAction R S).contDiff.contDiffAt.comp y
    refine contDiffAt_pi.mpr fun r => contDiffAt_pi.mpr fun s => ?_
    have d := hm.2 i _ ((A.chart i).map_target hy) s r
    rwa [(A.chart i).right_inv hy] at d
end

lemma trivialBundle (A : Atlas) : IsBundle (ManifoldTestsSpec.trivial A) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => one_mul _, fun _ _ _ _ _ _ _ => contDiffAt_const⟩

theorem volume : Volume.{u} := by
  intro A v hp hd ht
  have hb := trivialBundle A
  have hc : IsBundle (density A) := by
    have e : density A = dualDensity (ManifoldTestsSpec.trivial A) := by
      funext i j p
      simp [density,dualDensity,ManifoldTestsSpec.trivial]
    rw [e]
    exact cocycle _ hb
  let w : A.I → A.M → ℂ := fun i p => v i p
  have hn : ∀ i p, p ∈ (A.chart i).source → w i p ≠ 0 :=
    fun i p h => Complex.ofReal_ne_zero.mpr (hp i p h).ne'
  have dw : ∀ i p, p ∈ (A.chart i).source →
      ContDiffAt ℝ ∞ (w i ∘ (A.chart i).symm) (A.chart i p) :=
    fun i p h => Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd i p h)
  let m : A.I → A.M → Matrix Unit Unit ℂ := fun i p => w i p • 1
  let n : A.I → A.M → Matrix Unit Unit ℂ := fun i p => (w i p)⁻¹ • 1
  have hm : Morphism (ManifoldTestsSpec.trivial A) (density A) m := by
    constructor
    · intro i j p hi hj
      simp only [m,w,ManifoldTestsSpec.trivial,density,Matrix.mul_one,Matrix.smul_mul,
        Matrix.one_mul,smul_smul,ht i j p hi hj]
    · intro i p h s r
      exact (dw i p h).mul (contDiffAt_const (c := (1 : Matrix Unit Unit ℂ) s r))
  have hnm : Morphism (density A) (ManifoldTestsSpec.trivial A) n := by
    constructor
    · intro i j p hi hj
      have e : (w j p)⁻¹ * jac A j i p = (w i p)⁻¹ := by
        apply mul_right_cancel₀ (hn i p hi)
        rw [mul_assoc, show jac A j i p * w i p = w j p from (ht i j p hi hj).symm,
          inv_mul_cancel₀ (hn j p hj),inv_mul_cancel₀ (hn i p hi)]
      simp only [n,ManifoldTestsSpec.trivial,density,Matrix.smul_mul,Matrix.one_mul,smul_smul,e]
    · intro i p h s r
      have ne : (w i ∘ (A.chart i).symm) (A.chart i p) ≠ 0 := by
        rw [Function.comp_apply,(A.chart i).left_inv h]
        exact hn i p h
      exact ((dw i p h).inv ne).mul (contDiffAt_const (c := (1 : Matrix Unit Unit ℂ) s r))
  obtain ⟨L,hL,_⟩ := transposeAction.{u} _ _ hb hc m hm
  obtain ⟨N,hN,_⟩ := transposeAction.{u} _ _ hc hb n hnm
  simp only [m,n,Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mulVec,
    Matrix.one_mulVec] at hL hN
  have l : Function.LeftInverse N L := by
    intro f
    apply Subtype.ext
    funext i p
    rw [hN,hL]
    by_cases h : p ∈ (A.chart i).source
    · exact inv_smul_smul₀ (hn i p h) _
    · simp [f.property.1 i p h]
  have r : Function.RightInverse N L := by
    intro f
    apply Subtype.ext
    funext i p
    rw [hL,hN]
    by_cases h : p ∈ (A.chart i).source
    · exact smul_inv_smul₀ (hn i p h) _
    · simp [f.property.1 i p h]
  refine ⟨hc, { L.toLinearMap with
    invFun := N
    left_inv := l
    right_inv := r
    continuous_toFun := L.continuous
    continuous_invFun := N.continuous }, hL,hN, ?_⟩
  intro E _ _ _
  refine ⟨⟨fun T => T.comp L, fun T => T.comp N, ?_, ?_⟩, fun _ _ => rfl,fun _ _ => rfl⟩
  · intro T
    ext f
    exact congrArg T (r f)
  · intro T
    ext f
    exact congrArg T (l f)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {B C D : Charts X} {F : B.M ≃ₜ C.M} {G : C.M ≃ₜ D.M}
  {i : B.I} {j : C.I} {k : D.I} {p : B.M}

omit [FiniteDimensional ℝ X] in
lemma smoothId (B : Charts X) : Smooth (Homeomorph.refl B.M) :=
  fun i j p hi hj => B.smooth i j p hi hj

omit [FiniteDimensional ℝ X] in
lemma chain (hf : Smooth F) (hg : Smooth G)
    (hi : p ∈ (B.chart i).source) (hj : F p ∈ (C.chart j).source)
    (hk : G (F p) ∈ (D.chart k).source) :
    ContDiffAt ℝ ∞ (coord (F.trans G) i k) (B.chart i p) ∧
    J G j k (F p) * J F i j p = J (F.trans G) i k p := by
  have h := hf i j p hi hj
  have d := hg j k (F p) hj hk
  have e : coord F i j (B.chart i p) = C.chart j (F p) :=
    congrArg (fun q => C.chart j (F q)) ((B.chart i).left_inv hi)
  have he : coord G j k ∘ coord F i j =ᶠ[𝓝 (B.chart i p)] coord (F.trans G) i k := by
    have ht := F.continuous.continuousAt.comp ((B.chart i).continuousAt_symm
      ((B.chart i).map_source hi))
    filter_upwards [ht.preimage_mem_nhds ((C.chart j).open_source.mem_nhds
      (show (F ∘ (B.chart i).symm) (B.chart i p) ∈ (C.chart j).source by
        rwa [Function.comp_apply,(B.chart i).left_inv hi]))] with x hx
    exact congrArg (fun q => D.chart k (G q)) ((C.chart j).left_inv hx)
  rw [← e] at d
  refine ⟨(d.comp _ h).congr_of_eventuallyEq he.symm,?_⟩
  have hd := fderiv_comp (B.chart i p) (g := coord G j k) (f := coord F i j)
    (d.differentiableAt (by simp)) (h.differentiableAt (by simp))
  rw [he.fderiv_eq,e] at hd
  unfold J
  rw [hd, ← Complex.ofReal_mul, ← abs_mul]
  exact congrArg (fun z : ℝ => (↑|z| : ℂ)) (LinearMap.det_comp _ _).symm

omit [FiniteDimensional ℝ X] in
lemma smoothTrans (hf : Smooth F) (hg : Smooth G) : Smooth (F.trans G) := by
  intro i k p hi hk
  obtain ⟨j,hj⟩ := C.cover (F p)
  exact (chain hf hg hi hj hk).1

lemma smoothJ (hf : Smooth F) (hr : Smooth F.symm)
    (hi : p ∈ (B.chart i).source) (hj : F p ∈ (C.chart j).source) :
    ContDiffAt ℝ ∞ (fun x => J F i j ((B.chart i).symm x)) (B.chart i p) := by
  have hn : LinearMap.det (fderiv ℝ (coord F i j) (B.chart i p)).toLinearMap ≠ 0 := by
    intro hz
    have h := (chain hf hr hi hj (i := i) (k := i) (by rwa [Homeomorph.symm_apply_apply])).2
    have e : F.trans F.symm = Homeomorph.refl B.M := by ext; simp
    rw [e,show J (Homeomorph.refl B.M) i i p = 1 from jac_self (A := atlas B) (i := i) hi] at h
    simp [J,hz] at h
  have hd := (smoothDet ((hf i j p hi hj).fderiv_right (m := ∞) (by simp))).abs hn
  apply (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hd).congr_of_eventuallyEq
  filter_upwards [(B.chart i).open_target.mem_nhds ((B.chart i).map_source hi)] with x hx
  rw [J,(B.chart i).right_inv hx]
  rfl

lemma densChange (f : Dens B) {a b : B.I} (ha : p ∈ (B.chart a).source)
    (hb : p ∈ (B.chart b).source) :
    f.val a p = J (Homeomorph.refl B.M) a b p • f.val b p := by
  rw [f.property.2.2.1 b a p hb ha,dualDensity,ManifoldTestsSpec.trivial,
    Matrix.transpose_one,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

lemma pullUnique {L N : Dens C →L[ℂ] Dens B}
    (hL : PullDensity F L) (hN : PullDensity F N) : L = N := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  funext i p
  by_cases hi : p ∈ (B.chart i).source
  · obtain ⟨j,hj⟩ := C.cover (F p)
    rw [hL f i j p hi hj,hN f i j p hi hj]
  · rw [(L f).property.1 i p hi,(N f).property.1 i p hi]

lemma pullExists (hf : Smooth F) (hr : Smooth F.symm) : ∃! L, PullDensity F L := by
  classical
  choose a ha using C.cover
  let L : Dens C →ₗ[ℂ] Columns (atlas B) Unit :=
    { toFun := fun f i p => if p ∈ (B.chart i).source then
        J F i (a (F p)) p • f.val (a (F p)) (F p) else 0
      map_add' := by
        intro f g
        funext i p
        simp only [Pi.add_apply,Submodule.coe_add]
        split <;> simp [smul_add]
      map_smul' := by
        intro c f
        funext i p
        simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply]
        split
        · exact smul_comm _ _ _
        · exact (smul_zero _).symm }
  have hz : ∀ f i p, p ∉ (B.chart i).source → L f i p = 0 := fun _ _ _ h => ite_eq_right h
  have e : ∀ f i j p, p ∈ (B.chart i).source → F p ∈ (C.chart j).source →
      L f i p = J F i j p • f.val j (F p) := by
    intro f i j p hi hj
    have h : L f i p = J F i (a (F p)) p • f.val (a (F p)) (F p) := ite_eq_left hi
    rw [h,densChange f (ha (F p)) hj,smul_smul,mul_comm,
      (chain hf (smoothId C) hi (ha (F p)) (k := j) hj).2]
    rfl
  suffices ∃ T : Dens C →L[ℂ] Dens B, ∀ f, (T f).val = L f by
    obtain ⟨T,hT⟩ := this
    have h : PullDensity F T := fun f i j p hi hj => by rw [hT]; exact e f i j p hi hj
    exact ⟨T,h,fun _ ht => pullUnique ht h⟩
  apply liftColumns (B := dualDensity (ManifoldTestsSpec.trivial (atlas B)))
    (C := dualDensity (ManifoldTestsSpec.trivial (atlas C))) L hz
  · intro f i b p hi hb
    obtain ⟨j,hj⟩ := C.cover (F p)
    rw [e f i j p hi hj,e f b j p hb hj,dualDensity,ManifoldTestsSpec.trivial,
      Matrix.transpose_one,Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,mul_comm]
    exact congrArg (fun z : ℂ => z • f.val j (F p))
      (chain (smoothId B) hf (i := b) (j := i) (k := j) hb hi hj).2.symm
  · intro K
    refine ⟨⟨F ⁻¹' (K : Set C.M), F.isCompact_preimage.mpr K.isCompact⟩,?_⟩
    intro f p hp i
    by_cases hi : p ∈ (B.chart i).source
    · rw [e _ _ _ _ hi (ha (F p)),f.property (F p) hp,smul_zero]
    · exact hz _ _ _ hi
  · intro K i x hx
    obtain ⟨j,hj⟩ := C.cover (F ((B.chart i).symm x))
    have hO : ∀ᶠ y in 𝓝 x, y ∈ (B.chart i).target ∧
        F ((B.chart i).symm y) ∈ (C.chart j).source :=
      ((B.chart i).open_target.eventually_mem hx).and
        ((F.continuous.continuousAt.comp ((B.chart i).continuousAt_symm hx)).eventually
          ((C.chart j).open_source.eventually_mem hj))
    have d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (coord F i j) y := by
      filter_upwards [hO] with y hy
      have h := hf i j _ ((B.chart i).map_target hy.1) hy.2
      rwa [(B.chart i).right_inv hy.1] at h
    let W := fun y => J F i j ((B.chart i).symm y) • ContinuousLinearMap.id ℝ (Unit → ℂ)
    have dw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ W y := by
      filter_upwards [hO] with y hy
      have h := smoothJ hf hr ((B.chart i).map_target hy.1) hy.2
      rw [(B.chart i).right_inv hy.1] at h
      exact h.smul contDiffAt_const
    have t := stepJoint (dualDensity (ManifoldTestsSpec.trivial (atlas C))) K j
      (coord F i j x) ((C.chart j).map_source hj)
    let : TopologicalSpace (step (dualDensity (ManifoldTestsSpec.trivial (atlas C))) K) :=
      stepTopology _ K
    apply (t.weighted d dw).congr
    filter_upwards [hO] with y hy f
    change L f.val i ((B.chart i).symm y) = J F i j ((B.chart i).symm y) •
      f.val.val j ((C.chart j).symm (C.chart j (F ((B.chart i).symm y))))
    rw [(C.chart j).left_inv hy.2]
    exact e _ _ _ _ ((B.chart i).map_target hy.1) hy.2

theorem pullback : Pullback.{u} := by
  intro X _ _ _ B C D F hf hr
  refine ⟨pullExists hf hr,?_,fun f i j p hi hj => densChange f hi hj⟩
  intro L hL G hg hs N hN
  have h : PullDensity (F.trans G) (L.comp N) := by
    intro f i k p hi hk
    obtain ⟨j,hj⟩ := C.cover (F p)
    rw [ContinuousLinearMap.comp_apply,hL _ i j p hi hj,hN f j k (F p) hj hk,
      smul_smul,mul_comm,(chain hf hg hi hj hk).2]
    rfl
  refine ⟨smoothTrans hf hg,smoothTrans hs hr,h,?_⟩
  intro P hP E _ _ _ T
  rw [pullUnique hP h]
  rfl

theorem composition : Composition := by
  intro X _ _ _ _ _ μ _ B C F hf _ L hL u T hT i j f hj hi
  let g := coord F i j
  have zero : ∀ p, (∀ k, f.val k (F p) = 0) → ∀ k, (L f).val k p = 0 := by
    intro p h k
    by_cases hk : p ∈ (B.chart k).source
    · obtain ⟨a,ha⟩ := C.cover (F p)
      rw [hL f k a p hk ha,h a,smul_zero]
    · exact (L f).property.1 k p hk
  have d : ∀ x ∈ g.source, HasFDerivAt g (fderiv ℝ g x) x := by
    intro x hx
    have h := hf i j _ ((B.chart i).map_target hx.1) hx.2
    rw [(B.chart i).right_inv (show x ∈ (B.chart i).target from hx.1)] at h
    exact (h.differentiableAt (by simp)).hasFDerivAt
  have sub : g.source ⊆ (B.chart i).target := fun _ h => h.1
  have tar : g.target ⊆ (C.chart j).target := fun _ h => h.1
  rw [ContinuousLinearMap.comp_apply,hT i _ (fun p hp => zero p (hi p hp)),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (B.chart i).open_target.measurableSet sub,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (C.chart j).open_target.measurableSet tar,
    integral_target_eq_integral_abs_det_fderiv_smul μ d]
  · apply setIntegral_congr_fun g.open_source.measurableSet
    intro x hx
    have hx' := sub hx
    have hy : F ((B.chart i).symm x) ∈ (C.chart j).source := hx.2
    change (L f).val i ((B.chart i).symm x) () * u ((B.chart i).symm x) = |(fderiv ℝ g x).det| •
      (f.val j ((C.chart j).symm (C.chart j (F ((B.chart i).symm x)))) () *
       u (F.symm ((C.chart j).symm (C.chart j (F ((B.chart i).symm x))))))
    rw [(C.chart j).left_inv hy,Homeomorph.symm_apply_apply,
      hL _ i j _ ((B.chart i).map_target hx') hy,Pi.smul_apply,smul_mul_assoc,
      J,(B.chart i).right_inv hx',Complex.coe_smul]
  · intro y hy
    have hn : F.symm ((C.chart j).symm y) ∉ (B.chart i).source :=
      fun h => hy.2 ⟨hy.1,h⟩
    have z := hi _ hn j
    rw [Homeomorph.apply_symm_apply] at z
    rw [z,Pi.zero_apply,zero_mul]
  · intro x hx
    have hn : F ((B.chart i).symm x) ∉ (C.chart j).source :=
      fun h => hx.2 ⟨hx.1,h⟩
    rw [zero _ (hj _ hn) i,Pi.zero_apply,zero_mul]

end JointAnalysis.AN11.D01_03
