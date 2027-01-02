import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddMovieExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleImmersion

noncomputable section
namespace IndexGeometry.TOP08.OddMovieExtension
open IndexGeometry.TOP08.Geometry Quadratic FramedSumSpec P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec OddCoreUniquenessSpec
open GEO12 IntersectionSpec OddMovieExtensionSpec MiddleImmersion
open scoped Manifold ContDiff unitInterval
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

section
open Module Set
variable {B D U W : Type} [TopologicalSpace B] [CompactSpace B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma extendInj {A : Set B} (hA : IsClosed A) (e : B → D) (he : Topology.IsEmbedding e)
    (f : B → U →L[ℝ] W) (cf : ContinuousOn f A)
    (hi : ∀ x ∈ A, Function.Injective (f x))
    (hd : finrank ℝ D + finrank ℝ U ≤ finrank ℝ W) :
    ∃ g : B → U →L[ℝ] W, Continuous g ∧ (∀ x, Function.Injective (g x)) ∧ EqOn g f A := by
  let a := (Module.finBasis ℝ U).equivFun.toContinuousLinearEquiv
  let b := (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv
  let t := a.arrowCongr b
  obtain ⟨g,hg,h⟩ := Extension.extendMap hA e he
    ⟨fun x => t (f x.val),t.continuous.comp cf.domRestrict⟩
    (fun x => b.injective.comp ((hi x.val x.property).comp a.symm.injective)) hd
  refine ⟨fun x => t.symm (g x),t.symm.continuous.comp g.continuous,
    fun x => b.symm.injective.comp ((hg x).comp a.injective),?_⟩
  intro x hx
  change t.symm (g x) = _
  rw [show g x = t (f x) from h ⟨x,hx⟩]
  exact t.symm_apply_apply _

lemma connect (a b : U →L[ℝ] W) (ha : Function.Injective a) (hb : Function.Injective b)
    (hd : finrank ℝ U < finrank ℝ W) :
    ∃ g : I → U →L[ℝ] W, Continuous g ∧ (∀ x, Function.Injective (g x)) ∧
      g 0 = a ∧ g 1 = b := by
  let f := fun t : I => if t = 0 then a else b
  have h0 : f 0 = a := ite_eq_left rfl
  have h1 : f 1 = b := ite_eq_right one_ne_zero
  have fin : ({0,1} : Set I).Finite := by simp
  obtain ⟨g,cg,hg,h⟩ := extendInj fin.isClosed
    Subtype.val Topology.IsEmbedding.subtypeVal f
    (fin.continuousOn f)
    (by intro x _; unfold f; split <;> assumption) (by simp; omega)
  exact ⟨g,cg,hg,(h (by simp : (0:I) ∈ ({0,1} : Set I))).trans h0,
    (h (by simp : (1:I) ∈ ({0,1} : Set I))).trans h1⟩

/-- Cancel a moving block of extra columns, fixing both ends. -/
lemma align [T2Space B] (e : I × I × B → D) (he : Topology.IsEmbedding e)
    (a b : I × B → U →L[ℝ] W) (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ x, Function.Injective (a x)) (hb : ∀ x, Function.Injective (b x))
    (same : EqOn a b (Extension.ends B)) (hd : finrank ℝ D + finrank ℝ U ≤ finrank ℝ W) :
    ∃ G : I × B → W →L[ℝ] W, Continuous G ∧ (∀ x, Function.Injective (G x)) ∧
      (∀ x v, G x (a x v) = b x v) ∧ ∀ x ∈ Extension.ends B, G x = 1 := by
  let Z := Extension.ends B
  let A := Extension.horn Z
  let T : Set (I × I × B) := {p | p.1 = 1}
  have hA : IsClosed A := Extension.hornClosed (Extension.endsClosed B)
  have hT : IsClosed T := isClosed_eq continuous_fst continuous_const
  let f := fun p : I × I × B => if p.1 = 1 then b p.2 else a p.2
  have low (p) (hp : p ∈ A) : f p = a p.2 := by
    unfold f
    split
    · rename_i h
      exact (same (hp.resolve_left (h.symm ▸ one_ne_zero : p.1 ≠ 0))).symm
    · rfl
  have high (p) (hp : p ∈ T) : f p = b p.2 := ite_eq_left hp
  obtain ⟨g,cg,hg,h⟩ := extendInj (hA.union hT) e he f
    (((ca.comp continuous_snd).continuousOn.congr low).union_of_isClosed
      ((cb.comp continuous_snd).continuousOn.congr high) hA hT)
    (by intro p _; unfold f; split; exact hb _; exact ha _) hd
  obtain ⟨G,cG,_,hG⟩ := Motion.liftTail g cg hg
  have bot (x) : g (0,x) = a x :=
    (h (Or.inl (Or.inl rfl) : (0,x) ∈ A ∪ T)).trans (low _ (Or.inl rfl))
  refine ⟨fun x => G (1,x),cG.comp (continuous_const.prodMk continuous_id),
    fun x => (Motion.equiv _ (hG 1 x).1).injective,?_,?_⟩
  · intro x v
    rw [← bot,(hG 1 x).2.1,h (Or.inr rfl : (1,x) ∈ A ∪ T),high _ rfl]
  · intro x hx
    apply (hG 1 x).2.2
    intro s
    exact ((h (Or.inl (Or.inr hx) : (s,x) ∈ A ∪ T)).trans (low _ (Or.inr hx))).trans
      (bot x).symm
end

open NormalSpec (derivative) in
open Bundle in
lemma inverseContinuous {B : Type} [TopologicalSpace B] {M : Space} {r d : ℕ}
    {f : M → E d} (hf : TOP05.BordismSpec.Embedded M f)
    {u : B → M} (cu : Continuous u)
    (N : B → E r →ₗ[ℝ] E d) (cn : Continuous fun x => (N x).toContinuousLinearMap)
    (L : ∀ x, (Tangent M (u x) × E r) ≃ₗ[ℝ] E d)
    (hl : ∀ x v w, L x (v,w) = NormalSpec.derivative M f (u x) v + N x w)
    (a : B → E d) (ca : Continuous a) :
    Continuous (fun x => (⟨u x,((L x).symm (a x)).1⟩ : TangentBundle M.model M)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let t := trivializationAt (E M.dim) (TangentSpace M.model) (u x)
  let U := u ⁻¹' t.baseSet
  apply ContinuousOn.continuousAt _ ((t.open_baseSet.preimage cu).mem_nhds
    (show x ∈ U from FiberBundle.mem_baseSet_trivializationAt (E M.dim) (TangentSpace M.model) (u x)))
  rw [continuousOn_iff_continuous_domRestrict]
  let J (y : U) := (t.continuousLinearEquivAt ℝ (u y.val) y.property).symm
  let G (y : U) := ((J y).prodCongr (ContinuousLinearEquiv.refl ℝ (E r))).trans
    (L y.val).toContinuousLinearEquiv
  have cy : Continuous fun y : U => u y.val := cu.comp continuous_subtype_val
  have lift (v : U → E M.dim) (cv : Continuous v) :
      Continuous fun y : U => (⟨u y.val,J y (v y)⟩ : TangentBundle M.model M) := by
    apply (t.continuousOn_symm.comp_continuous (cy.prodMk cv)
      (fun y => ⟨y.property,trivial⟩)).congr
    intro y
    dsimp [J]
    rw [Trivialization.symm_continuousLinearEquivAt_eq,Trivialization.symmL_apply _ y.property]
  have cg : Continuous fun y => (G y).toContinuousLinearMap := by
    apply continuous_clm_apply.mpr
    intro v
    apply ((((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E d)).continuous.snd.comp
      (hf.1.continuous_tangentMap (by simp))).comp (lift (fun _ => v.1) continuous_const)).add
      ((cn.comp continuous_subtype_val).clm_apply (continuous_const (y := v.2)))).congr
    intro y
    exact (hl y.val (J y v.1) v.2).symm
  have ci : Continuous fun y => (G y).symm.toContinuousLinearMap := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have c := (contDiffAt_map_inverse (n := 1) (G y)).continuousAt.comp
      (f := fun w => (G w).toContinuousLinearMap) cg.continuousAt
    simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using c
  apply (lift _ (ci.clm_apply (ca.comp continuous_subtype_val)).fst).congr
  intro y
  change (⟨_,J y ((J y).symm _)⟩ : TangentBundle M.model M) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

variable {P M : Space} {S : Sphere P} {r d : ℕ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

abbrev InSpace (k r : ℕ) (Z : Type) := E (k+1) × E r × Z
abbrev OutSpace (d : ℕ) (Z : Type) := E d × ℝ × Z

def extra (S : Sphere P) (x : P) : (ℝ × E r × Z) →ₗ[ℝ] InSpace P.dim r Z where
  toFun p := (p.1 • S.radial x,p.2)
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

def target (N : E r →ₗ[ℝ] E d) : (ℝ × E r × Z) →ₗ[ℝ] OutSpace d Z where
  toFun p := (N p.2.1,p.1,p.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def source (S : Sphere P) (x : P) : Tangent P x →ₗ[ℝ] InSpace P.dim r Z where
  toFun v := (NormalSpec.derivative P S.radial x v,0,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma cancel (S : Sphere P) (pol : ∀ x, Function.Injective (FramedCollar.polar S x))
    {f : M → E d} (hf : TOP05.BordismSpec.Embedded M f)
    (u : I × P → M) (cu : Continuous u)
    (N : I × P → E r →ₗ[ℝ] E d) (cn : Continuous fun x => (N x).toContinuousLinearMap)
    (hn : ∀ x, Function.Injective (N x)) (hd : P.dim+3+r ≤ d)
    (L : ∀ x, (Tangent M (u x) × E r) ≃ₗ[ℝ] E d)
    (hl : ∀ x v w, L x (v,w) = NormalSpec.derivative M f (u x) v + N x w)
    (J : I × P → InSpace P.dim r Z →L[ℝ] OutSpace d Z)
    (cj : Continuous J) (hj : ∀ x, Function.Injective (J x))
    (he : ∀ p ∈ Extension.ends P, ∀ w, J p (extra S p.2 w) = target (N p) w)
    (ht : ∀ p ∈ Extension.ends P, ∀ v, J p (source S p.2 v) =
      (NormalSpec.derivative M f (u p) (mfderiv P.model M.model (fun y => u (p.1,y)) p.2 v),0,0)) :
    Spatial u := by
  let : CompactSpace P := S.closed.1
  let a (p : I × P) := (J p).comp (extra S p.2).toContinuousLinearMap
  let b (p : I × P) := (target (Z := Z) (N p)).toContinuousLinearMap
  have ca : Continuous a := by
    apply continuous_clm_apply.mpr
    intro v
    exact cj.clm_apply (((S.smooth.continuous.comp continuous_snd).const_smul v.1).prodMk
      (continuous_const (y := v.2)))
  have cb : Continuous b := by
    apply continuous_clm_apply.mpr
    intro v
    exact (cn.clm_apply (continuous_const (y := v.2.1))).prodMk continuous_const
  have ha (p) : Function.Injective (a p) := by
    intro v w e
    have eq := hj p e
    have es := congrArg Prod.snd eq
    refine Prod.ext ?_ es
    have hp : FramedCollar.polar S p.2 (0,v.1) = FramedCollar.polar S p.2 (0,w.1) := by
      simpa [FramedCollar.polar] using (show v.1 • S.radial p.2 = w.1 • S.radial p.2 from
        congrArg Prod.fst eq)
    exact congrArg Prod.snd (pol _ hp)
  have hb (p) : Function.Injective (b p) := by
    intro v w e
    exact Prod.ext (congrArg (fun y => y.2.1) e)
      (Prod.ext (hn _ (congrArg Prod.fst e)) (congrArg (fun y => y.2.2) e))
  have emb := Topology.IsEmbedding.subtypeVal (p := fun t : ℝ => t ∈ Set.Icc 0 1)
  obtain ⟨G,cg,hg,ag,fix⟩ := align _ (emb.prodMap (emb.prodMap S.emb)) a b ca cb ha hb
    (fun p hp => ContinuousLinearMap.ext (he p hp)) (by
      simp [OutSpace,E,Module.finrank_prod]; omega)
  let K p := (G p).comp ((J p).comp (source S p.2).toContinuousLinearMap)
  let D p := ((LinearMap.fst ℝ _ _).comp ((L p).symm.toLinearMap.comp
    ((LinearMap.fst ℝ _ _).comp (K p).toLinearMap))).toContinuousLinearMap
  refine ⟨fun t x => D (t,x),?_,?_,?_⟩
  · intro t x
    let p := (t,x)
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    let q := K p v
    let w := (L p).symm q.1
    have hw : w.1 = 0 := hv
    have eq : q.1 = N p w.2 := by
      have aux := hl p w.1 w.2
      rw [show (w.1,w.2) = w from rfl,hw,map_zero,zero_add] at aux
      exact ((L p).apply_symm_apply q.1).symm.trans aux
    let z := (q.2.1,w.2,q.2.2)
    have eq' : G p (J p (source S x v)) = G p (a p z) := by
      rw [ag]
      exact Prod.ext eq rfl
    have e := hj p (hg p eq')
    have hp : FramedCollar.polar S x (v,0) = FramedCollar.polar S x (0,z.1) := by
      simpa [FramedCollar.polar] using (show NormalSpec.derivative P S.radial x v =
        z.1 • S.radial x from congrArg Prod.fst e)
    exact congrArg Prod.fst (pol _ hp)
  · let π : I × TangentBundle P.model P → I × P := fun p => (p.1,p.2.1)
    have cp : Continuous π := continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)
    have cs : Continuous fun p : I × TangentBundle P.model P =>
        source (r := r) (Z := Z) S p.2.1 p.2.2 :=
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E (P.dim+1))).continuous.snd.comp
        (S.smooth.continuous_tangentMap (by simp))).comp continuous_snd).prodMk continuous_const
    exact inverseContinuous hf (cu.comp cp) (N ∘ π) (cn.comp cp) (fun y => L (π y))
      (fun y => hl (π y)) _ ((cg.comp cp).clm_apply ((cj.comp cp).clm_apply cs)).fst
  · intro t h x
    apply ContinuousLinearMap.ext
    intro v
    change ((L (t,x)).symm (G (t,x) (J (t,x) (source S x v))).1).1 = _
    rw [fix _ h]
    change ((L (t,x)).symm (J (t,x) (source S (t,x).2 v)).1).1 = _
    rw [ht _ h]
    have eq (w) : (L (t,x)).symm (NormalSpec.derivative M f (u (t,x)) w) = (w,0) := by
      apply (L (t,x)).injective
      rw [LinearEquiv.apply_symm_apply,hl,map_zero,add_zero]
    exact congrArg Prod.fst (eq _)

def resize {i j : ℕ} (e : i = j) : E (i+1) ≃ₗ[ℝ] E (j+1) := e ▸ LinearEquiv.refl ℝ _

lemma resize_apply {i j : ℕ} (e : i = j) (v : E (i+1)) :
    resize e v = radialTransport e v := by subst j; rfl

variable {k : ℕ} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {R : NormalMapSpec.Representative (2*k) A} {b : R.M}
  {F : MiddleSpec.Family R (I × P)} {Q : Space} {U : Sphere Q}
  {h : Q.dim + Q.dim = R.M.dim}

abbrev Frames (F : MiddleSpec.Family R (I × P)) (r : ℕ) :=
  MiddleSpec.Triv R F r (fun x y => x.1 = y.1)

def EndPath (S : Sphere P) (T : Frames F r) (t : I) (Z : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Prop :=
  ∃ J : I × P → InSpace P.dim r Z →L[ℝ] OutSpace R.b.ambient Z,
    Continuous J ∧ (∀ p, Function.Injective (J p)) ∧
    (∀ x y, J (0,x) = J (0,y)) ∧
    (∀ x w, J (1,x) (extra S x w) = target (T.tail (t,x)) w) ∧
    ∀ x v, J (1,x) (source S x v) =
      (NormalSpec.derivative R.M R.b.emb (F.u (t,x))
        (mfderiv P.model R.M.model (fun y => F.u (t,y)) x v),0,0)

lemma basisMove (D : TOP05.PlaneBundle ℝ X) {x y : X} (e : x = y)
    (a : Module.Basis (Fin r) ℝ (D.Fiber x)) :
    ∃ l : E r ≃ₗ[ℝ] D.Fiber y, ∀ i,
      HEq (l (Pi.single i 1)) (a i) ∧ D.point y (l (Pi.single i 1)) = D.point x (a i) := by
  subst y
  refine ⟨a.equivFun.symm,fun i => ?_⟩
  rw [Basis.equivFun_symm_single]
  exact ⟨HEq.rfl,rfl⟩

lemma columnsCont {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Y → E r →ₗ[ℝ] W) (hf : ∀ i, Continuous fun y => f y (Pi.single i 1)) (w : E r) :
    Continuous fun y => f y w := by
  let b := Pi.basisFun ℝ (Fin r)
  have eq : (fun y => f y w) = fun y => ∑ i, b.repr w i • f y (Pi.single i 1) := by
    funext y
    conv => lhs; arg 2; rw [← b.sum_repr w]
    simp only [map_sum,map_smul,b,Pi.basisFun_apply]
  rw [eq]
  exact continuous_finsetSum _ fun i _ => (hf i).const_smul _

lemma zeroCont (D : TOP05.PlaneBundle ℝ X) : Continuous fun x => D.point x 0 := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := D.rank x
  let U := {y | D.rank y = i}
  have ho : IsOpen U := (isOpen_discrete ({i} : Set ℕ)).preimage D.rank.continuous
  apply ContinuousOn.continuousAt _ (ho.mem_nhds (show x ∈ U from rfl))
  rw [continuousOn_iff_continuous_domRestrict]
  have aux (n : ℕ) : Continuous fun y : TOP05.Level D.rank n => D.point y.val 0 := by
    apply ((continuous_sigmaMk («σ» := fun m => (D.part m).Total) (i := n)).comp
      (show Continuous (Bundle.zeroSection (D.part n).F (D.part n).E) from Bundle.Trivialization.continuous_zeroSection ℝ)).congr
    rintro ⟨y,hy⟩
    subst n
    rfl
  exact aux i

lemma endpoint (S : Sphere P) (T : Frames F r) (t : I) (a : Sheet U R b h)
    (e : P.dim = Q.dim) (j : P → Q) (cj : ContMDiff P.model Q.model ∞ j)
    (rad : ∀ x, U.radial (j x) = radialTransport e (S.radial x))
    (atEnd : ∀ x, F.u (t,x) = baseMap a.lift (j x))
    (p : C(I × P, Disk Q.dim)) (p0 : ∀ x y, p (0,x) = p (0,y))
    (p1 : ∀ x, p (1,x) = U.rim (j x))
    (fill : ∀ q : I × P, F.disk (q.1,t,q.2) = a.fill (p q)) :
    ∃ n : ℕ, ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      (m : ℕ), (Z ≃ₗ[ℝ] (E n × E m)) → EndPath S T t Z := by
  obtain ⟨n,H,cH,matchH⟩ := a.extension
  refine ⟨n,?_⟩
  intro Z _ _ _ m l
  let D := NormalSpec.stabilized A R.b.extra
  let q (z : I × P) := (z.1,t,z.2)
  choose B hb using fun z => basisMove D (fill z) (T.basis (q z))
  let J (z : I × P) : InSpace P.dim r Z →ₗ[ℝ] OutSpace R.b.ambient Z :=
    { toFun := fun v =>
        let w := H (p z) (resize e v.1,0,B z v.2.1,(l v.2.2).1)
        (w.1,w.2.1,l.symm (w.2.2,(l v.2.2).2))
      map_add' := by
        intro v w
        simp only [Prod.fst_add,Prod.snd_add,map_add]
        rw [show (resize e v.1 + resize e w.1,(0 : E Q.dim), B z v.2.1 + B z w.2.1,
          (l v.2.2).1 + (l w.2.2).1) = (resize e v.1,0,B z v.2.1,(l v.2.2).1) +
          (resize e w.1,0,B z w.2.1,(l w.2.2).1) by simp [Prod.mk_add_mk],map_add]
        simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
        rw [← map_add l.symm]
        rfl
      map_smul' := by
        intro c v
        simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,map_smul]
        rw [show (c • resize e v.1,(0 : E Q.dim), c • B z v.2.1,c • (l v.2.2).1) =
          c • (resize e v.1,(0 : E Q.dim),B z v.2.1,(l v.2.2).1) by simp]
        rw [map_smul]
        simp only [Prod.smul_fst,Prod.smul_snd,Prod.smul_mk]
        rw [← map_smul l.symm]
        rfl }
  have eval (z : I × P) (v : InSpace P.dim r Z) :
      J z v = let w := H (p z) (resize e v.1,0,B z v.2.1,(l v.2.2).1)
              (w.1,w.2.1,l.symm (w.2.2,(l v.2.2).2)) := rfl
  have rim (x : P) (v : Tangent Q (j x)) (s : ℝ) (w : E r) (u : E n) :
      H (p (1,x)) (NormalSpec.derivative Q U.radial (j x) v + s • U.radial (j x),0,
        B (1,x) w,u) =
      (NormalSpec.derivative R.M R.b.emb (baseMap a.lift (j x))
        (derivative a.lift (j x) v) + T.tail (t,x) w,s,u) := by
    let y := baseMap a.lift (j x)
    have aux (z : Disk Q.dim) (C : E r ≃ₗ[ℝ] D.Fiber (a.fill z))
        (hz : z = U.rim (j x)) (hc : ∀ i, HEq (C (Pi.single i 1)) (T.basis (1,t,x) i)) :
        H z (NormalSpec.derivative Q U.radial (j x) v + s • U.radial (j x),0,C w,u) =
        (NormalSpec.derivative R.M R.b.emb y (derivative a.lift (j x) v) +
          T.tail (t,x) w,s,u) := by
      subst z
      obtain ⟨G,hG⟩ : ∃ G : E r ≃ₗ[ℝ] D.Fiber (R.f y), ∀ w, HEq (C w) (G w) := by
        rw [show R.f y = a.fill (U.rim (j x)) from (a.edge _).symm]
        exact ⟨C,fun _ => HEq.rfl⟩
      let W := G.trans (R.b.iso y).symm
      have tails : T.tail (t,x) = (NormalSpec.normal R.M R.b.emb y).subtype.comp W.toLinearMap := by
        apply (Pi.basisFun ℝ (Fin r)).ext
        intro i
        obtain ⟨o,ho,eo⟩ := T.matchRim (t,x) i
        rw [Pi.basisFun_apply,eo]
        have et : F.u (t,x) = y := atEnd x
        generalize F.u (t,x) = y' at o ho et ⊢
        subst y'
        rw [eq_of_heq (ho.trans ((hc i).symm.trans (hG _)))]
        rfl
      have hh := matchH (j x) v s 0 (W w) u (C w) (by
        change HEq _ (R.b.iso y ((R.b.iso y).symm (G w)))
        rw [LinearEquiv.apply_symm_apply]
        exact hG _)
      rw [tails]
      simpa [y] using hh
    exact aux _ _ (p1 x) (fun i => (hb _ i).1)
  refine ⟨fun z => (J z).toContinuousLinearMap,?_,?_,?_,?_,?_⟩
  · apply continuous_clm_apply.mpr
    intro v
    let L z : E r →ₗ[ℝ] OutSpace R.b.ambient (E n) :=
      (H (p z)).toLinearMap.comp ((0 : E r →ₗ[ℝ] E (Q.dim+1)).prod
        ((0 : E r →ₗ[ℝ] E Q.dim).prod ((B z).toLinearMap.prod 0)))
    have cb (i : Fin r) : Continuous fun z => L z (Pi.single i 1) := by
      have cc : Continuous fun z => D.point (a.fill (p z)) (B z (Pi.single i 1)) :=
        ((T.cont i).comp (show Continuous q by unfold q; fun_prop)).congr fun z => (hb z i).2.symm
      exact cH _ p _ cc 0 0 0
    have cz : Continuous fun z => D.point (a.fill (p z)) 0 := by
      exact (zeroCont D).comp (a.fill.continuous.comp p.continuous)
    have ch := (cH _ p _ cz (.const _ (resize e v.1)) 0 (.const _ (l v.2.2).1)).add
      (columnsCont L cb v.2.1)
    have ch' : Continuous fun z => H (p z) (resize e v.1,0,B z v.2.1,(l v.2.2).1) := by
      apply ch.congr
      intro z
      change H _ (resize e v.1,0,0,(l v.2.2).1) + H _ (0,0,B z v.2.1,0) = _
      rw [← map_add]
      simp
    exact ch'.fst.prodMk (ch'.snd.fst.prodMk
      (l.symm.toContinuousLinearEquiv.continuous.comp (ch'.snd.snd.prodMk continuous_const)))
  · intro z
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    let w := H (p z) (resize e v.1,0,B z v.2.1,(l v.2.2).1)
    change (w.1,w.2.1,l.symm (w.2.2,(l v.2.2).2)) = 0 at hv
    simp only [Prod.mk_eq_zero, map_eq_zero_iff _ l.symm.injective] at hv
    have hw : w = 0 := Prod.ext hv.1 (Prod.ext hv.2.1 hv.2.2.1)
    unfold w at hw
    simp only [map_eq_zero_iff _ (H _).injective,Prod.mk_eq_zero,
      map_eq_zero_iff _ (resize e).injective,map_eq_zero_iff _ (B z).injective] at hw
    exact Prod.ext hw.1 (Prod.ext hw.2.2.1 ((map_eq_zero_iff _ l.injective).mp
      (Prod.ext hw.2.2.2 hv.2.2.2)))
  · intro x y
    apply ContinuousLinearMap.ext
    intro v
    change J _ _ = J _ _
    rw [eval,eval]
    have aux (z z' : Disk Q.dim) (C : E r ≃ₗ[ℝ] D.Fiber (a.fill z))
        (C' : E r ≃ₗ[ℝ] D.Fiber (a.fill z')) (hz : z = z')
        (hc : ∀ i, HEq (C (Pi.single i 1)) (C' (Pi.single i 1))) :
        H z (resize e v.1,0,C v.2.1,(l v.2.2).1) =
        H z' (resize e v.1,0,C' v.2.1,(l v.2.2).1) := by
      subst z'
      have hcc : C.toLinearMap = C'.toLinearMap := by
        apply (Pi.basisFun ℝ (Fin r)).ext
        intro i
        rw [Pi.basisFun_apply]
        exact eq_of_heq (hc i)
      rw [LinearEquiv.toLinearMap_injective hcc]
    rw [aux _ _ _ _ (p0 x y) (fun i => (hb (0,x) i).1.trans
      ((T.constant (t,x) (t,y) rfl i).trans (hb (0,y) i).1.symm))]
  · intro x w
    change J _ _ = _
    rw [eval]
    have eq := rim x 0 w.1 w.2.1 (l w.2.2).1
    simp only [map_zero,zero_add] at eq
    simp only [extra, LinearMap.coe_mk,AddHom.coe_mk,map_smul,resize_apply,← rad,eq,
      Prod.mk.eta,LinearEquiv.symm_apply_apply,target]
  · intro x v
    change J _ _ = _
    rw [eval]
    have dr : resize e (NormalSpec.derivative P S.radial x v) =
        NormalSpec.derivative Q U.radial (j x) (mfderiv P.model Q.model j x v) := by
      have eq : U.radial ∘ j = (resize e).toContinuousLinearEquiv ∘ S.radial :=
        funext fun y => (rad y).trans (resize_apply _ _).symm
      have hh := mfderiv_comp x ((U.smooth (j x)).mdifferentiableAt (by simp))
        ((cj x).mdifferentiableAt (by simp))
      have sm : ContMDiff 𝓘(ℝ,E (P.dim+1)) 𝓘(ℝ,E (Q.dim+1)) ∞
          (resize e).toContinuousLinearEquiv := (resize e).toContinuousLinearEquiv.contDiff.contMDiff
      rw [eq,mfderiv_comp x ((sm _).mdifferentiableAt (by simp))
        ((S.smooth x).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
        (resize e).toContinuousLinearEquiv.fderiv] at hh
      exact DFunLike.congr_fun hh v
    have eq := rim x (mfderiv P.model Q.model j x v) 0 0 0
    simp only [zero_smul,add_zero,map_zero] at eq
    simp only [source,LinearMap.coe_mk,AddHom.coe_mk,dr,map_zero,Prod.fst_zero,Prod.snd_zero,eq]
    rw [show (fun y => F.u (t,y)) = baseMap a.lift ∘ j from funext atEnd,
      mfderiv_comp x (a.immersed.1.mdifferentiableAt (by simp)) (cj.mdifferentiableAt (by simp))]
    let f := fun y : R.M => (NormalSpec.derivative R.M R.b.emb y : E R.M.dim →ₗ[ℝ] E R.b.ambient)
    let w : E R.M.dim := derivative a.lift (j x) (mfderiv P.model Q.model j x v)
    have he := congrArg (fun y => f y w) (atEnd x).symm
    exact Prod.ext he (Prod.ext rfl (map_zero l.symm))

open FramedCollar (splice splice_cont splice_zero splice_one)

lemma spliceInjective {B V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : I × B → V →L[ℝ] W)
    (hf : ∀ p, Function.Injective (f p)) (hg : ∀ p, Function.Injective (g p)) :
    ∀ p, Function.Injective (splice (Z := V →L[ℝ] W) f g p) := by
  intro p
  unfold splice
  split
  · exact hf _
  · exact hg _

lemma combine (S : Sphere P) (pol : ∀ x, Function.Injective (FramedCollar.polar S x))
    (hk : 3 ≤ k) (dk : P.dim = k) (T : Frames F r)
    (left : EndPath S T 0 Z) (right : EndPath S T 1 Z) : Spatial (M := R.M) F.u := by
  let : CompactSpace P := S.closed.1
  let : CompactSpace R.M := R.compact
  obtain ⟨cN,hN⟩ := MiddleNormalColumns.tailProperties hk R F r _ T
  choose L hL using ((NormalBundles.ambient R.M).2 _ R.b.emb R.b.regular).2
  let W p := (LinearEquiv.ofInjective (T.tail p) (hN p).1).trans
    (LinearEquiv.ofEq _ _ (hN p).2)
  let G p := ((LinearEquiv.refl ℝ (Tangent R.M (F.u p))).prodCongr (W p)).trans (L (F.u p))
  obtain ⟨J,cJ,iJ,j0,je,jt⟩ := left
  obtain ⟨K,cK,iK,k0,ke,kt⟩ := right
  let v : E (P.dim+1) := Pi.single 0 1
  have hv : v ∈ Set.range S.radial := by
    rw [S.onto]
    simp [v,Pi.single_apply]
  obtain ⟨x,_⟩ := hv
  have size := T.size
  obtain ⟨g,cg,ig,g0,g1⟩ := connect _ _ (iJ (0,x)) (iK (0,x)) (by
    simp [InSpace,OutSpace,E,Module.finrank_prod]; omega)
  let A := fun p : I × P => J (unitInterval.symm p.1,p.2)
  let B := fun p : I × P => g p.1
  let D := splice B K
  have ca : Continuous A := cJ.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  have cd : Continuous D := splice_cont (f := B) (cg.comp continuous_fst) cK
    (fun y => g1.trans (k0 x y))
  have seam (y) : A (1,y) = D (0,y) := by
    rw [show D (0,y) = B (0,y) from splice_zero _ _ _]
    simp only [A,B,unitInterval.symm_one,g0]
    exact j0 _ _
  let C := splice A D
  have start (y) : C (0,y) = J (1,y) := by
    rw [show C (0,y) = A (0,y) from splice_zero _ _ _]
    simp [A]
  have stop (y) : C (1,y) = K (1,y) := (splice_one _ _ _).trans (splice_one _ _ _)
  refine cancel S pol R.b.regular F.u F.u.continuous T.tail cN (fun p => (hN p).1)
    (by omega) G (fun p a b => hL _ a (W p b)) C (splice_cont ca cd seam)
    (spliceInjective _ _ (fun p => iJ _) (spliceInjective _ _ (fun p => ig _) iK)) ?_ ?_
  · rintro ⟨s,y⟩ (hs|hs) w
    · change s = 0 at hs
      subst s
      rw [start]
      exact je _ _
    · change s = 1 at hs
      subst s
      rw [stop]
      exact ke _ _
  · rintro ⟨s,y⟩ (hs|hs) w
    · change s = 0 at hs
      subst s
      rw [start]
      exact jt _ _
    · change s = 1 at hs
      subst s
      rw [stop]
      exact kt _ _

lemma coneMem (S : Sphere P) (t : I) (x : P) :
    t.val • (S.rim x).val ∈ Metric.closedBall (0 : E (P.dim+1)) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  have h := (S.rim x).property
  rw [Metric.mem_closedBall,dist_zero_right] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans h

def cone (S : Sphere P) : C(I × P,Disk P.dim) :=
  ⟨fun p => ⟨p.1.val • (S.rim p.2).val,coneMem S p.1 p.2⟩, by
    apply Continuous.subtype_mk
    exact continuous_fst.subtype_val.smul (S.rim.continuous.comp continuous_snd).subtype_val⟩

lemma coneOne (S : Sphere P) (x : P) : cone S (1,x) = S.rim x :=
  Subtype.ext (one_smul ℝ (S.rim x).val)

lemma coneZero (S : Sphere P) (x y : P) : cone S (0,x) = cone S (0,y) :=
  Subtype.ext ((zero_smul ℝ (S.rim x).val).trans (zero_smul ℝ (S.rim y).val).symm)

lemma rimTransport (S : Sphere P) (U : Sphere Q) (e : P.dim = Q.dim) (x : P) (y : Q)
    (he : U.radial y = radialTransport e (S.radial x)) :
    diskTransport e (S.rim x) = U.rim y := by
  have aux {i j : ℕ} (h : i = j) (z : Disk i) (v : E (i+1)) (hz : z.val = ‖v‖⁻¹ • v) :
      (diskTransport h z).val = ‖radialTransport h v‖⁻¹ • radialTransport h v := by
    subst j
    exact hz
  apply Subtype.ext
  rw [U.coord,he]
  exact aux e _ _ (S.coord x)

theorem extendSpatial : OddMovieExtensionSpec.statement := by
  intro k hk _ X _ A R _ b P Q dk _ S U h h' a a' e j rad cj _ H K edge
  let : CompactSpace P := S.closed.1
  let u : C(I × P,R.M) := ⟨fun p => down (H p),(FramedCollar.down_cont b).comp H.continuous⟩
  let D : C(I × I × P,X) := ⟨fun p => K (p.2.1,cone S (p.1,p.2.2)),
    K.continuous.comp (continuous_snd.fst.prodMk
      ((cone S).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let F : MiddleSpec.Family R (I × P) := ⟨u,D,by
    rintro ⟨t,x⟩
    change K (t,cone S (1,x)) = _
    rw [coneOne]
    exact edge t x⟩
  let z : Disk P.dim := ⟨0,by simp⟩
  let c : C(I,X) := ⟨fun t => K (t,z),K.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have ctr (p : I × P) : F.disk (0,p) = c p.1 := by
    have eq : cone S (0,p.2) = z := Subtype.ext (zero_smul ℝ _)
    exact congrArg (fun y => K (p.1,y)) eq
  obtain ⟨r,⟨T⟩⟩ := MiddleDiskFrames.construct R F hk c ⟨Prod.fst,continuous_fst⟩ ctr
    (fun x y => x.1 = y.1) (fun _ _ h => h)
  obtain ⟨n,hn⟩ := endpoint S T 0 a rfl id contMDiff_id (fun _ => rfl)
    (fun x => congrArg (down (b := b)) (H.apply_zero x)) (cone S) (coneZero S)
    (coneOne S) (fun p => K.apply_zero (cone S p))
  obtain ⟨m,hm⟩ := endpoint S T 1 a' e j cj rad
    (fun x => congrArg (down (b := b)) (H.apply_one x)) ((diskTransport e).comp (cone S))
    (fun x y => congrArg (diskTransport e) (coneZero S x y))
    (fun x => (congrArg (diskTransport e) (coneOne S x)).trans (rimTransport S U e x _ (rad x)))
    (fun p => K.apply_one (cone S p))
  exact combine S (fun x => (FramedCollar.polar_bij a x).1) hk dk T
    (hn m (LinearEquiv.refl ℝ (E n × E m))) (hm n (LinearEquiv.prodComm ℝ _ _))

end IndexGeometry.TOP08.OddMovieExtension
