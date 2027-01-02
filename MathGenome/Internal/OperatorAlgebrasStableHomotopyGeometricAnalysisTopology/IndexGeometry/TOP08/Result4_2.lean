import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open JointTopology JointTopology.Bundles
namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
set_option maxHeartbeats 2000000

section
variable {U W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

private def shear (f : U →ₗ[ℝ] W) (r : ℝ) : (U × W) ≃ₗ[ℝ] U × W where
  toFun p := (p.1,p.2 + r • f p.1)
  invFun p := (p.1,p.2 - r • f p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by intros; simp [smul_add]; abel
  map_smul' := by intro a p; simp [smul_add]; exact smul_comm r a _

private def upper (f : W →ₗ[ℝ] U) (r : ℝ) : (U × W) ≃ₗ[ℝ] U × W :=
  (LinearEquiv.prodComm ℝ U W).trans ((shear f r).trans (LinearEquiv.prodComm ℝ W U))

private def turn (r : ℝ) : (U × U) ≃ₗ[ℝ] U × U :=
  (upper LinearMap.id r).trans ((shear LinearMap.id (-r)).trans (upper LinearMap.id r))

private def rotate : Motion := fun U _ _ t =>
  (LinearEquiv.prodAssoc ℝ U U U).symm.trans
    (((turn t.val).prodCongr (LinearEquiv.refl ℝ U)).trans
      ((LinearEquiv.prodAssoc ℝ U U U).trans ((LinearEquiv.refl ℝ U).prodCongr (turn t.val))))

@[simp] private lemma upper_apply (f : W →ₗ[ℝ] U) (r : ℝ) (p : U × W) :
    upper f r p = (p.1 + r • f p.2,p.2) := rfl
@[simp] private lemma upper_inv (f : W →ₗ[ℝ] U) (r : ℝ) (p : U × W) :
    (upper f r).symm p = (p.1 - r • f p.2,p.2) := rfl
@[simp] private lemma shear_apply (f : U →ₗ[ℝ] W) (r : ℝ) (p : U × W) :
    shear f r p = (p.1,p.2 + r • f p.1) := rfl
@[simp] private lemma shear_inv (f : U →ₗ[ℝ] W) (r : ℝ) (p : U × W) :
    (shear f r).symm p = (p.1,p.2 - r • f p.1) := rfl
@[simp] private lemma assoc_inv {Z : Type} [AddCommGroup Z] [Module ℝ Z] (p : U × W × Z) :
    (LinearEquiv.prodAssoc ℝ U W Z).symm p = ((p.1,p.2.1),p.2.2) := rfl
private theorem cycles : Cycle rotate := by
  refine ⟨?_,?_,?_⟩
  · intro U _ _ x y z
    simp [rotate,turn]
  · intro U W _ _ _ _ L t x y z
    simp [rotate,turn]
  · intro U _ _ _ _ _
    simp [rotate,turn]
    repeat' first | apply And.intro | fun_prop

end

theorem inversion : inversionType := by
  refine ⟨rotate,cycles,?_⟩
  intro T N A S _ _ _ _ _ _ _ _ g
  let e : (N × ((T × N) × S) × A) ≃ₗ[ℝ] (Triple N × T × S) :=
    { toFun := fun p => ((p.1,p.2.1.1.2,g.symm p.2.2),p.2.1.1.1,p.2.1.2)
      invFun := fun p => (p.1.1,((p.2.1,p.1.2.1),p.2.2),g p.1.2.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let f : (Triple N × T × S) ≃ₗ[ℝ] ((N × T × A × S) × A) :=
    { toFun := fun p => ((p.1.1,p.2.1,g p.1.2.1,p.2.2),g p.1.2.2)
      invFun := fun p => ((p.1.1,g.symm p.1.2.2.1,g.symm p.2),p.1.2.1,p.1.2.2.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let H := fun u => e.trans (((rotate N u).prodCongr (LinearEquiv.refl ℝ (T × S))).trans f)
  have eq (u n t m s a) :
      H u (n,((t,m),s),a) = f (rotate N u (n,m,g.symm a),t,s) := rfl
  refine ⟨H,?_,?_,fun _ _ _ _ _ _ => rfl⟩
  · apply LinearEquiv.ext
    rintro ⟨n,⟨⟨t,m⟩,s⟩,a⟩
    rw [eq,(cycles.1 N n m (g.symm a)).1]
    change ((n,t,g m,s),g (g.symm a)) = ((n,t,g m,s),a)
    rw [g.apply_symm_apply]
  · intro n t m s a
    rw [eq,(cycles.1 N n m (g.symm a)).2]
    change ((m,t,g (g.symm a),s),g n) = _
    rw [g.apply_symm_apply]

theorem families : familiesType := by
  constructor
  · intro X n B P
    refine ⟨?_,P.b.tangentFirst⟩
    intro Y _ p v a hv ha
    exact (continuousOn_univ.mp
      (NormalBundles.derivCont P.b.regular p Set.univ v hv.continuousOn)).add
        (P.b.inverse.comp ha)
  · intro X n B W Y _ p v a hv ha
    exact hv.add (W.continuous.comp ha)

private lemma endIso {X : TopCat.{0}} {n : ℕ} {B : Oriented X}
    (P : Representative n B) : Ends P := by
  let := P.compact
  intro x
  obtain ⟨e,he⟩ := ((NormalBundles.ambient P.M).2 _ _ P.b.regular).2 x
  exact ⟨((LinearEquiv.refl ℝ _).prodCongr (P.b.iso x).symm).trans e,
    fun t a => he t _⟩

theorem comparison : comparisonType := by
  constructor
  · intro X n B P c x S
    obtain ⟨e,he⟩ := endIso P x
    obtain ⟨f,hf⟩ := c.trivial (P.f x)
    refine ⟨((LinearEquiv.refl ℝ _).prodCongr f.symm).trans
      ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans (e.prodCongr (LinearEquiv.refl ℝ S))),?_⟩
    intro t a s
    rw [← hf a s]
    simp [he]
    rfl
  · intros; rfl

private lemma cross {X : TopCat.{0}} {B : PlaneBundle ℝ X}
    (c k : ComplementFrame B) {Y : Type} [TopologicalSpace Y]
    (p : Y → X) (v : Y → V c.d) (hp : Continuous p) (hv : Continuous v) :
    Continuous fun y => k.i (p y) (c.r (p y) (v y)) :=
  k.ci.comp (c.cr.comp (hp.prodMk hv))

theorem choices : choicesType := by
  intro X B c k
  let f := fun x => (k.i x).comp (c.r x)
  let g := fun x => (c.i x).comp (k.r x)
  have cs {m : ℕ} {Y : Type} [TopologicalSpace Y] (a : Y → ℝ) (v : Y → V m)
      (ha : Continuous a) (hv : Continuous v) : Continuous (fun y => a y • v y) := ha.smul hv
  let H := fun (u : Time) x => (shear (f x) u.val).trans
    ((upper (g x) (-u.val)).trans (shear (f x) u.val))
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · simp only [H,LinearEquiv.trans_apply,shear_apply,upper_apply,f,g,LinearMap.comp_apply]
    repeat' first | apply Continuous.prodMk | apply Continuous.add | apply cs |
      refine cross c k _ _ ?_ ?_ | refine cross k c _ _ ?_ ?_ | fun_prop
  · simp only [H,LinearEquiv.trans_symm,LinearEquiv.trans_apply,shear_inv,upper_inv,f,g,
      LinearMap.comp_apply]
    repeat' first | apply Continuous.prodMk | apply Continuous.sub | apply cs |
      refine cross c k _ _ ?_ ?_ | refine cross k c _ _ ?_ ?_ | fun_prop
  · intros; simp [H]
  · intros; simp [H,f,g,c.split,k.split]
  · intros; simp [H,f,g,c.split,k.split]

theorem complements : complementsType := by
  refine ⟨?_,Transport.comparison⟩
  intro X _ _ A j
  let B := stabilized A j
  obtain ⟨_,g,d,P,hP,h⟩ := Complement.compact B
  unfold Complement.Realizes at h
  choose i r hi hr left _hi eq _ho using h
  let I := fun x : X => i (B.rank x) ⟨x,rfl⟩
  let R := fun x : X => r (B.rank x) ⟨x,rfl⟩
  have l (x : X) (a : B.Fiber x) : R x (I x a) = a := left _ _ a
  have eqK : (fun x => LinearMap.ker (R x)) =
      (fun x => LinearMap.ker (P x).mulVecLin) := by
    funext x
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker,eq (B.rank x) ⟨x,rfl⟩ v]
    exact (map_eq_zero_iff (I x) (Function.LeftInverse.injective (l x))).symm
  refine ⟨⟨d,I,R,?_,?_,l,?_,?_⟩⟩
  · apply continuous_sigma_iff.mpr
    intro n
    apply (hi n).congr
    rintro ⟨⟨x,hx⟩,v⟩
    subst n
    rfl
  · apply Transport.local_rank (B.rank.comp (ContinuousMap.fst : C(X × V d,X)))
    intro n
    let a := fun z : Level (B.rank.comp (ContinuousMap.fst : C(X × V d,X))) n =>
      (⟨z.val.1,z.property⟩ : Level B.rank n)
    have ca : Continuous a := continuous_subtype_val.fst.subtype_mk _
    apply (continuous_sigmaMk.comp ((hr n).comp (ca.prodMk continuous_subtype_val.snd))).congr
    rintro ⟨⟨x,v⟩,hx⟩
    change B.rank x = n at hx
    subst n
    rfl
  · exact (congrArg (fun D => Projection.Subbundle (VBundle.trivial ℝ X d) D) eqK).mpr hP.2.1
  · intro x
    have hh : IsCompl (LinearMap.range (I x)) (LinearMap.ker (R x)) := by
      rw [show LinearMap.ker (R x) = LinearMap.ker (P x).mulVecLin from congrFun eqK x,
        ← (_ho (B.rank x) ⟨x,rfl⟩).2.1]
      exact hP.2.2 x
    exact ⟨((LinearEquiv.ofInjective (I x) (Function.LeftInverse.injective (l x))).prodCongr
      (LinearEquiv.refl ℝ _)).trans (Submodule.prodEquivOfIsCompl _ _ hh),fun _ _ => rfl⟩

open scoped InnerProductSpace
private abbrev Eucl (d : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))
private def eucl (d : ℕ) : Ambient d ≃ₗ[ℝ] Eucl d :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ _).symm

private lemma inner_dot {d : ℕ} (a b : Ambient d) :
    ⟪eucl d a,eucl d b⟫_ℝ = dot a b := by
  rw [WithLp.prod_inner_apply,PiLp.inner_apply]
  change inner ℝ a.1 b.1 + (∑ i, inner ℝ (a.2 i) (b.2 i)) = _
  simp [dot,Frames.pairing,mul_comm]

variable {X : TopCat.{0}} {n : ℕ} {B C : Oriented X}

private lemma orth (W : Trace n B) (w : W.W) :
    IsCompl (W.tangent w) (LinearMap.range (W.lift w)) ∧
    ∀ q, (∀ u, dot q (W.lift w u) = 0) → q ∈ W.tangent w := by
  let e := eucl W.d
  let D := (W.tangent w).map e.toLinearMap
  have mem (v : Ambient W.d) : e v ∈ Dᗮ ↔ v ∈ LinearMap.range (W.lift w) := by
    rw [Submodule.mem_orthogonal,W.normal]
    constructor
    · intro h a ha
      exact (inner_dot a v).symm.trans (h _ ⟨a,ha,rfl⟩)
    · rintro h _ ⟨a,ha,rfl⟩
      exact (inner_dot a v).trans (h a ha)
  have back (p : Submodule ℝ (Ambient W.d)) :
      (p.map e.toLinearMap).map e.symm.toLinearMap = p := by
    ext v
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact (e.symm_apply_apply a).symm ▸ ha
    · intro hv
      exact ⟨e v,⟨v,hv,rfl⟩,e.symm_apply_apply v⟩
  constructor
  · have h := Submodule.isCompl_map e.symm D.isCompl_orthogonal
    have eq : Dᗮ = (LinearMap.range (W.lift w)).map e.toLinearMap := by
      ext y
      obtain ⟨v,rfl⟩ := e.surjective y
      rw [mem]
      constructor
      · exact fun h => ⟨v,h,rfl⟩
      · rintro ⟨a,ha,h⟩
        exact e.injective h ▸ ha
    rw [eq,back,back] at h
    exact h
  · intro q h
    have hh : e q ∈ Dᗮᗮ := by
      apply (Submodule.mem_orthogonal' _ _).mpr
      intro v hv
      obtain ⟨a,rfl⟩ := e.surjective v
      obtain ⟨u,rfl⟩ := (mem a).mp hv
      exact (inner_dot _ _).trans (h u)
    rw [Submodule.orthogonal_orthogonal] at hh
    obtain ⟨a,ha,h⟩ := hh
    exact e.injective h ▸ ha

private lemma decompose {j k d : ℕ} (h : j+k = d) (v : V d) :
    ∃ a : V j, ∃ z : V k, resize h (Fin.append a z) = v := by
  subst d
  refine ⟨fun i => v (Fin.castAdd k i),fun i => v (Fin.natAdd j i),?_⟩
  change Fin.append (fun i : Fin j => v (Fin.castAdd k i)) (fun i : Fin k => v (Fin.natAdd j i)) = v
  funext i
  cases i using Fin.addCases <;> simp

private lemma onto (e : StableIso B C) {i j k : ℕ} (hi : e.left = i)
    (hj : j + k = e.right) {x y : X} (hx : y = x)
    (u : (stabilized B i).Fiber y) :
    ∃ (v : C.bundle.Fiber x) (a : V j) (z : V k),
      HEq u (e.iso.inv.linear x
        (block C e.right x (v,resize hj (Fin.append a z)))) := by
  subst i y
  obtain ⟨⟨v,w⟩,hw⟩ := (block C e.right x).surjective (e.iso.hom.linear x u)
  obtain ⟨a,z,hz⟩ := decompose hj w
  refine ⟨v,a,z,?_⟩
  rw [hz,hw,e.iso.left]
  rfl

private lemma coord {d j k : ℕ} (h : d+j = k) (x y : V d) (z : V j) (l : ℝ) :
    (l,resize h (Fin.append x (0 : V j))) + ((0 : ℝ),resize h (Fin.append y z)) =
      (l,resize h (Fin.append (x+y) z)) ∧
    dot (l,resize h (Fin.append x (0 : V j))) (0,resize h (Fin.append y z)) =
      Frames.pairing x y := by
  subst k
  change (l,Fin.append x (0 : V j)) + ((0 : ℝ),Fin.append y z) =
      (l,Fin.append (x+y) z) ∧
    dot (l,Fin.append x (0 : V j)) (0,Fin.append y z) = _
  constructor
  · apply Prod.ext
    · simp
    funext i
    cases i using Fin.addCases <;> simp
  · simp [dot,NormalBundles.pairing_append,show Frames.pairing (0 : V j) z = 0 by
      simp [Frames.pairing]]

theorem geometric : geometricType := by
  refine ⟨fun P => endIso P,?_,?_⟩
  · intro X n B W w
    exact ⟨((LinearEquiv.refl ℝ _).prodCongr
      (LinearEquiv.ofInjective (W.lift w) (W.injective w))).trans
      (Submodule.prodEquivOfIsCompl _ _ (orth W w).1),fun _ _ => rfl⟩
  · intro X n B C W P b c h hh hb x
    obtain ⟨w,hw,hx,_,hu⟩ := c.product h hh hb x
    refine ⟨w,hw,hx,?_⟩
    intro v a z
    obtain ⟨u,he,hl⟩ := hu v a z
    refine ⟨u,he,?_⟩
    intro l t y q
    constructor
    · apply (orth W w).2
      intro r
      obtain ⟨v',a',z',hr⟩ := onto c.transport c.sourceStage c.endStage hx r
      obtain ⟨s,hs,hs'⟩ := hu v' a' z'
      rw [eq_of_heq (hr.trans hs.symm),hs']
      unfold q
      rw [(coord _ _ _ _ _).2]
      exact ((P.b.iso x).symm (block C P.b.extra (P.f x) (v',a'))).property y ⟨t,rfl⟩
    · rw [hl]
      exact (coord _ _ _ _ _).1

private def residual {E : PlaneBundle ℝ X} (c : ComplementFrame E) (x : X)
    (v : V c.d) : LinearMap.ker (c.r x) :=
  ⟨v - c.i x (c.r x v),by rw [LinearMap.mem_ker,map_sub,c.split,sub_self]⟩

private lemma recombine {E : PlaneBundle ℝ X} (c : ComplementFrame E) (x : X)
    (v : V c.d) : c.i x (c.r x v) + (residual c x v).val = v :=
  add_sub_cancel _ _

private lemma splitCont {M : Manifold} {E : PlaneBundle ℝ X} (c : ComplementFrame E)
    (f : C(M,X)) {Y : Type} [TopologicalSpace Y] (p : Y → M) (v : Y → V c.d)
    (hp : Continuous p) (hv : Continuous v) :
    Continuous (fun y => (E.pullback f).point (p y) (c.r (f (p y)) (v y))) ∧
    Continuous (fun y => (residual c (f (p y)) (v y)).val) := by
  have h := c.cr.comp ((f.continuous.comp hp).prodMk hv)
  exact ⟨(Transport.pull_cont E f p hp _).mpr h,hv.sub (c.ci.comp h)⟩

theorem forward : forwardType := by
  intro X n B P c
  choose e he using comparison.1 P c
  refine ⟨e,he,?_⟩
  intro Y _ p t v hp ht hv
  obtain ⟨ha,hs⟩ := splitCont c P.f p v hp hv
  apply (((families.1 P).1 Y p t _ ht ha).prodMk hs).congr
  intro y
  have h := he (p y) (t y) (c.r (P.f (p y)) (v y)) (residual c (P.f (p y)) (v y))
  rw [recombine] at h
  rw [h]

private def shuffle {T N U D : Type} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup D] [Module ℝ D] (L : (T × N) ≃ₗ[ℝ] D) :
    (N × T × U) ≃ₗ[ℝ] D × U :=
  (LinearEquiv.prodAssoc ℝ N T U).symm.trans
    (((LinearEquiv.prodComm ℝ N T).trans L).prodCongr (LinearEquiv.refl ℝ U))

theorem reverse : reverseType := by
  intro X M _ f d u hu B j k c g hg
  choose L hL using ((NormalBundles.ambient M).2 d u hu).2
  choose F hF using c.trivial
  let e := fun x : M =>
    ((LinearEquiv.refl ℝ (normal M u x)).prodCongr (F (f x)).symm).trans
      ((dual (normal M u x) (Tangent M x × V k) _ (LinearMap.ker (c.r (f x))) (g x)).trans
        ((shuffle (L x)).prodCongr (LinearEquiv.refl ℝ _)))
  have he (x : M) (n : normal M u x) (a : (stabilized B j).Fiber (f x))
      (s : LinearMap.ker (c.r (f x))) :
      e x (n,c.i (f x) a + s.val) =
        ((derivative M u x ((g x).symm a).1 + n.val,((g x).symm a).2),s) := by
    rw [← hF (f x) a s,← hL x _ n]
    change ((shuffle (L x)).prodCongr (LinearEquiv.refl ℝ _))
      (dual _ _ _ _ (g x) (n,(F (f x)).symm (F (f x) (a,s)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨e,he,?_⟩
  intro Y _ p n v hp hn hv
  obtain ⟨ha,hs⟩ := splitCont c f p v hp hv
  obtain ⟨ht,hk⟩ := hg Y p _ ha
  have hd := continuousOn_univ.mp
    (NormalBundles.derivCont hu p Set.univ _ ht.continuousOn)
  apply (((hd.add hn).prodMk hk).prodMk hs).congr
  intro y
  have h := he (p y) (n y) (c.r (f (p y)) (v y)) (residual c (f (p y)) (v y))
  rw [recombine] at h
  rw [h]
  rfl

end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
private def spin : Spin := fun _ _ _ r => turn r.val

private theorem rotating : Rotation spin := by
  refine ⟨?_,?_,?_⟩
  · intro U _ _ x y
    simp [spin, turn]
  · intro U W _ _ _ _ f r x y
    simp [spin, turn]
  · intro U _ _ _ _ _
    simp [spin, turn]
    repeat' first | apply And.intro | fun_prop

theorem plots : plotsType := by
  intro R h Y _ U _ _ V _ _ _ _ _ f r x z hr hx hz
  apply ((h.2.2 V).1.comp (hr.prodMk (hx.prodMk hz))).congr
  intro y
  exact h.2.1 _ _ (f y) _ _ _

theorem relative : relativeType := by
  intro R h T N A D E T' N' A' D' E'
  intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro L G L' G' i j k l m hl hg r t u n a
  dsimp only
  simp only [hg,hl,h.2.1 _ _ i,← map_neg j,h.2.1 _ _ j]
  simp

theorem wallFrame : wallFrameType := by
  intro T K A S E D _ _ _ _ _ _ _ _ _ _ _ _ F
  constructor
  · intro g
    exact ⟨(LinearEquiv.prodAssoc ℝ T K S).symm.trans
      ((g.prodCongr (LinearEquiv.refl ℝ S)).trans F),fun _ _ _ => rfl⟩
  · intro G
    refine ⟨((LinearEquiv.refl ℝ T).prodCongr F.symm).trans
      ((LinearEquiv.prodAssoc ℝ T A S).symm.trans
        (G.prodCongr (LinearEquiv.refl ℝ S))),?_⟩
    intros; simp

section
variable {T N A D E : Type} [AddCommGroup T] [Module ℝ T]
  [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]

private lemma exchangeProof (L : (T × N) ≃ₗ[ℝ] D) (G : (T × A) ≃ₗ[ℝ] E) :
    Exchange spin L G := by
  let b : (A × D) ≃ₗ[ℝ] N × E :=
    { toFun := fun p => (-(L.symm p.2).2,G ((L.symm p.2).1,p.1))
      invFun := fun p => ((G.symm p.2).2,L ((G.symm p.2).1,-p.1))
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intros; simp [← map_add G,add_comm]
      map_smul' := by intros; simp [← map_smul G] }
  let i : (T × A × D) ≃ₗ[ℝ] (T × T) × A × N :=
    { toFun := fun p => (((L.symm p.2.2).1,p.1),p.2.1,(L.symm p.2.2).2)
      invFun := fun p => (p.1.2,p.2.1,L (p.1.1,p.2.2))
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let j : ((T × T) × A × N) ≃ₗ[ℝ] E × D :=
    { toFun := fun p => (G (p.1.1,p.2.1),-L (p.1.2,-p.2.2))
      invFun := fun p => (((G.symm p.1).1,(L.symm (-p.2)).1),(G.symm p.1).2,-(L.symm (-p.2)).2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp only [G.apply_symm_apply,neg_neg,Prod.mk.eta,L.apply_symm_apply]
      map_add' := by
        intro x y
        apply Prod.ext
        · exact map_add G (x.1.1,x.2.1) (y.1.1,y.2.1)
        · have negSum {U : Type} [AddCommGroup U] (a b : U) : -(a+b) = -a + -b :=
            (neg_add_rev a b).trans (add_comm _ _)
          change -L (x.1.2+y.1.2,-(x.2.2+y.2.2)) = -L (x.1.2,-x.2.2) + -L (y.1.2,-y.2.2)
          rw [negSum x.2.2,← negSum (L (x.1.2,-x.2.2)),← map_add]
          rfl
      map_smul' := by intros; simp [← map_smul] }
  let H := fun r => i.trans (((spin T r).prodCongr (LinearEquiv.refl ℝ (A × N))).trans j)
  have eq (r t a u n) : H r (t,a,L (u,n)) =
      j (spin T r (u,t),a,n) := by
    change j (spin T r ((L.symm (L (u,n))).1,t),a,(L.symm (L (u,n))).2) = _
    rw [L.symm_apply_apply]
  have hb (a u n) : b (a,L (u,n)) = (-n,G (u,a)) := by simp [b]
  refine ⟨b,hb,by intros; simp [b],H,?_,?_,eq⟩
  · intro t a d
    obtain ⟨⟨u,n⟩,rfl⟩ := L.surjective d
    rw [eq,hb,(rotating.1 T u t).1]
    rfl
  · intro t a d
    obtain ⟨⟨u,n⟩,rfl⟩ := L.surjective d
    rw [eq,(rotating.1 T u t).2]
    change (G (t,a),-L (-u,-n)) = _
    rw [← Prod.neg_mk,map_neg,neg_neg]

private lemma returnProof (L : (T × N) ≃ₗ[ℝ] D) (h : A ≃ₗ[ℝ] N) :
    NormalReturn spin L h := by
  intro b hb
  let j : ((N × N) × T) ≃ₗ[ℝ] N × D :=
    { toFun := fun p => (p.1.1,L (p.2,p.1.2))
      invFun := fun p => ((p.1,(L.symm p.2).2),(L.symm p.2).1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intros; simp [← map_add]
      map_smul' := by intros; simp [← map_smul] }
  let H := fun r => b.trans (j.symm.trans
    (((spin N r).prodCongr (LinearEquiv.refl ℝ T)).trans j))
  have eq (r a u n) : H r (a,L (u,n)) = j (spin N r (-n,h a),u) := by
    simp only [H,LinearEquiv.trans_apply,hb]
    change j (spin N r (-n,(L.symm (L (u,h a))).2),(L.symm (L (u,h a))).1) = _
    rw [L.symm_apply_apply]
  refine ⟨H,?_,?_,eq⟩
  · apply LinearEquiv.ext
    rintro ⟨a,d⟩
    obtain ⟨⟨u,n⟩,rfl⟩ := L.surjective d
    rw [eq,hb,(rotating.1 N _ _).1]
    rfl
  · intro a d
    obtain ⟨⟨u,n⟩,rfl⟩ := L.surjective d
    rw [eq,(rotating.1 N _ _).2,neg_neg]
    rfl
end

theorem wall : wallType := by
  refine ⟨?_,?_,spin,rotating,?_⟩
  · intro d e
    by_cases h : d % 2 = e % 2
    · exact ⟨0,by omega⟩
    · exact ⟨1,by omega⟩
  · intro d e h
    apply Even.neg_one_pow
    apply Nat.even_iff.mpr
    rw [Nat.add_mod,Nat.mul_mod,h]
    rcases (show e % 2 = 0 ∨ e % 2 = 1 by omega) with h'|h' <;> rw [h']
  · intro T N A D E _ _ _ _ _ _ _ _ _ _ L
    exact ⟨exchangeProof L,returnProof L⟩

theorem orderedReverse : orderedReverseType := by
  constructor
  · intro n t k s d hd he
    apply Even.neg_one_pow
    apply Nat.even_iff.mpr
    rw [Nat.add_mod,Nat.add_mod (n*t),Nat.mul_mod,Nat.mul_mod (k+s)]
    have h : (k+s) % 2 = n % 2 := by omega
    rw [h]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hn|hn <;> rw [hn] <;>
      simp only [zero_mul,one_mul] <;> omega
  · intro T N K A S D E _ _ _ _ _ _ _ _ _ _ _ _ _ _ L F g raw hr
    let j : ((D × K) × S) ≃ₗ[ℝ] (K × S) × D :=
      (LinearEquiv.prodAssoc ℝ D K S).trans (LinearEquiv.prodComm ℝ _ _)
    let b := ((LinearEquiv.neg ℝ (M := N)).prodCongr
      (LinearEquiv.refl ℝ E)).trans (raw.trans j)
    refine ⟨b,fun _ _ => rfl,?_⟩
    intro t n k s
    apply b.injective
    rw [b.apply_symm_apply]
    change _ = j (raw (- -n,F (g (t,k),s)))
    rw [neg_neg,hr,g.symm_apply_apply]
    rfl

theorem transport : transportType := by
  intro X A B e c k
  let K : ComplementFrame A :=
    { d := k.d
      i := fun x => (k.i x).comp (e.hom.linear x)
      r := fun x => (e.inv.linear x).comp (k.r x)
      ci := k.ci.comp e.hom.continuous
      cr := e.inv.continuous.comp k.cr
      split := by
        intro x a
        change (Transport.fiberIso e x).symm (k.r x (k.i x (Transport.fiberIso e x a))) = a
        rw [k.split,LinearEquiv.symm_apply_apply]
      bundle := by
        have h : (fun x => LinearMap.ker ((e.inv.linear x).comp (k.r x))) =
            (fun x => LinearMap.ker (k.r x)) := by
          funext x
          ext v
          simp only [LinearMap.mem_ker,LinearMap.comp_apply]
          exact map_eq_zero_iff _ (Function.LeftInverse.injective (e.right x))
        exact (congrArg (fun D => Projection.Subbundle (VBundle.trivial ℝ X k.d) D) h).mpr k.bundle

      trivial := by
        intro x
        obtain ⟨f,hf⟩ := k.trivial x
        let q : LinearMap.ker ((e.inv.linear x).comp (k.r x)) ≃ₗ[ℝ]
            LinearMap.ker (k.r x) :=
          LinearEquiv.ofEq _ _ (by
            ext v
            simp only [LinearMap.mem_ker,LinearMap.comp_apply]
            exact map_eq_zero_iff _ (Function.LeftInverse.injective (e.right x)))
        exact ⟨((Transport.fiberIso e x).prodCongr q).trans f,fun a s => hf _ _⟩ }
  obtain ⟨H,hc,hi,h0,h1,hr⟩ := choices c K
  refine ⟨H,hc,hi,h0,?_⟩
  intro x
  have eq (v : V c.d × V k.d) :
      k.r x (H 1 x v).2 = e.hom.linear x (c.r x v.1) := by
    rw [← hr x v]
    exact (e.right x _).symm
  refine ⟨eq,?_,?_⟩
  · intro v
    rw [eq]
    exact (map_eq_zero_iff _ (Function.LeftInverse.injective (e.left x))).symm
  · intro T D F G h t a s hs
    dsimp only
    rw [eq,Prod.fst_add,map_add,c.split,hs,add_zero,h,map_add,h1]
    change (_,((0,k.i x (e.hom.linear x a)) + H 1 x s) - _) = _
    rw [add_sub_cancel_left]

end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

private lemma spinProd {T : Type} [AddCommGroup T] [Module ℝ T]
    (R : Spin) (hr : Rotation R) (r : Time) (h l : ℝ) (u t : T) :
    R (ℝ × T) r ((h,u),(l,t)) =
      (((R ℝ r (h,l)).1,(R T r (u,t)).1),((R ℝ r (h,l)).2,(R T r (u,t)).2)) := by
  have f := hr.2.1 _ _ (LinearMap.fst ℝ ℝ T) r (h,u) (l,t)
  have g := hr.2.1 _ _ (LinearMap.snd ℝ ℝ T) r (h,u) (l,t)
  have a := congrArg Prod.fst f.symm
  have b := congrArg Prod.fst g.symm
  have c := congrArg Prod.snd f.symm
  have d := congrArg Prod.snd g.symm
  exact Prod.ext (Prod.ext a b) (Prod.ext c d)

theorem product : productType := by
  intro R hr D E _ _ _ _ _ _
  let U := (ℝ × E) × (ℝ × D)
  let f : U ≃ₗ[ℝ] (ℝ × ℝ) × E × D :=
    { toFun := fun p => ((p.1.1,p.2.1),p.1.2,p.2.2)
      invFun := fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let s := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ (M := ℝ))
  let j := fun r => s.trans ((R ℝ r).symm.trans (LinearEquiv.prodComm ℝ ℝ ℝ))
  let J := fun r => f.trans (((j r).prodCongr (LinearEquiv.refl ℝ (E × D))).trans f.symm)
  have eq (r h l e d) : J r (((R ℝ r (h,l)).1,e),(-(R ℝ r (h,l)).2,d)) =
      ((l,e),(h,d)) := by
    have w : j r ((R ℝ r (h,l)).1,-(R ℝ r (h,l)).2) = (l,h) := by
      change (LinearEquiv.prodComm ℝ ℝ ℝ)
        ((R ℝ r).symm ((R ℝ r (h,l)).1,- -(R ℝ r (h,l)).2)) = _
      rw [neg_neg,Prod.mk.eta,LinearEquiv.symm_apply_apply]
      rfl
    change f.symm (j r _,e,d) = _
    rw [w]
    rfl
  refine ⟨J,?_,?_,?_,?_⟩
  · have hc : Continuous fun p : Time × U =>
        (R ℝ p.1).symm (p.2.1.1,-p.2.2.1) :=
      (hr.2.2 ℝ).2.comp (continuous_fst.prodMk
        (continuous_snd.fst.fst.prodMk continuous_snd.snd.fst.neg))
    exact (hc.snd.prodMk continuous_snd.fst.snd).prodMk
      (hc.fst.prodMk continuous_snd.snd.snd)
  · rintro ⟨⟨l,e⟩,h,d⟩
    simpa only [(hr.1 ℝ h l).2,neg_neg] using eq 1 h l e d
  · intro u t e d
    simpa only [(hr.1 ℝ u t).1] using eq 0 u t e d
  · intro T N A T' N' A' _ _ _ _ _ _ _ _ _ _ _ _ L G L' G' i j' k hl hg b hb
    constructor
    · intro a u n l
      rw [← hl,hb,hg,map_neg]
    · intro r t a u n l h
      dsimp only
      rw [hr.2.1 _ _ i,spinProd R hr,hg,← map_neg j',hl]
      exact eq r h l _ _

private lemma joinPlots {Y : Type} [TopologicalSpace Y] {T N : Y → Type}
    [∀ y, AddCommGroup (T y)] [∀ y, Module ℝ (T y)]
    [∀ y, AddCommGroup (N y)] [∀ y, Module ℝ (N y)]
    {D : Type} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D] [IsTopologicalAddGroup D]
    (L : ∀ y, (T y × N y) ≃ₗ[ℝ] D) (t : ∀ y, T y) (n : ∀ y, N y)
    (ht : Continuous fun y => L y (t y,0)) (hn : Continuous fun y => L y (0,n y)) :
    Continuous fun y => L y (t y,n y) := by
  apply (ht.add hn).congr
  intro y
  rw [Pi.add_apply,← map_add]
  simp

theorem traceFamily : traceFamilyType := by
  intro R hr Y _ T N A _ _ _ _ _ _ D E _ _ _ _ _ _ _ _ _ _ L G r u t n a cr lu lt ln gu gt ga
  have cn : Continuous fun y => L y (0,-n y) := by
    apply ln.neg.congr
    intro y
    rw [Pi.neg_apply,← map_neg]
    simp
  have p := plots R hr Y T D (fun y =>
    (L y).toLinearMap.comp (LinearMap.inl ℝ (T y) (N y))) r u t cr lu lt
  have q := plots R hr Y T E (fun y =>
    (G y).toLinearMap.comp (LinearMap.inl ℝ (T y) (A y))) r u t cr gu gt
  refine ⟨cn.prodMk (joinPlots G u a gu ga),?_,?_⟩
  · exact (joinPlots G (fun y => (R (T y) (r y) (u y,t y)).1) a q.fst ga).prodMk
      (joinPlots L (fun y => (R (T y) (r y) (u y,t y)).2) (fun y => -n y) p.snd cn).neg
  · intro v hv
    have w := plots R hr Y N D (fun y =>
      (L y).toLinearMap.comp (LinearMap.inr ℝ (T y) (N y))) r (fun y => -n y) v cr cn hv
    exact w.fst.prodMk (joinPlots L u (fun y => (R (N y) (r y) (-n y,v y)).2) lu w.snd)
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
set_option maxHeartbeats 2000000

section
variable {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
private lemma upDet (f : D →ₗ[ℝ] E) :
    (upper f 1).toLinearMap.det = 1 := by
  classical
  let b := Module.finBasis ℝ D
  let a := Module.finBasis ℝ E
  have h : LinearMap.toMatrix (a.prod b) (a.prod b) (upper f 1).toLinearMap =
      Matrix.fromBlocks 1 (LinearMap.toMatrix b a f) 0 1 := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix_apply,Matrix.one_apply, Finsupp.single_apply,eq_comm]
  rw [← LinearMap.det_toMatrix (a.prod b),h,Matrix.det_fromBlocks_zero₂₁]
  simp

private lemma downDet (f : E →ₗ[ℝ] D) :
    (shear f 1).toLinearMap.det = 1 := by
  classical
  let b := Module.finBasis ℝ D
  let a := Module.finBasis ℝ E
  have h : LinearMap.toMatrix (a.prod b) (a.prod b) (shear f 1).toLinearMap =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix a b f) 1 := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix_apply,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [← LinearMap.det_toMatrix (a.prod b),h,Matrix.det_fromBlocks_zero₁₂]
  simp

private def twist (f : D →ₗ[ℝ] E) (g : E →ₗ[ℝ] D) :=
  (upper f 1).toLinearMap.comp
    ((shear (-g) 1).toLinearMap.comp (upper f 1).toLinearMap)

private lemma twistDet (f : D →ₗ[ℝ] E) (g : E →ₗ[ℝ] D) : (twist f g).det = 1 := by
  simp only [twist,LinearMap.det_comp,upDet,downDet,mul_one]

private lemma twistEval (f : D →ₗ[ℝ] E) (g : E →ₗ[ℝ] D) (x : E) (y : D) :
    twist f g (x,y) = (x + f y + f (y - g (x + f y)),y - g (x + f y)) := by
  simp [twist,sub_eq_add_neg]

private lemma changeDet {T N A : Type} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
    (L : (T × N) ≃ₗ[ℝ] D) (G : (T × A) ≃ₗ[ℝ] D) :
    ∃ Q : Module.End ℝ (D × D), Q.det = 1 ∧
      ∀ t a u n, Q (G (t,a),L (u,n)) = (L (t,-n),G (u,a)) := by
  let f := (G.toLinearMap.comp (LinearMap.inl ℝ T A)).comp
    ((LinearMap.fst ℝ T N).comp L.symm.toLinearMap)
  let g := (L.toLinearMap.comp (LinearMap.inl ℝ T N)).comp
    ((LinearMap.fst ℝ T A).comp G.symm.toLinearMap)
  have hf (u n) : f (L (u,n)) = G (u,0) := by simp [f]
  have hg (t a) : g (G (t,a)) = L (t,0) := by simp [g]
  let I : Module.End ℝ D := -LinearMap.id
  refine ⟨(twist I I).comp (twist f g),by rw [LinearMap.det_comp,twistDet,twistDet,mul_one],?_⟩
  intro t a u n
  have h₁ : G (t,a) + G (u,0) = G (t+u,a) := by rw [← map_add]; simp
  have h₂ : L (u,n) - L (t+u,0) = L (-t,n) := by rw [← map_sub]; simp
  have h₃ : G (t+u,a) + G (-t,0) = G (u,a) := by
    rw [← map_add]; simp [add_comm t u]
  rw [LinearMap.comp_apply,twistEval f g,hf,h₁,hg,h₂,hf,h₃,twistEval]
  simp only [I,LinearMap.neg_apply,LinearMap.id_apply]
  apply Prod.ext
  · change _ = L (t,-n)
    have e : L (t,-n) = -L (-t,n) := by rw [← map_neg]; simp
    rw [e]; dsimp; abel
  · dsimp; abel
end

section
variable {X : TopCat.{0}} {B : Oriented X} {j : ℕ}
  {Y : Type} [TopologicalSpace Y] {f : C(Y,X)}
  {D : Type} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
  [FiniteDimensional ℝ D]

private lemma orientedMatrix (W : WallBundle B j f D) (b : Lift W) (hb : Recovers W b)
    (y : Y) (C : Module.End ℝ D) (l : ℕ) :
    ∃ H : Module.End ℝ ((D × D) × V l), H.det = C.det ∧
      ∀ x t a d z, C x = W.G y (t,a) →
        H ((x,d),z) = ((t.val + (b y (a,d)).1.val,(b y (a,d)).2),z) := by
  let L := Submodule.prodEquivOfIsCompl _ _ (W.split y)
  obtain ⟨Q,hQ,eq⟩ := changeDet L (W.G y)
  refine ⟨(Q.comp (C.prodMap LinearMap.id)).prodMap LinearMap.id,?_,?_⟩
  · rw [LinearMap.det_prodMap,LinearMap.det_comp,hQ,LinearMap.det_prodMap,
      LinearMap.det_id,LinearMap.det_id,mul_one,one_mul,mul_one]
  · intro x t a d z h
    obtain ⟨⟨u,n⟩,rfl⟩ := L.surjective d
    change (Q (C x,L (u,n)),z) = _
    rw [h,eq]
    change _ = ((t.val + (b y (a,u.val+n.val)).1.val,(b y (a,u.val+n.val)).2),z)
    rw [hb]
    rfl
end

set_option maxHeartbeats 400000 in
theorem orientedLift : orientedLiftType := by
  intro X B j Y _ f D _ _ _ _ _ _ W
  let L := fun y => Submodule.prodEquivOfIsCompl _ _ (W.split y)
  have ex := fun y => exchangeProof (L y) (W.G y)
  unfold Exchange at ex
  choose b h using ex
  have hb : Recovers W b := fun y => (h y).1
  refine ⟨b,hb,?_,?_,orientedMatrix W b hb⟩
  · intro Z _ p a v hp ha hv
    let u := fun z => ((L (p z)).symm (v z)).1
    let n := fun z => ((L (p z)).symm (v z)).2
    have hu := W.gauss.comp (hp.prodMk hv)
    dsimp only [Function.comp_def] at hu
    change Continuous (fun z => (u z).val) at hu
    apply ((hu.sub hv).prodMk (W.cont Z p u a hp hu ha)).congr
    intro z
    have e : (u z).val + (n z).val = v z := (L (p z)).apply_symm_apply _
    have r := hb (p z) (a z) (u z) (n z)
    rw [e] at r
    rw [r]
    change ((u z).val - v z,_) = (-(n z).val,_)
    rw [← e]; simp
  · intro Z _ p n v hp hn hv
    obtain ⟨ht,ha⟩ := W.inv Z p v hp hv
    apply (ha.prodMk (ht.sub hn)).congr
    intro z
    obtain ⟨⟨t,a⟩,e⟩ := (W.G (p z)).surjective (v z)
    rw [Pi.sub_apply]
    rw [← e,(h (p z)).2.1,LinearEquiv.symm_apply_apply]
    rw [sub_eq_add_neg]; rfl

theorem liftFrames : liftFramesType := by
  intro X B j d M o f u W b hb x m t ht size a cols mat sign l
  obtain ⟨H,det,eq⟩ := orientedMatrix W b hb x (Matrix.toLin' mat) l
  rw [LinearMap.det_toLin'] at det
  have col (i) : Matrix.toLin' mat (Pi.single (Fin.cast size.symm i) 1) = cols i := by
    rw [Matrix.toLin'_apply,Matrix.mulVec_single_one]
    funext k
    change cols (Fin.cast size (Fin.cast size.symm i)) k = cols i k
    exact congrArg (fun r => cols r k) (Fin.ext rfl)
  refine ⟨H,by rw [det,sign],?_,?_,?_⟩
  · intro i
    have e := col (Fin.castAdd _ i)
    have ee : Matrix.toLin' mat _ = W.G x (t i,0) := e.trans (Fin.append_left (fun r => W.G x (t r,0)) (fun r => W.G x (0,a r)) i)
    rw [eq _ _ _ _ _ ee,← ht]
    rw [show b x (0,0) = 0 from map_zero (b x)]; simp
  · intro i
    have e := col (Fin.natAdd M.dim i)
    have ee : Matrix.toLin' mat _ = W.G x (0,a i) := e.trans (Fin.append_right (fun r => W.G x (t r,0)) (fun r => W.G x (0,a r)) i)
    rw [eq _ _ _ _ _ ee]
    simp
  · intro v z
    rw [eq 0 0 0 v z ((map_zero _).trans (map_zero (W.G x)).symm)]
    simp

theorem collarLift : collarLiftType := by
  constructor
  · intro n r d hr _
    by_cases h : Even (1+d)
    · exact ⟨0,by decide,by simpa,by simpa using hr.add h⟩
    · have e : Even (1+d+1) := by rw [Nat.even_iff] at *; omega
      exact ⟨1,le_rfl,e,hr.add e⟩
  intro X B C j k d e pad Y _ f W M g P b c hb hc tr _ hs hd _ w x _ hn hm ht v a z A _ a' hg h p q
  obtain ⟨⟨u,n⟩,hp⟩ := (Submodule.prodEquivOfIsCompl _ _ (P.split x)).surjective p
  change u.val + n.val = p at hp
  subst p
  obtain ⟨t,et,gt⟩ := hg h u
  let m : W.N w := ⟨(0,resize hd (Fin.append n.val q)),by
    apply (hn _).mpr
    intro y hy
    obtain ⟨l,s,rfl⟩ := ht y hy
    rw [(coord hd _ _ _ _).2]
    exact (hm _).mp n.property _ s.property⟩
  have he : t.val + m.val = (h,resize hd (Fin.append (u.val+n.val) q)) := by
    rw [et]
    exact (coord hd _ _ _ _).1
  dsimp only
  rw [← he,hb,hc,gt]
  constructor
  · change -((0 : ℝ),resize hd (Fin.append n.val q)) =
      (0,resize hd (Fin.append (-n.val) (-q)))
    apply Prod.ext
    · simp
    · funext i
      change -(Fin.append n.val q (Fin.cast hd.symm i)) =
        Fin.append (-n.val) (-q) (Fin.cast hd.symm i)
      generalize Fin.cast hd.symm i = l
      cases l using Fin.addCases <;> simp
  · rfl

end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

private def regroup (A : Type) [AddCommGroup A] [Module ℝ A] (p e s : ℕ) :
    Pads A p e s ≃ₗ[ℝ] (A × V e) × (V p × V p) × ℝ × V s where
  toFun
    | (a,z,l,v,q,w) => ((a,v),(z,q),l,w)
  invFun
    | ((a,v),(z,q),l,w) => (a,z,l,v,q,w)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem padPath : padPathType := by
  intro p e s
  refine ⟨spin (V p),(rotating.2.2 _).1,(rotating.2.2 _).2,?_,?_⟩
  · intro t
    let f : Module.End ℝ (V p) := t.val • LinearMap.id
    have eq : (spin (V p) t).toLinearMap = twist f f := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      rw [twistEval]
      simp [spin,turn,f,sub_eq_add_neg]
      exact ⟨add_comm _ _,add_comm _ _⟩
    rw [eq,twistDet]
  · intro A N _ _ _ _ c
    let J := (spin (V p) 1).symm
    let H := fun t => (regroup A p e s).trans
      ((c.prodCongr ((J.trans (spin (V p) t)).prodCongr
        (LinearEquiv.refl ℝ (ℝ × V s)))).trans (regroup N p e s).symm)
    refine ⟨H,?_⟩
    intro a z l v q w r
    have h : J (z,q) = (-q,z) := by
      apply (spin (V p) 1).symm_apply_eq.mpr
      rw [(rotating.1 _ _ _).2,neg_neg]
    have eq (t) : H t (a,z,l,v,q,w) =
        (r.1,(spin (V p) t (-q,z)).1,l,r.2,(spin (V p) t (-q,z)).2,w) := by
      rw [← h]
      rfl
    refine ⟨?_,?_,eq⟩
    · rw [eq,(rotating.1 _ _ _).1]
    · rw [eq,(rotating.1 _ _ _).2,neg_neg]

end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
set_option maxHeartbeats 2000000

theorem stages : stagesType := by
  intro d e n
  obtain ⟨l,hl,h⟩ := wall.1 d e
  have hr : ∃ r : ℕ, r ≤ 1 ∧ (d+(e+l)+r)%2 = n%2 := by
    by_cases hh : (d+(e+l))%2 = n%2
    · exact ⟨0,by omega⟩
    · exact ⟨1,by omega⟩
  obtain ⟨r,h₁,h₂⟩ := hr
  refine ⟨l,r,hl,h₁,?_⟩
  intro m p hp he
  have ep := Nat.even_iff.mp he
  refine ⟨wall.2.1 m (e+l) (by omega),Nat.even_iff.mpr (by omega),
    Even.neg_one_pow (Even.add (he.mul_right _) he),?_,?_⟩
  · apply Even.neg_one_pow
    rw [add_assoc (m+(e+l))]
    exact Even.add (Nat.even_iff.mpr (by omega)) (show Even ((m-1)*r+(m-1)*r) from ⟨_,rfl⟩) 
  · intro hm
    have eq : d-1 = m-1+p := by omega
    rw [eq,pow_add,he.neg_one_pow,mul_one]

section
variable {T N A D E : Type} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

private lemma orderedDet (L : (T × N) ≃ₗ[ℝ] D) (G : (T × A) ≃ₗ[ℝ] E)
    (r : ℕ) :
    ∃ Q : Module.End ℝ ((E × D) × V r), Q.det = 1 ∧
      ∀ t a u n w, Q ((G (t,a),L (u,n)),w) = ((G (u,a),-L (t,-n)),w) := by
  let f := (G.toLinearMap.comp (LinearMap.inl ℝ T A)).comp
    ((LinearMap.fst ℝ T N).comp L.symm.toLinearMap)
  let g := (L.toLinearMap.comp (LinearMap.inl ℝ T N)).comp
    ((LinearMap.fst ℝ T A).comp G.symm.toLinearMap)
  have hf (u n) : f (L (u,n)) = G (u,0) := by simp [f]
  have hg (t a) : g (G (t,a)) = L (t,0) := by simp [g]
  refine ⟨(twist f g).prodMap LinearMap.id,by
    rw [LinearMap.det_prodMap,twistDet,LinearMap.det_id,mul_one],?_⟩
  intro t a u n w
  have h₁ : G (t,a) + G (u,0) = G (t+u,a) := by rw [← map_add]; simp
  have h₂ : L (u,n) - L (t+u,0) = L (-t,n) := by rw [← map_sub]; simp
  have h₃ : G (t+u,a) + G (-t,0) = G (u,a) := by
    rw [← map_add]; simp [add_comm t u]
  change (twist f g (G (t,a),L (u,n)),w) = _
  rw [twistEval,hf,h₁,hg,h₂,hf,h₃,← map_neg]
  simp
end

private lemma staged {X : TopCat.{0}} {A : PlaneBundle ℝ X} (c : ComplementFrame A)
    (k l : ℕ) (x : X) {T : Type} [AddCommGroup T] [Module ℝ T]
    (g : (T × V k) ≃ₗ[ℝ] A.Fiber x) :
    ∃ G : (T × Stage c k l x) ≃ₗ[ℝ] Extra c l,
      ∀ t a s z, G (t,a,s,z) = (c.i x (g (t,a)) + s.val,z) := by
  obtain ⟨F,hF⟩ := c.trivial x
  obtain ⟨G,hG⟩ := (wallFrame T (V k) _ _ _ ℝ F).1 g
  let e := (LinearEquiv.prodAssoc ℝ T (V k) (Rest c x × V l)).symm.trans
    ((LinearEquiv.prodAssoc ℝ (T × V k) (Rest c x) (V l)).symm.trans
      ((LinearEquiv.prodAssoc ℝ T (V k) (Rest c x)).prodCongr (LinearEquiv.refl ℝ (V l))))
  refine ⟨e.trans (G.prodCongr (LinearEquiv.refl ℝ _)),?_⟩
  intro t a s z
  change (G (t,a,s),z) = _
  rw [hG,hF]

theorem tangentExchange : tangentExchangeType := by
  intro X A c k l Y _ f T N _ _ _ _ D _ _ _ _ _ L g
  choose G hG using fun y => staged c k l (f y) (g y)
  have ex := fun y => exchangeProof (L y) (G y)
  unfold Exchange at ex
  choose b hb using ex
  have eq (y u n a s z) : b y ((a,s,z),L y (u,n)) =
        (-n,c.i (f y) (g y (u,a)) + s.val,z) := by rw [(hb y).1,hG]
  have inv (y u n a s z) :
      (b y).symm (n,c.i (f y) (g y (u,a)) + (s : Rest c (f y)).val,z) =
        ((a,s,z),L y (u,-n)) := by
    apply (b y).injective
    rw [LinearEquiv.apply_symm_apply,eq,neg_neg]
  refine ⟨b,eq,inv,?_,?_⟩
  · intro y r
    obtain ⟨Q,hQ,h⟩ := orderedDet (L y) (G y) r
    refine ⟨Q,hQ,?_⟩
    intro t a s z d w
    obtain ⟨⟨u,n⟩,rfl⟩ := (L y).surjective d
    dsimp only
    rw [(hb y).1,← hG,h]
  intro Z _ p hp hg hi hL
  constructor
  · intro a s v d ha hs hv hd
    let u := fun z => ((L (p z)).symm (d z)).1
    let n := fun z => ((L (p z)).symm (d z)).2
    have hu := hL d hd
    have hc := c.ci.comp (hg u a hu ha)
    apply ((hu.sub hd).prodMk ((hc.add hs).prodMk hv)).congr
    intro z
    have h : L (p z) (u z,n z) = d z := LinearEquiv.apply_symm_apply _ _
    have he := eq (p z) (u z) (n z) (a z) (s z) (v z)
    rw [h] at he
    dsimp only
    rw [he]
    change (L (p z) (u z,0) - d z,_) = (L (p z) (0,-n z),_)
    rw [← h,← map_sub]
    simp
    rfl
  · intro n v hn hv
    let x := fun z => f (p z)
    let a := fun z => c.r (x z) (v z).1
    let s := fun z => residual c (x z) (v z).1
    have ha := c.cr.comp ((f.continuous.comp hp).prodMk hv.fst)
    have h := hi a ha
    apply (h.snd.prodMk ((hv.fst.sub (c.ci.comp ha)).prodMk
      (hv.snd.prodMk (h.fst.sub hn)))).congr
    intro z
    obtain ⟨⟨u,k'⟩,hu⟩ := (g (p z)).surjective (a z)
    have he := inv (p z) u (n z) k' (s z) (v z).2
    rw [hu] at he
    have re : c.i (f (p z)) (a z) + (s z).val = (v z).1 := recombine _ _ _
    rw [re,Prod.mk.eta] at he
    dsimp only
    rw [he,← hu,LinearEquiv.symm_apply_apply]
    dsimp only [Pi.sub_apply]
    rw [← map_sub]
    simp only [Prod.mk_sub_mk,sub_zero,zero_sub]
    rw [← hu,LinearEquiv.symm_apply_apply]
    rfl

theorem endTransport : endTransportType := by
  intro X A c k l x T N U M B D H P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    L W i j ρ α g G hw hg b hb
  let L' := (LinearEquiv.prodAssoc ℝ ℝ T N).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr L)
  let g' := (LinearEquiv.prodAssoc ℝ ℝ T (V k)).trans
    (((LinearEquiv.refl ℝ ℝ).prodCongr g).trans α)
  obtain ⟨F,hF⟩ := staged c k l x g'
  obtain ⟨e,he,_⟩ := exchangeProof L' F
  let tr := (LinearEquiv.prodAssoc ℝ (Stage c k l x) (ℝ × D) P).trans
    ((LinearEquiv.refl ℝ _).prodCongr
      (((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.neg ℝ (M := P))).trans ρ))
  have eq (h t n a s z) : e ((a,s,z),h,L (t,n)) =
          (-n,c.i x (α (h,g (t,a))) + s.val,z) := by
    change e ((a,s,z),L' ((h,t),n)) = _
    rw [he,hF]
    rfl
  refine ⟨e,tr,eq,fun _ _ _ => rfl,?_⟩
  rintro ⟨⟨a,s,z⟩,h,d⟩ q
  obtain ⟨⟨t,n⟩,rfl⟩ := L.surjective d
  change b ((a,s,z),ρ ((h,L (t,n)),-q)) = _
  rw [← hw,hb,hg,eq,← map_neg]
  simp

end IndexGeometry.TOP08.Duality
