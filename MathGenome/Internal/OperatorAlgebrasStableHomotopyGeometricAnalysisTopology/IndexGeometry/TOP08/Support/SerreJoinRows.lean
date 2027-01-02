import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SerreJoinRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SerreJoinFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualCells

noncomputable section
open Classical CategoryTheory HomologicalComplex
open P202Specs.SingularChains (face simplexEquiv boundary chainMap chainFunctor)
open P202.SingularChains P202.PrismHomotopy P202Specs.PrismHomotopy
namespace IndexGeometry.TOP08.SerreJoin.Rows
open DualCells ThickFibre Families FlagComparison ThickCap
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 140000
variable {P Y X W G : Type} [TopologicalSpace P] [TopologicalSpace Y]
  [TopologicalSpace X] [TopologicalSpace W] [AddCommGroup G]
  {i q : ℕ} {R : C(P,Y)} {y : Y} {A : Set X} {B₀ : Set P}

lemma comp (f : C(X,W)) (g : C(W,P)) (x : ZChain X q) :
    push g q (push f q x) = push (g.comp f) q x :=
  (congrArg (fun k => (k.f q).hom x)
    (chainMap_comp ℤ ℤ (TopCat.ofHom f) (TopCat.ofHom g))).symm

lemma ident (x : ZChain X q) : push (.id X) q x = x := by
  change ((chainFunctor ℤ ℤ).map (𝟙 (TopCat.of X))).f q x = _
  rw [CategoryTheory.Functor.map_id]; rfl

lemma natural (f : C(X,W)) (x : ZChain X (q+1)) :
    SerreJoin.bd W q (push f _ x) = push f q (SerreJoin.bd X q x) :=
  congrArg (fun k => k.hom x) (chainMap_boundary ℤ ℤ (TopCat.ofHom f) q)

lemma onSub {f : C(X,W)} {a : C(X,P)} {p : C(W,P)} (hf : ∀ x, p (f x) = a x)
    {x : ZChain X q} (hx : supported (a ⁻¹' B₀) x) :
    supported (p ⁻¹' B₀) (push f q x) := by
  intro t ht
  change t ∈ (Finsupp.mapDomain _ x).support at ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  intro u
  change p (eval (mapped f s) u) ∈ B₀
  rw [mapped_eval,hf]
  exact hx s hs u

lemma cycles {f : C(X,W)} {a : C(X,P)} {p : C(W,P)} (hf : ∀ x, p (f x) = a x)
    {x : ZChain X q} (hx : relCycle (a ⁻¹' B₀) x) :
    relCycle (p ⁻¹' B₀) (push f q x) := by
  cases q with
  | zero => trivial
  | succ n =>
    change supported _ (SerreJoin.bd W n _)
    rw [natural]
    exact onSub hf hx

lemma boundsMap {f : C(X,W)} {a : C(X,P)} {p : C(W,P)} (hf : ∀ x, p (f x) = a x)
    {x : ZChain X q} (hx : relZero (a ⁻¹' B₀) x) :
    relZero (p ⁻¹' B₀) (push f q x) := by
  obtain ⟨w,hw⟩ := hx
  refine ⟨push f _ w,?_⟩
  change supported _ (_ - SerreJoin.bd W q _)
  rw [natural,← map_sub]
  exact onSub hf hw

lemma prism {f g : C(X,W)} {a : C(X,P)} {p : C(W,P)} (hf : ∀ x, p (f x) = a x)
    (H : Over p f g) {x : ZChain X q} (hx : relCycle (a ⁻¹' B₀) x) :
    relZero (p ⁻¹' B₀) (push g q x - push f q x) := by
  obtain ⟨H,hH⟩ := H
  have keep (t : unitInterval) (z : X) (hz : z ∈ a ⁻¹' B₀) : H (t,z) ∈ p ⁻¹' B₀ := by
    change p _ ∈ B₀
    rw [hH,hf]; exact hz
  let F : subPair (a ⁻¹' B₀) ⟶ subPair (p ⁻¹' B₀) :=
    ⟨TopCat.ofHom f,fun z hz => by change f z ∈ _; rw [← H.map_zero_left z]; exact keep 0 z hz⟩
  let K : subPair (a ⁻¹' B₀) ⟶ subPair (p ⁻¹' B₀) :=
    ⟨TopCat.ofHom g,fun z hz => by change g z ∈ _; rw [← H.map_one_left z]; exact keep 1 z hz⟩
  let L : PairHomotopy F K := ⟨H,fun t z => keep t _ z.property⟩
  let D := chainPrism ℤ ℤ L.homotopy
  let d (n) : ZChain X n →ₗ[ℤ] ZChain W (n+1) := (D.hom n (n+1)).hom
  refine ⟨d q x,?_⟩
  change supported _ (_ - SerreJoin.bd W q (d q x))
  cases q with
  | zero =>
    have e := D.comm 0
    rw [dNext_eq_zero _ _ (by simp),prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      zero_add] at e
    have h : push g 0 x = SerreJoin.bd W 0 (d 0 x) + push f 0 x := congrArg (fun k => k.hom x) e
    rw [h,add_sub_cancel_right,sub_self]
    exact sup_zero
  | succ n =>
    have e := D.comm (n+1)
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at e
    have h : push g (n+1) x = d n (SerreJoin.bd X n x) + SerreJoin.bd W (n+1) (d (n+1) x)
      + push f (n+1) x := congrArg (fun k => k.hom x) e
    rw [h,add_sub_cancel_right,add_sub_cancel_right]
    change supported _ (SerreJoin.bd X n x) at hx
    obtain ⟨w,hw⟩ := include_lift hx
    rw [← hw]
    have he : d n (FlagComparison.includeChain _ n w) =
        FlagComparison.includeChain (p ⁻¹' B₀) (n+1)
          (((chainPrism ℤ ℤ (restrictHomotopy L)).hom n (n+1)).hom w) :=
      congrArg (fun k => k.hom w) (chainPrism_subspace ℤ ℤ L n (n+1))
    rw [he]
    exact include_supported _ _

lemma cyc0 : relCycle A (0 : ZChain X q) := by
  cases q with
  | zero => trivial
  | succ n =>
    change supported A (SerreJoin.bd X n 0)
    rw [map_zero]; exact sup_zero

lemma cycSub {x z : ZChain X q} (hx : relCycle A x) (hz : relCycle A z) :
    relCycle A (x-z) := by
  cases q with
  | zero => trivial
  | succ n =>
    change supported A (SerreJoin.bd X n (x-z))
    rw [map_sub]; exact sup_sub hx hz

lemma cycD (x : ZChain X (q+1)) : relCycle A (SerreJoin.bd X q x) := by
  cases q with
  | zero => trivial
  | succ n =>
    change supported A (integralD X n (integralD X (n+1) x))
    rw [integralD_squared]; exact sup_zero

lemma classSub {c : ZChain X q → G} (C : Presents (relCycle A) (relZero A) c)
    {x z} (hx : relCycle A x) (hz : relCycle A z) : c (x-z) = c x - c z := by
  rw [eq_sub_iff_add_eq,← C.1 _ _ (cycSub hx hz) hz,sub_add_cancel]

lemma classEq {c : ZChain X q → G} (C : Presents (relCycle A) (relZero A) c)
    {x z} (hx : relCycle A x) (hz : relCycle A z) (h : relZero A (x-z)) : c x = c z := by
  rw [← sub_eq_zero,← classSub C hx hz]
  exact (C.2.1 _ (cycSub hx hz)).mpr h

variable (E : Encoding R) (B : Set P) (T : Transport R y) (c : ZChain (Fibre R y) q → G)
variable (C : Presents (relCycle (forget R y ⁻¹' B)) (relZero (forget R y ⁻¹' B)) c)

include C in
lemma inverseClass (b : S Y i) {z} (hz : relCycle (forget R y ⁻¹' B) z) :
    c (push (T.u b) q (push (T.back b) q z)) = c z := by
  apply classEq C (cycles (T.forward b) (cycles (T.reverse b) hz)) hz
  rw [comp]
  have h := prism (a := forget R y) (fun _ => rfl) (T.right b) hz
  rwa [ident] at h

include C in
lemma reflect (b : S Y i) {z : ZChain (Family R b) q}
    (hz : relCycle (Families.start R b ⁻¹' B) z) (he : c (push (T.u b) q z) = 0) :
    relZero (Families.start R b ⁻¹' B) z := by
  have h := boundsMap (T.reverse b) ((C.2.1 _ (cycles (T.forward b) hz)).mp he)
  have k := prism (a := Families.start R b) (fun _ => rfl) (T.left b) hz
  rw [comp] at h
  rw [ident] at k
  simpa only [sub_sub_cancel] using relZero_sub h k

def Graph (x : J R B i q) (w : ChainsAt Y G i) : Prop :=
  ∀ b : S Y i, ∃ z : ZChain (Family R b) q, relCycle (Families.start R b ⁻¹' B) z ∧
    (∀ k : Kept R B i q, k.val.σ = b → x k = Families.insert E B b q z k) ∧
    w b = c (push (T.u b) q z)

include C in
lemma graphZero : Graph E B T c (i := i) 0 0 := by
  intro b
  refine ⟨0,cyc0,fun k _ => by rw [map_zero],?_⟩
  rw [map_zero,Finsupp.zero_apply]
  exact ((C.2.1 _ cyc0).mpr (relZero_of_sup sup_zero)).symm

include C in
lemma graphSub {x x' : J R B i q} {w w'} (h : Graph E B T c x w)
    (h' : Graph E B T c x' w') : Graph E B T c (x-x') (w-w') := by
  intro b
  obtain ⟨z,hz,hk,hw⟩ := h b
  obtain ⟨z',hz',hk',hw'⟩ := h' b
  refine ⟨z-z',cycSub hz hz',fun k e => ?_,?_⟩
  · rw [map_sub,Finsupp.sub_apply,Finsupp.sub_apply,hk k e,hk' k e]
  · rw [map_sub,Finsupp.sub_apply,hw,hw',classSub C (cycles (T.forward b) hz)
      (cycles (T.forward b) hz')]

include C in
lemma graphSingle (b : S Y i) {z : ZChain (Family R b) q}
    (hz : relCycle (Families.start R b ⁻¹' B) z) :
    Graph E B T c (Families.insert E B b q z) (Finsupp.single b (c (push (T.u b) q z))) := by
  intro a
  by_cases e : b = a
  · subst a; exact ⟨z,hz,fun _ _ => rfl,Finsupp.single_eq_same⟩
  obtain ⟨u,hu,hk,hw⟩ := graphZero E B T c C a
  refine ⟨u,hu,fun k ha => ?_,?_⟩
  · rw [← hk k ha,coeff_other E B k (fun h => e (h.symm.trans ha))]
    rfl
  · rw [Finsupp.single_eq_of_ne (Ne.symm e)]; exact hw

include C in
lemma unique {x : J R B i q} {w w'} (h : Graph E B T c x w)
    (h' : Graph E B T c x w') : w = w' := by
  have d := graphSub E B T c C h h'
  rw [sub_self] at d
  apply sub_eq_zero.mp
  ext b
  obtain ⟨z,hz,hk,hw⟩ := d b
  have hs : supported (Families.start R b ⁻¹' B) z := by
    apply (sup_iff _).mpr
    intro s hn
    have hp := mt (inside_pack E B s).mp hn
    exact (coeff_same E B s hp z).symm.trans
      (hk ⟨_,hp⟩ (E.pack b s).property).symm
  rw [hw,Finsupp.zero_apply]
  exact (C.2.1 _ (cycles (T.forward b) hz)).mpr (relZero_of_sup (onSub (T.forward b) hs))

include C in
lemma graphAdd {x x' : J R B i q} {w w'} (h : Graph E B T c x w)
    (h' : Graph E B T c x' w') : Graph E B T c (x+x') (w+w') := by
  simpa only [zero_sub,sub_neg_eq_add] using
    graphSub E B T c C h (graphSub E B T c C (graphZero E B T c C) h')

include C in
lemma graphSum {ι : Type} (s : Finset ι) {x : ι → J R B i q} {w : ι → ChainsAt Y G i}
    (H : ∀ a ∈ s, Graph E B T c (x a) (w a)) :
    Graph E B T c (∑ a ∈ s, x a) (∑ a ∈ s, w a) := by
  induction s using Finset.induction_on with
  | empty => simpa using graphZero E B T c C (i := i)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact graphAdd E B T c C (H a (by simp)) (ih fun b hb => H b (by simp [hb]))

include C in
lemma graphSign {x : J R B i q} {w} (h : Graph E B T c x w) (n : ℕ) :
    Graph E B T c ((-1 : ℤ)^n • x) ((-1 : ℤ)^n • w) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simpa only [pow_succ,mul_neg_one,neg_smul,zero_sub] using
      graphSub E B T c C (graphZero E B T c C) ih

lemma twice {H : Type} [AddCommGroup H] (n : ℕ) (x : H) :
    (-1 : ℤ)^n • ((-1 : ℤ)^n • x) = x := by
  rw [smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

lemma inserted (b : S Y i) {z : ZChain (Family R b) q}
    (hz : relCycle (Families.start R b ⁻¹' B) z) :
    Families.insert E B b q z ∈ closed R B i q := by
  cases q with
  | zero => trivial
  | succ n =>
    change v R B i n _ = 0
    rw [Families.vertical,insert_zero E B (SerreJoin.bd _ n z) hz,smul_zero]

lemma decompose {x : J R B i q} (hx : x ∈ closed R B i q) :
    ∃ (s : Finset (S Y i)) (z : ∀ b : S Y i, ZChain (Family R b) q),
      x = ∑ b ∈ s, Families.insert E B b q (z b) ∧
      ∀ b ∈ s, relCycle (Families.start R b ⁻¹' B) (z b) := by
  obtain ⟨s,z,e⟩ := span E B x
  refine ⟨s,z,e,?_⟩
  cases q with
  | zero => exact fun _ _ => trivial
  | succ n =>
    change v R B i n x = 0 at hx
    rw [e,map_sum] at hx
    simp only [Families.vertical,← Finset.smul_sum] at hx
    have d := congrArg (fun u : J R B i n => (-1 : ℤ)^i • u) hx
    rw [twice,smul_zero] at d
    exact (independent E B s (fun b => SerreJoin.bd _ n (z b))).mp d

include C
lemma graphSpan (s : Finset (S Y i)) (z : ∀ b : S Y i, ZChain (Family R b) q)
    (hz : ∀ b ∈ s, relCycle (Families.start R b ⁻¹' B) (z b)) :
    Graph E B T c (∑ b ∈ s, Families.insert E B b q (z b))
      (∑ b ∈ s, Finsupp.single b (c (push (T.u b) q (z b)))) :=
  graphSum E B T c C s (fun b hb => graphSingle E B T c C b (hz b hb))

lemma graphExists {x : J R B i q} (hx : x ∈ closed R B i q) :
    ∃ w, Graph E B T c x w := by
  obtain ⟨s,z,rfl,hz⟩ := decompose E B hx
  exact ⟨_,graphSpan E B T c C s z hz⟩

lemma ker {x : J R B i q} (hx : x ∈ closed R B i q) (hg : Graph E B T c x 0) :
    x ∈ (v R B i q).range := by
  obtain ⟨s,z,rfl,hz⟩ := decompose E B hx
  have he := unique E B T c C (graphSpan E B T c C s z hz) hg
  apply AddSubgroup.sum_mem
  intro b hb
  have h := congrArg (fun w : ChainsAt Y G i => w b) he
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem b hb
    (fun a _ ha => Finsupp.single_eq_of_ne (Ne.symm ha)),Finsupp.single_eq_same,
    Finsupp.zero_apply] at h
  obtain ⟨u,hu⟩ := reflect B T c C b (hz b hb) h
  have d := insert_zero E B _ hu
  change Families.insert E B b q (z b - SerreJoin.bd _ q u) = 0 at d
  rw [map_sub,sub_eq_zero] at d
  refine ⟨(-1 : ℤ)^i • Families.insert E B b _ u,?_⟩
  rw [map_zsmul,Families.vertical,twice,d]

lemma image (x : J R B i (q+1)) : Graph E B T c (v R B i q x) 0 := by
  obtain ⟨s,z,rfl⟩ := span E B x
  rw [map_sum,← Finset.sum_const_zero (s := s) (M := ChainsAt Y G i)]
  apply graphSum E B T c C
  intro b _
  have hz : relCycle (Families.start R b ⁻¹' B) (SerreJoin.bd _ q (z b)) := cycD _
  have hb : relZero (Families.start R b ⁻¹' B) (SerreJoin.bd _ q (z b)) := by
    refine ⟨z b,?_⟩
    change supported _ (SerreJoin.bd _ q (z b) - SerreJoin.bd _ q (z b))
    rw [sub_self]; exact sup_zero
  have h := graphSign E B T c C (graphSingle E B T c C b hz) i
  rw [(C.2.1 _ (cycles (T.forward b) hz)).mpr (boundsMap (T.forward b) hb),
      Finsupp.single_zero,smul_zero] at h
  rw [Families.vertical]
  exact h

lemma ontoGraph (w : ChainsAt Y G i) : ∃ x ∈ closed R B i q, Graph E B T c x w := by
  choose z hz he using C.2.2
  let u (b : S Y i) := push (T.back b) q (z (w b))
  have hu (b : S Y i) : relCycle (Families.start R b ⁻¹' B) (u b) :=
    cycles (T.reverse b) (hz _)
  refine ⟨_,AddSubgroup.sum_mem (closed R B i q) (t := w.support)
    (fun b _ => inserted E B b (hu b)),?_⟩
  have e := graphSpan E B T c C w.support u (fun b _ => hu b)
  have d (b : S Y i) : c (push (T.u b) q (u b)) = w b :=
    (inverseClass B T c C b (hz _)).trans (he _)
  simp only [d] at e
  change Graph E B T c _ (w.sum Finsupp.single) at e
  rwa [Finsupp.sum_single] at e

lemma faceClass (b : S Y (i+1)) (a : Fin (i+2)) {z : ZChain (Family R b) q}
    (hz : relCycle (Families.start R b ⁻¹' B) z) :
    c (push (T.u (face a b)) q (push (reindex R b a) q z)) = c (push (T.u b) q z) := by
  have hr : ∀ x, Families.start R (face a b) (reindex R b a x) = Families.start R b x :=
    fun _ => rfl
  symm
  apply classEq C (cycles (T.forward b) hz) (cycles (T.forward _) (cycles hr hz))
  rw [comp]
  exact prism (f := (T.u (face a b)).comp (reindex R b a)) (a := Families.start R b)
    (fun x => T.forward (face a b) (reindex R b a x)) (T.faces b a) hz

lemma faceSingle (b : S Y (i+1)) {z : ZChain (Family R b) q}
    (hz : relCycle (Families.start R b ⁻¹' B) z) :
    Graph E B T c (h R B i q (Families.insert E B b q z))
      (boundary ℤ G (TopCat.of Y) i (Finsupp.single b (c (push (T.u b) q z)))) := by
  rw [Families.horizontal,boundary_single]
  apply graphSum E B T c C
  intro a _
  rw [← faceClass B T c C b a hz]
  exact graphSign E B T c C (graphSingle E B T c C _ (cycles
    (f := reindex R b a) (p := Families.start R (face a b)) (fun _ => rfl) hz)) _

lemma facesGraph {x : J R B (i+1) q} (hx : x ∈ closed R B (i+1) q)
    {w} (hw : Graph E B T c x w) : Graph E B T c (h R B i q x) (diff w) := by
  have d : diff w = boundary ℤ G (TopCat.of Y) i w := by
    conv => rhs; arg 2; rw [← Finsupp.sum_single w]
    rw [Finsupp.sum,map_sum]
    exact Finset.sum_congr rfl fun s _ => (boundary_single ℤ G (TopCat.of Y) i s _).symm
  obtain ⟨s,z,rfl,hz⟩ := decompose E B hx
  rw [d,unique E B T c C hw (graphSpan E B T c C s z hz),map_sum,map_sum]
  exact graphSum E B T c C s (fun b hb => faceSingle E B T c C b (hz b hb))

omit C in
lemma evaluateSingle (V : S P q → ℤ) (e : J R B i q →+ ZChain Y i)
    (he : ∀ s, e (gen B s) = Finsupp.single s.σ (V s.τ))
    (b : S Y i) (z : ZChain (Family R b) q) :
    Finsupp.single b ((push (Families.start R b) q z).sum (fun s m => m * V s)) =
      e (Families.insert E B b q z) := by
  change Finsupp.singleAddHom b (extend V (push (Families.start R b) q z)) = _
  rw [Families.expand z,map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,map_zsmul,push_single,extend_single,
      one_smul,insert_single,he,(E.pack b s).property,E.tau]
  rfl

lemma evaluateGraph (V : S P q → ℤ) (value : G →+ ℤ)
    (hv : ∀ z, relCycle (forget R y ⁻¹' B) z →
      value (c z) = (push (forget R y) q z).sum (fun s m => m * V s))
    (e : J R B i q →+ ZChain Y i) (he : ∀ s, e (gen B s) = Finsupp.single s.σ (V s.τ))
    {x : J R B i q} (hx : x ∈ closed R B i q) {w} (hw : Graph E B T c x w) :
    w.sum (fun s m => Finsupp.single s (value m)) = e x := by
  let L (s : S Y i) := (Finsupp.singleAddHom s).comp value
  change Finsupp.liftAddHom L w = _
  obtain ⟨s,z,rfl,hz⟩ := decompose E B hx
  rw [unique E B T c C hw (graphSpan E B T c C s z hz),map_sum,map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finsupp.liftAddHom_apply_single]
  change Finsupp.single b (value (c (push (T.u b) q (z b)))) = _
  have p : (forget R y).comp (T.u b) = Families.start R b := ContinuousMap.ext (T.forward b)
  rw [hv _ (cycles (T.forward b) (hz b hb)),comp,p]
  exact evaluateSingle E B V e he b _

lemma edgeGraph {z : ZChain (Fibre R y) q} (hz : relCycle (forget R y ⁻¹' B) z) :
    ∃ x ∈ closed R B 0 q, Graph E B T c x
      (Finsupp.single ((simplexEquiv (TopCat.of Y) 0).symm (.const _ y)) (c z)) ∧
      supported B (ε R B q x - push (forget R y) q z) := by
  let b : S Y 0 := (simplexEquiv (TopCat.of Y) 0).symm (.const _ y)
  have hu := cycles (T.reverse b) hz
  refine ⟨_,inserted E B b hu,?_,?_⟩
  · have d := graphSingle E B T c C b hu
    rwa [inverseClass B T c C b hz] at d
  · have d := Families.augmentation E B b (push (T.back b) q z)
    rw [comp,show (Families.start R b).comp (T.back b) = forget R y from
      ContinuousMap.ext (T.reverse b)] at d
    exact d

omit C in
lemma closedFace {x : J R B (i+1) q} (hx : x ∈ closed R B (i+1) q) :
    h R B i q x ∈ closed R B i q := by
  cases q with
  | zero => trivial
  | succ n =>
    change v R B (i+1) n x = 0 at hx
    change v R B i n _ = 0
    simpa only [hx,map_zero,zero_add] using SerreJoin.hv R B i n x

omit C in
theorem present : statement := by
  intro P Y G _ _ _ R y q E B T c C
  have ex (i) (x : J R B i q) : ∃ w, x ∈ closed R B i q → Graph E B T c x w := by
    by_cases hx : x ∈ closed R B i q
    · obtain ⟨w,hw⟩ := graphExists E B T c C hx
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose π hp using ex
  refine ⟨π,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨fun x z hx hz => ?_,fun x hx => ?_,fun w => ?_⟩
    · exact unique E B T c C (hp i _ ((closed R B i q).add_mem hx hz))
        (graphAdd E B T c C (hp i x hx) (hp i z hz))
    · constructor
      · intro e
        have h := hp i x hx
        rw [e] at h
        exact ker E B T c C hx h
      · rintro ⟨u,rfl⟩
        exact unique E B T c C (hp i _ hx) (image E B T c C u)
    · obtain ⟨x,hx,h⟩ := ontoGraph E B T c C w
      exact ⟨x,hx,unique E B T c C (hp i x hx) h⟩
  · intro i x hx
    exact unique E B T c C (hp i _ (closedFace B hx)) (facesGraph E B T c C hx (hp _ x hx))
  · intro i b z hz
    exact unique E B T c C (hp i _ (inserted E B b hz)) (graphSingle E B T c C b hz)
  · intro z hz
    obtain ⟨x,hx,hg,he⟩ := edgeGraph E B T c C hz
    refine ⟨x,hx,?_,he⟩
    rw [unique E B T c C (hp 0 x hx) hg,Finsupp.sum_single_index (by rfl)]
  · intro V _ value hv i e he x hx
    exact evaluateGraph E B T c C V value hv e he hx (hp i x hx)

end IndexGeometry.TOP08.SerreJoin.Rows
