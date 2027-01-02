import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexThomModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexThomTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexThomPermutation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexThomCubes

noncomputable section
open JointGeometry.Spectra.Specs Topology TopologicalSpace
open scoped OnePoint
open IndexGeometry.TOP05.ComplexThomTransitionSpec (loops prepend)
open IndexGeometry.TOP05.ComplexThomPermutation (surj_eval)
namespace IndexGeometry.TOP05.ComplexThomModel
open OrthogonalSpec ConvolutionSpec ThomLevels ThomRingSpec
open private intoK mappingCG mapLaw smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
open private compactlyGenerated_kification continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {A : Utower} (R : ThomRingSpec.Ring A) {a b c : ℕ}

theorem loopCG (a : ℕ) : IsCGWH (loops A a) := mappingCG (A.cg a)

abbrev Loop (A : Utower) (a : ℕ) := BasedMap (compactify (V a)) (A.level a)

def atVec (f : Loop A a) (v : V a) := ComplexThomTransitionSpec.ev (A := A) f v

theorem loop_ext {f g : Loop A a} (h : ∀ v, atVec f v = atVec g v) : f = g :=
  ComplexThomTransition.eval_ext (A := A) (m := a) (f := f) (g := g) h

def joinSphere : OnePoint (V a) × OnePoint (V b) → OnePoint (V (a+b))
  | (.some x,.some y) => OnePoint.some (joinV x y)
  | _ => ∞

theorem joinSphere_cont :
    Continuous (joinSphere (a := a) (b := b)) := by
  obtain ⟨e,h₀,h⟩ := exteriorOfHausdorff (V a) (V b)
  let t : V a × V b ≃ₜ V (a+b) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (V a) (V b)).symm.toHomeomorph.trans
      (split a b).symm.toHomeomorph
  let X := compactify (V a)
  let Y := compactify (V b)
  let : CompactSpace X := inferInstanceAs (CompactSpace (OnePoint (V a)))
  let : CompactSpace Y := inferInstanceAs (CompactSpace (OnePoint (V b)))
  let : T2Space X := inferInstanceAs (T2Space (OnePoint (V a)))
  let : T2Space Y := inferInstanceAs (T2Space (OnePoint (V b)))
  refine (t.onePointCongr.continuous.comp
    (e.continuous.comp (smashFacts X Y).1)).congr ?_
  rintro ⟨x,y⟩
  change t.onePointCongr (e (SpaceBridge.smashPoint X Y x y)) = _
  cases x using OnePoint.rec with
  | infty =>
    rw [smashBase (X := X) (A := Y) (x := ∞) (a := y) (Or.inl rfl),h₀]
    cases y using OnePoint.rec <;> rfl
  | coe x =>
    cases y using OnePoint.rec with
    | infty => rw [smashBase (X := X) (A := Y) (x := OnePoint.some x) (a := ∞) (Or.inr rfl),h₀]; rfl
    | coe y =>
      change t.onePointCongr (e (pairClass (X := X) (Y := Y) _ _)) = _
      rw [h]
      rfl

def blockValue (f : Loop A a) (g : Loop A b) : OnePoint (V (a+b)) → A.level (a+b)
  | .some x => R.mul a b (atVec f (Convolution.fstV a b x))
      (atVec g (Convolution.sndV a b x))
  | .infty => A.pt _

theorem block_join (f : Loop A a) (g : Loop A b)
    (v : OnePoint (V a)) (w : OnePoint (V b)) :
    blockValue R f g (joinSphere (v,w)) = R.mul a b (f v) (g w) := by
  cases v using OnePoint.rec with
  | infty =>
    have hf : f ∞ = A.pt a := f.point_eq
    rw [hf,R.left]
    cases w using OnePoint.rec <;> rfl
  | coe v =>
    cases w using OnePoint.rec with
    | infty =>
      have hg : g ∞ = A.pt b := g.point_eq
      rw [hg,R.right]
      rfl
    | coe w => simp [blockValue,joinSphere,atVec,ComplexThomTransitionSpec.ev]

theorem block_family {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : K → Loop A a) (g : K → Loop A b)
    (hf : Continuous (fun p : K × OnePoint (V a) => f p.1 p.2))
    (hg : Continuous (fun p : K × OnePoint (V b) => g p.1 p.2)) :
    Continuous (fun p : K × OnePoint (V (a+b)) => blockValue R (f p.1) (g p.1) p.2) := by
  let q := Prod.map (id : K → K) (joinSphere (a := a) (b := b))
  have hq : Continuous q := continuous_id.prodMap joinSphere_cont
  have hs : Function.Surjective q := by
    rintro ⟨k,x⟩
    cases x using OnePoint.rec with
    | infty => exact ⟨(k,∞,∞),rfl⟩
    | coe x =>
      obtain ⟨u,v,rfl⟩ := Convolution.decomp x
      exact ⟨(k,OnePoint.some u,OnePoint.some v),rfl⟩
  apply (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
  refine ((R.cont a b).comp (@intoK.{0} _ (A.level a × A.level b) _ instTopologicalSpaceProd _ _ ((hf.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (hg.comp (continuous_fst.prodMk continuous_snd.snd))))).congr ?_
  intro p
  exact (block_join R _ _ _ _).symm

def block (f : Loop A a) (g : Loop A b) : Loop A (a+b) :=
  ⟨⟨blockValue R f g, by
    have h := block_family R (K := Unit) (fun _ => f) (fun _ => g)
      (f.hom.continuous.comp continuous_snd) (g.hom.continuous.comp continuous_snd)
    exact h.comp (continuous_const (y := () ) |>.prodMk continuous_id)⟩,rfl⟩

theorem eval_family {K : Type} [TopologicalSpace K]
    {f : K → Loop A a} (hf : Continuous (Y := loops A a) f) :
    Continuous (fun p : K × OnePoint (V a) => f p.1 p.2) :=
  (ComplexThomTransition.eval_cont A a).comp ((hf.comp continuous_fst).prodMk continuous_snd)

theorem block_cont (a b : ℕ) :
    Continuous (X := Spaces.product (loops A a) (loops A b)) (Y := loops A (a+b))
      (fun p => block R p.1 p.2) := by
  let P := Spaces.product (loops A a) (loops A b)
  let : UCompactlyGeneratedSpace.{0} P :=
    @compactlyGenerated_kification.{0} (loops A a × loops A b) instTopologicalSpaceProd
  apply continuous_from_uCompactlyGeneratedSpace
  intro K u
  have hu : Continuous (Y := loops A a × loops A b) u :=
    @Continuous.comp K P (loops A a × loops A b) _ _ instTopologicalSpaceProd u id (@continuous_from_kification_id.{0} (loops A a × loops A b) instTopologicalSpaceProd) u.continuous
  let : UCompactlyGeneratedSpace.{0} K :=
    uCompactlyGeneratedSpace_of_isClosed fun _ h => h K (ContinuousMap.id K)
  apply ComplexThomTransition.loop_cont
  exact block_family R (fun k => (u k).1) (fun k => (u k).2)
    (eval_family hu.fst) (eval_family hu.snd)

theorem block_eval (f : Loop A a) (g : Loop A b) (u : V a) (v : V b) :
    atVec (block R f g) (joinV u v) = R.mul a b (atVec f u) (atVec g v) :=
  block_join R f g (OnePoint.some u) (OnePoint.some v)

theorem block_left (g : Loop A b) :
    block R (BasedMap.const (compactify (V a)) (A.level a)) g =
      BasedMap.const _ _ := by
  apply loop_ext
  intro w
  obtain ⟨u,v,rfl⟩ := Convolution.decomp w
  rw [block_eval]
  exact R.left _ _ _

theorem block_right (f : Loop A a) :
    block R f (BasedMap.const (compactify (V b)) (A.level b)) =
      BasedMap.const _ _ := by
  apply loop_ext
  intro w
  obtain ⟨u,v,rfl⟩ := Convolution.decomp w
  rw [block_eval]
  exact R.right _ _ _

open JointTopology.Bundles.Frames

def one : Loop A 0 := by
  let z : V 0 → Std ℂ 0 := fun _ => 0
  have hp : IsProperMap z := (show Continuous z from continuous_const).isProperMap
  have hc := OnePoint.continuous_map hp.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hp).2)
  exact (R.η 0).comp ⟨⟨OnePoint.map z,hc⟩,rfl⟩

theorem block_one (f : Loop A a) : block R f (one R) = f := by
  apply loop_ext
  intro v
  have hv : joinV v (0 : V 0) = v := Convolution.joinZero _ _
  rw [← hv,block_eval,hv]
  change R.mul a 0 _ (R.η 0 (OnePoint.some 0)) = _
  have h : (finAddFlip : Fin (0+a) ≃ Fin (a+0)) = finCongr (Nat.zero_add a) := by
    ext ⟨i,hi⟩
    rw [finAddFlip_apply_mk_right (Nat.zero_le _) hi]
    rfl
  rw [← R.symm,h]
  exact R.one _ _

/-- Coordinate formulas needed of the geometric action on imaginary loops. -/
structure Action (R : ThomRingSpec.Ring A) where
  act : ∀ {m n}, J m n → Loop A m → Loop A n
  valid : IsSpectrum ⟨loops A,act⟩
  natural : ∀ {a b c d} (i : J a c) (j : J b d) f g,
    block R (act i f) (act j g) = act (directSum i j) (block R f g)
  flip : ∀ a b (f : Loop A (b+a)) (x : V a) (y : V b),
    atVec (act (Convolution.sw b a) f) (joinV x y) =
      R.act finAddFlip (atVec f (joinV y x))
  reassociate : ∀ a b c (f : Loop A (a+(b+c))) (x : V a) (y : V b) (z : V c),
    atVec (act (Convolution.re a b c) f) (joinV (joinV x y) z) =
      R.act (finCongr (Nat.add_assoc a b c)).symm (atVec f (joinV x (joinV y z)))

variable {R} (D : Action R)

def spectrum : Sp.{0} := ⟨⟨loops A,D.act⟩,D.valid⟩

def pairing : Pairing (spectrum D) (spectrum D) (spectrum D) where
  pair _ _ := block R
  cont := block_cont R
  left _ _ := block_left R
  right _ _ := block_right R
  nat := D.natural

theorem ringLaws : ComplexThomModelSpec.laws (spectrum D) (pairing D) (one R) := by
  refine ⟨fun _ f => block_one R f,?_,?_⟩
  · intro a b j hj f g
    have he : j = Convolution.sw b a := by
      apply Convolution.jext
      intro v
      obtain ⟨x,y,rfl⟩ := Convolution.decomp v
      exact ⟨_,Convolution.ofReal (hj x y),Convolution.sSw x y⟩
    subst j
    change D.act _ (block R g f) = block R f g
    apply loop_ext
    intro v
    obtain ⟨x,y,rfl⟩ := Convolution.decomp v
    rw [D.flip,block_eval R g f y x,block_eval R f g x y,R.symm]
  · intro a b c j hj f g h
    have he : j = Convolution.re a b c := by
      apply Convolution.jext
      intro v
      obtain ⟨x,w,rfl⟩ := Convolution.decomp v
      obtain ⟨y,z,rfl⟩ := Convolution.decomp w
      exact ⟨_,Convolution.ofReal (hj x y z),Convolution.sRe x y z⟩
    subst j
    change block R (block R f g) h = D.act _ (block R f (block R g h))
    apply loop_ext
    intro v
    obtain ⟨w,z,rfl⟩ := Convolution.decomp v
    obtain ⟨x,y,rfl⟩ := Convolution.decomp w
    rw [D.reassociate,block_eval R (block R f g) h (joinV x y) z,block_eval R f g x y,
      block_eval R f (block R g h) x (joinV y z),block_eval R g h y z,← R.assoc,
      ← R.comp,Equiv.self_trans_symm,R.id]

section
variable (R : ThomRingSpec.Ring A) (r : ℕ)
  (e : V (2*r) ≃ₜ Std ℂ r) (σ : Fin (r+r) ≃ Fin (2*r))

/-- Adjoin the missing complex rank using the imaginary loop coordinates,
then reorder the resulting complex axes. -/
def stabilize (v : OnePoint (V (2*r))) (x : A.level r) : A.level (2*r) :=
  R.act σ (R.mul r r (R.η r (e.onePointCongr v)) x)

theorem stabilize_cont {K : Type} [TopologicalSpace K] [UCompactlyGeneratedSpace.{0} K]
    {v : K → OnePoint (V (2*r))} {x : K → A.level r}
    (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun k => stabilize R r e σ (v k) (x k)) := by
  have h := ((R.η r).hom.continuous.comp (e.onePointCongr.continuous.comp hv)).prodMk hx
  exact (R.act σ).hom.continuous.comp ((R.cont r r).comp
    (@intoK.{0} K (A.level r × A.level r) _ instTopologicalSpaceProd _ _ h))

def stabilizationLoop (x : A.level r) : Loop A (2*r) where
  hom := ⟨fun v => stabilize R r e σ v x,stabilize_cont (K := OnePoint (V (2*r))) R r e σ continuous_id continuous_const⟩
  point_eq := by
    change R.act σ (R.mul r r (R.η r (compactify _).point) x) = _
    rw [(R.η r).point_eq]
    change R.act σ (R.mul r r (A.pt r) x) = _
    rw [R.left]
    exact (R.act σ).point_eq

def comparisonMap : BasedMap (A.level r) (loops A (2*r)) where
  hom := ⟨stabilizationLoop R r e σ,by
    let : UCompactlyGeneratedSpace.{0} (A.level r) := (A.cg r).1
    let : UCompactlyGeneratedSpace.{0} (compactify (V (2*r))) :=
      inferInstanceAs (UCompactlyGeneratedSpace.{0} (OnePoint (V (2*r))))
    apply (mapLaw (stabilizationLoop R r e σ)).mpr
    let P := Spaces.product (compactify (V (2*r))) (A.level r)
    let : UCompactlyGeneratedSpace.{0} P :=
      @compactlyGenerated_kification.{0} (OnePoint (V (2*r)) × A.level r) instTopologicalSpaceProd
    have h : Continuous (X := P) (Y := OnePoint (V (2*r)) × A.level r) id :=
      @continuous_from_kification_id.{0} (OnePoint (V (2*r)) × A.level r) instTopologicalSpaceProd
    exact stabilize_cont (K := P) R r e σ h.fst h.snd⟩
  point_eq := by
    apply loop_ext
    intro v
    change R.act σ (R.mul r r _ (A.pt r)) = A.pt _
    rw [R.right]
    exact (R.act σ).point_eq
end

theorem comparison_zero (R : ThomRingSpec.Ring A) (e : V 0 ≃ₜ Std ℂ 0)
    (σ : Fin 0 ≃ Fin 0) :
    comparisonMap R 0 e σ (R.η 0 (OnePoint.some 0)) = one R := by
  apply loop_ext
  intro v
  have hs : σ = Equiv.refl (Fin 0) := by ext i; exact Fin.elim0 i
  subst σ
  change R.act (Equiv.refl (Fin 0))
    (R.mul 0 0 (R.η 0 (OnePoint.some (e v))) (R.η 0 (OnePoint.some 0))) =
    R.η 0 (OnePoint.some 0)
  rw [R.id,R.add]
  exact congrArg (fun w => R.η 0 (OnePoint.some w)) (Subsingleton.elim _ _)

open ComplexThomTransitionSpec (slots interleave pack tr)

/-- Pair consecutive imaginary directions, reversing their order within
each pair to compensate for the real/imaginary shuffle. -/
def packHomeomorph (r : ℕ) : V (2*r) ≃ₜ Std ℂ r where
  toFun := pack r
  invFun z := WithLp.toLp 2 fun j =>
    let p := (slots r).symm j
    if p.2 = 0 then (z p.1).im else (z p.1).re
  left_inv := by
    intro v
    ext j
    obtain ⟨⟨i,t⟩,rfl⟩ := (slots r).surjective j
    fin_cases t <;> simp [pack]
  right_inv := by
    intro z
    funext i
    simp [pack]
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin (2*r) => ℝ) (slots r (i,1))).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin (2*r) => ℝ) (slots r (i,0))))
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    dsimp
    split <;> fun_prop

def evenMap (R : ThomRingSpec.Ring A) (r : ℕ) :
    BasedMap (A.level r) (loops A (2*r)) :=
  comparisonMap R r (packHomeomorph r) (interleave r)

theorem evenMap_zero (R : ThomRingSpec.Ring A) :
    evenMap R 0 (R.η 0 (OnePoint.some 0)) = one R :=
  comparison_zero R _ _

open ThomRingSpec (sum)

open ComplexThomTransition (middle middle_mul interleave_left interleave_right moveV)
open private al am ar bl bm br from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexThomTransition

theorem midIndex :
    (middle a b).trans ((interleave (a+b)).trans (finCongr (Nat.mul_add 2 a b))) =
      sum (interleave a) (interleave b) := by
  ext i
  cases i using Fin.addCases <;> rename_i i <;> cases i using Fin.addCases <;>
    simp only [Equiv.trans_apply,middle,sum,finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
      finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,interleave_left,interleave_right,
      al,am,ar,bl,bm,br,Equiv.refl_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd] <;>
    simp [slots,finProdFinEquiv] <;> omega

theorem pack_split (v : V (2*(a+b))) :
    let t := moveV (Nat.mul_add 2 a b) v
    pack (a+b) v = Fin.append (pack a (Convolution.fstV _ _ t))
      (pack b (Convolution.sndV _ _ t)) := by
  intro t
  have hl (i : Fin a) (j : Fin 2) :
      v (slots (a+b) (i.castAdd b,j)) = Convolution.fstV (2*a) (2*b) t (slots a (i,j)) := by
    change v _ = v ((finCongr (Nat.mul_add 2 a b)).symm ((slots a (i,j)).castAdd (2*b)))
    apply congrArg v.ofLp
    ext
    simp [slots,finProdFinEquiv]
  have hr (i : Fin b) (j : Fin 2) :
      v (slots (a+b) (i.natAdd a,j)) = Convolution.sndV (2*a) (2*b) t (slots b (i,j)) := by
    change v _ = v ((finCongr (Nat.mul_add 2 a b)).symm ((slots b (i,j)).natAdd (2*a)))
    apply congrArg v.ofLp
    ext
    simp [slots,finProdFinEquiv]
    omega
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact Complex.ext (hl i 1) (hl i 0)
  | right i => rw [Fin.append_right]; exact Complex.ext (hr i 1) (hr i 0)

theorem loop_heq (R : ThomRingSpec.Ring A) {m n : ℕ} (h : m = n)
    (f : Loop A m) (g : Loop A n)
    (eq : ∀ v, R.act (finCongr h) (atVec f v) = atVec g (moveV h v)) :
    HEq f g := by
  subst n
  apply heq_of_eq
  apply loop_ext
  intro v
  exact (R.id _ _).symm.trans (eq v)

theorem evenMap_mul (R : ThomRingSpec.Ring A) (x : A.level a) (y : A.level b) :
    HEq (evenMap R (a+b) (R.mul a b x y))
      (block R (evenMap R a x) (evenMap R b y)) := by
  apply loop_heq R (Nat.mul_add 2 a b)
  intro v
  let u := moveV (Nat.mul_add 2 a b) v
  let p := Convolution.fstV (2*a) (2*b) u
  let q := Convolution.sndV (2*a) (2*b) u
  have hu : moveV (Nat.mul_add 2 a b) v = joinV p q :=
    ((split (2*a) (2*b)).symm_apply_apply u).symm
  rw [hu,block_eval R (evenMap R a x) (evenMap R b y) p q]
  change R.act (finCongr (Nat.mul_add 2 a b))
    (R.act (interleave (a+b)) (R.mul _ _ (R.η _ (OnePoint.some (pack (a+b) v))) (R.mul a b x y))) =
    R.mul _ _ (R.act (interleave a) (R.mul a a (R.η a (OnePoint.some (pack a p))) x))
      (R.act (interleave b) (R.mul b b (R.η b (OnePoint.some (pack b q))) y))
  have hp : pack (a+b) v = Fin.append (pack a p) (pack b q) := pack_split v
  rw [hp,← R.add,← middle_mul,← R.comp,← R.comp,midIndex,R.natural]

open ComplexThomModelSpec

theorem tr_apply {X Y : BasedSpace.{0}} (h : X = Y) (x : X) :
    tr h x = cast (congrArg (fun Z : BasedSpace.{0} => ↥Z) h) x := by
  subst Y
  rfl

variable {E : U} (h : ∀ r, E.obj.stage (2*r) = A.level r)

def stageMap (R : ThomRingSpec.Ring A) (r : ℕ) :
    BasedMap (E.obj.stage (2*r)) (loops A (2*r)) := (evenMap R r).comp (tr (h r))

theorem stageMap_apply (R : ThomRingSpec.Ring A) (r : ℕ) (x : A.level r) :
    stageMap h R r (cast (congrArg (fun Z : BasedSpace.{0} => ↥Z) (h r).symm) x) =
      evenMap R r x := by
  change evenMap R r (tr (h r) _) = _
  rw [tr_apply,cast_cast,cast_eq]

theorem modelOfComparison (e : L.obj (restrict (spectrum D)) ≅ L.obj E)
    (test : ∀ r, stageTest E (spectrum D) e (2*r) (stageMap h R r)) :
    model R E h := by
  refine ⟨spectrum D,pairing D,one R,e,stageMap h R,ringLaws D,test,?_,?_⟩
  · exact (stageMap_apply h R 0 _).trans (evenMap_zero R)
  intro r s X
  let q := pairing D
  let f := stageMap h R r
  let g := stageMap h R s
  let t : BasedMap X ((spectrum D).val.level (2*r+2*s)) :=
    Convolution.smashDesc (X := E.obj.stage (2*r)) (Y := E.obj.stage (2*s))
      (fun x y => q.pair _ _ (f x) (g y))
      ((q.cont _ _).comp (Convolution.kpMap f g))
      (fun y => by rw [f.point_eq]; exact q.left _ _ _)
      (fun x => by rw [g.point_eq]; exact q.right _ _ _)
  refine ⟨t,t,.refl _,?_⟩
  intro x y p
  refine ⟨rfl,?_⟩
  change HEq (block R (evenMap R r (tr (h r) x)) (evenMap R s (tr (h s) y))) _
  let u := cast (congrArg (fun Z : BasedSpace.{0} => ↥Z) (h r)) x
  let v := cast (congrArg (fun Z : BasedSpace.{0} => ↥Z) (h s)) y
  rw [tr_apply,tr_apply]
  exact (evenMap_mul R u v).symm.trans (heq_of_eq (stageMap_apply h R (r+s) (R.mul r s u v)).symm)
end IndexGeometry.TOP05.ComplexThomModel

namespace IndexGeometry.TOP05.ComplexThomModel
open OrthogonalSpec ConvolutionSpec ThomLevels
open scoped RealInnerProductSpace
open private ev from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
variable {a b c d : ℕ}

/-- A complex normal vector written as a real and an imaginary part. -/
def normal (p : Total a b × V b) : Prop := ∀ x, ⟪p.2,p.1.emb x⟫ = 0
abbrev Double (a b : ℕ) := {p : Total a b × V b // normal p}

theorem normal_closed : IsClosed {p : Total a b × V b | normal p} := by
  simp only [normal,Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  exact isClosed_eq (continuous_snd.inner
    (((continuous_apply x).comp closed_coords.continuous.fst).comp continuous_fst)) continuous_const

instance : LocallyCompactSpace (Double a b) :=
  (normal_closed (a := a) (b := b)).isClosedEmbedding_subtypeVal.locallyCompactSpace

namespace Double
def re (p : Double a b) := p.val.1
def im (p : Double a b) : Total a b := ⟨p.re.emb,p.val.2,p.property⟩
theorem imPerp (p : Double a b) (x : V a) : ⟪p.im.vec,p.re.emb x⟫ = 0 := p.property x
def push (p : Double a b) (x : V a) := p.im.vec + p.re.emb x

def expand (w : Double a b × V a) : Total a b × V b := (w.1.re,w.1.push w.2)

theorem expand_cont : Continuous (expand (a := a) (b := b)) := by
  have h : Continuous (fun p : Double a b × V a => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact h.fst.prodMk (h.snd.add (ev.comp (h.fst.prodMk continuous_snd)))

theorem expand_inj : Function.Injective (expand (a := a) (b := b)) := by
  rintro ⟨⟨⟨p,u⟩,hu⟩,x⟩ ⟨⟨⟨q,v⟩,hv⟩,y⟩ h
  change (p,u + p.emb x) = (q,v + q.emb y) at h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  have e : x = y := by
    apply ext_inner_right ℝ
    intro t
    have s := congrArg (fun z => ⟪z,p.emb t⟫) h
    simp only [inner_add_left,hu t,hv t,zero_add,p.emb.inner_map_map] at s
    exact s
  subst y
  have := add_right_cancel h
  subst v
  rfl

theorem expand_surj : Function.Surjective (expand (a := a) (b := b)) := by
  rintro ⟨p,y⟩
  obtain ⟨_,⟨x,rfl⟩,h⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K := LinearMap.range p.emb.toLinearMap) y
  refine ⟨(⟨(p,y-p.emb x),?_⟩,x),Prod.ext rfl (sub_add_cancel _ _)⟩
  intro z
  rw [real_inner_comm]
  exact h _ ⟨z,rfl⟩

def pull (p : Total a b) (y : V b) : V a :=
  WithLp.toLp 2 fun i => ⟪y,p.emb (EuclideanSpace.single i 1)⟫

theorem pull_cont : Continuous (fun z : Total a b × V b => pull z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin a => ℝ)).comp
  exact continuous_pi fun i => continuous_snd.inner
    (((continuous_apply (EuclideanSpace.single i 1)).comp closed_coords.continuous.fst).comp
      continuous_fst)

theorem pull_push (p : Double a b) (x : V a) : pull p.re (p.push x) = x := by
  ext i
  change ⟪p.im.vec + p.re.emb x,p.re.emb (EuclideanSpace.single i 1)⟫ = x i
  rw [inner_add_left,p.imPerp,zero_add,p.re.emb.inner_map_map,EuclideanSpace.inner_single_right]
  simp

def coordinates : Double a b × V a ≃ₜ Total a b × V b where
  toEquiv := Equiv.ofBijective expand ⟨expand_inj,expand_surj⟩
  continuous_toFun := expand_cont
  continuous_invFun := by
    let e := Equiv.ofBijective (expand (a := a) (b := b)) ⟨expand_inj,expand_surj⟩
    have h : Continuous (fun z : Total a b × V b => (e.symm z).2) := by
      apply pull_cont.congr
      intro z
      obtain ⟨⟨p,x⟩,rfl⟩ := e.surjective z
      rw [e.symm_apply_apply]
      exact pull_push p x
    refine Continuous.prodMk ?_ h
    apply continuous_induced_rng.mpr
    refine (continuous_fst.prodMk (continuous_snd.sub
      (ev.comp (continuous_fst.prodMk h)))).congr ?_
    intro z
    change (z.1,z.2-z.1.emb (e.symm z).2) = (e.symm z).1.val
    obtain ⟨⟨p,x⟩,rfl⟩ := e.surjective z
    rw [e.symm_apply_apply]
    change (p.re,p.im.vec + p.re.emb x - p.re.emb x) = p.val
    rw [add_sub_cancel_right]
    rfl

def prod (p : Double b c) (q : Double a b) : Double a c :=
  ⟨(⟨p.re.emb.comp q.re.emb,p.re.vec + p.re.emb q.re.vec,fun x => by
      change ⟪p.re.vec + p.re.emb q.re.vec,p.re.emb (q.re.emb x)⟫ = 0
      rw [inner_add_left,p.re.perp,p.re.emb.inner_map_map,q.re.perp,add_zero]⟩,
    p.push q.im.vec),fun x => by
      change ⟪p.im.vec + p.re.emb q.im.vec,p.re.emb (q.re.emb x)⟫ = 0
      rw [inner_add_left,p.imPerp,p.re.emb.inner_map_map,q.imPerp,add_zero]⟩

theorem prod_push (p : Double b c) (q : Double a b) (x : V a) :
    (p.prod q).push x = p.push (q.push x) := by
  change p.im.vec + p.re.emb q.im.vec + p.re.emb (q.re.emb x) =
    p.im.vec + p.re.emb (q.im.vec + q.re.emb x)
  rw [map_add,add_assoc]

def sumPair (p : Double a b) (q : Double c d) : Double (a+c) (b+d) :=
  ⟨(⟨(split b d).symm.toLinearIsometry.comp
       ((OrthogonalSpec.block p.re.emb q.re.emb).comp (split a c).toLinearIsometry),
      joinV p.re.vec q.re.vec,fun x => by
        change ⟪joinV _ _,joinV (p.re.emb (Convolution.fstV a c x))
          (q.re.emb (Convolution.sndV a c x))⟫ = 0
        rw [Convolution.innerJoin,p.re.perp,q.re.perp,add_zero]⟩,
    joinV p.im.vec q.im.vec),fun x => by
      change ⟪joinV _ _,joinV (p.re.emb (Convolution.fstV a c x))
        (q.re.emb (Convolution.sndV a c x))⟫ = 0
      rw [Convolution.innerJoin,p.imPerp,q.imPerp,add_zero]⟩

theorem sum_push (p : Double a b) (q : Double c d) (x : V a) (y : V c) :
    (p.sumPair q).push (joinV x y) = joinV (p.push x) (q.push y) := by
  exact ((Convolution.sSome p.im x).ds (Convolution.sSome q.im y) |> fun h => by
    obtain ⟨t,e,r⟩ := h
    have ht : (p.sumPair q).im = t := OnePoint.coe_injective e
    subst t
    exact r)
end Double
open private smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

section Join
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]

def together : OnePoint X × OnePoint Y → OnePoint (X × Y)
  | (.some x,.some y) => OnePoint.some (x,y)
  | _ => ∞

theorem together_cont : Continuous (together (X := X) (Y := Y)) := by
  obtain ⟨e,h₀,h⟩ := exteriorOfHausdorff X Y
  let B := compactify X
  let C := compactify Y
  let : CompactSpace B := inferInstanceAs (CompactSpace (OnePoint X))
  let : CompactSpace C := inferInstanceAs (CompactSpace (OnePoint Y))
  let : T2Space B := inferInstanceAs (T2Space (OnePoint X))
  let : T2Space C := inferInstanceAs (T2Space (OnePoint Y))
  refine (e.continuous.comp (smashFacts B C).1).congr ?_
  rintro ⟨x,y⟩
  change e (SpaceBridge.smashPoint B C x y) = _
  cases x using OnePoint.rec with
  | infty =>
    rw [smashBase (X := B) (A := C) (x := ∞) (a := y) (Or.inl rfl),h₀]
    cases y using OnePoint.rec <;> rfl
  | coe x =>
    cases y using OnePoint.rec with
    | infty => rw [smashBase (X := B) (A := C) (x := OnePoint.some x) (a := ∞) (Or.inr rfl),h₀]; rfl
    | coe y => exact h x y

omit [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
    [LocallyCompactSpace Y] [T2Space X] [T2Space Y] in
theorem together_surj : Function.Surjective (together (X := X) (Y := Y)) := by
  intro p
  cases p using OnePoint.rec with
  | infty => exact ⟨(∞,∞),rfl⟩
  | coe p => exact ⟨(OnePoint.some p.1,OnePoint.some p.2),rfl⟩
end Join

def Double.diag {m n : ℕ} (p : Total m n) : Double m n := ⟨(p,p.vec),p.perp⟩

variable {A : Utower}

/-- The unlooped geometric operation. The two normal vectors belong to
the same real orthogonal complement. -/
structure ComplexAction (R : ThomRingSpec.Ring A) where
  op : ∀ {a b}, OnePoint (Double a b) → A.level a → A.level b
  cont : ∀ a b, Continuous fun p : OnePoint (Double a b) × A.level a => op p.1 p.2
  inf : ∀ {a b} (x : A.level a), op (∞ : OnePoint (Double a b)) x = A.pt b
  base : ∀ {a b} (p : OnePoint (Double a b)), op p (A.pt a) = A.pt b
  id : ∀ {a} (p : Total a a), OnePoint.some p = unit a →
    ∀ x, op (OnePoint.some (Double.diag p)) x = x
  comp : ∀ {a b c} (p : Double b c) (q : Double a b) x,
    op (OnePoint.some (p.prod q)) x = op (OnePoint.some p) (op (OnePoint.some q) x)
  mul : ∀ {a b c d} (p : Double a b) (q : Double c d) x y,
    R.mul b d (op (OnePoint.some p) x) (op (OnePoint.some q) y) =
      op (OnePoint.some (p.sumPair q)) (R.mul a c x y)
  flip : ∀ a b (p : Total (b+a) (a+b)), OnePoint.some p = Convolution.sw b a →
    ∀ x, op (OnePoint.some (Double.diag p)) x = R.act finAddFlip x
  assoc : ∀ a b c (p : Total (a+(b+c)) (a+b+c)), OnePoint.some p = Convolution.re a b c →
    ∀ x, op (OnePoint.some (Double.diag p)) x = R.act (finCongr (Nat.add_assoc a b c)).symm x

namespace ComplexAction
variable {R : ThomRingSpec.Ring A} (T : ComplexAction R)

def evaluate (f : Loop A a) : OnePoint (Double a b × V a) → A.level b
  | .some z => T.op (OnePoint.some z.1) (atVec f z.2)
  | .infty => A.pt b

theorem evaluate_together (f : Loop A a) (p : OnePoint (Double a b)) (x : OnePoint (V a)) :
    T.evaluate f (together (p,x)) = T.op p (f x) := by
  cases p using OnePoint.rec with
  | infty =>
    rw [T.inf]
    cases x using OnePoint.rec <;> rfl
  | coe p =>
    cases x using OnePoint.rec with
    | infty =>
      rw [show f ∞ = A.pt a from f.point_eq,T.base]
      rfl
    | coe x => rfl

theorem evaluate_cont {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f : K → Loop A a} (hf : Continuous (Y := loops A a) f) :
    Continuous (fun u : K × OnePoint (Double a b × V a) => T.evaluate (f u.1) u.2) := by
  let q := Prod.map (_root_.id : K → K) (together (X := Double a b) (Y := V a))
  have hq : Continuous q := continuous_id.prodMap together_cont
  have hs : Function.Surjective q := Function.surjective_id.prodMap together_surj
  apply (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
  refine ((T.cont a b).comp (continuous_snd.fst.prodMk
    ((eval_family hf).comp (continuous_fst.prodMk continuous_snd.snd)))).congr ?_
  intro p
  exact (T.evaluate_together _ _ _).symm

def value (j : J a b) (f : Loop A a) (y : OnePoint (V b)) : A.level b :=
  T.evaluate f (Double.coordinates.onePointCongr.symm (together (j,y)))

theorem value_cont {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {j : K → J a b} {f : K → Loop A a} (hj : Continuous j)
    (hf : Continuous (Y := loops A a) f) :
    Continuous (fun u : K × OnePoint (V b) => T.value (j u.1) (f u.1) u.2) :=
  (T.evaluate_cont hf).comp (continuous_fst.prodMk
    (Double.coordinates.onePointCongr.symm.continuous.comp
      (together_cont.comp ((hj.comp continuous_fst).prodMk continuous_snd))))

def act (j : J a b) (f : Loop A a) : Loop A b :=
  ⟨⟨T.value j f,by
    have h := T.value_cont (K := Unit) (j := fun _ => j) (f := fun _ => f)
      continuous_const continuous_const
    exact h.comp ((continuous_const (y := ())).prodMk continuous_id)⟩,by
    cases j using OnePoint.rec <;> rfl⟩

theorem act_cont (a b : ℕ) :
    Continuous (Y := loops A b) (fun u : J a b × loops A a => T.act u.1 u.2) := by
  let : UCompactlyGeneratedSpace.{0} (loops A a) := (loopCG a).1
  let : UCompactlyGeneratedSpace.{0} (J a b × loops A a) := Convolution.prodCG _
  apply continuous_from_uCompactlyGeneratedSpace
  intro K u
  let : UCompactlyGeneratedSpace.{0} K :=
    uCompactlyGeneratedSpace_of_isClosed fun _ h => h K (ContinuousMap.id K)
  apply ComplexThomTransition.loop_cont
  exact T.value_cont u.continuous.fst u.continuous.snd

theorem act_eval (p : Double a b) (f : Loop A a) (x : V a) :
    atVec (T.act (OnePoint.some p.re) f) (p.push x) =
      T.op (OnePoint.some p) (atVec f x) := by
  change T.evaluate f (Double.coordinates.onePointCongr.symm
    (Double.coordinates.onePointCongr (OnePoint.some (p,x)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem act_inf (f : Loop A a) :
    T.act (∞ : J a b) f = BasedMap.const _ _ := by
  apply loop_ext
  intro v
  rfl

theorem act_base (j : J a b) :
    T.act j (BasedMap.const _ _) = BasedMap.const _ _ := by
  cases j using OnePoint.rec with
  | infty => exact T.act_inf _
  | coe p =>
    apply loop_ext
    intro v
    obtain ⟨⟨q,x⟩,e⟩ := Double.expand_surj (p,v)
    change (q.re,q.push x) = (p,v) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [T.act_eval]
    exact T.base _

theorem act_diag {j : J a b} {x : V a} {y : V b} (h : Convolution.sends j x y)
    (f : Loop A a) (z : A.level b)
    (hz : ∀ p : Total a b, OnePoint.some p = j →
      T.op (OnePoint.some (Double.diag p)) (atVec f x) = z) :
    atVec (T.act j f) y = z := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact (T.act_eval (Double.diag p) f x).trans (hz p rfl)

theorem act_comp (j : J b c) (i : J a b) (f : Loop A a) :
    T.act (compose j i) f = T.act j (T.act i f) := by
  cases j using OnePoint.rec with
  | infty => rw [infty_compose,T.act_inf,T.act_inf]
  | coe p =>
    cases i using OnePoint.rec with
    | infty => rw [compose_infty,T.act_inf,T.act_inf,T.act_base]
    | coe q =>
      apply loop_ext
      intro v
      obtain ⟨⟨P,y⟩,e⟩ := Double.expand_surj (p,v)
      change (P.re,P.push y) = (p,v) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨⟨Q,x⟩,e⟩ := Double.expand_surj (q,y)
      change (Q.re,Q.push x) = (q,y) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [T.act_eval,T.act_eval,← T.comp]
      rw [← Double.prod_push]
      exact T.act_eval (P.prod Q) f x

theorem act_mul (i : J a b) (j : J c d) (f : Loop A a) (g : Loop A c) :
    block R (T.act i f) (T.act j g) = T.act (directSum i j) (block R f g) := by
  cases i using OnePoint.rec with
  | infty =>
    rw [T.act_inf,block_left]
    cases j using OnePoint.rec <;> exact (T.act_inf _).symm
  | coe p =>
    cases j using OnePoint.rec with
    | infty =>
      rw [T.act_inf,block_right]
      exact (T.act_inf _).symm
    | coe q =>
      apply loop_ext
      intro v
      obtain ⟨y,z,rfl⟩ := Convolution.decomp v
      obtain ⟨⟨P,x⟩,e⟩ := Double.expand_surj (p,y)
      change (P.re,P.push x) = (p,y) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨⟨Q,w⟩,e⟩ := Double.expand_surj (q,z)
      change (Q.re,Q.push w) = (q,z) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [block_eval,T.act_eval,T.act_eval,T.mul,← block_eval,← Double.sum_push]
      exact (T.act_eval (P.sumPair Q) (block R f g) (joinV x w)).symm

def toAction : Action R where
  act := T.act
  valid := {
    convenient := loopCG
    continuous := T.act_cont
    infinity := fun _ _ f => T.act_inf f
    based := T.act_base
    identity := by
      intro n f
      apply loop_ext
      intro v
      exact T.act_diag (Convolution.sUnit v) f _ (fun p hp => T.id p hp _)
    composition := T.act_comp }
  natural := T.act_mul
  flip := fun a b f x y => T.act_diag (Convolution.sSw y x) f _
    (fun p hp => T.flip a b p hp _)
  reassociate := fun a b c f x y z => T.act_diag (Convolution.sRe x y z) f _
    (fun p hp => T.assoc a b c p hp _)
end ComplexAction
end IndexGeometry.TOP05.ComplexThomModel

namespace IndexGeometry.TOP05.ComplexThomModel
open OrthogonalSpec ThomLevels JointTopology.Bundles JointTopology.Bundles.Frames
open JointTopology.Bundles.Grass

variable {A : Utower} {a b N : ℕ}

open ComplexThomPermutation (present present_inf present_cont present_quotient)

/-- Geometric formulas before quotient by the change of frame. -/
structure RawOperation (A : Utower) (a b : ℕ) where
  size : ℕ → ℕ
  map : ∀ N, Double a b × Raw ℂ a N → Raw ℂ b (size N)
  proper : ∀ N, IsProperMap (map N)
  respects : ∀ (p : Double a b) {N M} (u : Raw ℂ a N) (v : Raw ℂ a M),
    A.rep u.1 u.2 = A.rep v.1 v.2 →
    A.rep (map N (p,u)).1 (map N (p,u)).2 = A.rep (map M (p,v)).1 (map M (p,v)).2

namespace RawOperation
variable (G : RawOperation A a b)

def lifted (N : ℕ) (p : OnePoint (Double a b)) (x : OnePoint (Raw ℂ a N)) : A.level b :=
  present A b (G.size N) (OnePoint.map (G.map N) (together (p,x)))

theorem lifted_cont (N : ℕ) : Continuous (fun z : OnePoint (Double a b) × OnePoint (Raw ℂ a N) =>
    G.lifted N z.1 z.2) := by
  let : ∀ r n, CompactSpace (Frame ℂ r n) := fun _ _ => frameCompact
  let : ∀ r n, T2Space (Frame ℂ r n) := fun _ _ => frameHausdorff
  have hc := OnePoint.continuous_map (G.proper N).continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp (G.proper N)).2)
  exact (present_cont A b (G.size N)).comp (hc.comp together_cont)

theorem lifted_eq (p : OnePoint (Double a b)) {N M}
    (x : OnePoint (Raw ℂ a N)) (y : OnePoint (Raw ℂ a M))
    (h : present A a N x = present A a M y) : G.lifted N p x = G.lifted M p y := by
  cases p using OnePoint.rec with
  | infty =>
    cases x using OnePoint.rec <;> cases y using OnePoint.rec <;>
      exact (A.basedInc b _).trans (A.basedInc b _).symm
  | coe p =>
    cases x using OnePoint.rec <;> cases y using OnePoint.rec
    · exact (A.basedInc b _).trans (A.basedInc b _).symm
    · rename_i y
      exact (ThomRing.rep_ne A y.1 y.2 (h.symm.trans (present_inf A a N))).elim
    · rename_i x
      exact (ThomRing.rep_ne A x.1 x.2 (h.trans (present_inf A a M))).elim
    · rename_i x y; exact G.respects p x y h

def op (p : OnePoint (Double a b)) (x : A.level a) : A.level b :=
  let u := Function.surjInv (present_quotient A a).surjective x
  G.lifted u.1 p u.2

theorem op_present (p : OnePoint (Double a b)) (N) (x : OnePoint (Raw ℂ a N)) :
    G.op p (present A a N x) = G.lifted N p x :=
  G.lifted_eq p _ _ (Function.surjInv_eq (present_quotient A a).surjective _)

theorem op_rep (p : Double a b) (x : Raw ℂ a N) :
    G.op (OnePoint.some p) (A.rep x.1 x.2) =
      A.rep (G.map N (p,x)).1 (G.map N (p,x)).2 :=
  G.op_present _ N (OnePoint.some x)

theorem op_cont : Continuous (fun z : OnePoint (Double a b) × A.level a => G.op z.1 z.2) := by
  apply (present_quotient A a).continuous_lift_prod_right
  let e : ((Σ n, OnePoint (Raw ℂ a n)) × OnePoint (Double a b)) ≃ₜ
      (Σ n, OnePoint (Raw ℂ a n) × OnePoint (Double a b)) :=
    Homeomorph.sigmaProdDistrib
  have h : Continuous (fun z : Σ n, OnePoint (Raw ℂ a n) × OnePoint (Double a b) =>
      G.lifted z.1 z.2.2 z.2.1) :=
    continuous_sigma_iff.mpr fun n => (G.lifted_cont n).comp continuous_swap
  refine (h.comp (e.continuous.comp continuous_swap)).congr ?_
  rintro ⟨p,⟨n,x⟩⟩
  exact (G.op_present p n x).symm

theorem op_inf (x : A.level a) : G.op ∞ x = A.pt b := by
  obtain ⟨⟨n,y⟩,rfl⟩ := (present_quotient A a).surjective x
  refine (G.op_present ∞ n y).trans ?_
  cases y using OnePoint.rec <;> exact A.basedInc b _

theorem op_base (p : OnePoint (Double a b)) : G.op p (A.pt a) = A.pt b := by
  rw [← present_inf A a 0,G.op_present]
  cases p using OnePoint.rec <;> exact A.basedInc b _

end RawOperation
end IndexGeometry.TOP05.ComplexThomModel

namespace IndexGeometry.TOP05.ComplexThomModel.Double
open OrthogonalSpec ThomLevels JointTopology.Bundles.Frames
open JointTopology.Bundles.Grass.Charts
open scoped RealInnerProductSpace
variable {a b c d : ℕ}

def mix (x y : V a) : Std ℂ a := fun i => ⟨x i,y i⟩
def rv (v : Std ℂ a) : V a := WithLp.toLp 2 fun i => (v i).re
def iv (v : Std ℂ a) : V a := WithLp.toLp 2 fun i => (v i).im

@[simp] theorem mix_parts (v : Std ℂ a) : mix (rv v) (iv v) = v := rfl
@[simp] theorem rv_mix (x y : V a) : rv (mix x y) = x := rfl
@[simp] theorem iv_mix (x y : V a) : iv (mix x y) = y := rfl

theorem mix_pair (x y u v : V a) :
    JointTopology.Bundles.Frames.pairing (mix x y) (mix u v) =
      (⟨⟪x,u⟫ + ⟪y,v⟫, ⟪x,v⟫ - ⟪y,u⟫⟩ : ℂ) := by
  apply Complex.ext <;>
    simp [JointTopology.Bundles.Frames.pairing,mix,Complex.re_sum,Complex.im_sum,
      PiLp.inner_apply,Finset.sum_add_distrib,sub_eq_add_neg,mul_comm]
  exact add_comm _ _

def forward (p : Total a b) (v : Std ℂ a) : Std ℂ b := mix (p.emb (rv v)) (p.emb (iv v))
def back (p : Total a b) (w : Std ℂ b) : Std ℂ a := mix (pull p (rv w)) (pull p (iv w))
def offset (p : Double a b) : Std ℂ b := mix p.re.vec p.im.vec

theorem pull_inner (p : Total a b) (x : V a) (y : V b) :
    ⟪p.emb x,y⟫ = ⟪x,pull p y⟫ := by
  obtain ⟨⟨q,z⟩,e⟩ := expand_surj (p,y)
  change (q.re,q.push z) = (p,y) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [pull_push,push,inner_add_right,real_inner_comm q.im.vec _,q.imPerp,zero_add,
    q.re.emb.inner_map_map]

theorem pull_emb (p : Total a b) (x : V a) : pull p (p.emb x) = x := by
  apply ext_inner_left ℝ
  intro t
  rw [← pull_inner,p.emb.inner_map_map]

theorem pull_perp (p : Total a b) (y : V b) (h : ∀ x, ⟪y,p.emb x⟫ = 0) :
    pull p y = 0 := by
  apply ext_inner_left ℝ
  intro t
  rw [← pull_inner,real_inner_comm,h,inner_zero_right]

theorem adjoint (p : Total a b) (v : Std ℂ a) (w : Std ℂ b) :
    inner ℂ (eu (forward p v)) (eu w) = inner ℂ (eu v) (eu (back p w)) := by
  rw [eu_pair,eu_pair]
  change JointTopology.Bundles.Frames.pairing (mix _ _) (mix (rv w) (iv w)) =
    JointTopology.Bundles.Frames.pairing (mix (rv v) (iv v)) (mix _ _)
  simp only [mix_pair,pull_inner]

theorem back_forward (p : Total a b) (x : Std ℂ a) : back p (forward p x) = x := by
  simp [back,forward,pull_emb]

theorem back_offset (p : Double a b) : back p.re p.offset = 0 := by
  unfold back offset
  rw [rv_mix,iv_mix,pull_perp _ _ p.re.perp,pull_perp _ _ p.imPerp]
  rfl

def up (p : Total a b) : Std ℂ a →ₗ[ℂ] Std ℂ b where
  toFun := forward p
  map_add' x y := by
    apply eu.injective
    apply ext_inner_right ℂ
    intro z
    obtain ⟨w,rfl⟩ := eu.surjective z
    rw [adjoint,map_add,map_add,inner_add_left,inner_add_left,adjoint,adjoint]
  map_smul' r x := by
    apply eu.injective
    apply ext_inner_right ℂ
    intro z
    obtain ⟨w,rfl⟩ := eu.surjective z
    change inner ℂ (eu (forward p (r • x))) (eu w) =
      inner ℂ (eu (r • forward p x)) (eu w)
    rw [adjoint,map_smul,map_smul,inner_smul_left,inner_smul_left,adjoint]

def down (p : Total a b) : Std ℂ b →ₗ[ℂ] Std ℂ a where
  toFun := back p
  map_add' x y := by
    apply eu.injective
    apply ext_inner_left ℂ
    intro z
    obtain ⟨w,rfl⟩ := eu.surjective z
    rw [← adjoint,map_add,map_add,inner_add_right,inner_add_right,← adjoint,← adjoint]
  map_smul' r x := by
    apply eu.injective
    apply ext_inner_left ℂ
    intro z
    obtain ⟨w,rfl⟩ := eu.surjective z
    change inner ℂ (eu w) (eu (back p (r • x))) =
      inner ℂ (eu w) (eu (r • back p x))
    rw [← adjoint,map_smul,map_smul,inner_smul_right,inner_smul_right,← adjoint]

def rest (p : Total a b) : Std ℂ b →ₗ[ℂ] Std ℂ b :=
  LinearMap.id - (up p).comp (down p)

@[simp] theorem down_up (p : Total a b) (x : Std ℂ a) : down p (up p x) = x :=
  back_forward p x

@[simp] theorem down_rest (p : Total a b) (x : Std ℂ b) : down p (rest p x) = 0 := by
  change down p (x - up p (down p x)) = 0
  rw [map_sub,down_up,sub_self]

theorem reconstruct (p : Total a b) (x : Std ℂ b) :
    up p (down p x) + rest p x = x := by
  change up p (down p x) + (x - up p (down p x)) = x
  abel

local notation "ip" => JointTopology.Bundles.Frames.pairing

theorem orth_sum (p : Total a b) (x y : Std ℂ a) (z w : Std ℂ b)
    (hz : down p z = 0) (hw : down p w = 0) :
    ip (up p x + z) (up p y + w) = ip x y + ip z w := by
  simp only [← eu_pair,map_add,inner_add_left,inner_add_right]
  have h (u : Std ℂ a) (v : Std ℂ b) :
      inner ℂ (eu (up p u)) (eu v) = inner ℂ (eu u) (eu (down p v)) := adjoint p u v
  have he : inner ℂ (eu z) (eu (up p y)) = 0 := by
    rw [← inner_conj_symm,h,hz,map_zero,inner_zero_right,map_zero]
  rw [h,h,he,down_up,hw,map_zero,inner_zero_right,add_zero,zero_add]

theorem decompose_ip (p : Total a b) (x y : Std ℂ b) :
    ip (down p x) (down p y) + ip (rest p x) (rest p y) = ip x y := by
  rw [← orth_sum p _ _ _ _ (down_rest p x) (down_rest p y),reconstruct,reconstruct]

variable {N : ℕ}

open ComplexThomPermutation (row_ip rowMap stack stack_row)

def extendedRow (p : Total a b) (f : Frame ℂ a N) (d : ℕ) : Std ℂ b →ₗ[ℂ] Std ℂ b :=
  (up p).comp ((rowMap f d).comp (down p)) + if d = 0 then rest p else 0

theorem row_formula (p : Total a b) (f : Frame ℂ a N) (d : ℕ) (v : Std ℂ b) :
    extendedRow p f d v = up p (ThomRing.row f d (down p v)) +
      (if d = 0 then rest p v else 0) := by
  by_cases h : d = 0 <;> simp [extendedRow,h,rowMap]

theorem extended_ip (p : Total a b) (f : Frame ℂ a N) (x y : Std ℂ b) :
    ∑ d : Fin (N+1), ip (extendedRow p f d.val x) (extendedRow p f d.val y) = ip x y := by
  have h (d : Fin (N+1)) :
      ip (extendedRow p f d.val x) (extendedRow p f d.val y) =
      ip (ThomRing.row f d.val (down p x)) (ThomRing.row f d.val (down p y)) +
      if d = 0 then ip (rest p x) (rest p y) else 0 := by
    rw [row_formula,row_formula,orth_sum p _ _ _ _ (by split <;> simp) (by split <;> simp)]
    by_cases e : d = 0
    · simp [e]
    have he : d.val ≠ 0 := fun t => e (Fin.ext t)
    simp [e,he,JointTopology.Bundles.Frames.pairing]
  simp_rw [h]
  rw [Finset.sum_add_distrib,row_ip]
  simpa using decompose_ip p x y

theorem extended_out (p : Total a b) (f : Frame ℂ a N)
    (d : ℕ) (hd : N+1 ≤ d) (x : Std ℂ b) :
    extendedRow p f d x = 0 := by
  have h : ThomRing.row f d (down p x) = 0 := by
    funext i
    apply ThomRing.outside
    have : d ≤ a*d := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
    omega
  rw [row_formula,h,map_zero,ite_eq_right (by omega),add_zero]

theorem stack_ip (p : Total a b) (f : Frame ℂ a N) (x y : Std ℂ b) :
    JointTopology.Bundles.Frames.pairing (n := (N+1)*b) (fun k => stack (extendedRow p f) x k.val)
      (fun k => stack (extendedRow p f) y k.val) = ip x y := by
  refine Eq.trans ?_ (extended_ip p f x y)
  unfold JointTopology.Bundles.Frames.pairing
  rw [← Equiv.sum_comp (finProdFinEquiv (m := N+1) (n := b)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  change star (stack _ x (i.val+b*d.val)) * stack _ y (i.val+b*d.val) = _
  rw [stack_row,stack_row]

def frame (p : Total a b) (f : Frame ℂ a N) : Frame ℂ b ((N+1)*b) where
  eval := stack (extendedRow p f)
  inj := by
    intro x y h
    apply eu.injective
    apply ext_inner_right ℂ
    intro z
    obtain ⟨v,rfl⟩ := eu.surjective z
    rw [eu_pair,eu_pair,← stack_ip p f x v,← stack_ip p f y v,h]
  orth := by
    refine ⟨(N+1)*b,le_rfl,?_,stack_ip p f⟩
    intro x k hk
    simp only [stack,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · have h : N+1 ≤ k/b := (Nat.le_div_iff_mul_le (by omega)).mpr hk
      rw [extended_out p f _ h]
      rfl
    · rfl

theorem frame_row (p : Total a b) (f : Frame ℂ a N) (d) (x : Std ℂ b) :
    ThomRing.row (frame p f) d x = extendedRow p f d x :=
  funext fun i => stack_row _ _ _ i

def moveVector (p : Double a b) (v : Std ℂ a) : Std ℂ b := up p.re v + p.offset

theorem frame_on (p : Total a b) (f : Frame ℂ a N) (d) (v : Std ℂ a)
    (w : Std ℂ b) (hw : down p w = 0) :
    ThomRing.row (frame p f) d (up p v + w) = up p (ThomRing.row f d v) +
      if d = 0 then w else 0 := by
  have h : rest p (up p v + w) = w := by
    change up p v + w - up p (down p (up p v + w)) = w
    rw [map_add,down_up,hw,add_zero,add_sub_cancel_left]
  rw [frame_row,row_formula,h,map_add,down_up,hw,add_zero]

variable {M : ℕ}

theorem frame_congr (p : Total a b) {f : Frame ℂ a N} {g : Frame ℂ a M}
    {v w : Std ℂ a} (e : f.eval v = g.eval w)
    (z : Std ℂ b) (hz : down p z = 0) :
    (frame p f).eval (up p v + z) = (frame p g).eval (up p w + z) := by
  have h (d : ℕ) : ThomRing.row (frame p f) d (up p v + z) =
      ThomRing.row (frame p g) d (up p w + z) := by
    rw [frame_on p f d v z hz,frame_on p g d w z hz]
    unfold ThomRing.row
    rw [e]
  funext k
  by_cases hb : b = 0
  · subst b
    rw [Subsingleton.elim (up p v + z) 0,Subsingleton.elim (up p w + z) 0,map_zero,map_zero]
  have q := congrFun (h (k/b)) ⟨k%b,Nat.mod_lt _ (by omega)⟩
  simpa only [ThomRing.row,Nat.mod_add_div] using q

theorem frame_mono (p : Total a b) {f : Frame ℂ a N} {g : Frame ℂ a M}
    (h : LinearMap.range f.eval ≤ LinearMap.range g.eval) :
    LinearMap.range (frame p f).eval ≤ LinearMap.range (frame p g).eval := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h (show f.eval (down p x) ∈ LinearMap.range f.eval from ⟨_,rfl⟩)
  refine ⟨up p y + rest p x,?_⟩
  exact (frame_congr p (f := g) (g := f) hy (rest p x) (down_rest p x)).trans
    (congrArg (frame p f).eval (reconstruct p x))

open JointTopology.Bundles.Grass

theorem frame_respects (A : Utower) (p : Double a b) {f : Frame ℂ a N} {g : Frame ℂ a M}
    {v w : Std ℂ a} (h : A.rep f v = A.rep g w) :
    A.rep (frame p.re f) (p.moveVector v) = A.rep (frame p.re g) (p.moveVector w) := by
  have hh := ThomRing.common A h
  have he : LinearMap.range f.eval = LinearMap.range g.eval :=
    congrArg (fun t => t.base.space) hh
  have hv : f.eval v = g.eval w := congrArg (fun t => t.vector.val) hh
  let i := (N+1)*b
  let j := (M+1)*b
  rw [← ThomRing.extend_rep A (Nat.le_add_right i j),← ThomRing.extend_rep A (Nat.le_add_left j i)]
  exact ThomRing.equalComplex
    (le_antisymm (frame_mono p.re (f := f) (g := g) he.le)
      (frame_mono p.re (f := g) (g := f) he.ge))
    (frame_congr p.re (f := f) (g := g) hv p.offset (back_offset p))

theorem mix_cont : Continuous (fun z : V a × V a => mix z.1 z.2) := by
  exact continuous_pi fun i => Complex.equivRealProdCLM.symm.continuous.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin a => ℝ) i).comp continuous_fst).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin a => ℝ) i).comp continuous_snd))

theorem rv_cont : Continuous (rv (a := a)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Complex.continuous_re.comp (continuous_apply i))

theorem iv_cont : Continuous (iv (a := a)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Complex.continuous_im.comp (continuous_apply i))

open private ev from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

theorem up_cont : Continuous (fun z : Total a b × Std ℂ a => up z.1 z.2) :=
  mix_cont.comp ((ev.comp (continuous_fst.prodMk (rv_cont.comp continuous_snd))).prodMk
    (ev.comp (continuous_fst.prodMk (iv_cont.comp continuous_snd))))

theorem down_cont : Continuous (fun z : Total a b × Std ℂ b => down z.1 z.2) :=
  mix_cont.comp ((pull_cont.comp (continuous_fst.prodMk (rv_cont.comp continuous_snd))).prodMk
    (pull_cont.comp (continuous_fst.prodMk (iv_cont.comp continuous_snd))))

theorem offset_cont : Continuous (offset (a := a) (b := b)) :=
  mix_cont.comp ((closed_coords.continuous.snd.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd)

theorem move_cont :
    Continuous (fun z : Double a b × Std ℂ a => moveVector z.1 z.2) :=
  (up_cont.comp ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)).add
    (offset_cont.comp continuous_fst)

set_option maxHeartbeats 450000 in
theorem frame_cont :
    Continuous (fun z : Total a b × Frame ℂ a N => frame z.1 z.2) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun k => ?_
  let v : Std ℂ b := Pi.single i 1
  change Continuous (fun z : Total a b × Frame ℂ a N => stack (extendedRow z.1 z.2) v k)
  simp only [stack,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · rename_i hk
    have hd : Continuous (fun z : Total a b × Frame ℂ a N => down z.1 v) :=
      (down_cont (a := a) (b := b)).comp (continuous_fst.prodMk (continuous_const (y := v)))
    have hr : Continuous (fun z : Total a b × Frame ℂ a N =>
        ThomRing.row z.2 (k/b) (down z.1 v)) :=
      continuous_pi fun j => (continuous_apply (j.val+a*(k/b))).comp
        (Models.vector_cont.comp (continuous_snd.prodMk hd))
    have h : Continuous (fun z : Total a b × Frame ℂ a N => rest z.1 v) :=
      (continuous_const (y := v)).sub ((up_cont (a := a) (b := b)).comp (continuous_fst.prodMk hd))
    apply (continuous_apply (⟨k%b,hk⟩ : Fin b)).comp
      (f := fun z : Total a b × Frame ℂ a N => extendedRow z.1 z.2 (k/b) v)
    simp only [row_formula]
    split
    · exact (up_cont.comp (continuous_fst.prodMk hr)).add h
    · exact (up_cont.comp (continuous_fst.prodMk hr)).add (continuous_const (y := (0 : Std ℂ b)))
  · exact continuous_const

theorem normal_of_pull (p : Total a b) (v : V b) (h : pull p v = 0) (x : V a) :
    ⟪v,p.emb x⟫ = 0 := by
  rw [real_inner_comm,pull_inner,h,inner_zero_right]

def recover (p : Total a b) (w : Std ℂ b) : Double a b :=
  ⟨(⟨p.emb,rv (rest p w),normal_of_pull p _ (congrArg rv (down_rest p w))⟩,
    iv (rest p w)),normal_of_pull p _ (congrArg iv (down_rest p w))⟩

theorem recover_cont : Continuous (fun z : Total a b × Std ℂ b => recover z.1 z.2) := by
  have h : Continuous (fun z : Total a b × Std ℂ b => rest z.1 z.2) :=
    continuous_snd.sub (up_cont.comp (continuous_fst.prodMk down_cont))
  apply continuous_induced_rng.mpr
  refine Continuous.prodMk ?_ (iv_cont.comp h)
  apply continuous_induced_rng.mpr
  exact (closed_coords.continuous.fst.comp continuous_fst).prodMk (rv_cont.comp h)

def origin (p : Double a b) : Total a b := ⟨p.re.emb,0,fun _ => by simp⟩

theorem recover_move (p : Double a b) (v : Std ℂ a) :
    (recover p.origin (p.moveVector v),down p.origin (p.moveVector v)) = (p,v) := by
  have hd : down p.origin (p.moveVector v) = v := by
    change down p.re (up p.re v + p.offset) = _
    rw [map_add,down_up,show down p.re p.offset = 0 from back_offset p,add_zero]
  have hr : rest p.origin (p.moveVector v) = p.offset := by
    change p.moveVector v - up p.origin (down p.origin (p.moveVector v)) = _
    rw [hd]
    exact add_sub_cancel_left _ _
  refine Prod.ext (Subtype.ext (Prod.ext (closed_coords.injective (Prod.ext rfl ?_)) ?_)) hd
  · exact congrArg rv hr
  · exact congrArg iv hr

theorem move_proper :
    IsProperMap (fun z : Double a b × Std ℂ a => moveVector z.1 z.2) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨move_cont,fun {K} hK => ?_⟩
  have hc := ((compact_disk (a := a) (b := b) 0).prod hK).image
    (recover_cont.prodMk down_cont)
  apply hc.of_isClosed_subset (hK.isClosed.preimage move_cont)
  rintro ⟨p,v⟩ hp
  exact ⟨(p.origin,p.moveVector v),⟨show ‖(0 : V b)‖ ≤ 0 by simp,hp⟩,recover_move p v⟩

def rawMap (a b N : ℕ) (z : Double a b × Raw ℂ a N) : Raw ℂ b ((N+1)*b) :=
  (frame z.1.re z.2.1,z.1.moveVector z.2.2)

theorem raw_proper (a b N : ℕ) : IsProperMap (rawMap a b N) := by
  let : CompactSpace (Frame ℂ a N) := frameCompact
  let : T2Space (Frame ℂ b ((N+1)*b)) := frameHausdorff
  have h : Continuous (rawMap a b N) :=
    (frame_cont.comp ((continuous_subtype_val.fst.comp continuous_fst).prodMk
      continuous_snd.fst)).prodMk (move_cont.comp (continuous_fst.prodMk continuous_snd.snd))
  exact isProperMap_of_comp_of_t2 h continuous_snd
    (move_proper.comp (isProperMap_id.prodMap isProperMap_snd_of_compactSpace))

def operation (A : Utower) (a b : ℕ) : RawOperation A a b where
  size N := (N+1)*b
  map := rawMap a b
  proper := raw_proper a b
  respects := fun p _ _ _ _ h => frame_respects A p h

theorem op_point {A : Utower} (p : Double a b) (f : Frame ℂ a N) (v : Std ℂ a) :
    (operation A a b).op (OnePoint.some p) (A.rep f v) =
      A.rep (frame p.re f) (p.moveVector v) :=
  (operation A a b).op_rep p (f,v)

theorem up_prod (p : Double b c) (q : Double a b) (v : Std ℂ a) :
    up (p.prod q).re v = up p.re (up q.re v) := rfl

theorem down_prod (p : Double b c) (q : Double a b) (x : Std ℂ c) :
    down (p.prod q).re x = down q.re (down p.re x) := by
  apply eu.injective
  apply ext_inner_left ℂ
  intro z
  obtain ⟨v,rfl⟩ := eu.surjective z
  exact (adjoint (p.prod q).re v x).symm.trans
    ((adjoint p.re (up q.re v) x).trans (adjoint q.re v (down p.re x)))

theorem rest_prod (p : Double b c) (q : Double a b) (x : Std ℂ c) :
    rest (p.prod q).re x = up p.re (rest q.re (down p.re x)) + rest p.re x := by
  change x - up (p.prod q).re (down (p.prod q).re x) =
    up p.re (down p.re x - up q.re (down q.re (down p.re x))) + (x - up p.re (down p.re x))
  rw [down_prod,up_prod,map_sub]
  abel

theorem offset_prod (p : Double b c) (q : Double a b) :
    (p.prod q).offset = p.offset + up p.re q.offset := rfl

theorem move_prod (p : Double b c) (q : Double a b) (x : Std ℂ a) :
    (p.prod q).moveVector x = p.moveVector (q.moveVector x) := by
  unfold moveVector
  rw [offset_prod,up_prod,map_add]
  abel

theorem frame_prod (p : Double b c) (q : Double a b) (f : Frame ℂ a N)
    (x : Std ℂ c) (k : ℕ) :
    (frame (p.prod q).re f).eval x k = (frame p.re (frame q.re f)).eval x k := by
  apply ThomRing.rows_ext
  intro v n i
  have h : ThomRing.row (frame (p.prod q).re f) n v =
      ThomRing.row (frame p.re (frame q.re f)) n v := by
    simp only [frame_row,row_formula,down_prod,up_prod,rest_prod,map_add]
    split <;> simp [add_assoc]
  exact congrFun h i

theorem op_prod (A : Utower) (p : Double b c) (q : Double a b) (x : A.level a) :
    (operation A a c).op (OnePoint.some (p.prod q)) x =
    (operation A b c).op (OnePoint.some p) ((operation A a b).op (OnePoint.some q) x) := by
  rcases ThomRing.level_cases A surj_eval x with rfl|⟨N,f,v,rfl⟩
  · rw [RawOperation.op_base,RawOperation.op_base,RawOperation.op_base]
  rw [op_point,op_point,op_point,move_prod]
  exact ThomRing.same_rep A (frame_prod p q f) _

open ConvolutionSpec (joinV)

theorem mix_join (x y : V a) (u v : V b) :
    mix (joinV x u) (joinV y v) = Fin.append (mix x y) (mix u v) := by
  have l (x : V a) (u : V b) (i : Fin a) : joinV x u (i.castAdd b) = x i :=
    congrArg (fun z : V a => z i) (Convolution.fstJoin x u)
  have r (x : V a) (u : V b) (i : Fin b) : joinV x u (i.natAdd a) = u i :=
    congrArg (fun z : V b => z i) (Convolution.sndJoin x u)
  funext i
  cases i using Fin.addCases <;> simp [mix,l,r]

theorem up_sum (p : Double a b) (q : Double c d) (x : Std ℂ a) (y : Std ℂ c) :
    up (p.sumPair q).re (Fin.append x y) = Fin.append (up p.re x) (up q.re y) := by
  have h (u : V a) (v : V c) :
      (p.sumPair q).re.emb (joinV u v) = joinV (p.re.emb u) (q.re.emb v) := by
    change joinV (p.re.emb (Convolution.fstV a c (joinV u v)))
      (q.re.emb (Convolution.sndV a c (joinV u v))) = _
    rw [Convolution.fstJoin,Convolution.sndJoin]
  have hx : Fin.append x y = mix (joinV (rv x) (rv y)) (joinV (iv x) (iv y)) :=
    (mix_join (rv x) (iv x) (rv y) (iv y)).symm
  rw [hx]
  change mix ((p.sumPair q).re.emb (joinV (rv x) (rv y)))
    ((p.sumPair q).re.emb (joinV (iv x) (iv y))) = _
  rw [h,h,mix_join]
  rfl

theorem ip_append (x y : Std ℂ a) (u v : Std ℂ b) :
    inner ℂ (eu (Fin.append x u)) (eu (Fin.append y v)) =
    inner ℂ (eu x) (eu y) + inner ℂ (eu u) (eu v) := by
  rw [eu_pair,eu_pair,eu_pair]
  exact pairing_append (x,u) (y,v)

theorem adj (p : Total a b) (x : Std ℂ a) (y : Std ℂ b) :
    inner ℂ (eu (up p x)) (eu y) = inner ℂ (eu x) (eu (down p y)) := adjoint p x y

theorem down_sum (p : Double a b) (q : Double c d) (x : Std ℂ b) (y : Std ℂ d) :
    down (p.sumPair q).re (Fin.append x y) = Fin.append (down p.re x) (down q.re y) := by
  apply eu.injective
  apply ext_inner_left ℂ
  intro z
  obtain ⟨w,rfl⟩ := eu.surjective z
  obtain ⟨⟨u,v⟩,rfl⟩ := (appendEquiv (K := ℂ) (r := a) (s := c)).surjective w
  change inner ℂ (eu (Fin.append u v)) _ = inner ℂ (eu (Fin.append u v)) _
  rw [← adj,up_sum,ip_append,ip_append,adj,adj]

theorem app_add (x y : Std ℂ a) (u v : Std ℂ b) :
    Fin.append x u + Fin.append y v = Fin.append (x+y) (u+v) :=
  (appendEquiv.map_add (x,u) (y,v)).symm

theorem rest_sum (p : Double a b) (q : Double c d) (x : Std ℂ b) (y : Std ℂ d) :
    rest (p.sumPair q).re (Fin.append x y) = Fin.append (rest p.re x) (rest q.re y) := by
  change Fin.append x y - up (p.sumPair q).re (down (p.sumPair q).re (Fin.append x y)) = _
  rw [down_sum,up_sum]
  exact (appendEquiv.map_sub (x,y) (up p.re (down p.re x),up q.re (down q.re y))).symm

theorem move_sum (p : Double a b) (q : Double c d) (x : Std ℂ a) (y : Std ℂ c) :
    (p.sumPair q).moveVector (Fin.append x y) = Fin.append (p.moveVector x) (q.moveVector y) := by
  have he : (p.sumPair q).offset = Fin.append p.offset q.offset :=
    mix_join p.re.vec p.im.vec q.re.vec q.im.vec
  unfold moveVector
  rw [up_sum,he,app_add]

theorem frame_sum (p : Double a b) (q : Double c d) {L : ℕ}
    {f : Frame ℂ a N} {g : Frame ℂ c M} {k : Frame ℂ (a+c) L}
    (h : ThomRing.RowSum f g k) :
    ThomRing.RowSum (frame p.re f) (frame q.re g) (frame (p.sumPair q).re k) := by
  intro x y n
  change ThomRing.row _ n (Fin.append x y) = Fin.append (ThomRing.row _ n x) (ThomRing.row _ n y)
  simp only [frame_row,row_formula,down_sum,ThomRing.row_sum h,up_sum,rest_sum]
  split
  · exact app_add _ _ _ _
  · simp

theorem op_mul {A : Utower} (P : ∀ r s, ThomRing.Product A r s)
    (p : Double a b) (q : Double c d) (x : A.level a) (y : A.level c) :
    (P b d).mul ((operation A a b).op (OnePoint.some p) x)
      ((operation A c d).op (OnePoint.some q) y) =
      (operation A (a+c) (b+d)).op (OnePoint.some (p.sumPair q)) ((P a c).mul x y) := by
  rcases ThomRing.level_cases A surj_eval x with rfl|⟨N,f,v,rfl⟩
  · rw [RawOperation.op_base,ThomRing.Product.left,ThomRing.Product.left,RawOperation.op_base]
  rcases ThomRing.level_cases A surj_eval y with rfl|⟨M,g,w,rfl⟩
  · rw [RawOperation.op_base,ThomRing.Product.right,ThomRing.Product.right,RawOperation.op_base]
  obtain ⟨_,k,h,e⟩ := (P a c).pair f g
  rw [e,op_point,op_point,op_point,(P b d).rep (frame_sum p q h),move_sum]

def renames (p : Total a b) (e : Fin a ≃ Fin b) : Prop :=
  ∀ x : V a, (p.emb x).ofLp ∘ e = x.ofLp

theorem embed_at {p : Total a b} {e : Fin a ≃ Fin b}
    (h : renames p e) (x : Std ℂ a) (i : Fin a) : up p x (e i) = x i :=
  Complex.ext (congrFun (h (rv x)) i) (congrFun (h (iv x)) i)

theorem back_at {p : Total a b} {e : Fin a ≃ Fin b}
    (h : renames p e) (x : Std ℂ b) : down p x = x ∘ e := by
  have eq : up p (x ∘ e) = x := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact embed_at h _ _
  exact (congrArg (down p) eq.symm).trans (down_up p _)

theorem rename_frame {p : Total a b} {e : Fin a ≃ Fin b}
    (h : renames p e) (f : Frame ℂ a N) : ThomRing.Rename e f (frame p f) := by
  intro x n i
  change ThomRing.row (frame p f) n x (e i) = _
  have hz : rest p x = 0 := by
    change x - up p (down p x) = 0
    apply sub_eq_zero.mpr
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [embed_at h,back_at h]
    rfl
  rw [frame_row,row_formula,hz,ite_self,add_zero,embed_at h,back_at h]
  rfl

theorem op_rename {A : Utower} {p : Total a b} {e : Fin a ≃ Fin b}
    (h : renames p e) (D : ThomRing.Action A e) (x : A.level a) :
    (operation A a b).op (OnePoint.some (diag p)) x = D.act x := by
  rcases ThomRing.level_cases A surj_eval x with rfl|⟨N,f,v,rfl⟩
  · rw [RawOperation.op_base,ThomRing.Action.base]
  rw [op_point]
  apply Eq.symm
  apply ThomRing.Action.on e D (rename_frame h f)
  have hz : p.vec = 0 := by
    have he : p.emb (WithLp.toLp 2 (p.vec.ofLp ∘ e)) = p.vec := by
      ext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun (h (WithLp.toLp 2 (p.vec.ofLp ∘ e))) i
    have hh := p.perp (WithLp.toLp 2 (p.vec.ofLp ∘ e))
    rw [he] at hh
    exact inner_self_eq_zero.mp hh
  have ho : (diag p).offset = 0 := by
    change mix p.vec p.vec = 0
    rw [hz]
    rfl
  unfold moveVector
  rw [ho,add_zero]
  exact funext (embed_at h v)

theorem join_append (x : V a) (y : V b) :
    (joinV x y).ofLp = Fin.append x.ofLp y.ofLp := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact congrArg (fun z : V a => z i) (Convolution.fstJoin x y)
  | right i =>
    rw [Fin.append_right]
    exact congrArg (fun z : V b => z i) (Convolution.sndJoin x y)

theorem rename_sw {p : Total (a+b) (b+a)} (h : OnePoint.some p = Convolution.sw a b) :
    renames p finAddFlip := by
  intro x
  obtain ⟨y,z,rfl⟩ := Convolution.decomp x
  obtain ⟨q,hq,_,he⟩ := Convolution.swReal y z
  have e := OnePoint.coe_injective (h.trans hq)
  subst p
  rw [he,join_append,join_append,ThomRing.app_flip]

theorem rename_re {p : Total (a+(b+c)) (a+b+c)} (h : OnePoint.some p = Convolution.re a b c) :
    renames p (finCongr (Nat.add_assoc a b c)).symm := by
  intro v
  obtain ⟨x,w,rfl⟩ := Convolution.decomp v
  obtain ⟨y,z,rfl⟩ := Convolution.decomp w
  obtain ⟨q,hq,_,he⟩ := Convolution.reReal x y z
  have e := OnePoint.coe_injective (h.trans hq)
  subst p
  rw [he,join_append,join_append,join_append,join_append,← ThomRing.app_assoc,
    Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

end IndexGeometry.TOP05.ComplexThomModel.Double

namespace IndexGeometry.TOP05.ComplexThomModel
open OrthogonalSpec ThomLevels ThomRing JointTopology.Bundles.Frames
open JointTopology.Bundles.Grass
variable {A : Utower} {a b c d : ℕ}

/-- Keep the row formulas that are hidden by the existential ring theorem. -/
structure Rows (A : Utower) where
  P : ∀ a b, ThomRing.Product A a b
  D : ∀ {a b}, (e : Fin a ≃ Fin b) → ThomRing.Action A e
  u : ∀ a, BasedMap (compactify (Std ℂ a)) (A.level a)
  standard : ∀ a v, u a (OnePoint.some v) = A.rep (first ℂ a) v

namespace Rows

theorem exists_rows (A : Utower) : Nonempty (Rows A) := by
  have hp (a n : ℕ) : IsProperMap (@evaluate ℂ _ a ↑n) :=
    properEvaluation (Models.standard ℂ a n) (A.haus a n)
  choose u hu using unitMaps A hp
  exact ⟨⟨fun a b => (products A surj_eval (uBlocks A) (placements ℂ a b)).some,
    fun e => (actions A surj_eval hp (standardRespects ℂ) e).some,u,hu⟩⟩

variable (B : Rows A)

theorem on_id (x : A.level a) : (B.D (Equiv.refl (Fin a))).act x = x := by
  rcases level_cases A surj_eval x with rfl|⟨N,f,v,rfl⟩
  · exact (B.D _).base
  exact (B.D _).rep (a := f) (b := f) (fun _ _ _ => rfl) v

theorem on_comp (e : Fin a ≃ Fin b) (k : Fin b ≃ Fin c) (x : A.level a) :
    (B.D (e.trans k)).act x = (B.D k).act ((B.D e).act x) := by
  rcases level_cases A surj_eval x with rfl|⟨N,f,v,rfl⟩
  · simp only [ThomRing.Action.base]
    rfl
  obtain ⟨M,g,_,hg⟩ := finiteRename ℂ e N
  obtain ⟨_,j,_,hj⟩ := finiteRename ℂ k M
  have h : Rename (e.trans k) f (j (g f)) := by
    intro w n i
    exact (hj _ w n (e i)).trans (hg _ (w ∘ k) n i)
  rw [(B.D e).rep (hg f),(B.D k).rep (hj _),(B.D _).rep h]
  rfl

theorem on_pair (e : Fin a ≃ Fin c) (k : Fin b ≃ Fin d) (x : A.level a) (y : A.level b) :
    (B.D (ThomRingSpec.sum e k)).act ((B.P a b).mul x y) =
      (B.P c d).mul ((B.D e).act x) ((B.D k).act y) := by
  rcases level_cases A surj_eval x with rfl|⟨N,f,v,rfl⟩
  · simp only [ThomRing.Action.base,Product.left]
    rfl
  rcases level_cases A surj_eval y with rfl|⟨M,g,w,rfl⟩
  · simp only [ThomRing.Action.base,Product.right]
    rfl
  obtain ⟨_,u,_,hu⟩ := finiteRename ℂ e N
  obtain ⟨_,t,_,ht⟩ := finiteRename ℂ k M
  obtain ⟨_,r,hr,h₁⟩ := (B.P a b).pair f g
  obtain ⟨_,s,hs,h₂⟩ := (B.P c d).pair (u f) (t g)
  rw [h₁,(B.D e).rep (hu f),(B.D k).rep (ht g),h₂]
  refine ThomRing.Action.on _ _ (row_natural hr hs (hu f) (ht g)) ?_
  rw [app_sum]
  simp [Function.comp_def]

theorem on_assoc (x : A.level a) (y : A.level b) (z : A.level c) :
    (B.D (finCongr (Nat.add_assoc a b c))).act ((B.P (a+b) c).mul ((B.P a b).mul x y) z) =
      (B.P a (b+c)).mul x ((B.P b c).mul y z) := by
  rcases level_cases A surj_eval x with rfl|⟨_,f,v,rfl⟩
  · simp only [Product.left,ThomRing.Action.base]
    rfl
  rcases level_cases A surj_eval y with rfl|⟨_,g,w,rfl⟩
  · simp only [Product.left,Product.right,ThomRing.Action.base]
    rfl
  rcases level_cases A surj_eval z with rfl|⟨_,j,t,rfl⟩
  · simp only [Product.right,ThomRing.Action.base]
    rfl
  obtain ⟨_,fg,hfg,pfg⟩ := (B.P a b).pair f g
  obtain ⟨_,gj,hgj,pgj⟩ := (B.P b c).pair g j
  obtain ⟨_,_,hl,pl⟩ := (B.P (a+b) c).pair fg j
  obtain ⟨_,_,hr,pr⟩ := (B.P a (b+c)).pair f gj
  rw [pfg,pgj,pl,pr]
  exact ThomRing.Action.on _ _ (row_assoc hfg hgj hl hr) (app_assoc v w t)

theorem on_flip (x : A.level a) (y : A.level b) :
    (B.D finAddFlip).act ((B.P a b).mul x y) = (B.P b a).mul y x := by
  rcases level_cases A surj_eval x with rfl|⟨_,f,v,rfl⟩
  · simp only [Product.left,Product.right,ThomRing.Action.base]
    rfl
  rcases level_cases A surj_eval y with rfl|⟨_,g,w,rfl⟩
  · simp only [Product.left,Product.right,ThomRing.Action.base]
    rfl
  obtain ⟨_,_,hl,pl⟩ := (B.P a b).pair f g
  obtain ⟨_,_,hr,pr⟩ := (B.P b a).pair g f
  rw [pl,pr]
  exact ThomRing.Action.on _ _ (row_flip hl hr) (app_flip v w)

def ring : ThomRingSpec.Ring A where
  act e := (B.D e).act
  id _ := B.on_id
  comp := B.on_comp
  mul a b := (B.P a b).mul
  cont a b := (B.P a b).cont
  left a b := (B.P a b).left
  right a b := (B.P a b).right
  natural := B.on_pair
  assoc _ _ _ := B.on_assoc
  symm _ _ := B.on_flip
  η := B.u
  standard a := ⟨_,first_eval,B.standard a⟩
  equivariant e v := by rw [B.standard,B.standard,(B.D e).rep (first_rename ℂ e)]
  add a b v w := by rw [B.standard,B.standard,B.standard,(B.P a b).rep (first_pair ℂ a b)]
  one a x := by
    rcases level_cases A surj_eval x with rfl|⟨_,f,v,rfl⟩
    · simp only [Product.right,ThomRing.Action.base]
      rfl
    obtain ⟨_,_,h,e⟩ := (B.P 0 a).pair (first ℂ 0) f
    rw [B.standard,e]
    exact ThomRing.Action.on _ _ (row_zero h) (app_zero v)
  product a b n m := by
    obtain ⟨_,i,h⟩ := placements ℂ a b n m
    exact ⟨_,i,fun f g => ⟨_,blockFrame_spec i f g,
      (B.P a b).rep (h _ _ _ (blockFrame_spec i f g))⟩⟩

def geometric : ComplexAction B.ring where
  op := fun {a b} => (Double.operation A a b).op
  cont a b := (Double.operation A a b).op_cont
  base := fun p => RawOperation.op_base _ p
  inf := fun x => RawOperation.op_inf _ x
  comp := Double.op_prod A
  mul := Double.op_mul B.P
  id := by
    intro a p h x
    have he : Double.renames p (Equiv.refl _) := by
      have he : p = ⟨LinearIsometry.id,0,by simp⟩ := OnePoint.coe_injective h
      subst p
      intro v
      rfl
    exact (Double.op_rename he (B.D _) x).trans (B.on_id x)
  flip := fun _ _ _ h => Double.op_rename (Double.rename_sw h) (B.D _)
  assoc := fun _ _ _ _ h => Double.op_rename (Double.rename_re h) (B.D _)

def action : ComplexThomModel.Action B.ring := B.geometric.toAction

end Rows
end IndexGeometry.TOP05.ComplexThomModel

namespace IndexGeometry.TOP05.ComplexThomModel
open ComplexThomModelSpec OrthogonalSpec ThomLevels ThomRing ThomRingSpec
open scoped unitInterval
variable {A : Utower}

/-- The localization statement for the explicit row model. -/
def comparisonGoal (B : Rows A) : Prop :=
  ∃ (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
    (E : U) (h : interleaves A.level d E),
    (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = shift B.ring r ⟨chart t, chart u⟩ x) ∧
    ∃ e : L.obj (restrict (spectrum B.action)) ≅ L.obj E,
      ∀ r, stageTest E (spectrum B.action) e (2*r)
        (stageMap (fun n => (h n).1) B.ring r)

theorem ofComparison {B : Rows A} (hc : comparisonGoal B) : ComplexThomModelSpec.result := by
  obtain ⟨d,E,h,hd,e,he⟩ := hc
  exact ⟨A,B.ring,d,E,A.reduction,uBlocks A,
    compareShift B.ring (uBlocks A)
      (properEvaluation (JointTopology.Bundles.Grass.Models.standard ℂ 1 1) (complexTotalHaus 1 1)),
    swapProof B.ring,hd,h,modelOfComparison B.action (fun n => (h n).1) e he⟩

theorem rowsExist : ∃ A : Utower, Nonempty (Rows A) := by
  obtain ⟨A,_⟩ := complexModelTheorem
  exact ⟨A,Rows.exists_rows A⟩

end IndexGeometry.TOP05.ComplexThomModel

namespace IndexGeometry.TOP05.ComplexThomModel
open OrthogonalSpec ThomLevels ThomRing ThomRingSpec JointTopology.Bundles.Frames
open scoped unitInterval
variable {A : Utower} {n N : ℕ}

namespace Double

def line (n : ℕ) (z : ℂ) : Double n (n+1) :=
  ⟨(standard n z.re,(standard n z.im).vec),(standard n z.im).perp⟩

theorem prepend_eq (x : ℝ) (v : V n) :
    prepend x v = (standard n x).vec + inclusion n v := by
  ext i
  cases i using Fin.cases <;>
    simp [prepend,standard,inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

theorem line_push (z : ℂ) (v : V n) : (line n z).push v = prepend z.im v :=
  (prepend_eq _ _).symm

theorem insert (x : ℝ) (z : ℂ) (v : Std ℂ n) :
    up (standard n x) v + (line n z).offset = Fin.cons z v := by
  funext i
  cases i using Fin.cases <;> apply Complex.ext <;>
    simp [up,forward,mix,offset,line,im,re,standard,inclusion,
      LinearMap.isometryOfInner,EuclideanSpace.single,rv,iv]

theorem line_row (x : ℝ) (f : Frame ℂ n N) (m : ℕ) (z : ℂ) (v : Std ℂ n) :
    row (frame (standard n x) f) m (Fin.cons z v) =
      Fin.cons (if m = 0 then z else 0) (row f m v) := by
  have hz : down (standard n x) (line n z).offset = 0 := back_offset (line n z)
  rw [← insert x z v,frame_on _ _ _ _ _ hz]
  split
  · exact insert _ _ _
  · have h : (line n 0).offset = 0 := by
      funext i
      apply Complex.ext <;> simp [offset,line,im,re,standard,mix,EuclideanSpace.single]
    rw [← h]
    exact insert x 0 _

theorem line_rename (x : ℝ) {f : Frame ℂ n N} {k : ℕ} {g : Frame ℂ (1+n) k}
    (h : RowSum (first ℂ 1) f g) :
    Rename (finCongr (Nat.add_comm 1 n)) g (frame (standard n x) f) := by
  intro v m i
  let e := finCongr (Nat.add_comm 1 n)
  have hv : v = Fin.cons (v 0) (fun j => v j.succ) := by
    funext j
    cases j using Fin.cases <;> simp
  have hcons (w : Std ℂ n) (z : ℂ) :
      (Fin.cons z w : Std ℂ (n+1)) ∘ e = Fin.append (fun _ : Fin 1 => z) w := by
    rw [← cons_append,Function.comp_assoc]
    exact funext fun j => congrArg _ (e.symm_apply_apply j)
  suffices row (frame (standard n x) f) m v ∘ e = row g m (v ∘ e) from congrFun this i
  rw [hv,line_row,hcons,hcons,row_sum h,row_first]
  split <;> rfl

theorem op_line (B : Rows A) (z : ℂ) (x : A.level n) :
    (operation A n (n+1)).op (OnePoint.some (line n z)) x = shift B.ring n z x := by
  change _ = (B.D (finCongr (Nat.add_comm 1 n))).act
    ((B.P 1 n).mul (B.u 1 (OnePoint.some (fun _ => z))) x)
  rcases level_cases A surj_eval x with rfl|⟨N,f,v,rfl⟩
  · rw [RawOperation.op_base,ThomRing.Product.right,ThomRing.Action.base]
  obtain ⟨_,g,h,e⟩ := (B.P 1 n).pair (first ℂ 1) f
  rw [op_point,B.standard,e,(B.D _).rep (line_rename z.re h),cons_append]
  exact congrArg (A.rep _) (insert z.re z v)
end Double

theorem line_action (B : Rows A) (x y : ℝ) (f : Loop A n) (v : V n) :
    atVec (B.action.act (OnePoint.some (standard n x)) f) (prepend y v) =
      shift B.ring n ⟨x,y⟩ (atVec f v) := by
  rw [← Double.line_push (⟨x,y⟩ : ℂ) v]
  exact (B.geometric.act_eval (Double.line n ⟨x,y⟩) f v).trans (Double.op_line B _ _)

end IndexGeometry.TOP05.ComplexThomModel

namespace IndexGeometry.TOP05.ComplexThomModel
open OrthogonalSpec ThomLevels ThomRingSpec
open scoped unitInterval
variable {A : Utower} {n : ℕ}

theorem structure_eval (B : Rows A) (t : I) (ht : 2*t.val - 1 ∈ Set.Ioo (-1 : ℝ) 1)
    (f : Loop A n) (y : ℝ) (v : V n) :
    atVec ((restrict (spectrum B.action)).obj.structureMap n (suspMk _ t f))
        (prepend y v) =
      shift B.ring n ⟨(orderIsoIooNegOneOne ℝ).symm ⟨_,ht⟩,y⟩ (atVec f v) := by
  change atVec (B.action.act (OrthogonalSpec.circle n t) f) (prepend y v) = _
  rw [OrthogonalSpec.circle,dite_eq_left ht]
  exact line_action B _ _ _ _

theorem structure_boundary (B : Rows A) (t : I) (ht : 2*t.val - 1 ∉ Set.Ioo (-1 : ℝ) 1)
    (f : Loop A n) :
    (restrict (spectrum B.action)).obj.structureMap n (suspMk _ t f) =
      (loops A (n+1)).point := by
  change B.action.act (OrthogonalSpec.circle n t) f = _
  rw [OrthogonalSpec.circle,dite_eq_right ht]
  exact B.geometric.act_inf f

end IndexGeometry.TOP05.ComplexThomModel

namespace IndexGeometry.TOP05.ComplexThomModel
open CategoryTheory ComplexThomModelSpec IndexGeometry.TOP05.Sequential OrthogonalSpec ConvolutionSpec

/-- Localize a span that lifts the two maps on every even generator.
The lifts need only be based maps of levels. They need not form a map
of spectra or be compatible in r. -/
theorem spanTests {M : Sp.{0}} {E S : U} (p : S ⟶ E) (q : S ⟶ restrict M)
    (hp : stableEquivalences p) (hq : stableEquivalences q)
    (k : ∀ r : ℕ, BasedMap (E.obj.stage (2*r)) (M.val.level (2*r)))
    (lift : ∀ r : ℕ, ∃ l : BasedMap (E.obj.stage (2*r)) (S.obj.stage (2*r)),
      ∀ x, p.hom.level (2*r) (l x) = x ∧ q.hom.level (2*r) (l x) = k r x) :
    ∃ e : L.obj (restrict M) ≅ L.obj E, ∀ r, stageTest E M e (2*r) (k r) := by
  let : L.IsLocalization stableEquivalences :=
    inferInstanceAs (stableEquivalences.{0}.Q.IsLocalization stableEquivalences)
  have : IsIso (L.map p) := Localization.inverts L stableEquivalences p hp
  have : IsIso (L.map q) := Localization.inverts L stableEquivalences q hq
  refine ⟨(asIso (L.map q)).symm ≪≫ asIso (L.map p),?_⟩
  intro r P gen free f i hf hi
  obtain ⟨l,hl⟩ := lift r
  obtain ⟨m,hm,_⟩ := free S l
  have eq : m ≫ q = f := by
    refine (free (restrict M) (k r)).unique ?_ hf
    intro x
    change q.hom.level (2*r) (m.hom.level (2*r) (gen x)) = _
    rw [hm]
    exact (hl x).2
  have ep : m ≫ p = i := by
    refine (free E (BasedMap.id _)).unique ?_ hi
    intro x
    change p.hom.level (2*r) (m.hom.level (2*r) (gen x)) = _
    rw [hm]
    exact (hl x).1
  rw [← eq,← ep,L.map_comp,L.map_comp]
  change (L.map m ≫ L.map q) ≫ inv (L.map q) ≫ L.map p = _
  rw [Category.assoc,IsIso.hom_inv_id_assoc]

open ThomLevels ThomRingSpec
open scoped unitInterval

theorem ofSpan {A : Utower} (B : Rows A)
    {d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))}
    (hd : ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = shift B.ring r ⟨chart t, chart u⟩ x)
    {E : U} (h : interleaves A.level d E)
    {S : U} (p : S ⟶ E) (q : S ⟶ restrict (spectrum B.action))
    (hp : stableEquivalences p) (hq : stableEquivalences q)
    (lift : ∀ r : ℕ, ∃ l : BasedMap (E.obj.stage (2*r)) (S.obj.stage (2*r)),
      ∀ x, p.hom.level (2*r) (l x) = x ∧ q.hom.level (2*r) (l x) =
        stageMap (fun n => (h n).1) B.ring r x) : ComplexThomModelSpec.result :=
  ofComparison (B := B) ⟨d,E,h,hd,
    spanTests p q hp hq (stageMap (fun n => (h n).1) B.ring) lift⟩

theorem models :
    ∃ (A : Utower) (B : Rows A)
      (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
      (E : U), interleaves A.level d E ∧
      (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
        d r (suspMk _ t (suspMk _ u x)) = shift B.ring r ⟨chart t, chart u⟩ x) ∧
      laws (spectrum B.action) (pairing B.action) (one B.ring) := by
  obtain ⟨A,⟨B⟩⟩ := rowsExist
  choose d hd using ThomRing.complexStructure B.ring
  obtain ⟨E,h⟩ := interpolationTheorem A.level A.cg d
  exact ⟨A,B,d,E,h,hd,ringLaws B.action⟩

end IndexGeometry.TOP05.ComplexThomModel

open JointGeometry.Spectra.Specs Topology TopologicalSpace CategoryTheory
open scoped unitInterval
namespace IndexGeometry.TOP05.ComplexThomModel.MappingPath
open private continuous_to_kification compactlyGenerated_kification continuous_from_kification_id compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open StableModel.Cubes IndexGeometry.TOP05.Sequential ComplexThomModelSpec

variable {X Y : BasedSpace.{0}} (k : BasedMap X Y)

def Raw := {p : X × C(I,Y) // p.2 0 = k p.1}

instance : TopologicalSpace (Raw k) := by unfold Raw; infer_instance

def space : BasedSpace :=
  @based (Raw k) (compactlyGenerated.{0} (Raw k))
    ⟨(X.point,ContinuousMap.const _ Y.point), k.point_eq.symm⟩

def raw (p : space k) : Raw k := p

theorem raw_cont : Continuous (raw k) := @continuous_from_kification_id.{0} (Raw k) _

def left : BasedMap (space k) X :=
  ⟨⟨fun p => (raw k p).val.1, continuous_fst.comp
    (continuous_subtype_val.comp (raw_cont k))⟩,rfl⟩

def track : C(space k,C(I,Y)) :=
  ⟨fun p => (raw k p).val.2, continuous_snd.comp
    (continuous_subtype_val.comp (raw_cont k))⟩

def right : BasedMap (space k) Y :=
  ⟨⟨fun p => track k p 1, (track k).continuous.eval_const _⟩,rfl⟩

theorem track_zero (p : space k) : track k p 0 = k (left k p) := (raw k p).property

theorem ext {p q : space k} (h : left k p = left k q)
    (g : ∀ t, track k p t = track k q t) : p = q :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext g))

theorem cg (hx : IsCGWH X) (hy : IsCGWH Y) : IsCGWH (space k) := by
  refine ⟨@compactlyGenerated_kification.{0} (Raw k) _,?_⟩
  intro K a b
  convert (hx.2 K ((left k).hom.comp a) ((left k).hom.comp b)).inter
    (isClosed_iInter (fun t : I => hy.2 K
      ⟨_, ((track k).continuous.comp a.continuous).eval_const t⟩
      ⟨_, ((track k).continuous.comp b.continuous).eval_const t⟩)) using 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨congrArg (left k) h,fun t => congrArg (fun p => track k p t) h⟩,
    fun h => ext k h.1 h.2⟩

def mk (x : X) (γ : C(I,Y)) (h : γ 0 = k x) : space k :=
  (show Raw k from ⟨(x,γ),h⟩)

theorem mk_cont {D : Type} [TopologicalSpace D] [UCompactlyGeneratedSpace.{0} D]
    (x : D → X) (γ : D → C(I,Y)) (h : ∀ d, γ d 0 = k (x d))
    (hx : Continuous x) (hg : Continuous (fun p : D × I => γ p.1 p.2)) :
    Continuous (fun d => mk k (x d) (γ d) (h d)) := by
  have hc : Continuous γ := ContinuousMap.continuous_of_continuous_uncurry γ hg
  have hr : Continuous (fun d => raw k (mk k (x d) (γ d) (h d))) :=
    (hx.prodMk hc).subtype_mk h
  apply continuous_from_uCompactlyGeneratedSpace.{0}
  intro K f
  exact continuous_to_kification (K := K) (A := Raw k) ⟨_,hr.comp f.continuous⟩

def lift (hx : IsCGWH X) : BasedMap X (space k) := by
  letI := hx.1
  exact ⟨⟨_,mk_cont k id (fun x => ContinuousMap.const _ (k x)) (fun _ => rfl)
    continuous_id (k.hom.continuous.comp continuous_fst)⟩,
    ext k rfl (fun _ => k.point_eq)⟩

theorem cubeHom {D Z : BasedSpace.{0}} (f g : BasedMap D Z)
    (H : I × D → Z) (hc : Continuous H) (h0 : ∀ p, H (0,p) = f p)
    (h1 : ∀ p, H (1,p) = g p) (hb : ∀ t, H (t,D.point) = Z.point)
    {d} (a : CubicalLoop d D) : GenLoop.Homotopic (mapLoop f a) (mapLoop g a) := by
  refine ⟨{
    toFun := fun p => H (p.1,a p.2)
    continuous_toFun := hc.comp (continuous_fst.prodMk (a.1.continuous.comp continuous_snd))
    map_zero_left := fun v => h0 (a v)
    map_one_left := fun v => h1 (a v)
    prop' := ?_ }⟩
  intro t v hv
  change H (t,a v) = f (a v)
  rw [GenLoop.boundary a v hv, hb, f.point_eq]

theorem shrink (hx : IsCGWH X) (hy : IsCGWH Y) {d} (a : CubicalLoop d (space k)) :
    GenLoop.Homotopic (mapLoop (lift k hx) (mapLoop (left k) a)) a := by
  let := (cg k hx hy).1
  let : UCompactlyGeneratedSpace.{0} (I × space k) := compactlyGenerated_interval_prod
  let γ (p : I × space k) : C(I,Y) :=
    ⟨fun t => track k p.2 (t * p.1), (track k p.2).continuous.comp
      (continuous_id.mul continuous_const)⟩
  have e (p : I × space k) : γ p 0 = k (left k p.2) := by
    change track k p.2 (0 * p.1) = _
    rw [zero_mul,track_zero]
  have hc := mk_cont k (fun p : I × space k => left k p.2) γ e
    ((left k).hom.continuous.comp continuous_snd)
    (((track k).continuous.comp (continuous_snd.comp continuous_fst)).eval
      (continuous_snd.mul (continuous_fst.comp continuous_fst)))
  refine cubeHom ((lift k hx).comp (left k)) (BasedMap.id _) _ hc ?_ ?_ ?_ a
  · intro p
    refine ext k rfl ?_
    intro t
    change track k p (t * 0) = k (left k p)
    rw [mul_zero,track_zero]
  · intro p
    refine ext k rfl ?_
    intro t
    change track k p (t * 1) = track k p t
    rw [mul_one]
  · exact fun _ => ext k rfl (fun _ => rfl)

theorem endpoints {d} (a : CubicalLoop d (space k)) :
    GenLoop.Homotopic (mapLoop k (mapLoop (left k) a)) (mapLoop (right k) a) :=
  cubeHom (k.comp (left k)) (right k) (fun p => track k p.2 p.1)
    (((track k).continuous.comp continuous_snd).eval continuous_fst)
    (track_zero k) (fun _ => rfl) (fun _ => rfl) a

theorem detect (hx : IsCGWH X) (hy : IsCGWH Y) {d} (a : CubicalLoop d (space k))
    (h : GenLoop.Homotopic (mapLoop (left k) a) GenLoop.const) :
    GenLoop.Homotopic a GenLoop.const := by
  have e : mapLoop (lift k hx) (GenLoop.const : CubicalLoop d X) = GenLoop.const :=
    GenLoop.ext _ _ fun _ => (lift k hx).point_eq
  have j := mapLoop_homotopic (lift k hx) h
  rw [e] at j
  exact (shrink k hx hy a).symm.trans j

variable {E F : U} (f : ∀ n, BasedMap (E.obj.stage n) (F.obj.stage n))

def stepAt (E : U) (n : ℕ) (t : I) (x : E.obj.stage n) :=
  E.obj.structureMap n (suspMk _ t x)

theorem stepAt_cont (E : U) (n : ℕ) :
    Continuous (fun p : I × E.obj.stage n => stepAt E n p.1 p.2) :=
  (E.obj.structureMap n).hom.continuous.comp (continuous_suspMk _)

theorem stepAt_base (E : U) (n : ℕ) {t : I} {x : E.obj.stage n}
    (h : t = 0 ∨ t = 1 ∨ x = (E.obj.stage n).point) :
    stepAt E n t x = (E.obj.stage (n+1)).point := by
  unfold stepAt
  rw [suspMk_eq_point h,BasedMap.point_eq]

structure Compatible where
  H : ∀ n (t : I) (x : E.obj.stage n),
    Path (f (n+1) (stepAt E n t x)) (stepAt F n t (f n x))
  cont : ∀ n, Continuous (fun p : (I × E.obj.stage n) × I => H n p.1.1 p.1.2 p.2)
  base : ∀ n t x, t = 0 ∨ t = 1 ∨ x = (E.obj.stage n).point →
    ∀ s, H n t x s = (F.obj.stage (n+1)).point

variable {f} (C : Compatible f) (n : ℕ)

def firstPath (p : I × space (f n)) :
    Path (f (n+1) (stepAt E n p.1 (left (f n) p.2)))
      (stepAt F n p.1 (f n (left (f n) p.2))) :=
  C.H n p.1 (left (f n) p.2)

def secondPath (p : I × space (f n)) :
    Path (stepAt F n p.1 (f n (left (f n) p.2))) (stepAt F n p.1 (right (f n) p.2)) :=
  ⟨⟨fun s => stepAt F n p.1 (track (f n) p.2 s),
    (stepAt_cont F n).comp (continuous_const.prodMk (track (f n) p.2).continuous)⟩,
    congrArg (stepAt F n p.1) (track_zero (f n) p.2),rfl⟩

def joined (p : I × space (f n)) :=
  (firstPath C n p).trans (secondPath n p)

theorem joined_cont : Continuous (fun p : (I × space (f n)) × I => joined C n p.1 p.2) := by
  exact Path.trans_continuous_family (firstPath C n)
    ((C.cont n).comp (((continuous_fst.comp continuous_fst).prodMk
      ((left (f n)).hom.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd))
    (secondPath n) ((stepAt_cont F n).comp ((continuous_fst.comp continuous_fst).prodMk
      (((track (f n)).continuous.comp (continuous_snd.comp continuous_fst)).eval continuous_snd)))

def transition : BasedMap (suspension (space (f n))) (space (f (n+1))) := by
  letI := (cg (f n) (E.property n) (F.property n)).1
  letI : UCompactlyGeneratedSpace.{0} (I × space (f n)) := compactlyGenerated_interval_prod
  refine suspDesc ⟨_,mk_cont (f (n+1))
    (fun p : I × space (f n) => stepAt E n p.1 (left (f n) p.2))
    (fun p => (joined C n p).toContinuousMap) (fun p => (joined C n p).source)
    ((stepAt_cont E n).comp (continuous_fst.prodMk
      ((left (f n)).hom.continuous.comp continuous_snd))) (joined_cont C n)⟩ ?_
  intro p hp
  have h : p.1 = 0 ∨ p.1 = 1 ∨ left (f n) p.2 = (E.obj.stage n).point :=
    hp.imp_right (Or.imp_right (fun e => (congrArg (left (f n)) e).trans (left (f n)).point_eq))
  refine ext _ (stepAt_base E n h) ?_
  intro s
  change joined C n p s = (F.obj.stage (n+1)).point
  unfold joined
  rw [Path.trans_apply]
  split
  · exact C.base n _ _ h _
  · apply stepAt_base F n
    exact hp.imp_right (Or.imp_right (fun e => congrArg (fun u => track (f n) u _) e))

def total : U :=
  ⟨⟨fun m => space (f m),transition C⟩,
    fun m => cg (f m) (E.property m) (F.property m)⟩

def proj : total C ⟶ E := ⟨⟨fun m => left (f m),fun _ _ _ => rfl⟩⟩

def eval : total C ⟶ F :=
  ⟨⟨fun m => right (f m),fun m t x => (joined C m (t,x)).target⟩⟩

theorem proj_stable : stableEquivalences (proj C) := by
  apply stableOfLater (proj C).hom
  · intro m d a _
    exact .now ⟨mapLoop (lift (f m) (E.property m)) a,GenLoop.Homotopic.refl a⟩
  · intro m d a _ h
    exact .now (detect (f m) (E.property m) (F.property m) a h)

theorem rise {D : JointGeometry.Spectra.Specs.Spectrum.{0}} {m d : ℕ}
    {a : CubicalLoop d (D.stage m)} (h : GenLoop.Homotopic a GenLoop.const) :
    GenLoop.Homotopic (advance D m a) GenLoop.const := by
  have e : advance D m (GenLoop.const : CubicalLoop d (D.stage m)) = GenLoop.const :=
    GenLoop.ext _ _ fun _ => ((congrArg (D.structureMap m) (suspMk_eq_point (.inr (.inr rfl)))).trans (D.structureMap m).point_eq)
  have j : GenLoop.Homotopic (advance D m a)
      (advance D m (GenLoop.const : CubicalLoop d (D.stage m))) :=
    mapLoop_homotopic _ (suspendLoop_homotopic h)
  rwa [e] at j

theorem stableEven {D G : U} (p : D ⟶ G)
    (sur : ∀ r d (a : CubicalLoop d (G.obj.stage (2*r))), 2 ≤ d →
      Later G.obj (Hits p.hom) a)
    (inj : ∀ r d (a : CubicalLoop d (D.obj.stage (2*r))), 2 ≤ d →
      GenLoop.Homotopic (mapLoop (p.hom.level (2*r)) a) GenLoop.const →
      Later D.obj (Null D.obj) a) : stableEquivalences p := by
  apply stableOfLater p.hom
  · intro m d a hd
    by_cases e : m % 2 = 0
    · obtain ⟨r,rfl⟩ : ∃ r, m = 2*r := ⟨m/2,by omega⟩
      exact sur r d a hd
    · apply Later.step
      have g : ∀ i, i = 2*(m/2+1) → ∀ b : CubicalLoop (d+1) (G.obj.stage i),
          Later G.obj (Hits p.hom) b := by
        rintro _ rfl b
        exact sur _ _ b (by omega)
      exact g _ (by omega) _
  · intro m d a hd h
    by_cases e : m % 2 = 0
    · obtain ⟨r,rfl⟩ : ∃ r, m = 2*r := ⟨m/2,by omega⟩
      exact inj r d a hd h
    · apply Later.step
      have g : ∀ i, i = 2*(m/2+1) → ∀ b : CubicalLoop (d+1) (D.obj.stage i),
          GenLoop.Homotopic (mapLoop (p.hom.level i) b) GenLoop.const →
          Later D.obj (Null D.obj) b := by
        rintro _ rfl b hb
        exact inj _ _ b (by omega) hb
      apply g _ (by omega)
      rw [← advanceMap]
      exact rise h

def ImageAt (f : ∀ n, BasedMap (E.obj.stage n) (F.obj.stage n)) (m d : ℕ)
    (a : CubicalLoop d (F.obj.stage m)) : Prop :=
  ∃ b : CubicalLoop d (E.obj.stage m), GenLoop.Homotopic (mapLoop (f m) b) a

include C in
theorem hit {m d : ℕ} {a : CubicalLoop d (F.obj.stage m)}
    (h : Later F.obj (ImageAt f) a) : Later F.obj (Hits (eval C).hom) a := by
  induction h with
  | @now m d a h =>
    obtain ⟨b,hb⟩ := h
    exact .now ⟨mapLoop (lift (f m) (E.property m)) b,hb⟩
  | step _ ih => exact .step ih

theorem pullNull {m d : ℕ} {a : CubicalLoop d (E.obj.stage m)}
    (h : Later E.obj (Null E.obj) a) :
    ∀ b : CubicalLoop d ((total C).obj.stage m),
      a = mapLoop ((proj C).hom.level m) b → Later (total C).obj (Null (total C).obj) b := by
  induction h with
  | @now m d a h =>
    rintro b rfl
    exact .now (detect (f m) (E.property m) (F.property m) b h)
  | @step m d a _ ih =>
    intro b e
    exact .step (ih _ (by rw [e,advanceMap]))

theorem eval_stable
    (sur : ∀ r d (a : CubicalLoop d (F.obj.stage (2*r))), 2 ≤ d →
      Later F.obj (ImageAt f) a)
    (inj : ∀ r d (a : CubicalLoop d (E.obj.stage (2*r))), 2 ≤ d →
      GenLoop.Homotopic (mapLoop (f (2*r)) a) GenLoop.const →
      Later E.obj (Null E.obj) a) : stableEquivalences (eval C) := by
  apply stableEven
  · exact fun r d a hd => hit C (sur r d a hd)
  · intro r d a hd h
    exact pullNull C (inj r d (mapLoop (left (f (2*r))) a) hd
      ((endpoints _ a).trans h)) a rfl

/-- Evaluate each relative homotopy on the reduced cylinder. Both ends of
the interval and the basepoint line give the constant path. -/
def ofHomotopies
    (h : ∀ m, ((f (m+1)).comp (E.obj.structureMap m)).hom.HomotopicRel
      ((F.obj.structureMap m).comp (suspMap (f m))).hom
      {(suspension (E.obj.stage m)).point}) : Compatible f where
  H m t x := (h m).some.toHomotopy.evalAt (suspMk _ t x)
  cont m := (h m).some.continuous.comp
    (continuous_snd.prodMk ((continuous_suspMk _).comp continuous_fst))
  base m t x hx s := by
    have hs := suspMk_eq_point hx
    exact ((h m).some.eq_fst s (Set.mem_singleton_iff.mpr hs)).trans
      ((congrArg (f (m+1)) (stepAt_base E m hx)).trans (f (m+1)).point_eq)

/-- Strictify the comparison using paths. The even-stage cube tests show
that the endpoint evaluation, like the projection, is a stable equivalence.
The constant paths lift the specified even maps before localization. -/
theorem stableSpan (D : ComplexThomTransitionSpec.Data) (ha : ComplexThomCubes.Actions D) :
    ∃ (S : U) (p : S ⟶ D.E) (q : S ⟶ D.F),
      stableEquivalences p ∧ stableEquivalences q ∧
      ∀ r, ∃ l : BasedMap (D.E.obj.stage (2*r)) (S.obj.stage (2*r)),
        ∀ x, p.hom.level (2*r) (l x) = x ∧ q.hom.level (2*r) (l x) = D.k r x := by
  obtain ⟨f,hf,h⟩ := ComplexThomTransition.result D
  let C := ofHomotopies h
  obtain ⟨sur,inj⟩ := ComplexThomCubes.result D ha f hf
  refine ⟨total C,proj C,eval C,proj_stable C,eval_stable C sur inj,?_⟩
  intro r
  refine ⟨lift (f (2*r)) (D.E.property (2*r)),fun x => ⟨rfl,?_⟩⟩
  change f (2*r) x = D.k r x
  rw [hf]

end IndexGeometry.TOP05.ComplexThomModel.MappingPath

namespace IndexGeometry.TOP05.ComplexThomModel
open ComplexThomModelSpec ComplexThomTransitionSpec OrthogonalSpec ThomLevels ThomRingSpec

/-- Compare the interleaved Thom spectrum with the restriction of the
orthogonal loop model, using the very same block products and units. -/
def Rows.transitionData {A : Utower} (B : Rows A)
    {d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))}
    (hd : ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = shift B.ring r ⟨chart t, chart u⟩ x)
    {E : U} (h : interleaves A.level d E) : Data where
  A := A
  R := B.ring
  d := d
  E := E
  h := h
  hd := hd
  F := restrict (spectrum B.action)
  e _ := rfl
  k := stageMap (fun r => (h r).1) B.ring
  step _ := structure_eval B
  boundary _ := structure_boundary B
  eval_k r x v := by
    change atVec (stageMap (fun i => (h i).1) B.ring r (tr (h r).1.symm x)) v = _
    rw [tr_apply,stageMap_apply]
    rfl

/-- The complex Grassmann tower admits a commutative orthogonal model.
Its stable comparison identifies all even generators, the zero-rank unit
and the products on the full smashes of generating spaces. -/
theorem result : ComplexThomModelSpec.result := by
  obtain ⟨A,B,d,E,h,hd,_⟩ := models
  have ha : ComplexThomCubes.Actions (B.transitionData hd h) :=
    fun _ e => ⟨B.D e,rfl⟩
  obtain ⟨S,p,q,hp,hq,hl⟩ := MappingPath.stableSpan (B.transitionData hd h) ha
  exact ofSpan B hd h p q hp hq hl

end IndexGeometry.TOP05.ComplexThomModel
