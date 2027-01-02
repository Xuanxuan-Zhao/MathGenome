import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddStep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Counit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalOddIndependence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalOddUpperBound

/-!
The odd-primary induction step for reduced cohomology of K(𝔽ₚ,n).
Through degree 2n+1 we use suspension and the counit, with negation
separating the possible extra square at the endpoint. Above this range
the product tests and the bar filtration give opposite injections
between the coefficient space and the cohomology group.
-/

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddStep
open CategoryTheory UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open UniversalOddIndependence (grade_comp shift_gt zero_weight representing_restriction
  restriction restrict_inj)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ} {P : Powers.{0} p} {B : Beta.{0} p}

/-- An injection from a finite set is onto if there is an injection back. -/
lemma finite_transfer {U V : Type} [Finite U] (f : U → V) (g : V → U)
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Bijective f := by
  refine ⟨hf, fun v => ?_⟩
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective (hg.comp hf) (g v)
  exact ⟨a, hg ha⟩

section Stable
variable {j : ℕ}

lemma finite_words (hp : 2 < p) (j : ℕ) : Finite (StableWord p j) :=
  (UniversalOddUpperBound.finite_weights hp (j+1)).subset
    (by intro w hw; exact Nat.lt_succ_of_le (le_of_eq hw.2))

lemma strict_weight (hp : 2 < p) (w : Word) (h : weight p w ≤ n) :
    strict p n w := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    rw [weight] at h
    have le := shift_gt hp i
    rw [strict,ite_eq_right (by omega : p ≠ 2)]
    exact ⟨by omega,ih (by omega)⟩

def singleWord (hp : 2 < p) (hj : j ≤ n) (w : StableWord p j) : Monomial p n (n+j) :=
  ⟨[w.val], by simp, by
    simpa only [List.mem_singleton,forall_eq] using
      And.intro w.property.1 (strict_weight hp w.val (w.property.2.le.trans hj)),
    by simp, by simp [total,degree,w.property.2]⟩

lemma singleWord_inj (hp : 2 < p) (hj : j ≤ n) : Function.Injective (singleWord hp hj) := by
  intro u v h
  exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1

lemma singleWord_value (hp : 2 < p) (hj : j ≤ n) (c : Cups p (space p n)) (A : Action p n)
    (x : Group p n n) (w : StableWord p j) :
    monomialValue c A x (singleWord hp hj w) = stableValue A x w := by
  unfold monomialValue stableValue
  change regrade _ (UniversalHomologySpec.product c A x [w.val]) = _
  rw [UniversalHomologySpec.product,grade_comp]

def singletonEquiv (hp : 2 < p) (hj : j < n ∨ j = n ∧ Odd n) :
    StableWord p j ≃ Monomial p n (n+j) :=
  Equiv.ofBijective (singleWord hp (show j ≤ n by omega)) (by
    refine ⟨singleWord_inj hp _, ?_⟩
    rintro ⟨l,hne,ha,ho,hd⟩
    match l with
    | [] => contradiction
    | [w] =>
      have hw : weight p w = j := by simpa [total,degree] using hd
      exact ⟨⟨w,(ha w (by simp)).1,hw⟩,Subtype.ext rfl⟩
    | u::v::l =>
      simp only [total,List.map_cons,List.sum_cons,degree] at hd
      have hu := zero_weight hp (w := u) (by omega)
      have hv := zero_weight hp (w := v) (by omega)
      subst u v
      have hh := (List.pairwise_cons.mp ho).1 [] (by simp)
      have he : Even n := by
        simpa [ordered, degree, weight, show p ≠ 2 by omega] using hh
      exact ((Nat.not_even_iff_odd.mpr (hj.resolve_left (by omega)).2) he).elim)

lemma stable_iff (hp : 2 < p) (hj : j < n ∨ j = n ∧ Odd n) (c : Cups p (space p n))
    (A : Action p n) (x : Group p n n) :
    BasisAt (stableValue (d := j) A x) ↔ BasisAt (monomialValue (d := n+j) c A x) := by
  let e := singletonEquiv hp hj
  have hv (w : StableWord p j) : monomialValue c A x (e w) = stableValue A x w := by
    exact singleWord_value hp (by omega) c A x w
  unfold BasisAt
  refine and_congr_right fun _ => ?_
  let he := Finsupp.equivCongrLeft (M := ZMod p) e
  rw [← Function.Bijective.of_comp_iff (fun a : Monomial p n (n+j) →₀ ZMod p => a.sum fun i r => r.val • monomialValue c A x i) he.bijective]
  apply iff_of_eq
  apply congrArg Function.Bijective
  funext a
  change _ = Finsupp.sum (Finsupp.equivMapDomain e a) (fun m r => r.val • monomialValue c A x m)
  rw [Finsupp.sum_equivMapDomain]
  simp only [hv]

end Stable

section Reflection
open JointGeometry.Spectra.Specs Cofiber CofiberSpec
open scoped unitInterval
open private compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {X : BasedSpace.{0}} {ι : Family.{0}}

def opposite (p n : ℕ) : BasedMap (K (ZMod p) n) (K (ZMod p) n) :=
  EMNormalization.coeffMap (-LinearMap.id) n

lemma opposite_val (x : K (ZMod p) n) :
    opposite p n x = -(show Linearize.Vals (ZMod p) n from x) := by
  change Finsupp.mapRange (-LinearMap.id : ZMod p →ₗ[ℤ] ZMod p) (map_zero _) (show Linearize.Vals (ZMod p) n from x) = _
  ext
  simp

lemma add_cont {T : Type} [TopologicalSpace T] [CompactlyGeneratedSpace T]
    {f g : T → K (ZMod p) n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => Linearize.addAt (ZMod p) n (f t) (g t)) := by
  apply continuous_from_compactlyGeneratedSpace
  intro A _ _ _ a ha
  exact (Linearize.addFamily_cont (ZMod p) n (f ∘ a) (hf.comp ha)).comp
    (continuous_id.prodMk (hg.comp ha))

def folded (f : BasedMap (suspension X) (K (ZMod p) n)) (s t : I) (x : X) : K (ZMod p) n :=
  Linearize.addAt (ZMod p) n
    (Linearize.addAt (ZMod p) n (f (suspMk X (min t s) x))
      (f (suspMk X (min (unitInterval.symm t) s) x)))
    (opposite p n (f (suspMk X s x)))

lemma fold_null (hx : Nonempty (Spaces.basedCells X))
    (f : BasedMap (suspension X) (K (ZMod p) n)) :
    ∃ l : BasedMap (suspension X) (K (ZMod p) n),
      cls (.const _ _) = cls l ∧ ∀ z, l z = Linearize.addAt (ZMod p) n (f z) (f (reflect X z)) := by
  have : CompactlyGeneratedSpace X := Counit.generated hx
  have : CompactlyGeneratedSpace (I × X) := compactlyGenerated_interval_prod
  have : CompactlyGeneratedSpace (I × I × X) := compactlyGenerated_interval_prod
  let F : C(I × I × X,K (ZMod p) n) :=
    ⟨fun a => folded f a.1 a.2.1 a.2.2, by
      apply add_cont
      · apply add_cont
        · exact f.hom.continuous.comp ((continuous_suspMk X).comp
            ((continuous_snd.fst.min continuous_fst).prodMk continuous_snd.snd))
        · exact f.hom.continuous.comp ((continuous_suspMk X).comp
            (((unitInterval.continuous_symm.comp continuous_snd.fst).min continuous_fst).prodMk
              continuous_snd.snd))
      · exact (opposite p n).hom.continuous.comp (f.hom.continuous.comp
          ((continuous_suspMk X).comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  have e0 (s : I) : (0:I) ≤ s := s.property.1
  have e1 (s : I) : s ≤ (1:I) := s.property.2
  have z : (K (ZMod p) n).point = (0 : Linearize.Vals (ZMod p) n) := rfl
  have h₀ (s : I) (x : X) : F (s,0,x) = (K (ZMod p) n).point := by
    change folded f s 0 x = _
    simp only [folded,Linearize.addAt,opposite_val,unitInterval.symm_zero,min_eq_left (e0 s),
      min_eq_right (e1 s),susZero,f.point_eq,z,zero_add,add_neg_cancel]
  have h₁ (s : I) (x : X) : F (s,1,x) = (K (ZMod p) n).point := by
    change folded f s 1 x = _
    simp only [folded,Linearize.addAt,opposite_val,unitInterval.symm_one,min_eq_left (e0 s),
      min_eq_right (e1 s),susZero,f.point_eq,z,add_zero,add_neg_cancel]
  have hp (s t : I) : F (s,t,X.point) = (K (ZMod p) n).point := by
    change folded f s t X.point = _
    simp only [folded,Linearize.addAt,opposite_val,susPt,f.point_eq,z,neg_zero,zero_add]
  let H := susFamily F h₀ h₁ hp
  let l : BasedMap (suspension X) (K (ZMod p) n) :=
    ⟨⟨fun a => H (1,a),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,hp 1 0⟩
  refine ⟨l,rel H (susInd X fun t x => ?_) (fun _ => rfl) (fun s => hp s 0),susInd X fun t x => ?_⟩
  · change folded f 0 t x = (K (ZMod p) n).point
    simp only [folded,Linearize.addAt,opposite_val,min_eq_right (e0 _),susZero,f.point_eq,z,neg_zero,zero_add]
  · change folded f 1 t x = Linearize.addAt _ _ (f (suspMk X t x))
      (f (suspMk X (unitInterval.symm t) x))
    simp only [folded,Linearize.addAt,opposite_val,min_eq_left (e1 _),susOne,f.point_eq,z,neg_zero,add_zero]

lemma ev_zero (hr : Represents ι) (hx : Nonempty (Spaces.basedCells X)) (p n : ℕ) :
    ev ι (.const X (K (ZMod p) n)) = 0 := by
  obtain ⟨_,_,h,_⟩ := hr (ZMod p) n X hx
  let f := BasedMap.const X (K (ZMod p) n)
  have ht := h f f f (fun _ => (zero_add (0 : Linearize.Vals (ZMod p) n)).symm)
  exact (add_left_cancel ((add_zero _).trans ht)).symm

lemma ev_opposite (hr : Represents ι) (hx : Nonempty (Spaces.basedCells X))
    (f g : BasedMap X (K (ZMod p) n)) (he : ∀ x, g x = -(show Linearize.Vals (ZMod p) n from f x)) :
    ev ι g = -ev ι f := by
  obtain ⟨_,_,h,_⟩ := hr (ZMod p) n X hx
  apply eq_neg_of_add_eq_zero_left
  rw [← h g f (.const _ _) (by
    intro x
    rw [he]
    exact (neg_add_cancel (show Linearize.Vals (ZMod p) n from f x)).symm),ev_zero hr hx]

lemma ev_reflect (hr : Represents ι) (hx : Nonempty (Spaces.basedCells X))
    (f : BasedMap (suspension X) (K (ZMod p) n)) :
    ev ι (f.comp (reflect X)) = -ev ι f := by
  obtain ⟨e,he,h,_⟩ := hr (ZMod p) n _ (Counit.suspCells hx)
  obtain ⟨l,hl,hl'⟩ := fold_null hx f
  have eq := h f (f.comp (reflect X)) l hl'
  rw [← he l,← hl,he,ev_zero hr (Counit.suspCells hx)] at eq
  exact eq_neg_of_add_eq_zero_right eq.symm

lemma post_cls {Y Z : BasedSpace.{0}} {f g : BasedMap X Y} (h : cls f = cls g)
    (u : BasedMap Y Z) : cls (u.comp f) = cls (u.comp g) := by
  obtain ⟨H⟩ := Cofiber.hom h
  exact rel ⟨fun t => u (H t),u.hom.continuous.comp H.continuous⟩
    (fun x => congrArg u (H.apply_zero x)) (fun x => congrArg u (H.apply_one x))
    (fun s => (congrArg u (H.eq_fst s (show X.point ∈ ({X.point} : Set X) from rfl))).trans
      (u.comp f).point_eq)

abbrev structureArrow (p n : ℕ) : BasedMap (suspension (K (ZMod p) n)) (K (ZMod p) (n+1)) := sigma (ZMod p) (Linearize.spectrum (ZMod p)) n

lemma structure_neg (p n : ℕ) (z : suspension (K (ZMod p) n)) :
    structureArrow p n (suspMap (opposite p n) z) =
      -(show Linearize.Vals (ZMod p) (n+1) from structureArrow p n z) := by
  induction z using Cofiber.susInd with
  | h t x =>
    let L := LinearizeSpec.push (ZMod p) (Linearize.base n) (Linearize.base (n+1))
      (Linearize.move (OrthogonalSpec.circle n t))
    change L (opposite p n x) = - L x
    rw [opposite_val,map_neg]

lemma structure_anti (hr : Represents ι) (y : Group p (n+1) d) :
    pullH (suspMap (opposite p n)) (ZMod p) d (pullH (structureArrow p n) (ZMod p) d y) =
      -pullH (structureArrow p n) (ZMod p) d y := by
  have hx := EMLetters.cells (ZMod p) n
  have hs := Counit.suspCells hx
  let s := structureArrow p n
  obtain ⟨a,ha,_⟩ := hr (ZMod p) (n+1) _ hs
  have eq : cls (s.comp (suspMap (opposite p n))) = cls (s.comp (reflect _)) := by
    apply a.injective
    rw [ha,ha,ev_opposite hr hs s _ (structure_neg p n)]
    exact (ev_reflect hr hx s).symm
  obtain ⟨b,hb,_⟩ := hr (ZMod p) d _ (EMLetters.cells (ZMod p) (n+1))
  obtain ⟨t,rfl⟩ := b.surjective y
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective t
  have e := congrArg (fun v => b v) (show Quotient.mk _ u = cls u by rfl)
  rw [e,hb]
  unfold ev
  rw [← EMNormalization.pull_comp s u,← EMNormalization.pull_comp (suspMap (opposite p n)) (u.comp s)]
  obtain ⟨c,hc,_⟩ := hr (ZMod p) d _ hs
  change ev ι (u.comp (s.comp (suspMap (opposite p n)))) = -ev ι (u.comp s)
  rw [← hc,post_cls eq,hc]
  exact ev_reflect hr hx (u.comp s)

lemma fundamental_neg (hr : Represents ι) (p n : ℕ) :
    pullH (opposite p n) (ZMod p) n (ι (ZMod p) n) = -ι (ZMod p) n := by
  have he := ev_opposite hr (EMLetters.cells (ZMod p) n) (.id _) (opposite p n) opposite_val
  refine he.trans (congrArg Neg.neg ?_)
  let F := P202Specs.RelativeSingularChains.relativeFunctor OrdinarySpec.sing
  change HomologicalComplex.homologyMap
    ((OrdinarySpec.contra (ZMod p)).map (F.map (𝟙 (space p n))).op) (n : ℤ)
      (ι (ZMod p) n) = _
  rw [F.map_id,op_id,CategoryTheory.Functor.map_id,HomologicalComplex.homologyMap_id]
  rfl

lemma square_fixed (hr : Represents ι) {c : Cups p (space p n)} (hc : IsCup c) :
    let u := ι (ZMod p) n
    pullH (opposite p n) (ZMod p) (n+n) (c _ _ u u) = c _ _ u u := by
  intro u
  let f := SmashSpec.pointed (opposite p n)
  obtain ⟨a,ha⟩ := RelativeLaws.reps (space p n) (ZMod p) n u
  let b := HomologicalComplex.cyclesMap (relPull f (ZMod p)) (n : ℤ) a
  have hb : rClass (space p n) (ZMod p) n b = -u := by
    unfold b
    rw [← RelativeLaws.rClass_pull,ha]
    exact fundamental_neg hr p n
  obtain ⟨s,hs,es⟩ := hc n n a a
  obtain ⟨t,ht,et⟩ := hc n n b b
  rw [ha] at es
  rw [hb,map_neg,map_neg (c n n),LinearMap.neg_apply,neg_neg] at et
  change hPull f (ZMod p) _ _ = _
  rw [← es,RelativeLaws.rClass_pull,es,← et]
  apply congrArg
  apply OddEvaluation.val_inj
  unfold b at ht
  rw [RelativeLaws.rVal_pull,hs,RelativeLaws.cup_pull,ht,RelativeLaws.rVal_pull]

lemma desusp_anti (hr : Represents ι) (y : Group p (n+1) (d+1))
    {x : Group p n d} (h : Suspended x (pullH (structureArrow p n) (ZMod p) (d+1) y)) :
    pullH (opposite p n) (ZMod p) d x = -x := by
  have hx := EMLetters.cells (ZMod p) n
  obtain ⟨e,he⟩ := EMNormalization.susp_exists hx (ZMod p) d
  apply e.injective
  rw [map_neg, EMNormalization.suspended_unique (he x) h,
    EMNormalization.suspended_unique (he _) (EMNormalization.suspended_pull h (opposite p n) hx)]
  exact structure_anti hr y

end Reflection

section Edge
variable {ι : Family.{0}} {j : ℕ}

lemma rest_fixed (hp : 2 < p) (hn : 0 < n) (hj : j ≤ n) (hr : Represents ι)
    {c : Cups p (space p n)} (hc : IsCup c) (A : Action p n) (m : Monomial p n (n+j))
    (hm : m ∉ Set.range (singleWord hp hj)) :
    let x := monomialValue c A (ι (ZMod p) n) m
    pullH (opposite p n) (ZMod p) (n+j) x = x := by
  obtain ⟨l,hne,ha,ho,hd⟩ := m
  match l with
  | [] => contradiction
  | [w] =>
    have hw : weight p w = j := by simpa [degree,total] using hd
    exact (hm ⟨⟨w,(ha w (by simp)).1,hw⟩,Subtype.ext rfl⟩).elim
  | u :: v :: l =>
    simp only [total,List.map_cons,List.sum_cons,degree] at hd
    have hu := zero_weight hp (w := u) (by omega)
    have hv := zero_weight hp (w := v) (by omega)
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons w l => simp only [List.map_cons,List.sum_cons,degree] at hd; omega
    have ej : j = n := by omega
    subst u v l j
    exact square_fixed hr hc

lemma anti_unique {I J G : Type} [AddCommGroup G] (ho : Odd p)
    (L : G →+ G) (v : I → G) (s : J → I) (tors : ∀ x : G, p • x = 0)
    (fix : ∀ i, i ∉ Set.range s → L (v i) = v i)
    (a b : I →₀ ZMod p) (hs : ∀ j, a (s j) = b (s j))
    (x y : G) (hx : a.sum (fun i r => r.val • v i) = x)
    (hy : b.sum (fun i r => r.val • v i) = y) (ax : L x = -x) (ay : L y = -y) : x = y := by
  classical
  have hd : L (x-y) = x-y := by
    rw [← hx,← hy,Finsupp.sum_of_support_subset a (Finset.subset_union_left (s₂ := b.support))
      _ (by simp),Finsupp.sum_of_support_subset b (Finset.subset_union_right (s₁ := a.support))
      _ (by simp),← Finset.sum_sub_distrib,map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ Set.range s
    · obtain ⟨j,rfl⟩ := hi
      rw [hs,sub_self,map_zero]
    · rw [map_sub,map_nsmul,map_nsmul,fix i hi]
  have hn : -(x-y) = x-y := by rw [map_sub,ax,ay] at hd; exact (by abel : -(x-y) = -x - -y).trans hd
  have ht : 2 • (x-y) = 0 := by rw [two_smul]; exact (congrArg (fun t => t + (x-y)) hn.symm).trans (neg_add_cancel _)
  obtain ⟨k,hk⟩ := ho
  have h := tors (x-y)
  rw [hk,add_smul,one_smul,Nat.mul_comm,mul_smul,ht,smul_zero,zero_add] at h
  exact sub_eq_zero.mp h

end Edge

section Comparison
open JointGeometry.Spectra.Specs SmashSpec
set_option backward.defeqAttrib.useBackward true
variable {ι : Family.{0}}

/-- Through the injectivity endpoint, the only possible extra monomial
on the fiber is the square of the fundamental class. It is fixed by
negation whereas desuspended classes are anti-invariant. -/
theorem stable_edge (hp : 2 < p) (ho : Odd p) (hr : Represents ι) (hP : Laws P)
    (hB : IsBeta B) (hn : 0 < n) {j : ℕ} (hj : j ≤ n)
    (hu : Free (powers P B n (by omega)) (ι (ZMod p) n)) :
    BasisAt (stableValue (d := j) (powers P B (n+1) (by omega)) (ι (ZMod p) (n+1))) := by
  classical
  have : NeZero p := ⟨by omega⟩
  have : Finite (StableWord p j) := finite_words hp j
  have : Finite (StableWord p j →₀ ZMod p) :=
    Finite.of_injective (fun f : StableWord p j →₀ ZMod p => (⇑f)) (by intro f g h; ext w; exact congrFun h w)
  let A := fun m => powers P B m (by omega : p ≠ 2)
  obtain ⟨c,hc,Hc⟩ := hu
  obtain ⟨ht,hbij⟩ := Hc (n+j)
  let v := monomialValue (d := n+j) c (A n) (ι (ZMod p) n)
  let t := stableValue (d := j) (A (n+1)) (ι (ZMod p) (n+1))
  let E := Equiv.ofBijective _ hbij
  let s : StableWord p j ↪ Monomial p n (n+j) := ⟨singleWord hp hj,singleWord_inj hp hj⟩
  obtain ⟨f,hf⟩ := representing_restriction (by omega : p ≠ 2) hr hP hB n
  obtain ⟨e,he⟩ := EMNormalization.susp_exists (EMLetters.cells (ZMod p) n) (ZMod p) (n+j)
  let a : n+1+j = n+j+1 := by omega
  let g := e.symm.toAddMonoidHom.comp (restriction a (structureArrow p n))
  have hσ := ((Counit.range (ZMod p) (Linearize.spectrum (ZMod p)) n hn).2.2.2
    (ZMod p) (n+1+j)).2 (by omega)
  have hg : Function.Injective g := e.symm.injective.comp (restrict_inj a _ hσ)
  let U := fun y => Finsupp.equivFunOnFinite.symm
    (fun w : StableWord p j => E.symm (g y) (s w))
  have hy (y : Group p (n+1) (n+1+j)) :
      pullH (opposite p n) (ZMod p) (n+j) (g y) = -g y := by
    have h : Suspended (g y) (restriction a (structureArrow p n) y) := by
      have h := he (e.symm (restriction a (structureArrow p n) y))
      rw [e.apply_symm_apply] at h
      exact h
    apply desusp_anti hr (regrade a y)
    unfold pullH
    rw [OddPower.pull_grade]
    exact h
  have hinj : Function.Injective U := by
    intro y z h
    apply hg
    refine anti_unique ho (pullH (opposite p n) (ZMod p) (n+j)).toAddMonoidHom v s ht
      (rest_fixed hp hn hj hr hc (A n)) (E.symm (g y)) (E.symm (g z))
      (fun w => congrFun (Finsupp.equivFunOnFinite.symm.injective h) w)
      _ _ (E.apply_symm_apply _) (E.apply_symm_apply _) (hy y) (hy z)
  refine ⟨fun y => hg (by rw [map_nsmul,ht,map_zero]),
    finite_transfer _ U ?_ hinj⟩
  intro r l hrl
  apply Finsupp.embDomain_injective s
  apply hbij.1
  apply e.injective
  let D := (-1 : ℤ)^j • restriction a f
  have aux (r : StableWord p j →₀ ZMod p) :
      e ((r.embDomain s).sum fun i z => z.val • v i) = D (r.sum fun i z => z.val • t i) := by
    have hv (i : StableWord p j) : e (v (s i)) = D (t i) := by
      unfold v
      rw [show s i = singleWord hp hj i from rfl,singleWord_value]
      exact hf j e he i
    rw [Finsupp.sum_embDomain]
    simp only [Finsupp.sum,map_sum,map_nsmul,hv]
  exact (aux r).trans ((congrArg D hrl).trans (aux l).symm)

theorem oddStep_through_twice (ι : Family.{0}) (hr : Represents ι)
    (p : ℕ) (hprime : Nat.Prime p) (ho : Odd p) (P : Powers.{0} p) (B : Beta.{0} p)
    (hP : Laws P) (hB : IsBeta B) (n : ℕ) (hn : 0 < n) :
    let A := fun m => powers P B m (by rintro rfl; obtain ⟨k,hk⟩ := ho; omega)
    Free (A n) (ι (ZMod p) n) →
    ∀ d : ℕ, n+1 ≤ d → d ≤ 2*n+1 →
    ∀ c : Cups p (space p (n+1)), IsCup c →
      BasisAt (monomialValue (d := d) c (A (n+1)) (ι (ZMod p) (n+1))) := by
  intro A hfree d hlo hhi c _
  have hp : 2 < p := by obtain ⟨k,hk⟩ := ho; have := hprime.two_le; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hlo
  apply (stable_iff hp (Or.inl (by omega : j < n+1)) c _ _).mp
  exact stable_edge hp ho hr hP hB hn (by omega) hfree

end Comparison

/-- At the next level all allowed monomials give unique expansions.
In high degrees, the bar bound counts both the powers that were top at
the previous level and their Bocksteins. Independence holds for the
given operations and cup product on the very same monomial index. -/
theorem oddStep : UniversalOddStepSpec.oddStep := by
  intro ι hr p prime ho P B hP hB n hn A hfree d hd c hc
  by_cases h : d ≤ 2*n+1
  · exact oddStep_through_twice ι hr p prime ho P B hP hB n hn hfree d (by omega) h c hc
  have hhigh := lt_of_not_ge h
  obtain ⟨ht, hfin, ⟨g⟩⟩ :=
    UniversalOddUpperBound.upperBound ι hr p prime ho P B hP hB n hn hfree d hhigh
  have hinj :=
    UniversalOddIndependence.independent ι hr p prime ho P B hP hB n hn hfree d hhigh c hc
  exact ⟨ht, finite_transfer _ g hinj g.injective⟩

end IndexGeometry.TOP05.UniversalOddStep
