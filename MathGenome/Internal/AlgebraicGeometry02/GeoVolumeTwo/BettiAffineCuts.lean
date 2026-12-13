import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiAffineCuts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiRational
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiThom
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiLength
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiPrincipalModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCartier
import Batteries.Tactic.OpenPrivate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open P202Specs P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification
open SchemeFoundations.ChowCycleSpecs
open Set Topology
namespace GeoVolumeTwo.Betti.AffineCuts
open Fundamental GeoVolumeTwo.Betti.Dual Rational Comparison.Spread
variable {X : Variety} {n : ℕ}
section Split
open P202Specs.RelativeCupProduct

lemma positive_origin {a} (ha : Thom.powers a) : Cartier.PositiveOrigin (a 1) := by
  obtain ⟨z,hz,he⟩ := ha.1 1
  intro w hw
  rw [Shuffles.rep_unique hw hz]
  exact he

lemma supported_degree {p q : ℕ} (e : p = q) (c : Cap.Operation)
    (D : Cap.Data) (h : Cap.Good D) {P : Pair.{0}} (f : Cap.co D ⟶ P)
    {a : HC P p} {b : HC P q} (he : HEq a b) (j : ℤ) (x : H D.rightPair j) :
    HEq (c D h p j (pull f p a) x) (c D h q j (pull f q b) x) := by
  subst q
  rw [eq_of_heq he]

/-- Split a tuple of complex equations into a prefix and one remaining
Cartier equation. The cap on the right is on the preceding zero set. -/
lemma split_tuple {a} (ha : Thom.powers a)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (D : Cap.Data) (G : Set D.space) (hg : IsClosed G)
    (h : Cap.Good D) (k : Cap.Good (Cap.onF D G)) (l : Cap.Good (Cap.both D G))
    (f : Cap.co (Cap.both D G) ⟶ Thom.origin (n+1))
    (g : Cap.co D ⟶ Thom.origin n) (t : Cap.co (Cap.other D G) ⟶ Thom.origin 1)
    (eq : ∀ x, (Thom.splitLast n).map (f.map x) = (g.map x,t.map x))
    (j : ℤ) (x : H D.rightPair j) :
    HEq (c (Cap.both D G) l (2*(n+1)) j (pull f _ (a (n+1))) x)
      (Betti.push (Cap.flatten D G) (j-↑(2*n : ℕ)-2)
        (c (Cap.onF D G) k 2 (j-↑(2*n : ℕ))
          (pull (Cap.toOther D G ≫ t) 2 (a 1))
          (c D h (2*n) j (pull g _ (a n)) x))) := by
  obtain ⟨C⟩ := relativeProductsThm.{0}
  obtain ⟨e,he⟩ := ha.2 C n
  obtain ⟨d,hd⟩ := Cap.iterate_of_formula hc C D G hg h k l
  let F : (Cap.complements D G).Map (box (Thom.origin n) (Thom.origin 1)) :=
    ⟨(f ≫ Thom.splitLast n).map,fun z hz => by
      change ((Thom.splitLast n).map (f.map z)).1 ≠ (0 : E n)
      rw [eq]; exact g.mapsTo hz, fun z hz => by
      change ((Thom.splitLast n).map (f.map z)).2 ≠ (0 : E 1)
      rw [eq]; exact t.mapsTo hz⟩
  have e₁ : F.leftMap ≫ first _ _ = g := by
    apply PairMap.ext
    apply TopCat.hom_ext
    exact ContinuousMap.ext fun z => congrArg Prod.fst (eq z)
  have e₂ : F.rightMap ≫ second _ _ = t := by
    apply PairMap.ext
    apply TopCat.hom_ext
    exact ContinuousMap.ext fun z => congrArg Prod.snd (eq z)
  have e₃ : f ≫ Thom.splitLast n = Cap.toBoth D G ≫ F.unionMap := by
    apply PairMap.ext; rfl
  refine (supported_degree (by omega) c _ l f he j x).trans ?_
  rw [Cap.pull_comp,e₃,← Cap.pull_comp,C.natural d e F,
    Cap.pull_comp F.leftMap,Cap.pull_comp F.rightMap,e₁,e₂,← Cap.pull_comp (Cap.toOther D G)]
  exact hd d (2*n) 2 j _ _ x

end Split

def vector {P : Pair.{0}} (f : P ⟶ Thom.origin n) (x : P.space) : E n := f.map x
section Compactification
open PrincipalModels
open scoped OnePoint
/-- Extend all the local equations across infinity at once by multiplying
each coordinate by a strictly positive function on the affine part. -/
lemma decay_tuple [IsAffine X.left] (hx : good X)
    (t : Points X → E n) (ht : Continuous t) :
    ∃ (w : Fin n → Points X → ℝ) (v : OnePoint (Points X) → E n),
      (∀ i, Continuous (w i)) ∧ (∀ i x, 0 < w i x) ∧ Continuous v ∧
      v ∞ = 0 ∧ ∀ x i, v (OnePoint.some x) i = w i x • t x i := by
  choose w hw hp hv using fun i : Fin n => PrincipalModels.decay hx
    (fun x _ => t x i) (continuous_pi fun _ => (continuous_apply i).comp ht)
  let v := fun x : OnePoint (Points X) => x.elim (0 : E n) (fun y i => w i y • t y i)
  refine ⟨w,v,hw,hp,continuous_pi fun i => ?_,rfl,fun _ _ => rfl⟩
  convert (continuous_apply (0 : Fin 1)).comp (hv i) using 1
  funext x
  induction x using OnePoint.rec <;> rfl

lemma scale_tuple {P : Pair.{0}} (f g : P ⟶ Thom.origin n)
    (w : Fin n → P.space → ℝ) (hw : ∀ i, Continuous (w i)) (hp : ∀ i x, 0 < w i x)
    (e : ∀ x i, vector g x i = w i x • vector f x i)
    (a : HC (Thom.origin n) (2*n)) :
    pull f (2*n) a = pull g (2*n) a := by
  let m (z : unitInterval × P.space) (i : Fin n) :=
    (1 - (z.1 : ℝ)) + (z.1 : ℝ) * w i z.2
  have hm (z : unitInterval × P.space) (i : Fin n) : 0 < m z i := by
    unfold m
    rcases z.1.property.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.1.property.2) (mul_pos h (hp i _))
  let k (z : unitInterval × P.space) : E n := fun i => m z i • vector f z.2 i
  have hk : Continuous k := by
    have hf : Continuous (vector f) := f.map.hom.continuous
    apply continuous_pi
    intro i
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul ((hw i).comp continuous_snd))).smul
        (((continuous_apply i).comp hf).comp continuous_snd)
  have H : PrismHomotopy.PairHomotopy f g := by
    refine ⟨⟨⟨k,hk⟩,?_,?_⟩,?_⟩
    · intro x
      change k (0,x) = vector f x
      funext i; simp [k,m]
    · intro x
      change k (1,x) = vector g x
      funext i; rw [e]; simp [k,m]
    · intro t x
      change k (t,x.val) ≠ 0
      intro h
      apply (show vector f x.val ≠ 0 from f.mapsTo x.property)
      funext i
      exact (smul_eq_zero.mp (show m (t,x.val) i • vector f x.val i = 0 from congrFun h i)).resolve_left
        (hm _ _).ne'
  apply (Duality.evaluate P (2*n)).injective
  apply LinearMap.ext
  intro z
  change Thom.ev _ _ _ z = Thom.ev _ _ _ z
  rw [Thom.natural_eval,Thom.natural_eval,Cap.push_homotopy H]

end Compactification

section TupleExtension
open PrincipalModels
open scoped OnePoint

lemma extend_tuple [IsAffine X.left] (hx : good X)
    (S : Set X.left) (τ : Points X → E n) (ht : Continuous τ)
    (hs : ∀ x, underlying x ∈ S ↔ τ x = 0) :
    ∃ (f : Cap.co (data X S) ⟶ Thom.origin n)
      (k : interiorPair X S ⟶ Cap.co (data X S))
      (g : interiorPair X S ⟶ Thom.origin n),
      (∀ x, k.map x = OnePoint.some x) ∧ (∀ x, vector g x = τ x) ∧
      (∀ (a : HC (Thom.origin n) (2*n)), pull k _ (pull f _ a) = pull g _ a) ∧
      (∀ x i, vector f (OnePoint.some x) i = 0 ↔ τ x i = 0) ∧ vector f ∞ = 0 ∧
      ∃ w : Fin n → Points X → ℝ, (∀ i, Continuous (w i)) ∧ (∀ i x, 0 < w i x) ∧
        ∀ x i, vector f (OnePoint.some x) i = w i x • τ x i := by
  obtain ⟨w,v,hw,hp,hv,h0,he⟩ := decay_tuple hx τ ht
  have nz (x : Points X) (h : OnePoint.some x ∉ (data X S).left) : τ x ≠ 0 :=
    fun e => h ((mem_data S x).mpr ((hs x).mpr e))
  have same (x : Points X) (i : Fin n) : v (OnePoint.some x) i = 0 ↔ τ x i = 0 := by
    rw [he,smul_eq_zero,or_iff_right (hp i x).ne']
  let f : Cap.co (data X S) ⟶ Thom.origin n := ⟨TopCat.ofHom ⟨v,hv⟩,by
    intro x
    change OnePoint (Points X) at x
    induction x using OnePoint.rec with
    | infty => exact fun h => (h (Or.inl rfl)).elim
    | coe x =>
      intro h e
      apply nz x h
      exact funext fun i => (same x i).mp (congrFun e i)⟩
  let k : interiorPair X S ⟶ Cap.co (data X S) :=
    ⟨TopCat.ofHom ⟨OnePoint.some,OnePoint.continuous_coe⟩,fun _ h => h⟩
  let g : interiorPair X S ⟶ Thom.origin n := ⟨TopCat.ofHom ⟨τ,ht⟩,nz⟩
  refine ⟨f,k,g,fun _ => rfl,fun _ => rfl,?_,same,h0,w,hw,hp,he⟩
  intro a
  rw [Cap.pull_comp]
  exact (scale_tuple g (k ≫ f) w hw hp he a).symm
end TupleExtension

/-- The restriction of a positively rescaled equation to the interior gives
the same supported cohomology class as the regular function. -/
lemma scaled_equations {X : Variety} {D : Cap.Data} {M : Model X D.rightPair}
    {d : ℕ} {I : Type} (B : Cartier.Components X D M d I)
    (s : Γ(X.left,⊤)) (m : I → ℕ)
    (hn : ∀ z : X.left, X.left.presheaf.germ ⊤ z trivial s ∈ nonZeroDivisors (X.left.presheaf.stalk z))
    (hs : ∀ z : X.left, ¬ IsUnit (X.left.presheaf.germ ⊤ z trivial s) ↔ ∃ i, z ∈ closure {B.η i})
    (hl : ∀ i, m i = (Module.length (X.left.presheaf.stalk (B.η i))
      ((X.left.presheaf.stalk (B.η i)) ⧸ Ideal.span {X.left.presheaf.germ ⊤ (B.η i) trivial s})).toNat)
    (f : Cap.co D ⟶ Thom.origin 1) (w : Points X → ℝ) (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (he : ∀ x, f.map (M.incl x) 0 = w x • value (X := X) s x)
    (a : HC (Thom.origin 1) 2) : Cartier.LocalEquations B m a (pull f 2 a) := by
  intro x
  have eid (z : Points X) : Analytification.push (𝟙 X) z = z :=
    Category.comp_id (z : origin ⟶ X)
  let Q := Cartier.chartPair (D := D) M (𝟙 X)
  let k : Q ⟶ Cap.co D :=
    ⟨TopCat.ofHom ⟨M.incl,M.embedding.continuous⟩,fun z h e => h (by rw [eid]; exact e)⟩
  let v (z : Points X) : E 1 := fun _ => value (X := X) s z
  have cv : Continuous v := continuous_pi fun _ => ComplexPoints.continuous_value X s
  let t : Q ⟶ Thom.origin 1 := ⟨TopCat.ofHom ⟨v,cv⟩,by
    intro z h e
    apply h
    rw [eid,B.support,← hs,← X.left.mem_basicOpen,ComplexPoints.mem_basic]
    exact fun hne => hne (congrFun e 0)⟩
  refine ⟨X,𝟙 X,inferInstance,s,k,t,⟨x,rfl⟩,hn,hs,?_,?_,?_⟩
  · intro z
    rw [eid]
    exact ⟨rfl,rfl⟩
  · rw [Cap.pull_comp]
    refine (scale_tuple t (k ≫ f) (fun _ => w) (fun _ => hw) (fun _ => hp) ?_ a).symm
    intro z i
    rw [Subsingleton.elim i 0]
    exact he z
  · intro i z hz
    change z = B.η i at hz
    subst z
    exact hl i


section LastCut
/-- A single branch of a weighted prefix cycle. Pulling the last
equation to the branch commutes with capping and pushing back. -/
lemma cut_branch {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    {D F : Cap.Data} (h : Cap.Good D) (k : Cap.Good F) (g : Cap.Map F D)
    (d : ℕ) (hx : IntegralDim X (d+1)) (N : Model X F.rightPair)
    {I : Type} [Fintype I] (B : Cartier.Components X F N d I)
    (m : I → ℕ) {a} (ha : Thom.powers a) (t : Cap.co D ⟶ Thom.origin 1)
    (eq : Cartier.LocalEquations B m (a 1) (pull (g.back ≫ t) 2 (a 1)))
    (z : H F.rightPair (2*(d+1) : ℕ)) (hz : Positive N (d+1) z)
    (w : ∀ i, H (B.C i).pair (2*d : ℕ)) (hw : ∀ i, Positive (B.C i).model d (w i)) :
    HEq (c D h 2 (2*(d+1) : ℕ) (pull t 2 (a 1)) (Betti.push g.f _ z))
      (∑ i, (m i : ℚ) • Betti.push ((B.C i).inclusion ≫ g.onSupport) (2*d : ℕ) (w i)) := by
  have he := Cartier.divisorThm L c hc X d hx F k N I B m _ _ (positive_origin ha) eq z hz w hw
  rw [← Cap.natural_of_formula hc F D k h g,Cap.pull_comp]
  refine (push_heq g.onSupport (by omega) he).trans ?_
  rw [map_sum]
  apply heq_of_eq
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,Cap.push_comp]

end LastCut
lemma quotient_length {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (J : Ideal A) (hk : RingHom.ker f ≤ J) :
    Module.length A (A ⧸ J) = Module.length B (B ⧸ J.map f) := by
  rw [Module.length_quotient,Module.length_quotient,← Ideal.coheight_comap_of_surjective f hf,
    Ideal.comap_map_of_surjective f hf, sup_eq_left.mpr (show Ideal.comap f ⊥ ≤ J from hk)]

open private pointDim_closedImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open SchemeFoundations.ChowCycleGroups (reducedClosureDimension reducedClosureIntegral)
section Restrict
variable {P Y : Scheme.{0}} {W : P.Opens} {y : P}
    (j : Y ⟶ reducedClosure y) [IsOpenImmersion j]
    (h : ⊤ ≤ j ⁻¹ᵁ (reducedClosureι y ⁻¹ᵁ W))

def restrictSection (s : Γ(P,W)) : Γ(Y,⊤) :=
  j.appLE _ ⊤ h ((reducedClosureι y).app W s)

omit [IsOpenImmersion j] in
lemma restrict_germ (s : Γ(P,W)) (z : Y) :
    j.stalkMap z ((reducedClosure y).presheaf.germ _ (j z) (h (show z ∈ (⊤ : Y.Opens) from trivial))
      ((reducedClosureι y).app W s)) =
      Y.presheaf.germ ⊤ z trivial (restrictSection j h s) := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  unfold restrictSection Scheme.Hom.appLE
  rw [CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]

lemma restrict_length (s : Γ(P,W)) (z : Y) (a : ℕ)
    (hl : BranchLength s y (reducedClosureι y (j z)) a) :
    let B := Y.presheaf.stalk z
    Module.length B (B ⧸ Ideal.span {Y.presheaf.germ ⊤ z trivial (restrictSection j h s)}) =
      (a : ℕ∞) := by
  obtain ⟨u,hu,hw,he⟩ := hl
  have eq := (reducedClosureι y).isEmbedding.injective hu
  subst u
  have hb := ConcreteCategory.bijective_of_isIso (j.stalkMap z)
  have hk : RingHom.ker (j.stalkMap z).hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hb.injective
  dsimp only at he
  rw [quotient_length (j.stalkMap z).hom hb.surjective _ (hk.symm ▸ bot_le),
    Ideal.map_span,image_singleton] at he
  rw [← restrict_germ]
  exact he

variable {k : Type} [Field k] (π : P ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π]

include π in
lemma branch_codim (z : Y) {d : ℕ} (hy : pointDim y = ↑(d+1))
    (hz : pointDim (reducedClosureι y (j z)) = ↑d) :
    Order.coheight z = 1 := by
  have := reducedClosureIntegral y
  obtain ⟨a,b,ha,hb,he⟩ := BettiLength.dimAt (reducedClosureι y ≫ π) (j z) (d+1)
    ((reducedClosureDimension y).trans hy)
  have hd : b = d := by
    exact_mod_cast hb.symm.trans ((pointDim_closedImmersion (reducedClosureι y) (j z)).symm.trans hz)
  have h1 : a = 1 := by omega
  rw [ringKrullDim_stalk_eq_coheight,coheight_eq_of_isOpenImmersion j,h1] at ha
  exact_mod_cast ha

omit [IsOpenImmersion j] in
lemma restrict_unit (s : Γ(P,W)) (z : Y) :
    IsUnit (Y.presheaf.germ ⊤ z trivial (restrictSection j h s)) ↔
      reducedClosureι y (j z) ∈ P.basicOpen s := by
  rw [← restrict_germ,← Scheme.Hom.germ_stalkMap_apply,
    P.mem_basicOpen s _ (h (show z ∈ (⊤ : Y.Opens) from trivial)),
    isUnit_map_iff,isUnit_map_iff]

omit [IsOpenImmersion j] in
lemma restrict_regular [AlgebraicGeometry.IsIntegral Y] (s : Γ(P,W))
    (hy : y ∈ P.basicOpen s) (hm : ∃ z, reducedClosureι y (j z) = y) (z : Y) :
    Y.presheaf.germ ⊤ z trivial (restrictSection j h s) ∈
      nonZeroDivisors (Y.presheaf.stalk z) := by
  obtain ⟨u,hu⟩ := hm
  have he := (restrict_unit j h s u).mpr (hu.symm ▸ hy)
  apply mem_nonZeroDivisors_of_ne_zero
  rw [map_ne_zero_iff _ (germ_injective_of_isIntegral Y (U := ⊤) z trivial)]
  intro e
  rw [e,map_zero] at he
  exact not_isUnit_zero he

include π in
/-- The scheme-theoretic data for the first application of the Cartier formula
on the open part of a reduced branch, together with the remaining cuts. -/
lemma first_cut [AlgebraicGeometry.IsIntegral Y] {D : P.Opens} {x : P}
    (hx : x ∈ D) (hr : Set.range (j ≫ reducedClosureι y) =
      closure ({y} : Set P) ∩ (D : Set P))
    {s : Γ(P,W)} {l : List Γ(P,W)} {d : ℕ} {m : ℤ}
    (hc : GeometricCuts x d D (s :: l) y m) :
    let t := restrictSection j h s
    (∀ z : Y, Y.presheaf.germ ⊤ z trivial t ∈ nonZeroDivisors (Y.presheaf.stalk z)) ∧
    ∃ (I : Type) (_ : Fintype I) (η : I → Y) (a : I → ℕ) (c : I → ℤ),
      Function.Injective η ∧ (∀ i, Order.coheight (η i) = 1) ∧
      (∀ z : Y, ¬ IsUnit (Y.presheaf.germ ⊤ z trivial t) ↔ ∃ i, z ∈ closure {η i}) ∧
      (∀ i, a i = (Module.length (Y.presheaf.stalk (η i))
        ((Y.presheaf.stalk (η i)) ⧸ Ideal.span {Y.presheaf.germ ⊤ (η i) trivial t})).toNat) ∧
      (∀ i, GeometricCuts x d D l (reducedClosureι y (j (η i))) (c i)) ∧
      m = ∑ i, (a i : ℤ) * c i := by
  classical
  intro t
  rw [GeometricCuts] at hc
  obtain ⟨hy,hd,hs,I,inst,u,a,c,hu,hcover,he,hcut,hm⟩ := hc
  let b := j ≫ reducedClosureι y
  have hyb : y ∈ range b := by
    unfold b; rw [hr]
    exact ⟨subset_closure (mem_singleton y),hy.mem_open D.isOpen hx⟩
  refine ⟨restrict_regular j h s hs hyb,?_⟩
  have hmem (i : I) : u i ∈ range b := by
    unfold b
    rw [hr]
    exact ⟨(he i).1.mem_closure,(he i).2.1.mem_open D.isOpen hx⟩
  choose η hη using hmem
  refine ⟨I,inst,η,a,c,?_,?_,?_,?_,?_,hm⟩
  · intro i r e
    exact hu ((hη i).symm.trans ((congrArg b e).trans (hη r)))
  · intro i
    apply branch_codim j π _ (d := d+l.length) (by rwa [Nat.add_assoc])
    change pointDim (b (η i)) = _
    rw [hη]
    exact (he i).2.2.1
  · intro z
    have hz : b z ∈ closure ({y} : Set P) ∩ (D : Set P) := by
      rw [← hr]; exact ⟨z,rfl⟩
    have hv := hcover (b z) hz.2
    rw [and_iff_right hz.1] at hv
    rw [restrict_unit]
    refine hv.trans ?_
    apply exists_congr
    intro i
    rw [← hη,specializes_iff_mem_closure.symm,specializes_iff_mem_closure.symm]
    exact b.isEmbedding.isInducing.specializes_iff
  · intro i
    have e : BranchLength s y (b (η i)) (a i) := (hη i).symm ▸ (he i).2.2.2
    rw [restrict_length j h _ _ _ e,ENat.toNat_natCast]
  · intro i
    change GeometricCuts _ _ _ _ (b (η i)) _
    rw [hη]
    exact hcut i

end Restrict
section Unit
open P202Specs.RelativeCupProduct P202Specs.CohomologyPairs P202Specs.SingularChains
open P202Specs.CupProduct P202.CupProduct
open HomologicalComplex

lemma forget_zero {a} (ha : Thom.powers a) :
    forget ℚ (Thom.origin 0) 0 (a 0) = hOne ℚ (Thom.origin 0).space := by
  let T := Thom.origin 0
  obtain ⟨x,hx,he⟩ := ha.1 0
  obtain ⟨b,hb⟩ := P202.RelativeCupProduct.relativeClassMap_surjective ℚ T 0 (a 0)
  change Thom.ev T 0 (a 0) x = 1 at he
  rw [← hb] at he ⊢
  have hv := Shuffles.evaluate_rep T 0 b hx
  have hv' : relativeCocycleValue ℚ T 0 b (Finsupp.single (positiveSimplex 0 0) 1) = 1 :=
    hv.symm.trans he
  refine (congrArg (fun k => k b) (homologyπ_naturality (relativeToAbsolute ℚ ℚ T) (0 : ℤ))).trans ?_
  change (ordinaryCochains ℚ ℚ T.space).homologyπ 0
    (cyclesMap (relativeToAbsolute ℚ ℚ T) 0 b) = classMap ℚ T.space 0 (unitCycle ℚ T.space)
  apply congrArg (classMap ℚ T.space 0)
  apply cocycleValue_injective ℚ T.space 0
  have hval : cocycleValue ℚ T.space 0 (cyclesMap (relativeToAbsolute ℚ ℚ T) 0 b) =
      relativeCocycleValue ℚ T 0 b :=
    congrArg (ordinaryCochainsEquiv ℚ ℚ T.space 0)
      (congrArg (fun k => k b) (cyclesMap_i (relativeToAbsolute ℚ ℚ T) (0 : ℤ)))
  rw [hval,cocycleValue_unitCycle]
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ T.space 0)).ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne]
  have e : σ = positiveSimplex 0 0 := by
    apply (simplexEquiv T.space 0).injective
    apply ContinuousMap.ext
    intro t
    exact Subsingleton.elim (α := E 0) _ _
  rw [e,hv']
  simp [oneCochain,P202.SingularChains.augmentationLinear_single]
end Unit

abbrev deg (d : ℕ) : ℤ := ↑(2*d : ℕ)

lemma push_id (P : Pair.{0}) (j : ℤ) (x : H P j) :
    Betti.push (𝟙 P) j x = x := by
  unfold Betti.push
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma positive_push {P Q : Pair.{0}} (M : Model X P) (N : Model X Q) (d : ℕ)
    (hx : IntegralDim X d) (f : P ⟶ Q) (hf : ∀ x, f.map (M.incl x) = N.incl x)
    {z : H P (deg d)} {w : H Q (deg d)} (hz : Positive M d z) (hw : Positive N d w) :
    Betti.push f (deg d) z = w := by
  obtain ⟨n,_,hn⟩ := ProperPush.equalThm X X (𝟙 X) d hx hx
    (inferInstanceAs (IsProper (𝟙 X.left))) (fun x => ⟨x,rfl⟩)
  have hi (x : Points X) : Analytification.push (𝟙 X) x = x :=
    Category.comp_id (x : origin ⟶ X)
  have e := hn Q Q N N (𝟙 Q) (fun x => by rw [hi]; rfl) w w hw hw
  rw [push_id] at e
  exact (hn P Q M N f (fun x => by rw [hi]; exact hf x) z w hz hw).trans e.symm

lemma shift_eq {P : Pair.{0}} {i j : ℤ} (h : i = j) {x : H P i} {y : H P j}
    (he : HEq x y) : shift P h x = y := by
  subst j
  exact eq_of_heq he

lemma combine {P Q : Pair.{0}} {j k r : ℤ} (e : j = k)
    (A : H P k →ₗ[ℚ] H Q r) (w : H Q r) {I : Type} [Fintype I]
    (a : I → ℕ) (c : I → ℤ) (v : I → H P k)
    (x : H P j) (hx : HEq x (∑ i, (a i : ℚ) • v i))
    (hv : ∀ i, A (v i) = (c i : ℚ) • w) :
    A (shift P e x) = ((∑ i, (a i : ℤ) * c i : ℤ) : ℚ) • w := by
  rw [shift_eq e hx,map_sum,Int.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,hv,smul_smul,Int.cast_mul,Int.cast_natCast]

section ZeroCap
open P202Specs.RelativeCupProduct P202.CupProduct
open scoped TensorProduct
lemma zero_cap {a} (ha : Thom.powers a) {L : Mixed.{0}} {c : Cap.Operation}
    (hc : Cap.formula L c) (D : Cap.Data) (h : Cap.Good D)
    (f : Cap.co D ⟶ Thom.origin 0) (j : ℕ) (z : H D.rightPair j) :
    HEq (Betti.push (Cap.includeSupport D) (↑j-↑(2*0 : ℕ))
      (c D h (2*0) j (pull f _ (a 0)) z)) z := by
  have he : forget ℚ (Cap.co D) 0 (pull f 0 (a 0)) = hOne ℚ D.space := by
    refine (CategoryTheory.congr_fun
      (P202.AlexanderDuality.relativeToAbsolute_naturality ℚ _ _ f 0) (a 0)).trans ?_
    change ((CohomologyPairs.ordinaryCohomologyFunctor ℚ ℚ 0).map f.map.op).hom (forget ℚ (Thom.origin 0) 0 (a 0)) = _
    rw [forget_zero ha]
    exact unitClass_pullback ℚ _
  rw [Cap.forget_of_formula hc capOp]
  change HEq (capOp.absolute D.rightPair 0 j (forget ℚ (Cap.co D) 0 (pull f 0 (a 0)) ⊗ₜ[ℚ] z)) z
  rw [he]
  refine HEq.trans ?_ (heq_of_eq (cap_one D.rightPair j z))
  exact (shift_heq _ _ _).symm
end ZeroCap

open PrincipalModels
open scoped OnePoint

section Prefix
open ComplexPoints BettiTriangulation
lemma good_next [IsAffine X.left] (hx : good X) (S T : Set X.left)
    (hs : IsClosed S) (ht : IsClosed T) :
    Cap.Good (Cap.onF (data X S) (data X T).left) := by
  let D := data X S
  let G := (data X T).left
  have h := good_data hx hs
  have g := good_data hx ht
  have := h.1
  have := h.2.1
  have : CompactSpace D.left := isCompact_iff_compactSpace.mp h.2.2.1.isCompact
  have hl : IsClosed (Cap.onF D G).left := g.2.2.1.preimage continuous_subtype_val
  have hr : IsClosed (Cap.onF D G).right := h.2.2.2.1.preimage continuous_subtype_val
  have : T2Space (Cap.onF D G).space := inferInstanceAs (T2Space D.left)
  have : CompactSpace (Cap.onF D G).space := inferInstanceAs (CompactSpace D.left)
  refine ⟨inferInstance,inferInstance,hl,hr,?_⟩
  obtain ⟨n,i,hi⟩ := affine_model X hx
  let f := oneEmbed ∘ OnePoint.map (coordMap i)
  have hm : IsEmbedding (OnePoint.map (coordMap i)) := by
    apply ((Supports.functorialThm.1 _ (coord_closed i).isProperMap).isClosedEmbedding _).isEmbedding
    intro x y
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · exact fun _ => rfl
    · exact fun h => (OnePoint.coe_ne_infty _ h.symm).elim
    · exact fun h => (OnePoint.coe_ne_infty _ h).elim
    · exact fun h => congrArg OnePoint.some ((coord_closed i).injective (OnePoint.coe_injective h))
  have hf : IsEmbedding f := oneEmbed_embedding.comp hm
  refine compatible_sign (Cap.onF D G) hl hr (f ∘ Subtype.val)
    (hf.comp IsEmbedding.subtypeVal) ?_ ?_ ?_
  · rw [range_comp,Subtype.range_coe]
    exact sign_subset i S hs
  · rw [image_comp]
    change SignSet (f '' (Subtype.val '' (Subtype.val ⁻¹' G : Set D.left)))
    rw [image_preimage_eq_inter_range,Subtype.range_coe,image_inter hf.injective]
    exact (sign_subset i T ht).inter (sign_subset i S hs)
  · rw [image_comp]
    change SignSet (f '' (Subtype.val '' (Subtype.val ⁻¹' D.right : Set D.left)))
    rw [image_preimage_eq_inter_range,Subtype.range_coe,image_inter hf.injective]
    refine SignSet.inter ?_ (sign_subset i S hs)
    change SignSet (f '' ({∞} : Set (OnePoint (Points X))))
    rw [image_singleton]
    exact sign_zero
end Prefix

abbrev BasePair (X : Variety) := Supports.based (Points X)

def Tracks {Z : Variety} {S : Set X.left} (j : Z ⟶ X)
    (f : BasePair Z ⟶ Cap.out (data X S)) : Prop :=
  ∀ z : Points Z, (f.map (OnePoint.some z)).val = OnePoint.some (Analytification.push j z)

lemma support_inclusion {Z : Variety} (j : Z ⟶ X) [IsClosedImmersion j.left]
    {S : Set X.left} (hs : range j.left ⊆ S) :
    ∃ f : BasePair Z ⟶ Cap.out (data X S), Tracks j f := by
  let b := Supports.induced (Analytification.push j)
    (Supports.functorialThm.1 _ (ComplexPoints.closed_embedding j).isProperMap)
  have hi (x : OnePoint (Points Z)) : b.map x ∈ (data X S).left := by
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z => exact (mem_data S (Analytification.push j z)).mpr (hs ⟨underlying z,rfl⟩)
  exact ⟨⟨TopCat.ofHom ⟨fun x => ⟨b.map x,hi x⟩,b.map.hom.continuous.subtype_mk _⟩,
    fun _ h => b.mapsTo h⟩,fun _ => rfl⟩

lemma base_positive [IsAffine X.left] {d : ℕ} (hx : IntegralDim X d) :
    ∃ (M : Model X (BasePair X)) (v : H (BasePair X) (deg d)),
      (∀ x, M.incl x = OnePoint.some x) ∧ Positive M d v := by
  let M := ambientModel (good_data hx.1 isClosed_univ)
  obtain ⟨v,hv⟩ := (integralThm X _ M d hx).exists
  exact ⟨M,v,fun _ => rfl,hv⟩
section Geometry
open Scheme.IdealSheafData
variable {A : Variety} {D W : A.left.Opens} {u v : A.left}

lemma part_range (A : Variety) (D : A.left.Opens) (u : A.left) :
    range (into A D u).left = closure {u} ∩ (D : Set A.left) := by
  have hr : range (reducedClosureι u) = closure ({u} : Set A.left) := by
    rw [range_subschemeι, reducedClosureIdeal, coe_support_vanishingIdeal]
    rfl
  rw [← hr]
  ext z
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨⟨b.val,rfl⟩,b.property⟩
  · rintro ⟨⟨b,rfl⟩,hb⟩
    exact ⟨⟨b,hb⟩,rfl⟩

lemma affine_part (h : IsAffineOpen D) (u : A.left) : IsAffine (part A D u).left := by
  have : IsAffine D.toScheme := h
  exact isAffine_of_isAffineHom (reducedClosureι u ∣_ D)

lemma into_factor (D : A.left.Opens) (e : u ⤳ v) [AlgebraicGeometry.IsReduced (part A D v).left] :
    ∃ j : part A D v ⟶ part A D u, IsClosedImmersion j.left ∧ j ≫ into A D u = into A D v := by
  have : AlgebraicGeometry.IsReduced (reducedClosureι v ⁻¹ᵁ D).toScheme := inferInstanceAs (AlgebraicGeometry.IsReduced (part A D v).left)
  let i := reducedClosureι u ∣_ D
  let k := reducedClosureι v ∣_ D
  have hk : i.ker ≤ k.ker := by
    rw [← map_bot k,le_map_iff_comap_le,le_bot_iff,← support_eq_top_iff,support_comap]
    apply top_unique
    intro z _
    apply i.range_subset_ker_support
    have hz : (into A D v).left z ∈ closure {v} ∩ (D : Set A.left) := by
      rw [← part_range]; exact mem_range_self _
    obtain ⟨w,hw⟩ := (show (into A D v).left z ∈ range (into A D u).left by
      rw [part_range]; exact ⟨e.closure_subset hz.1,hz.2⟩)
    refine ⟨w,D.ι.isEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply]
    unfold i k
    rw [morphismRestrict_ι,morphismRestrict_ι]
    exact hw
  let g := IsClosedImmersion.lift i k hk
  have hg : g ≫ i = k := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (g ≫ i) := by rw [hg]; unfold k; infer_instance
  have he : g ≫ (into A D u).left = (into A D v).left := by
    change g ≫ (reducedClosureι u ⁻¹ᵁ D).ι ≫ reducedClosureι u =
      (reducedClosureι v ⁻¹ᵁ D).ι ≫ reducedClosureι v
    rw [← morphismRestrict_ι,← morphismRestrict_ι,← Category.assoc,hg]
  exact ⟨Over.homMk g (by rw [← Over.w (into A D u),← Category.assoc,he,Over.w]),
    IsClosedImmersion.of_comp g i,Over.OverMorphism.ext he⟩

instance into_pre (A : Variety) (D : A.left.Opens) (u : A.left) : IsPreimmersion (into A D u).left := by
  change IsPreimmersion ((reducedClosureι u ⁻¹ᵁ D).ι ≫ reducedClosureι u)
  infer_instance

lemma factor_range (j : part A D v ⟶ part A D u) (hj : j ≫ into A D u = into A D v)
    (z : (part A D u).left) :
    z ∈ range j.left ↔ (into A D u).left z ∈ closure {v} := by
  have e : j.left ≫ (into A D u).left = (into A D v).left := congrArg Over.Hom.left hj
  have hz : (into A D u).left z ∈ closure {u} ∩ (D : Set A.left) := by
    rw [← part_range]; exact mem_range_self _
  refine Iff.trans ?_ (and_iff_left hz.2)
  rw [← mem_inter_iff,← part_range,← e]
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨t,rfl⟩
  · rintro ⟨t,ht⟩; exact ⟨t,(into A D u).left.isEmbedding.injective ht⟩

lemma section_comp (h : D ≤ W) (j : part A D v ⟶ part A D u)
    (hj : j ≫ into A D u = into A D v) (s : Γ(A.left,W)) :
    j.left.appTop (sectionOn (P := A) h u s) = sectionOn (P := A) h v s := by
  have e : j.left ≫ (into A D u).left = (into A D v).left := congrArg Over.Hom.left hj
  unfold sectionOn
  have eq := Scheme.Hom.appLE_comp_appLE j.left (into A D u).left W ⊤ ⊤
    (fun z _ => h z.property) le_rfl
  simp only [e] at eq
  rw [← eq,CommRingCat.comp_apply]
  exact CategoryTheory.congr_fun (Scheme.Hom.appLE_eq_app j.left (U := ⊤)).symm _
end Geometry

section Family
variable {A : Variety} {D W : A.left.Opens} {y : A.left}

def zeros (A : Variety) (D : A.left.Opens) (y : A.left) {W : A.left.Opens}
    (l : List Γ(A.left,W)) : Set (part A D y).left :=
  {z | ∀ s ∈ l, (into A D y).left z ∉ A.left.basicOpen s}

lemma zeros_closed (A : Variety) (D : A.left.Opens) (y : A.left) {W : A.left.Opens}
    (l : List Γ(A.left,W)) : IsClosed (zeros A D y l) := by
  unfold zeros
  simp only [ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    ((A.left.basicOpen s).isOpen.preimage (into A D y).left.continuous).isClosed_compl

abbrev stage (A : Variety) (D : A.left.Opens) (y : A.left) {W : A.left.Opens}
    (l : List Γ(A.left,W)) := data (part A D y) (zeros A D y l)

structure Scaled (A : Variety) {D W : A.left.Opens} (h : D ≤ W) (y : A.left) where
  w : Γ(A.left,W) → Points (part A D y) → ℝ
  cont : ∀ s, Continuous (w s)
  pos : ∀ s z, 0 < w s z
  v : Γ(A.left,W) → OnePoint (Points (part A D y)) → ℂ
  cv : ∀ s, Continuous (v s)
  inf : ∀ s, v s ∞ = 0
  val : ∀ s z, v s (OnePoint.some z) = w s z •
    value (X := part A D y) (sectionOn (P := A) h y s) z

variable {h : D ≤ W}
lemma scaled_exists [IsAffine (part A D y).left] (hy : good (part A D y)) (h : D ≤ W) :
    Nonempty (Scaled A h y) := by
  let t (s : Γ(A.left,W)) := fun z : Points (part A D y) =>
    value (X := part A D y) (sectionOn (P := A) h y s) z
  choose w hw hp hv using fun s => decay hy (fun z _ => t s z)
    (continuous_pi fun _ => ComplexPoints.continuous_value _ _)
  exact ⟨⟨w,hw,hp,fun s z => (z.elim (0 : E 1) (fun x _ => w s x • t s x)) 0,
    fun s => (continuous_apply (0 : Fin 1)).comp (hv s),fun _ => rfl,fun _ _ => rfl⟩⟩

lemma Scaled.mem (b : Scaled A h y) (s : Γ(A.left,W)) (x : Points (part A D y)) :
    b.v s (OnePoint.some x) = 0 ↔ (into A D y).left (underlying x) ∉ A.left.basicOpen s := by
  rw [b.val,smul_eq_zero,or_iff_right (b.pos s x).ne']
  have e : (into A D y).left (underlying x) ∈ W := h (underlying x).property
  rw [A.left.mem_basicOpen s _ e]
  have hg : (into A D y).left.stalkMap (underlying x)
      (A.left.presheaf.germ W _ e s) =
      (part A D y).left.presheaf.germ ⊤ _ trivial (sectionOn (P := A) h y s) := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    unfold sectionOn Scheme.Hom.appLE
    rw [CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]
  rw [← isUnit_map_iff ((into A D y).left.stalkMap (underlying x)).hom,hg,
    ← (part A D y).left.mem_basicOpen,ComplexPoints.mem_basic,not_not]

lemma Scaled.test (b : Scaled A h y) (l : List Γ(A.left,W))
    (x : OnePoint (Points (part A D y))) :
    x ∈ (stage A D y l).left ↔ ∀ s ∈ l, b.v s x = 0 := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_true (Or.inl rfl) (fun s _ => b.inf s)
  | coe x =>
    unfold stage; rw [mem_data]
    simp only [zeros,mem_ofPred_eq,b.mem]

def Scaled.map (b : Scaled A h y) (s : Fin n → Γ(A.left,W)) :
    Cap.co (stage A D y (List.ofFn s)) ⟶ Thom.origin n :=
  ⟨TopCat.ofHom ⟨fun x i => b.v (s i) x,continuous_pi fun i => b.cv (s i)⟩,by
    intro x hx e
    apply hx
    rw [b.test]
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact congrFun e i⟩

def Scaled.single (b : Scaled A h y) (s : Γ(A.left,W)) :
    Cap.co (stage A D y [s]) ⟶ Thom.origin 1 :=
  ⟨TopCat.ofHom ⟨fun x _ => b.v s x,continuous_pi fun _ => b.cv s⟩,by
    intro x hx e
    apply hx
    rw [b.test]
    simpa using (show b.v s x = 0 from congrFun e 0)⟩
end Family

section Branch
open private integral_open from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCartier
open SchemeFoundations.ChowCycleGroups (reducedClosureDimension reducedClosureIntegral)

variable {A : Variety} {D W : A.left.Opens} {x u y : A.left} {d : ℕ}
  {l : List Γ(A.left,W)} {m : ℤ} {h : D ≤ W}

lemma cut_dim (hd : pointDim x = ↑d) (H : GeometricCuts x d D l u m) :
    u ⤳ x ∧ pointDim u = ↑(d+l.length) := by
  cases l with
  | nil =>
    rw [GeometricCuts] at H
    rw [H.1,List.length_nil,Nat.add_zero]
    exact ⟨specializes_refl _,hd⟩
  | cons s l =>
    rw [GeometricCuts] at H
    exact ⟨H.1,H.2.1⟩

lemma integral_part (ha : good A) (hu : u ∈ D) (hd : pointDim u = ↑d) :
    IntegralDim (part A D u) d := by
  obtain ⟨hl,hq,hs⟩ := ha
  have hm : u ∈ range (into A D u).left := by
    rw [part_range]; exact ⟨subset_closure (mem_singleton _),hu⟩
  obtain ⟨z,_⟩ := hm
  have : Nonempty (reducedClosureι u ⁻¹ᵁ D) := ⟨z⟩
  have hi : IntegralDim (support A u) d := by
    refine ⟨?_,reducedClosureIntegral u,(reducedClosureDimension u).trans hd⟩
    change LocallyOfFiniteType (reducedClosureι u ≫ A.hom) ∧
      QuasiCompact (reducedClosureι u ≫ A.hom) ∧ IsSeparated (reducedClosureι u ≫ A.hom)
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  exact integral_open _ hi (reducedClosureι u ⁻¹ᵁ D)

lemma cut_part (ha : good A) (hx : x ∈ D) (hd : pointDim x = ↑d)
    (H : GeometricCuts x d D l u m) :
    IntegralDim (part A D u) (d+l.length) :=
  integral_part ha ((cut_dim hd H).1.mem_open D.isOpen hx) (cut_dim hd H).2

lemma component_at (ha : good A) (hD : IsAffineOpen D) (hx : x ∈ D) (hd : pointDim x = ↑d)
    (z : (part A D u).left) (H : GeometricCuts x d D l ((into A D u).left z) m)
    {S : Set (part A D u).left} (hs : closure {z} ⊆ S) :
    let v := (into A D u).left z
    let V := part A D v
    ∃ (j : V ⟶ part A D u) (f : BasePair V ⟶ Cap.out (data (part A D u) S))
      (M : Model V (BasePair V)) (w : Betti.H (BasePair V) (deg (d+l.length))),
      IntegralDim V (d+l.length) ∧ IsClosedImmersion j.left ∧ j ≫ into A D u = into A D v ∧
      range j.left = closure {z} ∧ Tracks j f ∧ (∀ t, M.incl t = OnePoint.some t) ∧
      Positive M (d+l.length) w := by
  intro v V
  have hi := cut_part ha hx hd H
  have := hi.2.1
  have := affine_part (A := A) hD v
  obtain ⟨M,w,he,hw⟩ := base_positive hi
  have hv : u ⤳ v := by
    have hh : v ∈ closure {u} ∩ (D : Set A.left) := by rw [← part_range]; exact mem_range_self z
    exact specializes_iff_mem_closure.mpr hh.1
  obtain ⟨j,hj,eq⟩ := into_factor (A := A) D hv
  have hr : range j.left = closure {z} := by
    ext t
    rw [factor_range j eq,specializes_iff_mem_closure.symm,specializes_iff_mem_closure.symm]
    exact (into A D u).left.isEmbedding.isInducing.specializes_iff
  obtain ⟨f,hf⟩ := support_inclusion j (hr.symm ▸ hs : range j.left ⊆ S)
  exact ⟨j,f,M,w,hi,hj,eq,hr,hf,he,hw⟩

def Post (A : Variety) (D : A.left.Opens) (x y : A.left) (d : ℕ)
    {W : A.left.Opens} (l : List Γ(A.left,W)) {S : Set (part A D y).left}
    {Q : Pair.{0}} (w : H Q (deg d))
    (B : H (Cap.out (data (part A D y) S)) (deg (d+l.length)) →ₗ[ℚ] H Q (deg d)) : Prop :=
  ∀ (u : A.left) (m : ℤ), GeometricCuts x d D l u m →
    ∀ (j : part A D u ⟶ part A D y), j ≫ into A D y = into A D u →
    ∀ (f : BasePair (part A D u) ⟶ Cap.out (data (part A D y) S)), Tracks j f →
    ∀ (M : Model (part A D u) (BasePair (part A D u))), (∀ t, M.incl t = OnePoint.some t) →
    ∀ v, Positive M (d+l.length) v → B (Betti.push f _ v) = (m : ℚ) • w

lemma branch_components (ha : good A) (hD : IsAffineOpen D) (hx : x ∈ D) (hd : pointDim x = ↑d)
    {S T : Set (part A D y).left} {Z : Set (part A D u).left}
    (j : part A D u ⟶ part A D y) (hj : j ≫ into A D y = into A D u)
    (G : Set (data (part A D y) S).space)
    (g : Cap.Map (data (part A D u) Z) (Cap.onF (data (part A D y) S) G))
    (hf : Tracks j (S := S) g.f)
    (r : Cap.out (Cap.onF (data (part A D y) S) G) ⟶ Cap.out (data (part A D y) T))
    (hr : ∀ z, (r.map z).val = z.val.val)
    {Q : Pair.{0}} {w : H Q (deg d)}
    {B : H (Cap.out (data (part A D y) T)) (deg (d+l.length)) →ₗ[ℚ] H Q (deg d)}
    (hb : Post A D x y d l w B)
    (M : Model (part A D u) (BasePair (part A D u))) (hM : ∀ t, M.incl t = OnePoint.some t)
    (η : (part A D u).left) (ht : GeometricCuts x d D l ((into A D u).left η) m)
    (hz : closure {η} ⊆ Z) :
    ∃ (C : Component (Cap.out (data (part A D u) Z)) (d+l.length))
      (p : C.scheme ⟶ part A D u) (z : H C.pair (deg (d+l.length))),
      IsClosedImmersion p.left ∧ range p.left = closure {η} ∧
      (∀ x, (C.inclusion.map (C.model.incl x)).val = M.incl (Analytification.push p x)) ∧
      Positive C.model (d+l.length) z ∧
      B (Betti.push r _ (Betti.push (C.inclusion ≫ g.onSupport) _ z)) = (m : ℚ) • w := by
  obtain ⟨p,e,N,z,hi,hcl,he,him,htr,hN,hpos⟩ := component_at ha hD hx hd η ht hz
  refine ⟨⟨_,hi,_,N,e⟩,p,z,hcl,him,?_,hpos,?_⟩
  · intro t
    change (e.map (N.incl t)).val = _
    rw [hN,hM,htr]
  refine (congrArg B (Cap.push_comp (e ≫ g.onSupport) r (deg (d+l.length)) z)).trans ?_
  have hep : (p ≫ j) ≫ into A D y = into A D ((into A D u).left η) := by
    rw [Category.assoc,hj]; exact he
  refine hb _ m ht (p ≫ j) hep ((e ≫ g.onSupport) ≫ r) ?_ N hN z hpos
  intro a
  refine (hr (g.onSupport.map (e.map (OnePoint.some a)))).trans ?_
  change (g.f.map (e.map (OnePoint.some a)).val).val = _
  rw [htr a,ComplexPoints.push_comp]
  exact hf (Analytification.push p a)

lemma post_calc {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    {E F : Cap.Data} (k : Cap.Good E) (hF : Cap.Good F) (g : Cap.Map F E)
    (d : ℕ) (hx : IntegralDim X (d+1)) (M : Model X F.rightPair)
    {I : Type} [Fintype I] (C : Cartier.Components X F M d I)
    (n : I → ℕ) {a} (hp : Thom.powers a) (t : Cap.co E ⟶ Thom.origin 1)
    (hl : Cartier.LocalEquations C n (a 1) (pull (g.back ≫ t) 2 (a 1)))
    (v : H F.rightPair (deg (d+1))) (hv : Positive M (d+1) v)
    (z : ∀ i, H (C.C i).pair (deg d)) (hz : ∀ i, Positive (C.C i).model d (z i))
    {Q T : Pair.{0}} {j : ℤ} (r : Cap.out E ⟶ T) (B : H T (deg d) →ₗ[ℚ] H Q j)
    (w : H Q j) (q : I → ℤ)
    (hpost : ∀ i, B (Betti.push r _ (Betti.push ((C.C i).inclusion ≫ g.onSupport) _ (z i))) =
      (q i : ℚ) • w) :
    B (Betti.push r _ (shift _ (by unfold deg; omega : deg (d+1)-2 = deg d)
      (c E k 2 (deg (d+1)) (pull t 2 (a 1)) (Betti.push g.f _ v)))) =
      ((∑ i, (n i : ℤ) * q i : ℤ) : ℚ) • w := by
  have he := cut_branch hc k hF g d hx M C n hp t hl v hv z hz
  exact combine (by unfold deg; omega : deg (d+1)-2 = deg d) (B.comp (Betti.push r _)) w n q
    (fun i => Betti.push ((C.C i).inclusion ≫ g.onSupport) _ (z i)) _ he hpost

lemma collect {F E : Cap.Data} (M : Model X F.rightPair) (d : ℕ)
    {I : Type} (η : I → X.left) (hinj : Function.Injective η)
    (hcod : ∀ i, Order.coheight (η i) = 1)
    (hs : ∀ z, M.incl z ∈ F.left ↔ ∃ i, underlying z ∈ closure {η i})
    {Q T : Pair.{0}} {j : ℤ} (g : Cap.Map F E) (r : Cap.out E ⟶ T)
    (B : H T (deg d) →ₗ[ℚ] H Q j) (w : H Q j) (q : I → ℤ)
    (hc : ∀ i, ∃ (C : Component (Cap.out F) d)
      (p : C.scheme ⟶ X) (z : H C.pair (deg d)),
      IsClosedImmersion p.left ∧ range p.left = closure {η i} ∧
      (∀ x, (C.inclusion.map (C.model.incl x)).val = M.incl (Analytification.push p x)) ∧
      Positive C.model d z ∧
      B (Betti.push r _ (Betti.push (C.inclusion ≫ g.onSupport) _ z)) = (q i : ℚ) • w) :
    ∃ (C : Cartier.Components X F M d I) (z : ∀ i, H (C.C i).pair (deg d)),
      C.η = η ∧ (∀ i, Positive (C.C i).model d (z i)) ∧
      ∀ i, B (Betti.push r _ (Betti.push ((C.C i).inclusion ≫ g.onSupport) _ (z i))) =
        (q i : ℚ) • w := by
  choose C p z hi hm hp hpos hpost using hc
  exact ⟨⟨C,p,hi,η,hinj,hcod,hm,hp,hs⟩,z,rfl,hpos,hpost⟩
lemma first_on (ha : good A) (hx : x ∈ D) (hd : pointDim x = ↑d)
    (h : D ≤ W) (s : Γ(A.left,W)) (H : GeometricCuts x d D (s::l) u m) :
    let U := (part A D u).left
    let t := sectionOn (P := A) h u s
    (∀ z : U, U.presheaf.germ ⊤ z trivial t ∈ nonZeroDivisors (U.presheaf.stalk z)) ∧
    ∃ (I : Type) (_ : Fintype I) (η : I → U) (a : I → ℕ) (c : I → ℤ),
      Function.Injective η ∧ (∀ i, Order.coheight (η i) = 1) ∧
      (∀ z : U, ¬ IsUnit (U.presheaf.germ ⊤ z trivial t) ↔ ∃ i, z ∈ closure {η i}) ∧
      (∀ i, a i = (Module.length (U.presheaf.stalk (η i))
        ((U.presheaf.stalk (η i)) ⧸ Ideal.span {U.presheaf.germ ⊤ (η i) trivial t})).toNat) ∧
      (∀ i, GeometricCuts x d D l ((into A D u).left (η i)) (c i)) ∧
      (∀ z : U, z ∈ zeros A D u [s] ↔ ∃ i, z ∈ closure {η i}) ∧
      m = ∑ i, (a i : ℤ) * c i := by
  have hu := cut_part ha hx hd H
  have := hu.2.1
  have := ha.1
  have := ha.2.1
  let U := part A D u
  let i := (reducedClosureι u ⁻¹ᵁ D).ι
  have : AlgebraicGeometry.IsIntegral (reducedClosureι u ⁻¹ᵁ D).toScheme := hu.2.1
  have hh : ⊤ ≤ i ⁻¹ᵁ (reducedClosureι u ⁻¹ᵁ W) := fun z _ => h z.property
  have first := first_cut i hh A.hom hx (part_range A D u) H
  have eqs : restrictSection i hh s = sectionOn (P := A) h u s := by
    exact congrArg (fun k : Γ(A.left,W) ⟶ Γ(U.left,⊤) => k s) (Scheme.Hom.comp_appLE i (reducedClosureι u) W ⊤ hh).symm
  dsimp only at first
  rw [eqs] at first
  obtain ⟨hn,I,inst,η,n,q,hinj,hcod,hs,hl,ht,hm⟩ := first
  refine ⟨hn,I,inst,η,n,q,hinj,hcod,hs,hl,ht,?_,hm⟩
  intro z
  rw [← hs,← eqs,restrict_unit]
  simp only [zeros,List.mem_singleton,forall_eq]; rfl


lemma track_map {X Y : Variety} {S T : Set X.left} {Z : Set Y.left}
    {j : Y ⟶ X} {f : BasePair Y ⟶ Cap.out (data X S)} (hf : Tracks j f)
    (he : ∀ z, z ∈ Z ↔ j.left z ∈ T) :
    ∃ g : Cap.Map (data Y Z) (Cap.onF (data X S) (data X T).left), g.f = f := by
  have hm : ∀ z : OnePoint (Points Y),
      z ∈ (data Y Z).left ↔ (f.map z).val ∈ (data X T).left := by
    intro z
    induction z using OnePoint.rec with
    | infty =>
      have ei : (f.map ∞).val = ∞ := f.mapsTo (show ∞ ∈ (BasePair Y).subspace from rfl)
      rw [ei]
      exact iff_of_true (Or.inl rfl) (Or.inl rfl)
    | coe z =>
      rw [hf z,mem_data,mem_data]
      exact he (underlying z)
  exact ⟨⟨f,hm⟩,rfl⟩

lemma branch_map {S : Set (part A D y).left} (s : Γ(A.left,W))
    (j : part A D u ⟶ part A D y) (hj : j ≫ into A D y = into A D u)
    (f : BasePair (part A D u) ⟶ Cap.out (data (part A D y) S)) (hf : Tracks j f) :
    ∃ g : Cap.Map (stage A D u [s]) (Cap.onF (data (part A D y) S) (stage A D y [s]).left),
      g.f = f := by
  apply track_map (S := S) (T := zeros A D y [s]) (Z := zeros A D u [s]) hf
  intro z
  have ej : j.left ≫ (into A D y).left = (into A D u).left := congrArg Over.Hom.left hj
  change (∀ t ∈ [s], (into A D u).left z ∉ A.left.basicOpen t) ↔
    ∀ t ∈ [s], (j.left ≫ (into A D y).left) z ∉ A.left.basicOpen t
  rw [ej]
lemma step_witness (ha : good A) (hD : IsAffineOpen D) (hx : x ∈ D) (hd : pointDim x = ↑d)
    (b : Scaled A h y) (a : ∀ n, HC (Thom.origin n) (2*n))
    (s : Γ(A.left,W)) {S T : Set (part A D y).left}
    (r : Cap.out (Cap.onF (data (part A D y) S) (stage A D y [s]).left) ⟶
      Cap.out (data (part A D y) T))
    (hr : ∀ z, (r.map z).val = z.val.val)
    {Q : Pair.{0}} {w : H Q (deg d)}
    {B : H (Cap.out (data (part A D y) T)) (deg (d+l.length)) →ₗ[ℚ] H Q (deg d)}
    (hb : Post A D x y d l w B)
    (H : GeometricCuts x d D (s::l) u m)
    (j : part A D u ⟶ part A D y) (hj : j ≫ into A D y = into A D u)
    (f : BasePair (part A D u) ⟶ Cap.out (data (part A D y) S)) (hf : Tracks j f)
    (M : Model (part A D u) (BasePair (part A D u))) (hM : ∀ t, M.incl t = OnePoint.some t) :
    let F := stage A D u [s]
    let E := Cap.onF (data (part A D y) S) (stage A D y [s]).left
    ∃ (g : Cap.Map F E) (I : Type) (_ : Fintype I)
      (C : Cartier.Components (part A D u) F M (d+l.length) I)
      (n : I → ℕ) (q : I → ℤ) (z : ∀ i, Betti.H (C.C i).pair (deg (d+l.length))),
      g.f = f ∧ Cartier.LocalEquations C n (a 1)
        (pull (g.back ≫ Cap.toOther _ _ ≫ b.single s) 2 (a 1)) ∧
      (∀ i, Positive (C.C i).model (d+l.length) (z i)) ∧
      (∀ i, B (Betti.push r _ (Betti.push ((C.C i).inclusion ≫ g.onSupport) _ (z i))) =
        (q i : ℚ) • w) ∧ m = ∑ i, (n i : ℤ) * q i := by
  dsimp only
  let U := part A D u
  let Z := zeros A D u [s]
  let F := stage A D u [s]
  let E := Cap.onF (data (part A D y) S) (stage A D y [s]).left
  obtain ⟨g,eg⟩ := branch_map s j hj f hf
  subst f
  obtain ⟨hn,I,inst,η,n,q,hinj,hcod,hs,hl,ht,hz,hm⟩ := first_on ha hx hd h s H
  obtain ⟨C,z,eη,hpos,hpost⟩ := collect (F := F) M (d+l.length) η hinj hcod
    (fun z => by rw [hM]; exact (mem_data Z z).trans (hz _)) g r B w q (fun i =>
      branch_components (S := S) (T := T) (Z := Z) ha hD hx hd j hj
        (stage A D y [s]).left g hf r hr hb M hM (η i) (ht i)
          (fun l h => (hz l).mpr ⟨i,h⟩))
  subst η
  let t : Cap.co E ⟶ Thom.origin 1 := Cap.toOther _ _ ≫ b.single s
  have Hlocal : Cartier.LocalEquations C n (a 1) (pull (g.back ≫ t) 2 (a 1)) := by
    apply scaled_equations C (sectionOn (P := A) h u s) n hn hs hl _
      (fun z => b.w s (Analytification.push j z))
      ((b.cont s).comp (ComplexPoints.continuousMaps j)) (fun z => b.pos s _)
    intro z
    rw [hM]
    change b.v s (g.f.map (OnePoint.some z)).val = _
    refine (congrArg (b.v s) (hf z)).trans ?_
    rw [b.val,ComplexPoints.value_push,section_comp h j hj]
  exact ⟨g,I,inst,C,n,q,z,rfl,Hlocal,hpos,hpost,hm⟩
lemma step_post (ha : good A) (hD : IsAffineOpen D) (hx : x ∈ D) (hd : pointDim x = ↑d)
    (b : Scaled A h y) {a} (hp : Thom.powers a)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (s : Γ(A.left,W)) {S T : Set (part A D y).left}
    (k : Cap.Good (Cap.onF (data (part A D y) S) (stage A D y [s]).left))
    (r : Cap.out (Cap.onF (data (part A D y) S) (stage A D y [s]).left) ⟶
      Cap.out (data (part A D y) T))
    (hr : ∀ z, (r.map z).val = z.val.val)
    {Q : Pair.{0}} {w : H Q (deg d)}
    {B : H (Cap.out (data (part A D y) T)) (deg (d+l.length)) →ₗ[ℚ] H Q (deg d)}
    (hb : Post A D x y d l w B) :
    Post A D x y d (s::l) w
      (B.comp ((Betti.push r _).comp ((shift _ (show deg (d+(s::l).length) - 2 =
          deg (d+l.length) by simp [deg]; omega)).toLinearMap.comp
        (c _ k 2 (deg (d+(s::l).length)) (pull (Cap.toOther _ _ ≫ b.single s) 2 (a 1)))))) := by
  intro u m H j hj f hf M hM v hv
  have hu := cut_part ha hx hd H
  obtain ⟨g,I,inst,C,n,q,z,eg,hl,hpos,hpost,hm⟩ :=
    step_witness ha hD hx hd b a s r hr hb H j hj f hf M hM
  have := affine_part (A := A) hD u
  have hF := good_data hu.1 (zeros_closed A D u [s])
  rw [hm,← eg]
  exact post_calc hc k hF g (d+l.length) hu M C n hp (Cap.toOther _ _ ≫ b.single s)
    hl v hv z hpos r B w q hpost
end Branch
section Iteration
variable {A : Variety} {D W : A.left.Opens} {x y : A.left} {d : ℕ}
  {l : List Γ(A.left,W)} {m : ℤ} {h : D ≤ W}

lemma shift_step {P Q : Pair.{0}} {i j k : ℤ} (hi : i = j) (hj : j-2 = k)
    (A : ∀ r : ℤ, H P r →ₗ[ℚ] H Q (r-2)) (x : H P i) :
    HEq (shift Q hj (A j (shift P hi x))) (A i x) := by
  subst j
  exact shift_heq _ _ _

lemma step_split (b : Scaled A h y) {a} (hp : Thom.powers a)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (s : Fin (n+1) → Γ(A.left,W))
    (p : Fin n → Γ(A.left,W)) (t : Γ(A.left,W))
    (ep : ∀ i, s i.castSucc = p i) (et : s (Fin.last n) = t)
    (h₁ : Cap.Good (stage A D y (List.ofFn p)))
    (h₂ : Cap.Good (stage A D y (List.ofFn s)))
    (ht : Cap.Good (stage A D y [t]))
    (k : Cap.Good (Cap.onF (stage A D y (List.ofFn p)) (stage A D y [t]).left))
    (j : ℤ) (z : H (BasePair (part A D y)) j)
    (q q₁ : ℤ) (hq : q₁-2 = q) (eq : j - ↑(2*n : ℕ) = q₁) (es : j - ↑(2*(n+1) : ℕ) = q) :
    let F := stage A D y (List.ofFn p)
    let G := (stage A D y [t]).left
    let J := stage A D y (List.ofFn s)
    ∃ r : Cap.out (Cap.onF F G) ⟶ Cap.out J, (∀ z, (r.map z).val = z.val.val) ∧
      shift _ es (c J h₂ (2*(n+1)) j (pull (b.map s) _ (a (n+1))) z) =
        Betti.push r q (shift _ hq
          (c _ k 2 q₁ (pull (Cap.toOther _ _ ≫ b.single t) 2 (a 1))
            (shift _ eq (c F h₁ (2*n) j (pull (b.map p) _ (a n)) z)))) := by
  intro F G J
  have hl : List.ofFn s = List.ofFn p ++ [t] := by
    rw [List.ofFn_succ',List.concat_eq_append,funext ep,et]
  have he (x : OnePoint (Points (part A D y))) :
      x ∈ (Cap.both F G).left ↔ x ∈ J.left := by
    change (¬ (x ∉ F.left ∨ x ∉ G)) ↔ x ∈ J.left
    rw [not_or,not_not,not_not]
    change (x ∈ (stage A D y (List.ofFn p)).left ∧ x ∈ (stage A D y [t]).left) ↔
      x ∈ (stage A D y (List.ofFn s)).left
    rw [b.test,b.test,b.test,hl,List.forall_mem_append]
  have heq : Cap.both F G = J := by
    change (⟨J.space,(Cap.both F G).left,J.right⟩ : Cap.Data) = J
    rw [Set.ext he]
  have H : Cap.Good (Cap.both F G) := heq.symm ▸ h₂
  let g : Cap.Map (Cap.both F G) J := ⟨𝟙 _,he⟩
  refine ⟨Cap.flatten _ _ ≫ g.onSupport,fun _ => rfl,?_⟩
  have hs := split_tuple hp hc F G ht.2.2.1 h₁ k H (g.back ≫ b.map s) (b.map p)
    (b.single t) (by
      intro x
      apply Prod.ext
      · funext i
        change b.v (s i.castSucc) x = b.v (p i) x
        rw [ep]
      · funext i
        rw [Subsingleton.elim i 0]
        change b.v (s (Fin.last n)) x = b.v t x
        rw [et]) j z
  have hn := Cap.natural_of_formula hc _ _ H h₂ g (2*(n+1)) j (pull (b.map s) _ (a (n+1))) z
  have eid : Betti.push g.f j z = z := push_id J.rightPair j z
  rw [eid,Cap.pull_comp] at hn
  rw [← hn,← Cap.push_comp]
  apply shift_eq
  apply push_heq _ es
  refine hs.trans (push_heq (Cap.flatten F G) (by omega) ?_)
  exact (shift_step eq hq
    (fun i => c _ k 2 i (pull (Cap.toOther F G ≫ b.single t) 2 (a 1))) _).symm

lemma start_cap (b : Scaled A h y) {a} (hp : Thom.powers a)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (s : Fin 0 → Γ(A.left,W)) (h₀ : Cap.Good (stage A D y (List.ofFn s)))
    (N : ℕ) (z : H (BasePair (part A D y)) (deg N)) :
    let F := stage A D y (List.ofFn s)
    ∃ f : BasePair (part A D y) ⟶ Cap.out F,
      Tracks (𝟙 (part A D y)) f ∧
      HEq (c F h₀ (2*0) (deg N) (pull (b.map s) _ (a 0)) z)
        (Betti.push f (deg N) z) := by
  intro F
  have hu (x : F.space) : x ∈ F.left := (b.test _ x).mpr (by simp)
  let f : F.rightPair ⟶ Cap.out F :=
    ⟨TopCat.ofHom ⟨fun x => ⟨x,hu x⟩,continuous_id.subtype_mk _⟩,fun _ h => h⟩
  refine ⟨f,fun z => congrArg OnePoint.some (Category.comp_id (z : origin ⟶ part A D y)).symm,?_⟩
  have e : Cap.includeSupport F ≫ f = 𝟙 _ := by apply PairMap.ext; rfl
  have he := push_heq f (by omega : deg N - ↑(2*0 : ℕ) = deg N)
    (zero_cap hp hc F h₀ (b.map s) (2*N) z)
  rw [Cap.push_comp,e,push_id] at he
  exact he

lemma iterate (ha : good A) (hD : IsAffineOpen D) (hx : x ∈ D) (hd : pointDim x = ↑d)
    (b : Scaled A h y) {a} (hp : Thom.powers a)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    {Q : Pair.{0}} {w : H Q (deg d)}
    (M : Model (part A D y) (BasePair (part A D y))) (hM : ∀ t, M.incl t = OnePoint.some t)
    (N : ℕ) (z : H (BasePair (part A D y)) (deg N)) (hz : Positive M N z)
    (hy : good (part A D y))
    (s : Fin n → Γ(A.left,W)) (h₀ : Cap.Good (stage A D y (List.ofFn s)))
    (H : GeometricCuts x d D (List.ofFn s ++ l) y m)
    (e : deg N - ↑(2*n : ℕ) = deg (d+l.length))
    {B : Betti.H (Cap.out (stage A D y (List.ofFn s))) (deg (d+l.length)) →ₗ[ℚ] Betti.H Q (deg d)}
    (hb : Post A D x y d l w B) :
    B (shift _ e (c _ h₀ (2*n) (deg N) (pull (b.map s) _ (a n)) z)) = (m : ℚ) • w := by
  induction n generalizing l with
  | zero =>
    have en : N = d+l.length := by unfold deg at e; omega
    subst N
    obtain ⟨f,hf,he⟩ := start_cap b hp hc s h₀ _ z
    rw [shift_eq e he]
    rw [List.ofFn_zero,List.nil_append] at H
    exact hb y m H (𝟙 _) (Category.id_comp _) f hf M hM z hz
  | succ n ih =>
    have := affine_part (A := A) hD y
    let p := fun i : Fin n => s i.castSucc
    let t := s (Fin.last n)
    have ht := good_data hy (zeros_closed A D y [t])
    have h₁ := good_data hy (zeros_closed A D y (List.ofFn p))
    have k := good_next hy _ _ (zeros_closed A D y (List.ofFn p)) (zeros_closed A D y [t])
    have eq : deg N - ↑(2*n : ℕ) = deg (d+(t::l).length) := by
      unfold deg at *
      rw [List.length_cons]
      omega
    obtain ⟨r,hr,he⟩ := step_split b hp hc s p t (fun _ => rfl) rfl h₁ h₀ ht k _ z _ _
      (by simp [deg]; omega) eq e
    rw [he]
    have H' : GeometricCuts x d D (List.ofFn p ++ t::l) y m := by
      rw [List.ofFn_succ',List.concat_eq_append,List.append_assoc,List.singleton_append] at H
      exact H
    exact ih p h₁ H' eq (step_post ha hD hx hd b hp hc t k r hr hb)
end Iteration

lemma terminal {A : Variety} {D W : A.left.Opens} {x y : A.left} {d : ℕ}
    (hx : IntegralDim (part A D x) d)
    (j : part A D x ⟶ part A D y) (hj : j ≫ into A D y = into A D x)
    {S : Set (part A D y).left} (N : Model (part A D x) (Cap.out (data (part A D y) S)))
    (hn : ∀ z, (N.incl z).val = OnePoint.some (Analytification.push j z))
    {w : H (Cap.out (data (part A D y) S)) (deg d)} (hw : Positive N d w) :
    Post A D x y d (W := W) [] (S := S) w LinearMap.id := by
  intro u m he p hp f hf M hM v hv
  rw [GeometricCuts] at he
  obtain ⟨rfl,rfl⟩ := he
  have ep : p = j := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (into A D y).left).mp
    exact congrArg Over.Hom.left (hp.trans hj.symm)
  subst p
  rw [Int.cast_one,one_smul]
  refine positive_push M N d hx f ?_ hv hw
  intro z
  apply Subtype.ext
  rw [hM,hn,hf]

theorem tupleThm : tuple := by
  intro A ha D W h hD x y d n s m hx hd H hzero Y Z τ Q
  obtain ⟨hy,hdy⟩ := cut_dim hd H
  rw [List.length_ofFn] at hdy
  have hz := integral_part (A := A) ha hx hd
  have hi := integral_part (A := A) ha (hy.mem_open D.isOpen hx) hdy
  have := hz.2.1
  have := affine_part (A := A) hD y
  obtain ⟨j,hj,ej⟩ := into_factor (A := A) D hy
  let S := zeros A D y (List.ofFn s)
  let F := data Y S
  have hF : Cap.Good F := good_data hi.1 (zeros_closed A D y _)
  let M := ambientModel hF
  have image : S = range j.left := by
    ext z
    rw [factor_range j ej]
    have hmem : (into A D y).left z ∈ closure {y} ∩ (D : Set A.left) := by
      rw [← part_range]; exact mem_range_self z
    exact ((and_iff_right hmem.1).symm.trans (hzero _ hmem.2))
  obtain ⟨N,hN⟩ := support_model hF M j (fun t => by
    change OnePoint.some t ∈ (data Y S).left ↔ _
    rw [mem_data,image])
  obtain ⟨v,hv⟩ := (integralThm Y _ M _ hi).exists
  obtain ⟨w,hw⟩ := (integralThm Z _ N _ hz).exists
  obtain ⟨b⟩ := scaled_exists hi.1 h
  have hs (z : Points Y) : M.incl z ∈ F.left ↔ τ z = 0 := by
    rw [b.test]
    constructor
    · intro hc
      funext i
      have e := hc (s i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
      change b.v (s i) (OnePoint.some z) = 0 at e
      rw [b.val,smul_eq_zero,or_iff_right (b.pos _ _).ne'] at e
      exact e
    · intro e t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      change b.v (s i) (OnePoint.some z) = 0
      rw [b.val]
      exact smul_eq_zero.mpr (Or.inr (congrFun e i))
  let k : Q ⟶ Cap.co F :=
    ⟨TopCat.ofHom ⟨M.incl,M.embedding.continuous⟩,fun z h e => h ((hs z).mp e)⟩
  let t : Q ⟶ Thom.origin n :=
    ⟨TopCat.ofHom ⟨τ,continuous_pi fun _ => ComplexPoints.continuous_value _ _⟩,fun _ h => h⟩
  refine ⟨hi,hz,j,hj,F,hF,M,N,v,w,k,t,ej,hN,hs,fun _ => rfl,fun _ => rfl,hv,hw,?_⟩
  intro a hp L c hc
  refine ⟨pull (b.map s) _ (a n),?_,?_⟩
  · rw [Cap.pull_comp]
    exact (scale_tuple t (k ≫ b.map s) (fun i => b.w (s i)) (fun i => b.cont (s i))
      (fun i => b.pos (s i)) (fun z i => b.val (s i) z) (a n)).symm
  · have ht := terminal (W := W) hz j ej N hN hw
    have e : deg (d+n) - ↑(2*n : ℕ) = deg (d+([] : List Γ(A.left,W)).length) := by
      simp [deg]; omega
    have hh := iterate ha hD hx hd b hp hc M (fun _ => rfl) _ v hv hi.1 s hF
      (m := m) (l := []) (by rwa [List.append_nil]) e ht
    exact (shift_heq _ e _).symm.trans (heq_of_eq hh)
end GeoVolumeTwo.Betti.AffineCuts
