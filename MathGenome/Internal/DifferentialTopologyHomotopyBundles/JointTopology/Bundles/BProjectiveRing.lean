import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineValue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSimplex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveLineTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option linter.style.haveILetI false
open CategoryTheory P202Specs P202Specs.CupProduct P202Specs.CohomologyPairs
open scoped DirectSum
namespace JointTopology.ProjectiveRing
open ProjectiveRingSpec
section
variable {R : Type} [CommRing R] {A B : TopCat.{0}}

lemma cancel (e : A ≅ B) (i : ℕ) (a : H R A i) :
    hPullback R e.hom i (hPullback R e.inv i a) = a := by
  let F := ordinaryCohomologyFunctor R R (i : ℤ)
  exact ConcreteCategory.congr_hom (F.mapIso e.op).inv_hom_id a

lemma transfer_basis (e : A ≅ B) (i : ℕ) (a : H R A i)
    (h : Function.Bijective (fun r : R => r • a)) :
    Function.Bijective (fun r : R => r • hPullback R e.inv i a) := by
  have hb : Function.Bijective (hPullback R e.inv i) :=
    ConcreteCategory.bijective_of_isIso ((ordinaryCohomologyFunctor R R (i : ℤ)).map e.inv.op)
  simpa only [Function.comp_def, map_smul] using hb.comp h

variable (μ : NaturalCohomologyRing.{0,0} R)

lemma cancelStar (e : A ≅ B) (a : HStar R A) :
    μ.pullback e.hom (μ.pullback e.inv a) = a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of i x => rw [μ.pullback_homogeneous, μ.pullback_homogeneous, cancel]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

def transport (e : A ≅ B) :
    letI := (μ.ring A).gradedRing
    letI := (μ.ring A).algebra
    letI := (μ.ring B).gradedRing
    letI := (μ.ring B).algebra
    HStar R A ≃ₐ[R] HStar R B :=
  letI := (μ.ring A).gradedRing
  letI := (μ.ring A).algebra
  letI := (μ.ring B).gradedRing
  letI := (μ.ring B).algebra
  AlgEquiv.ofAlgHom (μ.pullback e.inv) (μ.pullback e.hom)
    (AlgHom.ext (cancelStar μ e.symm)) (AlgHom.ext (cancelStar μ e))
end

open ComplexProjectiveRing in
theorem complex : complexType := by
  intro μ n e _
  let E : projectiveSpace n ≅ X ℂ n := TopCat.isoOfHomeo e
  letI := (μ.ring (projectiveSpace n)).gradedRing
  letI := (μ.ring (projectiveSpace n)).algebra
  letI := (μ.ring (X ℂ n)).gradedRing
  letI := (μ.ring (X ℂ n)).algebra
  obtain ⟨v,a,hg,hx,hb⟩ := P202.ComplexProjectiveRing.geometricPresentation n (μ.ring _)
  refine ⟨hPullback ℤ E.inv 2 v, a.trans (transport μ E).toRingEquiv, ?_, ?_, ?_, ?_⟩
  · unfold forward
    rw [cancel]
    exact hg
  · change μ.pullback E.inv (a _) = _
    rw [hx, μ.pullback_homogeneous]
  · have ht := P202.ComplexProjectiveRing.truncation n (μ.ring _) v
    rw [← μ.pullback_homogeneous, ← map_pow, ht, map_zero]
  · intro i hi
    obtain ⟨b,hu,hp⟩ := hb i hi
    rw [map_pow, hx] at hp
    refine ⟨hPullback ℤ E.inv _ b, ?_, ?_⟩
    · have hb : Function.Bijective (hPullback ℤ E.inv (2*i)) :=
        ConcreteCategory.bijective_of_isIso ((ordinaryCohomologyFunctor ℤ ℤ ((2*i : ℕ) : ℤ)).map E.inv.op)
      simpa only [Function.comp_def, map_zsmul] using hb.comp hu
    rw [← μ.pullback_homogeneous, ← map_pow, hp, μ.pullback_homogeneous]
open RealProjectiveRing RealProjectiveHomology P202.Cohomology.RealProjectiveRing in
theorem real : realType := by
  intro μ n e _
  let E : projective n ≅ X ℝ n := TopCat.isoOfHomeo e
  letI := (μ.ring (projective n)).gradedRing
  letI := (μ.ring (projective n)).algebra
  letI := (μ.ring (X ℝ n)).gradedRing
  letI := (μ.ring (X ℝ n)).algebra
  obtain ⟨P⟩ := ringPresentation μ n
  have hx := P.homogeneous 1
  rw [pow_one] at hx
  have hp (i : ℕ) : cupPower (μ.ring _) (P.powers 1) i = P.powers i := by
    apply DirectSum.of_injective i
    rw [← cupPower_homogeneous, ← hx, ← map_pow, P.homogeneous]
  refine ⟨hPullback (ZMod 2) E.inv 1 (P.powers 1), P.equiv.trans (transport μ E), ?_, ?_, ?_, ?_⟩
  · change μ.pullback E.inv (P.equiv _) = _
    rw [hx, μ.pullback_homogeneous]
  · rw [← μ.pullback_homogeneous, ← map_pow, ← hx, ← map_pow,
      (quotientTruncation (ZMod 2) n).1, map_zero, map_zero]
  · intro i hi
    rw [← cupPower_natural, hp]
    exact transfer_basis E i _ (P.generators i hi)
  · obtain ⟨F⟩ := fundamentalClasses n
    obtain ⟨a,_,_,ha⟩ := normalizedLocalClasses n F
    refine ⟨F, ?_⟩
    change kronecker _ n (hPullback _ E.hom n _) _ = _
    rw [← cupPower_natural, cancel, hp]
    have hn : P.powers n ≠ 0 := by
      intro h
      exact zero_ne_one ((P.generators n le_rfl).injective (by simp [h]))
    have he := nonzeroCohomologyClassUnique n n le_rfl (P.powers n)
      (RelativeCupProduct.forget (ZMod 2) (LocalOrientation.localPair (Space n)
        (coordinatePoint n)) n a) hn (by
          intro h
          rw [h,map_zero,LinearMap.zero_apply] at ha
          exact zero_ne_one ha)
    rw [he]
    exact ha
/-- Assemble homogeneous generators into the full basis, including the zero ring. -/
lemma assemble {R : Type*} [CommRing R] (M : ℕ → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] {n : ℕ} (p : Fin (n+1) → ⨁ i, M i)
    (h : ∀ i : Fin (n+1), ∃ b : M (2*i.val), Function.Bijective (fun r : R => r • b) ∧
      p i = DirectSum.of M (2*i.val) b)
    (hz : ∀ k, (¬ ∃ i : Fin (n+1), k = 2*i.val) → ∀ x : M k, x = 0) :
    Function.Bijective (fun c : Fin (n+1) → R => ∑ i, c i • p i) := by
  constructor
  · intro c d e
    funext i
    obtain ⟨b,hb,hp⟩ := h i
    apply hb.injective
    let π := DirectSum.component R ℕ M (2*i.val)
    have select (f : Fin (n+1) → R) : π (∑ j, f j • p j) = f i • b := by
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul, hp]
        exact congrArg (fun v : M (2*i.val) => f i • v) (DirectSum.of_eq_same _ _)
      · intro j _ hj
        obtain ⟨a,_,ha⟩ := h j
        have hne : 2*i.val ≠ 2*j.val := by omega
        rw [map_smul, ha]
        change f j • (DirectSum.of M (2*j.val) a) (2*i.val) = 0
        rw [DirectSum.of_eq_of_ne _ _ _ hne, smul_zero]
      · simp
    exact (select c).symm.trans ((congrArg π e).trans (select d))
  · intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b, by simp [add_smul, Finset.sum_add_distrib]⟩
    | of k a =>
      by_cases hk : ∃ i : Fin (n+1), k = 2*i.val
      · obtain ⟨i,rfl⟩ := hk
        obtain ⟨b,hb,hp⟩ := h i
        obtain ⟨r,rfl⟩ := hb.surjective a
        refine ⟨fun j => if i = j then r else 0, ?_⟩
        simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,hp]
        exact (map_smul (DirectSum.lof R ℕ M _) r b).symm
      · exact ⟨0, by simp [hz k hk a]⟩

theorem positive : positiveType := ProjectiveSimplex.positive

open Bundles.Projective Bundles.Grass Bundles.Grass.Schubert P202.Cellular
lemma finiteStages (h : ordinaryType) : cellsType := by
  intro K _
  obtain ⟨models,_⟩ := h K
  let M := models 1
  letI := M.cw
  let A := fun n : ℕ => (M.stages (n+1)).choose
  have hs := fun n : ℕ => (M.stages (n+1)).choose_spec
  let cw := fun n => (hs n).2.2.2.choose
  letI : ∀ n, CWStructure (Lines K n) := cw
  let e := fun n => (hs n).2.2.2.choose_spec.choose
  have he := fun n => (hs n).2.2.2.choose_spec.choose_spec
  let embed (n : ℕ) (x : Σ d, Cell (Lines K n) d) :
      Σ d, Cell (Plane K 1 ⊤) d := ⟨x.1,(e n x.1 x.2).val⟩
  let idx (n : ℕ) (x : Σ d, Cell (Lines K n) d) : Fin (n+1) :=
    ⟨M.label (embed n x) 0, ((hs n).2.1 _ _).mp (e n x.1 x.2).property 0⟩
  have bij (n : ℕ) : Function.Bijective (idx n) := by
    constructor
    · rintro ⟨d,c⟩ ⟨d',c'⟩ hcc
      have hlabel : M.label (embed n ⟨d,c⟩) = M.label (embed n ⟨d',c'⟩) := by
        ext j
        fin_cases j
        exact congrArg Fin.val hcc
      have eq := M.label.injective hlabel
      have hd : d = d' := congrArg Sigma.fst eq
      subst d'
      have ec : (e n d c).val = (e n d c').val := eq_of_heq (Sigma.mk.inj eq).2
      rw [(e n d).injective (Subtype.ext ec)]
    · intro i
      let a : Charts.Index 1 := ⟨⟨fun _ => i.val, fun _ _ _ => Subsingleton.elim _ _⟩,
        by intro x y; simp [Subsingleton.elim x y]⟩
      obtain ⟨⟨d,c⟩,hc⟩ := M.label.surjective a
      have mem : c ∈ (A n).cells d := ((hs n).2.1 d c).mpr (by rw [hc]; exact fun _ => i.isLt)
      obtain ⟨b,hb⟩ := (e n d).surjective ⟨c,mem⟩
      refine ⟨⟨d,b⟩, Fin.ext ?_⟩
      change M.label ⟨d,(e n d b).val⟩ 0 = i.val
      rw [hb]
      exact congrArg (fun t : Charts.Index 1 => t 0) hc
  refine ⟨cw,fun n => Equiv.ofBijective (idx n) (bij n), ?_, ?_⟩
  · intro n d c
    have hd := M.dimension d (e n d c).val
    simpa [dim, Fin.sum_univ_one] using hd.symm
  · intro n m hnm d c
    let t := (e n d c).val
    have mem : t ∈ (A m).cells d := ((hs m).2.1 d t).mpr (fun j =>
      lt_of_lt_of_le (((hs n).2.1 d t).mp (e n d c).property j) (Nat.succ_le_succ hnm))
    obtain ⟨b,hb⟩ := (e m d).surjective ⟨t,mem⟩
    refine ⟨b,?_,?_⟩
    · change M.label ⟨d,(e m d b).val⟩ 0 = _
      rw [hb]
      rfl
    · intro z
      apply (hs m).2.2.1.injective
      have h1 := he n d c z
      have h2 := he m d b z
      change extendPlane le_top _ = characteristic _ d (e m d b).val z at h2
      rw [hb] at h2
      exact h1.trans h2.symm

theorem cells : cellsType := finiteStages Schubert.ordinary

open Bundles.Projective P202.ComplexProjective in
lemma chartAgreement {n d : ℕ} (G : Geometry ℂ n d)
    (e : Space n ≃ₜ Lines ℂ n) (he : ComplexMap n e) (z : Fin n → ℂ) :
    let p := e (affineChart n n le_rfl z)
    p ∈ (G.chart (Fin.last n)).source ∧
      (G.chart (Fin.last n) p).val = G.coords z := by
  let v := coordinateVector n n z 1
  let p := e (affineChart n n le_rfl z)
  have hv : pad v ∈ p.space := by
    have hp : p.space = Submodule.span ℂ {pad v} :=
      he ⟨v,coordinateVector_nonzero n n le_rfl z⟩
    rw [hp]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hlast : pad v (Fin.last n).val = 1 := by
    simp [Bundles.Projective.pad,v,coordinateVector]
  constructor
  · rw [G.source]
    exact ⟨pad v,hv,hlast.trans_ne one_ne_zero⟩
  · rw [G.formula _ p _ hv (hlast.trans_ne one_ne_zero)]
    congr 1
    funext j
    rw [hlast,div_one,Fin.succAbove_last]
    simp [Bundles.Projective.pad,v,coordinateVector,j.isLt]
section
universe u
variable {R : Type u} [CommRing R] {Y : TopCat.{0}}

def Reduced {k : ℕ} (a : H ℤ Y k) (b : H R Y k) :=
  ∃ f, Rep a f ∧ Rep b (fun s => (f s : R))

lemma reduced_mul (C : CohomologyRing ℤ Y) (D : CohomologyRing R Y)
    {p q : ℕ} {a : H ℤ Y p} {b : H ℤ Y q} {a' : H R Y p} {b' : H R Y q}
    (ha : Reduced a a') (hb : Reduced b b') :
    Reduced (C.product p q a b) (D.product p q a' b') := by
  obtain ⟨f,⟨x,rfl,hx⟩,⟨x',rfl,hx'⟩⟩ := ha
  obtain ⟨g,⟨y,rfl,hy⟩,⟨y',rfl,hy'⟩⟩ := hb
  obtain ⟨z,hz,ez⟩ := C.represents _ _ x y
  obtain ⟨z',hz',ez'⟩ := D.represents _ _ x' y'
  refine ⟨fun s => f (AlexanderWhitney.interval s 0 p (by omega)) *
      g (AlexanderWhitney.interval s p q (by omega)), ⟨z,ez.symm,?_⟩,⟨z',ez'.symm,?_⟩⟩
  · intro s
    rw [hz,P202.CupProduct.cup_single,one_mul,hx,hy]
  · intro s
    rw [hz',P202.CupProduct.cup_single,one_mul,hx',hy']
    simp only [Int.cast_mul]

lemma reduced_pow (C : CohomologyRing ℤ Y) (D : CohomologyRing R Y)
    {v : H ℤ Y 2} {w : H R Y 2} (h : Reduced v w) (i : ℕ) :
    letI := C.gradedRing
    letI := D.gradedRing
    ∃ (a : H ℤ Y (2*i)) (b : H R Y (2*i)), Reduced a b ∧
      (DirectSum.of _ 2 v)^i = DirectSum.of _ (2*i) a ∧
      (DirectSum.of _ 2 w)^i = DirectSum.of _ (2*i) b := by
  letI := C.gradedRing
  letI := D.gradedRing
  induction i with
  | zero =>
    rw [Nat.mul_zero,pow_zero,pow_zero]
    refine ⟨GradedMonoid.GOne.one,GradedMonoid.GOne.one,?_,
      (DirectSum.of_zero_one _).symm,(DirectSum.of_zero_one _).symm⟩
    obtain ⟨x,hx,ex⟩ := C.unit_represents
    obtain ⟨y,hy,ey⟩ := D.unit_represents
    refine ⟨fun _ => 1,⟨x,ex.symm,?_⟩,⟨y,ey.symm,?_⟩⟩
    · intro s
      rw [hx,oneCochain,P202.SingularChains.augmentationLinear_single]
    · intro s
      rw [hy,oneCochain,P202.SingularChains.augmentationLinear_single]
      simp only [Int.cast_one]
  | succ i ih =>
    obtain ⟨a,b,hab,ha,hb⟩ := ih
    rw [Nat.mul_succ,pow_succ,pow_succ,ha,hb,DirectSum.of_mul_of,DirectSum.of_mul_of,
      C.product_eq,D.product_eq]
    exact ⟨_,_,reduced_mul C D hab h,rfl,rfl⟩
end
section
open P202.CupProduct SingularChains
variable (R : Type*) [CommRing R] {Y : TopCat.{0}} {k : ℕ}

def changeCochain (a : Cochain ℤ Y k) : Cochain R Y k :=
  Finsupp.llift R R R (Simplex Y k) (fun s => (a (Finsupp.single s 1) : R))

lemma change_single (a : Cochain ℤ Y k) (s : Simplex Y k) :
    changeCochain R a (Finsupp.single s 1) = (a (Finsupp.single s 1) : R) := by
  simp [changeCochain,Finsupp.llift_apply,Finsupp.lift_apply]

lemma change_delta (a : Cochain ℤ Y k) :
    delta R Y k (changeCochain R a) = changeCochain R (delta ℤ Y k a) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R Y (k+1))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,change_single]
  change changeCochain R a (SingularChains.boundary R R Y k (Finsupp.single s 1)) =
    (a (SingularChains.boundary ℤ ℤ Y k (Finsupp.single s 1)) : R)
  rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]
  simp only [map_sum,map_zsmul,change_single,Int.cast_sum, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

abbrev Z (R : Type*) [CommRing R] (Y : TopCat.{0}) (k : ℕ) :=
  (ordinaryCochains R R Y).cycles (k : ℤ)

def changeCycle (a : Z ℤ Y k) : Z R Y k :=
  cycleOfCochain R Y k (changeCochain R (cocycleValue ℤ Y k a)) (by
    rw [change_delta,cocycleValue_delta]
    simp [changeCochain]
    rfl)

lemma change_value (a : Z ℤ Y k) (s : Simplex Y k) :
    cocycleValue R Y k (changeCycle R a) (Finsupp.single s 1) =
      (cocycleValue ℤ Y k a (Finsupp.single s 1) : R) := by
  rw [changeCycle,cocycleValue_cycleOfCochain,change_single]

lemma change_equal (a b : Z ℤ Y (k+1))
    (h : classMap ℤ Y (k+1) a = classMap ℤ Y (k+1) b) :
    classMap R Y (k+1) (changeCycle R a) = classMap R Y (k+1) (changeCycle R b) := by
  obtain ⟨c,hc⟩ := (homologyπ_eq_zero_iff_positive ℤ Y k (a-b)).mp
    (show classMap ℤ Y _ (a-b) = 0 by rw [map_sub,h,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (homologyπ_eq_zero_iff_positive R Y k _).mpr
  refine ⟨changeCochain R c,?_⟩
  rw [change_delta,hc]
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R Y (k+1))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,change_single]
  change ((cocycleValueLinear ℤ Y (k+1) (a-b)) _ : R) =
    cocycleValueLinear R Y (k+1) (changeCycle R a - changeCycle R b) _
  rw [map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,Int.cast_sub]
  exact congrArg₂ (· - ·) (change_value R a s).symm (change_value R b s).symm

lemma change_exists (v : H ℤ Y (k+1)) :
    ∃ w : H R Y (k+1), Reduced v w ∧ ∀ f, Rep v f → Rep w (fun s => (f s : R)) := by
  obtain ⟨a,rfl⟩ := classMap_surjective ℤ Y (k+1) v
  refine ⟨classMap R Y _ (changeCycle R a), ⟨_,⟨a,rfl,fun _ => rfl⟩,
    ⟨changeCycle R a,rfl,change_value R a⟩⟩, ?_⟩
  rintro f ⟨b,hb,hf⟩
  refine ⟨changeCycle R b, change_equal R b a hb, fun s => ?_⟩
  rw [change_value,hf]
end
section
open SingularChains UniversalCoefficientsCohomology
open Bundles.Projective

def quotientIso (n : ℕ) : ComplexProjectiveRing.projectiveSpace n ≅ X ℂ n :=
  TopCat.isoOfHomeo (complexEquiv n)

lemma integralHomology (n k : ℕ) :
    ((∃ i : Fin (n+1), k = 2*i.val) →
      Nonempty (homology ℤ ℤ (X ℂ n) (k : ℤ) ≃ₗ[ℤ] ℤ)) ∧
    ((¬ ∃ i : Fin (n+1), k = 2*i.val) →
      Subsingleton (homology ℤ ℤ (X ℂ n) (k : ℤ))) := by
  let e := ((homologyFunctor ℤ ℤ (k : ℤ)).mapIso (quotientIso n)).toLinearEquiv
  obtain ⟨h₁,h₂⟩ := P202.ComplexProjective.homology n k
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a⟩ := h₁ ⟨i.val,by omega,hi⟩
    exact ⟨e.symm.trans a⟩
  · intro h
    haveI : Subsingleton ((homologyFunctor ℤ ℤ (k : ℤ)).obj (ComplexProjectiveRing.projectiveSpace n)) := ModuleCat.subsingleton_of_isZero (h₂ (by
      rintro ⟨i,hi,hk⟩
      exact h ⟨⟨i,by omega⟩,hk⟩))
    exact e.symm.injective.subsingleton

lemma eval_bijective (A : Type*) [AddCommGroup A] (n k : ℕ) :
    Function.Bijective (evaluation ℤ A (ordinaryComplex ℤ ℤ (X ℂ n)) (k : ℤ)) := by
  let Y := X ℂ n
  let C := ordinaryComplex ℤ ℤ Y
  let j := previousDegree k
  let e := ((homologyFunctor ℤ ℤ j).mapIso (quotientIso n)).toLinearEquiv
  haveI : Module.Free ℤ ((homologyFunctor ℤ ℤ j).obj (ComplexProjectiveRing.projectiveSpace n)) := P202.ComplexProjectiveRing.previousHomology_free n k
  haveI : Module.Free ℤ (C.homology j) := Module.Free.of_equiv e
  let P := AlgebraicExt.resolutionFamily ℤ (C.homology j)
  haveI : Subsingleton (actualExt ℤ A C j) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology j) A
      Module.Projective.of_free P.val P.property 0
  obtain ⟨α,_,_,ex,surj,_⟩ := (P202.UniversalCoefficientsCohomology.all_degrees ℤ A).1 Y k
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,surj⟩
  intro a ha
  obtain ⟨b,rfl⟩ := (ex a).mp ha
  rw [show b = 0 from Subsingleton.elim _ _,map_zero]
end
set_option backward.isDefEq.respectTransparency true in
/-- Only additive coefficient comparison is needed after cup compatibility. -/
lemma coefficients_of_groups.{v}
    (gen : ∀ n (R : Type v) [CommRing R] (i : ℕ), i ≤ n →
      ∀ (a : H ℤ (X ℂ n) (2*i)) (b : H R (X ℂ n) (2*i)),
        Reduced a b → Function.Bijective (fun z : ℤ => z • a) →
        Function.Bijective (fun r : R => r • b))
    (van : ∀ n (R : Type v) [CommRing R] k, (¬ ∃ i : Fin (n+1), k = 2*i.val) →
      ∀ x : H R (X ℂ n) k, x = 0) : coefficientsType.{v} := by
  intro n v C hp R _ D
  letI := C.gradedRing
  letI := D.gradedRing
  obtain ⟨w,hw,he⟩ := change_exists R (Y := X ℂ n) (k := 1) v
  refine ⟨w,he,assemble (R := R) (n := n) (H R (X ℂ n)) (fun i : Fin (n+1) =>
    (DirectSum.of (H R (X ℂ n)) 2 w)^i.val) ?_ (van n R)⟩
  intro i
  obtain ⟨a,b,hab,ha,hb⟩ := reduced_pow C D hw i.val
  have hi : i.val ≤ n := by omega
  obtain ⟨c,hc,ec⟩ := hp i.val hi
  have eq : a = c := DirectSum.of_injective (2*i.val) (ha.symm.trans ec)
  rw [← eq] at hc
  exact ⟨b,gen n R i.val hi a b hab hc,hb⟩
section
universe u v
section
open SingularChains UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology (cycleClass_surjective cycleClass_eq evaluation_formula)
variable {S T : Type*} [CommRing S] [CommRing T]
  (C : CochainComplex (ModuleCat.{u} S) ℤ) (D : CochainComplex (ModuleCat.{v} T) ℤ)
  (e : ∀ i, C.X i ≃+ D.X i)
  (he : ∀ i j x, e j (C.d i j x) = D.d i j (e i x)) (i : ℤ)
include he in
lemma descend :
    ∃ f : C.homology i ≃ D.homology i, ∀ a : Algebraic.cycles C i,
      ∃ b : Algebraic.cycles D i, b.val = e i a.val ∧
        f (cycleClass S C i a) = cycleClass T D i b := by
  let g : Algebraic.cycles C i → Algebraic.cycles D i := fun a =>
    ⟨e i a.val, (he i ((ComplexShape.up ℤ).next i) a.val).symm.trans ((congrArg (e _) a.property).trans (map_zero _))⟩
  have sur : Function.Surjective g := by
    intro b
    obtain ⟨x,hx⟩ := (e i).surjective b.val
    refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
    change C.d i ((ComplexShape.up ℤ).next i) x = 0
    apply (e ((ComplexShape.up ℤ).next i)).injective
    rw [map_zero]
    exact (he _ _ x).trans (by rw [hx]; exact b.property)
  have same (a b : Algebraic.cycles C i) :
      cycleClass S C i a = cycleClass S C i b ↔
      cycleClass T D i (g a) = cycleClass T D i (g b) := by
    unfold cycleClass
    rw [(quotientHomologyEquiv S C i).symm.injective.eq_iff,(quotientHomologyEquiv T D i).symm.injective.eq_iff]
    change Submodule.Quotient.mk (p := Algebraic.cycleBoundaries C i) a =
      Submodule.Quotient.mk b ↔ Submodule.Quotient.mk (p := Algebraic.cycleBoundaries D i) (g a) =
      Submodule.Quotient.mk (g b)
    rw [Submodule.Quotient.eq,Submodule.Quotient.eq]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨e _ x,?_⟩
      exact (he _ _ _).symm.trans ((congrArg (e i) hx).trans (map_sub _ _ _))
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := (e _).surjective y
      refine ⟨x,(e i).injective ?_⟩
      exact (he _ _ _).trans (hy.trans (map_sub (e i) a.val b.val).symm)
  choose rep hr using cycleClass_surjective S C i
  let f := fun x => cycleClass T D i (g (rep x))
  have hf (a) : f (cycleClass S C i a) = cycleClass T D i (g a) :=
    (same _ _).mp (hr _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact (hr x).symm.trans (((same _ _).mpr h).trans (hr y))
    · intro y
      obtain ⟨b,rfl⟩ := cycleClass_surjective T D i y
      obtain ⟨a,rfl⟩ := sur b
      exact ⟨_,hf a⟩
  exact ⟨Equiv.ofBijective f bij,fun a => ⟨g a,rfl,hf a⟩⟩
end
section
open SingularChains UniversalCoefficientsCohomology
variable (R : Type*) [CommRing R] (Y : TopCat.{0})
def singles (S A : Type*) [CommRing S] [AddCommGroup A] [Module S A] (k : ℕ) :=
  (ordinaryCochainsEquiv S A Y k).trans (Finsupp.llift A S S (Simplex Y k)).symm

def compareTerms : ∀ i : ℤ, (ordinaryCochains R R Y).X i ≃+ (ordinaryCochains ℤ R Y).X i
  | .ofNat k => (singles Y R R k).toAddEquiv.trans (singles Y ℤ R k).symm.toAddEquiv
  | .negSucc k =>
    haveI := ModuleCat.subsingleton_of_isZero ((P202.CohomologyPairs.negative R R).1 Y (.negSucc k) (by omega)).1
    haveI := ModuleCat.subsingleton_of_isZero ((P202.CohomologyPairs.negative ℤ R).1 Y (.negSucc k) (by omega)).1
    { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => Subsingleton.elim _ _ }

lemma compare_single (k : ℕ) (a : (ordinaryCochains R R Y).X (k : ℤ)) (s : Simplex Y k) :
    ordinaryCochainsEquiv ℤ R Y k (compareTerms R Y (k : ℤ) a) (Finsupp.single s 1) =
    ordinaryCochainsEquiv R R Y k a (Finsupp.single s 1) :=
  congrFun ((singles Y ℤ R k).apply_symm_apply (singles Y R R k a)) s

lemma singles_d (S A : Type*) [CommRing S] [AddCommGroup A] [Module S A] (k : ℕ)
    (a : (ordinaryCochains S A Y).X (k : ℤ)) (s : Simplex Y (k+1)) :
    ordinaryCochainsEquiv S A Y (k+1) ((ordinaryCochains S A Y).d (k : ℤ) ((k+1 : ℕ) : ℤ) a)
      (Finsupp.single s 1) =
    ordinaryCochainsEquiv S A Y k a (SingularChains.boundary S S Y k (Finsupp.single s 1)) := by
  simpa only [LinearEquiv.symm_apply_apply] using P202.CohomologyPairs.natural_coboundary S A Y k
    (ordinaryCochainsEquiv S A Y k a) (Finsupp.single s 1)

lemma compare_d (i j : ℤ) (x : (ordinaryCochains R R Y).X i) :
    compareTerms R Y j ((ordinaryCochains R R Y).d i j x) =
    (ordinaryCochains ℤ R Y).d i j (compareTerms R Y i x) := by
  by_cases h : (ComplexShape.up ℤ).Rel i j
  · by_cases hi : i < 0
    · haveI := ModuleCat.subsingleton_of_isZero ((P202.CohomologyPairs.negative R R).1 Y i hi).1
      rw [show x = 0 from Subsingleton.elim _ _,map_zero,map_zero,map_zero,map_zero]
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    have hj : j = ((k+1 : ℕ) : ℤ) := by simp at h; omega
    clear h
    subst j
    apply (ordinaryCochainsEquiv ℤ R Y (k+1)).injective
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ Y (k+1))).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne,compare_single,singles_d,
      P202.SingularChains.boundary_single,map_sum,map_zsmul]
  · rw [HomologicalComplex.shape _ _ _ h,HomologicalComplex.shape _ _ _ h]
    exact map_zero (compareTerms R Y j)
end
section
open SingularChains UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology (cycleClass_surjective cycleClass_eq evaluation_formula)
variable (R : Type*) [CommRing R] (n k : ℕ)
abbrev intC (n : ℕ) := ordinaryComplex ℤ ℤ (X ℂ n)
abbrev intZ (n k : ℕ) := Algebraic.cycles (intC n) (k : ℤ)
def chainRep (z : intZ n k) : Chains ℤ (X ℂ n) k :=
  (ordinaryNonnegativeIso ℤ ℤ (X ℂ n) k).hom z.val

lemma pairing :
    ∃ f : H R (X ℂ n) k ≃ ((intC n).homology (k : ℤ) →ₗ[ℤ] R),
    ∀ a g, Rep a g → ∀ z : intZ n k, f a (cycleClass ℤ (intC n) (k : ℤ) z) =
      Finsupp.llift R ℤ R _ g (chainRep n k z) := by
  let Y := X ℂ n
  let C := ordinaryCochains R R Y
  obtain ⟨p,hp⟩ := descend C (ordinaryCochains ℤ R Y) (compareTerms R Y) (compare_d R Y) (k : ℤ)
  refine ⟨p.trans (Equiv.ofBijective _ (eval_bijective R n k)),?_⟩
  rintro _ g ⟨a,rfl,ha⟩ z
  let b : Algebraic.cycles C (k : ℤ) := (C.sc (k : ℤ)).moduleCatCyclesIso.hom a
  have eb : cycleClass R C (k : ℤ) b = C.homologyπ (k : ℤ) a := by
    rw [cycleClass_eq]
    exact congrArg (fun x => C.homologyπ (k : ℤ) x)
      (ConcreteCategory.congr_hom (C.sc (k : ℤ)).moduleCatCyclesIso.hom_inv_id a)
  obtain ⟨d,hd,ed⟩ := hp b
  have hv : ordinaryCochainsEquiv ℤ R Y k d.val = Finsupp.llift R ℤ R _ g := by
    apply (Finsupp.llift R ℤ R _).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext s
    rw [Finsupp.llift_symm_apply,hd,compare_single]
    have hb : b.val = C.iCycles (k : ℤ) a :=
      congrArg (fun f : (C.sc (k : ℤ)).cycles ⟶ (C.sc (k : ℤ)).X₂ => f a)
        (C.sc (k : ℤ)).moduleCatCyclesIso_hom_i
    rw [hb]
    exact ha s
  change evaluation ℤ R (intC n) (k : ℤ) (p (C.homologyπ (k : ℤ) a)) _ = _
  rw [← eb,ed]
  refine (evaluation_formula ℤ R (intC n) (k : ℤ) d z).trans ?_
  rw [← hv]
  change (show (intC n).X (k : ℤ) →ₗ[ℤ] R from d.val) z.val =
    (show (intC n).X (k : ℤ) →ₗ[ℤ] R from d.val)
      ((ordinaryNonnegativeIso ℤ ℤ Y k).inv ((ordinaryNonnegativeIso ℤ ℤ Y k).hom z.val))
  exact congrArg (show (intC n).X (k : ℤ) →ₗ[ℤ] R from d.val)
    (ConcreteCategory.congr_hom (ordinaryNonnegativeIso ℤ ℤ Y k).hom_inv_id z.val).symm

lemma tested {A : Type*} [AddCommGroup A] [Module ℤ A] (e : A ≃ₗ[ℤ] ℤ) :
    Function.Bijective (fun h : A →ₗ[ℤ] R => h (e.symm 1)) := by
  constructor
  · intro a b hab
    ext x
    have hx : e x • e.symm 1 = x := by rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one,e.symm_apply_apply]
    change a (e.symm 1) = b (e.symm 1) at hab
    rw [← hx,map_zsmul,map_zsmul,hab]
  · intro r
    exact ⟨e.toLinearMap.smulRight r,by simp⟩

lemma rep_smul {a : H R (X ℂ n) k} {g} (h : Rep a g) (r : R) :
    Rep (r • a) (r • g) := by
  obtain ⟨x,rfl,hx⟩ := h
  refine ⟨r • x,map_smul _ _ _,?_⟩
  intro s
  unfold cocycleValue
  rw [map_smul,map_smul,LinearMap.smul_apply]
  exact congrArg (r • ·) (hx s)

lemma evaluated_basis (e : (intC n).homology (k : ℤ) ≃ₗ[ℤ] ℤ)
    (z : intZ n k) (hz : cycleClass ℤ (intC n) (k : ℤ) z = e.symm 1)
    {a : H R (X ℂ n) k} {g} (h : Rep a g) :
    Function.Bijective (fun r : R => r • a) ↔
      Function.Bijective (fun r : R => r * Finsupp.llift R ℤ R _ g (chainRep n k z)) := by
  obtain ⟨p,hp⟩ := pairing R n k
  have he := (tested R (A := ↥((intC n).homology (k : ℤ))) e).comp (f := ⇑p) p.bijective
  have eq : ((fun f : (intC n).homology (k : ℤ) →ₗ[ℤ] R => f (e.symm 1)) ∘ p) ∘ (fun r : R => r • a) =
      (fun r : R => r * Finsupp.llift R ℤ R _ g (chainRep n k z)) := by
    funext r
    simp only [Function.comp_apply,← hz,hp _ _ (rep_smul R n k h r),map_smul,LinearMap.smul_apply]
    rfl
  rw [← eq]
  exact (Function.Bijective.of_comp_iff' he _).symm

lemma cast_llift {I : Type} (g : I → ℤ) (c : I →₀ ℤ) :
    Finsupp.llift R ℤ R I (fun s => (g s : R)) c =
      (Finsupp.llift ℤ ℤ ℤ I g c : ℤ) := by
  simp [Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum,zsmul_eq_mul]

lemma outside (h : ¬ ∃ i : Fin (n+1), k = 2*i.val) (x : H R (X ℂ n) k) : x = 0 := by
  obtain ⟨p,_⟩ := pairing R n k
  haveI : Subsingleton ((intC n).homology (k : ℤ)) := (integralHomology n k).2 h
  apply p.injective
  ext t
  rw [show t = 0 from Subsingleton.elim _ _,map_zero,map_zero]
end
open UniversalCoefficientsCohomology in
lemma reduced_gen (n : ℕ) (R : Type*) [CommRing R] (i : ℕ) (hi : i ≤ n)
    (a : H ℤ (X ℂ n) (2*i)) (b : H R (X ℂ n) (2*i))
    (h : Reduced a b) (ha : Function.Bijective (fun r : ℤ => r • a)) :
    Function.Bijective (fun r : R => r • b) := by
  obtain ⟨e⟩ := (integralHomology n (2*i)).1 ⟨⟨i,by omega⟩,rfl⟩
  obtain ⟨z,hz⟩ := P202.UniversalCoefficientsCohomology.cycleClass_surjective ℤ
    (intC n) ((2*i : ℕ) : ℤ) (e.symm 1)
  obtain ⟨g,hg,hb⟩ := h
  have hu := (evaluated_basis ℤ n _ e z hz hg).mp (by
    convert ha using 1
    funext r
    simpa only [Int.cast_id] using (Int.cast_smul_eq_zsmul ℤ r a))
  apply (evaluated_basis R n _ e z hz hb).mpr
  simp only [cast_llift]
  exact IsUnit.isUnit_iff_mulRight_bijective.mp ((IsUnit.isUnit_iff_mulRight_bijective.mpr hu).map (Int.castRingHom R))
theorem coefficients : coefficientsType.{v} :=
  coefficients_of_groups reduced_gen (fun n R _ k => outside R n k)
end
section
open Bundles.Projective RealProjectiveHomology P202.Cohomology.RealProjectiveRing
lemma real_detection (n : ℕ) (a v : H (ZMod 2) (X ℝ n) 1)
    (ha : 0 < n → a ≠ 0)
    (hv : 0 < n → Function.Bijective (fun r : ZMod 2 => r • v)) : a = v := by
  let f := hPullback (ZMod 2) (forward (realEquiv n)) 1
  have hi : Function.Injective f :=
    (ConcreteCategory.bijective_of_isIso
      ((ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) 1).map (forward (realEquiv n)).op)).injective
  apply hi
  by_cases h : 0 < n
  · apply nonzeroCohomologyClassUnique n 1 h
    · exact fun e => ha h (hi (e.trans (map_zero f).symm))
    · intro e
      have hz := hi (e.trans (map_zero f).symm)
      exact zero_ne_one ((hv h).injective (by simp [hz]))
  · exact (modTwoCohomologyAboveDimension n 1 (by omega) _).trans
      (modTwoCohomologyAboveDimension n 1 (by omega) _).symm
end

section
open ComplexProjectiveRing P202.ComplexProjectiveRing
lemma complex_detection (n : ℕ) (a v : H ℤ (X ℂ n) 2)
    (e : P202.ComplexProjective.Space n ≃ₜ Bundles.Projective.Lines ℂ n)
    (C : CohomologyRing ℤ (projectiveSpace n))
    (hv : GeometricGenerator n C (hPullback ℤ (forward e) 2 v))
    (ha : ∀ (h : 1 ≤ n) (F : ComplexFundamentalData 1),
      ComplexProjectiveRing.evaluation 1 2
        (hPullback ℤ (standardInclusion n 1 h) 2 (hPullback ℤ (forward e) 2 a)) F.fundamental = 1) :
    a = v := by
  let p := hPullback ℤ (forward e) 2
  have hi : Function.Injective p :=
    (ConcreteCategory.bijective_of_isIso
      ((ordinaryCohomologyFunctor ℤ ℤ 2).map (forward e).op)).injective
  apply hi
  by_cases h : 1 ≤ n
  · letI := C.gradedRing
    obtain ⟨ι,F,_,b,hι,_,_,hp,_,he⟩ := hv.2.2 1 h
    have eq : ι = standardInclusion n 1 h := by ext x; exact hι x
    subst ι
    rw [pow_one] at hp
    have hb : p v = b := DirectSum.of_injective 2 hp
    rw [← hb] at he
    obtain ⟨z,hz⟩ := (generator_of_restriction_evaluation_one n 1 h (p v) F.fundamental he).surjective (p a)
    have ht := ha h F
    change ComplexProjectiveRing.evaluation 1 2 (hPullback ℤ _ 2 (p a)) F.fundamental = 1 at ht
    change ComplexProjectiveRing.evaluation 1 2 (hPullback ℤ _ 2 (p v)) F.fundamental = 1 at he
    rw [← hz,map_zsmul,map_zsmul,LinearMap.smul_apply,he,zsmul_eq_mul,mul_one,Int.cast_id] at ht
    rw [← hz,ht]; exact one_zsmul (p v)
  · haveI := cohomology_above n 2 (by omega)
    exact Subsingleton.elim _ _
end
section
open SingularChains LocalSystems P202.CupProduct
open Top03Specs.LocalSingular (vertex simplexArrow)
attribute [-instance] AddCommGroup.toIntModule
variable {Y : TopCat.{0}} {R : Type} [CommRing R] {k : ℕ}
  {L : LocalSystems.System.{0,0} ℤ Y} (φ : L ⟶ constant Y (ModuleCat.of ℤ R))

lemma ordinary_rep (a : LocalSystems.Cochain L k) (ha : LocalSystems.coboundary L k a = 0) :
    ∃ v : H R Y k, Rep v (fun s => φ.app ⟨vertex s 0⟩ (a s)) := by
  let g : Simplex Y k → R := fun s => φ.app ⟨vertex s 0⟩ (a s)
  let b := Finsupp.llift R R R _ g
  have hb (s : Simplex Y k) : b (Finsupp.single s 1) = g s := by
    simp [b,Finsupp.llift_apply,Finsupp.lift_apply]
  have closed : delta R Y k b = 0 := by
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R Y (k+1))).ext
    intro s
    change b (SingularChains.boundary R R Y k (Finsupp.single s 1)) = 0
    rw [P202.SingularChains.boundary_single,map_sum]
    have hh := congrFun ha s
    unfold LocalSystems.coboundary at hh
    rw [LinearMap.pi_apply,LinearMap.sum_apply] at hh
    have eq := congrArg (φ.app ⟨vertex s 0⟩).hom hh
    rw [map_sum] at eq
    refine Eq.trans ?_ (eq.trans (map_zero (φ.app ⟨vertex s 0⟩).hom))
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,hb]
    change _ = (φ.app ⟨vertex s 0⟩).hom (((-1 : ℤ)^i.val) • (faceTransport L i s).symm (a (face i s)))
    rw [map_zsmul]
    apply congrArg ((-1 : ℤ)^i.val • ·)
    let u := (Groupoid.isoEquivHom _ _).symm (simplexArrow (SimplexCategory.δ i).op s)
    exact (congrArg (fun f : Fiber L (face i s) ⟶ ModuleCat.of ℤ R => f (a (face i s)))
      (φ.naturality u.inv)).symm
  let x := cycleOfCochain R Y k b closed
  exact ⟨_,x,rfl,fun s => by unfold x; rw [cocycleValue_cycleOfCochain,hb]⟩

lemma rep_rank {d : ℕ} (h : k = d) (a : LocalSystems.Cochain L k)
    (ha : LocalSystems.coboundary L k a = 0) :
    ∃ v : H R Y d, Rep (d := k) (h.symm ▸ v) (fun s => φ.app ⟨vertex s 0⟩ (a s)) := by
  subst d
  exact ordinary_rep φ a ha

open Bundles.Projective EulerSpec
lemma euler_rep {K : Type} [RCLike K] {n d : ℕ} {std : DiskSpec.E d → K}
    (D : Data K R n d std) (a : ThomSpec.cycles ℤ (base (Lines K n)) D.O.system D.V.rank) :
    ∃ v : H R (X K n) d, Rep (d := D.V.rank) (D.rank.symm ▸ v)
      (fun s => D.φ.app ⟨vertex s 0⟩ (a.val.val s)) :=
  rep_rank (Y := X K n) D.φ D.rank a.val.val (congrArg Subtype.val
    (show relativeCoboundary _ _ _ a.val = 0 from a.property))
end

section
open EulerSpec Bundles.Projective ComplexProjectiveRing
open Top03Specs.LocalSingular (vertex)
open P202.ComplexProjectiveRing
attribute [-instance] AddCommGroup.toIntModule

lemma real_matches_of_nonzero {n : ℕ} (D : RealData n) (v : H (ZMod 2) (X ℝ n) 1)
    (hv : 0 < n → Function.Bijective (fun r : ZMod 2 => r • v))
    (hn : 0 < n → ∀ a : ThomSpec.cycles ℤ (base (Lines ℝ n)) D.O.system D.V.rank,
      Submodule.Quotient.mk a = integralEuler D.V D.O D.pos →
      ¬ Rep (R := ZMod 2) (Y := X ℝ n) (d := D.V.rank) 0
        (fun s => D.φ.app ⟨vertex s 0⟩ (a.val.val s))) : Matches D v := by
  intro a ha
  obtain ⟨w,hw⟩ := euler_rep D a
  have he : w = v := real_detection n w v (by
    intro h hz
    subst w
    apply hn h a ha
    have ez (j k : ℕ) (e : j = k) :
        (e ▸ (0 : H (ZMod 2) (X ℝ n) j)) = (0 : H (ZMod 2) (X ℝ n) k) := by
      subst k
      rfl
    rw [ez _ _ D.rank.symm] at hw
    exact hw) hv
  subst w
  exact hw

lemma complex_matches_of_eval {n : ℕ} (D : ComplexData n) (v : H ℤ (X ℂ n) 2)
    (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n)
    (C : CohomologyRing ℤ (projectiveSpace n))
    (hv : GeometricGenerator n C (hPullback ℤ (forward e) 2 v))
    (ht : ∀ (h : 1 ≤ n) (F : ComplexFundamentalData 1)
      (a : ThomSpec.cycles ℤ (base (Lines ℂ n)) D.O.system D.V.rank),
      Submodule.Quotient.mk a = integralEuler D.V D.O D.pos →
      ∀ w : H ℤ (X ℂ n) 2, Rep (d := D.V.rank) (D.rank.symm ▸ w)
        (fun s => D.φ.app ⟨vertex s 0⟩ (a.val.val s)) →
      ComplexProjectiveRing.evaluation 1 2
        (hPullback ℤ (standardInclusion n 1 h) 2 (hPullback ℤ (forward e) 2 w)) F.fundamental = 1) :
    Matches D v := by
  intro a ha
  obtain ⟨w,hw⟩ := euler_rep D a
  have he := complex_detection n w v e C hv (fun h F => ht h F a ha w hw)
  subst w
  exact hw

theorem real_point_matches (D : RealData 0) (v : H (ZMod 2) (X ℝ 0) 1) :
    Matches D v :=
  real_matches_of_nonzero D v (by omega) (by omega)

theorem complex_point_matches (D : ComplexData 0) (v : H ℤ (X ℂ 0) 2) :
    Matches D v := by
  intro a _
  obtain ⟨w,hw⟩ := euler_rep D a
  have hv : ∀ u : H ℤ (X ℂ 0) 2, u = 0 :=
    outside ℤ 0 2 (by rintro ⟨i,hi⟩; omega)
  rw [hv v,← hv w]
  exact hw
end
end JointTopology.ProjectiveRing

end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.ProjectiveRing.DualLine
open Bundles.Projective ProjectiveRingSpec Bundle Topology
open scoped Bundle
variable {K : Type} [RCLike K] {n : ℕ}

def pivot (p : Lines K n) := (domain_cover p).choose
lemma mem_pivot (p : Lines K n) : p ∈ domain (pivot p) := (domain_cover p).choose_spec

lemma rep_ne {i : Fin (n+1)} {p : Lines K n} (h : p ∈ domain i) :
    (rep p).val i ≠ 0 := (line_domain i _).mp (by rw [line_rep]; exact h)

lemma ratio_mul (i j k : Fin (n+1)) (p : Lines K n) (hj : p ∈ domain j) :
    ratio k p j * ratio j p i = ratio k p i := by
  unfold ratio
  rw [div_mul_div_comm,mul_comm ((rep p).val j), mul_div_mul_right _ _ (rep_ne hj)]

def core (K : Type) [RCLike K] (n : ℕ) : VectorBundleCore ℝ (Lines K n) K (Fin (n+1)) where
  baseSet := domain
  isOpen_baseSet := domain_open
  indexAt := pivot
  mem_baseSet_at := mem_pivot
  coordChange i j p := ratio j p i • ContinuousLinearMap.id ℝ K
  coordChange_self i p h v := by
    change ratio i p i * v = v
    rw [ratio,div_self (rep_ne h),one_mul]
  continuousOn_coordChange i j := ((ratio_cont j i).mono Set.inter_subset_right).smul continuousOn_const
  coordChange_comp i j k p h v := by
    change ratio k p j * (ratio j p i * v) = ratio k p i * v
    rw [← mul_assoc,ratio_mul i j k p h.1.2]

def bundle (K : Type) [RCLike K] (n : ℕ) : VBundle ℝ (Lines K n) where
  F := K
  E := (core K n).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup K)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ K)

def sectionCoord (i : Fin (n+1)) (p : Lines K n) (t : K) : (bundle K n).E p :=
  (core K n).coordChange i (pivot p) p t

lemma cont_section (i : Fin (n+1)) :
    Continuous (fun z : Lines K n × K =>
      (⟨z.1,sectionCoord i z.1 z.2⟩ : (bundle K n).Total)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let j := pivot z.1
  let e := (core K n).localTriv j
  refine (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).mpr ?_
  · exact continuousAt_fst.preimage_mem_nhds ((domain_open j).mem_nhds (mem_pivot z.1))
  have he : ContinuousAt (fun w : Lines K n × K => (w.1, ratio j w.1 i * w.2)) z :=
    continuousAt_fst.prodMk (((ratio_cont j i).continuousAt ((domain_open j).mem_nhds
      (mem_pivot z.1))).comp continuousAt_fst |>.mul continuousAt_snd)
  apply he.congr
  filter_upwards with w
  change (w.1, ratio j w.1 i * w.2) =
    (w.1, ratio j w.1 (pivot w.1) * (ratio (pivot w.1) w.1 i * w.2))
  rw [← mul_assoc,ratio_mul i _ j w.1 (mem_pivot w.1)]

def identify (p : Lines K n) : K ≃ₗ[K] (p.space →ₗ[K] K) :=
  let e := (pivot_linear (pivot p) p (mem_pivot p)).choose
  (LinearMap.ringLmapEquivSelf K K K).symm.trans
    (LinearEquiv.arrowCongr e.symm (LinearEquiv.refl K K))

lemma identify_apply (p : Lines K n) (t : K) (v : p.space) :
    identify p t v = t * v.val (pivot p).val := by
  change ((pivot_linear (pivot p) p (mem_pivot p)).choose v) * t = _
  rw [(pivot_linear (pivot p) p (mem_pivot p)).choose_spec,mul_comm]

lemma coord_formula (i : Fin (n+1)) (p : Lines K n) (t : K) (v : p.space) :
    identify p (sectionCoord i p t) v = t * v.val i.val := by
  rw [identify_apply]
  have hv := v.property
  have hp : p.space = Submodule.span K {pad (rep p).val} :=
    (congrArg Bundles.Grass.Plane.space (line_rep p)).symm.trans (line_span (rep p))
  have hv := Submodule.mem_span_singleton.mp ((show p.space ≤ _ from hp.le) hv)
  obtain ⟨a,ha⟩ := hv
  change (ratio (pivot p) p i * t) * v.val _ = _
  rw [← ha]
  simp only [Pi.smul_apply,smul_eq_mul,pad_apply,ratio]
  have hn := rep_ne (mem_pivot p)
  field_simp

def dual (K : Type) [RCLike K] (n : ℕ) : Dual (bundle K n) where
  identify p := (identify p).toAddEquiv
  scalar p t v := by
    change identify p (t • (show K from v)) = _
    rw [RCLike.real_smul_eq_coe_mul, ← smul_eq_mul, map_smul]
    rfl
  coord := sectionCoord
  formula := coord_formula
  cont := cont_section

def coordFrame (i : Fin (n+1)) (p : Lines K n) (h : p ∈ domain i) :
    K ≃L[ℝ] (bundle K n).E p :=
  ((core K n).localTriv i |>.continuousLinearEquivAt ℝ p h).symm

lemma coordFrame_apply (i : Fin (n+1)) (p : Lines K n) (h : p ∈ domain i) (z : K) :
    coordFrame i p h z = (dual K n).coord i p z := by
  have hi : p ∈ ((core K n).localTriv i).baseSet := h
  exact (congrFun (((core K n).localTriv i).symm_continuousLinearEquivAt_eq (R := ℝ) hi) z).trans
    (DFunLike.congr_fun ((core K n).localTriv_symmL (i := i) hi) z)

def realStd : DiskSpec.E 1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique _ _ _)

def complexStd : DiskSpec.E 2 ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z 0 : ℂ) + Complex.I * z 1
    invFun := fun w => WithLp.toLp 2 ![w.re,w.im]
    left_inv := by intro z; ext i; fin_cases i <;> simp
    right_inv := by intro w; apply Complex.ext <;> simp
    map_add' := by intro x y; apply Complex.ext <;> simp
    map_smul' := by intro a x; apply Complex.ext <;> simp }

lemma real_rank (n : ℕ) : (bundle ℝ n).rank = 1 := Module.finrank_self ℝ
lemma complex_rank (n : ℕ) : (bundle ℂ n).rank = 2 := Complex.finrank_real_complex

def adjust {r d : ℕ} (h : r = d) (s : DiskSpec.E d ≃L[ℝ] K) : DiskSpec.E r ≃L[ℝ] K :=
  h.symm ▸ s

lemma adjust_apply {r d : ℕ} (h : r = d) (s : DiskSpec.E d ≃L[ℝ] K) (z : DiskSpec.E r) :
    adjust h s z = s (h ▸ z) := by subst d; rfl

def localChart (K : Type) [RCLike K] {n : ℕ} (i : Fin (n+1)) :
    BOrientationSpec.Chart (bundle K n) :=
  ⟨(core K n).localTriv i, inferInstanceAs (((core K n).localTriv i).IsLinear ℝ)⟩

open BOrientationSpec LinearSignSpec

def standardFrame (s : DiskSpec.E (bundle K n).rank ≃L[ℝ] K)
    (i : Fin (n+1)) (p : Lines K n) (h : p ∈ domain i) : Frame (bundle K n) p :=
  s.trans (coordFrame i p h)

lemma frame_change (s : DiskSpec.E (bundle K n).rank ≃L[ℝ] K)
    (i j : Fin (n+1)) (p : Lines K n) (hi : p ∈ domain i) (hj : p ∈ domain j)
    (x : DiskSpec.E (bundle K n).rank) :
    ((standardFrame s i p hi).trans (standardFrame s j p hj).symm) x =
      s.symm (ratio j p i * s x) := by
  let a := (core K n).localTriv i
  let b := (core K n).localTriv j
  have h : p ∈ a.baseSet ∩ b.baseSet := ⟨hi,hj⟩
  change s.symm (((a.continuousLinearEquivAt ℝ p h.1).symm.trans
    (b.continuousLinearEquivAt ℝ p h.2)) (s x)) = _
  rw [Trivialization.comp_continuousLinearEquivAt_eq_coord_change a b h]
  exact congrArg s.symm ((core K n).localTriv_coordChange_eq i j h (s x))

lemma complex_sign (s : DiskSpec.E (bundle ℂ n).rank ≃L[ℝ] ℂ)
    (i j : Fin (n+1)) (p : Lines ℂ n) (hi : p ∈ domain i) (hj : p ∈ domain j) :
    sign ((standardFrame s i p hi).trans (standardFrame s j p hj).symm) = 1 := by
  let a := (standardFrame s i p hi).trans (standardFrame s j p hj).symm
  let m : ℂ →ₗ[ℂ] ℂ := LinearMap.mul ℂ ℂ (ratio j p i)
  have eq : a.toLinearEquiv.toLinearMap =
      s.symm.toLinearEquiv.toLinearMap ∘ₗ m.restrictScalars ℝ ∘ₗ s.toLinearEquiv.toLinearMap :=
    LinearMap.ext (frame_change s i j p hi hj)
  have hn : 0 ≤ (LinearEquiv.det a.toLinearEquiv).val := by
    rw [LinearEquiv.coe_det,eq]
    change 0 ≤ LinearMap.det (s.symm.toLinearEquiv.toLinearMap ∘ₗ
      m.restrictScalars ℝ ∘ₗ s.symm.toLinearEquiv.symm.toLinearMap)
    rw [LinearMap.det_conj,LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    exact Complex.normSq_nonneg _
  exact ite_eq_left (lt_of_le_of_ne hn (LinearEquiv.det a.toLinearEquiv).ne_zero.symm)
end JointTopology.ProjectiveRing.DualLine
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.ProjectiveRing.DualLine
open CategoryTheory Bundles.Projective ProjectiveRingSpec Bundle Topology BOrientationSpec LinearSignSpec
open scoped Bundle
variable {K : Type} [RCLike K] {n : ℕ}
open LocalSystems

lemma modTwo_unit (e : ℤ ≃ₗ[ℤ] ℤ) (z : ℤ) :
    (e z : ZMod 2) = (z : ZMod 2) := by
  have h : ∀ t : ℤ, e t = t * e 1 := by
    intro t
    simpa only [smul_eq_mul,mul_one] using e.map_smul t (1 : ℤ)
  have hu : IsUnit (e 1) := by
    apply isUnit_iff_exists_inv'.mpr
    exact ⟨e.symm 1,(h _).symm.trans (e.apply_symm_apply _)⟩
  have hc : (e 1 : ZMod 2) = 1 := by
    rcases Int.isUnit_iff.mp hu with he|he <;> rw [he] <;> decide
  rw [h,Int.cast_mul,hc,mul_one]

def modTwoMap {Y : TopCat.{0}} (L : LocalSystems.System.{0,0} ℤ Y)
    (u : ∀ p : Y, L.obj ⟨p⟩ ≃ₗ[ℤ] ℤ) :
    L ⟶ constant Y (ModuleCat.of ℤ (ZMod 2)) where
  app x := ModuleCat.ofHom ((Int.castRingHom (ZMod 2)).toIntLinearMap.comp
    (u x.as).toLinearMap)
  naturality := by
    rintro ⟨x⟩ ⟨y⟩ f
    let e := (L.mapIso ((Groupoid.isoEquivHom _ _).symm f)).toLinearEquiv
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have h := modTwo_unit (((u x).symm.trans e).trans (u y)) (u x a)
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
    exact h

def fixedFrame (s : DiskSpec.E (bundle K n).rank ≃L[ℝ] K) (p : Lines K n) :=
  standardFrame s (pivot p) p (mem_pivot p)

lemma sign_cast {r : ℕ} (e : DiskSpec.E r ≃L[ℝ] DiskSpec.E r) :
    (sign e : ZMod 2) = 1 := by
  unfold sign
  split <;> decide

lemma realData_of_orientation (n : ℕ) (O : BOrientationSpec.Orientation (bundle ℝ n))
    (u : ∀ p : Lines ℝ n, BOrientationSpec.H (bundle ℝ n) p ≃ₗ[ℤ] ℤ)
    (hu : ∀ p (b : Frame (bundle ℝ n) p) g, Oriented ℤ b 1 g →
      (u p g : ZMod 2) = 1) : Nonempty (RealData n) := by
  let s := adjust (real_rank n) realStd
  refine ⟨bundle ℝ n,real_rank n,by rw [real_rank]; decide,dual ℝ n,O,
    modTwoMap (Y := X ℝ n) O.system (fun p => (O.fiber p).symm.trans (u p)),?_⟩
  intro i p hp
  refine ⟨standardFrame s i p hp,fun z => ?_,fun g hg => ?_⟩
  · change coordFrame i p hp (adjust (real_rank n) realStd z) = _
    rw [coordFrame_apply,adjust_apply]
    rfl
  · change (u p ((O.fiber p).symm (O.fiber p g)) : ZMod 2) = 1
    rw [LinearEquiv.symm_apply_apply]
    exact hu p _ g hg

lemma normalized_complex_data (n : ℕ)
    (u : ∀ p : Lines ℂ n, BOrientationSpec.H (bundle ℂ n) p ≃ₗ[ℤ] ℤ)
    (hu : ∀ i p h g, Oriented ℤ
      (standardFrame (adjust (complex_rank n) complexStd) i p h) 1 g → u p g = 1)
    (hc : ∀ (e : Chart (bundle ℂ n)) {x y : Lines ℂ n} (p : Path x y)
      (hx : x ∈ e.val.baseSet) (hy : y ∈ e.val.baseSet),
      (∀ t, p t ∈ e.val.baseSet) → ∀ a d,
      Oriented ℤ (BOrientationSpec.frame _ e x hx) 1 a →
      Oriented ℤ (BOrientationSpec.frame _ e y hy) 1 d → u x a = u y d) :
    Nonempty (ComplexData n) := by
  let O : BOrientationSpec.Orientation (bundle ℂ n) :=
    ⟨constant (X ℂ n) (ModuleCat.of ℤ ℤ),u,hc⟩
  refine ⟨bundle ℂ n,complex_rank n,by rw [complex_rank]; decide,dual ℂ n,O,
    𝟙 (constant (X ℂ n) (ModuleCat.of ℤ ℤ)),?_⟩
  intro i p hp
  refine ⟨standardFrame (adjust (complex_rank n) complexStd) i p hp,fun z => ?_,hu i p hp⟩
  change coordFrame i p hp (adjust (complex_rank n) complexStd z) = _
  rw [coordFrame_apply,adjust_apply]
  rfl

lemma locally_constant_sign {Y : Type} [TopologicalSpace Y] {ι : Type} (U : ι → Set Y)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (B : Set Y) (hb : IsOpen B) (f : Y → ℤ)
    (g : ι → Y → ℤ) (hg : ∀ i, ContinuousOn (g i) (B ∩ U i))
    (he : ∀ i x, x ∈ B ∩ U i → f x = g i x)
    {x y : Y} (p : Path x y) (hp : ∀ t, p t ∈ B) : f x = f y := by
  have h : Continuous (fun t => f (p t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨i,hi⟩ := hc (p t)
    have hm := (hb.inter (ho i)).mem_nhds (show p t ∈ B ∩ U i from ⟨hp t,hi⟩)
    apply ((hg i).continuousAt hm |>.comp (p.continuous.continuousAt (x := t))).congr
    filter_upwards [p.continuous.continuousAt.preimage_mem_nhds hm] with t ht
    exact (he i _ ht).symm
  simpa only [p.source,p.target] using
    (PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) h (x := 0) (y := 1))
end JointTopology.ProjectiveRing.DualLine
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.ProjectiveRing.DualLine
open CategoryTheory Bundles.Projective ProjectiveRingSpec Bundle Topology BOrientationSpec LinearSignSpec
open scoped Bundle
variable {K : Type} [RCLike K] {n : ℕ}

def fiberCoord (s : DiskSpec.E (bundle K n).rank ≃L[ℝ] K) (p : Lines K n) :=
  (BOrientation.basis (bundle K n) (fixedFrame s p)).symm

lemma fiberCoord_apply (s : DiskSpec.E (bundle K n).rank ≃L[ℝ] K) (p : Lines K n)
    (b : Frame (bundle K n) p) (g : BOrientationSpec.H (bundle K n) p)
    (hg : Oriented ℤ b 1 g) :
    fiberCoord s p g = sign (b.trans (fixedFrame s p).symm) := by
  unfold fiberCoord
  rw [LinearEquiv.symm_apply_eq,BOrientation.basis_apply]
  exact BOrientation.transition _ _ _ _ _ _ hg (BOrientation.oriented _ _)

theorem realData (n : ℕ) : Nonempty (RealData n) := by
  obtain ⟨O⟩ := BOrientation.assembly (bundle ℝ n)
  let s := adjust (real_rank n) realStd
  apply realData_of_orientation n O (fiberCoord s)
  intro p b g hg
  rw [fiberCoord_apply s p b g hg,sign_cast]

section
variable (s : DiskSpec.E (bundle ℂ n).rank ≃L[ℝ] ℂ)

lemma normalized (i : Fin (n+1)) (p : Lines ℂ n) (h : p ∈ domain i) g
    (hg : Oriented ℤ (standardFrame s i p h) 1 g) : fiberCoord s p g = 1 := by
  rw [fiberCoord_apply s p _ _ hg]
  exact complex_sign s i (pivot p) p h (mem_pivot p)

lemma coord_sign (i : Fin (n+1)) (p : Lines ℂ n) (h : p ∈ domain i)
    (b : Frame (bundle ℂ n) p) g (hg : Oriented ℤ b 1 g) :
    fiberCoord s p g = sign (b.trans (standardFrame s i p h).symm) := by
  let t := standardFrame s i p h
  have ht := BOrientation.oriented (bundle ℂ n) t
  rw [BOrientation.transition _ _ b t _ _ hg ht,map_zsmul, normalized s i p h _ ht,
    zsmul_eq_mul,mul_one,Int.cast_id]

variable (e : Chart (bundle ℂ n))

def compareChart (i : Fin (n+1)) (p : Lines ℂ n) :=
  (BOrientation.matrix (bundle ℂ n) e (localChart ℂ i) p).trans
    ((BOrientationSpec.model (bundle ℂ n)).trans s.symm)

lemma compareChart_eq (i : Fin (n+1)) (p : Lines ℂ n)
    (h : p ∈ e.val.baseSet ∩ domain i) :
    compareChart s e i p = (BOrientationSpec.frame _ e p h.1).trans
      (standardFrame s i p h.2).symm := by
  unfold compareChart
  rw [BOrientation.matrix_eq _ _ _ (x := p) h]
  apply ContinuousLinearEquiv.ext
  funext z
  let m := BOrientationSpec.model (bundle ℂ n)
  let t := (coordFrame i p h.2).symm (BOrientationSpec.frame _ e p h.1 z)
  change s.symm (m (m.symm t)) = s.symm t
  rw [ContinuousLinearEquiv.apply_symm_apply]

lemma compareChart_cont (i : Fin (n+1)) :
    ContinuousOn (fun p => sign (compareChart s e i p)) (e.val.baseSet ∩ domain i) := by
  apply BOrientation.sign_cont
  rw [continuousOn_clm_apply]
  intro z
  have h := BOrientation.matrix_cont (bundle ℂ n) e (localChart ℂ i)
  rw [continuousOn_clm_apply] at h
  exact ((BOrientationSpec.model (bundle ℂ n)).trans s.symm).continuous.comp_continuousOn (h z)

lemma path_sign {x y : Lines ℂ n} (p : Path x y) (hx : x ∈ e.val.baseSet)
    (hy : y ∈ e.val.baseSet) (hp : ∀ t, p t ∈ e.val.baseSet) (a d)
    (ha : Oriented ℤ (BOrientationSpec.frame _ e x hx) 1 a)
    (hd : Oriented ℤ (BOrientationSpec.frame _ e y hy) 1 d) :
    fiberCoord s x a = fiberCoord s y d := by
  classical
  let f := fun w : Lines ℂ n => if h : w ∈ e.val.baseSet then
    sign ((BOrientationSpec.frame _ e w h).trans (fixedFrame s w).symm) else 0
  have hf (w) (h : w ∈ e.val.baseSet) (g)
      (hg : Oriented ℤ (BOrientationSpec.frame _ e w h) 1 g) :
      f w = fiberCoord s w g := by
    rw [fiberCoord_apply s w _ _ hg]
    exact dite_eq_left h
  rw [← hf x hx a ha,← hf y hy d hd]
  apply locally_constant_sign domain domain_open domain_cover e.val.baseSet e.val.open_baseSet f
    (fun i w => sign (compareChart s e i w)) (compareChart_cont s e) _ p hp
  intro i w hw
  have hb := BOrientation.oriented (bundle ℂ n) (BOrientationSpec.frame _ e w hw.1)
  rw [compareChart_eq s e i w hw,hf w hw.1 _ hb,coord_sign s i w hw.2 _ _ hb]
end

theorem complexData (n : ℕ) : Nonempty (ComplexData n) :=
  let s := adjust (complex_rank n) complexStd
  normalized_complex_data n (fiberCoord s) (normalized s) (path_sign s)
end JointTopology.ProjectiveRing.DualLine
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.ProjectiveRing.DualLine
open CategoryTheory Bundles.Projective ProjectiveRingSpec Bundle Topology BOrientationSpec LinearSignSpec
open scoped Bundle
variable {K : Type} [RCLike K] {n m : ℕ}

def inc (K : Type) [RCLike K] {n m : ℕ} (h : n ≤ m) : C(Lines K n, Lines K m) :=
  ⟨inclusion h, (Bundles.Grass.Schubert.embedding_plane K 1 (m+1)).continuous_iff.mpr
    (Bundles.Grass.Schubert.embedding_plane K 1 (n+1)).continuous⟩

def restrictDual (h : 1 ≤ n) {V : VBundle ℝ (Lines K n)} (D : Dual V) :
    LineValueSpec.Dual (V.pullback (inc K h)) where
  identify p := D.identify (inc K h p)
  scalar p := D.scalar (inc K h p)
  coord i p := D.coord (i.castLE (Nat.succ_le_succ h)) (inc K h p)
  formula i p := D.formula (i.castLE (Nat.succ_le_succ h)) (inc K h p)
  cont i := by
    let f := inc K h
    apply (inducing_pullbackTotalSpaceEmbedding V.F V.E (f : Lines K 1 → Lines K n)).continuous_iff.mpr
    exact continuous_fst.prodMk ((D.cont (i.castLE (Nat.succ_le_succ h))).comp
      (f.continuous.prodMap continuous_id))

def axis (K : Type) [RCLike K] : Lines K 1 :=
  line (Bundles.Projective.insert 0 (fun _ => 0))

def axisPoint (z : K) : NZ K 1 :=
  ⟨LineValueSpec.affineVector z,fun e => one_ne_zero (congrFun e 0)⟩

lemma axis_zero : line (axisPoint (0 : K)) = axis K := by
  apply congrArg line
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [axisPoint,LineValueSpec.affineVector,Bundles.Projective.insert]

lemma axis_domain : axis K ∈ domain 0 := by
  rw [← axis_zero,line_domain]
  exact one_ne_zero

lemma axis_inc_domain (h : 1 ≤ n) : inc K h (axis K) ∈ domain 0 := by
  obtain ⟨v,hv,hn⟩ := axis_domain (K := K)
  exact ⟨v,hv,hn⟩

open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
def axisChart {d : ℕ} (s : DiskSpec.E d ≃L[ℝ] K) :
    DiskSpec.punctured d ⟶ localPair (Lines K 1) (axis K) where
  map := TopCat.ofHom ⟨fun x => line (axisPoint (s x)), by
    apply line_quotient.continuous.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact s.continuous⟩
  mapsTo := by
    intro z hz he
    change line (axisPoint (s z)) = axis K at he
    rw [← axis_zero] at he
    obtain ⟨a,ha⟩ := (line_eq _ _).mp he
    have e : a.val * 0 = s z := congrFun ha 1
    rw [mul_zero] at e
    exact hz (s.injective (e.symm.trans s.map_zero.symm))
end JointTopology.ProjectiveRing.DualLine
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.ProjectiveRing.DualLine
open CategoryTheory Bundles.Projective ProjectiveRingSpec Bundle Topology BOrientationSpec LinearSignSpec
open LocalSystems ThomSpec EulerSpec P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex postcompose)
attribute [-instance] AddCommGroup.toIntModule

section
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  {A : System.{0,0} ℤ Y} {B : System.{0,0} ℤ Z}
  (f : C(Y,Z)) (η : A ≅ LocalSystems.pullback (TopCat.ofHom f) B)
def baseMap : base Y ⟶ base Z := ⟨TopCat.ofHom f,fun _ h => h.elim⟩

lemma pulls_all {n : ℕ} {c : localH ℤ (base Y) A n} {d : localH ℤ (base Z) B n}
    (h : EulerLawsSpec.pulls f (B := B) η rfl c d)
    (b : cycles ℤ (base Z) B n) (hb : Submodule.Quotient.mk b = d) :
    ∃ a : cycles ℤ (base Y) A n, Submodule.Quotient.mk a = c ∧
      a.val.val = pull (TopCat.ofHom f) (K := B) η.inv n b.val.val := by
  let T := fun k => relativePull (baseMap f) (L := A) (K := B) η.inv k
  have comm (k) (v : RelativeCochain (base Z) B k) :
      relativeCoboundary (base Y) A k (T k v) =
      T (k+1) (relativeCoboundary (base Z) B k v) :=
    (((Compare.pairs (base Y) A k).2 (Q := base Z) (B := B) (baseMap f)).2 η.inv).1 v
  have closed : T n b.val ∈ cycles ℤ (base Y) A n := by
    change relativeCoboundary _ _ _ _ = 0
    rw [comm,show relativeCoboundary _ _ _ b.val = 0 from b.property,map_zero]
  refine ⟨⟨_,closed⟩,?_,rfl⟩
  obtain ⟨a,b',ha,hb',he⟩ := h
  have ea : a.val = T n b'.val := Subtype.ext he
  rw [← ha]
  apply (Submodule.Quotient.eq _).mpr
  have diff := (Submodule.Quotient.eq _).mp (hb.trans hb'.symm)
  change b.val - b'.val ∈ boundaries ℤ (base Z) B n at diff
  change T n b.val - a.val ∈ boundaries ℤ (base Y) A n
  rw [ea,← map_sub]
  cases n with
  | zero =>
    change b.val - b'.val = 0 at diff
    rw [diff,map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨v,hv⟩ := diff
    exact ⟨T k v,(comm k v).trans (congrArg (T (k+1)) hv)⟩

def restrictCoeff {R : Type} [CommRing R] (φ : B ⟶ constant (TopCat.of Z) (ModuleCat.of ℤ R)) :
    A ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ R) :=
  η.hom ≫ Functor.whiskerLeft (FundamentalGroupoid.map f) φ

lemma restrictCoeff_apply {R : Type} [CommRing R]
    (φ : B ⟶ constant (TopCat.of Z) (ModuleCat.of ℤ R)) (n : ℕ)
    (b : LocalSystems.Cochain (X := TopCat.of Z) B n)
    (s : P202Specs.SingularChains.Simplex (TopCat.of Y) n) :
    (restrictCoeff f (B := B) η φ).app ⟨vertex s 0⟩
      (pull (TopCat.ofHom f) (K := B) η.inv n b s) =
    φ.app ⟨vertex (postcompose (TopCat.ofHom f) s) 0⟩ (b (postcompose (TopCat.ofHom f) s)) := by
  let x := FundamentalGroupoid.mk (vertex s 0)
  let w := b (postcompose (TopCat.ofHom f) s)
  exact congrArg (φ.app ⟨f x.as⟩) (ConcreteCategory.congr_hom (η.app x).inv_hom_id w)
end

section
open DiskSpec BundleOrientationSpec
variable {K R : Type} [RCLike K] [CommRing R] {n d : ℕ}
lemma oriented_map {k : ℕ} {W : Type} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (b : E k ≃L[ℝ] W) (g : relativeHomology ℤ ℤ (DiskSpec.punctured k) k)
    (hg : Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E k)) 1 g) :
    Oriented ℤ b 1 ((relativeHomologyFunctor ℤ ℤ k).map (induced b) g) := by
  have hi : induced (ContinuousLinearEquiv.refl ℝ (E k)) = 𝟙 _ := by apply PairMap.ext; rfl
  rw [DLinearSign.oriented_eq ℤ _ _ hg,DLinearSign.framed,hi,CategoryTheory.Functor.map_id,
    Units.val_one,one_smul]
  have h := DLinearSign.oriented ℤ b 1
  rw [Units.val_one,one_smul] at h
  exact h

lemma line_evaluation (nat : EulerLawsSpec.naturalType.{0,0}) (h : 1 ≤ n)
    (std : E d ≃L[ℝ] K) (D : Data K R n d std)
    (val : LineValueSpec.Value (D.V.pullback (inc K h)) R (adjust D.rank std))
    (g : relativeHomology ℤ ℤ (DiskSpec.punctured D.V.rank) D.V.rank)
    (hg : Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E D.V.rank)) 1 g)
    (c : P202Specs.SingularChains.Chains ℤ (X K 1) D.V.rank)
    (z : ((P202Specs.RelativeSingularChains.ordinary ℤ ℤ (base (Lines K 1))).sc (D.V.rank : ℤ)).g.hom.ker)
    (hc : coords (base (Lines K 1)) D.V.rank z.val = Submodule.Quotient.mk c)
    (hz : (relativeHomologyFunctor ℤ ℤ D.V.rank).map (LineValueSpec.localize (axis K))
        (cycleValue _ (D.V.rank : ℤ) z) =
      (relativeHomologyFunctor ℤ ℤ D.V.rank).map (axisChart (adjust D.rank std)) g)
    (w : cycles ℤ (base (Lines K n)) D.O.system D.V.rank)
    (hw : Submodule.Quotient.mk w = integralEuler D.V D.O D.pos) :
    Compare.evaluate (X K 1) (ModuleCat.of ℤ R) D.V.rank
      (fun s => D.φ.app ⟨vertex (postcompose (TopCat.ofHom (inc K h)) s) 0⟩
        (w.val.val (postcompose (TopCat.ofHom (inc K h)) s))) c = (1 : R) := by
  let f := inc K h
  let V := D.V.pullback f
  let r := adjust D.rank std
  obtain ⟨O⟩ := BOrientation.assembly V
  let a := fun x => ContinuousLinearEquiv.refl ℝ (D.V.E (f x))
  obtain ⟨η,hη,hp,_⟩ := nat V O D.V D.O f a
    (Pullback.continuous_lift D.V.F D.V.E (f : Lines K 1 → Lines K n)) rfl D.pos ℤ
  obtain ⟨v,hv,ev⟩ := pulls_all f (B := D.O.system) η hp w hw
  obtain ⟨b,hb,hb'⟩ := D.normalized 0 _ (axis_inc_domain h)
  let ψ := restrictCoeff f (B := D.O.system) η D.φ
  have he : (fun s => ψ.app ⟨vertex s 0⟩ (v.val.val s)) =
      (fun s => D.φ.app ⟨vertex (postcompose (TopCat.ofHom f) s) 0⟩
        (w.val.val (postcompose (TopCat.ofHom f) s))) := by
    rw [ev]
    exact funext (restrictCoeff_apply f (B := D.O.system) η D.φ _ _)
  rw [← he]
  refine val (restrictDual h D.dual) D.pos O (axis K) (axisChart r) ?_ (fun t => line_span _)
    b ?_ g hg ψ ?_ c z hc hz v hv
  · change line (axisPoint (r 0)) = _
    rw [map_zero,axis_zero]
  · intro t
    exact (hb t).trans (congrArg (D.dual.coord 0 (inc K h (axis K))) (adjust_apply D.rank std t).symm)
  · let y := (relativeHomologyFunctor ℤ ℤ D.V.rank).map (induced b) g
    change D.φ.app ⟨f (axis K)⟩ (η.hom.app ⟨axis K⟩ (O.fiber (axis K) y)) = _
    rw [hη]
    have eid : induced (a (axis K)) = 𝟙 _ := by apply PairMap.ext; rfl
    unfold ThomClassSpec.homologyMap
    rw [eid]
    have eq : (relativeHomologyFunctor ℤ ℤ D.V.rank).map (𝟙 (P202Specs.LocalOrientation.localPair (D.V.E (f (axis K))) 0)) y = y :=
      ConcreteCategory.congr_hom ((relativeHomologyFunctor ℤ ℤ D.V.rank).map_id _) y
    change D.φ.app ⟨f (axis K)⟩ (D.O.fiber (f (axis K)) ((relativeHomologyFunctor ℤ ℤ D.V.rank).map (𝟙 (P202Specs.LocalOrientation.localPair (D.V.E (f (axis K))) 0)) y)) = _
    rw [eq]
    exact hb' y (oriented_map b g hg)
end
end JointTopology.ProjectiveRing.DualLine
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.ProjectiveRing.DualLine
open CategoryTheory Bundles.Projective ProjectiveRingSpec Bundle Topology
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open HomologicalComplex
variable {K : Type} [RCLike K]

lemma offAxis (p : Lines K 1) : p ≠ axis K ↔ p ∈ domain 1 := by
  constructor
  · intro hp
    by_contra h
    obtain ⟨i,hi⟩ := domain_cover p
    fin_cases i
    · apply hp
      have e : affine 0 p = 0 := by
        have hz : (rep p).val 1 = 0 := by
          by_contra ne
          apply h
          rw [← line_rep p,line_domain]
          exact ne
        funext j
        fin_cases j
        change (rep p).val 1 / (rep p).val 0 = 0
        rw [hz,zero_div]
      exact (insert_affine 0 p hi).symm.trans (by rw [e]; rfl)
    · exact h hi
  · rintro h rfl
    rw [← axis_zero,line_domain] at h
    exact h rfl

def axisComplement (K : Type) [RCLike K] :
    (localPair (Lines K 1) (axis K)).sub ≃ₜ (Fin 1 → K) where
  toFun p := affine 1 p.val
  invFun v := ⟨line (Bundles.Projective.insert 1 v),
    (offAxis _).mpr ((line_domain _ _).mpr (by rw [insert_i]; exact one_ne_zero))⟩
  left_inv p := Subtype.ext (insert_affine 1 p.val ((offAxis _).mp p.property))
  right_inv v := by
    funext j
    change ratio 1 (line (Bundles.Projective.insert 1 v)) _ = _
    rw [ratio_line,insert_i,insert_other,div_one]
  continuous_toFun := by
    apply continuous_pi
    intro j
    exact (ratio_cont 1 ((1 : Fin 2).succAbove j)).comp_continuous continuous_subtype_val
      (fun p => (offAxis _).mp p.property)
  continuous_invFun := (line_quotient.continuous.comp (insert_cont 1)).subtype_mk _

lemma onto_local (P : Pair.{0}) [ContractibleSpace P.sub] (n : ℤ) :
    Function.Surjective (homologyMap (projection (ordinaryFunctor ℤ ℤ) P) n) := by
  let hs := HomologicalComplex.shortExact_of_degreewise_shortExact
    (sequence (ordinaryFunctor ℤ ℤ) P) (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  obtain ⟨x,⟨H⟩⟩ := id_nullhomotopic P.sub
  let g : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ x)
  let F := homologyFunctor ℤ ℤ (n-1)
  have hi : F.map P.inclusion ≫ F.map g = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp,← F.map_id]
    exact (P202.PrismHomotopy.homology ℤ ℤ
      (show TopCat.Homotopy (P.inclusion ≫ g) (𝟙 P.sub) from H.symm) (n-1)).1
  have : Mono (F.map P.inclusion) := mono_of_mono_fac hi
  have hr : (ComplexShape.down ℤ).Rel n (n-1) := by simp
  apply (ModuleCat.epi_iff_surjective _).mp
  apply (hs.homology_exact₃ n (n-1) hr).epi_f
  apply (cancel_mono (F.map P.inclusion)).mp
  rw [CategoryTheory.Limits.zero_comp]
  exact hs.δ_comp n (n-1) hr

open P202Specs.UniversalCoefficientsCohomology BundleOrientationSpec EulerSpec
open P202.UniversalCoefficientsCohomology (cycleClass_surjective cycleClass_map)

lemma rel_coords (P : Pair.{0}) (k : ℕ) (a : (ordinaryComplex ℤ ℤ P.space).X (k : ℤ)) :
    coords P k ((projection (ordinaryFunctor ℤ ℤ) P).f (k : ℤ) a) =
      Submodule.Quotient.mk ((ordinaryNonnegativeIso ℤ ℤ P.space k).hom a) := by
  unfold coords
  rw [LinearEquiv.trans_apply]
  have h := ConcreteCategory.congr_hom (P202.RelativeSingularChains.ordinary_degree ℤ ℤ P k) a
  exact (congrArg (chainQuotientEquiv ℤ ℤ P k) h).trans
    (P202.CohomologyPairs.chainQuotientEquiv_projection ℤ P k _)

lemma cycleClass_val (P : Pair.{0}) (k : ℕ) (a : Algebraic.cycles (ordinary ℤ ℤ P) (k : ℤ)) :
    cycleClass ℤ (ordinary ℤ ℤ P) (k : ℤ) a = cycleValue _ (k : ℤ) a := by
  unfold cycleClass cycleValue quotientHomologyEquiv
  rw [LinearEquiv.symm_trans_apply]
  rfl

lemma project_cycle (k : ℕ) (a : Algebraic.cycles (ordinaryComplex ℤ ℤ (X K 1)) (k : ℤ)) :
    ∃ z : ((ordinary ℤ ℤ (base (Lines K 1))).sc (k : ℤ)).g.hom.ker,
      coords (base (Lines K 1)) k z.val =
        Submodule.Quotient.mk ((ordinaryNonnegativeIso ℤ ℤ (X K 1) k).hom a.val) ∧
      (relativeHomologyFunctor ℤ ℤ k).map (LineValueSpec.localize (axis K))
          (cycleValue _ (k : ℤ) z) =
        homologyMap (projection (ordinaryFunctor ℤ ℤ) (localPair (Lines K 1) (axis K))) (k : ℤ)
          (cycleClass ℤ _ (k : ℤ) a) := by
  let P := base (Lines K 1)
  let Q := localPair (Lines K 1) (axis K)
  let f := LineValueSpec.localize (axis K)
  let C := ordinaryFunctor ℤ ℤ
  let z := Algebraic.cyclesMap (projection C P) (k : ℤ) a
  refine ⟨z,rel_coords P k a.val,?_⟩
  change homologyMap (relativeMap C f) (k : ℤ) (cycleValue (ordinary ℤ ℤ P) _ z) = _
  rw [← cycleClass_val P,← cycleClass_map]
  have e : homologyMap (projection C P) (k : ℤ) ≫ homologyMap (relativeMap C f) (k : ℤ) =
      homologyMap (projection C Q) (k : ℤ) := by
    rw [← homologyMap_comp,projection_map]
    change homologyMap (C.map (𝟙 _) ≫ projection C Q) _ = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp]
  exact ConcreteCategory.congr_hom e (cycleClass ℤ _ (k : ℤ) a)

lemma abs_boundary {Y : TopCat.{0}} (k : ℕ)
    (a : Algebraic.cycles (ordinaryComplex ℤ ℤ Y) ((k+1 : ℕ) : ℤ)) :
    P202Specs.SingularChains.boundary ℤ ℤ Y k
      ((ordinaryNonnegativeIso ℤ ℤ Y (k+1)).hom a.val) = 0 := by
  have ha : (ordinaryComplex ℤ ℤ Y).d ((k+1 : ℕ) : ℤ) (k : ℤ) a.val = 0 := by
    have hh := a.property
    change (ordinaryComplex ℤ ℤ Y).d _ ((ComplexShape.down ℤ).next ((k+1 : ℕ) : ℤ)) a.val = 0 at hh
    rwa [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((k+1 : ℕ) : ℤ) (k : ℤ) by simp)] at hh
  have e := ConcreteCategory.congr_hom (P202.SingularChains.ordinary_boundary ℤ ℤ Y k)
    ((ordinaryNonnegativeIso ℤ ℤ Y (k+1)).hom a.val)
  simp only [ModuleCat.comp_apply,Iso.hom_inv_id_apply,ha,map_zero] at e
  exact e.symm

open P202Specs.CupProduct
open Top03Specs.LocalSingular (postcompose)
attribute [-instance] AddCommGroup.toIntModule
lemma eval_zero {R : Type} [CommRing R] {Y Z : TopCat.{0}} (f : Y ⟶ Z) (k : ℕ)
    (g : Simplex Z (k+1) → R) (hg : Rep (Y := Z) (d := k+1) 0 g)
    (c : Chains ℤ Y (k+1)) (hc : P202Specs.SingularChains.boundary ℤ ℤ Y k c = 0) :
    Compare.evaluate Y (ModuleCat.of ℤ R) (k+1) (fun s => g (postcompose f s)) c = 0 := by
  obtain ⟨a,ha,ea⟩ := hg
  obtain ⟨b,hb⟩ := (P202.CupProduct.homologyπ_eq_zero_iff_positive R Z k a).mp ha
  let u : Chains ℤ Y k →ₗ[ℤ] R := Finsupp.llift R ℤ ℤ _
    (fun s => b (Finsupp.single (postcompose f s) 1))
  have hu (s : Simplex Y k) : u (Finsupp.single s 1) =
      b (Finsupp.single (postcompose f s) 1) := by
    simp [u,Finsupp.llift_apply,Finsupp.lift_apply]
  have e : Compare.evaluate Y (ModuleCat.of ℤ R) (k+1) (fun s => g (postcompose f s)) =
      u.comp (P202Specs.SingularChains.boundary ℤ ℤ Y k) := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ Y (k+1))).ext
    intro s
    change Finsupp.llift R ℤ ℤ _ (fun s : Simplex Y (k+1) => g (postcompose f s))
      (Finsupp.single s 1) = u (P202Specs.SingularChains.boundary ℤ ℤ Y k (Finsupp.single s 1))
    simp only [Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,one_smul]
    rw [← ea,← hb]
    change b (P202Specs.SingularChains.boundary R R Z k (Finsupp.single (postcompose f s) 1)) = _
    simp only [P202.SingularChains.boundary_single,map_sum,map_zsmul,hu]
    rfl
  rw [e]
  exact (congrArg u hc).trans (map_zero u)

lemma eval_zero_pos {R : Type} [CommRing R] {Y Z : TopCat.{0}} (f : Y ⟶ Z)
    (k : ℕ) (hk : 0 < k) (g : Simplex Z k → R) (hg : Rep (Y := Z) (d := k) 0 g)
    (a : Algebraic.cycles (ordinaryComplex ℤ ℤ Y) (k : ℤ)) :
    Compare.evaluate Y (ModuleCat.of ℤ R) k (fun s => g (postcompose f s))
      ((ordinaryNonnegativeIso ℤ ℤ Y k).hom a.val) = 0 := by
  cases k with
  | zero => omega
  | succ k => exact eval_zero f k g hg _ (abs_boundary k a)

lemma axis_lift (k : ℕ) (y : relativeHomology ℤ ℤ (localPair (Lines K 1) (axis K)) k) :
    ∃ a : Algebraic.cycles (ordinaryComplex ℤ ℤ (X K 1)) (k : ℤ),
    ∃ z : ((ordinary ℤ ℤ (base (Lines K 1))).sc (k : ℤ)).g.hom.ker,
      coords (base (Lines K 1)) k z.val =
        Submodule.Quotient.mk ((ordinaryNonnegativeIso ℤ ℤ (X K 1) k).hom a.val) ∧
      (relativeHomologyFunctor ℤ ℤ k).map (LineValueSpec.localize (axis K))
          (cycleValue _ (k : ℤ) z) = y := by
  let P := localPair (Lines K 1) (axis K)
  have : ContractibleSpace P.sub := (axisComplement K).contractibleSpace
  obtain ⟨x,hx⟩ := onto_local P k y
  obtain ⟨a,rfl⟩ := cycleClass_surjective ℤ (ordinaryComplex ℤ ℤ (X K 1)) (k : ℤ) x
  obtain ⟨z,he,hy⟩ := project_cycle (K := K) k a
  exact ⟨a,z,he,hy.trans hx⟩
end JointTopology.ProjectiveRing.DualLine
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
namespace JointTopology.ProjectiveRing.DualLine
open CategoryTheory Bundles.Projective ProjectiveRingSpec DiskSpec LinearSignSpec
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open Top03Specs.LocalSingular (vertex postcompose)
attribute [-instance] AddCommGroup.toIntModule

lemma real_match (nat : EulerLawsSpec.naturalType.{0,0}) (lineVal : LineValueSpec.realType)
    {n : ℕ} (D : RealData n) (v : P202Specs.CupProduct.H (ZMod 2) (X ℝ n) 1)
    (hv : 0 < n → Function.Bijective (fun r : ZMod 2 => r • v)) : Matches D v := by
  apply real_matches_of_nonzero D v hv
  intro hn w hw hz
  let f := TopCat.ofHom (inc ℝ hn)
  let r := adjust D.rank realStd
  let b := ContinuousLinearEquiv.refl ℝ (E D.V.rank)
  obtain ⟨g,⟨hg,_⟩,_⟩ := DLinearSign.generators ℤ _ _ b 1
  obtain ⟨a,z,hc,hl⟩ := axis_lift (K := ℝ) D.V.rank
    ((relativeHomologyFunctor ℤ ℤ D.V.rank).map (axisChart r) g)
  have h1 := line_evaluation nat hn realStd D (lineVal _ _) g hg _ z hc hl w hw
  have h0 := eval_zero_pos (R := ZMod 2) f D.V.rank D.pos
    (fun s => D.φ.app ⟨vertex s 0⟩ (w.val.val s)) hz a
  exact zero_ne_one (h0.symm.trans h1)
end JointTopology.ProjectiveRing.DualLine
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
namespace JointTopology.ProjectiveRing.DualLine
open CategoryTheory Bundles.Projective ProjectiveRingSpec DiskSpec LinearSignSpec
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.CupProduct P202Specs.CohomologyPairs P202Specs.UniversalCoefficientsCohomology
open Top03Specs.LocalSingular (vertex postcompose)

lemma pull_rep {Y Z : TopCat.{0}} (f : Y ⟶ Z) (k : ℕ)
    (v : H ℤ Z k) (g : Simplex Z k → ℤ) (h : Rep v g) :
    Rep (hPullback ℤ f k v) (fun s => g (postcompose f s)) := by
  obtain ⟨a,rfl,ha⟩ := h
  refine ⟨_,(P202.CupProduct.hPullback_homologyπ ℤ f k a).symm,?_⟩
  intro s
  rw [P202.CupProduct.cocycleValue_pullback]
  change cocycleValue ℤ Z k a (((chainMap ℤ ℤ f).f k).hom (Finsupp.single s 1)) = _
  rw [P202.SingularChains.chainMap_single]
  exact ha _

lemma evaluation_rep {Y : TopCat.{0}} (k : ℕ) (v : H ℤ Y k)
    (g : Simplex Y k → ℤ) (h : Rep v g) (a : Algebraic.cycles (ordinaryComplex ℤ ℤ Y) (k : ℤ)) :
    evaluation ℤ ℤ (ordinaryComplex ℤ ℤ Y) (k : ℤ) v
      (cycleClass ℤ _ (k : ℤ) a) =
    Compare.evaluate Y (ModuleCat.of ℤ ℤ) k g ((ordinaryNonnegativeIso ℤ ℤ Y k).hom a.val) := by
  obtain ⟨b,rfl,hb⟩ := h
  let C := ordinaryComplex ℤ ℤ Y
  let z := (C.sc (k : ℤ)).moduleCatCyclesIso.inv a
  have hz : C.iCycles (k : ℤ) z = a.val :=
    congrArg (fun f => f a) (C.sc (k : ℤ)).moduleCatCyclesIso_inv_iCycles
  have hv : cocycleValue ℤ Y k b = Finsupp.llift ℤ ℤ ℤ _ g := by
    apply (Finsupp.llift ℤ ℤ ℤ _).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact funext hb
  rw [P202.UniversalCoefficientsCohomology.cycleClass_eq]
  refine (P202.ComplexProjectiveRing.evaluation_homologyπ C (k : ℤ) b z).trans ?_
  rw [hz]
  let t : C.X (k : ℤ) →ₗ[ℤ] ℤ := (ordinaryCochains ℤ ℤ Y).iCycles (k : ℤ) b
  change t a.val = Finsupp.llift ℤ ℤ ℤ _ g _
  rw [← hv]
  exact congrArg t (ConcreteCategory.congr_hom (ordinaryNonnegativeIso ℤ ℤ Y k).hom_inv_id a.val).symm

lemma nat_eval {Y Z : TopCat.{0}} (f : Y ⟶ Z) (k : ℕ) (v : H ℤ Z k)
    (z : homology ℤ ℤ Y k) :
    evaluation ℤ ℤ (ordinaryComplex ℤ ℤ Y) (k : ℤ) (hPullback ℤ f k v) z =
      evaluation ℤ ℤ (ordinaryComplex ℤ ℤ Z) (k : ℤ) v ((homologyFunctor ℤ ℤ k).map f z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ
    ((ordinaryFunctor ℤ ℤ).map f) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (k : ℤ) v z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

open P202Specs.ComplexProjectiveRing (absoluteToRelative ComplexFundamentalData)
open P202.ComplexProjectiveRing (standardInclusion)
open P202.UniversalCoefficientsCohomology (cycleClass_surjective)
open P202Specs.LocalOrientation (localPair)
attribute [-instance] AddCommGroup.toIntModule

/-- Evaluate a restricted class on any cycle which is locally positive in
the chart [1:z]. Keeping the degree variable allows transport along the
rank equality before comparing to the fixed projective fundamental class. -/
def LinePairing {n k : ℕ} (h : 1 ≤ n) (s : E k ≃L[ℝ] ℂ) (w : H ℤ (X ℂ n) k) : Prop :=
  ∀ (y : homology ℤ ℤ (X ℂ 1) k) (g : relativeHomology ℤ ℤ (DiskSpec.punctured k) k),
    Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E k)) 1 g →
    absoluteToRelative (localPair (Lines ℂ 1) (axis ℂ)) k y =
      (relativeHomologyFunctor ℤ ℤ k).map (axisChart s) g →
    evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (X ℂ 1)) (k : ℤ)
      (hPullback ℤ (TopCat.ofHom (inc ℂ h)) k w) y = 1

lemma complexStd_coords {k : ℕ} (hk : k = 2) (z : E k) :
    (adjust hk complexStd z).re = z ⟨0,by omega⟩ ∧
    (adjust hk complexStd z).im = z ⟨1,by omega⟩ := by
  subst k
  change ((z 0 : ℂ) + Complex.I * z 1).re = z 0 ∧ ((z 0 : ℂ) + Complex.I * z 1).im = z 1
  simp

lemma linePairing_rank {n k : ℕ} {h : 1 ≤ n} (hk : k = 2) (w : H ℤ (X ℂ n) 2) :
    LinePairing h (adjust hk complexStd) (hk.symm ▸ w) → LinePairing h complexStd w := by
  subst k
  exact id

open EulerSpec in
lemma euler_line_pairing {n : ℕ} (h : 1 ≤ n) (D : ComplexData n)
    (a : ThomSpec.cycles ℤ (base (Lines ℂ n)) D.O.system D.V.rank)
    (ha : Submodule.Quotient.mk a = integralEuler D.V D.O D.pos)
    (w : H ℤ (X ℂ n) 2) (hw : Rep (d := D.V.rank) (D.rank.symm ▸ w)
      (fun s => D.φ.app ⟨vertex s 0⟩ (a.val.val s))) :
    LinePairing h complexStd w := by
  apply linePairing_rank D.rank w
  intro y g hg hy
  obtain ⟨c,rfl⟩ := cycleClass_surjective ℤ (ordinaryComplex ℤ ℤ (X ℂ 1)) (D.V.rank : ℤ) y
  obtain ⟨z,hc,hz⟩ := project_cycle (K := ℂ) D.V.rank c
  have val := LineValue.complex (D.V.pullback (inc ℂ h)) (adjust D.rank complexStd)
    D.rank (complexStd_coords D.rank)
  have hr := pull_rep (TopCat.ofHom (inc ℂ h)) D.V.rank _ _ hw
  refine (evaluation_rep _ _ _ hr c).trans ?_
  exact line_evaluation EulerLaws.natural h complexStd D val g hg _ z hc (hz.trans hy) a ha

/-- The two ways to restrict to the projective line give the same
integral pairing, using the complex orientation on both charts. -/
lemma restriction_value {n : ℕ} (h : 1 ≤ n) (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n)
    (he : ComplexMap n e) (F : ComplexFundamentalData 1) (w : H ℤ (X ℂ n) 2)
    (hw : LinePairing h complexStd w) :
    P202Specs.ComplexProjectiveRing.evaluation 1 2
      (hPullback ℤ (standardInclusion n 1 h) 2 (hPullback ℤ (forward e) 2 w)) F.fundamental = 1 := by
  have hp : (axis ℂ).space =
      Submodule.span ℂ {pad (n := 1) (LineValueSpec.affineVector (0 : ℂ))} := by
    rw [← axis_zero]
    exact line_span _
  obtain ⟨y,g,hg,hy,hi⟩ := ProjectiveLineTransport.transport h e he F (inc ℂ h)
    (fun _ => rfl) (axis ℂ) hp (axisChart complexStd) (fun z => line_span _)
  have hv := hw y g hg hy
  rw [nat_eval] at hv
  refine (nat_eval (standardInclusion n 1 h) 2 _ F.fundamental).trans
    ((nat_eval (forward e) 2 w _).trans ?_)
  rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp]
  exact (congrArg (evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (X ℂ n)) 2 w) hi.symm).trans hv

end JointTopology.ProjectiveRing.DualLine
end

namespace JointTopology.ProjectiveRing
open ProjectiveRingSpec

theorem realEuler : realEulerType :=
  fun n => ⟨DualLine.realData n, DualLine.real_match EulerLaws.natural LineValue.real⟩

theorem complexEuler : complexEulerType := by
  intro n
  refine ⟨DualLine.complexData n, ?_⟩
  intro D v e he C hv
  apply complex_matches_of_eval D v e C hv
  intro h F a ha w hw
  exact DualLine.restriction_value h e he F w (DualLine.euler_line_pairing h D a ha w hw)

end JointTopology.ProjectiveRing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs P202Specs.CupProduct P202Specs.CohomologyPairs
open scoped DirectSum
namespace JointTopology.ProjectiveRing
open ProjectiveRingSpec Bundles.Projective SingularChains

open RealProjectiveHomology in
lemma realChartAgreement {n : ℕ} (G : Geometry ℝ n n)
    (e : Space n ≃ₜ Lines ℝ n) (he : RealMap n e)
    (i : Fin (n+1)) (x : SpheresDisks.sphere n) (hx : x.val i ≠ 0) :
    let p := e (quotientMap n x)
    p ∈ (G.chart i).source ∧
      (G.chart i p).val = G.coords (fun j => x.val (i.succAbove j) / x.val i) := by
  let v := pad (n := n) (fun j => x.val j)
  have hv : v ∈ (e (quotientMap n x)).space := by
    rw [he]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hi : v i.val ≠ 0 := (pad_apply (n := n) (fun j => x.val j) i).trans_ne hx
  constructor
  · rw [G.source]
    exact ⟨v,hv,hi⟩
  · rw [G.formula _ _ v hv hi]
    simp only [v,pad_apply]

open ComplexProjectiveRing RelativeSingularChains LocalOrientation DiskSpec LinearSignSpec in
/-- At the distinguished point the ordered local generator is positive in
the last smooth chart. Its coordinate order agrees with the complex atlas. -/
lemma smoothPositive {n : ℕ} (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n)
    (he : ComplexMap n e) (F : ComplexFundamentalData n) :
    ∃ (G : Geometry ℂ n (n*2)) (o : DetData.LocalSigns G.model),
      (∀ i p, o.sign (G.chart i) (G.smooth i) p = true) ∧
      ∃ A : DiskSpec.punctured (2*n) ⟶ localPair (P202.ComplexProjective.Space n) (projectiveOrigin n),
        (∀ z : E (2*n), let p := e (A.map z)
          p ∈ (G.chart (Fin.last n)).source ∧
          ∀ j : Fin n, (G.chart (Fin.last n) p).val (finProdFinEquiv (j,0)) =
            z ⟨2*j.val, by omega⟩ ∧
            (G.chart (Fin.last n) p).val (finProdFinEquiv (j,1)) =
            z ⟨2*j.val+1, by omega⟩) ∧
        ∃ g, Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E (2*n))) 1 g ∧
          (relativeHomologyFunctor ℤ ℤ (2*n : ℕ)).map A g =
            F.orientation.val (projectiveOrigin n) := by
  obtain ⟨G,hG,o,ho⟩ := exists_complexGeometry n
  obtain ⟨A,hA,hg⟩ := positive n F
  refine ⟨G,o,ho,A,?_,hg⟩
  intro z
  rw [hA]
  let v : Fin n → ℂ := fun j => (z ⟨2*j.val, by omega⟩ : ℂ) +
    Complex.I * z ⟨2*j.val+1, by omega⟩
  obtain ⟨hp,hc⟩ := chartAgreement G e he v
  refine ⟨hp,fun j => ?_⟩
  rw [hc,(hG v j).1,(hG v j).2]
  simp [v]

open ComplexProjectiveRing P202.ComplexProjectiveRing in
/-- Evaluate a top power directly on the fundamental class transported
to the space of lines, removing the self-inclusion in GeometricGenerator. -/
lemma complexTopEvaluation (μ : NaturalCohomologyRing.{0,0} ℤ) (n : ℕ)
    (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n) (v : H ℤ (X ℂ n) 2)
    (hg : GeometricGenerator n (μ.ring _) (hPullback ℤ (forward e) 2 v)) :
    letI := (μ.ring (X ℂ n)).gradedRing
    ∀ b : H ℤ (X ℂ n) (2*n), (DirectSum.of _ 2 v)^n = DirectSum.of _ (2*n) b →
    ∃ F : ComplexFundamentalData n,
      UniversalCoefficientsCohomology.evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (X ℂ n))
        ((2*n : ℕ) : ℤ) b ((homologyFunctor ℤ ℤ ((2*n : ℕ) : ℤ)).map
          (forward e) F.fundamental) = 1 := by
  let _ := (μ.ring (projectiveSpace n)).gradedRing
  let _ := (μ.ring (projectiveSpace n)).algebra
  let _ := (μ.ring (X ℂ n)).gradedRing
  let _ := (μ.ring (X ℂ n)).algebra
  intro b hb
  obtain ⟨ι,F,_,c,hι,_,_,hc,_,he⟩ := hg.2.2 n le_rfl
  have hi : ι = standardInclusion n n le_rfl := by ext x; exact hι x
  have hid : hPullback ℤ ι (2*n) c = c := by
    rw [hi,standardInclusion_self]
    exact ConcreteCategory.congr_hom
      ((ordinaryCohomologyFunctor ℤ ℤ ((2*n : ℕ) : ℤ)).map_id (Opposite.op (projectiveSpace n))) c
  have hbc : hPullback ℤ (forward e) (2*n) b = c := by
    apply DirectSum.of_injective (2*n)
    rw [← μ.pullback_homogeneous,← hb,map_pow,μ.pullback_homogeneous,hc]
  rw [hid] at he
  refine ⟨F,(DualLine.nat_eval (forward e) (2*n) b F.fundamental).symm.trans ?_⟩
  rw [hbc]
  exact he

open RealProjectiveRing in
/-- With the standard identification, the polynomial variable is the
normalized Euler class and its top power pairs to one on the space of lines. -/
theorem realEulerPower (μ : NaturalCohomologyRing.{0,0} (ZMod 2)) (n : ℕ) :
    letI := (μ.ring (X ℝ n)).gradedRing
    letI := (μ.ring (X ℝ n)).algebra
    ∃ (v : H (ZMod 2) (X ℝ n) 1)
      (a : TruncatedPolynomial (ZMod 2) n ≃ₐ[ZMod 2] HStar (ZMod 2) (X ℝ n))
      (F : FundamentalData n),
      a (variableClass (ZMod 2) n) = DirectSum.of _ 1 v ∧
      (∀ D : RealData n, Matches D v) ∧
      kronecker _ n (cupPower (μ.ring _) v n)
        ((homologyFunctor (ZMod 2) (ZMod 2) (n : ℤ)).map (forward (realEquiv n)) F.fundamental) = 1 := by
  let _ := (μ.ring (X ℝ n)).gradedRing
  let _ := (μ.ring (X ℝ n)).algebra
  let e := realEquiv n
  obtain ⟨v,a,ha,_,hg,F,hF⟩ := real μ n e (fun x => unitLine_span (K := ℝ) (n := n) x)
  refine ⟨v,a,F,ha,fun D => (realEuler n).2 D v ?_,?_⟩
  · intro hn
    have h := hg 1 hn
    rwa [P202.Cohomology.RealProjectiveRing.cupPower_one] at h
  · have h := P202.UniversalCoefficientsCohomology.evaluation_natural (ZMod 2) (ZMod 2) (ZMod 2)
      ((ordinaryFunctor (ZMod 2) (ZMod 2)).map (forward e))
      (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (n : ℤ) (cupPower (μ.ring _) v n) F.fundamental
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    exact h.symm.trans hF

open ComplexProjectiveRing in
/-- The integral Euler generator and top pairing for the standard complex
projective model, including the zeroth power for the point. -/
theorem complexEulerPower (μ : NaturalCohomologyRing.{0,0} ℤ) (n : ℕ) :
    letI := (μ.ring (X ℂ n)).gradedRing
    ∃ (v : H ℤ (X ℂ n) 2) (a : truncatedPolynomial n ≃+* HStar ℤ (X ℂ n))
      (b : H ℤ (X ℂ n) (2*n)) (F : ComplexFundamentalData n),
      a (polynomialClass n Polynomial.X) = DirectSum.of _ 2 v ∧
      (∀ D : ComplexData n, Matches D v) ∧
      (DirectSum.of _ 2 v)^n = DirectSum.of _ (2*n) b ∧
      UniversalCoefficientsCohomology.evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (X ℂ n))
        ((2*n : ℕ) : ℤ) b ((homologyFunctor ℤ ℤ ((2*n : ℕ) : ℤ)).map
          (forward (complexEquiv n)) F.fundamental) = 1 := by
  let _ := (μ.ring (X ℂ n)).gradedRing
  let e := complexEquiv n
  have he : ComplexMap n e := fun x => line_span x
  obtain ⟨v,a,hg,ha,_,hp⟩ := complex μ n e he
  obtain ⟨b,_,hb⟩ := hp n le_rfl
  obtain ⟨F,hF⟩ := complexTopEvaluation μ n e v hg b hb
  exact ⟨v,a,b,F,ha,fun D => (complexEuler n).2 D v e he _ hg,hb,hF⟩

end JointTopology.ProjectiveRing
end
