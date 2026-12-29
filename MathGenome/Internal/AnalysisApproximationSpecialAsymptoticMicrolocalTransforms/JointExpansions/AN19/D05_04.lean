import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PresentedCoherence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.StrictGenerators
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SolutionComplex
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HorizontalFrames
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology Opposite
universe u
namespace JointExpansions.AN19.Connection
open Horizontal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
  (C : Cover X)

def localModule (U : Opens X) : ModuleCat (Scalars (OperatorSpec.operatorSheaf O) U) :=
  letI := Module.compHom ↥(sectionGroup O C U) (representation O C U)
  ModuleCat.of (OperatorSpec.operators O U) ↥(sectionGroup O C U)

def restriction {V U : Opens X} (i : V ⟶ U) (s : sectionGroup O C U) :
    sectionGroup O C V :=
  ⟨Horizontal.res O C i s.val, ((action O C U).2 V i s.val s.property).1⟩

def pres : PresheafOfModules (OperatorSpec.operatorSheaf O).obj where
  obj U := localModule O C U.unop
  map {U V} i := ModuleCat.ofHom (X := localModule O C U.unop)
    (Y := (ModuleCat.restrictScalars ((OperatorSpec.operatorSheaf O).obj.map i).hom).obj
      (localModule O C V.unop)) {
    toFun := restriction O C i.unop
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

lemma glue {ι : Type u} (U : ι → Opens X) (s : ∀ j, sectionGroup O C (U j))
    (hc : ∀ i j, restriction O C ((U i).infLELeft (U j)) (s i) =
      restriction O C ((U i).infLERight (U j)) (s j)) :
    ∃! t : sectionGroup O C (iSup U), ∀ i, restriction O C (Opens.leSupr U i) t = s i := by
  choose j hj using fun x : ↥(iSup U) => Opens.mem_iSup.mp x.property
  let a : Data O C (iSup U) := fun b x => (s (j x)).val b ⟨x.val,hj x⟩
  have eq (b : C.I) (x : ↥(iSup U)) (k : ι) (m : x.val ∈ U k) :
      a b x = (s k).val b ⟨x.val,m⟩ := by
    exact congrArg (fun t : sectionGroup O C (U (j x) ⊓ U k) =>
      t.val b ⟨x.val,hj x,m⟩) (hc (j x) k)
  have ha : Horizontal.Sections O C (iSup U) a := by
    constructor
    · intro b x h k
      obtain ⟨W,m,f,e⟩ := (s (j x)).property.1 b ⟨x.val,hj x⟩ h k
      refine ⟨W ⊓ U (j x),⟨m,hj x⟩,O.ring.obj.map (W.infLELeft _).op f,?_⟩
      intro y hy my
      rw [eq b y (j x) my.2, TopCat.Presheaf.germ_res_apply]
      exact e ⟨y.val,my.2⟩ hy my.1
    · intro b c x
      exact (s (j x)).property.2 b c ⟨x.val,hj x⟩
  refine ⟨⟨a,ha⟩,?_,?_⟩
  · intro i
    apply Subtype.ext
    funext b x
    exact eq b (Opens.leSupr U i x) i x.property
  · intro t ht
    apply Subtype.ext
    funext b x
    exact congrArg (fun v : sectionGroup O C (U (j x)) => v.val b ⟨x.val,hj x⟩) (ht (j x))

def sheaf : Modules (OperatorSpec.operatorSheaf O) where
  val := pres O C
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
      (X := X) (pres O C).presheaf).mpr
    intro ι U s hc
    exact glue O C U s hc

theorem realizes : Realizes O C (sheaf O C) := by
  refine ⟨fun U => (sectionGroup O C U).subtype,?_,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  intro U
  refine ⟨fun _ _ h => Subtype.ext h,?_⟩
  ext s
  exact ⟨by rintro ⟨t,rfl⟩; exact t.property,fun h => ⟨⟨s,h⟩,rfl⟩⟩

theorem leftModule : moduleType.{u} := by
  intro X B O D
  obtain ⟨V,F,h,l⟩ := reduction D
  let R : Reduction D := ⟨V,F,h,l⟩
  exact ⟨R,sheaf O (cover D R),realizes O _⟩

variable (D : LocalConnection B) (R : Reduction D) (b : Bundle D)

def change (i j x : X) : Cn (D.rank j) →ₗ[ℂ] Cn (D.rank i) :=
  (R.F i ((D.chart i).val x)).symm.toLinearMap.comp
    ((D.tr i j x).comp (R.F j ((D.chart j).val x)).toLinearMap)

lemma expand {n : ℕ} (v : Cn n) : (∑ l, v l • (Pi.single l 1 : Cn n)) = v := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

include b in
lemma product (i j k x : X) (hi : x ∈ R.V i) (hj : x ∈ R.V j) (hk : x ∈ R.V k)
    (p : Fin (D.rank i)) (q : Fin (D.rank k)) :
    entry D R.F i k x p q = ∑ l, entry D R.F i j x p l * entry D R.F j k x l q := by
  let v : Cn (D.rank k) := Pi.single q 1
  have e : change D R i j x (change D R j k x v) = change D R i k x v := by
    simp only [change,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      b.2 i j k x ((R.valid i).2.1 hi) ((R.valid j).2.1 hj) ((R.valid k).2.1 hk)]
  change change D R i k x v p = _
  rw [← e, ← expand (change D R j k x v), map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

def basis (b : Bundle D) (i : X) (q : Fin (D.rank i)) : sectionGroup O (cover D R) (R.V i) := by
  let a : Data O (cover D R) (R.V i) :=
    fun j x _ p => Solution.cg O x.val (entry D R.F j i x.val p q)
  refine ⟨a,?_⟩
  change Horizontal.Sections O (cover D R) (R.V i) a
  constructor
  · intro j x h p
    obtain ⟨W,sub,opn,m⟩ := mem_nhds_iff.mp (R.lc j i x.val h x.property)
    let V : Opens X := ⟨W,opn⟩
    refine ⟨V,m,O.ring.obj.map (homOfLE le_top).op (OperatorSpec.constant O (entry D R.F j i x.val p q)),?_⟩
    intro y hy my
    change Solution.cg O y.val (entry D R.F j i y.val p q) = _
    rw [show entry D R.F j i y.val = entry D R.F j i x.val from sub my, TopCat.Presheaf.germ_res_apply]
    rfl
  · intro j k x h g p
    change Solution.cg O x.val (entry D R.F j i x.val p q) =
      ∑ l, Solution.cg O x.val (entry D R.F j k x.val p l) *
        Solution.cg O x.val (entry D R.F k i x.val l q)
    rw [product D R b j k i x.val h g x.property, map_sum]
    simp only [map_mul]

abbrev model := sheaf O (cover D R)
variable {U : Opens X} {i : X}

def coord (h : U ≤ R.V i) (x : U) (p : Fin (D.rank i)) :
    FourVolumes.AN05.Sections (model O D R) U →+ OperatorSpec.Germ O x.val where
  toFun s := (show sectionGroup O (cover D R) U from s).val i x ⟨h x.property⟩ p
  map_zero' := rfl
  map_add' _ _ := rfl

lemma extCoord (h : U ≤ R.V i) (s t : FourVolumes.AN05.Sections (model O D R) U)
    (e : ∀ x p, coord O D R h x p s = coord O D R h x p t) : s = t := by
  apply Subtype.ext
  funext j x g k
  rw [s.property.2 j i x g.down (h x.property),t.property.2 j i x g.down (h x.property)]
  exact Finset.sum_congr rfl fun p _ => congrArg (_ * ·) (e x p)

lemma represent (h : U ≤ R.V i) (s : FourVolumes.AN05.Sections (model O D R) U) (p : Fin (D.rank i)) :
    ∃ a : Scalars O.ring U, ∀ x : U, coord O D R h x p s = Solution.germ O x a := by
  let t : sectionGroup O (cover D R) U := s
  choose W m f e using fun x : U => t.property.1 i x (h x.property) p
  let V (x : U) := U ⊓ W x
  let j (x : U) : V x ⟶ U := U.infLELeft (W x)
  let a (x : U) := O.ring.obj.map (U.infLERight (W x)).op (f x)
  have coverU : U ≤ iSup V := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hx,m ⟨x,hx⟩⟩
  have eq (x : U) (y : X) (hy : y ∈ V x) :
      TopCat.Presheaf.germ O.ring.obj (V x) y hy (a x) =
        coord O D R h ⟨y,hy.1⟩ p s := by
    unfold a
    rw [TopCat.Presheaf.germ_res_apply]
    exact (e x ⟨y,hy.1⟩ (h hy.1) hy.2).symm
  have compat : TopCat.Presheaf.IsCompatible O.ring.obj V a := by
    intro x y
    apply TopCat.Presheaf.section_ext O.ring
    intro z hz
    exact (TopCat.Presheaf.germ_res_apply O.ring.obj ((V x).infLELeft (V y)) z hz (a x)).trans
      ((eq x z hz.1).trans ((eq y z hz.2).symm.trans
        (TopCat.Presheaf.germ_res_apply O.ring.obj ((V x).infLERight (V y)) z hz (a y)).symm))
  obtain ⟨u,hu,-⟩ := TopCat.Sheaf.existsUnique_gluing' O.ring V U j coverU a compat
  refine ⟨u,fun x => ?_⟩
  have ex := eq x x.val ⟨x.property,m x⟩
  rw [← hu x,TopCat.Presheaf.germ_res_apply] at ex
  exact ex.symm

lemma combination (h : U ≤ R.V i) (b : Bundle D)
    (a : Fin (D.rank i) → Scalars (OperatorSpec.operatorSheaf O) U)
    (x : U) (p : Fin (D.rank i)) :
    coord O D R h x p (familyMap (model O D R) (basis O D R b i) h a) =
      (show OperatorSpec.operators O U from a p).val x 1 := by
  change coord O D R h x p (∑ q, a q • restrict (model O D R) h (basis O D R b i q)) = _
  rw [map_sum,Finset.sum_eq_single p]
  · change (show OperatorSpec.operators O U from a p).val x
      (Solution.cg O x.val (entry D R.F i i x.val p p)) = _
    simp [entry,b.1 i x.val ((R.valid i).2.1 (h x.property))]
  · intro q _ ne
    change (show OperatorSpec.operators O U from a q).val x
      (Solution.cg O x.val (entry D R.F i i x.val p q)) = 0
    simp [entry,b.1 i x.val ((R.valid i).2.1 (h x.property)), Ne.symm ne]
  · simp

lemma orderZero (h : U ≤ R.V i) (b : Bundle D) (s : FourVolumes.AN05.Sections (model O D R) U) :
    ∃ a : Fin (D.rank i) → Scalars (OperatorSpec.operatorSheaf O) U,
      (∀ p, a p ∈ OperatorSpec.filtration O U 0) ∧
      familyMap (model O D R) (basis O D R b i) h a = s := by
  choose f hf using represent O D R h s
  have sub := h.trans ((R.valid i).2.1.trans (D.inside i))
  choose P hp using fun p => Symbols.scalarSym O (D.chart i) sub (f p)
  refine ⟨fun p => (P p).val,fun p => (P p).property,?_⟩
  apply extCoord O D R h
  intro x p
  rw [combination, hf]
  change (P p).val.val x 1 = _
  rw [(hp p).1 x]
  exact mul_one _

lemma generators (b : Bundle D) (i : X) :
    generates (model O D R) (basis O D R b i) := by
  intro V h t x hx
  obtain ⟨a,_,e⟩ := orderZero O D R h b t
  exact ⟨V,le_rfl,hx,a,e⟩

theorem finiteGeneration (b : Bundle D) : locallyFG (model O D R) :=
  fun x => ⟨R.V x,(R.valid x).1,D.rank x,basis O D R b x,generators O D R b x⟩

open FiltrationSpec AnalyticSpec

def pieces (b : Bundle D) (i : X) : Pieces O (model O D R) :=
  generatedPieces O (fun _ => 0) (basis O D R b i)

lemma good (b : Bundle D) (i : X) : goodOn O (pieces O D R b i) (R.V i) :=
  (generatedGood O (model O D R) (fun _ => 0) _ (generators O D R b i)).1

lemma memPiece (b : Bundle D) (h : U ≤ R.V i) (k : ℤ)
    (s : FourVolumes.AN05.Sections (model O D R) U) :
    s ∈ pieces O D R b i U k ↔ 0 ≤ k ∨ s = 0 := by
  constructor
  · intro hs
    exact or_iff_not_imp_left.mpr fun hk =>
      StrictProof.low 0 (fun _ => le_rfl) (lt_of_not_ge hk) s hs
  rintro (hk|rfl)
  · obtain ⟨a,ha,e⟩ := orderZero O D R h b s
    intro x
    refine ⟨U,le_rfl,h,x.property,a,?_,e⟩
    apply StrictProof.up hk
    exact fun j => by simpa using ha j
  · exact StrictProof.zeroGen h

lemma annihilates (b : Bundle D) (h : U ≤ R.V i) (x : U) (d : ℕ)
    (P : OperatorSpec.filtration O U d) (hd : 0 < d ∨ D.rank i = 0) :
    annihilatesGradedAt O (pieces O D R b i) x d P := by
  intro V v m k s hs
  refine ⟨V,le_rfl,m,?_⟩
  apply (memPiece O D R b (v.trans h) _ _).mpr
  rcases hd with hd|hd
  · rcases (memPiece O D R b (v.trans h) _ _).mp hs with hk|rfl
    · left; omega
    · right
      rw [smul_zero, StrictProof.rz]
  · right
    apply extCoord O D R (v.trans h)
    intro _ p
    exact False.elim (by have := p.isLt; omega)

lemma killsOne (b : Bundle D) (h : U ≤ R.V i) (x : U)
    (P : OperatorSpec.filtration O U (↑(0 : ℕ))) (p : Fin (D.rank i))
    (hp : annihilatesGradedAt O (pieces O D R b i) x 0 P) :
    P.val.val x 1 = 0 := by
  let s := restrict (model O D R) h (basis O D R b i p)
  obtain ⟨W,w,m,e⟩ := hp U le_rfl x.property 0 s
    ((memPiece O D R b h 0 s).mpr (Or.inl le_rfl))
  have z := ((memPiece O D R b (w.trans h) _ _).mp e).resolve_left (by decide)
  have t := congrArg (coord O D R (w.trans h) ⟨x.val,m⟩ p) z
  rw [map_zero] at t
  change P.val.val x (Solution.cg O x.val (entry D R.F i i x.val p p)) = 0 at t
  simpa [entry,b.1 i x.val ((R.valid i).2.1 (h x.property))] using t

lemma zeroSection (b : Bundle D) (hr : D.rank i ≠ 0) {n : ℕ} (e : coordinateChart B n)
    (x : chartDomain e) (hx : x.val ∈ R.V i) :
    (x,0) ∈ characteristicSet O (pieces O D R b i) e (R.V i) := by
  refine ⟨hx,?_⟩
  intro W w m d P hp
  let V := chartDomain e ⊓ W
  have hv : x.val ∈ V := ⟨x.property,m⟩
  cases d with
  | zero =>
    have z := killsOne O D R b w ⟨x.val,m⟩ P ⟨0,Nat.pos_of_ne_zero hr⟩ hp
    refine ⟨V,hv,inf_le_left,inf_le_right,1,0,?_,?_,?_⟩
    · intro y; simp
    · rw [map_one (TopCat.Presheaf.germ O.ring.obj V x.val hv).hom,
        map_zero (TopCat.Presheaf.germ O.ring.obj V x.val hv).hom]
      exact z
    · simp
  | succ d =>
    refine ⟨V,hv,inf_le_left,inf_le_right,0,0,?_,?_,?_⟩
    · intro y; simp [cotangentPairing]
    · rw [map_zero (TopCat.Presheaf.germ O.ring.obj V x.val hv).hom,map_zero]
    · simp

theorem characteristic (b : Bundle D) (F : Pieces O (model O D R)) (U : Opens X)
    (hf : goodOn O F U) {n : ℕ} (e : coordinateChart B n) :
    characteristicSet O F e U = {z | z.1.val ∈ U ∧ D.rank z.1.val ≠ 0 ∧ z.2 = 0} := by
  ext ⟨x,ζ⟩
  change _ ↔ x.val ∈ U ∧ D.rank x.val ≠ 0 ∧ ζ = 0
  by_cases hu : x.val ∈ U
  · have hx := (R.valid x.val).1
    rw [CharProof.independent hf (good O D R b x.val) x ζ hu hx]
    constructor
    · intro H
      let V := R.V x.val ⊓ chartDomain e
      have v : V ≤ R.V x.val := inf_le_left
      have ve : V ≤ chartDomain e := inf_le_right
      let y : V := ⟨x.val,hx,x.property⟩
      have test := (CharProof.testIff x ζ y.property v ve).mp H V le_rfl y.property
      refine ⟨hu,?_,?_⟩
      · intro hr
        obtain ⟨P,_,hp⟩ := Symbols.scalarSym O e ve 1
        have z := test 0 P (annihilates O D R b v y 0 P (Or.inr hr))
        rw [hp,map_one] at z
        exact one_ne_zero z
      · funext j
        obtain ⟨P,_,_,_,hp⟩ := Symbols.coordSym O e ve j
        have z := test 1 P (annihilates O D R b v y 1 P (Or.inl Nat.one_pos))
        exact (hp _ ζ).symm.trans z
    · rintro ⟨_,hr,rfl⟩
      exact zeroSection O D R b hr e x hx
  · exact ⟨fun H => (hu H.1).elim, fun H => (hu H.1).elim⟩


open Columns OperatorSpec MvPolynomial
attribute [local instance] holomorphicCommRing
set_option maxHeartbeats 1400000
variable {n : ℕ} (e : coordinateChart B n)

lemma corrected (h : U ≤ chartDomain e) (j : Fin n) :
    ∃ P : operators O U, Has O e 1 P (MvPolynomial.X j) ∧ ∀ x : U, P.val x 1 = 0 := by
  have pureX : pureDeg O 1 (MvPolynomial.X j : polynomialOn O n U) := by
    intro α m
    have t : α = Finsupp.single j 1 := Finset.mem_singleton.mp (support_monomial_subset m)
    simp [t,Taylor.wt,Finsupp.single_apply]
  obtain ⟨P,hp⟩ := liftHas O e h pureX
  obtain ⟨Q,hq,_⟩ := Symbols.scalarSym O e h (Solution.act O P 1)
  have low : Q.val ∈ OperatorSpec.filtration O U (1-1) := Q.property
  have ord : P - Q.val ∈ OperatorSpec.filtration O U 1 :=
    (OperatorSpec.filtration O U 1).sub_mem hp.1
      (fun y => below_mono (by decide : (1-1+1 : ℤ).toNat ≤ (1+1 : ℤ).toNat) (low y))
  obtain ⟨a,ha⟩ := existsHas O e h ord
  have eq := ((hp.eq ha h).mp (by rw [sub_sub_cancel]; exact low))
  refine ⟨P-Q.val,eq.symm ▸ ha,fun x => ?_⟩
  change P.val x 1 - Q.val.val x 1 = 0
  rw [hq]
  change P.val x 1 - Solution.germ O x (Solution.act O P 1) * 1 = 0
  rw [Solution.act_germ,map_one (Solution.germ O x),mul_one,sub_self]

lemma liftPositive (h : U ≤ chartDomain e) (L : Fin n → ↥(operators O U))
    (hl : ∀ j, Has O e 1 (L j) (MvPolynomial.X j)) (k : ℕ)
    (a : polynomialOn O n U) (ha : pureDeg O (↑k+1) a) :
    ∃ f : Fin n → ↥(operators O U), Has O e (↑k+1) (∑ j, f j * L j) a := by
  classical
  suffices ∀ s : Finset (Fin n →₀ ℕ), s ⊆ a.support →
      ∃ f : Fin n → ↥(operators O U), Has O e (↑k+1) (∑ j, f j * L j)
        (∑ α ∈ s, monomial α (a.coeff α)) by
    simpa only [← a.as_sum] using this a.support (by exact fun _ t => t)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0,?_⟩
    simpa using (zeroHas (O := O) h (↑k+1))
  | @insert α s hn ih =>
    intro sub
    obtain ⟨f,hf⟩ := ih (fun _ m => sub (Finset.mem_insert_of_mem m))
    have wt := ha α (sub (Finset.mem_insert_self _ _))
    obtain ⟨j,hj⟩ : ∃ j, α j ≠ 0 := by
      by_contra! z
      simp [Taylor.wt,z] at wt
      omega
    let β := α - Finsupp.single j 1
    have plus : β + Finsupp.single j 1 = α := by
      apply tsub_add_cancel_of_le
      intro l
      simp only [Finsupp.single_apply]
      split
      · subst l; omega
      · exact Nat.zero_le _
    have wb : Taylor.wt β = k := by
      rw [← plus] at wt
      simp [Taylor.wt,Finset.sum_add_distrib,Finsupp.single_apply] at wt
      unfold Taylor.wt
      omega
    have pureB : pureDeg O (↑k) (monomial β (a.coeff α)) := by
      intro γ m
      exact (Finset.mem_singleton.mp (support_monomial_subset m) : γ = β).symm ▸ wb
    obtain ⟨Q,hq⟩ := liftHas O e h pureB
    refine ⟨fun l => (if j = l then Q else 0) + f l,?_⟩
    rw [Finset.sum_insert hn]
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    have t := hq.mul (hl j) h
    rw [← pow_one (MvPolynomial.X j : polynomialOn O n U), ← monomial_add_single,plus] at t
    exact t.add hf h

lemma divide (h : U ≤ chartDomain e) (L : Fin n → ↥(operators O U))
    (hl : ∀ j, Has O e 1 (L j) (MvPolynomial.X j)) (hz : ∀ j (x : U), (L j).val x 1 = 0)
    (k : ℕ) (P : operators O U) (hp : P ∈ OperatorSpec.filtration O U k)
    (z : ∀ x : U, P.val x 1 = 0) :
    ∃ f : Fin n → ↥(operators O U), (∑ j, f j * L j) = P := by
  induction k generalizing P with
  | zero =>
    refine ⟨0,?_⟩
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    apply Subtype.ext
    funext x
    apply AddMonoidHom.ext
    intro a
    rw [Symbols.scalarAction (P.val x) (hp x) a,z,mul_zero]
    rfl
  | succ k ih =>
    rw [Nat.cast_succ] at hp
    obtain ⟨a,ha⟩ := existsHas O e h hp
    obtain ⟨f,hf⟩ := liftPositive O e h L hl k a ha.2.1
    have low := (ha.eq hf h).mpr rfl
    rw [add_sub_cancel_right] at low
    have zero (x : U) : (P - ∑ j, f j * L j).val x 1 = 0 := by
      let ev : operators O U →+ OperatorSpec.Germ O x.val :=
        { toFun := fun A => A.val x 1
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change ev (P - ∑ j, f j * L j) = 0
      rw [map_sub,map_sum,show ev P = 0 from z x]
      have aux (j) : ev (f j * L j) = 0 := by
        change (f j).val x ((L j).val x 1) = 0
        rw [hz,map_zero]
      simp [aux]
    obtain ⟨g,hg⟩ := ih _ low zero
    refine ⟨fun j => g j + f j,?_⟩
    simp only [add_mul,Finset.sum_add_distrib,hg,sub_add_cancel]

lemma relIff (b : Bundle D) (h : U ≤ R.V i)
    (a : Fin (D.rank i) → Scalars (operatorSheaf O) U) :
    a ∈ FourVolumes.AN05.relations (model O D R) (basis O D R b i) h ↔
      ∀ p (x : U), (show operators O U from a p).val x 1 = 0 := by
  rw [FourVolumes.AN05.relations,LinearMap.mem_ker]
  constructor
  · intro ha p x
    rw [← combination O D R h b a x p,ha,map_zero]
  · intro ha
    apply extCoord O D R h
    intro x p
    rw [combination,ha,map_zero]

lemma presentation (b : Bundle D) (i : X) :
    finiteRelationsOn (model O D R) (basis O D R b i) le_rfl := by
  classical
  have h := (R.valid i).2.1.trans (D.inside i)
  choose L hl hz using corrected O (D.chart i) h
  let r := D.rank i
  let m := D.dim i
  let E : Fin r × Fin m ≃ Fin (r*m) := finProdFinEquiv
  let c (j : Fin r × Fin m) (p : Fin r) : operators O (R.V i) :=
    if j.1 = p then L j.2 else 0
  have hc (j) : c j ∈ FourVolumes.AN05.relations (model O D R) (basis O D R b i) le_rfl := by
    apply (relIff O D R b le_rfl _).mpr
    intro p x
    change (c j p).val x 1 = 0
    unfold c
    split
    · exact hz _ _
    · rfl
  refine ⟨r*m,fun j => ⟨c (E.symm j),hc _⟩,?_⟩
  intro W w a x hx
  have z := (relIff O D R b (w.trans le_rfl) a.val).mp a.property
  obtain ⟨V,v,hv,k,hk⟩ := StrictProof.bound (O := O) a.val (fun _ => 0) ⟨x,hx⟩
  let l := v.trans w
  let Q := OperatorSpec.restrictOp O (homOfLE l)
  have hs (j) : Has O (D.chart i) 1 (Q (L j)) (MvPolynomial.X j) := by
    simpa [Relations.pr,Q] using (hl j).res h l
  have he (p : Fin r) : ∃ f : Fin m → ↥(operators O V),
      (∑ j, f j * Q (L j)) = OperatorSpec.restrictOp O (homOfLE v) (a.val p) := by
    apply divide O (D.chart i) (l.trans h) (fun j => Q (L j)) hs
      (fun j y => hz j (homOfLE l y)) k.toNat
    · intro y
      exact below_mono (show (k-0+1).toNat ≤ (↑k.toNat+1 : ℤ).toNat by omega) (hk p y)
    · intro y
      exact z p (homOfLE v y)
  choose f hf using he
  refine ⟨V,v,hv,fun j => f (E.symm j).1 (E.symm j).2,?_⟩
  funext p
  rw [Finset.sum_apply]
  change (∑ j, f (E.symm j).1 (E.symm j).2 * Q (c (E.symm j) p)) =
    OperatorSpec.restrictOp O (homOfLE v) (a.val p)
  rw [← E.sum_comp (fun j => f (E.symm j).1 (E.symm j).2 * Q (c (E.symm j) p))]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,c,apply_ite Q,map_zero,mul_ite,mul_zero]
  rw [Finset.sum_eq_single p]
  · simpa using hf p
  · intro q _ ne
    simp [ne]
  · simp

theorem coherence (b : Bundle D) : coherent (model O D R) :=
  presentedCoherence O (model O D R) fun x =>
    ⟨R.V x,(R.valid x).1,D.rank x,basis O D R b x,generators O D R b x,presentation O D R b x⟩

end JointExpansions.AN19.Connection

namespace JointExpansions.AN19.Connection
open Horizontal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
  (C : Cover X)
open SolutionSpec CategoryTheory.Limits SheafSpec
attribute [local instance] SolutionSpec.vecFiltered

def degreeZero {A : Rings X} (s : CentralScalars A) (M N : Modules A)
    (I : InjectiveResolution N) :
    (derived s M I).homology 0 ≅ ihom s M N := by
  let S := ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d
  have : Mono S.f := inferInstanceAs (Mono (I.ι.f 0))
  have hm := Solution.post_mono s M S.f
  have he := Solution.post_left s M S I.exact₀
  exact (derived s M I).isoHomologyπ₀.symm ≪≫
    IsLimit.conePointUniqueUpToIso ((derived s M I).cyclesIsKernel 0 1 (by simp)) he.fIsKernel

lemma transportDual {L K : VectorSheaf X} (e : L ≅ K) (h : IsDual C K) :
    IsDual C L := by
  obtain ⟨a,ha,hr⟩ := h
  refine ⟨fun U => (a U).comp (e.hom.hom.app (op U)).hom,?_,?_⟩
  · intro U
    let f := e.hom.hom.app (op U)
    have bij := (ConcreteCategory.bijective_of_isIso f)
    refine ⟨(ha U).1.comp bij.1,?_⟩
    rw [← (ha U).2]
    ext t
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨f s,rfl⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨v,rfl⟩ := bij.2 s
      exact ⟨v,rfl⟩
  · intro U V i s j x g
    have t := ConcreteCategory.congr_hom (e.hom.hom.naturality i.op) s
    change a V (e.hom.hom.app (op V) (L.obj.map i.op s)) j x g = _
    rw [show e.hom.hom.app (op V) (L.obj.map i.op s) =
        K.obj.map i.op (e.hom.hom.app (op U) s) from t,hr]
    rfl

open FiltrationSpec AnalyticSpec
variable (D : LocalConnection B) (R : Reduction D)

/-- The geometric conclusions and canonical degree-zero comparison, for
any horizontal reduction, independently of the choice of resolution. -/
theorem geometry (b : Bundle D) :
    Realizes O (cover D R) (model O D R) ∧ coherent (model O D R) ∧
    (∀ (F : Pieces O (model O D R)) (U : Opens X), goodOn O F U →
      ∀ {n} (e : coordinateChart B n), characteristicSet O F e U =
        {z | z.1.val ∈ U ∧ D.rank z.1.val ≠ 0 ∧ z.2 = 0}) ∧
    ∀ (T : Target O) (I : InjectiveResolution T.obj),
      Nonempty ((SolutionSpec.sol O T I (model O D R)).homology 0 ≅
        ihom T.scalars (model O D R) T.obj) :=
  ⟨realizes O _,coherence O D R b,fun F U h _ e => characteristic O D R b F U h e,
    fun T I => ⟨degreeZero T.scalars _ _ I⟩⟩
end JointExpansions.AN19.Connection
namespace JointExpansions.AN19.Connection
open AnalyticSpec SolutionSpec SheafSpec OperatorSpec JetSpec Jets
open FourVolumes.AN05.GermSeries
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] SolutionSpec.vecFiltered
variable {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
  (D : Horizontal.LocalConnection B) (R : Reduction D) (b : Bundle D)
  (T : Target O) {U V W : Opens X} {i : X}

lemma cgEval {n : ℕ} (e : coordinateChart B n) (x : X) (he : x ∈ e.val.source) (c : ℂ) :
    ev O e x he (Solution.cg O x c) = c := by
  exact (evalG O e (OperatorSpec.constant O c) x trivial he).trans
    (congrFun (Solution.constant_eval O c) ⟨x,trivial⟩)

lemma jetSep {n : ℕ} (e : coordinateChart B n) (h : U ≤ chartDomain e)
    (x : U) (s t : OperatorSpec.Germ O x.val)
    (he : ∀ P : operators O U, ev O e x.val (h x.property) (P.val x s) =
      ev O e x.val (h x.property) (P.val x t)) : s = t := by
  classical
  apply (E O e x.val (h x.property)).injective
  apply coeff_injective
  funext α
  let k := ∑ j, α j
  let a : Indices n k := ⟨α,FiberSeries.below_mem (Nat.lt_succ_self _)⟩
  let c : Coefficients O n k U := fun β => if β = a then 1 else 0
  obtain ⟨P,hp,_⟩ := Jets.realization O e U h k c
  have eq (v : OperatorSpec.Germ O x.val) :
      ev O e x.val (h x.property) (P.val.val x v) =
        (multiFactorial α : ℂ) * coeff n (E O e x.val (h x.property) v) α := by
    have H := (normal_iff O e h P.val c).mp hp x (E O e x.val (h x.property) v)
    rw [RingEquiv.symm_apply_apply,Finset.sum_eq_single a] at H
    · simpa [c,a] using H
    · intro β _ ne
      simp [c,ne]
    · simp
  exact mul_left_cancel₀ (factorialNe α) ((eq s).symm.trans ((he P.val).trans (eq t)))

abbrev Sec (U : Opens X) := ↥(Sections (model O D R) U)
abbrev Maps (U : Opens X) := ↥(space T.scalars (model O D R) T.obj U)

def applyOn (f : Maps O D R T U) (h : V ≤ U) :
    Sec O D R V →ₗ[Scalars (operatorSheaf O) V] Sections T.obj V :=
  (show H (model O D R) T.obj U from f).app (op (Over.mk (homOfLE h))) |>.hom

lemma applyRes (f : Maps O D R T U) (h : V ≤ U) (w : W ≤ V) (s : Sec O D R V) :
    applyOn O D R T f (w.trans h) (restrict (model O D R) w s) =
      restrict T.obj w (applyOn O D R T f h s) := by
  let j : Over.mk (homOfLE (w.trans h)) ⟶ Over.mk (homOfLE h) := Over.homMk (homOfLE w)
  exact ConcreteCategory.congr_hom ((show H (model O D R) T.obj U from f).naturality j.op) s

def out (f : Maps O D R T U) (h : V ≤ U) (x : V) :
    Sec O D R V →+ OperatorSpec.Germ O x.val :=
  (Solution.germ O x).toAddMonoidHom.comp
    ((T.sections V).toAddMonoidHom.comp (applyOn O D R T f h).toAddMonoidHom)

lemma outRes (f : Maps O D R T U) (h : V ≤ U) (w : W ≤ V) (x : W) (s : Sec O D R V) :
    out O D R T f (w.trans h) x (restrict (model O D R) w s) =
      out O D R T f h (homOfLE w x) s := by
  change Solution.germ O x (T.sections W (applyOn O D R T f (w.trans h) _)) = _
  rw [applyRes,T.natural (homOfLE w)]
  exact TopCat.Presheaf.germ_res_apply O.ring.obj _ _ _ _

lemma outSmul (f : Maps O D R T U) (h : V ≤ U) (x : V) (P : operators O V)
    (s : Sec O D R V) :
    out O D R T f h x (P • s) = P.val x (out O D R T f h x s) := by
  change Solution.germ O x (T.sections V (applyOn O D R T f h (P • s))) = _
  rw [map_smul]
  exact T.action V P _ x

def vec (hi : V ≤ R.V i) (p : Fin (D.rank i)) : Sec O D R V :=
  restrict (model O D R) hi (basis O D R b i p)

lemma vecConst (f : Maps O D R T U) (h : V ≤ U) (hi : V ≤ R.V i)
    (p : Fin (D.rank i)) (x : V) :
    out O D R T f h x (vec O D R b hi p) =
      Solution.cg O x.val (O.eval V (T.sections V
        (applyOn O D R T f h (vec O D R b hi p))) x) := by
  let s := vec O D R b hi p
  let t := out O D R T f h x s
  let a := T.sections V (applyOn O D R T f h s)
  have sub := hi.trans ((R.valid i).2.1.trans (D.inside i))
  apply jetSep O (D.chart i) sub x
  intro P
  obtain ⟨Q,hq,_⟩ := Symbols.scalarSym O (D.chart i) sub (Solution.act O P 1)
  have eq (y : V) : Q.val.val y 1 = P.val y 1 := by
    rw [hq]
    change Solution.germ O y (Solution.act O P 1) * 1 = _
    rw [Solution.act_germ,map_one (Solution.germ O y),mul_one]
  have act : P • s = Q.val • s := by
    apply extCoord O D R hi
    intro y k
    change P.val y (Solution.cg O y.val (Horizontal.entry D R.F i i y.val k p)) =
      Q.val.val y (Solution.cg O y.val (Horizontal.entry D R.F i i y.val k p))
    by_cases hk : k = p
    · subst k
      simpa [Horizontal.entry,b.1 i y.val ((R.valid i).2.1 (hi y.property))] using (eq y).symm
    · simp [Horizontal.entry,b.1 i y.val ((R.valid i).2.1 (hi y.property)),hk]
  have e : P.val x t = t * P.val x 1 := by
    change P.val x (out O D R T f h x s) = _
    rw [← outSmul,act,outSmul,Symbols.scalarAction _ (Q.property x),eq]
  have c := (operator_regular O P).1 x (O.eval V a x) 1
  change P.val x (Solution.cg O x.val _ * 1) = Solution.cg O x.val _ * P.val x 1 at c
  rw [mul_one] at c
  change ev O (D.chart i) x.val _ (P.val x t) = _
  rw [e,c,map_mul,map_mul,cgEval]
  exact congrArg (· * _) (evalG O (D.chart i) a x.val x.property (sub x.property))

def row (f : Maps O D R T U) : DualData (cover D R) U :=
  fun i x h p => O.eval (U ⊓ R.V i) (T.sections _ (applyOn O D R T f inf_le_left
    (vec O D R b inf_le_right p))) ⟨x.val,x.property,h.down⟩

lemma rowGerm (f : Maps O D R T U) (h : V ≤ U) (hi : V ≤ R.V i)
    (p : Fin (D.rank i)) (x : V) :
    out O D R T f h x (vec O D R b hi p) =
      Solution.cg O x.val (row O D R b T f i (homOfLE h x) ⟨hi x.property⟩ p) := by
  have w : V ≤ U ⊓ R.V i := le_inf h hi
  exact (outRes O D R T f inf_le_left w x (vec O D R b inf_le_right p)).trans
    (vecConst O D R b T f inf_le_left inf_le_right p (homOfLE w x))

lemma cgInj (x : X) (hi : x ∈ R.V i) : Function.Injective (Solution.cg O x) := by
  intro c d eq
  have he := D.inside i ((R.valid i).2.1 hi)
  rw [← cgEval O (D.chart i) x he c,eq,cgEval]

lemma rowRes (f : Maps O D R T U) (h : V ≤ U) (i : X) (x : V)
    (g : PLift (x.val ∈ R.V i)) :
    row O D R b T (U := V) (SolutionSpec.res (homOfLE h) f) i x g =
      row O D R b T f i (homOfLE h x) g := by
  funext p
  apply cgInj O D R x.val g.down
  let y : ↥(V ⊓ R.V i) := ⟨x.val,x.property,g.down⟩
  exact (vecConst O D R b T (U := V) (SolutionSpec.res (homOfLE h) f) inf_le_left
    inf_le_right p y).symm.trans
      (rowGerm O D R b T f (inf_le_left.trans h) inf_le_right p y)

def rowLinear (U : Opens X) : Maps O D R T U →ₗ[ℂ] DualData (cover D R) U where
  toFun := row O D R b T
  map_add' f g := by
    funext i x h p
    let y : ↥(U ⊓ R.V i) := ⟨x.val,x.property,h.down⟩
    let a := vec O D R b (show U ⊓ R.V i ≤ R.V i from inf_le_right) p
    change O.eval _ (T.sections _ (applyOn O D R T f inf_le_left a +
      applyOn O D R T g inf_le_left a)) y = _
    rw [map_add,map_add]
    rfl
  map_smul' c f := by
    funext i x h p
    let y : ↥(U ⊓ R.V i) := ⟨x.val,x.property,h.down⟩
    apply cgInj O D R x.val h.down
    change Solution.cg O x.val (row O D R b T (c • f) i x h p) =
      Solution.cg O x.val (c * row O D R b T f i x h p)
    rw [map_mul]
    refine (vecConst O D R b T (c • f) inf_le_left inf_le_right p y).symm.trans ?_
    refine Eq.trans ?_ (congrArg (Solution.cg O x.val c * ·)
      (vecConst O D R b T f inf_le_left inf_le_right p y))
    let t := applyOn O D R T f inf_le_left
      (vec O D R b (show U ⊓ R.V i ≤ R.V i from inf_le_right) p)
    exact (T.action _ (T.scalars.scalar _ c) t y).trans
      (congrArg (fun A : OperatorSpec.Action O y.val => A (Solution.germ O y (T.sections _ t)))
        (T.constants _ c y))

def pairing (d : DualData (cover D R) U) (h : V ≤ U) (s : Sec O D R V)
    (x : V) (i : X) (g : x.val ∈ R.V i) : OperatorSpec.Germ O x.val :=
  ∑ p, Solution.cg O x.val (d i (homOfLE h x) ⟨g⟩ p) *
    (show Horizontal.sectionGroup O (cover D R) V from s).val i x ⟨g⟩ p

lemma outFormula (f : Maps O D R T U) (h : V ≤ U) (s : Sec O D R V)
    (x : V) (i : X) (g : x.val ∈ R.V i) :
    out O D R T f h x s = pairing O D R (row O D R b T f) h s x i g := by
  let W := V ⊓ R.V i
  let y : W := ⟨x.val,x.property,g⟩
  have w : W ≤ V := inf_le_left
  have j : W ≤ R.V i := inf_le_right
  obtain ⟨a,_,ea⟩ := orderZero O D R j b (restrict (model O D R) w s)
  have ec (p) := combination O D R j b a y p
  have z := outRes O D R T f h w y s
  rw [← ea] at z
  refine z.symm.trans ?_
  change out O D R T f (w.trans h) y (∑ p, a p • vec O D R b j p) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  have ep := ec p
  rw [ea] at ep
  let A : operators O W := a p
  let c := row O D R b T f i (homOfLE h x) ⟨g⟩ p
  change out O D R T f _ y (A • vec O D R b j p) =
    Solution.cg O x.val c * coord O D R j y p (restrict (model O D R) w s)
  rw [outSmul,rowGerm,ep]
  have e := (operator_regular O A).1 y c 1
  rw [mul_one] at e
  exact e

lemma rowInj : Function.Injective (row O D R b T (U := U)) := by
  intro f g eq
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let h := W.unop.hom.le
  apply (T.sections W.unop.left).injective
  apply Solution.germ_ext O
  intro x
  let m := (R.valid x.val).1
  exact (outFormula O D R b T f h s x x.val m).trans
    ((congrArg (fun d => pairing O D R d h s x x.val m) eq).trans
      (outFormula O D R b T g h s x x.val m).symm)

lemma rowDual (f : Maps O D R T U) : Dual (cover D R) U (row O D R b T f) := by
  constructor
  · intro i x g
    let V := U ⊓ R.V i
    let y : V := ⟨x.val,x.property,g.down⟩
    have localEq (p : Fin (D.rank i)) : ∃ W : Opens X, x.val ∈ W ∧
        ∀ (z : U) (j : PLift (z.val ∈ R.V i)), z.val ∈ W →
          row O D R b T f i z j p = row O D R b T f i x g p := by
      let a := T.sections V (applyOn O D R T f inf_le_left (vec O D R b inf_le_right p))
      let c := O.eval V a y
      obtain ⟨W,m,u,v,eq⟩ := TopCat.Presheaf.germ_eq (V := ⊤) O.ring.obj x.val y.property trivial a
        (OperatorSpec.constant O c) (vecConst O D R b T f inf_le_left inf_le_right p y)
      refine ⟨W,m,fun z j mz => ?_⟩
      change O.eval V a (u ⟨z.val,mz⟩) = c
      rw [← O.res u a,eq,O.res,Solution.constant_eval]
    choose W m eq using localEq
    refine ⟨⨅ p, W p,?_,?_⟩
    · change x.val ∈ (↑(iInf W) : Set X)
      rw [Opens.coe_iInf,Set.mem_iInter]
      exact m
    · intro z j mz
      funext p
      exact eq p z j ((iInf_le W p : iInf W ≤ W p) mz)
  · intro i j x hi hj p
    let y : ↥(U ⊓ R.V j) := ⟨x.val,x.property,hj.down⟩
    have e := outFormula O D R b T f inf_le_left (vec O D R b inf_le_right p) y i hi.down
    rw [rowGerm] at e
    apply cgInj O D R x.val hi.down
    rw [map_sum]
    refine e.trans ?_
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    rfl

variable {d : DualData (cover D R) U}

lemma pairingEq (hd : Dual (cover D R) U d) (h : V ≤ U) (s : Sec O D R V)
    (x : V) (i j : X) (hi : x.val ∈ R.V i) (hj : x.val ∈ R.V j) :
    pairing O D R d h s x i hi = pairing O D R d h s x j hj := by
  let t : Horizontal.sectionGroup O (cover D R) V := s
  unfold pairing
  simp only [hd.2 i j (homOfLE h x) ⟨hi⟩ ⟨hj⟩, map_sum, map_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  exact congrArg (_ * ·) (t.property.2 i j x hi hj k)

lemma pairingSection (hd : Dual (cover D R) U d) (h : V ≤ U) (s : Sec O D R V) :
    ∃ a : Sections T.obj V, ∀ (x : V) (i : X) (g : x.val ∈ R.V i),
      Solution.germ O x (T.sections V a) = pairing O D R d h s x i g := by
  have localSol (x : V) : ∃ W : Opens X, x.val ∈ W ∧ ∃ w : W ≤ V,
      ∃ a : Scalars O.ring W, ∀ (y : W) (i : X) (g : y.val ∈ R.V i),
        Solution.germ O y a = pairing O D R d h s (homOfLE w y) i g := by
    let i := x.val
    have hi := (R.valid i).1
    obtain ⟨B,m,eq⟩ := hd.1 i (homOfLE h x) ⟨hi⟩
    let W := (V ⊓ R.V i) ⊓ B
    have w : W ≤ V := inf_le_left.trans inf_le_left
    have j : W ≤ R.V i := inf_le_left.trans inf_le_right
    choose a ha using represent O D R j (restrict (model O D R) w s)
    let c := d i (homOfLE h x) ⟨hi⟩
    refine ⟨W,⟨⟨x.property,hi⟩,m⟩,w,
      ∑ p, O.ring.obj.map (homOfLE le_top).op (Solution.constRing O (c p)) * a p,?_⟩
    intro y k g
    refine Eq.trans ?_ (pairingEq O D R hd h s (homOfLE w y) i k (j y.property) g)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_mul,Solution.constant_res,← ha]
    exact congrArg (fun v => Solution.cg O y.val (v p) * coord O D R j y p
      (restrict (model O D R) w s)) (eq (homOfLE (w.trans h) y) ⟨j y.property⟩ y.property.2).symm
  choose W m w a ha using localSol
  have coverV : V ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m ⟨x,hx⟩⟩
  have compat : TopCat.Presheaf.IsCompatible O.ring.obj W a := by
    intro x y
    apply TopCat.Presheaf.section_ext O.ring
    intro z hz
    rw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply]
    exact (ha x ⟨z,hz.1⟩ z (R.valid z).1).trans (ha y ⟨z,hz.2⟩ z (R.valid z).1).symm
  obtain ⟨u,hu,-⟩ := TopCat.Sheaf.existsUnique_gluing' O.ring W V
    (fun x => homOfLE (w x)) coverV a compat
  refine ⟨(T.sections V).symm u,fun x i g => ?_⟩
  rw [AddEquiv.apply_symm_apply]
  have r := ha x ⟨x.val,m x⟩ i g
  rw [← hu x] at r
  exact (TopCat.Presheaf.germ_res_apply O.ring.obj (homOfLE (w x)) x.val (m x) u).symm.trans r

def contract (hd : Dual (cover D R) U d) (h : V ≤ U) :
    Sec O D R V →ₗ[Scalars (operatorSheaf O) V] Sections T.obj V where
  toFun s := (pairingSection O D R T hd h s).choose
  map_add' s t := by
    apply (T.sections V).injective
    apply Solution.germ_ext O
    intro x
    have E (u : Sec O D R V) := (pairingSection O D R T hd h u).choose_spec x x.val
      (R.valid x.val).1
    rw [map_add (T.sections V),map_add (Solution.germ O x),E,E,E]
    unfold pairing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← mul_add]
    rfl
  map_smul' P s := by
    apply (T.sections V).injective
    apply Solution.germ_ext O
    intro x
    have E (u : Sec O D R V) := (pairingSection O D R T hd h u).choose_spec x x.val
      (R.valid x.val).1
    change Solution.germ O x (T.sections V _) =
      Solution.germ O x (T.sections V (P • (pairingSection O D R T hd h s).choose))
    rw [show Solution.germ O x (T.sections V (P • (pairingSection O D R T hd h s).choose)) =
        P.val x (Solution.germ O x (T.sections V (pairingSection O D R T hd h s).choose))
          from T.action V P _ x,E,E]
    unfold pairing
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => ((operator_regular O P).1 x _ _).symm

def induced (hd : Dual (cover D R) U d) : H (model O D R) T.obj U where
  app W := ModuleCat.ofHom (X := Sections (model O D R) W.unop.left)
    (Y := Sections T.obj W.unop.left) (contract O D R T hd W.unop.hom.le)
  naturality := by
    intro W Z j
    ext s
    let w := j.unop.left
    apply (T.sections Z.unop.left).injective
    apply Solution.germ_ext O
    intro x
    let t := contract O D R T hd W.unop.hom.le s
    change Solution.germ O x (T.sections Z.unop.left
      (contract O D R T hd Z.unop.hom.le (restrict (model O D R) w.le s))) =
      Solution.germ O x (T.sections Z.unop.left (restrict T.obj w.le t))
    rw [T.natural w]
    refine ((pairingSection O D R T hd Z.unop.hom.le _).choose_spec x x.val
      (R.valid x.val).1).trans ?_
    exact ((pairingSection O D R T hd W.unop.hom.le s).choose_spec (w x) x.val
      (R.valid x.val).1).symm.trans
      (TopCat.Presheaf.germ_res_apply O.ring.obj w x.val x.property (T.sections _ t)).symm

lemma rowInduced (hd : Dual (cover D R) U d) :
    row O D R b T (U := U) (induced O D R T hd) = d := by
  funext i x g p
  apply cgInj O D R x.val g.down
  let y : ↥(U ⊓ R.V i) := ⟨x.val,x.property,g.down⟩
  let s := vec O D R b (show U ⊓ R.V i ≤ R.V i from inf_le_right) p
  refine (vecConst O D R b T (U := U) (induced O D R T hd) inf_le_left
    inf_le_right p y).symm.trans ?_
  refine ((pairingSection O D R T hd inf_le_left s).choose_spec y i g.down).trans ?_
  change (∑ k, Solution.cg O x.val (d i x g k) *
    Solution.cg O x.val (Horizontal.entry D R.F i i x.val k p)) = _
  rw [Finset.sum_eq_single p]
  · simp [Horizontal.entry,b.1 i x.val ((R.valid i).2.1 g.down)]
  · intro k _ ne
    simp [Horizontal.entry,b.1 i x.val ((R.valid i).2.1 g.down),ne]
  · simp

include b in
lemma homSheaf :
    TopCat.Presheaf.IsSheaf (X := X) (homPresheaf T.scalars (model O D R) T.obj) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι V s hc
  choose k hk using fun x : ↥(iSup V) => Opens.mem_iSup.mp x.property
  let a (j : ι) := row O D R b T (U := V j) (s j)
  let t : DualData (cover D R) (iSup V) := fun i x => a (k x) i ⟨x.val,hk x⟩
  have eq (i : X) (x : ↥(iSup V)) (j : ι) (m : x.val ∈ V j) (g : PLift (x.val ∈ R.V i)) :
      t i x g = a j i ⟨x.val,m⟩ g := by
    let y : ↥(V (k x) ⊓ V j) := ⟨x.val,hk x,m⟩
    exact (rowRes O D R b T (U := V (k x)) (s (k x)) inf_le_left i y g).symm.trans
      ((congrArg (fun f : Maps O D R T (V (k x) ⊓ V j) => row O D R b T f i y g)
        (hc (k x) j)).trans (rowRes O D R b T (U := V j) (s j) inf_le_right i y g))
  have ht : Dual (cover D R) (iSup V) t := by
    constructor
    · intro i x g
      obtain ⟨W,m,e⟩ := (rowDual O D R b T (U := V (k x)) (s (k x))).1 i ⟨x.val,hk x⟩ g
      refine ⟨W ⊓ V (k x),⟨m,hk x⟩,fun y l my => ?_⟩
      exact (eq i y (k x) my.2 l).trans (e ⟨y.val,my.2⟩ l my.1)
    · intro i j x
      exact (rowDual O D R b T (U := V (k x)) (s (k x))).2 i j ⟨x.val,hk x⟩
  let f : Maps O D R T (iSup V) := induced O D R T ht
  have hf : row O D R b T f = t := rowInduced O D R b T ht
  refine ⟨f,?_,?_⟩
  · intro j
    apply rowInj O D R b T (U := V j)
    funext i x g
    refine (rowRes O D R b T f (le_iSup V j) i x g).trans ?_
    rw [hf]
    exact eq i (Opens.leSupr V j x) j x.property g
  · intro z hz
    apply rowInj O D R b T (U := iSup V)
    rw [hf]
    funext i x g
    let y : V (k x) := ⟨x.val,hk x⟩
    exact (rowRes O D R b T (U := iSup V) z (le_iSup V (k x)) i y g).symm.trans
      (congrArg (fun u : Maps O D R T (V (k x)) => row O D R b T u i y g) (hz (k x)))

include b in
theorem horizontalDual (I : InjectiveResolution T.obj) :
    IsDual (cover D R) ((SolutionSpec.sol O T I (model O D R)).homology 0) := by
  let L : VectorSheaf X := ⟨_,homSheaf O D R b T⟩
  apply transportDual _ ((degreeZero T.scalars (model O D R) T.obj I) ≪≫
    (sheafificationIso L).symm)
  refine ⟨rowLinear O D R b T,fun U => ⟨rowInj O D R b T,?_⟩,?_⟩
  · ext d
    exact ⟨by rintro ⟨f,rfl⟩; exact rowDual O D R b T f,
      fun h => ⟨induced O D R T h,rowInduced O D R b T h⟩⟩
  · intro U V j f i x g
    exact rowRes O D R b T (U := U) f j.le i x g
end JointExpansions.AN19.Connection

-- Successive coordinate primitives give local exactness without choosing a sheaf Koszul resolution.
namespace JointExpansions.AN19.Connection
open AnalyticSpec SolutionSpec SheafSpec OperatorSpec JetSpec Jets
open FourVolumes.AN05.GermSeries
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] SolutionSpec.vecFiltered
variable {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
  (D : Horizontal.LocalConnection B) (R : Reduction D) (b : Bundle D)
  (T : Target O) {U V W : Opens X} {i : X}


/-! Taylor coefficients of coordinate derivatives -/
section
variable {n : ℕ} (e : coordinateChart B n)

lemma primitiveCoeff (u : Rn n) (j : Fin n) :
    ∃ v : Rn n, ∀ α, coeff n v α =
      if step j ≤ α then coeff n u (α - step j) / (α j : ℂ) else 0 := by
  let a := u * coordinateGerm j
  obtain ⟨_,_,F⟩ := rep a
  obtain ⟨r,H⟩ := localSeries F
  obtain ⟨s,hs,_⟩ := Power.inside (discZero r)
  let c := fun α : MultiIndex n => coeff n a α / (α j : ℂ)
  have conv : Summable (fun α => ‖c α‖ * radiusPow s α) := by
    apply Summable.of_nonneg_of_le _ _ (H.1 s hs)
    · intro α
      exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (s.property i).le _)
    · intro α
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => pow_nonneg (s.property i).le _)
      by_cases hz : α j = 0
      · simp [c,hz]
      · rw [show c α = _ from rfl,norm_div,Complex.norm_natCast]
        apply div_le_self (norm_nonneg _)
        exact_mod_cast Nat.pos_of_ne_zero hz
  obtain ⟨v,hv⟩ := realize (c := c) conv
  refine ⟨v, fun α => ?_⟩
  rw [hv]
  simp only [c,a,coeff_mul]
  split <;> simp

lemma termPartial (α : MultiIndex n) (j : Fin n) (a z : Cn n) (c : ℂ) :
    coordinateDeriv j (fun w => c * multiPow (w-a) α) z =
      ((α j : ℂ) * c) * multiPow (z-a) (α - step j) := by
  rw [← Power.jet_zero,Power.jet_step]
  have eq : Function.update (0 : MultiIndex n) j ((0 : MultiIndex n) j + 1) = step j := by
    funext k
    simp [Function.update_apply,step]
  rw [eq,Power.jet,Finset.prod_mul_distrib]
  have c1 : ∏ k, ((α k).descFactorial (step j k) : ℂ) = α j := by
    rw [Finset.prod_eq_single j]
    · simp [step]
    · intro k _ hk; simp [step,hk]
    · simp
  rw [c1,← mul_assoc,mul_comm c]
  rfl

lemma shiftSeries {a : Cn n} {g : Cn n → ℂ} {c : MultiIndex n → ℂ}
    {r : Polyradius n} (H : HasPolydiscSeries g c a r) (j : Fin n) :
    HasPolydiscSeries (coordinateDeriv j g)
      (fun α => ((α j : ℂ)+1) * c (α + step j)) a r := by
  apply powerOfSum
  intro z hz
  have e := ((Power.base H).step j).sum z hz
  apply HasSum.congr_fun (((step_inj j).hasSum_iff ?_).mpr e)
  · intro α
    simp only [Function.comp_apply,termPartial,show α + step j - step j = α by ext; simp]
    simp [step]
  · intro α m
    have h : ¬ step j ≤ α := fun l => m ⟨α - step j,by ext k; exact Nat.sub_add_cancel (l k)⟩
    simp [termPartial,Nat.eq_zero_of_not_pos (mt step_le.mpr h)]

def unitCoeff (j : Fin n) : Coefficients O n 1 U :=
  fun α => if α.val = step j then 1 else 0

def partialOp (h : U ≤ chartDomain e) (j : Fin n) : operators O U :=
  (Jets.realization O e U h 1 (unitCoeff O j)).exists.choose.val

lemma partialApply (h : U ≤ chartDomain e) (j : Fin n) (s : Scalars O.ring U)
    (x : U) (g : Cn n → ℂ)
    (hg : ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, O.eval U s ⟨y,hy⟩ = g (e.val y)) :
    O.eval U (Solution.act O (partialOp O e h j) s) x = coordinateDeriv j g (e.val x.val) := by
  obtain ⟨t,ht,H⟩ := (Jets.realization O e U h 1 (unitCoeff O j)).exists.choose_spec (𝟙 U) s
  have eq : Solution.act O (partialOp O e h j) s = t :=
    Solution.germ_ext O fun y => (Solution.act_germ O _ s y).trans (ht y)
  let a : Indices n 1 := ⟨step j,FiberSeries.below_mem (by simp [step])⟩
  rw [eq,H x g hg,Finset.sum_eq_single a]
  · simp [a,unitCoeff,oneStep]
  · intro β _ ne
    simp [unitCoeff,show β.val ≠ step j from fun l => ne (Subtype.ext l)]
  · simp

lemma partialCoeff (h : U ≤ chartDomain e) (j : Fin n) (x : U)
    (v : OperatorSpec.Germ O x.val) (α : MultiIndex n) :
    coeff n (E O e x.val (h x.property) ((partialOp O e h j).val x v)) α =
    ((α j : ℂ)+1) * coeff n (E O e x.val (h x.property) v) (α + step j) := by
  obtain ⟨V,w,m,s,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq O.ring.obj v x.property
  let y : V := ⟨x.val,m⟩
  let t := Solution.act O (partialOp O e (w.trans h) j) s
  have res : (partialOp O e h j).val x (Solution.germ O y s) = Solution.germ O y t := by
    obtain ⟨a,ha,fa⟩ := (Jets.realization O e U h 1 (unitCoeff O j)).exists.choose_spec (homOfLE w) s
    have eq : a = t := by
      apply O.inj
      funext z
      obtain ⟨g,hg⟩ := localRep O e s z.val z.property (h (w z.property))
      rw [fa z g hg,show t = _ from rfl,partialApply O e (w.trans h) j s z g hg]
      let a' : Indices n 1 := ⟨step j,FiberSeries.below_mem (by simp [step])⟩
      rw [Finset.sum_eq_single a']
      · simp [a',unitCoeff,oneStep]
      · intro β _ ne
        simp [unitCoeff,show β.val ≠ step j from fun l => ne (Subtype.ext l)]
      · simp
    exact (ha y).trans (congrArg (Solution.germ O y) eq)
  obtain ⟨g,hg⟩ := localRep O e s x.val m (h x.property)
  obtain ⟨r,H⟩ := seriesAtPoint (E O e x.val (h x.property) (Solution.germ O y s)) g (e.val x.val)
    ((chartGerms O e x.val (h x.property)).2.2.choose_spec V m s g hg)
  have ht : ∀ᶠ z in 𝓝 x.val, ∀ hz : z ∈ V, O.eval V t ⟨z,hz⟩ = coordinateDeriv j g (e.val z) := by
    filter_upwards [eventually_eventually_nhds.mpr hg] with z hz m'
    exact partialApply O e (w.trans h) j s ⟨z,m'⟩ g hz
  erw [res]
  exact mul_left_cancel₀ (factorialNe α)
    ((mixed O e t x.val m (h x.property) _ ht α).symm.trans (powerMixed (shiftSeries H j) α).2.2.2.2)
end

/-! Commutation and local primitives -/
section
variable {n : ℕ} (e : coordinateChart B n)

lemma partialRes (h : U ≤ chartDomain e) (w : V ≤ U) (j : Fin n) :
    OperatorSpec.restrictOp O (homOfLE w) (partialOp O e h j) =
      partialOp O e (w.trans h) j := by
  apply Subtype.ext
  funext y
  apply AddMonoidHom.ext
  intro v
  apply (E O e y.val (h (w y.property))).injective
  apply coeff_injective
  funext α
  exact (partialCoeff O e h j (homOfLE w y) v α).trans
    (partialCoeff O e (w.trans h) j y v α).symm

lemma partialComm (h : U ≤ chartDomain e) (j k : Fin n) :
    Commute (partialOp O e h j) (partialOp O e h k) := by
  apply Subtype.ext
  funext x
  apply AddMonoidHom.ext
  intro v
  apply (E O e x.val (h x.property)).injective
  apply coeff_injective
  funext α
  let A := partialOp O e h
  let E' := E O e x.val (h x.property)
  change coeff n (E' ((A j).val x ((A k).val x v))) α =
    coeff n (E' ((A k).val x ((A j).val x v))) α
  unfold E' A
  rw [partialCoeff,partialCoeff,partialCoeff,partialCoeff,add_right_comm α (step j)]
  by_cases h : k = j
  · subst k; rfl
  simp [step,h,Ne.symm h,mul_left_comm]

lemma partialZero (h : U ≤ chartDomain e) (j : Fin n) (x : U) :
    (partialOp O e h j).val x 1 = 0 := by
  apply (E O e x.val (h x.property)).injective
  apply coeff_injective
  funext α
  have nz : α + step j ≠ 0 := by
    intro he
    have a := congrFun he j
    simp [step] at a
  rw [partialCoeff,map_one,map_zero,map_zero,show (1 : Rn n) = monoG 0 by simp [monoG],
    monoCoeff,ite_eq_right nz,mul_zero]
  rfl

lemma primitive (h : U ≤ chartDomain e) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (x : U) (v : OperatorSpec.Germ O x.val)
    (hz : ∀ k ∈ S, (partialOp O e h k).val x v = 0) :
    ∃ w : OperatorSpec.Germ O x.val, (partialOp O e h j).val x w = v ∧
      ∀ k ∈ S, (partialOp O e h k).val x w = 0 := by
  let A := E O e x.val (h x.property)
  obtain ⟨u,hu⟩ := primitiveCoeff (A v) j
  refine ⟨A.symm u,?_,?_⟩
  · apply A.injective
    apply coeff_injective
    funext α
    unfold A at *
    rw [partialCoeff,RingEquiv.apply_symm_apply,hu,ite_eq_left (show step j ≤ α + step j from le_add_self),
      show α + step j - step j = α by ext; simp]
    simp only [Pi.add_apply,step,ite_true,Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero (α j))
  · intro k hk
    have ne : j ≠ k := fun e => hj (e.symm ▸ hk)
    apply A.injective
    apply coeff_injective
    funext α
    unfold A at *
    rw [partialCoeff,RingEquiv.apply_symm_apply,hu,map_zero,map_zero,Pi.zero_apply]
    split
    · have eq : α + step k - step j = α - step j + step k := by
        funext l
        by_cases hl : l = j
        · subst l; simp [step,ne]
        · simp [step,hl]
      have z := partialCoeff O e h k x v (α-step j)
      rw [hz k hk,map_zero,map_zero,Pi.zero_apply] at z
      have nz : ((↑((α - step j) k) : ℂ) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero ((α - step j) k)
      rw [eq,(mul_eq_zero.mp z.symm).resolve_left nz,zero_div,mul_zero]
    · rw [mul_zero]

lemma opExt (h : U ≤ chartDomain e) (P Q : operators O U)
    (he : ∀ (x : U) (v : OperatorSpec.Germ O x.val),
      ev O e x.val (h x.property) (P.val x v) = ev O e x.val (h x.property) (Q.val x v)) :
    P = Q := by
  apply Subtype.ext
  funext x
  apply AddMonoidHom.ext
  intro v
  obtain ⟨V,w,m,s,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq O.ring.obj v x.property
  obtain ⟨a,ha⟩ := (operator_regular O P).2 (homOfLE w) s
  obtain ⟨b,hb⟩ := (operator_regular O Q).2 (homOfLE w) s
  have eq : a = b := by
    apply O.inj
    funext y
    have z := he (homOfLE w y) (Solution.germ O y s)
    erw [ha y,hb y,evalG,evalG] at z
    exact z
  subst b
  exact (ha ⟨x.val,m⟩).trans (hb ⟨x.val,m⟩).symm
end

/-! Relations on partial horizontal sections -/
section
variable {n : ℕ} (e : coordinateChart B n)

lemma singleLift (h : U ≤ chartDomain e) (a : Scalars O.ring U) (α : MultiIndex n) :
    ∃ P : operators O U, ∀ (x : U) (v : OperatorSpec.Germ O x.val),
      ev O e x.val (h x.property) (P.val x v) =
        O.eval U a x * ((multiFactorial α : ℂ) * coeff n (E O e x.val (h x.property) v) α) := by
  classical
  let p := ∑ j, α j
  let β : Indices n p := ⟨α,FiberSeries.below_mem (Nat.lt_succ_self _)⟩
  let c : Coefficients O n p U := fun γ => if γ = β then a else 0
  obtain ⟨P,hp,_⟩ := Jets.realization O e U h p c
  refine ⟨P.val,fun x v => ?_⟩
  have he := (normal_iff O e h P.val c).mp hp x (E O e x.val (h x.property) v)
  rw [RingEquiv.symm_apply_apply,Finset.sum_eq_single β] at he
  · simpa [c,β] using he
  · intro γ _ ne; simp [c,ne]
  · simp

def invisible (h : U ≤ chartDomain e) (S : Finset (Fin n)) (P : operators O U) : Prop :=
  ∀ (x : U) (v : OperatorSpec.Germ O x.val), (∀ j ∈ S, (partialOp O e h j).val x v = 0) →
    P.val x v = 0

lemma boundedKill (h : U ≤ chartDomain e) (S : Finset (Fin n))
    (p : ℕ) (P : OperatorSpec.filtration O U p) (hp : invisible O e h S P.val)
    {A : Type*} [AddCommGroup A] [Module (operators O U) A] (t : A)
    (ht : ∀ j ∈ S, partialOp O e h j • t = 0) : P.val • t = 0 := by
  classical
  obtain ⟨a,ha,_⟩ := Jets.normalForm O e U h p P
  have term (β : Indices n p) : ∃ Q : operators O U, Q • t = 0 ∧
      ∀ (x : U) (v : OperatorSpec.Germ O x.val), ev O e x.val (h x.property) (Q.val x v) =
        O.eval U (a β) x * ((multiFactorial β.val : ℂ) *
          coeff n (E O e x.val (h x.property) v) β.val) := by
    by_cases pos : ∃ j ∈ S, step j ≤ β.val
    · obtain ⟨j,hj,l⟩ := pos
      let α := β.val - step j
      have eq : α + step j = β.val := by ext k; exact Nat.sub_add_cancel (l k)
      obtain ⟨Q,hq⟩ := singleLift O e h (a β) α
      refine ⟨Q * partialOp O e h j,by rw [mul_smul,ht j hj,smul_zero],fun x v => ?_⟩
      change ev O e x.val _ (Q.val x ((partialOp O e h j).val x v)) = _
      rw [hq,partialCoeff,← eq,facStep,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    · push Not at pos
      refine ⟨0,zero_smul ↥(operators O U) t,fun x v => ?_⟩
      let u := (E O e x.val (h x.property)).symm (monoG β.val)
      have z (j) (hj : j ∈ S) : (partialOp O e h j).val x u = 0 := by
        apply (E O e x.val (h x.property)).injective
        apply coeff_injective
        funext α
        have ne : α + step j ≠ β.val := fun eq => pos j hj (eq ▸ le_add_self)
        unfold u
        rw [partialCoeff,RingEquiv.apply_symm_apply,monoCoeff,ite_eq_right ne,mul_zero,
          map_zero,map_zero,Pi.zero_apply]
      have eq := (normal_iff O e h P.val a).mp ha x (monoG β.val)
      rw [hp x u z,map_zero,Finset.sum_eq_single β] at eq
      · rw [monoCoeff,ite_eq_left rfl,mul_one] at eq
        change ev O e x.val _ 0 = _
        rw [map_zero,← mul_assoc,← eq,zero_mul]
      · intro γ _ ne
        simp [monoCoeff,show γ.val ≠ β.val from fun l => ne (Subtype.ext l)]
      · simp
  choose Q hq act using term
  have eq : P.val = ∑ β, Q β := by
    apply opExt O e h
    intro x v
    have he := (normal_iff O e h P.val a).mp ha x (E O e x.val (h x.property) v)
    rw [RingEquiv.symm_apply_apply] at he
    let f : operators O U →+ ℂ := {
      toFun := fun L => ev O e x.val (h x.property) (L.val x v)
      map_zero' := map_zero _
      map_add' := fun _ _ => map_add _ _ _ }
    refine he.trans ?_
    change _ = f (∑ β, Q β)
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ => (act β x v).symm
  rw [eq,Finset.sum_smul]
  exact Finset.sum_eq_zero fun β _ => hq β

lemma invisibleKill (h : U ≤ chartDomain e) (S : Finset (Fin n))
    (P : operators O U) (hp : invisible O e h S P)
    {M : Modules (operatorSheaf O)} (t : Sections M U)
    (ht : ∀ j ∈ S, partialOp O e h j • t = 0) : P • t = 0 := by
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf _).obj M)
  intro x hx
  obtain ⟨V,m,w,_,k,hk⟩ := P.property ⟨x,hx⟩
  let Q := OperatorSpec.restrictOp O w P
  have bound : Q ∈ OperatorSpec.filtration O V k := fun y =>
    below_mono (show k ≤ ((k : ℤ)+1).toNat by omega) (hk y)
  have vis : invisible O e (w.le.trans h) S Q := by
    intro y v hv
    apply hp (w y) v
    intro j hj
    have eq := hv j hj
    rw [← partialRes] at eq
    exact eq
  let r := M.val.restrictₛₗ w.op
  have z := boundedKill O e (w.le.trans h) S k ⟨Q,bound⟩ vis
    (A := ↥(Sections M V)) (restrict M w.le t) (fun j hj => by
      rw [← partialRes]
      exact (PresheafOfModules.map_smul M.val w.op (partialOp O e h j) t).symm.trans
        ((congrArg r (ht j hj)).trans (map_zero r)))
  have eq : restrict M w.le (P • t) = restrict M w.le 0 :=
    (PresheafOfModules.map_smul M.val w.op P t).trans (z.trans (map_zero r).symm)
  exact (TopCat.Presheaf.germ_res_apply M.val.presheaf w x m _).symm.trans
    ((congrArg (TopCat.Presheaf.germ M.val.presheaf V x m) eq).trans
      (TopCat.Presheaf.germ_res_apply M.val.presheaf w x m _))
end

/-! Extending section assignments into an injective sheaf -/
section
open CategoryTheory.Limits

section Extension
variable {A : Rings X} {N M L : Modules A}

def evalHom (U : Opens X) (x : Sections M U) : (M ⟶ N) →+ Sections N U where
  toFun f := f.val.app (op U) x
  map_zero' := rfl
  map_add' _ _ := rfl

lemma extension {ι : Type} [Fintype ι] [Injective N]
    (a : ι → (L ⟶ M)) (b : ι → (L ⟶ N))
    (rel : ∀ (U : Opens X) (v : ι → Sections L U),
      (∑ i, (a i).val.app (op U) (v i)) = 0 →
      (∑ i, (b i).val.app (op U) (v i)) = 0) :
    ∃ f : M ⟶ N, ∀ i, a i ≫ f = b i := by
  classical
  let D : ι → Modules A := fun _ => L
  have := HasBiproduct.of_hasCoproduct D
  let F := biproduct.desc (f := D) a
  let G := biproduct.desc (f := D) b
  have eq {Z : Modules A} (t : ι → (L ⟶ Z)) (U : Opens X) (x : Sections (kernel F) U) :
      evalHom U x (kernel.ι F ≫ biproduct.desc (f := D) t) =
        ∑ i, (t i).val.app (op U) (evalHom U x (kernel.ι F ≫ biproduct.π D i)) := by
    have e : biproduct.desc (f := D) t = ∑ i, biproduct.π D i ≫ t i := by
      rw [← Category.id_comp (biproduct.desc (f := D) t),← biproduct.total,
        Preadditive.sum_comp]
      simp only [Category.assoc,biproduct.ι_desc]
    rw [e,Preadditive.comp_sum,map_sum]
    rfl
  have z : kernel.ι F ≫ G = 0 := by
    ext U x
    change evalHom U.unop x (kernel.ι F ≫ G) = 0
    rw [show G = _ from rfl,eq b]
    apply rel
    rw [← eq a]
    change evalHom U.unop x (kernel.ι F ≫ F) = _
    rw [kernel.condition,map_zero]
  have ex := ShortComplex.exact_kernel F
  refine ⟨ex.descToInjective G z,fun i => ?_⟩
  have e := congrArg (fun g => biproduct.ι D i ≫ g) (ex.comp_descToInjective G z)
  change biproduct.ι D i ≫ F ≫ _ = biproduct.ι D i ≫ G at e
  rwa [← Category.assoc,show biproduct.ι D i ≫ F = a i from biproduct.ι_desc _ _,
    show biproduct.ι D i ≫ G = b i from biproduct.ι_desc _ _] at e

abbrev One (A : Rings X) := SheafOfModules.unit A

def bySection (s : Sections M U) : H (One A) M U :=
  (Solution.unitSections U M).symm (Solution.sectionFamily s)

lemma solve {ι : Type} [Fintype ι] [Injective N]
    (a : ι → Scalars A U) (b : ι → Sections N U)
    (rel : ∀ (W : Opens X) (w : W ≤ U) (v : ι → Scalars A W),
      (∑ i, v i * A.obj.map (homOfLE w).op (a i)) = 0 →
      (∑ i, v i • restrict N w (b i)) = 0) :
    ∃ t : Sections N U, ∀ i, a i • t = b i := by
  let := restrictModules_preservesInjectives A U
  let F (i) := bySection (M := One A) (U := U) (a i)
  let G (i) := bySection (M := N) (U := U) (b i)
  obtain ⟨f,hf⟩ := extension (fun i => Solution.toRestricted U (F i))
    (fun i => Solution.toRestricted U (G i)) (fun W v => by
      let V := U.isOpenEmbedding.functor.obj W
      have w : V ≤ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
      exact rel V w v)
  obtain ⟨g,rfl⟩ := (Solution.onBij U).2 f
  let top := op (Over.mk (𝟙 U))
  let t : Sections N U := g.app top (1 : Scalars A U)
  refine ⟨t,fun i => ?_⟩
  have e : F i ≫ g = G i := (Solution.onBij U).1 (hf i)
  have q := congrArg (fun l : H (One A) N U => l.app top (1 : Scalars A U)) e
  change g.app top ((1 : Scalars A U) * A.obj.map (𝟙 U).op (a i)) =
    (1 : Scalars A U) • restrict N le_rfl (b i) at q
  rw [one_mul,one_smul,show A.obj.map (𝟙 U).op (a i) = a i from
    ConcreteCategory.congr_hom (A.obj.map_id (op U)) _,show restrict N le_rfl (b i) = b i from
    ConcreteCategory.congr_hom (N.val.presheaf.map_id (op U)) _] at q
  exact (map_smul (g.app top).hom (a i) (1 : Scalars A U)).symm.trans
    ((congrArg (g.app top) (mul_one (a i))).trans q)
end Extension
end

/-! Integration preserving the other horizontal equations -/
section
variable {n : ℕ} (e : coordinateChart B n)

lemma integrateInjective (h : U ≤ chartDomain e) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    {M : Modules (operatorSheaf O)} [Injective M] (t : Sections M U)
    (ht : ∀ k ∈ S, partialOp O e h k • t = 0) :
    ∃ s : Sections M U, partialOp O e h j • s = t ∧ ∀ k ∈ S, partialOp O e h k • s = 0 := by
  let a : Option ↥S → Scalars (operatorSheaf O) U
    | none => partialOp O e h j
    | some k => partialOp O e h k.val
  let b : Option ↥S → Sections M U
    | none => t
    | some _ => 0
  suffices ∃ s : Sections M U, ∀ i, a i • s = b i by
    obtain ⟨s,hs⟩ := this
    exact ⟨s,hs none,fun k hk => hs (some ⟨k,hk⟩)⟩
  apply solve
  intro W w v H
  rw [Fintype.sum_option] at H ⊢
  have z (k : ↥S) : v k • restrict M w (b k) = 0 := by
    change v k • restrict M w 0 = 0
    rw [StrictProof.rz,smul_zero]
  rw [Finset.sum_eq_zero (fun k _ => z k),add_zero]
  refine invisibleKill O e (w.trans h) S (v none) ?_ (restrict M w t) ?_
  · intro x u hu
    obtain ⟨r,hr,hr'⟩ := primitive O e (w.trans h) S j hj x u hu
    let F : Scalars (operatorSheaf O) W →+ OperatorSpec.Germ O x.val :=
      { toFun := fun P => P.val x r
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have eq := congrArg F H
    rw [map_add,map_zero,map_sum] at eq
    have ev (k : Fin n) (A : Scalars (operatorSheaf O) W) :
        F (A * (operatorSheaf O).obj.map (homOfLE w).op (partialOp O e h k)) =
          A.val x ((partialOp O e (w.trans h) k).val x r) := by
      rw [← partialRes O e h w]; rfl
    change F (v none * (operatorSheaf O).obj.map (homOfLE w).op (partialOp O e h j)) +
      (∑ k : ↥S, F (v k * (operatorSheaf O).obj.map (homOfLE w).op (partialOp O e h k.val))) = 0 at eq
    have aux (k : ↥S) : F (v k * (operatorSheaf O).obj.map (homOfLE w).op
        (partialOp O e h k.val)) = 0 := by rw [ev,hr' k.val k.property,map_zero]
    rwa [ev,hr,Finset.sum_eq_zero (fun k _ => aux k),add_zero] at eq
  · intro k hk
    rw [← partialRes O e h w]
    exact (PresheafOfModules.map_smul M.val (homOfLE w).op (partialOp O e h k) t).symm.trans
      ((congrArg (restrict M w) (ht k hk)).trans (StrictProof.rz w))

lemma primitiveTarget (h : U ≤ chartDomain e) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (t : Sections T.obj U) (ht : ∀ k ∈ S, partialOp O e h k • t = 0)
    (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ w : V ≤ U, x ∈ V ∧ ∃ s : Sections T.obj V,
      partialOp O e (w.trans h) j • s = restrict T.obj w t ∧
        ∀ k ∈ S, partialOp O e (w.trans h) k • s = 0 := by
  let y : U := ⟨x,hx⟩
  let v := Solution.germ O y (T.sections U t)
  have hz (k) (hk : k ∈ S) : (partialOp O e h k).val y v = 0 := by
    have eq := (T.action U (partialOp O e h k) t y).symm
    rw [ht k hk,map_zero,map_zero (TopCat.Presheaf.germ O.ring.obj U x hx).hom] at eq
    exact eq
  obtain ⟨r,hr,hr'⟩ := primitive O e h S j hj y v hz
  obtain ⟨W,w,m,a,ha⟩ := TopCat.Presheaf.exists_le_germ_eq O.ring.obj r hx
  let s := (T.sections W).symm a
  have loc (k : Fin n) (b : Sections T.obj U) (eq : (partialOp O e h k).val y r =
      Solution.germ O y (T.sections U b)) :
      ∃ V : Opens X, x ∈ V ∧ ∃ l : V ≤ W, ∀ (Z : Opens X) (q : Z ≤ V),
        partialOp O e ((q.trans l).trans (w.trans h)) k • restrict T.obj (q.trans l) s =
          restrict T.obj ((q.trans l).trans w) b := by
    have E := T.action W (partialOp O e (w.trans h) k) s ⟨x,m⟩
    rw [← partialRes O e h w,show T.sections W s = a from AddEquiv.apply_symm_apply _ _,ha] at E
    obtain ⟨V,hv,l,i,u⟩ := TopCat.Presheaf.germ_eq O.ring.obj x m hx _ _ (E.trans eq)
    refine ⟨V,hv,l.le,fun Z q => ?_⟩
    rw [← partialRes O e (w.trans h) (q.trans l.le)]
    have eq' : restrict T.obj l.le (partialOp O e (w.trans h) k • s) =
        restrict T.obj i.le b := by
      apply (T.sections V).injective
      rw [T.natural l,T.natural i]
      rw [partialRes O e h w] at u
      exact u
    refine (PresheafOfModules.map_smul T.obj.val (homOfLE (q.trans l.le)).op
      (partialOp O e (w.trans h) k) s).symm.trans ?_
    exact (StrictProof.rr l.le q _).symm.trans
      ((congrArg (restrict T.obj q) eq').trans (StrictProof.rr i.le q _))
  obtain ⟨V,hv,l,ev⟩ := loc j t hr
  choose B mB iB eB using fun k : ↥S => loc k.val 0
    (by rw [hr' _ k.property,map_zero,map_zero])
  let Z := V ⊓ iInf B
  have q : Z ≤ V := inf_le_left
  refine ⟨Z,(q.trans l).trans w,⟨hv,?_⟩,restrict T.obj (q.trans l) s,ev Z q,?_⟩
  ·
    rw [Opens.coe_iInf,Set.mem_iInter]
    exact mB
  · intro k hk
    exact (eB ⟨k,hk⟩ Z (inf_le_right.trans (iInf_le B ⟨k,hk⟩))).trans (StrictProof.rz _)
end

/-! Local lifting in an additional coordinate -/
section
open CategoryTheory.Limits
variable {n : ℕ} (e : coordinateChart B n)
  {L M N K : Modules (operatorSheaf O)}

abbrev onSec {A : Rings X} {M N : Modules A} (f : M ⟶ N) (U : Opens X) :
    Sections M U →ₗ[Scalars A U] Sections N U := (f.val.app (op U)).hom

lemma natSec {A : Rings X} {M N : Modules A} (f : M ⟶ N) (w : V ≤ U) (a : Sections M U) :
    onSec f V (restrict M w a) = restrict N w (onSec f U a) :=
  PresheafOfModules.naturality_apply f.val (homOfLE w).op a

lemma secLift {A : Rings X} {M N K : Modules A} (f : M ⟶ N) (g : N ⟶ K)
    (z : f ≫ g = 0) (ex : (ShortComplex.mk f g z).Exact)
    (t : Sections N U) (ht : onSec g U t = 0) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ w : V ≤ U, x ∈ V ∧ ∃ s : Sections M V, onSec f V s = restrict N w t := by
  let F := SheafOfModules.evaluation A (op U)
  let : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  have he := (ShortComplex.exact_kernel g).map_of_mono_of_preservesKernel F (by dsimp; infer_instance) (by dsimp [F]; infer_instance)
  obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp he t ht
  have := ex.epi_kernelLift
  obtain ⟨V,i,b,eq,m⟩ := Solution.epi_lift (kernel.lift g f z) U a x hx
  refine ⟨V,i.le,m,b,?_⟩
  have h := congrArg (onSec (kernel.ι g) V) eq
  exact (congrArg (fun k : M ⟶ N => onSec k V b) (kernel.lift_ι g f z)).symm.trans
    (h.trans ((natSec (kernel.ι g) i.le a).trans (congrArg (restrict N i.le) ha)))

def closedIn (h : U ≤ chartDomain e) (S : Finset (Fin n)) {M : Modules (operatorSheaf O)}
    (t : Sections M U) : Prop := ∀ j ∈ S, partialOp O e h j • t = 0

lemma resAct (h : U ≤ chartDomain e) (w : V ≤ U) (j : Fin n) (t : Sections M U) :
    partialOp O e (w.trans h) j • restrict M w t = restrict M w (partialOp O e h j • t) := by
  rw [← partialRes O e h w]
  exact (PresheafOfModules.map_smul M.val (homOfLE w).op _ _).symm

lemma closedRes {h : U ≤ chartDomain e} {S : Finset (Fin n)} {t : Sections M U}
    (ht : closedIn O e h S t) (w : V ≤ U) :
    closedIn O e (w.trans h) S (restrict M w t) := by
  intro j hj
  rw [resAct O e h w,ht j hj,StrictProof.rz]

def liftsIn (S : Finset (Fin n)) (f : M ⟶ N) (g : N ⟶ K) : Prop :=
  ∀ (U : Opens X) (h : U ≤ chartDomain e) (t : Sections N U),
    onSec g U t = 0 → closedIn O e h S t → ∀ x : X, x ∈ U →
    ∃ V : Opens X, ∃ w : V ≤ U, x ∈ V ∧ ∃ s : Sections M V,
      onSec f V s = restrict N w t ∧ closedIn O e (w.trans h) S s

def primitives (S : Finset (Fin n)) (j : Fin n) (L : Modules (operatorSheaf O)) : Prop :=
  ∀ (U : Opens X) (h : U ≤ chartDomain e) (s : Sections L U), closedIn O e h S s →
    ∀ x : X, x ∈ U → ∃ V : Opens X, ∃ w : V ≤ U, x ∈ V ∧ ∃ a : Sections L V,
      partialOp O e (w.trans h) j • a = restrict L w s ∧ closedIn O e (w.trans h) S a

lemma insertLift (S : Finset (Fin n)) (j : Fin n) (p : L ⟶ M) (f : M ⟶ N) (g : N ⟶ K)
    (z : p ≫ f = 0) (prev : liftsIn O e S p f) (cur : liftsIn O e S f g)
    (sol : primitives O e S j L) : liftsIn O e (insert j S) f g := by
  intro U h t ht c x hx
  have ct := fun k (m : k ∈ S) => c k (Finset.mem_insert_of_mem m)
  obtain ⟨V,w,m,s,hs,cs⟩ := cur U h t ht ct x hx
  let v := w.trans h
  let r := partialOp O e v j • s
  have fr : onSec f V r = 0 := by
    unfold r v
    rw [map_smul,hs,resAct O e h w,c j (Finset.mem_insert_self _ _),StrictProof.rz]
  have cr : closedIn O e v S r := by
    intro k hk
    unfold r
    rw [← mul_smul,(partialComm O e v k j).eq,mul_smul,cs k hk,smul_zero]
  obtain ⟨W,l,q,b,hb,cb⟩ := prev V v r fr cr x m
  obtain ⟨Z,i,u,a,ha,ca⟩ := sol W (l.trans v) b cb x q
  let d := i.trans l
  refine ⟨Z,d.trans w,u,restrict M d s - onSec p Z a,?_,?_⟩
  · have eq : onSec f Z (onSec p Z a) = 0 := congrArg (fun k : L ⟶ N => onSec k Z a) z
    rw [map_sub,eq,sub_zero,natSec,hs,StrictProof.rr]
  · intro k hk
    rw [smul_sub,← map_smul]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [ha,natSec,hb,StrictProof.rr,resAct O e v d]
      exact sub_self _
    · rw [ca k hk,map_zero,closedRes O e cs d k hk,sub_zero]
end

/-! Induction on the set of coordinates -/
section
variable {n : ℕ} (e : coordinateChart B n)
  {M N K : Modules (operatorSheaf O)}

lemma monoLifts (S : Finset (Fin n)) (f : M ⟶ N) (g : N ⟶ K) [Mono f]
    (z : f ≫ g = 0) (ex : (ShortComplex.mk f g z).Exact) :
    liftsIn O e S f g := by
  intro U h t ht ct x hx
  obtain ⟨V,w,m,s,hs⟩ := secLift f g z ex t ht x hx
  refine ⟨V,w,m,s,hs,fun k hk => ?_⟩
  let F := SheafOfModules.evaluation (operatorSheaf O) (op V)
  have inj : Function.Injective (onSec f V) :=
    (ModuleCat.mono_iff_injective (F.map f)).mp (F.map_mono f)
  apply inj
  rw [map_zero,map_smul,hs,closedRes O e ct w k hk]

lemma injPrimitives (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) [Injective M] :
    primitives O e S j M := by
  intro U h s hs x hx
  obtain ⟨b,hb,cb⟩ := integrateInjective O e h S j hj s hs
  refine ⟨U,le_rfl,hx,b,?_,cb⟩
  rw [hb,StrictProof.rid]

theorem closedLift (I : InjectiveResolution T.obj) (S : Finset (Fin n)) (k : ℕ) :
    liftsIn O e S (I.cocomplex.d k (k+1)) (I.cocomplex.d (k+1) (k+2)) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    intro U h t ht _ x hx
    obtain ⟨V,w,m,s,hs⟩ := secLift _ _ _ (I.exact_succ k) t ht x hx
    exact ⟨V,w,m,s,hs,fun _ u => (Finset.notMem_empty _ u).elim⟩
  | @insert j S hj ih =>
    cases k with
    | zero =>
      exact insertLift O e S j (I.ι.f 0) _ _ I.ι_f_zero_comp_complex_d
        (monoLifts O e S _ _ _ I.exact₀) (ih 0)
        (fun _ h s hs x hx => primitiveTarget O T e h S j hj s hs x hx)
    | succ k =>
      have := I.injective k
      exact insertLift O e S j _ _ _ (I.cocomplex.d_comp_d k (k+1) (k+2))
        (ih k) (ih (k+1)) (injPrimitives O e S j hj)
end

/-! Descend from the horizontal generators -/
section
variable {n : ℕ} (e : coordinateChart B n)
  {M N : Modules (operatorSheaf O)}

lemma allInvisible (h : U ≤ chartDomain e) (P : operators O U)
    (hp : ∀ x : U, P.val x 1 = 0) : invisible O e h Finset.univ P := by
  intro x v hv
  let A := E O e x.val (h x.property)
  let c := coeff n (A v) 0
  have eq : v = OperatorSpec.germScalar O x.val c := by
    apply A.injective
    apply coeff_injective
    funext α
    unfold A
    rw [Econstant]
    have eqK : K n c = K n c * monoG 0 := by simp [monoG]
    rw [eqK,scale,monoCoeff]
    by_cases z : α = 0
    · rw [ite_eq_left z,mul_one,z]
    rw [ite_eq_right z,mul_zero]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp z
    have l := step_le.mpr (Nat.pos_of_ne_zero hj)
    have a := partialCoeff O e h j x v (α-step j)
    rw [hv j (Finset.mem_univ j),map_zero,map_zero,Pi.zero_apply,
      show α - step j + step j = α by ext k; exact Nat.sub_add_cancel (l k)] at a
    exact (mul_eq_zero.mp a.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero ((α-step j) j))
  have r := (operator_regular O P).1 x c 1
  rw [mul_one,hp,mul_zero] at r
  exact (congrArg (P.val x) eq).trans r

abbrev chartLE (hi : U ≤ R.V i) : U ≤ chartDomain (D.chart i) :=
  hi.trans ((R.valid i).2.1.trans (D.inside i))

lemma vecClosed (hi : U ≤ R.V i) (p : Fin (D.rank i)) :
    closedIn O (D.chart i) (chartLE D R hi) Finset.univ (M := model O D R)
      (vec O D R b hi p) := by
  intro j _
  let P := partialOp O (D.chart i) (chartLE D R hi) j
  apply extCoord O D R hi
  intro x k
  rw [map_zero]
  change P.val x (Solution.cg O x.val (Horizontal.entry D R.F i i x.val k p)) = 0
  by_cases hk : k = p
  · subst k
    simpa [Horizontal.entry,b.1 i x.val ((R.valid i).2.1 (hi x.property)),P] using
      partialZero O (D.chart i) (chartLE D R hi) j x
  · simp [Horizontal.entry,b.1 i x.val ((R.valid i).2.1 (hi x.property)),hk]

lemma basisSurj (hi : U ≤ R.V i) :
    Function.Surjective (familyMap (model O D R) (basis O D R b i) hi) := by
  intro s
  obtain ⟨a,_,eq⟩ := orderZero O D R hi b s
  exact ⟨a,eq⟩

variable (hi : U ≤ R.V i) (s : Fin (D.rank i) → Sections M U)
    (hs : ∀ p, closedIn O (D.chart i) (chartLE D R hi) Finset.univ (s p))

include hs in
lemma kerLE (w : W ≤ U) :
    LinearMap.ker (familyMap (model O D R) (basis O D R b i) (w.trans hi)) ≤
      LinearMap.ker (familyMap M s w) := by
  intro a ha
  have z := (relIff O D R b (w.trans hi) a).mp ha
  apply LinearMap.mem_ker.mpr
  change (∑ p, a p • restrict M w (s p)) = 0
  apply Finset.sum_eq_zero
  intro p _
  exact invisibleKill O (D.chart i) (w.trans (chartLE D R hi)) Finset.univ (a p)
    (allInvisible O (D.chart i) (w.trans (chartLE D R hi)) _ (z p))
    _ (closedRes O (D.chart i) (hs p) w)

def extendOn (hb : ∀ p, closedIn O (D.chart i) (chartLE D R hi) Finset.univ (s p)) (w : W ≤ U) :
    Sec O D R W →ₗ[Scalars (operatorSheaf O) W] Sections M W :=
  LinearMap.liftOfSurjective (basisSurj O D R b (w.trans hi))
    ⟨familyMap M s w,kerLE O D R b hi s hb w⟩

lemma extendFamily (w : W ≤ U) (a : Fin (D.rank i) → Scalars (operatorSheaf O) W) :
    extendOn O D R b hi s hs w (familyMap (model O D R) (basis O D R b i) (w.trans hi) a) =
    familyMap M s w a := LinearMap.equivOfSurjective_apply _ _

def extendMap (hb : ∀ p, closedIn O (D.chart i) (chartLE D R hi) Finset.univ (s p)) :
    H (model O D R) M U where
  app W := ModuleCat.ofHom (X := Sections (model O D R) W.unop.left)
    (Y := Sections M W.unop.left) (extendOn O D R b hi s hb W.unop.hom.le)
  naturality := by
    intro W Z j
    ext t
    let w := W.unop.hom.le
    let l := j.unop.left.le
    obtain ⟨a,rfl⟩ := basisSurj O D R b (w.trans hi) t
    change extendOn O D R b hi s hb (l.trans w)
      (restrict (model O D R) l (familyMap (model O D R) _ _ a)) =
      restrict M l (extendOn O D R b hi s hb w _)
    rw [familyMap_restrict,extendFamily,extendFamily,familyMap_restrict]
end

/-! Local lifting of module morphisms -/
section
variable {M N K : Modules (operatorSheaf O)}

def atOpen (f : H (model O D R) N U) (w : V ≤ U) :
    Sec O D R V →ₗ[Scalars (operatorSheaf O) V] Sections N V :=
  (f.app (op (Over.mk (homOfLE w)))).hom

lemma atRes (f : H (model O D R) N U) (w : V ≤ U) (l : W ≤ V) (s : Sec O D R V) :
    atOpen O D R f (l.trans w) (restrict (model O D R) l s) =
      restrict N l (atOpen O D R f w s) := by
  let j : Over.mk (homOfLE (l.trans w)) ⟶ Over.mk (homOfLE w) := Over.homMk (homOfLE l)
  exact PresheafOfModules.naturality_apply f j.op s

lemma extendLift (hi : V ≤ R.V i) (w : V ≤ U) (f : M ⟶ N)
    (g : H (model O D R) N U) (s : Fin (D.rank i) → Sections M V)
    (hs : ∀ p, closedIn O (D.chart i) (chartLE D R hi) Finset.univ (s p))
    (he : ∀ p, onSec f V (s p) = atOpen O D R g w (vec O D R b hi p)) :
    extendMap O D R b hi s hs ≫ (cut _ V).map f = SolutionSpec.res (homOfLE w) g := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  let Z := W.unop.left
  let l : Z ≤ V := W.unop.hom.le
  obtain ⟨a,rfl⟩ := basisSurj O D R b (l.trans hi) t
  change onSec f Z (extendOn O D R b hi s hs l
    (familyMap (model O D R) (basis O D R b i) (l.trans hi) a)) =
    atOpen O D R g (l.trans w) (familyMap (model O D R) (basis O D R b i) (l.trans hi) a)
  rw [extendFamily]
  change onSec f Z (∑ p, a p • restrict M l (s p)) =
    atOpen O D R g (l.trans w) (∑ p, a p • restrict (model O D R) l (vec O D R b hi p))
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul,map_smul,natSec,he,atRes]

include b in
lemma localLift (f : M ⟶ N) (q : N ⟶ K)
    (hf : ∀ i, liftsIn O (D.chart i) Finset.univ f q)
    (g : H (model O D R) N U) (hg : g ≫ (cut _ U).map q = 0) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ w : V ≤ U, x ∈ V ∧ ∃ a : H (model O D R) M V,
      a ≫ (cut _ V).map f = SolutionSpec.res (homOfLE w) g := by
  let W := U ⊓ R.V x
  have hw : x ∈ W := ⟨hx,(R.valid x).1⟩
  have w : W ≤ U := inf_le_left
  have j : W ≤ R.V x := inf_le_right
  let t (p) := atOpen O D R g w (vec O D R b j p)
  have ht (p) : onSec q W (t p) = 0 :=
    congrArg (fun r : H (model O D R) K U => atOpen O D R r w (vec O D R b j p)) hg
  have ct (p) : closedIn O (D.chart x) (chartLE D R j) Finset.univ (t p) := by
    intro k m
    unfold t
    rw [← map_smul,vecClosed O D R b j p k m,map_zero]
  choose B l m a ha using fun p => hf x W (chartLE D R j) (t p) (ht p) (ct p) x hw
  let V := W ⊓ iInf B
  have v : V ≤ W := inf_le_left
  have u (p) : V ≤ B p := inf_le_right.trans (iInf_le B p)
  have hv : x ∈ V := by
    refine ⟨hw,?_⟩
    rw [Opens.coe_iInf,Set.mem_iInter]
    exact m
  let s (p) := restrict M (u p) (a p)
  have cs (p) : closedIn O (D.chart x) (chartLE D R (v.trans j)) Finset.univ (s p) :=
    closedRes O _ (ha p).2 (u p)
  refine ⟨V,v.trans w,hv,extendMap O D R b (v.trans j) s cs,
    extendLift O D R b (v.trans j) (v.trans w) f g s cs ?_⟩
  intro p
  unfold s
  rw [natSec,(ha p).1,StrictProof.rr]
  exact (atRes O D R g w v (vec O D R b j p)).symm
end

/-! Exactness after sheafification -/
section
set_option synthInstance.maxHeartbeats 100000
open CategoryTheory.Limits

lemma localExact (S : ShortComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} ℂ))
    (h : ∀ (U : Opens X) (a : S.X₂.obj (op U)), S.g.app (op U) a = 0 →
      ∀ x : X, x ∈ U → ∃ V : Opens X, ∃ w : V ≤ U, x ∈ V ∧ ∃ t : S.X₁.obj (op V),
        S.f.app (op V) t = S.X₂.map (homOfLE w).op a) :
    (S.map (sh X)).Exact := by
  let q := kernel.lift S.g S.f S.zero
  have ls : TopCat.Presheaf.IsLocallySurjective q := by
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U a x hx
    have z : S.g.app (op U) ((kernel.ι S.g).app (op U) a) = 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition S.g) (op U)) a
    obtain ⟨V,w,m,t,ht⟩ := h U _ z x hx
    refine ⟨V,w,⟨t,?_⟩,m⟩
    apply (ModuleCat.mono_iff_injective ((kernel.ι S.g).app (op V))).mp (by infer_instance)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (kernel.lift_ι S.g S.f S.zero) (op V)) t).trans
      (ht.trans (ConcreteCategory.congr_hom ((kernel.ι S.g).naturality (homOfLE w).op) a).symm)
  have sur : Sheaf.IsLocallySurjective ((sh X).map q) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ _).mpr ls
  let K := ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition _)
  have he : K.Exact := ShortComplex.exact_kernel _
  let φ : S ⟶ K := {
    τ₁ := q
    τ₂ := 𝟙 _
    τ₃ := 𝟙 _
    comm₁₂ := by exact (kernel.lift_ι S.g S.f S.zero).trans (Category.comp_id S.f).symm
    comm₂₃ := by exact (Category.id_comp S.g).trans (Category.comp_id S.g).symm }
  let ψ := (sh X).mapShortComplex.map φ
  have : Epi ψ.τ₁ := Sheaf.epi_of_isLocallySurjective ((sh X).map q)
  have : IsIso ψ.τ₂ := by change IsIso ((sh X).map (𝟙 S.X₂)); infer_instance
  have : Mono ψ.τ₃ := by change Mono ((sh X).map (𝟙 S.X₃)); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mpr (he.map (sh X))

include b in
theorem higher (I : InjectiveResolution T.obj) (k : ℕ) :
    (SolutionSpec.sol O T I (model O D R)).ExactAt (k+1) := by
  rw [HomologicalComplex.exactAt_iff' _ k (k+1) (k+2) (by simp) (by simp)]
  let S := ShortComplex.mk _ _ (I.cocomplex.d_comp_d k (k+1) (k+2))
  apply localExact (Solution.postComplex T.scalars (model O D R) S)
  intro U a ha x hx
  exact localLift O D R b S.f S.g (fun i => closedLift O T (D.chart i) I Finset.univ k)
    (U := U) a ha x hx

theorem flatConnection : connectionType.{u} := by
  intro X B O D b
  obtain ⟨V,F,h,l⟩ := Horizontal.reduction D
  let R : Reduction D := ⟨V,F,h,l⟩
  obtain ⟨hr,hc,hf,_⟩ := geometry O D R b
  exact ⟨R,model O D R,hr,hc,hf,fun T I =>
    ⟨higher O D R b T I,horizontalDual O D R b T I⟩⟩
end

end JointExpansions.AN19.Connection
