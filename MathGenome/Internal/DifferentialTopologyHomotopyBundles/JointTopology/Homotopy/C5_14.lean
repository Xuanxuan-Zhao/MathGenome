import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHirschLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFibrationComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport

noncomputable section
universe u
namespace JointTopology.Homotopy.C5_14
open HCG (K forgetK)
open scoped Simplicial
open P202.Cellular HCG.Spec HUniversalPrimitive HUniversalPrimitive.Spec
open HReplacements.Spec PL PL.Integration Twist HHirschDisk HHirschDisk.Spec
open HHirschLayer HHirschLayer.Spec
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Limits
variable {A B : CDGA.{u}} {C D : ℕ → CDGA.{u}}

structure Complete (R : ∀ n, CDGA.Hom A (C n)) : Prop where
  sep : ∀ x y, (∀ n, (R n).toAlgHom x = (R n).toAlgHom y) → x = y
  glue : ∀ x : ℕ → A, Bounded (fun _ => A) x →
    (∀ n, (R n).toAlgHom (x (n+1)) = (R n).toAlgHom (x n)) →
    ∃ a, ∀ n, (R n).toAlgHom a = (R n).toAlgHom (x n)

/-- Compatible primitives on quotients, represented by arbitrary global lifts.
Truncate only after recursion to ensure a uniform bound on total degrees. -/
theorem tower (R : ∀ n, CDGA.Hom A (C n)) (T : ∀ n, CDGA.Hom B (D n))
    (F : CDGA.Hom A B) (cr : Complete R) (ct : Complete T)
    (zr : ∀ a, (R 0).toAlgHom a = 0) (zt : ∀ b, (T 0).toAlgHom b = 0)
    (sq : ∀ n a, a ∈ ker (R n) → F.toAlgHom a ∈ ker (T n))
    (layer : ∀ n x, x ∈ ker (R n) → ∀ y, y ∈ ker (T n) →
      A.d x = 0 → F.toAlgHom x = B.d y →
      ∃ a ∈ ker (R n), x - A.d a ∈ ker (R (n+1)) ∧
      ∃ b ∈ ker (T n), y - (F.toAlgHom a + B.d b) ∈ ker (T (n+1))) :
    F.IsQuasiIso := by
  classical
  rw [quasi_iff]
  apply pairIso
  intro x _ y _ dx dy
  change F.toAlgHom x = B.d y at dy
  let Q (n : ℕ) (z : A × B) := x - A.d z.1 ∈ ker (R n) ∧
    y - (F.toAlgHom z.1 + B.d z.2) ∈ ker (T n)
  have step (n : ℕ) (z : {z // Q n z}) :
      ∃ w : {w // Q (n+1) w}, (R n).toAlgHom w.val.1 = (R n).toAlgHom z.val.1 ∧
        (T n).toAlgHom w.val.2 = (T n).toAlgHom z.val.2 := by
    obtain ⟨⟨a,b⟩,ha,hb⟩ := z
    change x - A.d a ∈ ker (R n) at ha
    change y - (F.toAlgHom a + B.d b) ∈ ker (T n) at hb
    obtain ⟨c,hc,e,d,hd,k⟩ := layer n _ ha _ hb (by rw [map_sub,dx,A.square,sub_zero])
      (by rw [map_sub,dy,F.chain,map_sub,map_add,B.square,add_zero])
    change (R n).toAlgHom c = 0 at hc
    change (T n).toAlgHom d = 0 at hd
    refine ⟨⟨(a+c,b+d),?_,?_⟩,by simp [hc],by simp [hd]⟩
    · change x - A.d (a+c) ∈ _
      rwa [map_add,← sub_sub]
    · change y - (F.toAlgHom (a+c) + B.d (b+d)) ∈ _
      rw [map_add,map_add,add_add_add_comm,← sub_sub]
      exact k
  let z : ∀ n, {z // Q n z} := Nat.rec ⟨(0,0),zr _,zt _⟩ (fun n a => (step n a).choose)
  obtain ⟨N,hN⟩ := bounded_const (I := Unit) A x
  obtain ⟨M,hM⟩ := bounded_const (I := Unit) B y
  let L := max N M
  obtain ⟨a,ha⟩ := cr.glue _ (bounded_cut (A := fun _ : ℕ => A) (L+1) (fun n => (z n).val.1))
    (fun n => by rw [← cut_map,← cut_map]; exact congrArg _ (step n (z n)).choose_spec.1)
  obtain ⟨b,hb⟩ := ct.glue _ (bounded_cut (A := fun _ : ℕ => B) L (fun n => (z n).val.2))
    (fun n => by rw [← cut_map,← cut_map]; exact congrArg _ (step n (z n)).choose_spec.2)
  refine ⟨a,trivial,cr.sep _ _ ?_,b,trivial,ct.sep _ _ ?_⟩
  · intro n
    have h := (z n).property.1
    change (R n).toAlgHom (x - A.d (z n).val.1) = 0 at h
    rw [map_sub,sub_eq_zero] at h
    have ex := cut_eq A (L+2) x (fun i hi => hN () i (by unfold L at hi; omega))
    rw [(R n).chain,ha,← (R n).chain,← cut_d,← ex,← cut_map,h,cut_map]
  · intro n
    have h := (z n).property.2
    change (T n).toAlgHom (y - (F.toAlgHom (z n).val.1 + B.d (z n).val.2)) = 0 at h
    rw [map_sub,sub_eq_zero] at h
    have e := sq n (a - cut A (L+1) (z n).val.1) (by
      change (R n).toAlgHom _ = 0
      rw [map_sub,ha,sub_self])
    change (T n).toAlgHom (F.toAlgHom _) = 0 at e
    rw [map_sub,map_sub,sub_eq_zero] at e
    have ey := cut_eq B (L+1) y (fun i hi => hM () i (by unfold L at hi; omega))
    rw [AlgHom.toLinearMap_apply,map_add,e,(T n).chain,hb,← (T n).chain,
      ← cut_d,← cut_map F,← ey,← cut_map,h,cut_map]
    simp only [cut,map_add,Finset.sum_add_distrib]

end Limits

section TensorLimit
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (E : Ext.{0,u,u} V) (G : ℕ → Ext.{0,u,u} V)
    (r : ∀ n, CDGA.Hom E.A (G n).A) (R : ∀ n, CDGA.Hom E.T (G n).T)

lemma completeExt (hOver : ∀ n, E.Over (G n) (r n) (R n))
    (finite : ∀ k, FiniteDimensional ℚ (lambdaGrade V k)) (h : Complete r) :
    Complete R := by
  classical
  constructor
  · intro x y eq
    suffices ∀ z, (∀ n, (R n).toAlgHom z = 0) → z = 0 from
      sub_eq_zero.mp (this (x-y) (by intro n; rw [map_sub,eq,sub_self]))
    intro z hz
    obtain ⟨m,hm⟩ := bounded_stage (fun _ : Unit => E) (bounded_const E.T z)
    have mem : z ∈ E.F m := hm ()
    clear hm
    induction m generalizing z with
    | zero => rwa [Ext.F,Ext.start,Submodule.mem_bot] at mem
    | succ m ih =>
      let c := Module.Basis.ofVectorSpace ℚ ↥(lambdaGrade V m)
      have zero (j) : E.coeff c j z = 0 := h.sep _ _ (fun n => by
        rw [← E.coeff_map _ c (hOver n),hz,map_zero,map_zero])
      obtain ⟨S,k⟩ := E.expand c mem
      apply ih z hz
      simpa [zero,Ext.term] using k S le_rfl
  · intro x bx hx
    obtain ⟨m,hm⟩ := bounded_stage G (bx.map R)
    induction m generalizing x with
    | zero =>
      refine ⟨0,fun n => ?_⟩
      have k := hm n
      rw [Ext.F,Ext.start,Submodule.mem_bot] at k
      exact (map_zero _).trans k.symm
    | succ m ih =>
      let _ := finite m
      let c := Module.Basis.ofVectorSpace ℚ ↥(lambdaGrade V m)
      let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℚ ↥(lambdaGrade V m))
      have glue (j) := h.glue _ (bounded_coeff (fun _ : ℕ => E) c bx j)
        (fun n => by
          rw [← E.coeff_map _ c (hOver n),← E.coeff_map _ c (hOver n),hx])
      choose a ha using glue
      let t := E.assemble c Finset.univ a
      have lower (n) : (R n).toAlgHom (x n - t) ∈ (G n).F m := by
        obtain ⟨S,k⟩ := (G n).expand c (hm n)
        have e (j) : (r n).toAlgHom (a j) = (G n).coeff c j ((R n).toAlgHom (x n)) :=
          (ha j n).trans (E.coeff_map _ c (hOver n) j _).symm
        unfold t
        rw [map_sub,assemble_map E c _ (hOver n)]
        simp_rw [e]
        exact k Finset.univ (Finset.subset_univ _)
      obtain ⟨y,hy⟩ := ih _ (bx.sub (bounded_const E.T t))
        (fun n => by rw [map_sub,map_sub,hx]) lower
      refine ⟨y+t,fun n => ?_⟩
      rw [map_add,hy,map_sub,sub_add_cancel]
end TensorLimit

section Forms
open P202Specs.SingularChains P202Specs.RelativeSingularChains
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]

abbrev pieceRes (A : ℕ → Set X) (n : ℕ) := pull P (incl (A n))

def Covers (A : ℕ → Set X) : Prop :=
  ∀ (m : SimplexCategory) (s : (sing X).obj (op m)),
    ∃ n, s ∈ Set.range ((TopCat.toSSet.map (TopCat.ofHom (incl (A n)))).app (op m))

lemma coversCW [CWStructure B] (p : C(X,B)) :
    Covers (fun n => p ⁻¹' skeletonLT B n) := by
  rintro ⟨m⟩ s
  obtain ⟨L,hL,h⟩ := CWTopology.compactMap (p.comp (simplexEquiv (TopCat.of X) m s))
  obtain ⟨n,hn⟩ := P202.Homology.CellularComparison.finiteSubcomplex_bounded B L hL
  let Q : Pair.{u} := ⟨TopCat.of X,p ⁻¹' skeletonLT B n⟩
  exact ⟨n,(P202.RelativeSingularChains.simplex_image Q m s).mpr
    (fun z => hn (h ⟨z,rfl⟩))⟩

lemma resMono {U V : Set X} (h : U ⊆ V) {a b : Alg P X}
    (e : (pull P (incl V)).toAlgHom a = (pull P (incl V)).toAlgHom b) :
    (pull P (incl U)).toAlgHom a = (pull P (incl U)).toAlgHom b := by
  let f : C(↥U,↥V) := ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩
  have k := congrArg (pull P f).toAlgHom e
  rw [pull_comp,pull_comp] at k
  exact k

lemma glueGrade (A : ℕ → Set X) (mono : Monotone A) (cov : Covers A)
    (i : ℕ) (x : ℕ → Alg P X) (hg : ∀ n, x n ∈ (Alg P X).grade i)
    (hx : ∀ n, (pieceRes P A n).toAlgHom (x (n+1)) = (pieceRes P A n).toAlgHom (x n)) :
    ∃ a, ∀ n, (pieceRes P A n).toAlgHom a = (pieceRes P A n).toAlgHom (x n) := by
  classical
  choose idx hi using cov
  let Q := P.obj (sing X)
  let w : Family S (sing X) := fun m s => (Q.ev m s).toAlgHom (x (idx m s))
  have stable (m : SimplexCategory) (s : (sing X).obj (op m)) (n : ℕ)
      (hs : s ∈ Set.range ((TopCat.toSSet.map (TopCat.ofHom (incl (A n)))).app (op m)))
      (j : ℕ) (hj : n ≤ j) :
      (Q.ev m s).toAlgHom (x j) = (Q.ev m s).toAlgHom (x n) := by
    obtain ⟨t,rfl⟩ := hs
    have eq : (pieceRes P A n).toAlgHom (x j) = (pieceRes P A n).toAlgHom (x n) := by
      induction hj with
      | refl => rfl
      | step h ih => exact (resMono P (mono h) (hx _)).trans ih
    exact (P.eval_pull _ _ m t).symm.trans ((congrArg
      ((P.obj (sing ↥(A n))).ev m t).toAlgHom eq).trans (P.eval_pull _ _ m t))
  have hw : Compatible S (sing X) w := by
    intro m l f s
    let t := (sing X).map f.op s
    let j := max (idx l s) (idx m t)
    change (S.pull f).toAlgHom ((Q.ev l s).toAlgHom (x (idx l s))) =
      (Q.ev m t).toAlgHom (x (idx m t))
    rw [← stable l s _ (hi l s) j (le_max_left ..),
      ← stable m t _ (hi m t) j (le_max_right ..)]
    exact Q.compatible (x j) f s
  obtain ⟨a,_,ha⟩ := Q.realize i w hw (fun m s => (Q.ev m s).graded (hg _))
  refine ⟨a,fun n => (P.obj (sing ↥(A n))).separate _ _ ?_⟩
  intro m t
  let f := TopCat.toSSet.map (TopCat.ofHom (incl (A n)))
  let s := f.app (op m) t
  let j := max (idx m s) n
  exact (P.eval_pull f a m t).trans ((ha m s).trans
    ((stable m s _ (hi m s) j (le_max_left ..)).symm.trans
      ((stable m s n ⟨t,rfl⟩ j (le_max_right ..)).trans (P.eval_pull f _ m t).symm)))

lemma formsComplete (A : ℕ → Set X) (mono : Monotone A) (cov : Covers A) :
    Complete (pieceRes P A) := by
  constructor
  · intro a b eq
    apply (P.obj (sing X)).separate
    intro m s
    obtain ⟨n,t,rfl⟩ := cov m s
    let f := TopCat.toSSet.map (TopCat.ofHom (incl (A n)))
    exact (P.eval_pull f a m t).symm.trans ((congrArg
      ((P.obj (sing ↥(A n))).ev m t).toAlgHom (eq n)).trans (P.eval_pull f b m t))
  · rintro x ⟨N,hN⟩ hx
    have g (i) := glueGrade P A mono cov i (fun n => pr (Alg P X) i (x n))
      (fun _ => pr_grade _ _) (fun n => by rw [← pr_map,← pr_map,hx])
    choose a ha using g
    refine ⟨∑ i ∈ Finset.range N, a i, fun n => ?_⟩
    rw [map_sum,← cut_eq _ N (x n) (hN n)]
    simp only [ha,cut,map_sum]

lemma emptyAlg [IsEmpty X] (a : Alg P X) : a = 0 := by
  apply (P.obj (sing X)).separate
  rintro ⟨m⟩ s
  exact isEmptyElim (simplexEquiv (TopCat.of X) m s (Convexity.StdSimplex.single 0))

end Forms

section Weak
open HomologicalComplex P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202.Topology HPi.Spec
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
abbrev emptyPair (X : Type u) [TopologicalSpace X] : Pair.{u} := ⟨TopCat.of X,∅⟩
abbrev chains := ordinaryFunctor.{0,0,u} ℤ ℤ

lemma emptyProj (X : Type u) [TopologicalSpace X] :
    IsIso (P202Specs.RelativeSingularChains.projection chains (emptyPair X)) := by
  apply Limits.cokernel.π_of_zero
  ext i : 1
  let : IsEmpty (emptyPair X).sub := ⟨fun x => x.property⟩
  exact (P202.SingularDegreeZero.emptyOrdinaryX ℤ ℤ (emptyPair X).sub i).eq_of_src _ _

def asPair (f : C(X,Y)) : emptyPair X ⟶ emptyPair Y :=
  ⟨TopCat.ofHom f, fun _ h => h.elim⟩

lemma weakChains [Generated X] [Generated Y] (f : C(X,Y)) (h : weakEquivalence f) :
    homotopyEquivalences _ _ (relativeMap chains (asPair f)) := by
  have e : homotopyEquivalences _ _ (chains.map (TopCat.ofHom f)) :=
    (homotopyEquivalences_extendMap_iff (chainMap ℤ ℤ (TopCat.ofHom f))
      (degreeEmbedding 0)).mpr (C2_4.weakHomology.{u,0} f h).1
  let := emptyProj X
  let := emptyProj Y
  obtain ⟨t,ht⟩ := e
  let a := asIso (P202Specs.RelativeSingularChains.projection chains (emptyPair X))
  let b := asIso (P202Specs.RelativeSingularChains.projection chains (emptyPair Y))
  refine ⟨((HomotopyEquiv.ofIso a.symm).trans t).trans (HomotopyEquiv.ofIso b),?_⟩
  change (a.inv ≫ t.hom) ≫ b.hom = _
  rw [ht, Category.assoc, Iso.inv_comp_eq]
  exact (projection_map chains (asPair f)).symm

def forgetMap (X : Type u) [TopologicalSpace X] : C(K X,X) := ⟨forgetK,HCGMaps.forgetContinuous⟩
lemma forgetIso (X : Type u) [TopologicalSpace X] :
    IsIso (TopCat.toSSet.map (TopCat.ofHom (forgetMap X))) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  constructor
  · intro a b eq
    apply (simplexEquiv (TopCat.of (K X)) n).injective
    apply ContinuousMap.ext
    intro t
    exact forgetK.injective (congrArg (fun z => simplexEquiv (TopCat.of X) n z t) eq)
  · intro s
    let a := simplexEquiv (TopCat.of X) n s
    let : T2Space (Convexity.StdSimplex ℝ (Fin (n+1))) := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    let := HCGMaps.raiseProbes.{0,u} (Convexity.StdSimplex ℝ (Fin (n+1)))
    let b : C(_, K X) := ⟨_,HCGMaps.liftContinuous a.continuous⟩
    refine ⟨(simplexEquiv (TopCat.of (K X)) n).symm b,?_⟩
    apply (simplexEquiv (TopCat.of X) n).injective
    apply ContinuousMap.ext
    intro t
    change forgetK (simplexEquiv (TopCat.of (K X)) n ((simplexEquiv (TopCat.of (K X)) n).symm b) t) = _
    rw [Equiv.apply_symm_apply]
    rfl

variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
open HHirschLayer.Singular

lemma weakPLGenerated [Generated X] [Generated Y] (f : C(X,Y)) (h : weakEquivalence f) :
    (pull P f).IsQuasiIso := by
  obtain ⟨J,hJ⟩ := Integration.existence S
  obtain ⟨G,d,ev,del,ch,nat,_⟩ := Compare.deRham P J hJ
  let M : Compare.Data P J := ⟨G,d,ev,del,ch,nat⟩
  let g := fun _ : PUnit.{u+1} => asPair f
  have hs : Splitting (fun i => rm (g i)) := by
    obtain ⟨e,he⟩ := weakChains f h
    change e.hom = rm (asPair f) at he
    intro D
    constructor
    · intro b
      refine ⟨e.inv ≫ b PUnit.unit,?_⟩
      rintro ⟨⟩
      have k := e.homotopyHomInvId.compRight (b PUnit.unit)
      rw [he,Category.assoc,Category.id_comp] at k
      exact ⟨k⟩
    · intro a b eq
      have k := (eq PUnit.unit).some.compLeft e.inv
      have ha := e.homotopyInvHomId.compRight a
      have hb := e.homotopyInvHomId.compRight b
      rw [he,Category.assoc,Category.id_comp] at ha hb
      exact ⟨ha.symm.trans (k.trans hb)⟩
  have comp := relativeForms M hJ g hs
  rw [quasi_iff]
  apply pairIso
  intro x _ y _ dx dy
  let : IsEmpty ↥(emptyPair X).subspace := ⟨fun z => z.property⟩
  let : IsEmpty ↥(emptyPair Y).subspace := ⟨fun z => z.property⟩
  obtain ⟨a,_,ha,b,_,_,hb⟩ := comp x (emptyAlg P _) (fun _ => y)
    (bounded_const (Alg P X) y) (fun _ => emptyAlg P _) dx (fun _ => dy)
  exact ⟨a,trivial,ha,b PUnit.unit,trivial,hb PUnit.unit⟩

lemma weakPL [Generated X] (f : C(X,Y)) (h : weakEquivalence f) :
    (pull P f).IsQuasiIso := by
  let g : C(X,K Y) := ⟨_,HCGMaps.liftContinuous f.continuous⟩
  have hg := weakPLGenerated P g ((HWeakLaws.twoOfThree g (forgetMap Y)).2.1
    (HCGMaps.weak Y).choose_spec h)
  let F := TopCat.toSSet.map (TopCat.ofHom (forgetMap Y))
  let : IsIso F := forgetIso Y
  have hf : (P.pull F).IsQuasiIso := by
    rw [quasi_iff]
    simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,
      sub_eq_zero,AlgHom.toLinearMap_apply]
    constructor
    · intro x _ y hy
      refine ⟨(P.pull (inv F)).toAlgHom y,?_⟩
      rw [← (P.pull _).chain,← hy,← P.composition,IsIso.inv_hom_id,P.identity]
    · intro y hy
      refine ⟨(P.pull (inv F)).toAlgHom y,by rw [← (P.pull _).chain,hy,map_zero],0,?_⟩
      rw [← P.composition,IsIso.hom_inv_id,P.identity,sub_self,map_zero]
  have e : (pull P f).onCohomology = (pull P g).onCohomology.comp (P.pull F).onCohomology := by
    apply AlgHom.ext
    intro a
    exact (Bridge.pullH (P := P) g (forgetMap Y) a).symm
  unfold CDGA.Hom.IsQuasiIso at *
  rw [e]
  change Function.Bijective ((pull P g).onCohomology ∘ (P.pull F).onCohomology)
  exact Function.Bijective.comp hg hf

end Weak

section Skeleta
open P202.Topology.HomotopyExtension
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
  {B E : Type u} [TopologicalSpace B] [TopologicalSpace E]
  {ι : Type} {m : ℕ} {ω : ι → Form P B (m+2)}

lemma nestedKer (A Z : Set B) (h : A ⊆ Z)
    (U : Extension (Alg P B) (m+1) ω)
    (L : Extension (Alg P ↥A) (m+1) (fun i => res P (incl A) _ (ω i)))
    (G : Extension (Alg P ↥Z) (m+1) (fun i => res P (incl Z) _ (ω i)))
    (M : Extension (Alg P ↥((incl Z) ⁻¹' A)) (m+1)
      (fun i => res P (incl ((incl Z) ⁻¹' A)) _ (res P (incl Z) _ (ω i))))
    (R : CDGA.Hom U.T L.T) (H : CDGA.Hom U.T G.T) (T : CDGA.Hom G.T M.T)
    (hr : (asExt U).Over (asExt L) (pull P (incl A)) R)
    (hg : (asExt U).Over (asExt G) (pull P (incl Z)) H)
    (ht : (asExt G).Over (asExt M) (pull P (incl ((incl Z) ⁻¹' A))) T)
    (z : U.T) : z ∈ ker R ↔ H.toAlgHom z ∈ ker T := by
  let W := (incl Z) ⁻¹' A
  let i : C(↥A,↥W) := ⟨fun a => ⟨⟨a.val,h a.property⟩,a.property⟩,by fun_prop⟩
  constructor
  · exact kernelBaseChange P A W (incl Z) (fun _ hx => hx) U L G M R H T hr hg ht z
  · have e (a) : (compose T H).toAlgHom (U.l.toAlgHom a) =
        M.l.toAlgHom ((pull P ((incl Z).comp (incl W))).toAlgHom a) := by
      change T.toAlgHom (H.toAlgHom _) = _
      rw [show H.toAlgHom (U.l.toAlgHom a) = G.l.toAlgHom ((pull P (incl Z)).toAlgHom a)
        from Ext.over_left _ _ hg a,← pull_comp]
      exact Ext.over_left _ _ ht _
    apply factors U M (compose T H) (pull P ((incl Z).comp (incl W))) e
      (fun j => (congrArg T.toAlgHom (Ext.over_right _ _ hg _)).trans
        (Ext.over_right _ _ ht _)) R (compose L.l (pull P i)) _ z
    intro a
    change _ = L.l.toAlgHom ((pull P i).toAlgHom _)
    rw [pull_comp]
    exact Ext.over_left _ _ hr _

lemma nestedForms (A Z : Set E) (h : A ⊆ Z) (z : Alg P E) :
    z ∈ relative P A ↔ (pull P (incl Z)).toAlgHom z ∈ relative P ((incl Z) ⁻¹' A) := by
  let W := (incl Z) ⁻¹' A
  let i : C(↥A,↥W) := ⟨fun a => ⟨⟨a.val,h a.property⟩,a.property⟩,by fun_prop⟩
  constructor
  · exact relativeAlong P (incl Z) W A (fun _ hx => hx) _
  · intro hz
    change (pull P (incl W)).toAlgHom ((pull P (incl Z)).toAlgHom z) = 0 at hz
    have e := congrArg (pull P i).toAlgHom hz
    rw [pull_comp,pull_comp,map_zero] at e
    exact e

variable [CWStructure B] (p : C(E,B))
def stageFiber (n : ℕ) (x : ↥(skeletonLT B (n+1))) :
    FiberAt (projection p n) x ≃ₜ FiberAt p x.val where
  toFun z := ⟨z.val.val,congrArg Subtype.val z.property⟩
  invFun z := ⟨⟨z.val,show p z.val ∈ skeletonLT B (n+1) from z.property.symm ▸ x.property⟩,
    Subtype.ext z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma overCW [Generated B] [Generated E] [Fintype ι]
    (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p)
    (hω : ∀ i, (Alg P B).d (ω i).val = 0)
    (U : Extension (Alg P B) (m+1) ω) (F : CDGA.Hom U.T (Alg P E))
    (hf : ∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a)
    (free : ∀ x, FreeOnFiber P p x (F.toAlgHom.comp U.j)) : F.IsQuasiIso := by
  classical
  let A := skeletonLT B
  let Z := fun n => p ⁻¹' A n
  have mono : Monotone A := fun _ _ h => skeletonLT_mono h
  have mz : Monotone Z := fun _ _ h => Set.preimage_mono (mono h)
  choose G R hr using fun n => baseChange P U hω (incl (A n))
  have cr := completeExt (asExt U) (fun n => asExt (G n)) (pieceRes P A) R hr
    (finiteGrade ι m) (formsComplete P A mono (coversCW (ContinuousMap.id B)))
  have ct := formsComplete P Z mz (coversCW p)
  have a0 : A 0 = ∅ := by simp [A,skeletonLT]
  have z0 : Z 0 = ∅ := by simp [Z,a0]
  let : IsEmpty ↥(A 0) := ⟨fun x => Set.notMem_empty x.val ((le_of_eq a0) x.property)⟩
  let : IsEmpty ↥(Z 0) := ⟨fun x => Set.notMem_empty x.val ((le_of_eq z0) x.property)⟩
  refine tower R (pieceRes P Z) F cr ct ?_ (fun _ => emptyAlg P _) ?_ ?_
  · intro a
    have e := congrArg (G 0).l.toAlgHom (emptyAlg P (1 : Alg P ↥(A 0)))
    rw [map_one,map_zero] at e
    exact (one_mul _).symm.trans (by rw [e,zero_mul])
  · intro n
    exact relative_map P p (A n) U (G n) (R n) F (Ext.over_left _ _ (hr n))
      (Ext.over_right _ _ (hr n)) hf
  intro n x hx y hy dx dy
  let k := n+1
  let W := (incl (A k)) ⁻¹' A n
  let α := fun i => res P (incl (A k)) _ (ω i)
  have closed (i) : (Alg P ↥(A k)).d (α i).val = 0 := by
    change (Alg P _).d ((pull P (incl (A k))).toAlgHom _) = 0
    rw [← (pull P _).chain,hω,map_zero]
  obtain ⟨M,T,ht⟩ := baseChange P (G k) closed (incl W)
  let q := projection p n
  obtain ⟨f,fl,sq⟩ := liftSquare P p q (incl (A k)) (incl (Z k)) (fun _ => rfl)
    U (G k) (R k) (hr k) F hf
  have ff (v) : FreeOnFiber P q v (f.toAlgHom.comp (G k).j) := by
    apply transportFree P _ _ _ _ _ _ (stageFiber p n v) (free v.val)
    intro w
    have e : (R k).toAlgHom (U.j w) = (G k).j w := Ext.over_right _ _ (hr k) _
    erw [AlgHom.comp_apply,AlgHom.comp_apply,← e,← sq,pull_comp,pull_comp]
    rfl
  have cmp := HHirschLayer.layerComparison P p hp n ι m α closed (G k) M T f
    (Ext.over_left _ _ ht) (Ext.over_right _ _ ht) fl ff
  have left := nestedKer P (A n) (A k) (mono n.le_succ) U (G n) (G k) M
    (R n) (R k) T (hr n) (hr k) ht
  have right := nestedForms P (Z n) (Z k) (mz n.le_succ)
  let t := pieceRes P Z k
  obtain ⟨a,ha,da,b,hb,db⟩ := exactPairOfIso f cmp.1 cmp.2 _ ((left x).mp hx)
    _ ((right y).mp hy) (by rw [← (R k).chain,dx,map_zero])
    (show f.toAlgHom ((R k).toAlgHom x) = (Alg P ↥(Z k)).d (t.toAlgHom y) by
      rw [← sq,dy]; exact t.chain y)
  obtain ⟨u,rfl⟩ := extension_surjective U (G k) (R k) (pull P (incl (A k)))
    (Ext.over_left _ _ (hr k)) (Ext.over_right _ _ (hr k)) (restriction_surjective P _) a
  obtain ⟨v,rfl⟩ := restriction_surjective P (Z k) b
  refine ⟨u,(left u).mpr ha,?_,v,(right v).mpr hb,?_⟩
  · change (R k).toAlgHom (x - U.T.d u) = 0
    rw [map_sub,(R k).chain,da,sub_self]
  · change t.toAlgHom (y - (F.toAlgHom u + (Alg P E).d v)) = 0
    rw [map_sub,map_add,t.chain,sub_eq_zero]
    exact db.trans (congrArg (· + _) (sq u).symm)

end Skeleta

section Fiber
open P202.Topology
variable {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S)
  {B E Y : Type u} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace Y]
  {W : Type u} [AddCommGroup W] [Module ℚ W]
  {ι : Type} [Fintype ι] {m : ℕ} {ω : ι → Form P B (m+2)}
  {b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)} {h : HUniversal.Spec.Hure.{u}}

lemma fiberFree [CWStructure Y] [PathConnectedSpace Y]
    {M : HUniversal.Spec.Model W (m+1) Y} (free : Spec.FreeEM P J h b m)
    (p : C(E,B)) (x : B) (q : C(E,Paths M.point)) (s : C(Paths M.point,Y))
    (U : Extension (Alg P B) (m+1) ω) (F : CDGA.Hom U.T (Alg P E))
    (hf : ∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a)
    (a : ι → Form P E (m+1))
    (hv : ∀ i, F.toAlgHom (U.j (letterAt (m+1) i)) = (a i).val)
    (label : labelledFiber P J b h M p x q s a) :
    FreeOnFiber P p x (F.toAlgHom.comp U.j) := by
  obtain ⟨Z,t,c,d,N,f,g,wf,hg,dual,_⟩ := label
  let := C1_6.cwGenerated Z
  let A := {z | p z = x}
  let l := (forgetMap ↥A).comp f
  let r := pull P l
  let j := (pull P (incl A)).toAlgHom.comp (F.toAlgHom.comp U.j)
  have eg : (incl A).comp l = g := ContinuousMap.ext fun z => (hg z).symm
  have cmp := free Z N _ dual (r.toAlgHom.comp j) (fun i => by
    change (pull P l).toAlgHom ((pull P (incl A)).toAlgHom
      (F.toAlgHom (U.j (letterAt _ i)))) = (pull P g).toAlgHom (a i).val
    rw [hv,pull_comp,eg])
  have qi := (quasi_iff r).mp (weakPL P l (weakHomotopyEquivalence_comp f _
    wf (HCGMaps.weak ↥A).choose_spec))
  have cl (v) : (Alg P ↥A).d (j v) = 0 := by
    obtain ⟨T⟩ := extension_exists (A := Alg P B) (m := m+1) (fun _ : ι => 0)
      (fun _ => map_zero _)
    obtain ⟨L,_,hl⟩ := extension_map T (pull P (p.comp (incl A)))
      (fun i => res P (incl A) _ (a i)) (fun i => by
        rw [Submodule.coe_zero,map_zero]
        exact res_closed P p (incl A) x (fun z => z.property) (a i) (ω i)
          (by rw [← hv,← F.chain,U.twist,hf]))
    have ej : L.toAlgHom.comp T.j = j := letters_ext (A := Alg P ↥A) (fun i => by
      rw [AlgHom.comp_apply,hl]
      change _ = (pull P (incl A)).toAlgHom (F.toAlgHom (U.j _))
      rw [hv]; rfl)
    rw [← ej,AlgHom.comp_apply,← L.chain,flatClosed,map_zero]
  refine ⟨cl,?_⟩
  change IsoH 0 _ j.toLinearMap ⊤ ⊥ ⊤ ⊥
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply,LinearMap.zero_apply,AlgHom.comp_apply] at cmp qi ⊢
  constructor
  · intro v y hy
    exact cmp.1 v (r.toAlgHom y) (by rw [hy,r.chain])
  · intro y hy
    obtain ⟨v,z,hz⟩ := cmp.2 (r.toAlgHom y) (by rw [← r.chain,hy,map_zero])
    exact ⟨v,qi.1 (y-j v) (by rw [map_sub,hy,cl,sub_zero]) z (by rw [map_sub,hz])⟩

end Fiber

section Pullback
open P202.Topology HPi.Spec
open private serre from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
variable {B C Y X : Type u} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace Y] [TopologicalSpace X] (k : C(B,Y)) (y : Y)

def liftPath [Generated X] (p : C(X,B)) (q : C(X,Paths y))
    (sq : ∀ z, startMap y (q z) = k (p z)) : C(X,hofib k y) where
  toFun z := forgetK.symm ⟨forgetK.symm ⟨(p z,(forgetK (q z)).val),sq z⟩,
    (forgetK (q z)).property⟩
  continuous_toFun := by
    apply (HCGMaps.liftMap _).mpr
    apply Continuous.subtype_mk
    apply (HCGMaps.liftMap _).mpr
    apply Continuous.subtype_mk
    exact p.continuous.prodMk (continuous_subtype_val.comp
      (HCGMaps.forgetContinuous.comp q.continuous))

lemma hofib_ext {a b : hofib k y} (p : baseMap k y a = baseMap k y b)
    (q : pathMap k y a = pathMap k y b) : a = b := by
  apply forgetK.injective
  apply Subtype.ext
  apply forgetK.injective
  apply Subtype.ext
  exact Prod.ext p (congrArg (fun z : Paths y => (forgetK z).val) q)

lemma baseFib [Generated B] :
    C1_5.Spec.IsHurewiczFibration.{u,u,u} (baseMap k y) := by
  intro D _ _ h f h0
  obtain ⟨L,l0,l⟩ := start_lifting y (k.comp h) ((pathMap k y).comp f)
    (fun z => (DFunLike.congr_fun (path_square k y) (f z)).trans (congrArg k (h0 z)))
  exact ⟨liftPath k y h L (fun z => l (forgetK z).1 (forgetK z).2),
    fun z => hofib_ext k y (h0 z).symm (l0 z),fun _ _ => rfl⟩

variable (c : C(C,B))
def totalMap : C(hofib (k.comp c) y,hofib k y) :=
  liftPath k y (c.comp (baseMap (k.comp c) y)) (pathMap (k.comp c) y)
    (DFunLike.congr_fun (path_square (k.comp c) y))

def fiberChange (x : C) :
    Fiber (baseMap (k.comp c) y) x ≃ₜ Fiber (baseMap k y) (c x) :=
  (fiberEquiv (k.comp c) y x).symm.trans (fiberEquiv k y (c x))

lemma fiberChange_val (x : C) (a : Fiber (baseMap (k.comp c) y) x) :
    (forgetK (fiberChange k y c x a)).val = totalMap k y c (forgetK a).val :=
  hofib_ext k y (congrArg c (forgetK a).property.symm) rfl

lemma connectedOfWeak [PathConnectedSpace X] (f : C(X,Y)) (h : weakEquivalence f) :
    PathConnectedSpace Y := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (f x)⟩,h.1.surjective.subsingleton⟩

lemma totalEquiv [Generated C] [Generated B] [PathConnectedSpace B]
    (hc : weakEquivalence c) (d : C(B,C)) (hd : weakEquivalence d)
    (conn : ∀ x, PathConnectedSpace (Fiber (baseMap k y) x)) :
    weakEquivalence (totalMap k y c) := by
  let := connectedOfWeak d hd
  let x := Classical.arbitrary C
  let u := Classical.choice (conn (c x)).nonempty
  let a := (forgetK ((fiberChange k y c x).symm u)).val
  let z := baseMap (k.comp c) y a
  let e := fiberChange k y c z
  let f : C(Fiber (baseMap k y) (c z),Fiber (baseMap (k.comp c) y) z) := e.symm
  let := conn (c z)
  exact HFibrationComparison.totalWeak (baseMap (k.comp c) y) (baseMap k y)
    (serre (baseFib _ _)) (serre (baseFib _ _)) (totalMap k y c) c (fun _ => rfl) hc a
    (connectedOfWeak f (homeomorph_weakHomotopyEquivalence e.symm)) (conn (c z))
    (asMap e) (fiberChange_val k y c z) (homeomorph_weakHomotopyEquivalence e)

end Pullback

section Descent
variable {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S)
  {B C Y : Type u} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace Y]
  {W : Type u} [AddCommGroup W] [Module ℚ W]
  {ι : Type} [Fintype ι] {m : ℕ}
  {b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)} {h : HUniversal.Spec.Hure.{u}}

lemma correctedMap [CWStructure Y] [PathConnectedSpace Y] [Generated B]
    {M : HUniversal.Spec.Model W (m+1) Y} (free : Spec.FreeEM P J h b m)
    {s : C(Paths M.point,Y)} {α : ι → Form P Y (m+2)}
    {η : ι → Form P (Paths M.point) (m+1)}
    (corr : corrected P J b h M s α η)
    (k : C(B,Y)) (ω : ι → Form P B (m+2)) (β : ι → Form P B (m+1))
    (eq : ∀ i, (ω i).val = (pull P k).toAlgHom (α i).val + (Alg P B).d (β i).val) :
    ∃ (D : Extension (Alg P B) (m+1) ω)
      (F : CDGA.Hom D.T (Alg P (hofib k M.point)))
      (a : ι → Form P (hofib k M.point) (m+1)),
      (∀ z, F.toAlgHom (D.l.toAlgHom z) = (pull P (baseMap k M.point)).toAlgHom z) ∧
      (∀ i, F.toAlgHom (D.j (letterAt (m+1) i)) = (a i).val) ∧
      (∀ i, (a i).val = (pull P (pathMap k M.point)).toAlgHom (η i).val +
        (pull P (baseMap k M.point)).toAlgHom (β i).val) ∧
      ∀ x, labelledFiber P J b h M (baseMap k M.point) x (pathMap k M.point) s a ∧
        FreeOnFiber P (baseMap k M.point) x (F.toAlgHom.comp D.j) := by
  obtain ⟨p,q,D,F,a,hp,hq,hf,hv,hx⟩ := corr B k ω β eq
  have ep : p = baseMap k M.point := ContinuousMap.ext hp
  have eq' : q = pathMap k M.point := ContinuousMap.ext hq
  subst p q
  exact ⟨D,F,a,hf,fun i => (hv i).1,fun i => congrArg Subtype.val (hv i).2,
    fun x => ⟨hx x,fiberFree P J free _ x _ _ D F hf a (fun i => (hv i).1) (hx x)⟩⟩

omit [Fintype ι] in
lemma transfer (k : C(B,Y)) (y : Y) (c : C(C,B))
    (ω : ι → Form P B (m+2)) (hω : ∀ i, (Alg P B).d (ω i).val = 0)
    (D : Extension (Alg P B) (m+1) ω)
    (G : Extension (Alg P C) (m+1) (fun i => res P c _ (ω i)))
    (F : CDGA.Hom D.T (Alg P (hofib k y)))
    (L : CDGA.Hom G.T (Alg P (hofib (k.comp c) y)))
    (hf : ∀ z, F.toAlgHom (D.l.toAlgHom z) = (pull P (baseMap k y)).toAlgHom z)
    (hl : ∀ z, L.toAlgHom (G.l.toAlgHom z) = (pull P (baseMap (k.comp c) y)).toAlgHom z)
    (hv : ∀ i, (pull P (totalMap k y c)).toAlgHom (F.toAlgHom (D.j (letterAt (m+1) i))) =
      L.toAlgHom (G.j (letterAt (m+1) i)))
    (hc : (pull P c).IsQuasiIso) (ht : (pull P (totalMap k y c)).IsQuasiIso)
    (hL : L.IsQuasiIso) : F.IsQuasiIso := by
  let t := pull P (totalMap k y c)
  obtain ⟨R,rl,rj⟩ := extension_map D (compose G.l (pull P c))
    (fun i => ⟨_,letter_mem G i⟩) (fun i => G.twist i)
  have rj' : R.toAlgHom.comp D.j = G.j := letters_ext rj
  have hr := extensionOver D G (pull P c) R rl (fun v => DFunLike.congr_fun rj' v)
  have closed (i) : (Alg P C).d (res P c _ (ω i)).val = 0 := by
    change (Alg P C).d ((pull P c).toAlgHom _) = 0
    rw [← (pull P c).chain,hω,map_zero]
  have qr : R.IsQuasiIso :=
    (Ext.quasi _ _ hr hc (lowered D hω) (lowered G closed)).2
  have eq : t.toAlgHom.comp F.toAlgHom = L.toAlgHom.comp R.toAlgHom := by
    apply ext_alg D
    · intro a
      change (pull P (totalMap k y c)).toAlgHom (F.toAlgHom _) = L.toAlgHom (R.toAlgHom _)
      rw [hf,rl,pull_comp]
      change _ = L.toAlgHom (G.l.toAlgHom ((pull P c).toAlgHom a))
      rw [hl,pull_comp]
      rfl
    · intro i
      rw [AlgHom.comp_apply,AlgHom.comp_apply,rj]
      exact hv i
  have sq : t.onCohomology ∘ F.onCohomology = L.onCohomology ∘ R.onCohomology := by
    funext a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk _ (t.onCycles (F.onCycles b)) =
      Ideal.Quotient.mk _ (L.onCycles (R.onCycles b))
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (DFunLike.congr_fun eq b.val))
  have bt : Function.Bijective t.onCohomology := ht
  apply (bt.of_comp_iff' F.onCohomology).mp
  rw [sq]
  exact Function.Bijective.comp hL qr

end Descent

/-- TOP04-5.14. The same universal primitive is corrected on the original
base and on its CW model, so the comparison square commutes on the nose. -/
theorem principalStages : Spec.principalStages.{u} := by
  intro S P J hJ
  obtain ⟨h,hn,prims⟩ := HUniversalPrimitive.primitives P J hJ
  refine ⟨h,hn,?_⟩
  intro W _ _ _ ι _ b m Y _ _ M
  obtain ⟨pc,ex,hp⟩ := prims W ι b m Y M
  refine ⟨pc,ex,?_⟩
  intro free B _ _ _ cw k α hα ω hω
  choose β eq using hω
  obtain ⟨s,η,hs,_,_,corr⟩ := hp α hα
  obtain ⟨D,F,a,hf,hv,ha,labels⟩ := correctedMap P J free corr k ω β eq
  refine ⟨baseMap k M.point,pathMap k M.point,s,D,F,a,fun _ => rfl,fun _ => rfl,hs,
    ?_,hf,hv,labels⟩
  obtain ⟨C,t,g,⟨e⟩⟩ := cw
  let := C1_6.cwGenerated C
  let c := e.toFun
  let ω' := fun i => res P c _ (ω i)
  let β' := fun i => res P c _ (β i)
  have closed (i) : (Alg P B).d (ω i).val = 0 := by
    rw [eq,map_add,← (pull P k).chain,(hα i).1,map_zero,CDGA.square,add_zero]
  have closed' (i) : (Alg P C).d (ω' i).val = 0 := by
    change (Alg P C).d ((pull P c).toAlgHom _) = 0
    rw [← (pull P c).chain,closed,map_zero]
  have eq' (i) : (ω' i).val = (pull P (k.comp c)).toAlgHom (α i).val +
      (Alg P C).d (β' i).val := by
    change (pull P c).toAlgHom (ω i).val = _ + (Alg P C).d ((pull P c).toAlgHom (β i).val)
    rw [eq,map_add,pull_comp,(pull P c).chain]
  obtain ⟨G,L,a',hl,hw,ha',labels'⟩ :=
    correctedMap P J free corr (k.comp c) ω' β' eq'
  have localIso := overCW P (baseMap (k.comp c) M.point) (baseFib _ _)
    closed' G L hl (fun x => (labels' x).2)
  have conn (x : B) : PathConnectedSpace (Fiber (baseMap k M.point) x) := by
    obtain ⟨Z,_,_,_,_,f,_,wf,_⟩ := (labels x).1
    exact connectedOfWeak f wf
  have wc : HPi.Spec.weakEquivalence c :=
    HWeakLaws.ofHomotopyInverse ⟨e.invFun,e.left_inv,e.right_inv⟩
  have wd : HPi.Spec.weakEquivalence e.invFun :=
    HWeakLaws.ofHomotopyInverse ⟨c,e.right_inv,e.left_inv⟩
  have wt := totalEquiv k M.point c wc e.invFun wd conn
  apply transfer P k M.point c ω closed D G F L hf hl _ (weakPL P c wc)
    (weakPL P _ wt) localIso
  intro i
  rw [hv,hw,ha,ha',map_add,pull_comp,pull_comp]
  change _ = _ + (pull P (baseMap (k.comp c) M.point)).toAlgHom ((pull P c).toAlgHom (β i).val)
  rw [pull_comp]
  rfl

end JointTopology.Homotopy.C5_14
