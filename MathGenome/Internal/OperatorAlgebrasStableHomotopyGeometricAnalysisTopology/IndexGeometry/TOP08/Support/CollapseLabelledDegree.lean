import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.VanKampen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseLabelledDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreCellularPages

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP08.CollapseLabelledDegree
open ThomFamily FibreEvaluationSpec SectionModel CollapseDualitySpec FibreStableCone
open CollapseOrientationSpec CollapseLabelledDegreeSpec SectionDegree
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem quotientMaps : CollapseLabelledDegreeSpec.quotientMaps.{u} := by
  intro Z S
  let U := TOP05.Spaces.plus Z
  let T := pointed S
  let j : Z → Maps S (labelled Z S) := fun z =>
    ⟨⟨fun x => smashPair U T (.inl z) x,
      continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ => Subsingleton.elim _ _, fun _ =>
        Quot.sound ⟨Or.inr rfl,Or.inl rfl⟩,fun _ h => h.elim⟩
  let g : U → C(T,T) := Sum.elim (fun _ => .id _) (fun _ => .const _ T.point)
  let f : U × T → T := fun p => g p.1 p.2
  have cf : Continuous f := by
    let e : U × T ≃ₜ (Z × T) ⊕ (PUnit.{u+1} × T) := Homeomorph.sumProdDistrib
    apply e.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨continuous_snd,continuous_const⟩
  have hf (p : U × T) (h : p.1 = U.point ∨ p.2 = T.point) : f p = T.point := by
    rcases p with ⟨a,b⟩
    change a = U.point ∨ b = T.point at h
    rcases h with rfl|rfl
    · rfl
    · cases a <;> rfl
  let π : Maps (labelled Z S) S :=
    ⟨⟨Quot.lift f (fun a b h => (hf a h.1).trans (hf b h.2).symm),
      continuous_quot_lift _ cf⟩,fun _ => Subsingleton.elim _ _,fun _ => rfl,fun _ h => h.elim⟩
  exact ⟨j,π,fun _ _ => rfl,fun _ _ => rfl⟩

def sourceIso (N m : ℕ) :
    R zeroSphere.{u} 0 ≅ R (pointed (stage (sphere N) m)) ((N : ℤ)+m) :=
  let s := CollapseOrientation.source (Classical.choose CollapseOrientation.sphereGen)
    (Classical.choose_spec CollapseOrientation.sphereGen)
  have := (CollapseOrientation.frameIso ((s.stable N).frame m) ((N : ℤ)+m)).1
  (shift s.tower.step 0 N).symm ≪≫
    eqToIso (congrArg (R (iter zeroSphere N)) (zero_add (N : ℤ))) ≪≫
    (shift (s.stable N).step N m).symm ≪≫ asIso (push ((s.stable N).frame m).map _)

lemma degree_unique {N m : ℕ} (x : R (pointed (stage (sphere.{u} N) m)) ((N : ℤ)+m))
    (hx : Function.Surjective (fun a : ℤ => a • x)) {a b : ℤ} (h : a • x = b • x) :
    a = b := by
  obtain ⟨g,hg⟩ := CollapseOrientation.sphereGen.{u}
  let e := (sourceIso.{u} N m).toLinearEquiv
  obtain ⟨r,hr⟩ := hx (e g)
  change r • x = e g at hr
  apply hg.1
  apply e.injective
  simp only [map_zsmul,← hr,smul_comm a r,h,smul_comm b r]

variable {N m : ℕ} {Z : TopCat.{u}} {B : Sectioned pt.{u}}
abbrev Dom (N m : ℕ) := stage (sphere.{u} N) m

lemma emptyLabel [IsEmpty Z] (S : Sectioned pt.{u}) (a : (labelled Z S).total) :
    a = (labelled Z S).sec .unit := by
  induction a using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨z|⟨⟩,x⟩
    · exact isEmptyElim z
    · exact Quot.sound ⟨Or.inl rfl,Or.inl rfl⟩

abbrev H (N m : ℕ) := R (pointed (Dom.{u} N m)) ((N : ℤ)+m)

def test (O : Operations.{u}) (π : Maps (labelled Z (Dom N m)) (Dom N m))
    (V : Maps (labelled Z (Dom N m)) (stage B m)) (x : H N m)
    (F : Maps (Dom N m) (labelled Z (Dom N m))) : H N m × ab O (sphere N) B :=
  ((push (underlying (comp π F)) ((N : ℤ)+m)).hom x,
   cls (D := sphere N) (E := B) m (comp V F))

lemma emptyTest [IsEmpty Z] (O : Operations.{u}) (π : Maps (labelled Z (Dom N m)) (Dom N m))
    (V : Maps (labelled Z (Dom N m)) (stage B m)) (x : H N m)
    (F : Maps (Dom N m) (labelled Z (Dom N m))) : test O π V x F = 0 := by
  apply Prod.ext
  · have eq : underlying (comp π F) = BasedMap.const _ _ := by
      apply BasedMap.ext
      intro z
      exact (congrArg π.map (emptyLabel _ (F.map z))).trans (π.based _)
    change (push (underlying (comp π F)) _).hom x = 0
    rw [eq]
    unfold push
    rw [TOP05.Ordinary.push_const,homologyMap_zero]
    rfl
  · exact (O.law (sphere N) B ∅).1 m (comp V F) (fun z =>
      (congrArg V.map (emptyLabel _ (F.map z))).trans (V.based _))

lemma readTest (O : Operations.{u}) {j : Z → Maps (Dom N m) (labelled Z (Dom N m))}
    {π : Maps (labelled Z (Dom N m)) (Dom N m)} (hj : formulas Z _ j π)
    (F : Maps (Dom N m) (labelled Z (Dom N m)))
    (V : Maps (labelled Z (Dom N m)) (stage B m))
    {A : Type u} [AddCommGroup A] (ρ : ab O (sphere N) B →+ A) (y : A) (d : ℤ)
    (hv : ∀ z, ρ (cls (D := sphere N) (E := B) m (comp V (j z))) = y)
    (x : H N m) (hx : Function.Surjective (fun a : ℤ => a • x))
    (hd : (push (underlying (comp π F)) ((N : ℤ)+m)).hom x = d • x)
    (h : test O π V x F ∈ AddSubgroup.closure (Set.range (test O π V x ∘ j))) :
    ρ (cls (D := sphere N) (E := B) m (comp V F)) = d • y := by
  have aux (p : H N m × ab O (sphere N) B)
      (hp : p ∈ AddSubgroup.closure (Set.range (test O π V x ∘ j))) :
      ∃ a : ℤ, p.1 = a • x ∧ ρ p.2 = a • y := by
    induction hp using AddSubgroup.closure_induction with
    | mem p hp =>
      obtain ⟨z,rfl⟩ := hp
      refine ⟨1,?_,(hv z).trans (one_smul _ _).symm⟩
      have e : underlying (comp π (j z)) = BasedMap.id _ := BasedMap.ext (hj.2 z)
      have i : TOP05.OrdinarySpec.push (BasedMap.id (pointed (Dom.{u} N m))) = 𝟙 _ :=
        (P202Specs.RelativeSingularChains.relativeFunctor TOP05.OrdinarySpec.sing).map_id
          ⟨_,{(pointed (Dom N m)).point}⟩
      change (push (underlying (comp π (j z))) _).hom x = _
      rw [e,one_smul]
      unfold push
      rw [i,homologyMap_id]
      rfl
    | zero => exact ⟨0,by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨a,ha,ha'⟩ := hp
      obtain ⟨b,hb,hb'⟩ := hq
      exact ⟨a+b,by simp [ha,hb,ha',hb',add_smul]; exact (add_zsmul x a b).symm⟩
    | neg p _ hp =>
      obtain ⟨a,ha,ha'⟩ := hp
      exact ⟨-a,by simp [ha,ha']⟩
  obtain ⟨a,ha,hv'⟩ := aux _ h
  exact hv'.trans (congrArg (· • y) (degree_unique x hx (ha.symm.trans hd)))

open JointTopology.Homotopy P202Specs.Topology
open CellPages.DiskModel CellPages.SectionIncidence StableAction CubeDegree
open P202Specs.RelativeSingularChains
abbrev U := atPt zeroSphere.{u}

open scoped Classical
def probe (Y : Sectioned pt.{u}) : Family (pointed Y) U Y where
  act := ⟨fun p => if p.2 = Sum.inl PUnit.unit then p.1 else base Y, by
    have : DiscreteTopology U.{u}.total := inferInstanceAs
      (DiscreteTopology ((PUnit : Type u) ⊕ (PUnit : Type u)))
    apply Continuous.if _ continuous_fst continuous_const
    have h : IsClopen {x : Y.total × U.{u}.total | x.2 = Sum.inl PUnit.unit} :=
      (isClopen_discrete ({Sum.inl PUnit.unit} : Set U.{u}.total)).preimage continuous_snd
    rw [isClopen_iff_frontier_eq_empty.mp h]
    simp⟩
  left z := by change (if _ then base Y else base Y) = _; split <;> rfl
  right _ := ite_eq_right Sum.inr_ne_inl

def fundamental (n : ℕ) : CubeMap n (pointed (sphere.{u} n)).point :=
  ⟨⟨fun t => (smash U n).pair (ULift.up t,Sum.inl .unit),
    (smash U n).pair.continuous.comp (continuous_uliftUp.prodMk continuous_const)⟩,
    fun _ h => (smash U n).left _ h _⟩

def asPointed {D E : Sectioned pt.{u}} (f : Maps D E) :
    PointedMap D.total E.total (base D) (base E) := ⟨f.map,f.based .unit⟩

lemma probe_run {Y : Sectioned pt.{u}} {n : ℕ} (f : Maps (sphere n) Y) :
    (probe Y).run (cubeMap (asPointed f) (fundamental n)) = f := by
  apply FibreStableCone.extMap
  intro z
  rcases (smash U n).cover z with rfl|⟨x,(⟨⟩|⟨⟩),rfl⟩
  · exact ((probe Y).run _).based _ |>.trans (f.based _).symm
  · rw [Family.run_pair]
    exact ite_eq_left rfl
  · erw [(smash U n).right]
    exact ((probe Y).run _).based _ |>.trans (f.based _).symm

def project (Y : Sectioned pt.{u}) (n : ℕ) :=
  homologyMap (projection HDiskClass.Spec.K
    (⟨Y.total,{base Y}⟩ : Pair.{u})) (n : ℤ)

lemma project_nat {D E : Sectioned pt.{u}} (f : Maps D E) (n : ℕ) :
    project D n ≫ push (underlying f) n =
    (HDiskClass.Spec.H n).map (TopCat.ofHom f.map) ≫ project E n := by
  let g : (⟨D.total,{base D}⟩ : Pair.{u}) ⟶ (⟨E.total,{base E}⟩ : Pair.{u}) :=
    ⟨TopCat.ofHom f.map,by rintro _ rfl; exact f.based .unit⟩
  have h := congrArg (fun k => homologyMap k (n : ℤ))
    (projection_map HDiskClass.Spec.K g)
  simp only [homologyMap_comp] at h
  exact h

def Connected (Y : Sectioned pt.{u}) (n : ℕ) : Prop :=
  (∀ y : Y.total, Joined y (base Y)) ∧
  ∀ r : ℕ, r+1 ≤ n+1 → ∀ y : Y.total, Subsingleton (HPi.Spec.positivePi r Y.total y)

lemma linearize (O : Operations.{u}) (n : ℕ) (Y : Sectioned pt.{u})
    [CompactlyGeneratedSpace Y.total] (hc : Connected Y n) :
    ∃ (a : R (pointed (sphere.{u} (n+2))) ((n+2 : ℕ) : ℤ))
      (q : R (pointed Y) ((n+2 : ℕ) : ℤ) →+ ab O (sphere (n+2)) Y),
      ∀ f : Maps (sphere (n+2)) Y, q ((push (underlying f) _).hom a) = classOf O f := by
  obtain ⟨_,_,h,_,_,_,_,_,hs,_,_,ha,hn⟩ := C2_8.hurewicz.{u}
  obtain ⟨hi,hm,_⟩ := hs n Y.total (base Y)
  have : IsIso (project Y (n+2)) := hi
  let e := (asIso (project Y (n+2))).toLinearEquiv.toAddEquiv
  let p : Additive (HigherPi (n+2) Y.total (base Y)) →+ _ :=
    AddMonoidHom.mk' (fun g => h n Y.total (base Y) g.toMul) (fun g k => hm _ _)
  have hp : Function.Bijective p := (ha n Y.total (base Y) hc.1 hc.2).1
  let i := AddEquiv.ofBijective p hp
  let b : Additive (HigherPi (n+2) Y.total (base Y)) →+ ab O (sphere (n+2)) Y :=
    AddMonoidHom.mk' (fun g => ((probe Y).action O (n+1) g.toMul.unop).toAdd) (by
      intro g k
      exact (congrArg Multiplicative.toAdd (((probe Y).action O (n+1)).map_mul k.toMul.unop g.toMul.unop)).trans (add_comm _ _))
  let w := h n _ (base (sphere.{u} (n+2))) (cubeClass (fundamental (n+2)))
  refine ⟨(project (sphere (n+2)) (n+2)).hom w,b.comp (i.trans e).symm.toAddMonoidHom,?_⟩
  intro f
  let t := cubeClass (cubeMap (asPointed f) (fundamental (n+2)))
  have eq : (push (underlying f) ((n+2 : ℕ) : ℤ)).hom
      ((project (sphere (n+2)) (n+2)).hom w) = (i.trans e) (Additive.ofMul t) := by
    refine (ConcreteCategory.congr_hom (project_nat f (n+2)) w).trans ?_
    exact congrArg (fun z => (project Y (n+2)).hom z)
      (hn n _ _ _ _ (asPointed f) (cubeClass (fundamental (n+2)))).symm
  rw [eq]
  refine (congrArg b ((i.trans e).symm_apply_apply (Additive.ofMul t))).trans ?_
  change classOf O ((probe Y).run (cubeMap (asPointed f) (fundamental (n+2)))) = _
  rw [probe_run]


lemma cancelExists (O : Operations.{u}) (L : Cancellation O) (m : ℕ)
    (D E : Sectioned pt.{u}) :
    ∃ c : ab O (stage D m) (stage E m) →+ ab O D E,
      ∀ f : Maps (stage D m) (stage E m), c (classOf O f) = cls (D := D) (E := E) m f := by
  induction m generalizing D E with
  | zero => exact ⟨AddMonoidHom.id _,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ := ih D.suspend E.suspend
    let l : ab O D.suspend E.suspend →+ ab O D E := (L.drop D E ∅).toAddMonoidHom
    suffices ∀ (A B : Sectioned pt.{u}) (h : stage D.suspend m = A)
        (k : stage E.suspend m = B), ∃ g : ab O A B →+ ab O D E,
        ∀ f : Maps (stage D.suspend m) (stage E.suspend m),
        g (classOf O (renameMap h k f)) = l (cls (D := D.suspend) (E := E.suspend) m f) by
      obtain ⟨g,hg⟩ := this _ _ (tail_eq D m) (tail_eq E m)
      refine ⟨g,fun f => ?_⟩
      have sur {A B C G : Sectioned pt.{u}} (h : A = C) (k : B = G) :
          Function.Surjective (renameMap (A := ∅) h k) := by
        cases h; cases k; exact Function.surjective_id
      obtain ⟨a,rfl⟩ := sur (tail_eq D m) (tail_eq E m) f
      exact (hg a).trans (L.formula D E ∅ m a)
    rintro _ _ rfl rfl
    exact ⟨l.comp c,fun f => congrArg l (hc f)⟩

lemma stableRead (O : Operations.{u}) (L : Cancellation O) (Y : Sectioned pt.{u})
    (V : Maps Y (stage B m)) (N : ℕ) :
    ∃ w : ab O (Dom N m) Y →+ ab O (sphere N) B,
      ∀ f : Maps (Dom N m) Y, w (classOf O f) = cls (D := sphere N) (E := B) m (comp V f) := by
  obtain ⟨c,hc⟩ := cancelExists O L m (sphere N) B
  let p : ab O (Dom N m) Y →+ ab O (Dom N m) (stage B m) := post O _ V
  refine ⟨c.comp p,fun f => Eq.trans (congrArg c ?_) (hc (comp V f))⟩
  exact (post_cls O V (F := Dom N m) 0 f).trans (by rw [O.start]; rfl)

lemma linearizeAt (O : Operations.{u}) (Y S : Sectioned pt.{u})
    [CompactlyGeneratedSpace Y.total] (n : ℕ) (hc : Connected Y n)
    (hs : S = CollapseDualitySpec.sphere (n+2)) (k : ℤ) (hk : k = ((n+2 : ℕ) : ℤ)) :
    ∃ (a : R (pointed S) k) (q : R (pointed Y) k →+ ab O S Y),
      ∀ f : Maps S Y, q ((push (underlying f) k).hom a) = classOf O f := by
  subst S k
  exact linearize O n Y hc

abbrev reduced (Y : Sectioned pt.{u}) (k : ℤ) := R (pointed Y) k
def imageMap {S Y : Sectioned pt.{u}} (k : ℤ) (f : Maps S Y) :
    reduced S k →+ reduced Y k := (push (underlying f) k).hom.toAddMonoidHom

lemma reduceToHomology (O : Operations.{u}) (L : Cancellation O)
    {j : Z → Maps (Dom N m) (labelled Z (Dom N m))}
    (π : Maps (labelled Z (Dom N m)) (Dom N m))
    (F : Maps (Dom N m) (labelled Z (Dom N m)))
    (V : Maps (labelled Z (Dom N m)) (stage B m))
    (x : H N m) (hx : Function.Surjective (fun a : ℤ => a • x))
    (Y : Sectioned pt.{u}) [CompactlyGeneratedSpace Y.total]
    (n : ℕ) (hn : N+m = n+2) (hc : Connected Y n)
    (r : Maps Y (labelled Z (Dom N m))) (f : Maps (Dom N m) Y)
    (i : Z → Maps (Dom N m) Y) (hf : comp r f = F) (hi : ∀ z, comp r (i z) = j z)
    (gen : imageMap ((N : ℤ)+m) f x ∈ AddSubgroup.closure
      (Set.range fun z => imageMap ((N : ℤ)+m) (i z) x)) :
    test O π V x F ∈ AddSubgroup.closure (Set.range (test O π V x ∘ j)) := by
  let k := (N : ℤ)+m
  obtain ⟨a,q,hq⟩ := linearizeAt O Y (Dom N m) n hc
    ((stages U N m).trans (congrArg (stage U) hn)) k (by dsimp [k]; omega)
  obtain ⟨s,hs⟩ := hx a
  change s • x = a at hs
  subst a
  obtain ⟨w,hw⟩ := stableRead O L Y (comp V r) N
  let v : reduced Y k →+ ab O (sphere N) B :=
    AddMonoidHom.mk' (fun t => w (q (s • t))) (by intros; rw [zsmul_add,map_add,map_add])
  let p := (imageMap k (comp π r)).prod v
  have h (g : Maps (Dom N m) Y) :
      p (imageMap k g x) = test O π V x (comp r g) := by
    apply Prod.ext
    · exact (ConcreteCategory.congr_hom
        (CollapseOrientation.compPush (underlying (comp π r)) (underlying g) k) x).symm
    · change w (q (s • (push (underlying g) k).hom x)) = _
      rw [← map_zsmul,hq,hw]
      rfl
  rw [← hf,← h]
  suffices AddSubgroup.closure (Set.range fun z => imageMap k (i z) x) ≤
      (AddSubgroup.closure (Set.range (test O π V x ∘ j))).comap p from this gen
  rw [AddSubgroup.closure_le]
  rintro _ ⟨z,rfl⟩
  exact AddSubgroup.subset_closure ⟨z,((h (i z)).trans (congrArg _ (hi z))).symm⟩

lemma connectivity (Y : Sectioned pt.{u}) [CompactlyGeneratedSpace Y.total]
    (hc : Connected Y 0) (n : ℕ)
    (hz : ∀ i : ℕ, i < n → Subsingleton (reduced Y ((i+2 : ℕ) : ℤ))) :
    Connected Y n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have prev := ih (fun i hi => hz i (by omega))
    refine ⟨hc.1,fun r hr y => ?_⟩
    by_cases h : r+1 ≤ n+1
    · exact prev.2 r h y
    obtain rfl : r = n+1 := by omega
    obtain ⟨_,_,f,_,_,_,_,_,hs,_,_,ha,_⟩ := C2_8.hurewicz.{u}
    have h₁ := (ha n Y.total y (fun z => (hc.1 z).trans (hc.1 y).symm) prev.2).1
    have hi : IsIso (project Y (n+2)) := (hs n Y.total (base Y)).1
    have : Subsingleton (reduced Y ((n+2 : ℕ) : ℤ)) := hz n (by omega)
    have h₂ : Subsingleton ((HDiskClass.Spec.H (n+2)).obj Y.total) :=
      (asIso (project Y (n+2))).toLinearEquiv.injective.subsingleton
        (β := reduced Y ((n+2 : ℕ) : ℤ))
    exact h₁.1.subsingleton


section Zero
open P202Specs.SingularChains P202Specs.HurewiczOne
open TOP05.OrdinarySpec (red sing)
abbrev singletonPair (T : BasedSpace.{u}) : Pair.{u} := ⟨T.space,{T.point}⟩

def cycle0 (T : BasedSpace.{u}) :=
  (red T).iCyclesIso 0 (-1) ((ComplexShape.down ℤ).next_eq' (by simp))
    ((P202.RelativeSingularChains.ordinary_negative ℤ ℤ (singletonPair T) (-1)
      (by decide)).1.eq_of_tgt _ _)

def chain0 (T : BasedSpace.{u}) : (complex ℤ ℤ T.space).X 0 ⟶ R T 0 :=
  (ordinaryNonnegativeIso ℤ ℤ T.space 0).inv ≫
  (projection sing (singletonPair T)).f 0 ≫ (cycle0 T).inv ≫ (red T).homologyπ 0

lemma onto0 (T : BasedSpace.{u}) : Function.Surjective (chain0 T).hom := by
  apply (ModuleCat.epi_iff_surjective _).mp
  have : Epi ((projection sing (singletonPair T)).f 0) := by
    unfold P202Specs.RelativeSingularChains.projection; infer_instance
  unfold chain0
  infer_instance

lemma nat0 {T W : BasedSpace.{u}} (f : BasedMap T W) :
    chain0 T ≫ push f 0 = (chainMap ℤ ℤ (TopCat.ofHom f.hom)).f 0 ≫ chain0 W := by
  let g : singletonPair T ⟶ singletonPair W :=
    ⟨TopCat.ofHom f.hom,by rintro _ rfl; exact f.point_eq⟩
  let t := TOP05.OrdinarySpec.push f
  have hc : (cycle0 T).inv ≫ cyclesMap t 0 = t.f 0 ≫ (cycle0 W).inv := by
    apply (cancel_mono (cycle0 W).hom).mp
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    change _ ≫ cyclesMap t 0 ≫ (red W).iCycles 0 = _
    rw [cyclesMap_i,← Category.assoc]
    change ((cycle0 T).inv ≫ (cycle0 T).hom) ≫ t.f 0 = _
    simp
  have h := congrArg (fun k => k.f 0) (projection_map sing g)
  simp only [comp_f] at h
  have ha : (ordinaryNonnegativeIso ℤ ℤ T.space 0).inv ≫ (sing.map g.map).f 0 =
      (chainMap ℤ ℤ g.map).f 0 ≫ (ordinaryNonnegativeIso ℤ ℤ W.space 0).inv := by
    change (ordinaryNonnegativeIso ℤ ℤ T.space 0).inv ≫ (extendMap (chainMap ℤ ℤ g.map) (degreeEmbedding 0)).f _ = _
    erw [extendMap_f (chainMap ℤ ℤ g.map) _ (show (degreeEmbedding 0).f 0 = ((0 : ℕ) : ℤ) by rfl)]
    simp [ordinaryNonnegativeIso]
  change (projection sing (singletonPair T)).f 0 ≫ t.f 0 =
      (sing.map g.map).f 0 ≫ (projection sing (singletonPair W)).f 0 at h
  change chain0 T ≫ homologyMap t 0 = (chainMap ℤ ℤ g.map).f 0 ≫ chain0 W
  unfold chain0
  simp only [Category.assoc]
  erw [homologyπ_naturality t 0,← Category.assoc (cycle0 T).inv,hc,Category.assoc,← Category.assoc _ (t.f 0),
    h,Category.assoc,← Category.assoc _ ((sing.map g.map).f 0),ha,Category.assoc]

def inc (z : Z) : BasedMap zeroSphere.{u} (TOP05.Spaces.plus Z) :=
  ⟨⟨Sum.elim (fun _ => .inl z) (fun _ => .inr .unit),
    continuous_sumElim.mpr ⟨continuous_const,continuous_const⟩⟩,rfl⟩

lemma generate0 [Nonempty Z] (G : AddSubgroup (R (TOP05.Spaces.plus Z) 0))
    (h : ∀ (z : Z) x, (push (inc z) 0).hom x ∈ G) (x : R (TOP05.Spaces.plus Z) 0) :
    x ∈ G := by
  let T := TOP05.Spaces.plus Z
  obtain ⟨c,rfl⟩ := onto0 T x
  change Simplex T.space 0 →₀ ℤ at c
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact G.zero_mem
  | add a b ha hb => rw [map_add]; exact G.add_mem ha hb
  | single s r =>
    obtain ⟨z,b,hb⟩ : ∃ (z : Z) (b : zeroSphere.{u}),
        inc z b = simplexEquiv _ 0 s (.single 0) := by
      cases (simplexEquiv _ 0 s (.single 0) : Z ⊕ PUnit.{u+1}) with
      | inl z => exact ⟨z,.inl .unit,rfl⟩
      | inr p => exact ⟨Classical.arbitrary Z,.inr .unit,rfl⟩
    let f := TopCat.ofHom (inc z).hom
    have he : (TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk 0)) (pointSimplex b) = s := by
      apply (simplexEquiv _ 0).injective
      rw [P202.SingularChains.simplexEquiv_postcomp,P202.HurewiczOne.simplexEquiv_point]
      ext w
      exact hb.trans (congrArg (simplexEquiv _ 0 s) (Subsingleton.elim _ _))
    have e := ConcreteCategory.congr_hom (nat0 (inc z)) (Finsupp.single (pointSimplex b) r)
    change (push (inc z) 0).hom _ =
      (chain0 T).hom (((chainMap ℤ ℤ f).f 0).hom (Finsupp.single (pointSimplex b) r)) at e
    rw [P202.SingularChains.chainMap_single,he] at e
    rw [← e]; exact h z _
end Zero

open CollapseOrientation (goodIter goodZero)
open ThomSuspensionGroups (Good desuspend desuspend_natural)
open scoped unitInterval

def goodPlus (Z : TopCat.{u}) : Good (TOP05.Spaces.plus Z) where
  d := ThomSuspensionGroups.indicator Z
  flow := ⟨Prod.snd,continuous_snd⟩
  zero := by
    rintro (z|⟨⟩)
    · change (1 : I) = 0 ↔ Sum.inl z = Sum.inr PUnit.unit
      simp
    · exact iff_of_true rfl rfl
  start _ := rfl
  fix _ _ h := h
  dec _ _ := le_rfl
  hit := by
    rintro (z|⟨⟩) h
    · change (1 : ℝ) < 1/4 at h
      norm_num at h
    · rfl

abbrev towerZ (Z : TopCat.{u}) := iter (TOP05.Spaces.plus Z)
abbrev towerS := iter zeroSphere.{u}

def inj (z : Z) : ∀ n, BasedMap (towerS.{u} n) (towerZ Z n)
  | 0 => inc z
  | n+1 => suspMap (inj z n)

lemma generate [Nonempty Z] (n : ℕ) (k : ℤ) (hk : k = n)
    (G : AddSubgroup (R (towerZ Z n) k))
    (h : ∀ (z : Z) x, (push (inj z n) k).hom x ∈ G)
    (x : R (towerZ Z n) k) : x ∈ G := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero] at hk
    subst k
    exact generate0 G h x
  | succ n ih =>
    have e : k = (n : ℤ)+1 := by omega
    clear hk
    subst k
    let d := desuspend (goodIter (goodPlus Z) n) n
    let c := desuspend (goodIter goodZero.{u} n) n
    have H := ih n rfl (G.comap d.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom)
    have H' : d.symm.toLinearEquiv (d.toLinearEquiv x) ∈ G := by
      apply H
      intro z y
      obtain ⟨b,rfl⟩ := c.toLinearEquiv.surjective y
      have he : d.toLinearEquiv ((push (inj z (n+1)) ((n : ℤ)+1)).hom b) =
          (push (inj z n) n).hom (c.toLinearEquiv b) :=
        ConcreteCategory.congr_hom (desuspend_natural (goodIter goodZero n)
          (goodIter (goodPlus Z) n) (inj z n) n) b
      change d.symm.toLinearEquiv _ ∈ G
      rw [← he]
      exact (d.toLinearEquiv.symm_apply_apply _).symm ▸ h z b
    exact (d.toLinearEquiv.symm_apply_apply x) ▸ H'

lemma lower (Z : TopCat.{u}) (n : ℕ) (k : ℤ) (hk : k < n) :
    Subsingleton (R (towerZ Z n) k) := by
  induction n generalizing k with
  | zero =>
    exact ModuleCat.isZero_iff_subsingleton.mp
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ
        (singletonPair (TOP05.Spaces.plus Z)) k (by omega)).2
  | succ n ih =>
    have := ih (k-1) (by omega)
    have e := (desuspend (goodIter (goodPlus Z) n) (k-1)).toLinearEquiv.injective.subsingleton
    rw [sub_add_cancel] at e
    exact e


section Suspension
open VanKampen
variable {T : BasedSpace.{u}}

def patch (c : Good T) (a : ℝ) (ha : 0 < a) (hb : a < 3) : Set (suspension T) :=
  Quot.lift (fun p : I × T =>
    (c.d p.2 : ℝ) < 1/4 ∨ 4*(p.1 : ℝ) < a ∨ a+1 < 4*(p.1 : ℝ)) (by
      have h (p : I × T) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = T.point) :
          (c.d p.2 : ℝ) < 1/4 ∨ 4*(p.1 : ℝ) < a ∨ a+1 < 4*(p.1 : ℝ) := by
        rcases h with h|h|h
        · right; left; simpa [h]
        · right; right; rw [h,show ((1:I):ℝ) = 1 by rfl]; linarith
        · left; rw [(c.zero _).mpr h]; norm_num
      exact fun p q e => propext (iff_of_true (h p e.1) (h q e.2)))

lemma patch_open (c : Good T) (a : ℝ) (ha : 0 < a) (hb : a < 3) :
    IsOpen (patch c a ha hb) := by
  change IsOpen {p : I × T | (c.d p.2 : ℝ) < 1/4 ∨
    4*(p.1 : ℝ) < a ∨ a+1 < 4*(p.1 : ℝ)}
  apply IsOpen.union
  · exact isOpen_lt (show Continuous (fun p : I × T => (c.d p.2 : ℝ)) by fun_prop) (continuous_const (y := (1/4:ℝ)))
  · have hc : Continuous (fun p : I × T => 4*(p.1 : ℝ)) := by fun_prop
    exact (isOpen_lt hc (continuous_const (y := a))).union (isOpen_lt (continuous_const (y := a+1)) hc)

lemma patch_point (c : Good T) (a : ℝ) (ha : 0 < a) (hb : a < 3) :
    (suspension T).point ∈ patch c a ha hb :=
  Or.inr (Or.inl (show 4*((0:I) : ℝ) < a by simpa))

lemma patch_connected (c : Good T) [PathConnectedSpace T] (a b : ℝ)
    (ha : 0 < a) (ka : a < 3) (hb : 0 < b) (kb : b < 3) :
    IsPathConnected (patch c a ha ka ∩ patch c b hb kb) := by
  refine ⟨_,⟨patch_point c a ha ka,patch_point c b hb kb⟩,?_⟩
  intro y
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨t,z⟩
    intro h
    apply JoinedIn.symm
    change ((c.d z : ℝ) < 1/4 ∨ 4*(t : ℝ) < a ∨ a+1 < 4*(t : ℝ)) ∧
      ((c.d z : ℝ) < 1/4 ∨ 4*(t : ℝ) < b ∨ b+1 < 4*(t : ℝ)) at h
    by_cases hz : (c.d z : ℝ) < 1/4
    · let p : Path z T.point :=
        ⟨⟨fun s => c.flow (s * c.d z,z),by fun_prop⟩,
          by change c.flow ((0:I)*c.d z,z) = z; rw [zero_mul,c.start],
          by change c.flow ((1:I)*c.d z,z) = _; rw [one_mul]; exact c.hit z hz⟩
      refine ⟨⟨⟨fun s => suspMk T t (p s),(continuous_suspMk T).comp
        (continuous_const.prodMk p.continuous)⟩,
        congrArg (suspMk T t) p.source,(congrArg (suspMk T t) p.target).trans
          (suspMk_eq_point (.inr (.inr rfl)))⟩,fun s => ?_⟩
      have e : (c.d (p s) : ℝ) < 1/4 := lt_of_le_of_lt (c.dec (s * c.d z) z) hz
      exact ⟨Or.inl e,Or.inl e⟩
    · obtain ⟨p⟩ := PathConnectedSpace.joined z T.point
      exact ⟨⟨⟨fun s => suspMk T t (p s),(continuous_suspMk T).comp
        (continuous_const.prodMk p.continuous)⟩,
        congrArg (suspMk T t) p.source,(congrArg (suspMk T t) p.target).trans
          (suspMk_eq_point (.inr (.inr rfl)))⟩,
        fun _ => ⟨Or.inr (h.1.resolve_left hz),Or.inr (h.2.resolve_left hz)⟩⟩

def stretch (a : ℝ) (s t : I) := ThomSuspensionGroups.clip
  ((1-(s : ℝ))*t + s*(4*(t : ℝ)-a))

lemma patch_null (c : Good T) (a : ℝ) (ha : 0 < a) (hb : a < 3) :
    (ambientMap (patch c a ha hb) _ (patch_point c a ha hb)).induced = 1 := by
  let W := patch c a ha hb
  let b : W := ⟨_,patch_point c a ha hb⟩
  let f := ambientMap W _ b.property
  let g : PointedMap W (suspension T) b (suspension T).point := ⟨.const _ _,rfl⟩
  let raw : C(I × I × T,suspension T) :=
    ⟨fun p => suspMk T (stretch a p.1 p.2.1) (c.flow (p.1*c.d p.2.2,p.2.2)),
      (continuous_suspMk T).comp (show Continuous (fun p : I × I × T => (stretch a p.1 p.2.1,c.flow (p.1*c.d p.2.2,p.2.2))) by unfold stretch; fun_prop)⟩
  have axis (s : I) (p : I × T) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = T.point) :
      raw (s,p) = (suspension T).point := by
    apply suspMk_eq_point
    rcases h with h|h|h
    · left; unfold stretch; rw [h,show ((0:I):ℝ) = 0 by rfl]
      apply ThomSuspensionGroups.clipL
      nlinarith [s.property.1]
    · right; left; unfold stretch; rw [h,show ((1:I):ℝ) = 1 by rfl]
      apply ThomSuspensionGroups.clipR
      nlinarith [s.property.1]
    · exact Or.inr (Or.inr (c.fix _ _ h))
  let H : C(I × suspension T,suspension T) := liftInterval raw
    (fun s p q e => (axis s p e.1).trans (axis s q e.2).symm)
  have start (x : suspension T) : H (0,x) = x := by
    induction x using Quot.ind with
    | _ p =>
      change suspMk T (stretch a 0 p.1) (c.flow (0*c.d p.2,p.2)) = suspMk T p.1 p.2
      simp [stretch,c.start,ThomSuspensionGroups.clipSelf]
  have stop (x : suspension T) : x ∈ W → H (1,x) = (suspension T).point := by
    induction x using Quot.ind with
    | _ p =>
      intro h
      change (c.d p.2 : ℝ) < 1/4 ∨ 4*(p.1 : ℝ) < a ∨ a+1 < 4*(p.1 : ℝ) at h
      change suspMk T (stretch a 1 p.1) (c.flow (1*c.d p.2,p.2)) = _
      apply suspMk_eq_point
      simp only [stretch,show ((1:I):ℝ) = 1 by rfl,sub_self,zero_mul,zero_add,one_mul]
      rcases h with h|h|h
      · exact Or.inr (Or.inr (c.hit _ h))
      · exact Or.inl (ThomSuspensionGroups.clipL (by linarith))
      · exact Or.inr (Or.inl (ThomSuspensionGroups.clipR (by linarith)))
  have e : f.induced = g.induced := by
    apply P202.Topology.basedHomotopy
    refine ⟨⟨⟨⟨fun p => H (p.1,p.2.val),H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩,
      fun x => start x.val,fun x => stop x.val x.property⟩,?_⟩⟩
    rintro t _ rfl
    exact axis t (0,T.point) (.inl rfl)
  refine e.trans ?_
  ext x
  obtain ⟨p,rfl⟩ := P202.Topology.loopClass_surjective x
  apply P202.Topology.pathClass_injective
  rw [P202.Topology.induced_pathClass,P202.Topology.pathClass_loopClass]
  rfl

open JointGeometry.RelativeExcision.SuspensionPairs (suspension_pathConnected)

lemma suspensionConnected (c : Good T) [PathConnectedSpace T] :
    Connected (atPt (suspension T)) 0 := by
  let A := patch c (1/2) (by norm_num) (by norm_num)
  let B := patch c 2 (by norm_num) (by norm_num)
  have ha : IsPathConnected A := by
    simpa only [Set.inter_self] using patch_connected c (1/2) (1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb : IsPathConnected B := by
    simpa only [Set.inter_self] using patch_connected c 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hab : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    induction x using Quot.ind with
    | _ p =>
      by_cases h : 4*(p.1 : ℝ) < 2
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (show 1/2+1 < 4*(p.1 : ℝ) by linarith)))
  let b := (suspension T).point
  have h : b ∈ A ∩ B := ⟨patch_point _ _ _ _,patch_point _ _ _ _⟩
  have v := (P202.Topology.vanKampen _ A B (patch_open _ _ _ _) (patch_open _ _ _ _)
    hab ha hb (patch_connected _ _ _ _ _ _ _) b h).2
  obtain ⟨g,_,hg⟩ := v (Pi1 _ b) 1 1 (by ext; rfl)
  have e : MonoidHom.id (Pi1 _ b) = 1 :=
    (hg _ ⟨patch_null _ _ _ _,patch_null _ _ _ _⟩).trans
      (hg 1 ⟨rfl,rfl⟩).symm
  have : Subsingleton (Pi1 _ b) :=
    ⟨fun x y => (DFunLike.congr_fun e x).trans (DFunLike.congr_fun e y).symm⟩
  have := suspension_pathConnected T
  refine ⟨fun y => PathConnectedSpace.joined (X := suspension T) y b,?_⟩
  intro r hr y
  obtain rfl : r = 0 := by omega
  let p := PathConnectedSpace.somePath (X := suspension T) y b
  exact ((higherPiOneEquiv (X := suspension T) y).trans
    (oppositeEquiv (FundamentalGroup.fundamentalGroupMulEquivOfPath p))).injective.subsingleton

end Suspension

open private compactlyGenerated_interval_prod from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

lemma cg (Z : TopCat.{u}) [CompactSpace Z] [T2Space Z] (n : ℕ) :
    CompactlyGeneratedSpace (towerZ Z n) := by
  induction n with
  | zero => exact inferInstanceAs (CompactlyGeneratedSpace (Z ⊕ PUnit.{u+1}))
  | succ n ih =>
    have : CompactlyGeneratedSpace (I × towerZ Z n) := compactlyGenerated_interval_prod
    exact uCompactlyGeneratedSpace_of_coinduced (continuous_suspMk (towerZ Z n)) rfl

lemma conn (Z : TopCat.{u}) [CompactSpace Z] [T2Space Z] (n : ℕ) :
    Connected (atPt (towerZ Z (n+2))) n := by
  have : CompactlyGeneratedSpace (atPt (towerZ Z (n+2))).total := cg Z _
  have : PathConnectedSpace (towerZ Z (n+1)) :=
    JointGeometry.RelativeExcision.SuspensionPairs.suspension_pathConnected (towerZ Z n)
  exact connectivity (atPt (towerZ Z (n+2))) (suspensionConnected (goodIter (goodPlus Z) (n+1))) n
    (fun i hi => lower Z (n+2) _ (by omega))

open Topology

lemma injContinuous [LocallyCompactSpace Z] (n : ℕ) :
    Continuous (fun p : Z × towerS.{u} n => inj p.1 n p.2) := by
  induction n with
  | zero =>
    let e : Z × zeroSphere.{u} ≃ₜ (Z × PUnit.{u+1}) ⊕ (Z × PUnit.{u+1}) :=
      Homeomorph.prodSumDistrib
    apply e.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨continuous_inl.comp continuous_fst,continuous_const⟩
  | succ n ih =>
    change Continuous (fun p : Z × suspension (towerS.{u} n) => suspMap (inj p.1 n) p.2)
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    exact (continuous_suspMk (towerZ Z n)).comp
      (continuous_snd.fst.prodMk (ih.comp (continuous_fst.prodMk continuous_snd.snd)))

lemma injSurj [Nonempty Z] (n : ℕ) (y : towerZ Z n) :
    ∃ (z : Z) (x : towerS.{u} n), inj z n x = y := by
  induction n with
  | zero =>
    cases y with
    | inl z => exact ⟨z,.inl .unit,rfl⟩
    | inr _ => exact ⟨Classical.arbitrary Z,.inr .unit,rfl⟩
  | succ n ih =>
    induction y using Quot.ind with
    | _ p =>
      obtain ⟨z,x,hx⟩ := ih p.2
      exact ⟨z,suspMk _ p.1 x,congrArg (suspMk _ p.1) hx⟩

lemma extendLabel [Nonempty Z] (n : ℕ) (T : BasedSpace.{u})
    (g : C(Z × towerS.{u} n,T)) (hg : ∀ z, g (z,(towerS n).point) = T.point) :
    ∃ r : BasedMap (towerZ Z n) T, ∀ z x, r (inj z n x) = g (z,x) := by
  induction n generalizing T with
  | zero =>
    let h : C(Z,T) := ⟨fun z => g (z,.inl .unit),g.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
    refine ⟨⟨⟨Sum.elim h (fun _ => T.point),continuous_sumElim.mpr
      ⟨h.continuous,continuous_const⟩⟩,rfl⟩,?_⟩
    rintro z (⟨⟩|⟨⟩)
    · rfl
    · exact (hg z).symm
  | succ n ih =>
    let E := based C(I,T) (ContinuousMap.const _ T.point)
    let h : C((Z × towerS.{u} n) × I,T) :=
      ⟨fun p => g (p.1.1,suspMk _ p.2 p.1.2),g.continuous.comp
        (continuous_fst.fst.prodMk ((continuous_suspMk _).comp
        (continuous_snd.prodMk continuous_fst.snd)))⟩
    obtain ⟨v,hv⟩ := ih E h.curry (by
      intro z
      apply ContinuousMap.ext
      intro t
      exact (congrArg (fun w => g (z,w)) (suspMk_eq_point (X := towerS n)
        (t := t) (x := (towerS n).point) (.inr (.inr rfl)))).trans (hg z))
    let v₁ : C(towerZ Z n,C(I,T)) := v.hom
    have hv₁ (z : Z) (x : towerS.{u} n) : v₁ (inj z n x) = h.curry (z,x) := hv z x
    let k : C(I × towerZ Z n,T) := ⟨fun p => v₁ p.2 p.1,
      (v₁.continuous.comp continuous_snd).eval continuous_fst⟩
    have hk (p : I × towerZ Z n) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (towerZ Z n).point) :
        k p = T.point := by
      rcases p with ⟨t,y⟩
      change v₁ y t = T.point
      rcases hp with ends|ends
      · obtain ⟨z,x,rfl⟩ := injSurj n y
        rw [hv₁]
        exact (congrArg (fun w => g (z,w)) (suspMk_eq_point (X := towerS n)
          (t := t) (x := x) (.inl ends))).trans (hg z)
      rcases ends with ends|e
      · obtain ⟨z,x,rfl⟩ := injSurj n y
        rw [hv₁]
        exact (congrArg (fun w => g (z,w)) (suspMk_eq_point (X := towerS n)
          (t := t) (x := x) (.inr (.inl ends)))).trans (hg z)
      · change y = _ at e
        subst y
        exact congrArg (fun w : C(I,T) => w t) v.point_eq
    refine ⟨suspDesc k hk,fun z x => ?_⟩
    induction x using Quot.ind with
    | _ p => exact congrArg (fun w : C(I,T) => w p.1) (hv z p.2)


lemma domFrame (n : ℕ) (h : N+m = n) :
    Nonempty (Frame (towerS.{u} n) (pointed (Dom N m))) := by
  have e : Dom.{u} N m = CollapseDualitySpec.sphere n :=
    (stages U N m).trans (congrArg (stage U) h)
  rw [e]
  exact ⟨(CollapseOrientation.tower goodZero
    (D := U) ⟨Homeomorph.refl _,rfl⟩).frame n⟩

variable {S : Sectioned pt.{u}} {n : ℕ}

def fromLabel [LocallyCompactSpace Z] (e : Frame (towerS.{u} n) (pointed S)) :
    Maps (labelled Z S) (atPt (towerZ Z n)) := by
  let W := TOP05.Spaces.plus Z
  let T := pointed S
  let h : Z × T → towerZ Z n := fun p => inj p.1 n (e.back p.2)
  have hc : Continuous h := (injContinuous n).comp
    (continuous_fst.prodMk (e.back.hom.continuous.comp continuous_snd))
  let d : W × T ≃ₜ (Z × T) ⊕ (PUnit.{u+1} × T) := Homeomorph.sumProdDistrib
  let g : W × T → towerZ Z n := (Sum.elim h (fun _ => (towerZ Z n).point)) ∘ d
  have cg : Continuous g := (continuous_sumElim.mpr ⟨hc,continuous_const⟩).comp d.continuous
  have hg (p : W × T) (hp : p.1 = W.point ∨ p.2 = T.point) :
      g p = (towerZ Z n).point := by
    rcases p with ⟨z,x⟩
    change z = W.point ∨ x = T.point at hp
    rcases hp with rfl|rfl
    · rfl
    · cases z with
      | inl z => exact ((inj z n).comp e.back).point_eq
      | inr => rfl
  exact ⟨⟨Quot.lift g (fun p q a => (hg p a.1).trans (hg q a.2).symm),
    continuous_quot_lift _ cg⟩,fun _ => Subsingleton.elim _ _,fun _ => rfl,fun _ a => a.elim⟩

lemma retract [Nonempty Z] [LocallyCompactSpace Z]
    (e : Frame (towerS.{u} n) (pointed S)) :
    ∃ r : Maps (atPt (towerZ Z n)) (labelled Z S),
      ∀ y, r.map ((fromLabel e).map y) = y := by
  let W := TOP05.Spaces.plus Z
  let T := pointed S
  let M := parameterSmash W T
  let g : C(Z × towerS.{u} n,M) :=
    ⟨fun p => smashPair W T (.inl p.1) (e.e p.2),
      continuous_quot_mk.comp ((continuous_inl.comp continuous_fst).prodMk
        (e.e.continuous.comp continuous_snd))⟩
  obtain ⟨r,hr⟩ := extendLabel n M g (fun z =>
    Quot.sound ⟨Or.inr e.base,Or.inl rfl⟩)
  refine ⟨ptMap r,?_⟩
  intro y
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨z|⟨⟩,x⟩
    · exact (hr z (e.e.symm x)).trans (congrArg (smashPair W T (.inl z))
        (e.e.apply_symm_apply x))
    · exact r.point_eq.trans (Quot.sound ⟨Or.inl rfl,Or.inl rfl⟩)


lemma generateAt [Nonempty Z] [LocallyCompactSpace Z]
    (e : Frame (towerS.{u} n) (pointed S))
    {j : Z → Maps S (labelled Z S)} {π : Maps (labelled Z S) S}
    (hj : formulas Z S j π) (k : ℤ) (hk : k = n)
    (x : reduced S k) (hx : Function.Surjective (fun a : ℤ => a • x))
    (y : reduced (atPt (towerZ Z n)) k) :
    y ∈ AddSubgroup.closure (Set.range fun z => imageMap k (comp (fromLabel e) (j z)) x) := by
  let G := AddSubgroup.closure (Set.range fun z => imageMap k (comp (fromLabel e) (j z)) x)
  refine generate n k hk G ?_ y
  intro z w
  have hi := (CollapseOrientation.frameIso e k).2
  obtain ⟨a,rfl⟩ := (asIso (push e.back k)).toLinearEquiv.surjective w
  obtain ⟨b,rfl⟩ := hx a
  have he : underlying (comp (fromLabel e) (j z)) = (inj z n).comp e.back := by
    apply BasedMap.ext
    intro p
    exact congrArg (fromLabel e).map (hj.1 z p)
  have mem : imageMap k (comp (fromLabel e) (j z)) x ∈ G :=
    AddSubgroup.subset_closure ⟨z,rfl⟩
  have eq : imageMap k (comp (fromLabel e) (j z)) (b • x) =
      (push (inj z n) k).hom ((push e.back k).hom (b • x)) := by
    change (push (underlying _) k).hom _ = _
    rw [he,CollapseOrientation.compPush]
    rfl
  exact eq ▸ (show imageMap k (comp (fromLabel e) (j z)) (b • x) ∈ G by
    rw [map_zsmul]; exact G.zsmul_mem mem b)

theorem evaluation : CollapseLabelledDegreeSpec.evaluation.{u} := by
  intro O L B N m h Z _ _ S j π hj F V A _ ρ y d hv x hx hd
  apply readTest O hj F V ρ y d hv x hx hd
  cases isEmpty_or_nonempty Z with
  | inl hZ =>
    rw [emptyTest]
    exact AddSubgroup.zero_mem _
  | inr hZ =>
    obtain ⟨n,hn⟩ : ∃ n : ℕ, N+m = n+2 := ⟨N+m-2,by omega⟩
    obtain ⟨e⟩ := domFrame.{u} (n+2) hn
    obtain ⟨r,hr⟩ := retract (Z := Z) e
    let Y := atPt (towerZ Z (n+2))
    have : CompactlyGeneratedSpace Y.total := cg Z _
    refine reduceToHomology O L π F V x hx Y n hn (conn Z n) r
      (comp (fromLabel e) F) (fun z => comp (fromLabel e) (j z))
      (FibreStableCone.extMap fun t => hr (F.map t))
      (fun z => FibreStableCone.extMap fun t => hr ((j z).map t)) ?_
    exact generateAt e hj _ (by omega) x hx _

end IndexGeometry.TOP08.CollapseLabelledDegree

