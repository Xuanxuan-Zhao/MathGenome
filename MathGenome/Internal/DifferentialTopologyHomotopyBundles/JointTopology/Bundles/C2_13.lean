import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_12
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
set_option linter.style.haveILetI false
open CategoryTheory P202Specs P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula Bundles.Frames
universe w
section Algebra
open Polynomial
variable {A B : Type*} [Ring A] [Ring B] {f : A →+* B} {x : B} {r : ℕ}

lemma factorization {a : Fin r → A} (h : Presentation f x r a)
    (b : Fin r → A)
    (hz : ((List.finRange r).map fun i => x + f (b i)).prod = 0) :
    relation r a = ((List.finRange r).map fun i => X + C (b i)).prod := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨_,e,ec,ex,_,hk⟩ := h
  have aux (l : List (Fin r)) :
      ((l.map fun i => X + C (b i)).prod).Monic ∧
      ((l.map fun i => X + C (b i)).prod).natDegree ≤ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons]
      exact ⟨(monic_X_add_C _).mul ih.1, natDegree_mul_le.trans
        (by rw [natDegree_X_add_C,add_comm]; exact Nat.add_le_add_right ih.2 _)⟩
  have hd : degree (relation r a) = r := by
    unfold relation
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt a),
      degree_X_pow]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (show (relation r a).Monic from
    monic_X_pow_add (degree_sum_fin_lt a)) (aux _).1
  · apply (hk _).mp
    simpa only [map_list_prod,List.map_map,Function.comp_def,map_add,ec,ex] using
      (show e ((List.finRange r).map fun i => X + C (b i)).prod = 0 by
        simp only [map_list_prod,List.map_map,Function.comp_def,map_add,ec,ex,hz])
  · rw [natDegree_eq_of_degree_eq_some hd]
    simpa using (aux (List.finRange r)).2
end Algebra

open LerayHirsch BLerayKunneth BLerayLocal P202.CupProduct
open SmallChainHomology (OpenCover)
local notation "pb" => P202Specs.CupProduct.pullback
variable {R : Type} [CommRing R] {Y : TopCat.{w}} {n : ℕ}

lemma relativeRep (S : Set Y) (x : H R Y (n+1))
    (hx : hPullback R (subIncl S) _ x = 0) :
    ∃ a : Z R Y (n+1), cl R Y _ a = x ∧ pb R (subIncl S) _ a.val = 0 := by
  obtain ⟨a,rfl⟩ := cl_surj R Y _ x
  let A := (cycleCochainEquiv R Y (n+1)).symm a
  change hPullback R _ _ ((CohomologyPairs.ordinaryCochains R R Y).homologyπ _ A) = 0 at hx
  rw [hPullback_homologyπ] at hx
  obtain ⟨u,hu⟩ := (homologyπ_eq_zero_iff_positive R _ n _).mp hx
  rw [cocycleValue_pullback,show cocycleValue R Y _ A = a.val from
    congrArg Subtype.val ((cycleCochainEquiv R Y _).apply_symm_apply a)] at hu
  obtain ⟨v,hv⟩ := extendCochain S u
  let b : Z R Y (n+1) := ⟨delta R Y n v, DFunLike.congr_fun (delta_squared R Y n) v⟩
  refine ⟨a-b,(map_sub (cl R Y _) a b).trans (by rw [cl_boundary b v rfl,sub_zero]),?_⟩
  change pb R _ _ (a.val - delta R Y n v) = 0
  rw [map_sub,← pullDelta,hv,hu,sub_self]

lemma coverProduct (μ : NaturalCohomologyRing.{0,w} R) {r : ℕ}
    (S : Fin r → Set Y) (ho : ∀ i, IsOpen (S i)) (hc : ∀ y, ∃ i, y ∈ S i)
    (x : Fin r → H R Y (n+1)) (hx : ∀ i, hPullback R (subIncl (S i)) _ (x i) = 0) :
    letI := (μ.ring Y).gradedRing
    ((List.finRange r).map fun i => DirectSum.of (H R Y) _ (x i)).prod = 0 := by
  letI := (μ.ring Y).gradedRing
  have aux (l : List (Fin r)) : ∃ (m : ℕ) (a : Z R Y m),
      DirectSum.of (H R Y) m (cl R Y m a) =
        (l.map fun i => DirectSum.of (H R Y) _ (x i)).prod ∧
      ∀ i ∈ l, pb R (subIncl (S i)) m a.val = 0 := by
    induction l with
    | nil =>
      obtain ⟨a,ha⟩ := cl_surj R Y 0 GradedMonoid.GOne.one
      exact ⟨0,a,by rw [ha]; rfl,by simp⟩
    | cons i l ih =>
      obtain ⟨m,b,hb,hv⟩ := ih
      obtain ⟨a,ha,hu⟩ := relativeRep (S i) _ (hx i)
      let A := (cycleCochainEquiv R Y _).symm a
      let B := (cycleCochainEquiv R Y _).symm b
      obtain ⟨c,hc',he⟩ := (μ.ring Y).represents _ _ A B
      let z := cycleCochainEquiv R Y _ c
      have hz : z.val = cup R Y _ _ a.val b.val := by
        change cocycleValue R Y _ c = _
        rw [hc',show cocycleValue R Y _ A = a.val from
          congrArg Subtype.val ((cycleCochainEquiv R Y _).apply_symm_apply a),
          show cocycleValue R Y _ B = b.val from
          congrArg Subtype.val ((cycleCochainEquiv R Y _).apply_symm_apply b)]
      refine ⟨_,z,?_,?_⟩
      · rw [List.map_cons,List.prod_cons,← hb,← ha,DirectSum.of_mul_of,(μ.ring Y).product_eq]
        congr 1
        simp only [z,cl,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
        exact he.symm
      · intro j hj
        rw [hz,P202.CupProduct.cup_natural]
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hu,map_zero,LinearMap.zero_apply]
        · rw [hv j hj,map_zero]
  let U : OpenCover Y (ULift.{w} (Fin r)) :=
    ⟨fun i => S i.down,fun i => ho _,fun y => (hc y).elim fun i h => ⟨⟨i⟩,h⟩⟩
  obtain ⟨m,a,ha,hv⟩ := aux (List.finRange r)
  rw [← ha]
  have hv' : Vanishes U a.val := fun i => hv i.down (List.mem_finRange _)
  suffices cl R Y m a = 0 by rw [this,map_zero]
  cases m with
  | zero =>
    have h : a = 0 := Subtype.ext (nullZero U a.val a.property hv')
    rw [h,map_zero]
  | succ m =>
    obtain ⟨b,hb,_⟩ := nullPrimitive U a.val a.property hv'
    exact cl_boundary a b hb
section Geometry
open Bundle Filter Topology
variable {K : Type} [RCLike K] {X : Type w} [TopologicalSpace X]
  {V : VBundle K X} {L : Fin V.rank → VBundle K X} (s : LineSplitting V L)

def component (j : Fin V.rank) (p : Projective V) : p.line.val →ₗ[K] (L j).E p.base :=
  (LinearMap.proj j).comp ((s.coord p.base).toLinearMap.comp p.line.val.subtype)

def patch (j : Fin V.rank) : Set (Projective V) := {p | ∃ v, component s j p v ≠ 0}

lemma patches_cover (p : Projective V) : ∃ j, p ∈ patch s j := by
  obtain ⟨v,hv,_⟩ := finrank_eq_one_iff'.mp p.line.property
  by_contra! h
  apply hv
  apply Subtype.ext
  apply (s.coord p.base).injective
  change s.coord p.base v.val = s.coord p.base 0
  rw [map_zero]
  funext j
  exact by_contra fun hn => h j ⟨v,hn⟩

lemma component_inj (j : Fin V.rank) (p : patch s j) :
    Function.Injective (component s j p.val) := by
  obtain ⟨v,hv⟩ := p.property
  have hn : v ≠ 0 := fun e => hv (by rw [e,map_zero])
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have hy' : y ∈ Submodule.span K {v} := by
    rw [(finrank_eq_one_iff_of_nonzero v hn).mp p.val.line.property]
    trivial
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy'
  rw [map_smul] at hy
  rw [(smul_eq_zero.mp hy).resolve_right hv,zero_smul]

lemma nonzero_open (W : VBundle K X) : IsOpen {z : W.Total | z.2 ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let e := trivializationAt W.F W.E z.1
  have ha : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hn : (e z).2 ≠ 0 := by
    change e.continuousLinearEquivAt K _ ha z.2 ≠ 0
    exact (map_ne_zero_iff _ (e.continuousLinearEquivAt K _ ha).injective).mpr hz
  filter_upwards [e.open_source.mem_nhds (e.mem_source.mpr ha),
    (e.continuousAt (e.mem_source.mpr ha)).snd.eventually_ne hn] with y hy h
  exact fun h0 => h (show e.continuousLinearEquivAt K _ (e.mem_source.mp hy) y.2 = 0 by
    rw [h0,map_zero])

variable {W : VBundle K X} (hr : W.rank = 1)
include hr in
lemma fiber_one (x : X) : Module.finrank K (W.E x) = 1 :=
  (VectorBundle.continuousLinearEquivAt K W.F W.E x).toLinearEquiv.finrank_eq.trans hr

def patchBase (j : Fin V.rank) (c : Continuous (Projective.base (V := V))) :
    C(patch s j,X) := ⟨fun p => p.val.base,c.comp continuous_subtype_val⟩

variable (j : Fin V.rank) (c : Continuous (Projective.base (V := V)))
abbrev patchLine := (L j).pullback (patchBase s j c)

def localEquiv (q : Projective (patchLine s j c)) :
    q.line.val ≃ₗ[K] q.base.val.line.val :=
  (LinearEquiv.ofInjectiveOfFinrankEq
    ((component s j q.base.val).codRestrict q.line.val (fun v => by
      have he : q.line.val = ⊤ := Submodule.eq_top_of_finrank_eq
        (q.line.property.trans (fiber_one (W := patchLine s j c) (s.rank j) q.base).symm)
      rw [he]
      trivial))
    (fun _ _ h => component_inj s j q.base (congrArg Subtype.val h))
    (q.base.val.line.property.trans q.line.property.symm)).symm

lemma openPatch (A : ProjectiveDualExistence.Atlas V) :
    IsOpen (patch s j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let u := A.v p
  have hu : ContinuousAt (fun q => (⟨q.base,component s j q (u q)⟩ : (L j).Total)) p :=
    (s.continuous j).continuousAt.comp
      (ProjectiveDualExistence.underlying_cont.continuousAt.comp
        ((A.cont p).continuousAt ((A.op p).mem_nhds (A.mem p))))
  have hn : component s j p (u p) ≠ 0 :=
    (map_ne_zero_iff _ (component_inj s j ⟨p,hp⟩)).mpr (A.nz p p)
  filter_upwards [hu ((nonzero_open (L j)).mem_nhds hn)] with q hq
  exact ⟨u q,hq⟩

def patchMap (cp : Continuous (Projective.base (V := patchLine s j c))) :
    C(Projective (patchLine s j c),Projective V) :=
  ⟨fun q => q.base.val,continuous_subtype_val.comp cp⟩

lemma coordContinuous (cp : Continuous (Projective.base (V := patchLine s j c)))
    (t : Set (Projective V)) (v : ∀ p : Projective V, p.line.val)
    (hv : ContinuousOn (fun p => (⟨p,v p⟩ : Tautological V)) t) :
    ContinuousOn (fun q => (⟨q,(localEquiv s j c q).symm (v (patchMap s j c cp q))⟩ :
      Tautological (patchLine s j c))) (patchMap s j c cp ⁻¹' t) := by
  let f := patchMap s j c cp
  let u := f ⁻¹' t
  have hc : Continuous (fun q : u => (⟨f q.val,v (f q.val)⟩ : Tautological V)) :=
    hv.comp_continuous (f.continuous.comp continuous_subtype_val) (fun q => q.property)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_induced_rng.mpr
  refine continuous_subtype_val.prodMk ?_
  apply (inducing_pullbackTotalSpaceEmbedding (L j).F (L j).E (patchBase s j c)).continuous_iff.mpr
  exact (cp.comp continuous_subtype_val).prodMk
    ((s.continuous j).comp (ProjectiveDualExistence.underlying_cont.comp hc))
end Geometry
section RankOne
variable {K : Type} [RCLike K] {X : Type w} [TopologicalSpace X]
  {W : VBundle K X} {d : ℕ} {std : DiskSpec.E d → K}
  {μ : NaturalCohomologyRing.{0,w} R}
  {π : P W ⟶ TopCat.of X} {v : H R (P W) d}

lemma firstEquation (hr : W.rank = 1) (h : Laws μ std W)
    (he : Equation W π μ v (coeff μ std W)) :
    DirectSum.of (H R (P W)) d v +
    DirectSum.of (H R (P W)) (d*1)
      (hPullback R π _ (classes μ std W 1)) = 0 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P W)).gradedRing
  letI := (μ.ring (P W)).algebra
  let j : Fin W.rank := ⟨0,by omega⟩
  have hc : liftCoeff W (coeff μ std W) j =
      DirectSum.of (H R (TopCat.of X)) (d*1) (classes μ std W 1) := by
    unfold liftCoeff
    rw [← h.2.2.1 j,show W.rank - j.val = 1 by simp [j,hr]]
  unfold Equation expand at he
  dsimp only at he
  rw [Finset.sum_eq_single j,show j.val = 0 from rfl,pow_zero,mul_one,hc,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,μ.pullback_homogeneous,hr,pow_one] at he
  · exact he
  · intro i _ hi
    exact (hi (Fin.ext (by have := i.isLt; change i.val = 0; omega))).elim
  · simp

lemma rankOneInjective (hr : W.rank = 1) (hb : BasisLaw W π μ v) (x : HStar R (TopCat.of X))
    (hx : letI := (μ.ring (TopCat.of X)).gradedRing
          letI := (μ.ring (TopCat.of X)).algebra
          letI := (μ.ring (P W)).gradedRing
          letI := (μ.ring (P W)).algebra
          μ.pullback π x = 0) : x = 0 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P W)).gradedRing
  letI := (μ.ring (P W)).algebra
  let j : Fin W.rank := ⟨0,by omega⟩
  suffices (fun _ : Fin W.rank => x) = fun _ => (0 : HStar R (TopCat.of X)) from
    congrFun this j
  apply hb.1
  simp [expand,hx]
end RankOne

section Classes
variable {K : Type} [RCLike K] {X : Type w} [TopologicalSpace X]
  {V : VBundle K X} {d : ℕ} {std : DiskSpec.E d → K}
  {μ : NaturalCohomologyRing.{0,w} R}

def firstClass (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
    (W : VBundle K X) : H R (TopCat.of X) d := (Nat.mul_one d) ▸ classes μ std W 1

lemma firstLift :
    DirectSum.of (H R (TopCat.of X)) d (firstClass μ std V) =
      DirectSum.of (H R (TopCat.of X)) (d*1) (classes μ std V 1) := by
  unfold firstClass
  generalize classes μ std V 1 = a
  generalize Nat.mul_one d = h
  generalize d*1 = k at a h ⊢
  cases h
  rfl

lemma firstRoot {π : P V ⟶ TopCat.of X} {v : H R (P V) d}
    (hr : V.rank = 1) (h : Laws μ std V)
    (he : Equation V π μ v (coeff μ std V)) :
    v + hPullback R π d (firstClass μ std V) = 0 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  apply DirectSum.of_injective (β := H R (P V)) d
  rw [map_add,map_zero,← μ.pullback_homogeneous,firstLift,μ.pullback_homogeneous]
  exact firstEquation hr h he

lemma firstNatural (h : Laws μ std V) {B : Type w} [TopologicalSpace B] (g : C(B,X)) :
    firstClass μ std (V.pullback g) = hPullback R (TopCat.ofHom g) d (firstClass μ std V) := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (TopCat.of B)).gradedRing
  letI := (μ.ring (TopCat.of B)).algebra
  apply DirectSum.of_injective (β := H R (TopCat.of B)) d
  rw [← μ.pullback_homogeneous,firstLift,firstLift,μ.pullback_homogeneous,h.2.2.2.2.2 g]
end Classes

section Splitting
variable {K : Type} [RCLike K] {X : Type w} [TopologicalSpace X]
  {V : VBundle K X} {L : Fin V.rank → VBundle K X}
  {d : ℕ} {std : DiskSpec.E d → K} {μ : NaturalCohomologyRing.{0,w} R}

lemma formulaForClasses (F : Formula V R std) (h : Laws μ std V) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    letI := (μ.ring (TopCat.of X)).algebra
    letI := (μ.ring (P V)).gradedRing
    letI := (μ.ring (P V)).algebra
    ∃ v : H R (P V) d, Euler V std v ∧ BasisLaw V (project V) μ v ∧
      Equation V (project V) μ v (coeff μ std V) ∧
      Presentation (μ.pullback (project V)).toRingHom (DirectSum.of _ d v)
        V.rank (liftCoeff V (coeff μ std V)) := by
  obtain ⟨π,hπ,_,v,hv,b⟩ := F
  have ep : π = project V := TopCat.ext hπ
  subst π
  obtain ⟨hb,a,ha,_,hp,_⟩ := b μ
  have ea := h.2.1 a ⟨project V,fun _ => rfl,v,hv,ha⟩
  subst a
  exact ⟨v,hv,hb,ha,hp⟩

variable (F : ∀ {B : Type w} [TopologicalSpace B] (W : VBundle K B), Formula W R std)
  (laws : ∀ {B : Type w} [TopologicalSpace B] (W : VBundle K B), Laws μ std W)
  (sign : ScalarSign R std)
lemma restrictRoot {B : Type w} [TopologicalSpace B] (W : VBundle K B)
    (M : VBundle K X) (g : C(B,X)) (i : TopCat.of B ⟶ P V)
    (f : C(Projective W,Projective V))
    (hf : project W ≫ i = TopCat.ofHom f)
    (hg : i ≫ project V = TopCat.ofHom g)
    (hr : W.rank = 1) (hW : Laws μ std W) (FW : Formula W R std)
    (hn : firstClass μ std W =
      hPullback R (TopCat.ofHom g) d (firstClass μ std M))
    {v : H R (P V) d}
    (ht : ∀ z, Euler W std z → hPullback R (TopCat.ofHom f) d v = z) :
    hPullback R i d (v + hPullback R (project V) d (firstClass μ std M)) = 0 := by
  obtain ⟨z,hz,hb,he,_⟩ := formulaForClasses FW hW
  have root := firstRoot hr hW he
  rw [hn,← ht z hz] at root
  letI := (μ.ring (TopCat.of B)).gradedRing
  letI := (μ.ring (TopCat.of B)).algebra
  letI := (μ.ring (P W)).gradedRing
  letI := (μ.ring (P W)).algebra
  apply DirectSum.of_injective (β := H R (TopCat.of B)) d
  rw [map_zero]
  apply rankOneInjective hr hb
  rw [μ.pullback_homogeneous,map_add (hPullback R i d),compH i,hg,
    map_add (hPullback R (project W) d),compH (project W) i,hf,root,map_zero]

include F laws sign

/-- Over the open set where the j-th component is nonzero, the tautological
line maps isomorphically onto the pullback of the j-th line. Compare the
two Euler representatives after projectivizing this pullback line. -/
lemma localRoot (s : LineSplitting V L) (j : Fin V.rank)
    {v : H R (P V) d} (hv : Euler V std v) :
    hPullback R (subIncl (Z := P V) (patch s j)) d
      (v + hPullback R (project V) d (firstClass μ std (L j))) = 0 := by
  let c : Continuous (Projective.base (V := V)) := (project V).hom.continuous
  let W := patchLine s j c
  let cp : Continuous (Projective.base (V := W)) := (project W).hom.continuous
  let f := patchMap s j c cp
  refine restrictRoot W (L j) (patchBase s j c) _ f rfl rfl (s.rank j) (laws W)
    (F W) (firstNatural (laws (L j)) _) ?_
  intro z hz
  obtain ⟨D⟩ := hv.1
  refine euler_unique W ⟨hz.1,?_⟩ hz
  intro C
  exact image_transport V W D C f (localEquiv s j c) sign (coordContinuous s j c cp) (hv.2 D)

lemma splitFormulaOfLaws (s : LineSplitting V L) (hd : 0 < d) : SplitFormula V L μ std := by
  cases d with
  | zero => omega
  | succ n =>
    letI := (μ.ring (TopCat.of X)).gradedRing
    letI := (μ.ring (TopCat.of X)).algebra
    letI := (μ.ring (P V)).gradedRing
    letI := (μ.ring (P V)).algebra
    obtain ⟨v,hv,_,_,hp⟩ := formulaForClasses (F V) (laws V)
    apply factorization hp
    choose U a ho hu hn ha using taut_section V
    let A : ProjectiveDualExistence.Atlas V := ⟨U,a,ho,hu,hn,ha⟩
    have hz := coverProduct (Y := P V) μ (patch s) (fun j => openPatch s j A)
      (patches_cover s) (fun j => v + hPullback R (project V) _ (firstClass μ std (L j)))
      (fun j => localRoot F laws sign s j hv)
    simp only [map_add,← μ.pullback_homogeneous,firstLift] at hz
    exact hz
end Splitting

theorem splitReal_conditional (h : realType.{w}) : splitRealType.{w} := by
  intro μ X _ V L s
  exact splitFormulaOfLaws (fun W => ProjectiveFormula.real _ W)
    (fun W => h μ W) real_scalarSign s one_pos

theorem splitComplex_conditional (h : complexType.{w}) : splitComplexType.{w} := by
  intro μ X _ V L s
  exact splitFormulaOfLaws (fun W => ProjectiveFormula.complex _ W)
    (fun W => h μ W) complex_scalarSign s (by decide)
end JointTopology.Characteristic

universe v8_closure_3d6b8af6554cf483_u0
theorem _root_.«JointTopology».«Characteristic».«splitComplex» : _root_.«JointTopology».«Characteristic».«splitComplexType».{v8_closure_3d6b8af6554cf483_u0} :=
  @_root_.«JointTopology».«Characteristic».«splitComplex_conditional».{v8_closure_3d6b8af6554cf483_u0} (@_root_.«JointTopology».«Characteristic».«complex».{v8_closure_3d6b8af6554cf483_u0})
theorem _root_.«JointTopology».«Characteristic».«splitReal» : _root_.«JointTopology».«Characteristic».«splitRealType».{v8_closure_3d6b8af6554cf483_u0} :=
  @_root_.«JointTopology».«Characteristic».«splitReal_conditional».{v8_closure_3d6b8af6554cf483_u0} (@_root_.«JointTopology».«Characteristic».«real».{v8_closure_3d6b8af6554cf483_u0})
