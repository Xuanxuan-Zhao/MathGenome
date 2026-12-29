import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_BLOCK_AB
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClosedPush
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Manifold
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.FspaceOpenMapping
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ChartQuotient
noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology Filter TopCat.Presheaf
namespace FourVolumes.AN05.SectionTopology
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring} {n : ℕ}

lemma continuousPatch {U : Opens X} (P : Patch A F) (h : P.W ≤ U) :
    @Continuous _ _ (canonical A F U) P.space (restrict F h) :=
  continuous_iff_le_induced.mpr (iInf_le (test A F U) ⟨P,h⟩)

theorem restriction_conditional : restrictionType := by
  intro X A F _ U V h
  apply continuous_iInf_rng.mpr
  intro P
  apply continuous_induced_rng.mpr
  have e : restrict F P.property ∘ restrict F h = restrict F (P.property.trans h) :=
    funext fun z => (F.val.map_comp_apply (homOfLE h).op (homOfLE P.property).op z).symm
  rw [e]
  exact continuousPatch P.val _

lemma scalarLift (e : AnalyticChart A.toLocalComplexSheaf n)
    (D : Opens (Cn n)) (W : Opens X) (sub : W ≤ e.domain)
    (cut : ∀ z : e.domain, z.val ∈ W ↔ e.coord z ∈ D)
    (g : Cn n → ℂ) (hg : HolomorphicOn g D) :
    ∃ s : Scalars A.ring W, ∀ x : W, germ A.ring.obj W x.val x.property s =
      e.proj ⟨x.val,sub x.property⟩
        (ambientGerm g D.isOpen hg _ ((cut ⟨x.val,sub x.property⟩).mp x.property)) := by
  choose V i t m ht using fun x : W => e.sections D g hg ⟨x.val,sub x.property⟩
    ((cut ⟨x.val,sub x.property⟩).mp x.property)
  let B := fun x => V x ⊓ W
  let j (x) : B x ⟶ W := homOfLE inf_le_right
  let k (x) : B x ⟶ V x := homOfLE inf_le_left
  let u (x) := A.ring.obj.map (k x).op (t x)
  have cov : W ≤ iSup B := fun x h => Opens.mem_iSup.mpr ⟨⟨x,h⟩,m ⟨x,h⟩,h⟩
  have compat : IsCompatible A.ring.obj B u := by
    intro x y
    apply section_ext A.ring
    intro z hz
    simp only [u,germ_res_apply]
    exact (ht x ⟨z,hz.1.1⟩).choose_spec.trans (ht y ⟨z,hz.2.1⟩).choose_spec.symm
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring B W j cov u compat
  refine ⟨s,fun x => ?_⟩
  have b : x.val ∈ B x := ⟨m x,x.property⟩
  rw [← germ_res_apply A.ring.obj (j x) x.val b s, hs x]
  unfold u
  rw [germ_res_apply]
  exact (ht x ⟨x.val,m x⟩).choose_spec


lemma patchScalar (e : AnalyticChart A.toLocalComplexSheaf n)
    (D : Opens (Cn n)) (W : Opens X) (sub : W ≤ e.domain)
    (cut : ∀ z : e.domain, z.val ∈ W ↔ e.coord z ∈ D) :
    ∃ q : Coeff D → Scalars A.ring W, ∀ (f : Coeff D) (l : Cn n → ℂ)
      (hl : HolomorphicOn l D), (∀ z : D, l z.val = f.val z) → ∀ z : W,
      germ A.ring.obj W z.val z.property (q f) =
        e.proj ⟨z.val,sub z.property⟩
          (ambientGerm l D.isOpen hl _ ((cut ⟨z.val,sub z.property⟩).mp z.property)) := by
  choose g hg he using fun f : Coeff D => f.property
  choose q hq using fun f => scalarLift (A := A) e D W sub cut (g f) (hg f)
  have eq (f : Coeff D) (l : Cn n → ℂ) (hl : HolomorphicOn l D)
      (el : ∀ z : D, l z.val = f.val z) (z : W) :
      germ A.ring.obj W z.val z.property (q f) =
        e.proj ⟨z.val,sub z.property⟩
          (ambientGerm l D.isOpen hl _ ((cut ⟨z.val,sub z.property⟩).mp z.property)) := by
    rw [hq f z]
    apply congrArg (e.proj _)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds ((cut ⟨z.val,sub z.property⟩).mp z.property)] with a ha
    exact (he f ⟨a,ha⟩).trans (el ⟨a,ha⟩).symm
  exact ⟨q,eq⟩

lemma patchAt (A : ComplexSpace X) (F : Modules A.ring) (hF : coherent F)
    (U : Opens X) (x : U) : ∃ P : On A F U, x.val ∈ P.val.W := by
  obtain ⟨n,e,hx⟩ := A.cover x.val
  obtain ⟨V,hv,p,s,hs⟩ := hF.1 x.val
  let y : e.domain := ⟨x.val,hx⟩
  obtain ⟨B,o,b⟩ := e.embedding.isInducing.isOpen_iff.mp
    ((U ⊓ V : Opens X).isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  have hy : e.coord y ∈ B := show y ∈ e.coord ⁻¹' B from by
    rw [b]
    exact ⟨x.property,hv⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((o.inter e.ambient.isOpen).mem_nhds (show e.coord y ∈ B ∩ (e.ambient : Set _) from
      ⟨hy,e.inside y⟩))
  let R : Polyradius n := ⟨fun _ => r,fun _ => hr⟩
  let D : Opens (Cn n) := ⟨polydisc (e.coord y) R,SpaceCharts.discOpen _ _⟩
  have hd : (D : Set _) ⊆ B ∩ (e.ambient : Set _) := by
    intro z hz
    apply hb
    rw [Metric.mem_ball,dist_eq_norm]
    exact (pi_norm_lt_iff hr).mpr hz
  let W : Opens X := ⟨Subtype.val '' (e.coord ⁻¹' (D : Set _)),
    e.domain.isOpen.isOpenMap_subtype_val _ (D.isOpen.preimage e.embedding.continuous)⟩
  have sub : W ≤ e.domain := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have cut (z : e.domain) : z.val ∈ W ↔ e.coord z ∈ D :=
    Subtype.val_injective.mem_set_image
  have small : W ≤ U ⊓ V := by
    rintro _ ⟨z,hz,rfl⟩
    have h : z ∈ e.coord ⁻¹' B := (hd hz).1
    rw [b] at h
    exact h
  obtain ⟨q,eq⟩ := patchScalar (A := A) e D W sub cut
  refine ⟨⟨⟨n,e,D,⟨_,R,rfl⟩,fun _ h => (hd h).2,W,sub,cut,q,eq,p,_,
    Operations.smaller hs (small.trans inf_le_right)⟩,small.trans inf_le_left⟩,?_⟩
  apply (cut y).mpr
  intro i
  simpa [R] using hr

theorem cover_conditional : coverType := by
  intro X _ A F hF U
  obtain ⟨S,c,h⟩ := isOpen_iUnion_countable
    (fun P : On A F U => (P.val.W : Set X)) (fun P => P.val.W.isOpen)
  refine ⟨S,c,fun x hx => ?_⟩
  obtain ⟨P,hP⟩ := patchAt A F hF U ⟨x,hx⟩
  obtain ⟨Q,m,w⟩ := Set.mem_iUnion₂.mp (h.symm ▸ (Set.mem_iUnion.mpr ⟨P,hP⟩ :
    x ∈ ⋃ P : On A F U, (P.val.W : Set X)))
  exact ⟨Q,m,w⟩

def Patch.point (P : Patch A F) (x : P.W) : P.D :=
  ⟨P.e.coord ⟨x.val,P.sub x.property⟩,(P.cut _).mp x.property⟩

lemma vanishDiff (P : Patch A F) (x : P.W) (f : Coeff P.D) :
    VanishesAt A (P.q f - A.scalar P.W (f.val (P.point x))) x := by
  let y : P.e.domain := ⟨x.val,P.sub x.property⟩
  obtain ⟨v,_,hv,hc,hu,_⟩ := (SpaceCharts.chartAlgebra P.e y).2
  obtain ⟨g,hg,eg⟩ := f.property
  apply (hu _).mp
  rw [map_sub,P.germs f g hg eg,← A.natural (homOfLE P.sub),germ_res_apply,map_sub]
  rw [hv,hc]
  exact sub_eq_zero.mpr (eg (P.point x))

lemma valueLift (P : Patch A F) (x : P.W) (a : Fin P.rank → Coeff P.D) :
    value A F P.W x (P.lift a) = value A F P.W x
      (∑ i, A.scalar P.W ((a i).val (P.point x)) • P.row i) := by
  unfold Patch.lift
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.subset_closure
  refine ⟨P.W,x.property,_,P.row i,vanishDiff P x (a i),?_⟩
  rw [sub_smul,map_sub]

lemma valuePatch (P : Patch A F) (x : P.W) :
    @Continuous _ _ P.space (fiberSpace A F x.val) (value A F P.W x) := by
  let := fiberSpace A F x.val
  apply continuous_coinduced_dom.mpr
  let L := fun a : Fin P.rank → ℂ => value A F P.W x
    (∑ i, A.scalar P.W (a i) • P.row i)
  have hL : Continuous L := by
    apply continuous_iff_coinduced_le.mpr
    exact le_iSup_of_le P.W (le_iSup_of_le x.property
      (le_iSup_of_le P.rank (le_iSup_of_le P.row le_rfl)))
  have h : Continuous (fun a : Fin P.rank → Coeff P.D => fun i => (a i).val (P.point x)) :=
    continuous_pi fun i => (continuous_eval_const _).comp
      (continuous_subtype_val.comp (continuous_apply i))
  exact (hL.comp h).congr (fun a => (valueLift P x a).symm)

theorem evaluation_conditional : evaluationType := by
  intro X _ A F hF U x
  obtain ⟨P,h⟩ := patchAt A F hF U x
  let y : P.val.W := ⟨x.val,h⟩
  have eq : (value A F P.val.W y) ∘ restrict F P.property = value A F U x := by
    funext s
    exact congrArg (QuotientAddGroup.mk' (multiples A F x.val))
      (germ_res_apply (underlying F).obj (homOfLE P.property) x.val h s)
  rw [← eq]
  let := canonical A F U
  let := P.val.space
  let := fiberSpace A F x.val
  exact (valuePatch P.val y).comp (continuousPatch P.val P.property)

variable {G : Modules A.ring} {p : ℕ}

def zeroCoeff (D : Opens (Cn n)) : Coeff D :=
  ⟨0,fun _ => 0,(holomorphicIff D.isOpen).mpr (differentiableOn_const _),fun _ => rfl⟩

lemma qZero (P : Patch A F) : P.q (zeroCoeff P.D) = 0 := by
  apply section_ext A.ring
  intro x hx
  rw [P.germs _ (fun _ => 0) ((holomorphicIff P.D.isOpen).mpr (differentiableOn_const _))
    (fun _ => rfl) ⟨x,hx⟩,map_zero]
  exact map_zero (P.e.proj _)

def targetPatch (P : Patch A F) (u : F ⟶ G) (t : Fin p → Sections G P.W)
    (ht : generates G t) : Patch A G where
  dim := P.dim
  e := P.e
  D := P.D
  disk := P.disk
  inside := P.inside
  W := P.W
  sub := P.sub
  cut := P.cut
  q := P.q
  germs := P.germs
  rank := p + P.rank
  row := Fin.append t (fun i => u.val.app (op P.W) (P.row i))
  gen := by
    intro V h s x hx
    obtain ⟨B,k,b,a,ha⟩ := ht V h s x hx
    refine ⟨B,k,b,Fin.append a 0,?_⟩
    rw [Operations.joinMap,map_zero,add_zero,ha]

lemma onTarget (P : Patch A F) (u : F ⟶ G) (t : Fin p → Sections G P.W)
    (ht : generates G t) :
    @Continuous _ _ P.space (targetPatch P u t ht).space (u.val.app (op P.W)) := by
  apply continuous_coinduced_dom.mpr
  let Q := targetPatch P u t ht
  let := Q.space
  let L := fun a : Fin P.rank → Coeff P.D => Fin.append (fun _ : Fin p => zeroCoeff P.D) a
  have hL : Continuous L := by
    apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left j => simp only [L,Fin.append_left]; exact continuous_const
    | right j => simp only [L,Fin.append_right]; exact continuous_apply _
  have hQ : Continuous Q.lift := continuous_coinduced_rng
  apply (hQ.comp hL).congr
  intro a
  change (∑ i, P.q (L a i) • Fin.append t
    (fun j => u.val.app (op P.W) (P.row j)) i) =
      (u.val.app (op P.W)).hom (∑ i, P.q (a i) • P.row i)
  rw [Fin.sum_univ_add,map_sum]
  simp only [L,Fin.append_left,Fin.append_right,qZero,zero_smul,Finset.sum_const_zero,
    zero_add,map_smul]

lemma morphismOfMatching (hm : matchingType) : morphismType := by
  intro X hX A F G hf hg u U
  let := canonical A F U
  have each (x : U) : ∃ Q : On A G U, x.val ∈ Q.val.W ∧
      @Continuous _ _ (canonical A F U) (test A G U Q) (u.val.app (op U)) := by
    obtain ⟨V,hv,k,t,ht⟩ := hg.1 x.val
    obtain ⟨P,hp⟩ := patchAt A F hf (U ⊓ V) ⟨x.val,x.property,hv⟩
    have j : P.val.W ≤ U := P.property.trans inf_le_left
    have l : P.val.W ≤ V := P.property.trans inf_le_right
    let Q := targetPatch P.val u _ (Operations.smaller ht l)
    refine ⟨⟨Q,j⟩,hp,continuous_induced_rng.mpr ?_⟩
    let := P.val.space
    let := Q.space
    have c := (onTarget P.val u _ (Operations.smaller ht l)).comp (continuousPatch P.val j)
    exact c.congr fun s => Operations.nat u j s
  choose Q hx hq using each
  obtain ⟨S,c,e⟩ := isOpen_iUnion_countable (fun x => ((Q x).val.W : Set X))
    (fun x => (Q x).val.W.isOpen)
  have cov : Covers A G U (Q '' S) := by
    intro x h
    have m : x ∈ ⋃ i ∈ S, ((Q i).val.W : Set X) := by
      rw [e]
      exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp m
    exact ⟨_,⟨i,hi,rfl⟩,hi'⟩
  rw [(hm A G hg U).2 _ (c.image Q) cov]
  apply continuous_iInf_rng.mpr
  rintro ⟨_,x,_,rfl⟩
  exact hq x

variable {U : Opens X}

def Comparisons (A : ComplexSpace X) (F : Modules A.ring) : Prop :=
  ∀ (P Q : Patch A F) (x : X), x ∈ P.W → x ∈ Q.W →
    ∃ (R : Patch A F) (i : R.W ≤ P.W) (j : R.W ≤ Q.W), x ∈ R.W ∧
      @Continuous _ _ P.space R.space (restrict F i) ∧
      @Continuous _ _ Q.space R.space (restrict F j)

abbrev Pieces (S : Set (On A F U)) := (i : S) → Sections F i.val.val.W

def pieces (S : Set (On A F U)) : Sections F U →+ Pieces S where
  toFun s i := restrict F i.val.property s
  map_zero' := funext fun _ => Operations.rz _ _
  map_add' s t := funext fun i => map_add (F.val.restrictₛₗ (homOfLE i.val.property).op) s t

lemma coverLe {S : Set (On A F U)} (h : Covers A F U S) :
    U ≤ ⨆ i : S, i.val.val.W := by
  intro x hx
  obtain ⟨P,m,b⟩ := h x hx
  exact Opens.mem_iSup.mpr ⟨⟨P,m⟩,b⟩

lemma piecesInj {S : Set (On A F U)} (h : Covers A F U S) : Function.Injective (pieces S) :=
  fun s t e => TopCat.Sheaf.eq_of_locally_eq' (underlying F) (fun i : S => i.val.val.W)
    U (fun i => homOfLE i.val.property) (coverLe h) s t (fun i => congrFun e i)

lemma rangeClosed (hc : chartType) (hF : coherent F) (cmp : Comparisons A F)
    (S : Set (On A F U)) (h : Covers A F U S) :
    letI : ∀ i : S, TopologicalSpace (Sections F i.val.val.W) := fun i => i.val.val.space
    IsClosed (Set.range (pieces S)) := by
  let : ∀ i : S, TopologicalSpace (Sections F i.val.val.W) := fun i => i.val.val.space
  rw [← closure_subset_iff_isClosed]
  intro s hs
  have compat : IsCompatible (underlying F).obj (fun i : S => i.val.val.W) s := by
    intro i j
    apply section_ext (underlying F)
    intro x hx
    obtain ⟨R,l,k,m,c,d⟩ := cmp i.val.val j.val.val x hx.1 hx.2
    let := R.space
    have : T2Space (Sections F R.W) := ((hc A F hF).2 R).2.choose_spec.2.2.1
    have e : restrict F l (s i) = restrict F k (s j) := by
      apply closure_minimal (s := Set.range (pieces S))
        _ (isClosed_eq (c.comp (continuous_apply i)) (d.comp (continuous_apply j))) hs
      rintro _ ⟨t,rfl⟩
      change restrict F l (restrict F i.val.property t) = restrict F k (restrict F j.val.property t)
      rw [Operations.rr,Operations.rr]
    simp only [germ_res_apply]
    exact (germ_res_apply (underlying F).obj (homOfLE l) x m (s i)).symm.trans
      ((congrArg (germ (underlying F).obj R.W x m) e).trans
        (germ_res_apply (underlying F).obj (homOfLE k) x m (s j)))
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' (underlying F)
    (fun i : S => i.val.val.W) U (fun i => homOfLE i.val.property) (coverLe h) s compat
  exact ⟨t,funext ht⟩

@[instance_reducible] def matched (S : Set (On A F U)) := ⨅ i : S, test A F U i.val

lemma frechetMatched (hc : chartType) (hF : coherent F) (cmp : Comparisons A F)
    (S : Set (On A F U)) (cnt : S.Countable) (h : Covers A F U S) :
    Frechet A F U (matched S) := by
  let := cnt.to_subtype
  let V (i : S) := i.val.val.W
  let E (i : S) := Sections F (V i)
  let : ∀ i : S, TopologicalSpace (E i) := fun i => i.val.val.space
  let : ∀ i : S, Module ℂ (E i) := fun i => Module.compHom _ (A.scalar (V i))
  let : ∀ i : S, Module ℝ (E i) := fun i => Module.compHom _ Complex.ofRealHom
  have localF (i : S) := ((hc A F hF).2 i.val.val).2
  let : ∀ i : S, IsTopologicalAddGroup (E i) := fun i => (localF i).choose
  have sm : ∀ i : S, ContinuousSMul ℂ (E i) := fun i => (localF i).choose_spec.1
  have lc : ∀ i : S, LocallyConvexSpace ℝ (E i) := fun i => (localF i).choose_spec.2.1
  have sep : ∀ i : S, T2Space (E i) := fun i => (localF i).choose_spec.2.2.1
  have fc : ∀ i : S, FirstCountableTopology (E i) := fun i => (localF i).choose_spec.2.2.2.1
  let : ∀ i : S, UniformSpace (E i) := fun i => IsTopologicalAddGroup.rightUniformSpace _
  have ug : ∀ i : S, IsUniformAddGroup (E i) := fun i => isUniformAddGroup_of_addCommGroup
  have cp : ∀ i : S, CompleteSpace (E i) := fun i => (localF i).choose_spec.2.2.2.2
  let := matched S
  let := Module.compHom (Sections F U) (A.scalar U)
  let := Module.compHom (Sections F U) Complex.ofRealHom
  have ind : IsInducing (pieces S) := by
    constructor
    change matched S = induced (pieces S)
      (⨅ i : S, induced (fun z : Pieces S => z i) i.val.val.space)
    rw [induced_iInf]
    simp only [induced_compose]
    rfl
  have emb : IsEmbedding (pieces S) := ⟨ind,piecesInj h⟩
  have add := ind.isTopologicalAddGroup (pieces S)
  have lin (c : ℂ) (s : Sections F U) : pieces S (c • s) = c • pieces S s := by
    funext i
    change restrict F i.val.property (A.scalar U c • s) =
      A.scalar (V i) c • restrict F i.val.property s
    unfold restrict
    rw [F.val.map_smul,A.natural]
    rfl
  refine ⟨add,ind.continuousSMul (continuous_id (X := ℂ)) (lin _ _),?_,
    emb.t2Space,ind.firstCountableTopology,?_⟩
  · let L : Sections F U →ₗ[ℝ] Pieces S :=
      { pieces S with map_smul' := fun c s => lin (Complex.ofRealHom c) s }
    exact IsInducing.locallyConvexSpace (f := L) ind
  · let := IsTopologicalAddGroup.rightUniformSpace (Sections F U)
    have ug' : IsUniformAddGroup (Sections F U) := isUniformAddGroup_of_addCommGroup
    exact (AddMonoidHom.isUniformInducing_of_isInducing ind).completeSpace
      (rangeClosed hc hF cmp S h).isComplete

lemma fspace {t : TopologicalSpace (Sections F U)} (h : Frechet A F U t) :
    let := t
    let := Module.compHom (Sections F U) (A.scalar U)
    ExpandedFA.P1.FSpace ℂ (Sections F U) := by
  let := t
  obtain ⟨a,s,_,sep,fc,c⟩ := h
  refine ⟨a,s,?_,c⟩
  let := IsTopologicalAddGroup.rightUniformSpace (Sections F U)
  have ug : IsUniformAddGroup (Sections F U) := isUniformAddGroup_of_addCommGroup
  have cg := IsUniformAddGroup.uniformity_countably_generated (α := Sections F U)
  exact UniformSpace.metrizableSpace

lemma sameFrechet {s t : TopologicalSpace (Sections F U)}
    (hs : Frechet A F U s) (ht : Frechet A F U t) (le : s ≤ t) : t ≤ s := by
  let := Module.compHom (Sections F U) (A.scalar U)
  have opn : @IsOpenMap _ _ s t (id : Sections F U → Sections F U) :=
    @ExpandedFA.P1.FspaceOpenMapping.open_mapping ℂ _ _ _ _ _ s _ _ t (fspace hs) (fspace ht)
      LinearMap.id (continuous_id_iff_le.mpr le) Function.surjective_id
  intro B h
  simpa only [Set.image_id] using opn B h

lemma matchingOfCharts (hc : chartType)
    (cmp : ∀ {X : TopCat.{0}} (A : ComplexSpace X) (F : Modules A.ring),
      coherent F → Comparisons A F) : matchingType := by
  intro X _ A F hF U
  have eq (S : Set (On A F U)) (c : S.Countable) (h : Covers A F U S) :
      canonical A F U = matched S := by
    refine le_antisymm (le_iInf fun P => iInf_le _ P.val) (le_iInf fun P => ?_)
    have cov : Covers A F U (insert P S) := by
      intro x hx
      obtain ⟨Q,m,w⟩ := h x hx
      exact ⟨Q,Set.mem_insert_of_mem _ m,w⟩
    have l : matched (insert P S) ≤ matched S :=
      le_iInf fun Q => iInf_le _ (⟨Q.val,Set.mem_insert_of_mem _ Q.property⟩ : ↥(insert P S))
    have r := sameFrechet (frechetMatched hc hF (cmp A F hF) _ (c.insert P) cov)
      (frechetMatched hc hF (cmp A F hF) _ c h) l
    exact r.trans (iInf_le _ (⟨P,Set.mem_insert _ _⟩ : ↥(insert P S)))
  obtain ⟨S,c,h⟩ := cover_conditional A F hF U
  exact ⟨(eq S c h).symm ▸ frechetMatched hc hF (cmp A F hF) S c h,eq⟩

lemma coeffPull {m : ℕ} {D : Opens (Cn n)} {B : Opens (Cn m)}
    (f : Cn n → Cn m) (df : DifferentiableOn ℂ f D) (mf : Set.MapsTo f D B) :
    ∃ L : C(Coeff B, Coeff D), ∀ a : Coeff B, ∀ (g : Cn m → ℂ),
      (∀ y : B, g y.val = a.val y) → ∀ z : D, (g ∘ f) z.val = (L a).val z := by
  let u : C(↥D,↥B) := ⟨fun z => ⟨f z.val,mf z.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp df.continuousOn).subtype_mk _⟩
  have ok (a : Coeff B) : ∃ g : Cn n → ℂ, HolomorphicOn g D ∧
      ∀ z : D, g z.val = (a.val.comp u) z := by
    obtain ⟨g,hg,eg⟩ := a.property
    exact ⟨g ∘ f,(holomorphicIff D.isOpen).mpr ((powerDifferentiable hg).comp df mf),
      fun z => eg (u z)⟩
  exact ⟨⟨fun a => ⟨a.val.comp u,ok a⟩,
    ((ContinuousMap.continuous_precomp u).comp continuous_subtype_val).subtype_mk _⟩,
    fun _ _ eg z => eg (u z)⟩

lemma restrictionFormula (Q : Patch A F) {W : Opens X} (h : W ≤ Q.W)
    {D : Opens (Cn n)} (q : Coeff D → Scalars A.ring W) (L : C(Coeff Q.D,Coeff D))
    (eq : ∀ a, q (L a) = A.ring.obj.map (homOfLE h).op (Q.q a))
    (a : Fin Q.rank → Coeff Q.D) :
    restrict F h (Q.lift a) = ∑ i, q (L (a i)) • restrict F h (Q.row i) := by
  change F.val.restrictₛₗ (homOfLE h).op (∑ i, Q.q (a i) • Q.row i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq]
  exact F.val.map_smul _ _ _

lemma joinComparison (P Q : Patch A F) (W : Opens X) (i : W ≤ P.W) (j : W ≤ Q.W)
    (D : Opens (Cn P.dim)) (disk : ∃ a r, (D : Set (Cn P.dim)) = polydisc a r)
    (d : D ≤ P.D) (cut : ∀ z : P.e.domain, z.val ∈ W ↔ P.e.coord z ∈ D)
    (q : Coeff D → Scalars A.ring W)
    (germs : ∀ (a : Coeff D) (g : Cn P.dim → ℂ) (hg : HolomorphicOn g D),
      (∀ z : D, g z.val = a.val z) → ∀ y : W,
      germ A.ring.obj W y.val y.property (q a) =
      P.e.proj ⟨y.val,P.sub (i y.property)⟩
        (ambientGerm g D.isOpen hg _ ((cut ⟨y.val,P.sub (i y.property)⟩).mp y.property)))
    (L : C(Coeff P.D,Coeff D)) (M : C(Coeff Q.D,Coeff D))
    (l : ∀ a, q (L a) = A.ring.obj.map (homOfLE i).op (P.q a))
    (m : ∀ a, q (M a) = A.ring.obj.map (homOfLE j).op (Q.q a)) (x : W) :
    ∃ (R : Patch A F) (u : R.W ≤ P.W) (v : R.W ≤ Q.W), x.val ∈ R.W ∧
      @Continuous _ _ P.space R.space (restrict F u) ∧
      @Continuous _ _ Q.space R.space (restrict F v) := by
  let s := fun k => restrict F i (P.row k)
  let t := fun k => restrict F j (Q.row k)
  have gen : generates F (Fin.append s t) := by
    intro V h z y hy
    obtain ⟨B,k,b,a,ha⟩ := Operations.smaller P.gen i V h z y hy
    refine ⟨B,k,b,Fin.append a 0,?_⟩
    rw [Operations.joinMap,map_zero,add_zero]
    exact ha
  let R : Patch A F := ⟨P.dim,P.e,D,disk,d.trans P.inside,W,i.trans P.sub,cut,q,germs,
    _,_,gen⟩
  refine ⟨R,i,j,x.property,?_⟩
  let := R.space
  have c : Continuous R.lift := continuous_coinduced_rng
  have z : q (zeroCoeff D) = 0 := qZero R
  have eq (a : Fin P.rank → Coeff D) (b : Fin Q.rank → Coeff D) :
      R.lift (Fin.append a b) = (∑ k, q (a k) • s k) + ∑ k, q (b k) • t k := by
    change (∑ k, q (Fin.append a b k) • Fin.append s t k) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  constructor
  · apply continuous_coinduced_dom.mpr
    let B := fun a : Fin P.rank → Coeff P.D =>
      Fin.append (fun k => L (a k)) (fun _ : Fin Q.rank => zeroCoeff D)
    have cb : Continuous B := by
      apply continuous_pi
      intro k
      cases k using Fin.addCases with
      | left k => simp only [B,Fin.append_left]; exact L.continuous.comp (continuous_apply k)
      | right k => simp only [B,Fin.append_right]; exact continuous_const
    apply (c.comp cb).congr
    intro a
    simp only [Function.comp_apply,B,eq,z,zero_smul,Finset.sum_const_zero,add_zero]
    exact (restrictionFormula P i q L l a).symm
  · apply continuous_coinduced_dom.mpr
    let B := fun a : Fin Q.rank → Coeff Q.D =>
      Fin.append (fun _ : Fin P.rank => zeroCoeff D) (fun k => M (a k))
    have cb : Continuous B := by
      apply continuous_pi
      intro k
      cases k using Fin.addCases with
      | left k => simp only [B,Fin.append_left]; exact continuous_const
      | right k => simp only [B,Fin.append_right]; exact M.continuous.comp (continuous_apply k)
    apply (c.comp cb).congr
    intro a
    simp only [Function.comp_apply,B,eq,z,zero_smul,Finset.sum_const_zero,zero_add]
    exact (restrictionFormula Q j q M m a).symm

lemma comparisonsOfCoordinates (hc : ChartQuotient.coordinateType) : Comparisons A F := by
  intro P Q x hx hy
  let y : P.e.domain := ⟨x,P.sub hx⟩
  obtain ⟨V,f,v,_,hf,_,rep⟩ := hc A P.e Q.e y (Q.sub hy)
  have df := (holomorphicMapIff hf.1).mp hf
  have m : f (P.e.coord y) ∈ Q.D := by
    obtain ⟨k,e,_⟩ := rep y v
    rw [e]
    exact (Q.cut _).mp hy
  have nb := inter_mem (P.D.isOpen.mem_nhds ((P.cut y).mp hx))
    (inter_mem (hf.1.mem_nhds v)
      ((df.continuousOn.continuousAt (hf.1.mem_nhds v)) (Q.D.isOpen.mem_nhds m)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp nb
  let R : Polyradius P.dim := ⟨fun _ => r,fun _ => hr⟩
  let D : Opens (Cn P.dim) := ⟨polydisc (P.e.coord y) R,SpaceCharts.discOpen _ _⟩
  have hd : (D : Set _) ⊆ (P.D : Set _) ∩ (V ∩ f ⁻¹' (Q.D : Set _)) := by
    intro z hz
    apply hb
    rw [Metric.mem_ball,dist_eq_norm]
    exact (pi_norm_lt_iff hr).mpr hz
  have d : D ≤ P.D := fun _ h => (hd h).1
  have fd := df.mono (show (D : Set _) ⊆ V from fun _ h => (hd h).2.1)
  let W : Opens X := ⟨Subtype.val '' (P.e.coord ⁻¹' (D : Set _)),
    P.e.domain.isOpen.isOpenMap_subtype_val _ (D.isOpen.preimage P.e.embedding.continuous)⟩
  have cut (z : P.e.domain) : z.val ∈ W ↔ P.e.coord z ∈ D :=
    Subtype.val_injective.mem_set_image
  have i : W ≤ P.W := by
    rintro _ ⟨z,hz,rfl⟩
    exact (P.cut z).mpr (d hz)
  have j : W ≤ Q.W := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨k,e,_⟩ := rep z (hd hz).2.1
    apply (Q.cut ⟨z.val,k⟩).mpr
    rw [← e]
    exact (hd hz).2.2
  have wx : x ∈ W := (cut y).mpr (by intro k; simpa [R] using hr)
  obtain ⟨q,eq⟩ := patchScalar (A := A) P.e D W (i.trans P.sub) cut
  obtain ⟨L,l⟩ := coeffPull (D := D) (B := P.D) id differentiableOn_id (fun _ h => d h)
  obtain ⟨M,b⟩ := coeffPull (D := D) (B := Q.D) f fd (fun _ h => (hd h).2.2)
  refine joinComparison P Q W i j D ⟨_,R,rfl⟩ d cut q eq L M ?_ ?_ ⟨x,wx⟩
  · intro a
    obtain ⟨g,hg,eg⟩ := a.property
    have hl : HolomorphicOn g D := (holomorphicIff D.isOpen).mpr
      ((powerDifferentiable hg).mono d)
    apply section_ext A.ring
    intro z hz
    rw [eq _ g hl (l a g eg) ⟨z,hz⟩,germ_res_apply,P.germs a g hg eg ⟨z,i hz⟩]
    rfl
  · intro a
    obtain ⟨g,hg,eg⟩ := a.property
    have hl : HolomorphicOn (g ∘ f) D := (holomorphicIff D.isOpen).mpr
      ((powerDifferentiable hg).comp fd (fun _ h => (hd h).2.2))
    apply section_ext A.ring
    intro z hz
    let u : P.e.domain := ⟨z,P.sub (i hz)⟩
    let w : Q.e.domain := ⟨z,Q.sub (j hz)⟩
    obtain ⟨_,_,pull⟩ := rep u (hd ((cut u).mp hz)).2.1
    obtain ⟨a',ha',e⟩ := pull g
      (ambientGerm g Q.D.isOpen hg _ ((Q.cut w).mp (j hz))) rfl
    rw [eq _ _ hl (b a g eg) ⟨z,hz⟩,germ_res_apply,Q.germs a g hg eg ⟨z,j hz⟩]
    exact (congrArg (P.e.proj u) (Subtype.ext ha'.symm)).trans e

lemma matchingFromLocal (coords : ChartQuotient.coordinateType) (hc : chartType) :
    matchingType :=
  matchingOfCharts hc fun _ _ _ => comparisonsOfCoordinates coords

set_option maxHeartbeats 1200000
open ChartQuotient Operations

namespace LocalModel
abbrev Base (D : Opens (Cn n)) := TopCat.of D
abbrev inc (D : Opens (Cn n)) : Base D → Cn n := Subtype.val
lemma emb (D : Opens (Cn n)) : IsOpenEmbedding (inc D) :=
  D.isOpen.isOpenEmbedding_subtypeVal

structure Model (D : Opens (Cn n)) where
  P : TopCat.LocalPredicate (fun _ : Base D => ℂ)
  O : FunctionRingSheaf P
  chart : ∀ (U : Opens (Base D)) (f : U → ℂ), P.pred (U := U) f ↔
    ∃ g : Cn n → ℂ, HolomorphicOn g (inc D '' (U : Set (Base D))) ∧
      ∀ x : U, g (inc D x.val) = f x
  E : ∀ x : Base D, analyticStalk O.ring x ≃+* germRing x.val
  germEq : ∀ (x : Base D) (U : Opens (Base D)) (hx : x ∈ U)
    (s : Scalars O.ring U) (g : Cn n → ℂ),
    (∀ y : U, O.eval U s y = g y.val.val) →
      (E x (germ O.ring.obj U x hx s)).val = (g : Germ (𝓝 x.val) ℂ)

variable {D : Opens (Cn n)} (B : Model D)
def Model.ambient : Ambient (Base D) n := ⟨inc D,emb D,B.P,B.O,B.chart⟩

def diskOpen (V : Opens (Cn n)) : Opens (Base D) :=
  ⟨inc D ⁻¹' (V : Set _),V.isOpen.preimage (emb D).continuous⟩

lemma imageDisk {V : Opens (Cn n)} (h : V ≤ D) :
    inc D '' (diskOpen (D := D) V : Set (Base D)) = (V : Set _) :=
  Set.image_preimage_eq_of_subset fun z hz => ⟨⟨z,h hz⟩,rfl⟩

lemma rep (U : Opens (Base D)) (s : Scalars B.O.ring U) :
    ∃ g : Cn n → ℂ, HolomorphicOn g (inc D '' (U : Set (Base D))) ∧
      ∀ x : U, g x.val.val = B.O.eval U s x :=
  (B.chart U _).mp ((B.O.image U _).mp ⟨s,rfl⟩)

lemma viewEq (U : Opens (Base D)) (s : Scalars B.O.ring U) :
    ⇑(view B.ambient U s) = B.O.eval U s := by
  obtain ⟨g,hg,eg⟩ := rep B U s
  have c : Continuous (B.O.eval U s) :=
    ((powerDifferentiable hg).continuousOn.comp_continuous
      ((emb D).continuous.comp (continuous_subtype_val (p := fun x => x ∈ U)))
      (fun y => Set.mem_image_of_mem _ y.property)).congr eg
  unfold view Model.ambient
  dsimp only
  rw [dite_eq_left c]
  rfl

variable {V : Opens (Cn n)} (h : V ≤ D)

def up (h : V ≤ D) : C(↥V, ↥(diskOpen (D := D) V)) :=
  ⟨fun x => ⟨⟨x.val,h x.property⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def down (D V : Opens (Cn n)) : C(↥(diskOpen (D := D) V), ↥V) :=
  ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def decode (h : V ≤ D) (s : Scalars B.O.ring (diskOpen V)) : Coeff V :=
  ⟨(view B.ambient _ s).comp (up h),by
    obtain ⟨g,hg,eg⟩ := rep B _ s
    rw [imageDisk h] at hg
    refine ⟨g,hg,fun x => ?_⟩
    rw [ContinuousMap.comp_apply,viewEq]
    exact eg (up h x)⟩

lemma encodeExists (h : V ≤ D) (a : Coeff V) :
    ∃ s : Scalars B.O.ring (diskOpen V), decode B h s = a := by
  obtain ⟨g,hg,eg⟩ := a.property
  have ok := (B.chart (diskOpen V) (fun z => a.val (down D V z))).mpr
    ⟨g,by rw [imageDisk h]; exact hg,fun z => eg (down D V z)⟩
  obtain ⟨s,hs⟩ := (B.O.image _ _).mpr ok
  refine ⟨s,Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
  change view B.ambient _ s (up h x) = _
  rw [viewEq,hs]
  rfl

lemma comparison (h : V ≤ D) {Y : Type} (t : (Fin p → Coeff V) → Y) :
    coinduced (fun a => t (fun i => decode B h (a i))) (coefficients B.ambient (diskOpen V) p) =
      coinduced t inferInstance := by
  let U := diskOpen (D := D) V
  let : TopologicalSpace (Fin p → Scalars B.O.ring U) := coefficients B.ambient U p
  let L := fun a : Fin p → Scalars B.O.ring U => fun i => decode B h (a i)
  have c : Continuous L := by
    have c0 : Continuous (fun (a : Fin p → Scalars B.O.ring U) i => view B.ambient U (a i)) :=
      continuous_induced_dom
    exact continuous_pi fun i =>
      ((ContinuousMap.continuous_precomp (up h)).comp
        ((continuous_apply i).comp c0)).subtype_mk _
  choose r hr using encodeExists B h
  let M := fun a : Fin p → Coeff V => fun i => r (a i)
  have d : Continuous M := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    apply ((ContinuousMap.continuous_precomp (down D V)).comp
      (continuous_subtype_val.comp (continuous_apply i))).congr
    intro a
    ext x
    exact congrArg (fun b : Coeff V => b.val (down D V x)) (hr (a i)).symm
  apply le_antisymm
  · let : TopologicalSpace Y := coinduced t inferInstance
    have ct : Continuous t := continuous_coinduced_rng
    have cl := ct.comp c
    exact cl.coinduced_le
  · let : TopologicalSpace Y := coinduced (t ∘ L) inferInstance
    apply continuous_iff_coinduced_le.mp
    have e : (t ∘ L) ∘ M = t := funext fun a => congrArg t (funext fun i => hr (a i))
    exact (continuous_coinduced_rng (f := t ∘ L) |>.comp d).congr (congrFun e)

variable (e : AnalyticChart A.toLocalComplexSheaf n)
abbrev Y := TopCat.of e.domain
abbrev Z := Base e.ambient
def f : Y e ⟶ Z e := TopCat.ofHom
  ⟨fun x => ⟨e.coord x,e.inside x⟩,e.embedding.continuous.subtype_mk _⟩
lemma closed : IsClosedEmbedding (f e) := by
  have he : IsEmbedding (f e) := ((emb e.ambient).isEmbedding.of_comp_iff).mp e.embedding
  refine ⟨he,?_⟩
  have eq : Set.range (f e) = ⋂ i, {z : Z e | e.eqn i z.val = 0} := by
    ext z
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨x,rfl⟩ i
      have m : e.coord x ∈ Set.range e.coord := Set.mem_range_self _
      rw [e.image] at m
      exact m.2 i
    · intro h
      have m : z.val ∈ Set.range e.coord := by rw [e.image]; exact ⟨z.property,h⟩
      obtain ⟨x,k⟩ := m
      exact ⟨x,Subtype.ext k⟩
  rw [eq]
  exact isClosed_iInter fun i => isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp (powerDifferentiable (e.holo i)).continuousOn)
    continuous_const

def pre (U : Opens (Z e)) : Opens X :=
  ⟨Subtype.val '' ((f e) ⁻¹' (U : Set _)),e.domain.isOpen.isOpenMap_subtype_val _
    (U.isOpen.preimage (f e).hom.continuous)⟩
lemma mem (U : Opens (Z e)) (x : Y e) : x.val ∈ pre e U ↔ f e x ∈ U :=
  Subtype.val_injective.mem_set_image
lemma sub (U : Opens (Z e)) : pre e U ≤ e.domain := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property
lemma preMono {U V : Opens (Z e)} (i : V ≤ U) : pre e V ≤ pre e U :=
  Set.image_mono (Set.preimage_mono i)

variable (C : Model e.ambient)

lemma existsPull (U : Opens (Z e)) (s : Scalars C.O.ring U) :
    ∃ t : Scalars A.ring (pre e U), ∀ (x : Y e) (h : f e x ∈ U),
      germ A.ring.obj _ x.val ((mem e U x).mpr h) t =
        e.proj x (C.E (f e x) (germ C.O.ring.obj U (f e x) h s)) := by
  let D : Opens (Cn n) := ⟨_, (emb e.ambient).isOpenMap _ U.isOpen⟩
  have cut (x : Y e) : x.val ∈ pre e U ↔ e.coord x ∈ D :=
    (mem e U x).trans (Subtype.val_injective.mem_set_image (a := f e x)).symm
  obtain ⟨g,hg,eg⟩ := rep C U s
  obtain ⟨t,ht⟩ := scalarLift (A := A) e D _ (sub e U) cut g hg
  refine ⟨t,fun x h => (ht ⟨x.val,(mem e U x).mpr h⟩).trans ?_⟩
  apply congrArg (e.proj x)
  exact Subtype.ext (C.germEq _ U h s g (fun y => (eg y).symm)).symm

def raw (U : Opens (Z e)) (s : Scalars C.O.ring U) := (existsPull e C U s).choose

lemma formula (U : Opens (Z e)) (s : Scalars C.O.ring U) (x : Y e) (h : f e x ∈ U) :
    germ A.ring.obj (pre e U) x.val ((mem e U x).mpr h) (raw e C U s) =
        e.proj x (C.E (f e x) (germ C.O.ring.obj U (f e x) h s)) :=
  (existsPull e C U s).choose_spec x h

lemma extPre {U : Opens (Z e)} {s t : Scalars A.ring (pre e U)}
    (h : ∀ (x : Y e) (m : f e x ∈ U),
      germ A.ring.obj (pre e U) x.val ((mem e U x).mpr m) s =
      germ A.ring.obj (pre e U) x.val ((mem e U x).mpr m) t) : s = t := by
  apply section_ext A.ring
  rintro _ ⟨x,m,rfl⟩
  exact h x m

def project (U : Opens (Z e)) : Scalars C.O.ring U →+* Scalars A.ring (pre e U) where
  toFun := raw e C U
  map_zero' := extPre e fun x m => by simp only [fun a => formula e C U a x m,map_zero]; exact map_zero (e.proj x)
  map_one' := extPre e fun x m => by simp only [fun a => formula e C U a x m,map_one]; exact map_one (e.proj x)
  map_add' a b := extPre e fun x m => by simp only [fun a => formula e C U a x m,map_add]; exact map_add (e.proj x) _ _
  map_mul' a b := extPre e fun x m => by simp only [fun a => formula e C U a x m,map_mul]; exact map_mul (e.proj x) _ _

lemma natural {U V : Opens (Z e)} (i : V ≤ U) (s : Scalars C.O.ring U) :
    project e C V (rs C.O.ring i s) = rs A.ring (preMono e i) (project e C U s) := by
  apply extPre e
  intro x m
  change germ A.ring.obj _ _ _ (raw e C V _) =
    germ A.ring.obj _ _ _ (A.ring.obj.map _ (raw e C U _))
  rw [formula e C V _ x m,germ_res_apply A.ring.obj,formula e C U _ x (i m)]
  unfold rs
  rw [germ_res_apply]

def equation (i : Fin e.count) (z : Z e) : germRing z.val :=
  ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) z.val z.property

lemma equations : ∃ b : Fin e.count → Scalars C.O.ring ⊤,
    ∀ i (z : Z e), C.E z (germ C.O.ring.obj ⊤ z trivial (b i)) = equation e i z := by
  have eq : inc e.ambient '' (↑(⊤ : Opens (Z e)) : Set (Z e)) = (e.ambient : Set _) := by
    ext z
    exact ⟨by rintro ⟨x,_,rfl⟩; exact x.property,fun h => ⟨⟨z,h⟩,trivial,rfl⟩⟩
  have h (i) := (C.O.image ⊤ (fun z => e.eqn i z.val.val)).mpr
    ((C.chart _ _).mpr ⟨e.eqn i,by rw [eq]; exact e.holo i,fun _ => rfl⟩)
  choose b hb using h
  exact ⟨b,fun i z => Subtype.ext (C.germEq _ _ _ _ (e.eqn i) (congrFun (hb i)))⟩

lemma spanAt (U : Opens (Z e)) (s : Scalars C.O.ring U) (hs : project e C U s = 0)
    (z : Z e) (hz : z ∈ U) :
    ∃ c : Fin e.count → germRing z.val,
      ∑ i, c i * equation e i z = C.E z (germ C.O.ring.obj U z hz s) := by
  apply (Submodule.mem_span_range_iff_exists_fun (↥(germRing z.val))
    (v := fun i => equation e i z)).mp
  by_cases h : z ∈ Set.range (f e)
  · obtain ⟨x,rfl⟩ := h
    apply (e.kernel x _).mp
    rw [← formula e C U s x hz]
    change raw e C U s = 0 at hs
    rw [hs,map_zero]
  · have hn : ¬∀ i, e.eqn i z.val = 0 := by
      intro ha
      have r : z.val ∈ Set.range e.coord := by rw [e.image]; exact ⟨z.property,ha⟩
      obtain ⟨x,hx⟩ := r
      exact h ⟨x,Subtype.ext hx⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    have hu : IsUnit (translateGerm z.val 0 (equation e i z)) :=
      (germUnit _).mpr (by rw [SpaceCharts.value_translate]; exact hi)
    have unit := hu.map (translateGerm 0 z.val)
    rw [SpaceCharts.translate_cancel] at unit
    have top : Ideal.span (Set.range fun i => equation e i z) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) unit
    exact show _ ∈ Ideal.span (Set.range fun i => equation e i z) from by rw [top]; trivial

lemma localKernel (b : Fin e.count → Scalars C.O.ring ⊤)
    (hb : ∀ i (z : Z e), C.E z (germ C.O.ring.obj ⊤ z trivial (b i)) = equation e i z)
    (U : Opens (Z e)) (s : Scalars C.O.ring U) (hs : project e C U s = 0)
    (z : Z e) (hz : z ∈ U) :
    ∃ V : Opens (Z e), ∃ i : V ≤ U, z ∈ V ∧ ∃ a,
      familyMap (reg C.O.ring) b (show V ≤ ⊤ from le_top) a = rs C.O.ring i s := by
  obtain ⟨c,hc⟩ := spanAt e C U s hs z hz
  let R := C.O.ring
  have each (j) : ∃ V : Opens (Z e), ∃ _i : V ≤ U, z ∈ V ∧ ∃ a : Scalars R V,
      ∀ h : z ∈ V, C.E z (germ R.obj V z h a) = c j := by
    obtain ⟨V,i,h,a,ha⟩ := exists_le_germ_eq R.obj ((C.E z).symm (c j)) hz
    exact ⟨V,i,h,a,fun _ => by rw [ha,RingEquiv.apply_symm_apply]⟩
  obtain ⟨V,i,h,a,ha⟩ := common hz (fun V => Scalars R V)
    (fun j V _ a => ∀ m : z ∈ V, C.E z (germ R.obj V z m a) = c j)
    (fun j V _ a ha W k => ⟨rs R k a,fun m => by unfold rs; rw [germ_res_apply]; exact ha _⟩) each
  have heq : germ R.obj V z h (familyMap (reg R) b le_top a) = germ R.obj U z hz s := by
    apply (C.E z).injective
    change C.E z (germ R.obj V z h (∑ j, a j * rs R le_top (b j))) = _
    simp only [map_sum,map_mul,rs,ha]
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro j _
    exact congrArg (c j * ·) ((congrArg (C.E z) (germ_res_apply R.obj (homOfLE (show V ≤ ⊤ from le_top)) z h (b j))).trans (hb j z))
  obtain ⟨W,m,k,l,hkl⟩ := germ_eq R.obj z h hz _ _ heq
  refine ⟨W,l.le,m,restrictTuple R k.le a,?_⟩
  exact (familyMap_restrict (reg R) b le_top k.le a).symm.trans hkl

lemma constant (U : Opens (Z e)) (s : Scalars C.O.ring U) (c : ℂ)
    (hc : ∀ x, C.O.eval U s x = c) :
    project e C U s = A.scalar (pre e U) c := by
  apply extPre e
  intro x m
  refine (formula e C U s x m).trans ?_
  rw [e.constants x c _ (C.germEq _ U m s (fun _ => c) hc),
    ← A.natural (homOfLE (sub e U)),germ_res_apply]

lemma decodeProj (P : Patch A F) (B : Model P.e.ambient)
    (s : Scalars B.O.ring (diskOpen P.D)) (h : pre P.e (diskOpen P.D) = P.W) :
    restrict (reg A.ring) h.ge (project P.e B _ s) = P.q (decode B P.inside s) := by
  obtain ⟨g,hg,eg⟩ := rep B _ s
  rw [imageDisk P.inside] at hg
  apply section_ext A.ring
  intro x hx
  let y : P.e.domain := ⟨x,P.sub hx⟩
  have m : f P.e y ∈ diskOpen P.D := (P.cut y).mp hx
  have ev (z : P.D) : g z.val = (decode B P.inside s).val z := by
    change _ = view B.ambient _ s (up P.inside z)
    rw [viewEq]
    exact eg (up P.inside z)
  refine (germ_res_apply A.ring.obj (homOfLE h.ge) x hx _).trans ?_
  refine (formula P.e B _ s y m).trans ?_
  rw [P.germs _ _ hg ev ⟨x,hx⟩]
  exact congrArg (P.e.proj y) (Subtype.ext (B.germEq _ _ _ _ g (fun z => (eg z).symm)))

def inclusion : Y e ⟶ X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
lemma openInc : IsOpenEmbedding (inclusion e) := e.domain.isOpen.isOpenEmbedding_subtypeVal

abbrev Q := directImage (f e) (BlockAB.resRing (openInc e) A.ring)
def projection : C.O.ring ⟶ Q e :=
  ⟨{ app := fun U => RingCat.ofHom (project e C U.unop)
     naturality := by
       intro U V i
       apply ConcreteCategory.hom_ext
       intro s
       exact natural e C i.unop.le s }⟩

lemma shrink {U : Opens (Z e)} (V : Opens X) (h : V ≤ pre e U) :
    ∃ T : Opens (Z e), T ≤ U ∧ pre e T = V := by
  obtain ⟨B,k,a⟩ := BlockAB.smallerOpen (openInc e) (ClosedPush.pre (f e) U) V h
  obtain ⟨T,l,rfl⟩ := ClosedPush.cut (closed e) B k
  exact ⟨T,l,a⟩

lemma locallyOnto : IsLocallySurjective (projection e C).hom := by
  apply (isLocallySurjective_iff _).mpr
  intro U s z hz
  by_cases h : z ∈ Set.range (f e)
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨a,ha⟩ := e.onto x (germ A.ring.obj _ x.val ((mem e U x).mpr hz) s)
    obtain ⟨V,i,hv,b,hb⟩ := exists_le_germ_eq C.O.ring.obj
      ((C.E (f e x)).symm a) hz
    have eq := formula e C V b x hv
    rw [hb,RingEquiv.apply_symm_apply,ha] at eq
    obtain ⟨W,hw,k,l,m⟩ := germ_eq A.ring.obj x.val _ _ _ _ eq
    obtain ⟨T,j,rfl⟩ := shrink e W k.le
    refine ⟨T,j.trans i,⟨rs C.O.ring j b,?_⟩,(mem e T x).mp hw⟩
    exact (natural e C j b).trans m
  · obtain ⟨V,i,hv,away⟩ := ClosedPush.away (closed e) h hz
    refine ⟨V,i,⟨0,?_⟩,hv⟩
    apply section_ext A.ring (pre e V)
    rintro _ ⟨x,hx,rfl⟩
    exact (away x hx).elim

open CategoryTheory.Limits
lemma idealData : ∃ (J : Modules C.O.ring) (i : J ⟶ reg C.O.ring),
    ringQuotient J i (projection e C) ∧ locallyFG J := by
  let R := C.O.ring
  let q := projection e C
  let G := ClosedPush.changeRing q (reg (Q e))
  let t : Sections G ⊤ := (1 : Scalars (Q e) ⊤)
  let u : reg R ⟶ G := BlockAB.fromSection t
  let S := ShortComplex.kernelSequence u
  have mono : Mono S.f := by dsimp [S]; infer_instance
  have ev (U : Opens (Z e)) (a : Scalars R U) :
      act S.g U a = project e C U a := by
    change project e C U a * (A.ring.obj.map (homOfLE (preMono e (show U ≤ ⊤ from le_top))).op 1) =
      project e C U a
    rw [map_one,mul_one]
  have ker (U : Opens (Z e)) (a : Scalars R U) :
      project e C U a = 0 ↔ ∃ b, act S.f U b = a := by
    rw [← ev]
    exact ⟨Operations.pre S (ShortComplex.kernelSequence_exact u) a,
      by rintro ⟨b,rfl⟩; exact vanish S b⟩
  refine ⟨S.X₁,S.f,⟨fun U => ⟨inj S.f U,?_⟩,locallyOnto e C,ker⟩,?_⟩
  · intro a b
    apply (ker U _).mp
    let v : Scalars R U := act S.f U a
    let w : Scalars R U := b
    change project e C U (v * w) = 0
    rw [map_mul,(ker U v).mpr ⟨a,rfl⟩,zero_mul]
  obtain ⟨b,hb⟩ := equations e C
  have zero (i) : project e C ⊤ (b i) = 0 := by
    apply extPre e
    intro x m
    refine (formula e C _ _ x m).trans ?_
    rw [hb,map_zero]
    exact (e.kernel x _).mpr (Ideal.subset_span (Set.mem_range_self i))
  choose a ha using fun i => (ker ⊤ _).mp (zero i)
  intro z
  refine ⟨⊤,trivial,e.count,a,?_⟩
  intro U _ s y hy
  obtain ⟨V,k,hv,c,hc⟩ := localKernel e C b hb U (act S.f U s)
    ((ker U _).mpr ⟨s,rfl⟩) y hy
  refine ⟨V,k,hv,c,inj S.f V ?_⟩
  rw [amap,nat,funext ha]
  exact hc

abbrev pushed (F : Modules A.ring) :=
  ClosedPush.changeRing (projection e C) (ClosedPush.same (f e) (BlockAB.resMod (openInc e) F))

lemma coherentPushed (hF : coherent F) : coherent (pushed e C F) := by
  obtain ⟨J,i,h,g⟩ := idealData e C
  exact ClosedPush.scalarCoherent i _ h g _
    (ClosedPush.topCoherent (closed e) _ (BlockAB.coherentRes (openInc e) hF))

lemma genPushed {U : Opens (Z e)} (s : Fin p → Sections F (pre e U)) (hs : generates F s) :
    generates (pushed e C F) s := by
  let G := ClosedPush.same (f e) (BlockAB.resMod (openInc e) F)
  have gen : generates G s := by
    intro V i t z hz
    by_cases h : z ∈ Set.range (f e)
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨W,k,hw,a,ha⟩ := hs _ (preMono e i) t x.val ((mem e V x).mpr hz)
      obtain ⟨T,l,rfl⟩ := shrink e W k
      exact ⟨T,l,(mem e T x).mp hw,a,ha⟩
    · obtain ⟨W,k,hw,away⟩ := ClosedPush.away (closed e) h hz
      refine ⟨W,k,hw,0,?_⟩
      apply section_ext (underlying F) (pre e W)
      rintro _ ⟨x,hx,rfl⟩
      exact (away x hx).elim
  intro V i t z hz
  obtain ⟨W,k,hw,a,ha⟩ := gen _ i t z hz
  obtain ⟨T,l,ht,b,hb⟩ := reduceLifts (projection e C) (locallyOnto e C) a z hw
  refine ⟨T,l.trans k,ht,b,?_⟩
  have eq : ClosedPush.red (projection e C) b = restrictTuple (Q e) l a := funext hb
  rw [ClosedPush.evalRed,eq,← familyMap_restrict G s (k.trans i) l,ha,rr]
  rfl

lemma modelExists (D : Opens (Cn n)) [Nonempty (Base D)] : Nonempty (Model D) := by
  let H := BlockGenerators.atlas (inc D) (emb D)
  obtain ⟨O⟩ := Manifold.holoRingExists H
  choose E hE using fun x : Base D => SpaceCharts.manifoldStalk O ((emb D).toOpenPartialHomeomorph (inc D))
    BlockGenerators.Single.self x trivial
  refine ⟨⟨_,O,BlockGenerators.atlasChart _ (emb D),E,?_⟩⟩
  intro x U hx s g h
  exact hE x U hx s g (Eventually.of_forall fun y hy => h ⟨y,hy⟩)

def TVS (E : Type) [AddCommGroup E] (T : TopologicalSpace E) (m : Module ℂ E) : Prop :=
  letI := T
  letI := m
  letI := Module.compHom E Complex.ofRealHom
  ∃ _hg : IsTopologicalAddGroup E, ContinuousSMul ℂ E ∧ LocallyConvexSpace ℝ E ∧
    T2Space E ∧ FirstCountableTopology E ∧
    @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)

lemma transportTVS {E : Type} [AddCommGroup E] {T T' : TopologicalSpace E} {m m' : Module ℂ E}
    (hT : T = T') (hm : m = m') (h : TVS E T m) : TVS E T' m' := by
  subst T' m'
  exact h

set_option maxHeartbeats 3000000 in
lemma transfer (liftH : liftType) (quotH : quotientType) (hF : coherent F)
    (V : Opens (Cn n)) (hV : V ≤ e.ambient)
    (disk : ∃ a r, (V : Set (Cn n)) = polydisc a r)
    (W : Opens X) (he : pre e (diskOpen V) = W)
    (s : Fin p → Sections F W) (gen : generates F s)
    (q : Coeff V → Scalars A.ring W)
    (compat : ∀ a : Scalars C.O.ring (diskOpen V),
      restrict (reg A.ring) he.ge (project e C _ a) = q (decode C hV a)) :
    let L := fun a : Fin p → Coeff V => ∑ i, q (a i) • s i
    Function.Surjective L ∧ SectionTopology.Frechet A F W (coinduced L inferInstance) := by
  subst W
  let U := diskOpen (D := e.ambient) V
  let G := pushed e C F
  let L := fun a : Fin p → Coeff V => ∑ i, q (a i) • s i
  have d : Disk C.ambient U := by
    obtain ⟨a,r,k⟩ := disk
    exact ⟨a,r,(imageDisk hV).trans k⟩
  have g := genPushed e C s gen
  have c := coherentPushed e C hF
  have eq (a : Fin p → Scalars C.O.ring U) :
      familyMap G s le_rfl a = L (fun i => decode C hV (a i)) := by
    change (∑ i, a i • restrict G (show U ≤ U from le_rfl) (s i)) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [rid]
    change project e C U (a i) • s i = _
    exact congrArg (fun t : Scalars A.ring (pre e U) => t • s i)
      ((rid (F := reg A.ring) _).symm.trans (compat (a i)))
  constructor
  · intro z
    obtain ⟨a,ha⟩ := liftH C.ambient G c U d s g z
    exact ⟨_,(eq a).symm.trans ha⟩
  obtain ⟨r,hr,h⟩ := (quotH C.ambient G c U d s g).2
  have top : topology C.ambient (U := U) G s = coinduced L inferInstance := by
    exact (congrArg (fun t : (Fin p → Scalars C.O.ring U) → Sections F (pre e U) =>
      coinduced t (coefficients C.ambient U p)) (funext eq)).trans (comparison C hV L)
  have modEq : Module.compHom (Sections G U) r =
      Module.compHom (Sections F (pre e U)) (A.scalar (pre e U)) := by
    apply Module.ext'
    intro z a
    let x : Sections F (pre e U) := a
    exact congrArg (fun t : Scalars A.ring (pre e U) => t • x) (constant e C U (r z) z (hr z))
  change TVS (Sections G U) (topology C.ambient (U := U) G s) (Module.compHom (Sections G U) r) at h
  exact transportTVS (E := Sections F (pre e U)) top modEq h

end LocalModel

theorem chart_conditional (liftH : ChartQuotient.liftType)
    (quotH : ChartQuotient.quotientType) : chartType := by
  intro X A F hF
  refine ⟨patchAt A F hF,?_⟩
  intro P
  have nonempty : Nonempty (LocalModel.Base P.e.ambient) := by
    obtain ⟨a,r,h⟩ := P.disk
    have m : a ∈ P.D := by
      change a ∈ (P.D : Set _)
      rw [h]
      intro i
      simpa using r.property i
    exact ⟨⟨a,P.inside m⟩⟩
  obtain ⟨B⟩ := LocalModel.modelExists P.e.ambient
  have eq : LocalModel.pre P.e (LocalModel.diskOpen P.D) = P.W := by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact (P.cut y).mpr h
    · intro hx
      exact ⟨⟨x,P.sub hx⟩,(P.cut ⟨x,P.sub hx⟩).mp hx,rfl⟩
  exact LocalModel.transfer P.e B liftH quotH hF P.D P.inside P.disk P.W eq
    P.row P.gen P.q (fun a => LocalModel.decodeProj P B a eq)

theorem matching_conditional (coords : ChartQuotient.coordinateType)
    (liftH : ChartQuotient.liftType) (quotH : ChartQuotient.quotientType) : matchingType :=
  matchingFromLocal coords (chart_conditional liftH quotH)

theorem morphism_conditional (coords : ChartQuotient.coordinateType)
    (liftH : ChartQuotient.liftType) (quotH : ChartQuotient.quotientType) : morphismType :=
  morphismOfMatching (matching_conditional coords liftH quotH)

end FourVolumes.AN05.SectionTopology

theorem _root_.«FourVolumes».«AN05».«SectionTopology».«chart» : _root_.«FourVolumes».«AN05».«SectionTopology».«chartType» :=
  @_root_.«FourVolumes».«AN05».«SectionTopology».«chart_conditional» (@_root_.«FourVolumes».«AN05».«ChartQuotient».«lift») (@_root_.«FourVolumes».«AN05».«ChartQuotient».«quotient»)
theorem _root_.«FourVolumes».«AN05».«SectionTopology».«cover» : _root_.«FourVolumes».«AN05».«SectionTopology».«coverType» :=
  @_root_.«FourVolumes».«AN05».«SectionTopology».«cover_conditional»
theorem _root_.«FourVolumes».«AN05».«SectionTopology».«evaluation» : _root_.«FourVolumes».«AN05».«SectionTopology».«evaluationType» :=
  @_root_.«FourVolumes».«AN05».«SectionTopology».«evaluation_conditional»
theorem _root_.«FourVolumes».«AN05».«SectionTopology».«matching» : _root_.«FourVolumes».«AN05».«SectionTopology».«matchingType» :=
  @_root_.«FourVolumes».«AN05».«SectionTopology».«matching_conditional» (@_root_.«FourVolumes».«AN05».«ChartQuotient».«coordinates») (@_root_.«FourVolumes».«AN05».«ChartQuotient».«lift») (@_root_.«FourVolumes».«AN05».«ChartQuotient».«quotient»)
theorem _root_.«FourVolumes».«AN05».«SectionTopology».«morphism» : _root_.«FourVolumes».«AN05».«SectionTopology».«morphismType» :=
  @_root_.«FourVolumes».«AN05».«SectionTopology».«morphism_conditional» (@_root_.«FourVolumes».«AN05».«ChartQuotient».«coordinates») (@_root_.«FourVolumes».«AN05».«ChartQuotient».«lift») (@_root_.«FourVolumes».«AN05».«ChartQuotient».«quotient»)
theorem _root_.«FourVolumes».«AN05».«SectionTopology».«restriction» : _root_.«FourVolumes».«AN05».«SectionTopology».«restrictionType» :=
  @_root_.«FourVolumes».«AN05».«SectionTopology».«restriction_conditional»
