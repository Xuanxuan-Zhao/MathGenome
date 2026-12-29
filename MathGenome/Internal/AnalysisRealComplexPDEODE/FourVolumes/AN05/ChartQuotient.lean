import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.Metrizable.ContinuousMap
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ChartQuotient
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockGenerators
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClosedPush
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_CLOSED_GERMS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.UniformSpace.CompactConvergence

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_POLYDISK_B
noncomputable section
open CategoryTheory TopologicalSpace Topology Filter Set
namespace FourVolumes.AN05.ChartQuotient
open Operations
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} {n m p q : ℕ} {U V : Opens X}

lemma smallDisk (A : Ambient X n) (x : X) (W : Opens X) (hx : x ∈ W) :
    ∃ U : Opens X, x ∈ U ∧ U ≤ W ∧ Disk A U := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (A.emb.isOpenMap _ W.isOpen) _ (mem_image_of_mem A.e hx)
  let D := Metric.ball (A.e x) r
  refine ⟨⟨A.e ⁻¹' D, Metric.isOpen_ball.preimage A.emb.continuous⟩, Metric.mem_ball_self hr,
    fun y hy => A.emb.injective.mem_set_image.mp (hs hy), A.e x, ⟨fun _ => r, fun _ => hr⟩, ?_⟩
  change A.e '' (A.e ⁻¹' D) = _
  rw [image_preimage_eq_of_subset (hs.trans (image_subset_range _ _))]
  ext z
  exact Metric.mem_ball.trans (by rw [dist_eq_norm]; exact pi_norm_lt_iff hr)

theorem localRows_conditional : localType := by
  intro X n A F hf x W hx
  obtain ⟨D,hd,p,s,g⟩ := hf.1 x
  obtain ⟨E,i,he,q,b,hb⟩ := hf.2 D p s x hd
  obtain ⟨U,hu,k,d⟩ := smallDisk A x (W ⊓ E) ⟨hx,he⟩
  have l : U ≤ E := k.trans inf_le_right
  let t := fun j => restrict F (l.trans i) (s j)
  refine ⟨U,hu,k.trans inf_le_left,d,p,t,smaller g _,q,
    fun j => ⟨restrictTuple A.O.ring l (b j).val,?_⟩,?_⟩
  · change familyMap F (fun j => restrict F _ (s j)) _ _ = 0
    rw [shrink, ← familyMap_restrict F s i l, show familyMap F s i (b j).val = 0 from (b j).property, rz]
  · intro Z a v y hy
    have h : v.val ∈ relations F s ((a.trans l).trans i) :=
      (shrink s (l.trans i) a v.val).symm.trans v.property
    obtain ⟨T,r,ht,c,hc⟩ := hb Z (a.trans l) ⟨_,h⟩ y hy
    refine ⟨T,r,ht,c,?_⟩
    simp only [rt]
    exact hc

open BlockGenerators in
theorem lift_conditional (B : PolydiskB.statement) : liftType := by
  intro X n A F hf U hd p s hs
  obtain ⟨a,r,h⟩ := hd
  obtain ⟨x,hx,_⟩ := (show a ∈ A.e '' (U : Set X) by
    rw [h]; exact fun j => by simpa using r.property j)
  let : Nonempty (domain U) := ⟨⟨x,hx⟩⟩
  let O := localO (U := U) A.e A.emb A.chart A.O
  have coh := kerCoherent (rowMap s) (rowClosed s) (rowFG s hf) (Oka.okaManifold O)
  have he : range (embedding A.e U) = polydisc a r := by
    rw [← h]
    ext z; simp [embedding]
  have van := B _ (embOpen A.emb U) a r he O (atlasChart _ _) _ coh 1 Nat.one_pos
  have sur := liftSections (rowSequence (rowMap s))
    (fun y => rowShortAt (K := (U : Set X)) (s := s) ⟨Subset.rfl,fun V k t z _ => hs V k t z⟩ y y.property) van
  change Function.Surjective (familyMap F s (inside U ⊤)) at sur
  have eq : big U ⊤ = U := le_antisymm (inside _ _) (fun y hy => ⟨⟨y,hy⟩,trivial,rfl⟩)
  exact (show ∀ (Z : Opens X) (i : Z ≤ U), Z = U →
    Function.Surjective (familyMap F s i) → Function.Surjective (familyMap F s le_rfl)
    from by rintro _ _ rfl H; exact H) _ _ eq sur

lemma rep (A : Ambient X n) (U : Opens X) (a : Scalars A.O.ring U) :
    ∃ g : Cn n → ℂ, HolomorphicOn g (A.e '' (U : Set X)) ∧
      ∀ x : U, g (A.e x.val) = A.O.eval U a x :=
  (A.chart _ _).mp ((A.O.image _ _).mp ⟨a,rfl⟩)

lemma view_apply (A : Ambient X n) (U : Opens X) (a : Scalars A.O.ring U) (x : U) :
    view A U a x = A.O.eval U a x := by
  obtain ⟨g,hg,h⟩ := rep A U a
  have c : Continuous (A.O.eval U a) := by
    rw [← funext h]
    exact (powerDifferentiable hg).continuousOn.comp_continuous
      (A.emb.continuous.comp continuous_subtype_val) (fun y => mem_image_of_mem A.e y.property)
  rw [view, dite_eq_left c]
  rfl

theorem pull_conditional : pullType := by
  intro X Y n m A B U V g hg hi
  have dg := (holomorphicMapIff hg.1).mp hg
  choose f hf using (fun y : V => show ∃ x : U, A.e x.val = g (B.e y.val) from by
    obtain ⟨x,hx,h⟩ := hi (mem_image_of_mem B.e y.property)
    exact ⟨⟨x,hx⟩,h⟩)
  have cf : Continuous f := by
    apply continuous_induced_rng.mpr
    apply A.emb.isEmbedding.continuous_iff.mpr
    rw [show A.e ∘ Subtype.val ∘ f = _ from funext hf]
    exact dg.continuousOn.comp_continuous (B.emb.continuous.comp continuous_subtype_val)
      (fun y => mem_image_of_mem B.e y.property)
  choose r hr using fun a : Scalars A.O.ring U =>
    (B.O.image V (fun y => A.O.eval U a (f y))).mpr ((B.chart _ _).mpr (by
      obtain ⟨u,hu,h⟩ := rep A U a
      exact ⟨u ∘ g,(holomorphicIff hg.1).mpr ((powerDifferentiable hu).comp dg hi),
        fun y => by rw [Function.comp_apply,← hf,h]⟩))
  refine ⟨⟨f,cf⟩, { toFun := r
                    map_zero' := ?_
                    map_one' := ?_
                    map_add' := ?_
                    map_mul' := ?_ },hf,fun a y => congrFun (hr a) y⟩
  all_goals intros; apply B.O.inj; funext y; simp [hr]

lemma matrixContinuous (A : Ambient X n) (B : Ambient Y m) (U : Opens X) (V : Opens Y)
    (f : C(↥V, ↥U)) (r : Scalars A.O.ring U →+* Scalars B.O.ring V)
    (hr : ∀ a y, B.O.eval V (r a) y = A.O.eval U a (f y))
    (b : Fin p → Fin q → Scalars B.O.ring V) :
    @Continuous _ _ (coefficients A U p) (coefficients B V q)
      (fun a : Fin p → Scalars A.O.ring U => ∑ i, r (a i) • b i) := by
  let : LocallyCompactSpace Y := B.emb.locallyCompactSpace
  let : LocallyCompactSpace V := V.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : TopologicalSpace (Fin p → Scalars A.O.ring U) := coefficients A U p
  have c : Continuous (fun (a : Fin p → Scalars A.O.ring U) i => view A U (a i)) :=
    continuous_induced_dom
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  have h : Continuous (fun a : Fin p → Scalars A.O.ring U =>
      ∑ i, (view A U (a i)).comp f * view B V (b i j)) :=
    continuous_finsetSum _ fun i _ =>
      ((ContinuousMap.continuous_precomp f).comp ((continuous_apply i).comp c)).mul continuous_const
  apply h.congr
  intro a
  ext y
  simp [Function.comp_apply, Finset.sum_apply, view_apply, hr, smul_eq_mul]

theorem transition_conditional (Bv : PolydiskB.statement) : transitionType := by
  intro X Y n m A B F G _ hg U V _ dv p q s t _ ht f r hr T hT
  choose b hb using fun i => lift_conditional Bv B G hg V dv t ht (T (s i))
  have eq (a : Fin p → Scalars A.O.ring U) :
      familyMap G t le_rfl (∑ i, r (a i) • b i) = T (familyMap F s le_rfl a) := by
    change _ = T (∑ i, a i • restrict F le_rfl (s i))
    simp only [map_sum,map_smul,hb,rid,hT]
  refine ⟨⟨b,hb,eq⟩,continuous_coinduced_dom.mpr ?_⟩
  let := coefficients B V q
  let := coefficients A U p
  let := topology B G t
  have c : Continuous (familyMap G t le_rfl) := continuous_coinduced_rng
  exact (c.comp (matrixContinuous A B U V f r hr b)).congr eq

theorem independent_conditional (Bv : PolydiskB.statement) : independenceType := by
  intro X n A F hf U d p q s t hs ht
  have h {p q : ℕ} (s : Fin p → Sections F U) (t : Fin q → Sections F U)
      (hs : generates F s) (ht : generates F t) : topology A F s ≤ topology A F t := by
    have c := (transition_conditional Bv A A F F hf hf U U d d s t hs ht
      (.id _) (.id _) (fun _ _ => rfl) (.id _) (fun _ _ => rfl)).2
    change @Continuous _ _ (topology A F s) (topology A F t) id at c
    exact continuous_id_iff_le.mp c
  exact le_antisymm (h s t hs ht) (h t s ht hs)
open SpaceCharts TopCat.Presheaf

def constG (n : ℕ) (c : ℂ) : Rn n :=
  ambientGerm (fun _ => c) isOpen_univ
    ((holomorphicIff isOpen_univ).mpr (differentiableOn_const _)) 0 (mem_univ _)

lemma uniquePull {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p q : Rn n →+* R) (hc : ∀ c, p (constG n c) = q (constG n c))
    (he : ∀ j, p (coordinateGerm j) = q (coordinateGerm j))
    (hm : ∀ j, ¬ IsUnit (q (coordinateGerm j))) (a : Rn n) : p a = q a := by
  let I := IsLocalRing.maximalIdeal R
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing I
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top]
  apply (Submodule.mem_iInf _).mpr
  intro k
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    let c := germValue 0 a
    have h : a - constG n c ∈ Ideal.span (range (@coordinateGerm n)) := by
      rw [← germCoordinates, RingHom.mem_ker,map_sub]
      exact sub_self c
    obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    rw [← sub_add_cancel a (constG n c),← hb,map_add,map_add,hc,add_sub_add_right_eq_sub,
      map_sum,map_sum,← Finset.sum_sub_distrib,pow_succ]
    apply Ideal.sum_mem
    intro j _
    rw [map_mul,map_mul,he,← sub_mul]
    exact Ideal.mul_mem_mul (ih _) (show q (coordinateGerm j) ∈ I from hm j)

def composeGerm {a : Cn n} {b : Cn m} {f : Cn n → Cn m} {V : Set (Cn n)}
    (hf : HolomorphicMapOn f V) (ha : a ∈ V) (e : f a = b) : germRing b →+* germRing a :=
  let D := (holomorphicMapIff hf.1).mp hf
  let t : Tendsto f (𝓝 a) (𝓝 b) := e ▸ (D.continuousOn.continuousAt (hf.1.mem_nhds ha)).tendsto
  { toFun := fun u => ⟨u.val.compTendsto f t, by
      obtain ⟨g,⟨W,o,k,F⟩,hu⟩ := u.property
      rw [← hu]
      obtain ⟨A,l,h,i⟩ := _root_.mem_nhds_iff.mp
        (inter_mem (hf.1.mem_nhds ha) (t (o.mem_nhds k)))
      exact ⟨g ∘ f,⟨A,h,i,(holomorphicIff h).2
        ((powerDifferentiable F).comp (D.mono fun _ hz => (l hz).1) fun _ hz => (l hz).2)⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by
      rintro ⟨_,g,_,rfl⟩ ⟨_,h,_,rfl⟩
      exact Subtype.ext rfl
    map_mul' := by
      rintro ⟨_,g,_,rfl⟩ ⟨_,h,_,rfl⟩
      exact Subtype.ext rfl }

variable {A : ComplexSpace X}
    (e : AnalyticChart A.toLocalComplexSheaf n) (d : AnalyticChart A.toLocalComplexSheaf m)

lemma scalarEq (x : e.domain) (h : x.val ∈ d.domain) (c : ℂ) :
    germ A.ring.obj e.domain x.val x.property (A.scalar e.domain c) =
    germ A.ring.obj d.domain x.val h (A.scalar d.domain c) := by
  let W := e.domain ⊓ d.domain
  have hx : x.val ∈ W := ⟨x.property,h⟩
  rw [← germ_res_apply A.ring.obj (homOfLE (show W ≤ e.domain from inf_le_left)) _ hx,
    ← germ_res_apply A.ring.obj (homOfLE (show W ≤ d.domain from inf_le_right)) _ hx,
    A.natural,A.natural]

def coordG (a : Cn n) (j : Fin n) : germRing a :=
  ambientGerm (fun z => z j) isOpen_univ
    ((holomorphicIff isOpen_univ).mpr (by fun_prop)) a (mem_univ _)

lemma center (a : Cn n) (j : Fin n) :
    translateGerm 0 a (coordinateGerm j) = coordG a j - translateGerm 0 a (constG n (a j)) := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun z => (z-a+0) j) =ᶠ[𝓝 a] fun z => z j - a j from
    Eventually.of_forall fun z => by simp)

lemma extendCoord (x : e.domain) (h : x.val ∈ d.domain) (j : Fin m) :
    ∃ (f : Cn n → ℂ) (V : Opens (Cn n)), e.coord x ∈ V ∧ HolomorphicOn f V ∧
      ∀ y : e.domain, e.coord y ∈ V → ∃ k : y.val ∈ d.domain,
        ∃ a : germRing (e.coord y), a.val = (f : Germ (𝓝 (e.coord y)) ℂ) ∧
          e.proj y a = d.proj ⟨y.val,k⟩ (coordG _ j) := by
  obtain ⟨W,i,s,hw,hs⟩ := d.sections ⊤ (fun z => z j)
    ((holomorphicIff isOpen_univ).mpr (by fun_prop)) ⟨x.val,h⟩ trivial
  obtain ⟨D,f,hf,L,l,u,hl,H⟩ := sectionExtension e x W hw s
  obtain ⟨S,o,r⟩ := e.embedding.isInducing.isOpen_iff.mp
    (L.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  refine ⟨f,⟨D ∩ S,D.isOpen.inter o⟩,⟨(H ⟨x.val,hl⟩).choose,?_⟩,
    (holomorphicIff (D.isOpen.inter o)).mpr ((powerDifferentiable hf).mono inter_subset_left),?_⟩
  · change x ∈ e.coord ⁻¹' S
    rw [r]; exact hl
  intro y hy
  have a : y.val ∈ L := show y ∈ Subtype.val ⁻¹' (L : Set X) from r ▸
    (show y ∈ e.coord ⁻¹' S from hy.2)
  obtain ⟨b,hb⟩ := H ⟨y.val,a⟩
  obtain ⟨_,hc⟩ := hs ⟨y.val,u a⟩
  exact ⟨i (u a),ambientGerm f D.isOpen hf _ b,rfl,hb.symm.trans hc⟩

lemma compareCoords [IsNoetherianRing (Rn m)] (y : e.domain) (k : y.val ∈ d.domain)
    {f : Cn n → Cn m} {V : Set (Cn n)} (hf : HolomorphicMapOn f V) (hy : e.coord y ∈ V)
    (H : ∀ j, ∃ a : germRing (e.coord y), a.val = (fun z => f z j : Germ (𝓝 (e.coord y)) ℂ) ∧
      e.proj y a = d.proj ⟨y.val,k⟩ (coordG _ j)) :
    f (e.coord y) = d.coord ⟨y.val,k⟩ ∧
      ∀ (g : Cn m → ℂ) (b : germRing (d.coord ⟨y.val,k⟩)),
        b.val = (g : Germ (𝓝 (d.coord ⟨y.val,k⟩)) ℂ) →
        ∃ a : germRing (e.coord y), a.val = (g ∘ f : Germ (𝓝 (e.coord y)) ℂ) ∧
          e.proj y a = d.proj ⟨y.val,k⟩ b := by
  let x : d.domain := ⟨y.val,k⟩
  let R := ↥(analyticStalk A.ring y.val)
  let q := (d.proj x).comp (translateGerm 0 (d.coord x))
  have sur : Function.Surjective q := (d.onto x).comp (translate_onto _ _)
  obtain ⟨v,_,hv,vc,vu,_⟩ := (chartAlgebra e y).2
  obtain ⟨w,_,hw,_,wu,_⟩ := (chartAlgebra d x).2
  have hm (j) : ¬IsUnit (q (coordinateGerm j)) :=
    (wu _).mp (by rw [RingHom.comp_apply,hw,value_translate]; rfl)
  have eq : f (e.coord y) = d.coord x := by
    funext j
    obtain ⟨a,ha,h⟩ := H j
    have he : v (q (coordinateGerm j)) = 0 := (vu _).mpr (hm j)
    rw [RingHom.comp_apply,center,map_sub,← h,d.constants x _ _ rfl,
      ← scalarEq e d y k,map_sub,hv,vc] at he
    exact sub_eq_zero.mp (by rw [← show germValue (e.coord y) a = f (e.coord y) j from
      congrArg (fun z : Germ (𝓝 (e.coord y)) ℂ => Germ.valueRingHom z) ha]; exact he)
  refine ⟨eq,?_⟩
  let L := composeGerm hf hy eq
  let p := ((e.proj y).comp L).comp (translateGerm 0 (d.coord x))
  have hc (c) : p (constG m c) = q (constG m c) :=
    (e.constants y c _ rfl).trans ((scalarEq e d y k c).trans (d.constants x c _ rfl).symm)
  have he (j) : p (coordinateGerm j) = q (coordinateGerm j) := by
    obtain ⟨a,ha,h⟩ := H j
    have h' : L (coordG (d.coord x) j) = a := Subtype.ext ha.symm
    change e.proj y (L (translateGerm _ _ _)) = d.proj x (translateGerm _ _ _)
    rw [center,map_sub,h',map_sub,map_sub,h]
    exact congrArg (fun z => d.proj x (coordG _ j) - z) (hc _)
  let : CommRing R := { (inferInstance : Ring R) with
    mul_comm := by
      intro a b
      obtain ⟨u,rfl⟩ := sur a
      obtain ⟨z,rfl⟩ := sur b
      rw [← map_mul,mul_comm, map_mul] }
  let : IsLocalRing R := A.localRing y.val
  let : IsNoetherianRing R := isNoetherianRing_of_surjective _ R q sur
  intro g b hb
  refine ⟨L b,?_,?_⟩
  · have t : Tendsto f (𝓝 (e.coord y)) (𝓝 (d.coord x)) := by
      rw [← eq]; exact (((holomorphicMapIff hf.1).mp hf).continuousOn.continuousAt (hf.1.mem_nhds hy)).tendsto
    exact congrArg (fun z : Germ (𝓝 (d.coord x)) ℂ => z.compTendsto f t) hb
  · obtain ⟨u,rfl⟩ := translate_onto 0 (d.coord x) b
    exact uniquePull (R := R) p q hc he hm u

lemma coordinatesAux [IsNoetherianRing (Rn m)] (x : e.domain) (h : x.val ∈ d.domain) :
    ∃ (V : Set (Cn n)) (f : Cn n → Cn m), e.coord x ∈ V ∧ V ⊆ e.ambient ∧
      HolomorphicMapOn f V ∧ Set.MapsTo f V d.ambient ∧
      ∀ y : e.domain, e.coord y ∈ V → ∃ k : y.val ∈ d.domain,
        f (e.coord y) = d.coord ⟨y.val,k⟩ ∧
        ∀ (g : Cn m → ℂ) (b : germRing (d.coord ⟨y.val,k⟩)),
          b.val = (g : Germ (𝓝 (d.coord ⟨y.val,k⟩)) ℂ) →
          ∃ a : germRing (e.coord y), a.val = (g ∘ f : Germ (𝓝 (e.coord y)) ℂ) ∧
            e.proj y a = d.proj ⟨y.val,k⟩ b := by
  choose f D hd hf H using extendCoord e d x h
  obtain ⟨S,o,r⟩ := e.embedding.isInducing.isOpen_iff.mp
    (d.domain.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  let V := (e.ambient : Set _) ∩ S ∩ ⋂ j, (D j : Set _)
  have ov : IsOpen V := (e.ambient.isOpen.inter o).inter (isOpen_iInter_of_finite fun j => (D j).isOpen)
  have hx : e.coord x ∈ V := ⟨⟨e.inside x,show x ∈ e.coord ⁻¹' S by rw [r]; exact h⟩,mem_iInter.mpr hd⟩
  let F := fun z j => f j z
  have holo : HolomorphicMapOn F V := ⟨ov,fun j =>
    (holomorphicIff ov).mpr ((powerDifferentiable (hf j)).mono
      (fun _ hz => mem_iInter.mp hz.2 j))⟩
  have k (y : e.domain) (hy : e.coord y ∈ V) : y.val ∈ d.domain :=
    show y ∈ Subtype.val ⁻¹' (d.domain : Set X) from r ▸ (show y ∈ e.coord ⁻¹' S from hy.1.2)
  have eq (y : e.domain) (hy : e.coord y ∈ V) := compareCoords e d y (k y hy) holo hy
    (fun j => (H j y (mem_iInter.mp hy.2 j)).choose_spec)
  have df := (holomorphicMapIff ov).mp holo
  have ow : IsOpen (V ∩ F ⁻¹' (d.ambient : Set (Cn m))) := df.continuousOn.isOpen_inter_preimage ov d.ambient.isOpen
  refine ⟨V ∩ F ⁻¹' (d.ambient : Set (Cn m)),F,⟨hx,?_⟩,fun _ hz => hz.1.1.1,
    (holomorphicMapIff ow).mpr (df.mono inter_subset_left),fun _ hz => hz.2,
    fun y hy => ⟨_,eq y hy.1⟩⟩
  exact show F (e.coord x) ∈ d.ambient by rw [(eq x hx).1]; exact d.inside _

theorem coordinates_conditional : coordinateType := by
  intro X n m A e d x h
  let := (isNoetherianRing_iff_ideal_fg (Rn m)).2 (germNoetherian m)
  exact coordinatesAux e d x h

lemma completeInduced {E H : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup H] [UniformSpace H] [IsUniformAddGroup H]
    [CompleteSpace H] (i : E →+ H) (hi : IsInducing i) (hc : IsClosed (range i)) :
    @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let := isUniformAddGroup_of_addCommGroup (G := E)
  exact (AddMonoidHom.isUniformInducing_of_isInducing hi).completeSpace hc.isComplete

lemma quotientFrechet {E H : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [FirstCountableTopology E]
    [@CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E)]
    [Module ℂ E] [ContinuousSMul ℂ E] [Module ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup H] [Module ℂ H] [Module ℝ H]
    (f : E →+ H) (hf : Function.Surjective f) (cl : IsClosed {x | f x = 0})
    (hC : ∀ (a : ℂ) x, f (a • x) = a • f x)
    (hR : ∀ (a : ℝ) x, f (a • x) = a • f x) :
    letI := TopologicalSpace.coinduced f inferInstance
    ∃ _hg : IsTopologicalAddGroup H, ContinuousSMul ℂ H ∧ LocallyConvexSpace ℝ H ∧
    T2Space H ∧ FirstCountableTopology H ∧
    @CompleteSpace H (IsTopologicalAddGroup.rightUniformSpace _) := by
  let := TopologicalSpace.coinduced f inferInstance
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  have k (x : E) : e (QuotientAddGroup.mk x) = f x := rfl
  let d : (E ⧸ f.ker) ≃ₜ H := {
    toEquiv := e.toEquiv
    continuous_toFun := (QuotientAddGroup.isQuotientMap_mk f.ker).continuous_iff.mpr
      (show Continuous f from continuous_coinduced_rng)
    continuous_invFun := continuous_coinduced_dom.mpr (by
      change Continuous (e.symm ∘ f)
      have he : e.symm ∘ f = QuotientAddGroup.mk := funext fun x => (e.symm_apply_apply (QuotientAddGroup.mk x))
      rw [he]; exact QuotientAddGroup.continuous_mk) }
  have op : IsOpenQuotientMap f := d.isOpenQuotientMap.comp QuotientAddGroup.isOpenQuotientMap_mk
  have emb : IsEmbedding e.symm := d.symm.isEmbedding
  let := emb.isInducing.isTopologicalAddGroup e.symm
  let : IsClosed (f.ker : Set E) := cl
  refine ⟨inferInstance, ⟨?_⟩,?_,emb.t2Space,emb.firstCountableTopology,?_⟩
  · rw [← (IsOpenQuotientMap.id.prodMap op).continuous_comp_iff]
    exact (op.continuous.comp (continuous_fst.smul continuous_snd)).congr
      (fun z => hC z.1 z.2)
  · apply (locallyConvexSpace_iff_exists_convex_subset ℝ H).mpr
    intro y U hu
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨S,hs,hv,h⟩ := (locallyConvexSpace_iff_exists_convex_subset ℝ E).mp
      inferInstance x _ (op.continuous.continuousAt hu)
    refine ⟨f '' S,op.isOpenMap.image_mem_nhds hs,?_,image_subset_iff.mpr h⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ c d hc hd eq
    exact ⟨_,hv ha hb hc hd eq,by rw [map_add,hR,hR]⟩
  · let := IsTopologicalAddGroup.rightUniformSpace (E ⧸ f.ker)
    let := isUniformAddGroup_of_addCommGroup (G := E ⧸ f.ker)
    let : CompleteSpace (E ⧸ f.ker) := QuotientAddGroup.completeSpace_right' E f.ker
    exact completeInduced e.symm.toAddMonoidHom emb.isInducing
      (by change IsClosed (range e.symm); rw [e.symm.surjective.range_eq]; exact isClosed_univ)
open TopCat.Presheaf Oka
def expand (A : Ambient X n) (U : Opens X) (a : C(↥U, ℂ)) : Cn n → ℂ :=
  Function.extend (fun x : U => A.e x.val) a 0

lemma expanded (A : Ambient X n) (U : Opens X) (a : C(↥U, ℂ)) (x : U) :
    expand A U a (A.e x.val) = a x :=
  (A.emb.injective.comp Subtype.val_injective).extend_apply a 0 x

lemma analytic (A : Ambient X n) (U : Opens X) (a : Scalars A.O.ring U) :
    HolomorphicOn (expand A U (view A U a)) (A.e '' (U : Set X)) := by
  obtain ⟨g,hg,h⟩ := rep A U a
  apply (holomorphicIff (A.emb.isOpenMap _ U.isOpen)).mpr
  apply (powerDifferentiable hg).congr
  rintro _ ⟨x,hx,rfl⟩
  exact (expanded A U _ ⟨x,hx⟩).trans ((view_apply _ _ _ _).trans (h _).symm)

lemma uniform {ι : Type} {l : Filter ι} (A : Ambient X n) (U : Opens X)
    {u : ι → C(↥U, ℂ)} {v : C(↥U, ℂ)} (h : Tendsto u l (𝓝 v))
    (K : Set (Cn n)) (hc : IsCompact K) (hi : K ⊆ A.e '' (U : Set X)) :
    TendstoUniformlyOn (fun i => expand A U (u i)) (expand A U v) l K := by
  let e := fun x : U => A.e x.val
  have he : IsEmbedding e := A.emb.isEmbedding.comp IsEmbedding.subtypeVal
  have hk : IsCompact (e ⁻¹' K) := he.isCompact_iff.mpr (by
    rw [image_preimage_eq_of_subset (show K ⊆ range e by
      intro z hz; obtain ⟨x,hx,rfl⟩ := hi hz; exact ⟨⟨x,hx⟩,rfl⟩)]
    exact hc)
  have t := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _ hk
  rw [Metric.tendstoUniformlyOn_iff] at t ⊢
  intro ε hε
  filter_upwards [t ε hε] with i hi' z hz
  obtain ⟨x,hx,rfl⟩ := hi hz
  simpa only [expanded A U _ (⟨x,hx⟩ : U)] using hi' ⟨x,hx⟩ hz

def views (A : Ambient X n) (U : Opens X) (p : ℕ) :
    (Fin p → Scalars A.O.ring U) →+ (Fin p → C(↥U, ℂ)) where
  toFun a i := view A U (a i)
  map_zero' := by ext i x; simp [view_apply]
  map_add' := by intros; ext i x; simp [view_apply]

lemma viewsClosed (A : Ambient X n) (U : Opens X) (p : ℕ) :
    IsClosed (range (views A U p)) := by
  apply isClosed_of_closure_subset
  intro v hv
  let I := ↥(range (views A U p))
  let l := comap (fun i : I => i.val) (𝓝 v)
  have : l.NeBot := mem_closure_iff_comap_neBot.mp hv
  have t : Tendsto (fun i : I => i.val) l (𝓝 v) := tendsto_comap
  have h (j : Fin p) : HolomorphicOn (expand A U (v j)) (A.e '' (U : Set X)) := by
    refine (holomorphicLimit (F := fun i : I => expand A U (i.val j)) (p := l)
      (A.emb.isOpenMap _ U.isOpen) ?_ ?_).1
    · rintro ⟨_,a,rfl⟩
      exact analytic A U (a j)
    intro K hk
    exact (uniform A U (tendsto_pi_nhds.mp t j) _ (hk.image continuous_subtype_val)
      (by rintro _ ⟨x,_,rfl⟩; exact x.property)).comp Subtype.val |>.mono
        (fun x hx => mem_preimage.mpr (mem_image_of_mem Subtype.val hx))
  choose a ha using fun j => (A.O.image U (v j)).mpr
    ((A.chart _ _).mpr ⟨_,h j,expanded A U (v j)⟩)
  refine ⟨a,?_⟩
  ext j x
  exact (view_apply _ _ _ _).trans (congrFun (ha j) x)

lemma stalkView (A : Ambient X n) (x : X) :
    ∃ E : analyticStalk A.O.ring x ≃+* germRing (A.e x),
      ∀ (U : Opens X) (h : x ∈ U) (a : Scalars A.O.ring U),
        (E (st A.O.ring U x h a)).val =
          (expand A U (view A U a) : Germ (𝓝 (A.e x)) ℂ) := by
  let : Nonempty X := ⟨x⟩
  let O : HolomorphicRingSheaf (BlockGenerators.atlas A.e A.emb) :=
    { A.O with image := fun V f => (A.O.image V f).trans ((A.chart _ _).trans
        (BlockGenerators.atlasChart _ A.emb _ _).symm) }
  obtain ⟨E,hE⟩ := SpaceCharts.manifoldStalk O (A.emb.toOpenPartialHomeomorph A.e)
    BlockGenerators.Single.self x trivial
  refine ⟨E,fun U h a => hE U h a _ ?_⟩
  exact Eventually.of_forall fun y hy => (view_apply A U a ⟨y,hy⟩).symm.trans
    (expanded A U _ ⟨y,hy⟩).symm

lemma closedKernel (A : Ambient X n) (F : Modules A.O.ring) (hf : coherent F)
    (s : Fin p → Sections F U) :
    @IsClosed _ (coefficients A U p) {a | familyMap F s le_rfl a = 0} := by
  let := coefficients A U p
  apply isClosed_of_closure_subset
  intro a ha
  let K := {a | familyMap F s le_rfl a = 0}
  let l := comap (fun i : K => i.val) (𝓝 a)
  have : l.NeBot := mem_closure_iff_comap_neBot.mp ha
  have c : Continuous (views A U p) := continuous_induced_dom
  have lim : Tendsto (fun i : K => views A U p i.val) l (𝓝 (views A U p a)) :=
    (c.tendsto a).comp tendsto_comap
  apply section_ext (underlying F) U
  intro x hx
  obtain ⟨E,hE⟩ := stalkView A x
  obtain ⟨V,k,hv,m,b,hb⟩ := hf.2 U p s x hx
  let B := fun j => (b j).val
  let M := LinearMap.range (Fintype.linearCombination (germRing (A.e x))
    (fun j i => E (st A.O.ring V x hv (B j i))))
  have rel (u : K) :
      (fun i => E (st A.O.ring U x hx (u.val i))) ∈ M := by
    have hu := relations_restrict F s le_rfl k u.val u.property
    obtain ⟨W,j,hw,d,hd⟩ := hb V le_rfl ⟨_,hu⟩ x hv
    change mix B j d = restrictTuple A.O.ring j (restrictTuple A.O.ring k u.val) at hd
    refine ⟨fun r => E (st A.O.ring W x hw (d r)),?_⟩
    funext i
    have e := congrArg (fun z => E (st A.O.ring W x hw z)) (congrFun hd i)
    rw [coord,stComb,rt] at e
    change E _ = E (st _ _ _ _ (rs _ _ (u.val i))) at e
    rw [stRes,map_sum] at e
    simp only [map_mul] at e
    change (∑ r, E (st A.O.ring W x hw (d r)) • (fun i => E (st A.O.ring V x hv (B r i)))) i = _
    rw [Finset.sum_apply]
    exact e
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((A.emb.isOpenMap _ U.isOpen).mem_nhds (mem_image_of_mem A.e hx))
  have inc := Metric.ball_subset_closedBall.trans sub
  obtain ⟨_,v,hm,he⟩ := closedGerms (p := l) M
    (fun i : K => fun j => expand A U (view A U (i.val j)))
    (fun j => expand A U (view A U (a j))) Metric.isOpen_ball (Metric.mem_ball_self hr)
    (fun i j => (holomorphicIff Metric.isOpen_ball).mpr
      ((powerDifferentiable (analytic A U _)).mono inc))
    (fun i => ⟨_,rel i,fun j => (hE U hx _).symm⟩)
    (fun j => (uniform A U (tendsto_pi_nhds.mp lim j) _ (isCompact_closedBall _ _) sub).mono
      Metric.ball_subset_closedBall)
  obtain ⟨z,rfl⟩ := hm
  obtain ⟨L,o,hl,d,hd⟩ := common hv (fun L => Scalars A.O.ring L)
    (fun j L _ t => ∀ h : x ∈ L, E (st A.O.ring L x h t) = z j)
    (fun j L _ t ht N i => ⟨rs A.O.ring i t,fun hn => by rw [stRes,ht]⟩)
    (fun j => by
      obtain ⟨N,i,hn,t,ht⟩ := exists_le_germ_eq A.O.ring.obj (E.symm (z j)) hv
      refine ⟨N,i,hn,t,fun _ => ?_⟩
      exact (congrArg E ht).trans (E.apply_symm_apply _))
  obtain ⟨N,i,hn,h⟩ := stEq (mix B o d) (restrictTuple A.O.ring (o.trans k) a) hl (by
    intro j
    apply E.injective
    rw [coord,stComb,map_sum]
    simp only [map_mul,hd]
    change _ = E (st _ _ _ _ (rs _ _ (a j)))
    rw [stRes]
    symm
    have e := (hE U hx (a j)).trans (he j)
    have e' := Subtype.ext e
    rw [e']
    change (∑ r, z r • (fun j => E (st A.O.ring V x hv (B r j)))) j = _
    rw [Finset.sum_apply]; rfl)
  rw [mixRes,rt] at h
  apply germ_ext (underlying F).obj N hn (homOfLE (i.trans (o.trans k))) (homOfLE (i.trans (o.trans k)))
  change restrict F _ (familyMap F s le_rfl a) = restrict F _ 0
  rw [familyMap_restrict,rz,← h]
  change familyMap F s _ (∑ j, restrictTuple A.O.ring i d j • restrictTuple A.O.ring (i.trans o) (B j)) = _
  rw [← comb s k (i.trans o) B]
  have hz : (fun j => familyMap F s k (B j)) = 0 := funext fun j => (b j).property
  rw [hz]
  change (∑ j : Fin m, restrictTuple A.O.ring i d j • restrict F (i.trans o) 0) = _
  simp [rz]

lemma constants (A : Ambient X n) (U : Opens X) :
    ∃ c : ℂ →+* Scalars A.O.ring U, ∀ z x, A.O.eval U (c z) x = z := by
  choose c h using fun z : ℂ => (A.O.image U (fun _ => z)).mpr ((A.chart _ _).mpr
    ⟨fun _ => z,(holomorphicIff (A.emb.isOpenMap _ U.isOpen)).mpr
      (differentiableOn_const _),fun _ => rfl⟩)
  refine ⟨{ toFun := c
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_ },fun z x => congrFun (h z) x⟩
  all_goals intros; apply A.O.inj; funext x; simp [h]

theorem quotient_conditional (Bv : PolydiskB.statement) : quotientType := by
  intro X n A F hf U hd p s hs
  have cl := closedKernel A F hf s
  refine ⟨cl,?_⟩
  obtain ⟨c,hc⟩ := constants A U
  refine ⟨c,hc,?_⟩
  let : LocallyCompactSpace U := (A.emb.comp U.isOpen.isOpenEmbedding_subtypeVal).locallyCompactSpace
  let : SecondCountableTopology U :=
    (A.emb.comp U.isOpen.isOpenEmbedding_subtypeVal).isEmbedding.secondCountableTopology
  let E := Fin p → Scalars A.O.ring U
  let : TopologicalSpace E := coefficients A U p
  let : Module ℂ E := Module.compHom E c
  let : Module ℝ E := Module.compHom E Complex.ofRealHom
  let : Module ℂ (Sections F U) := Module.compHom (Sections F U) c
  let : Module ℝ (Sections F U) := Module.compHom (Sections F U) Complex.ofRealHom
  have emb : IsEmbedding (views A U p) := by
    refine ⟨⟨rfl⟩,?_⟩
    intro a b h
    funext j
    apply A.O.inj
    funext x
    rw [← view_apply, ← view_apply]
    exact DFunLike.congr_fun (congrFun h j) x
  let : IsTopologicalAddGroup E := emb.isInducing.isTopologicalAddGroup (views A U p)
  let : FirstCountableTopology E := emb.firstCountableTopology
  let : IsUniformAddGroup C(↥U, ℂ) := by
    constructor
    apply ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous_iff.mpr
    have h := (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := ↥U) (β := ℂ)).uniformContinuous
    exact (h.comp uniformContinuous_fst).sub (h.comp uniformContinuous_snd)
  let : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E) :=
    completeInduced (views A U p) emb.isInducing (viewsClosed A U p)
  let i : E →ₗ[ℂ] (Fin p → C(↥U, ℂ)) :=
    { views A U p with
      map_smul' := by
        intro z a
        ext j x
        change view A U (c z * a j) x = z * view A U (a j) x
        simp [view_apply,hc] }
  let j : E →ₗ[ℝ] (Fin p → C(↥U, ℂ)) :=
    { views A U p with
      map_smul' := fun z a => i.map_smul (z : ℂ) a }
  let : ContinuousSMul ℂ E := continuousSMul_induced i
  let : LocallyConvexSpace ℝ E := IsInducing.locallyConvexSpace (f := j) emb.isInducing
  exact quotientFrechet (E := E) (familyMap F s le_rfl).toAddMonoidHom
    (lift_conditional Bv A F hf U hd s hs) cl
    (fun z a => map_smul (familyMap F s le_rfl) (c z) a)
    (fun z a => map_smul (familyMap F s le_rfl) (c z) a)

open ClosedPush Opposite

/-- Apply the ambient results to a closed chart, using the quotient of ring sheaves.
Sections on each disk are definitionally sections on its inverse image. -/
lemma pushedChart (Bv : PolydiskB.statement) (A : Ambient Y n)
    {Q : Rings X} {f : X ⟶ Y} (hf : IsClosedEmbedding f)
    {J : Modules A.O.ring} (i : J ⟶ SheafOfModules.unit A.O.ring)
    (u : A.O.ring ⟶ directImage f Q) (hu : ringQuotient J i u)
    (hj : coherent J) (F : Modules Q) (hF : coherent F)
    (x : X) (W : Opens Y) (hx : f x ∈ W) :
    let G := (modules f u).obj F
    ∃ U : Opens Y, f x ∈ U ∧ U ≤ W ∧ Disk A U ∧
      ∃ (p : ℕ) (s : Fin p → Sections G U),
        generates G s ∧ finiteRelationsOn G s le_rfl ∧
        Function.Surjective (familyMap G s le_rfl) ∧
        @IsClosed _ (coefficients A U p) {a | familyMap G s le_rfl a = 0} ∧
        Frechet A U G (topology A G s) := by
  intro G
  have hG : coherent G := quotientPush hf i u hu hj.1 F hF
  obtain ⟨U,hy,k,d,p,s,g,r⟩ := localRows_conditional A G hG (f x) W hx
  exact ⟨U,hy,k,d,p,s,g,r,lift_conditional Bv A G hG U d s g,
    quotient_conditional Bv A G hG U d s g⟩

/-- Apply the transition theorem to restriction followed by a sheaf homomorphism.
The square on scalars is equality in the structure sheaf, including nilpotents. -/
lemma pushedRestriction (Bv : PolydiskB.statement) {Z : TopCat.{0}}
    (A : Ambient X n) (B : Ambient Y m) {Q : Rings Z}
    (f : Z ⟶ X) (g : Z ⟶ Y) (u : A.O.ring ⟶ directImage f Q)
    (v : B.O.ring ⟶ directImage g Q) {F G : Modules Q} (φ : F ⟶ G)
    (hF : coherent ((modules f u).obj F)) (hG : coherent ((modules g v).obj G))
    (U : Opens X) (V : Opens Y) (h : pre g V ≤ pre f U)
    (du : Disk A U) (dv : Disk B V)
    (s : Fin p → Sections ((modules f u).obj F) U)
    (t : Fin q → Sections ((modules g v).obj G) V)
    (hs : generates ((modules f u).obj F) s) (ht : generates ((modules g v).obj G) t)
    (w : C(↥V, ↥U)) (r : Scalars A.O.ring U →+* Scalars B.O.ring V)
    (hr : ∀ a y, B.O.eval V (r a) y = A.O.eval U a (w y))
    (square : ∀ a, Q.obj.map (homOfLE h).op (u.hom.app (op U) a) = v.hom.app (op V) (r a)) :
    @Continuous _ _ (topology A _ s) (topology B _ t)
      (fun a => φ.val.app (op (pre g V)) (restrict F h a)) := by
  let T : Sections F (pre f U) →+ Sections G (pre g V) :=
    (φ.val.app (op (pre g V))).hom.toAddMonoidHom.comp
      (F.val.restrictₛₗ (homOfLE h).op).toAddMonoidHom
  refine (transition_conditional Bv A B _ _ hF hG U V du dv s t hs ht w r hr T ?_).2
  intro a z
  let b : Scalars Q (pre f U) := u.hom.app (op U) a
  let y : Sections F (pre f U) := z
  have eq := congrArg (fun t => φ.val.app (op (pre g V)) t)
    (F.val.map_smul (homOfLE h).op b y)
  refine eq.trans ?_
  refine (map_smul (φ.val.app (op (pre g V))).hom _ _).trans ?_
  exact congrArg (fun c : Scalars Q (pre g V) => c • T y) (square a)

end FourVolumes.AN05.ChartQuotient

theorem _root_.«FourVolumes».«AN05».«ChartQuotient».«coordinates» : _root_.«FourVolumes».«AN05».«ChartQuotient».«coordinateType» :=
  @_root_.«FourVolumes».«AN05».«ChartQuotient».«coordinates_conditional»
theorem _root_.«FourVolumes».«AN05».«ChartQuotient».«independent» : _root_.«FourVolumes».«AN05».«ChartQuotient».«independenceType» :=
  @_root_.«FourVolumes».«AN05».«ChartQuotient».«independent_conditional» (@_root_.«FourVolumes».«AN05».«PolydiskB».«vanishing»)
theorem _root_.«FourVolumes».«AN05».«ChartQuotient».«lift» : _root_.«FourVolumes».«AN05».«ChartQuotient».«liftType» :=
  @_root_.«FourVolumes».«AN05».«ChartQuotient».«lift_conditional» (@_root_.«FourVolumes».«AN05».«PolydiskB».«vanishing»)
theorem _root_.«FourVolumes».«AN05».«ChartQuotient».«localRows» : _root_.«FourVolumes».«AN05».«ChartQuotient».«localType» :=
  @_root_.«FourVolumes».«AN05».«ChartQuotient».«localRows_conditional»
theorem _root_.«FourVolumes».«AN05».«ChartQuotient».«pull» : _root_.«FourVolumes».«AN05».«ChartQuotient».«pullType» :=
  @_root_.«FourVolumes».«AN05».«ChartQuotient».«pull_conditional»
theorem _root_.«FourVolumes».«AN05».«ChartQuotient».«quotient» : _root_.«FourVolumes».«AN05».«ChartQuotient».«quotientType» :=
  @_root_.«FourVolumes».«AN05».«ChartQuotient».«quotient_conditional» (@_root_.«FourVolumes».«AN05».«PolydiskB».«vanishing»)
theorem _root_.«FourVolumes».«AN05».«ChartQuotient».«transition» : _root_.«FourVolumes».«AN05».«ChartQuotient».«transitionType» :=
  @_root_.«FourVolumes».«AN05».«ChartQuotient».«transition_conditional» (@_root_.«FourVolumes».«AN05».«PolydiskB».«vanishing»)
