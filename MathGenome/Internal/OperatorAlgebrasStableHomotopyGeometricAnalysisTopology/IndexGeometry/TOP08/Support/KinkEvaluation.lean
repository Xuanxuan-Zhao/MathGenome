import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KinkEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KinkLocalization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass

noncomputable section
open scoped unitInterval Topology
open Set CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP08.EvenKinkDegree
open GEO12 NormalMapSpec MiddleSpec EvenNormalTransition EvenIsolatedKink
open Columns P202Specs.SpheresDisks JointTopology Transport Obstruction
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open IndexGeometry.TOP08.EvenKinkDegree.Localization
set_option maxHeartbeats 1600000
namespace Evaluation
variable {m : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
  {R : Representative (2*(m+1)) A} {S : Sphere (m+1)} {c : Core S.P R.M Z R.f}
  {hk : 3 ≤ m+1} (P : Presentation R S c hk)

lemma radial_eq (d : Bool) (t : I) (x : sphere m) :
    (H (m+1)).map (fiber P (d,0,x)) = (H (m+1)).map (fiber P (d,t,x)) := by
  have h : P202Specs.PrismHomotopy.PairHomotopy (fiber P (d,0,x)) (fiber P (d,t,x)) := by
    refine ⟨{ toFun := fun z => inFrame P (d,z.1*t,x) z.2
              continuous_toFun := inFrame_cont P (by fun_prop) continuous_snd
              map_zero_left := ?_
              map_one_left := ?_ },fun _ v => inFrame_ne P _ v.property⟩
    · intro v
      rw [zero_mul]
      rfl
    · intro v
      rw [one_mul]
      rfl
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ h (m+1 : ℕ)).1

lemma fiber_eq (p : sphere m) (b : EulerOb.diskH (m+1)) (hb : DiskDegree.Gen b) (t : Cone m) :
    (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P t) b =
    (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P (true,0,p)) b := by
  obtain ⟨d,r,x⟩ := t
  have pole : fiber P (true,0,x) = fiber P (true,0,p) :=
    PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ (frame_pole P x p))
  rw [← pole,Functor.map_comp,← radial_eq,Functor.map_comp]
  cases d
  · let e := (iso (P.a x).val).toContinuousLinearEquiv
    have eq : ∀ v : E (m+1), (fiber P (false,1,x)).map v =
        (fiber P (true,1,x)).map (e v) := by
      intro v
      exact Subtype.ext (Prod.ext
        ((P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inr rfl,Or.inl rfl⟩)
        (P.change x v).symm)
    have h := fiber_change (by omega) _ _ e eq b hb
    have he : LinearSignSpec.sign e = 1 := by
      unfold LinearSignSpec.sign
      apply ite_eq_left
      rw [LinearEquiv.coe_det]
      exact (P.a x).property rfl
    rw [he,one_smul,Functor.map_comp,Functor.map_comp,← radial_eq P false 1,← radial_eq P true 1] at h
    exact h
  · rfl

open P202Specs.RelativeFundamentalClass.Triple P202Specs.SingularChains
open P202.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The triple with middle space T minus x removes the marked point.
Excision then removes the rest of the complement of U. -/
lemma delete_iso {T : Type} [TopologicalSpace T] [T2Space T] (A U : Set T)
    (ha : IsOpen A) (hu : IsOpen U) (x : T) (hx : A ⊆ {x}ᶜ)
    (hU : U ⊆ {x}ᶜ) (hc : ∀ y, y ≠ x → y ∉ A → y ∈ U)
    (k : ℕ) (hz : ∀ j : ℕ, k ≤ j → j ≤ k+1 → IsZero ((H j).obj (localPair T x))) :
    IsIso ((H k).map (tripleInclusion A U)) := by
  let B : Set T := {x}ᶜ
  let K := ordinaryFunctor ℤ ℤ
  have h := P202.RelativeFundamentalClass.Triple.triple_shortExact K hx
  let n : ℤ := k
  have h₀ : IsZero ((tripleSequence K hx).X₃.homology n) := hz k le_rfl (by omega)
  have h₁ : IsZero ((tripleSequence K hx).X₃.homology (n+1)) := by
    have e : n+1 = ((k+1 : ℕ) : ℤ) := by unfold n; omega
    rw [e]
    exact hz _ (by omega) le_rfl
  have it : IsIso ((H k).map (tripleInclusion A B)) := by
    have hm : Mono ((H k).map (tripleInclusion A B)) :=
      (h.homology_exact₁ (n+1) n (by simp)).mono_g (h₁.eq_of_src _ _)
    have he : Epi ((H k).map (tripleInclusion A B)) :=
      (h.homology_exact₂ n).epi_f (h₀.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  let V : Set B := Subtype.val ⁻¹' U
  let C : Set B := (Subtype.val ⁻¹' A)ᶜ
  let j := openSupportInclusion V C
  have ij : IsIso ((H k).map j) := openSupportInclusion_isIso ℤ V
    (hu.preimage continuous_subtype_val) C (ha.preimage continuous_subtype_val).isClosed_compl
    (fun y hy => hc y.val y.property hy) k
  let e : subspacePair A U ≅ supportedPair V (Subtype.val ⁻¹' C) :=
    { hom := ⟨TopCat.ofHom ⟨fun y => ⟨⟨y.val,hU y.property⟩,y.property⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,fun _ hy => not_not.mpr hy⟩
      inv := ⟨TopCat.ofHom ⟨fun y => ⟨y.val.val,y.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ hy => not_not.mp hy⟩
      hom_inv_id := PairMap.ext _ _ rfl
      inv_hom_id := PairMap.ext _ _ rfl }
  let l : supportedPair B C ≅ subspacePair A B :=
    { hom := ⟨𝟙 _,fun _ hy => not_not.mp hy⟩
      inv := ⟨𝟙 _,fun _ hy => not_not.mpr hy⟩
      hom_inv_id := PairMap.ext _ _ rfl
      inv_hom_id := PairMap.ext _ _ rfl }
  rw [show tripleInclusion A U = e.hom ≫ j ≫ l.hom ≫ tripleInclusion A B from PairMap.ext _ _ rfl,
    Functor.map_comp,Functor.map_comp,Functor.map_comp]
  have ie : IsIso ((H k).map e.hom) := ((H k).mapIso e).isIso_hom
  have il : IsIso ((H k).map l.hom) := ((H k).mapIso l).isIso_hom
  infer_instance

lemma local_zero_of_embedding {T W : Type} [TopologicalSpace T] [TopologicalSpace W]
    [T2Space T] [T2Space W] (x : T) (f : T → W) (hf : Topology.IsEmbedding f)
    (hi : f x ∈ interior (range f)) (k : ℕ) :
    IsZero ((H k).obj (localPair T x)) ↔ IsZero ((H k).obj (localPair W (f x))) := by
  let j : localPair T x ⟶ localPair W (f x) :=
    ⟨TopCat.ofHom ⟨f,hf.continuous⟩,fun _ h e => h (hf.injective e)⟩
  have := embedding_local_iso x f hf hi j (fun _ => rfl) k
  exact (asIso ((H k).map j)).isZero_iff

lemma product_vanish (k : ℕ) (hk : k ≠ m+1+(m+1)) :
    IsZero ((H k).obj (localPair (Ball m × Ball m) (center m,center m))) := by
  let f : Ball m × Ball m → E (m+1) × E (m+1) := fun x => (x.1.val,x.2.val)
  have hf : Topology.IsEmbedding f := .prodMap .subtypeVal .subtypeVal
  have hi : f (center m,center m) ∈ interior (range f) := by
    refine mem_interior.mpr ⟨Metric.ball 0 1 ×ˢ Metric.ball 0 1,?_,
      Metric.isOpen_ball.prod Metric.isOpen_ball,by simp [f,Obstruction.center]⟩
    exact fun x hx => ⟨(⟨x.1,Metric.ball_subset_closedBall hx.1⟩,
      ⟨x.2,Metric.ball_subset_closedBall hx.2⟩),rfl⟩
  apply (local_zero_of_embedding _ _ hf hi k).mpr
  let g : E (m+1+m+1) ≃L[ℝ] E (m+1) × E (m+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E,Module.finrank_prod]; omega)
  let e := (coordinateEuclideanHomeomorph (m+1+m+1)).trans g.toHomeomorph
  have hz := (localEuclideanPositive ℤ (m+1+m) k).2 (by omega)
  have he := ((H k).mapIso (localPairIsoOfHomeomorph e (coordinateOrigin _))).isZero_iff.mp hz
  rw [show e (coordinateOrigin _) = f (center m,center m) from g.map_zero] at he
  exact he

def topZero (p : sphere m) := inFrame P (true,0,p) 0

/-- The north frame gives a product of two closed disks embedded as a
neighborhood of the zero vector. Its local dimension is twice the rank. -/
lemma top_vanish (p : sphere m) (k : ℕ) (h : k ≠ m+1+(m+1)) :
    IsZero ((H k).obj (localPair (total R S c) (topZero P p))) := by
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (Ball m) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let q : Rays m × Ball m → Ball m × Ball m := fun z => (polar z.1,z.2)
  let f : Rays m × Ball m → total R S c := fun z => inFrame P (true,z.1) z.2.val
  have cf : Continuous f := inFrame_cont P (continuous_const.prodMk continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
  have sq : Function.Surjective q := by
    rintro ⟨v,w⟩
    obtain ⟨z,rfl⟩ := polar_onto v
    exact ⟨(z,w),rfl⟩
  have hf : Function.FactorsThrough f q := by
    rintro ⟨⟨t,x⟩,v⟩ ⟨⟨u,y⟩,w⟩ he
    obtain ⟨e,rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl|rfl⟩ := polar_fibers e
    · exact frame_pole P x y _
    · rfl
  obtain ⟨g,hg⟩ := descend q ((polar_cont.comp continuous_fst).prodMk continuous_snd) sq f cf hf
  have inj : Function.Injective g := by
    intro v w e
    obtain ⟨⟨⟨t,x⟩,a⟩,rfl⟩ := sq v
    obtain ⟨⟨⟨u,y⟩,b⟩,rfl⟩ := sq w
    rw [hg,hg] at e
    have he := congrArg (fun z : total R S c => z.val.1) e
    obtain ⟨rfl,hxy,_⟩ := (P.charts.fibers true t x true u y).mp he
    rcases hxy with rfl | rfl
    · have ea := (frame_pole P x y a.val).symm.trans e
      have ab : a = b := Subtype.ext ((P.N (true,0,y)).injective
        (congrArg (fun z : total R S c => z.val.2) ea))
      subst b
      exact Prod.ext (Subtype.ext ((zero_smul ℝ x.val).trans (zero_smul ℝ y.val).symm)) rfl
    · have ab : a = b := Subtype.ext ((P.N (true,t,x)).injective
        (congrArg (fun z : total R S c => z.val.2) e))
      subst b
      rfl
  have eq : g (center m,center m) = topZero P p := by
    rw [show (center m,center m) = q ((0,p),center m) from
      Prod.ext (Subtype.ext (zero_smul ℝ p.val).symm) rfl,hg]
    rfl
  let l : Rays m → S.P := fun z => P.charts.point (false,z)
  have cl : Continuous l := P.charts.point.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : g (center m,center m) ∈ interior (range g) := by
    refine mem_interior.mpr ⟨Subtype.val ⁻¹' ((range l)ᶜ ×ˢ Metric.ball 0 1),?_,
      ((isCompact_range cl).isClosed.isOpen_compl.prod Metric.isOpen_ball).preimage
        continuous_subtype_val,?_⟩
    · rintro ⟨⟨y,v⟩,hv⟩ ⟨hy,hv'⟩
      obtain ⟨⟨d,z⟩,rfl⟩ := P.charts.onto y
      cases d
      · exact (hy ⟨z,rfl⟩).elim
      change v.ofLp ∈ normalSpace R S c (P.charts.point (true,z)) at hv
      rw [← P.image] at hv
      obtain ⟨w,hw⟩ := hv
      have ew : P.N (true,z) w = v := congrArg (WithLp.toLp 2) hw
      have hw' : w ∈ Metric.closedBall 0 1 := by
        rw [Metric.mem_closedBall,dist_zero_right,← (P.N (true,z)).norm_map w,ew]
        exact le_of_lt (by simpa using (show v ∈ Metric.ball 0 1 from hv'))
      exact ⟨_,(hg (z,⟨w,hw'⟩)).trans (Subtype.ext (Prod.ext rfl ew))⟩
    · rw [eq]
      constructor
      · rintro ⟨⟨t,x⟩,e⟩
        obtain ⟨rfl,_,he⟩ := (P.charts.fibers false t x true 0 p).mp e
        simp at he
      · change P.N (true,0,p) 0 ∈ Metric.ball 0 1
        simp
  rw [← eq]
  exact (local_zero_of_embedding _ g (g.continuous.isClosedEmbedding inj).isEmbedding hi k).mp
    (product_vanish k h)

/-- Extend the southern frame across the equator using the transition.
Scaling by the northern radius makes it descend continuously at the north pole. -/
lemma frame_read :
    ∃ g : C(S.P,E (m+1) →L[ℝ] E R.b.ambient),
      (∀ t x, g (P.charts.point (false,t,x)) = (P.N (false,t,x)).toContinuousLinearMap) ∧
      ∀ t x, g (P.charts.point (true,t,x)) =
        t.val • ((P.N (true,t,x)).toContinuousLinearMap.comp (op (P.a x).val)) := by
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (z : Cone m) := if z.1 then
      z.2.1.val • ((P.N z).toContinuousLinearMap.comp (op (P.a z.2.2).val))
    else (P.N z).toContinuousLinearMap
  have cn : Continuous fun z => (P.N z).toContinuousLinearMap :=
    continuous_clm_apply.mpr fun v => P.cont.comp (continuous_id.prodMk continuous_const)
  have ca : Continuous fun x => op (P.a x).val :=
    (continuous_induced_rng (f := op) (g := fun x => (P.a x).val)).mp
      (continuous_subtype_val.comp P.a.continuous)
  have cf : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    have h := cn.comp (show Continuous fun z : Rays m => (b,z) from
      continuous_const.prodMk continuous_id)
    cases b
    · exact h
    exact (continuous_subtype_val.comp continuous_fst).smul (h.clm_comp (ca.comp continuous_snd))
  have ec (x : sphere m) : f (true,1,x) = f (false,1,x) := by
    simp only [f,ite_true,Bool.false_eq_true,ite_false,show (1 : I).val = (1 : ℝ) from rfl,one_smul]
    exact ContinuousLinearMap.ext (P.change x)
  have hf : Function.FactorsThrough f P.charts.point := by
    rintro ⟨b,t,x⟩ ⟨d,u,y⟩ h
    obtain ⟨rfl,hx,hd⟩ := (P.charts.fibers _ _ _ _ _ _).mp h
    rcases hd with rfl | rfl
    · obtain rfl := hx.resolve_left one_ne_zero
      cases b <;> cases d <;> first | rfl | exact ec _ | exact (ec _).symm
    rcases hx with rfl | rfl
    · cases b
      · exact congrArg (fun N : Frame (m+1) R.b.ambient => N.toContinuousLinearMap) (P.pole _ x y)
      · simp [f]
    rfl
  obtain ⟨g,hg⟩ := descend _ P.charts.point.continuous P.charts.onto f cf hf
  exact ⟨g,fun t x => hg (false,t,x),fun t x => hg (true,t,x)⟩

open private localIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree

/-- Away from the north pole the adjoint reads a nonzero coordinate on
every nonzero vector. Compose its action with the inverse deletion isomorphism. -/
lemma normalized (p : sphere m) (b : EulerOb.diskH (m+1)) (hb : DiskDegree.Gen b) :
    ∃ F : (H (m+1)).obj (normalPair R S c) →+ ℤ,
      ∀ t, F ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P t) b) = 1 := by
  let U : Set (total R S c) := {z | z.val.1 ≠ northPole P p}
  let A : Set (total R S c) := {z | z.val.2 ≠ 0}
  let j : subspacePair A U ⟶ normalPair R S c := tripleInclusion A U
  have ij : IsIso ((H (m+1)).map j) := by
    apply delete_iso A U (isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const)
      (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const) (topZero P p)
    · rintro _ hv rfl
      exact hv (map_zero _)
    · rintro _ hv rfl
      exact hv rfl
    · intro y hy ha he
      apply hy
      exact Subtype.ext (Prod.ext he ((not_not.mp ha).trans (map_zero _).symm))
    · exact fun k h₁ h₂ => top_vanish P p k (by omega)
  obtain ⟨g,gs,gn⟩ := frame_read P
  let r (z : U) := (g z.val.val.1).adjoint z.val.val.2
  have cr : Continuous r := (ContinuousLinearMap.adjoint.continuous.comp
    (g.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))).clm_apply
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have self (N : Frame (m+1) R.b.ambient) (v : E (m+1)) :
      N.toContinuousLinearMap.adjoint (N v) = v :=
    DFunLike.congr_fun N.adjoint_comp_self v
  have hr : ∀ z : U, z.val.val.2 ≠ 0 → r z ≠ 0 := by
    rintro ⟨⟨⟨y,v⟩,hv⟩,hy⟩ h
    change v ≠ 0 at h
    change (g y).adjoint v ≠ 0
    change y ≠ northPole P p at hy
    obtain ⟨⟨d,t,x⟩,rfl⟩ := P.charts.onto y
    change v.ofLp ∈ normalSpace R S c _ at hv
    rw [← P.image] at hv
    obtain ⟨w,hw⟩ := hv
    have ew : P.N (d,t,x) w = v := congrArg (WithLp.toLp 2) hw
    subst v
    cases d
    · rw [gs,self]
      exact fun e => h (e.symm ▸ map_zero _)
    have ht : t.val ≠ 0 := fun e => hy ((P.charts.fibers _ _ _ _ _ _).mpr
      ⟨Subtype.ext e,Or.inl (Subtype.ext e),Or.inr rfl⟩)
    let u := (iso (P.a x).val).symm w
    have eu : op (P.a x).val u = w := (iso (P.a x).val).apply_symm_apply _
    rw [gn,map_smul,smul_apply,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,self,← eu]
    have e : (op (P.a x).val).adjoint (op (P.a x).val u) = u :=
      DFunLike.congr_fun (iso (P.a x).val).toLinearIsometry.adjoint_comp_self u
    rw [e]
    exact smul_ne_zero ht (fun e => h (by rw [← eu,e,map_zero,map_zero]))
  let l : subspacePair A U ⟶ DiskSpec.punctured (m+1) :=
    ⟨TopCat.ofHom ⟨r,cr⟩,fun z hz => hr z hz⟩
  have hp : P.charts.point (false,0,p) ≠ northPole P p := by
    intro h
    have := ((P.charts.fibers false 0 p true 0 p).mp h).2.2
    simp at this
  let i : DiskSpec.punctured (m+1) ⟶ subspacePair A U :=
    ⟨TopCat.ofHom ⟨fun v => ⟨inFrame P (false,0,p) v,hp⟩,
      (inFrame_cont P continuous_const continuous_id).subtype_mk _⟩,fun _ h => inFrame_ne P _ h⟩
  have il : i ≫ l = 𝟙 _ := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro v
    change (g (P.charts.point (false,0,p))).adjoint (P.N (false,0,p) v) = v
    rw [gs,self]
  let d := DiskSpec.intoLocal (m+1)
  have id' : IsIso ((H (m+1)).map d) := localIso _
  let e : ℤ ≃+ EulerOb.diskH (m+1) :=
    AddEquiv.ofBijective (zmultiplesHom _ b) hb
  let f := inv ((H (m+1)).map j) ≫ (H (m+1)).map l ≫ inv ((H (m+1)).map d)
  refine ⟨e.symm.toAddMonoidHom.comp f.hom.toAddMonoidHom,fun t => ?_⟩
  rw [fiber_eq P p b hb t,← fiber_eq P p b hb (false,0,p)]
  change e.symm (f ((H (m+1)).map (d ≫ i ≫ j) b)) = 1
  have ef : (H (m+1)).map (d ≫ i ≫ j) ≫ f = 𝟙 _ := by
    simp only [f,Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc]
    rw [← Category.assoc ((H (m+1)).map i),← Functor.map_comp,il,CategoryTheory.Functor.map_id,
      Category.id_comp,IsIso.hom_inv_id]
  rw [← ModuleCat.comp_apply,ef]
  apply e.symm_apply_eq.mpr
  exact (one_zsmul b).symm

section Exterior
variable {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ} (D : Patch.Result a L s)

abbrev outside := (innerRegion D 2601)ᶜ

lemma rad_mem (v : E (m+1)) (hv : ‖v‖ ≤ 60) :
    v ∈ (scaledChart D).source := by
  apply (D.chart (cartesian _ v) _).1
  change JointTopology.Kink.radiusSq (cartesian _ v) ≤ 3600
  rw [radius_norm]
  nlinarith [norm_nonneg v]

lemma rad_out (v : E (m+1)) (hv : ‖v‖ ≤ 60) :
    scaledChart D v ∈ outside D ↔ 51 ≤ ‖v‖ := by
  constructor
  · intro h
    by_contra! e
    apply h
    refine ⟨cartesian _ v,?_,rfl⟩
    change JointTopology.Kink.radiusSq (cartesian _ v) < 2601
    rw [radius_norm]
    nlinarith [norm_nonneg v]
  · rintro h ⟨x,hx,eq⟩
    change JointTopology.Kink.radiusSq x < 2601 at hx
    have he : x = cartesian _ v := insert_inj D
      (show JointTopology.Kink.radiusSq x ≤ 3600 by linarith)
      (show JointTopology.Kink.radiusSq (cartesian _ v) ≤ 3600 by rw [radius_norm]; nlinarith) eq
    rw [he,radius_norm] at hx
    nlinarith

lemma retract (D : Patch.Result a L s) :
    ∃ r : S.P → S.P, (∀ y, y ≠ scaledChart D 0 → ContinuousAt r y ∧ r y ∈ outside D) ∧
      ∀ y ∈ outside D, r y = y := by
  classical
  let e := scaledChart D
  let u (v : E (m+1)) := (max 51 ‖v‖ / ‖v‖) • v
  have un (v : E (m+1)) (h : v ≠ 0) : ‖u v‖ = max 51 ‖v‖ := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  let r (y : S.P) := if y ∈ innerRegion D 3600 then e (u (e.symm y)) else y
  have ri (v : E (m+1)) (hv : ‖v‖ < 60) : r (e v) = e (u v) := by
    have hi : e v ∈ innerRegion D 3600 := by
      refine ⟨cartesian _ v,?_,rfl⟩
      change JointTopology.Kink.radiusSq (cartesian _ v) < 3600
      rw [radius_norm]; nlinarith [norm_nonneg v]
    simp only [r,ite_eq_left hi,e.left_inv (rad_mem D v hv.le)]
  have eq (y) (hy : y ∈ outside D) : r y = y := by
    by_cases h : y ∈ innerRegion D 3600
    · obtain ⟨x,hx,rfl⟩ := h
      let v := (cartesian _).symm x
      have hv : ‖v‖ < 60 := by
        have h' : JointTopology.Kink.radiusSq (cartesian _ v) < 3600 := hx
        rw [radius_norm] at h'
        nlinarith
      have hm := (rad_out D v hv.le).mp hy
      change r (e v) = e v
      rw [ri v hv]
      simp only [u,max_eq_right hm,div_self (show ‖v‖ ≠ 0 by linarith),one_smul]
    simp [r,h]
  refine ⟨r,?_,eq⟩
  intro y hy
  by_cases h : y ∈ innerRegion D 3600
  · obtain ⟨x,hx,rfl⟩ := h
    let v := (cartesian _).symm x
    have hv : ‖v‖ < 60 := by
      have h' : JointTopology.Kink.radiusSq (cartesian _ v) < 3600 := hx
      rw [radius_norm] at h'
      nlinarith
    have hn : v ≠ 0 := fun he => hy (congrArg e he)
    have hu : ‖u v‖ ≤ 60 := by rw [un v hn]; exact max_le (by norm_num) hv.le
    change ContinuousAt r (e v) ∧ r (e v) ∈ outside D
    rw [ri v hv]
    refine ⟨?_,(rad_out D _ hu).mpr ((un v hn).symm ▸ le_max_left _ _)⟩
    have cu : ContinuousAt u v := by
      unfold u
      exact ((continuousAt_const.max continuousAt_id.norm).div continuousAt_id.norm (norm_ne_zero_iff.mpr hn)).smul continuousAt_id
    have ce := e.continuousAt_symm (e.map_source (rad_mem D v hv.le))
    have cc : ContinuousAt (fun z => e (u z)) (e.symm (e v)) := by
      rw [e.left_inv (rad_mem D v hv.le)]
      exact (e.continuousAt (rad_mem D _ hu)).comp cu
    apply (cc.comp ce).congr
    filter_upwards [(inner_open D le_rfl).mem_nhds
      (show e v ∈ innerRegion D 3600 from ⟨x,hx,rfl⟩)] with z hz
    exact (ite_eq_left hz).symm
  · have hn : y ∉ closedRegion D 2601 := by
      rintro ⟨x,hx,rfl⟩
      exact h ⟨x,lt_of_le_of_lt hx (by norm_num : (2601 : ℝ) < 3600),rfl⟩
    have ho : ∀ z ∈ collar D, z ∈ outside D := by
      rintro z hz ⟨x,hx,rfl⟩
      exact hz ⟨x,le_of_lt (show Kink.radiusSq x < 2601 from hx),rfl⟩
    rw [eq y (ho y hn)]
    refine ⟨continuousAt_id.congr ?_,ho y hn⟩
    filter_upwards [(region_closed D (by norm_num : (2601:ℝ) ≤ 3600)).isOpen_compl.mem_nhds hn]
      with z hz
    exact (eq z (ho _ hz)).symm

/-- Contract in stereographic coordinates and push the punctured patch
back out to radius 51. -/
lemma contract (p : sphere m) :
    ∃ (q : outside D) (f : C(I × outside D, outside D)),
      (∀ y, f (0,y) = y) ∧ ∀ y, f (1,y) = q := by
  let v := (51 : ℝ) • p.val
  have hv : ‖v‖ = 51 := by simp [v,norm_smul,norm_eq_of_mem_sphere]
  let q : outside D := ⟨scaledChart D v,(rad_out D v (by linarith)).mpr hv.ge⟩
  let o := scaledChart D 0
  have ne (x : outside D) : x.val ≠ o := by
    intro h
    have he : o ∈ outside D := h ▸ x.property
    have := (rad_out D 0 (by simp)).mp he
    norm_num at this
  let F := roundSphere S
  have hn : ‖(F o).val‖ = 1 := mem_sphere_zero_iff_norm.mp (F o).property
  let e := (stereographic hn).symm.transHomeomorph F.symm
  have src : e.source = univ := stereographic_target hn
  have mem (y : S.P) : y ∈ e.target ↔ y ≠ o := by
    change F.symm.symm y ∈ (stereographic hn).source ↔ _
    rw [stereographic_source]
    exact not_congr F.injective.eq_iff
  have em (x : outside D) := (mem x.val).mpr (ne x)
  let g (z : I × outside D) := (1-z.1.val) • e.symm z.2.val + z.1.val • e.symm q.val
  have cg : Continuous g := by
    have ce : Continuous fun x : outside D => e.symm x.val :=
      continuous_iff_continuousAt.mpr fun x => (e.continuousAt_symm (em x)).comp
        continuous_subtype_val.continuousAt
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (ce.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  obtain ⟨r,hr,eq⟩ := retract D
  have hg (z) : g z ∈ e.source := src.symm ▸ mem_univ _
  have h (z) := hr _ ((mem _).mp (e.map_source (hg z)))
  have ch : Continuous fun z => r (e (g z)) := continuous_iff_continuousAt.mpr fun z =>
    (h z).1.comp (f := fun z => e (g z)) ((e.continuousAt (hg z)).comp cg.continuousAt)
  refine ⟨q,⟨fun z => ⟨_,(h z).2⟩,ch.subtype_mk _⟩,?_,?_⟩
  · intro y
    apply Subtype.ext
    change r (e (g (0,y))) = y.val
    simp [g,e.right_inv (em y),eq _ y.property]
  · intro y
    apply Subtype.ext
    change r (e (g (1,y))) = q.val
    simp [g,e.right_inv (em q),eq _ q.property]

end Exterior

section Moving
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
  (T : C(X,E d →L[ℝ] E d))

def movingPair : Pair.{0} :=
  ⟨TopCat.of {z : X × E d // T z.1 z.2 = z.2},{z | z.val.2 ≠ 0}⟩

/-- Subdivide time so the projections vary by less than one in operator
norm on each interval, uniformly over the compact base. Each step projects
the previous vector and hence preserves nonvanishing throughout the homotopy. -/
lemma move_to_point (q : X) (f : C(I × X,X)) (h₀ : ∀ y, f (0,y) = y)
    (h₁ : ∀ y, f (1,y) = q) (ht : ∀ y v, T y (T y v) = T y v) (k : ℕ) :
    ∃ l : movingPair T ⟶ movingPair T, (H k).map l = 𝟙 _ ∧
      ∀ z, (l.map z).val.1 = q := by
  let g := (T.comp f).curry
  let U (i : I) := g ⁻¹' Metric.ball (g i) (1/2)
  obtain ⟨t,h0,mon,⟨n,hn⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := U) (fun _ => Metric.isOpen_ball.preimage g.continuous)
    (fun i _ => mem_iUnion.mpr ⟨i,Metric.mem_ball_self (by norm_num)⟩)
  let Y := (movingPair T).space
  have aux (j : ℕ) : ∃ l : movingPair T ⟶ movingPair T, (H k).map l = 𝟙 _ ∧
      ∀ z : Y, (l.map z).val.1 = f (t j,z.val.1) := by
    induction j with
    | zero =>
      exact ⟨𝟙 _,CategoryTheory.Functor.map_id _ _,fun z => by rw [h0,h₀]; rfl⟩
    | succ j ih =>
      obtain ⟨l,hl,el⟩ := ih
      obtain ⟨i,hi⟩ := sub j
      let b := Icc.convexComb (t j) (t (j+1))
      have cb : Continuous b := by unfold b Icc.convexComb; fun_prop
      let x (u : I) (z : Y) := f (b u,z.val.1)
      let v (z : Y) := (l.map z).val.2
      have ev (z : Y) : T (x 0 z) (v z) = v z := by
        have e : T (l.map z).val.1 (v z) = v z := (l.map z).property
        rw [el] at e
        simpa only [x,b,Icc.convexComb_zero] using e
      let w (u : I) (z : Y) : Y := ⟨(x u z,T (x u z) (v z)),ht _ _⟩
      have cw : Continuous fun z : I × Y => w z.1 z.2 := by
        have cx : Continuous fun z : I × Y => x z.1 z.2 := f.continuous.comp
          ((cb.comp continuous_fst).prodMk (continuous_fst.comp
            (continuous_subtype_val.comp continuous_snd)))
        have cv : Continuous v := continuous_snd.comp
          (continuous_subtype_val.comp l.map.hom.continuous)
        exact (cx.prodMk ((T.continuous.comp cx).clm_apply (cv.comp continuous_snd))).subtype_mk _
      have hw (u : I) (z : Y) (hz : z ∈ (movingPair T).subspace) :
          w u z ∈ (movingPair T).subspace := by
        have hne : v z ≠ 0 := l.mapsTo hz
        have hu (s : I) : dist (g (b s)) (g i) < 1/2 :=
          hi ⟨Icc.le_convexComb (mon (Nat.le_succ j)) s,Icc.convexComb_le (mon (Nat.le_succ j)) s⟩
        have hd : ‖T (x 0 z) - T (x u z)‖ < 1 := by
          rw [← dist_eq_norm]
          apply lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
            (f := g (b 0)) (g := g (b u)) z.val.1)
          linarith [dist_triangle_right (g (b 0)) (g (b u)) (g i),hu 0,hu u]
        intro he
        change T (x u z) (v z) = 0 at he
        have hb := (T (x 0 z) - T (x u z)).le_opNorm (v z)
        rw [sub_apply,ev,he,sub_zero] at hb
        nlinarith [norm_pos_iff.mpr hne]
      let l' : movingPair T ⟶ movingPair T :=
        ⟨TopCat.ofHom ⟨w 1,cw.comp (continuous_const.prodMk continuous_id)⟩,fun _ h => hw _ _ h⟩
      have hh : P202Specs.PrismHomotopy.PairHomotopy l l' := by
        refine ⟨{ toFun := fun z => w z.1 z.2
                  continuous_toFun := cw
                  map_zero_left := ?_
                  map_one_left := fun _ => rfl },fun u z => hw u z.val z.property⟩
        intro z
        apply Subtype.ext
        exact Prod.ext (by change x 0 z = _; simp only [x,b,Icc.convexComb_zero,el]) (ev z)
      refine ⟨l',((P202.PrismHomotopy.relativeHomology ℤ ℤ hh k).1).symm.trans hl,?_⟩
      intro z
      change f (b 1,z.val.1) = _
      rw [show b 1 = _ from Icc.convexComb_one _ _]
  obtain ⟨l,hl,el⟩ := aux n
  exact ⟨l,hl,fun z => by rw [el,hn n le_rfl,h₁]⟩
end Moving

section Comparison
variable {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ} (D : Patch.Result a L s)
  (P₀ : Presentation R S (a i) hk) (B : Presentation R S D.b hk)

lemma same (x : outside D) :
    normalSpace R S D.b x.val = normalSpace R S (a i) x.val := by
  apply unchanged D
  rintro ⟨z,hz,e⟩
  exact x.property ⟨z,lt_of_le_of_lt hz (by norm_num : (36:ℝ) < 2601),e⟩

lemma coordinates_of_frame (t : Cone m) (v : E R.b.ambient)
    (hv : v.ofLp ∈ normalSpace R S c (P.charts.point t)) :
    P.N t ((P.N t).toContinuousLinearMap.adjoint v) = v := by
  rw [← P.image] at hv
  obtain ⟨w,hw⟩ := hv
  have e : P.N t w = v := congrArg (WithLp.toLp 2) hw
  subst v
  exact congrArg (P.N t) (DFunLike.congr_fun (P.N t).adjoint_comp_self w)

lemma transition (q : outside D) (t u : Cone m) (ht : P₀.charts.point t = q.val)
    (hu : B.charts.point u = q.val) :
    ∃ e : E (m+1) ≃L[ℝ] E (m+1), ∀ v, B.N u (e v) = P₀.N t v := by
  let f := (B.N u).toContinuousLinearMap.adjoint.comp (P₀.N t).toContinuousLinearMap
  have h (v) : B.N u (f v) = P₀.N t v := by
    apply coordinates_of_frame
    rw [hu,same D q,← ht,← P₀.image]
    exact ⟨v,rfl⟩
  have bi : Function.Bijective f := by
    have inj : Function.Injective f := by
      intro v w e
      exact (P₀.N t).injective (by rw [← h,← h w,e])
    exact ⟨inj,LinearMap.surjective_of_injective (f := f.toLinearMap) inj⟩
  exact ⟨(LinearEquiv.ofBijective f.toLinearMap bi).toContinuousLinearEquiv,h⟩

/-- Both inclusions factor on homology through the same map to a single
fiber, with a linear coordinate change between its two frames. -/
lemma exterior (p : sphere m) :
    ∃ (t u : Cone m) (e : E (m+1) ≃L[ℝ] E (m+1))
      (r : commonPair D ⟶ DiskSpec.punctured (m+1)),
      (H (m+1)).map (oldInclusion D) = (H (m+1)).map (r ≫ fiber P₀ t) ∧
      (H (m+1)).map (newInclusion D) =
        (H (m+1)).map (r ≫ LinearSignSpec.induced e ≫ fiber B u) := by
  let : CompactSpace S.P := S.closed.1
  let : CompactSpace (outside D) := isCompact_iff_compactSpace.mp
    (inner_open D (by norm_num : (2601:ℝ) ≤ 3600)).isClosed_compl.isCompact
  let T : C(outside D,E R.b.ambient →L[ℝ] E R.b.ambient) :=
    ⟨fun x => project R S (a i) x.val,(project_cont P₀).comp continuous_subtype_val⟩
  have fix (x : outside D) (v : E R.b.ambient) :
      T x v = v ↔ v.ofLp ∈ normalSpace R S (a i) x.val :=
    Submodule.starProjection_eq_self_iff.trans (plane_iff R S (a i) x.val v)
  obtain ⟨q,f,h0,h1⟩ := contract D p
  obtain ⟨l,hl,el⟩ := move_to_point T q f h0 h1
    (fun x v => (fix x _).mpr (project_mem R S (a i) x.val v)) (m+1)
  obtain ⟨t,ht⟩ := P₀.charts.onto q.val
  obtain ⟨u,hu⟩ := B.charts.onto q.val
  obtain ⟨e,he⟩ := transition D P₀ B q t u ht hu
  let Y := (movingPair T).space
  let W := (commonPair D).space
  have ho (z : W) : z.val.val.1 ∈ outside D := by
    rintro ⟨x,hx,h⟩
    exact z.property ⟨x,le_of_lt (show Kink.radiusSq x < 2601 from hx),h⟩
  let b : commonPair D ⟶ movingPair T :=
    ⟨TopCat.ofHom ⟨fun z => ⟨(⟨z.val.val.1,ho z⟩,z.val.val.2),
      (fix _ _).mpr z.val.property⟩,
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩,
        fun _ h => h⟩
  have cv : Continuous (fun z : Y => (z.val.1.val,z.val.2)) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  let j : movingPair T ⟶ normalPair R S (a i) :=
    ⟨TopCat.ofHom ⟨fun z => ⟨(z.val.1.val,z.val.2),(fix _ _).mp z.property⟩,
      cv.subtype_mk _⟩,fun _ h => h⟩
  have hj (z : Y) : (z.val.1.val,z.val.2) ∈ total R S D.b := by
    change z.val.2.ofLp ∈ normalSpace R S D.b z.val.1.val
    rw [same D z.val.1]
    exact (fix _ _).mp z.property
  let j' : movingPair T ⟶ normalPair R S D.b :=
    ⟨TopCat.ofHom ⟨fun z => ⟨(z.val.1.val,z.val.2),hj z⟩,cv.subtype_mk hj⟩,fun _ h => h⟩
  let v (z : Y) := (l.map z).val.2
  let d := (P₀.N t).toContinuousLinearMap.adjoint
  have ev (z : Y) : P₀.N t (d (v z)) = v z := by
    apply coordinates_of_frame
    rw [ht,← el z]
    exact (fix _ _).mp (l.map z).property
  let r : movingPair T ⟶ DiskSpec.punctured (m+1) :=
    ⟨TopCat.ofHom ⟨fun z => d (v z),d.continuous.comp
      (continuous_snd.comp (continuous_subtype_val.comp l.map.hom.continuous))⟩,by
        intro z hz hv
        change d (v z) = 0 at hv
        apply l.mapsTo hz
        change v z = 0
        exact (ev z).symm.trans (by rw [hv,map_zero])⟩
  have ea : l ≫ j = r ≫ fiber P₀ t := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro z
    exact Subtype.ext (Prod.ext ((congrArg Subtype.val (el z)).trans ht.symm) (ev z).symm)
  have eb : l ≫ j' = r ≫ LinearSignSpec.induced e ≫ fiber B u := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro z
    exact Subtype.ext (Prod.ext ((congrArg Subtype.val (el z)).trans hu.symm)
      ((he _).trans (ev z)).symm)
  refine ⟨t,u,e,b ≫ r,?_,?_⟩
  · rw [show oldInclusion D = b ≫ j from PairMap.ext _ _ rfl,Category.assoc,← ea,
      Functor.map_comp,Functor.map_comp,Functor.map_comp,hl,Category.id_comp]
  · rw [show newInclusion D = b ≫ j' from PairMap.ext _ _ rfl,Category.assoc,← eb,
      Functor.map_comp,Functor.map_comp,Functor.map_comp,hl,Category.id_comp]

end Comparison
end Evaluation

open private localIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree

theorem evaluation : Spec.evaluation := by
  intro m hk _ Z A R S n a _ i P p L b hb s _ D B
  obtain ⟨F,hF⟩ := Evaluation.normalized P p b hb.1
  obtain ⟨G,hG⟩ := Evaluation.normalized B p b hb.1
  obtain ⟨t,u,e,r,h₁,h₂⟩ := Evaluation.exterior D P B p
  let δ := LinearSignSpec.sign e
  have hd : δ = 1 ∨ δ = -1 := by unfold δ LinearSignSpec.sign; split <;> simp
  refine ⟨F,δ • G,δ,hd,hF,fun z => ?_,fun w => ?_⟩
  · rw [AddMonoidHom.smul_apply,hG,smul_eq_mul,mul_one]
  let l := LinearSignSpec.induced e ≫ fiber B u
  have ch := fiber_change (by omega) (fiber B u) l e (fun _ => rfl) b hb.1
  let j := DiskSpec.intoLocal (m+1)
  have ij : IsIso ((H (m+1)).map j) := localIso _
  have gen : DiskDegree.Gen ((H (m+1)).map j b) := by
    let E := (asIso ((H (m+1)).map j)).toLinearEquiv
    have hh := E.bijective.comp hb.1
    simp only [Function.comp_def,map_zsmul] at hh
    exact hh
  obtain ⟨d,hd'⟩ := gen.2 ((H (m+1)).map r w)
  change d • (H (m+1)).map j b = _ at hd'
  rw [h₁,h₂,Functor.map_comp,Functor.map_comp _ r,ModuleCat.comp_apply,ModuleCat.comp_apply,
    ← hd']
  simp only [map_zsmul]
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp]
  change d • F ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P t) b) =
    d • (δ • G) ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ l) b)
  rw [AddMonoidHom.smul_apply,ch,map_zsmul,hF,hG]
  change d • (1:ℤ) = d • (δ • (δ • (1:ℤ)))
  rcases hd with h|h <;> simp [h]

end IndexGeometry.TOP08.EvenKinkDegree
