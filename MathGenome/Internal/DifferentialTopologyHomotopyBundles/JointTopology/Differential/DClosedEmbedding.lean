import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DClosedEmbedding
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_10_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DProperDouble
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Differential
open SmoothManifolds RegularLevelData PairData DoubleData Set Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
variable {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold m a M} {T : Ambient m} {f : M → Euclidean (m+m)}

open FiniteRegularityData DifferentialData
private theorem rangeInTarget (hf : IsSmooth S T f) (x : M) (z : Euclidean (m+m))
    (hz : z = f x) (d : ModelChart (m+m) .euclidean (Euclidean (m+m)))
    (hd : d ∈ T.smoothStructure.val) (hz' : z ∈ d.source) (hid : ∀ y, (d y).val = y)
    (D : TangentData.TangentSpace T z ≃ₗ[ℝ] Euclidean (m+m))
    (hD : IsChartCoordinates T z d D)
    (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) :
    ∃ L, AtValue S T f x z L ∧ LinearMap.range L =
      (LinearMap.range (coordinateDerivative c f x).toLinearMap).map D.symm.toLinearMap := by
  subst z
  obtain ⟨E,hE⟩ := FiniteRegularity.exists_smooth_chart_coordinates S x c hc hx
  have hL := differential_spec S T f hf x
  refine ⟨_,⟨rfl,hL⟩,?_⟩
  have H := FiniteRegularity.smooth_jacobian_coordinateDerivative S T f hf x _ hL
    c d hc hd hx hz' E D hE hD
  simp only [FiniteRegularityData.chartDerivative,hid] at H
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,⟨E v,(H v).symm⟩,D.symm_apply_apply _⟩
  · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩ := E.surjective v
    exact ⟨w, D.injective ((H w).trans (D.apply_symm_apply _).symm)⟩

private def Generic (S : Manifold m a M) (T : Ambient m) (f : M → Euclidean (m+m)) :=
  IsSmoothImmersion S T f ∧ (Bad f).Finite ∧ TripleFree f ∧
  ∀ x y, DoublePair f x y → TransverseDouble S T f x y

private theorem start (hS : IsClosedManifold S) (hm : 3 ≤ m) :
    ∃ T : Ambient m, HasStandardEuclideanChart T ∧ ∃ f, Generic S T f := by
  let P (n : ℕ) := ∃ T : Manifold n .euclidean (Euclidean n), HasStandardEuclideanChart T ∧
    ∃ g : SmoothMaps S T, IsSmoothImmersion S T g.val ∧ TripleFree g.val ∧
      Set.Finite {p : M × M | DoublePair g.val p.1 p.2} ∧
      ∀ x y, DoublePair g.val x y →
      ∀ c ∈ S.smoothStructure.val, x ∈ c.source →
      ∀ d ∈ S.smoothStructure.val, y ∈ d.source →
      IsCompl (LinearMap.range (coordinateDerivative c g.val x).toLinearMap)
        (LinearMap.range (coordinateDerivative d g.val y).toLinearMap)
  have h : P (m+m) := by
    rw [← two_mul]
    exact (transverseDoublePoints (by omega) S hS).1
  obtain ⟨T,ht,g,hi,tf,fin,tr⟩ := h
  refine ⟨T,ht,g.val,hi,?_,tf,?_⟩
  · exact (fin.image Prod.fst).subset (by
      rintro x ⟨y,h⟩
      exact ⟨(x,y),h,rfl⟩)
  intro x y h
  obtain ⟨d,hd,hu,hid⟩ := ht
  have hz : g.val x ∈ d.source := by rw [hu]; trivial
  obtain ⟨D,hD⟩ := FiniteRegularity.exists_smooth_chart_coordinates T _ d hd hz
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨e,he,hy⟩ := S.smoothStructure.property.1.1 y
  obtain ⟨A,hA,rA⟩ := rangeInTarget hi.1 x _ rfl d hd hz hid D hD c hc hx
  obtain ⟨B,hB,rB⟩ := rangeInTarget hi.1 y _ h.2 d hd hz hid D hD e he hy
  refine ⟨h,A,B,hA,hB,?_⟩
  rw [rA,rB]
  exact Submodule.isCompl_map D.symm (tr x y h c hc hx e he hy)

private def Adds (S : Manifold m a M) (T : Ambient m) (f g : M → Euclidean (m+m))
    (u v : M) : Prop :=
  Generic S T g ∧ DoublePair g u v ∧ u ∉ Bad f ∧ v ∉ Bad f ∧
  (∀ x ∈ Bad f, g =ᶠ[𝓝 x] f) ∧
  ∀ x y, DoublePair g x y ↔ DoublePair f x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private def Alternatives (S : Manifold m a M) (T : Ambient m) (f : M → Euclidean (m+m)) :=
  ∃ u v g h, Adds S T f g u v ∧ Adds S T f h u v ∧
    ∀ (o : DetData.SmoothOrientation S) (t : DetData.SmoothOrientation T),
      ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ HasOrderedSign o t g u v s ∧ HasOrderedSign o t h u v (-s)

open private signs from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_10_A1

private theorem reduce [ConnectedSpace M] (hS : IsClosedManifold S) (hm : 3 ≤ m)
    (ht : HasStandardEuclideanChart T) (hf : Generic S T f) (alt : Alternatives S T f)
    {p r : M} (pr : DoublePair f p r) :
    ∃ F, Generic S T F ∧ Bad F ⊂ Bad f := by
  have bp : p ∈ Bad f := ⟨r,pr⟩
  have br : r ∈ Bad f := ⟨p,pr.1.symm,pr.2.symm⟩
  obtain ⟨u,v,g,h,G,H,sg⟩ := alt
  suffices ∃ k, Adds S T f k u v ∧ (Odd m ∨ (¬ Nonempty (DetData.SmoothOrientation S)) ∨
      (Even m ∧ ∃ (o : DetData.SmoothOrientation S) (t : DetData.SmoothOrientation T) (s : ℝ),
        HasOrderedSign o t k p r s ∧ HasOrderedSign o t k u v (-s))) by
    obtain ⟨k,⟨⟨ik,fk,tk,tk'⟩,uv,nu,nv,_,pairs⟩,ok⟩ := this
    have ne : k p ≠ k u := by
      intro e
      have pu : p ≠ u := fun he => nu (he ▸ bp)
      rcases (pairs p u).mp ⟨pu,e⟩ with old|a|b
      · exact nu ⟨p,pu.symm,old.2.symm⟩
      · exact pu a.1
      · exact nv (b.1 ▸ bp)
    obtain ⟨F,iF,fF,tF,pF,tr⟩ := ClosedPair.cancel S T hS hm ht k ik fk tk tk'
      p r u v ((pairs p r).mpr (.inl pr)) uv ne ok
    refine ⟨F,⟨iF,fF,tF,fun x y d => (tr x y d).2.2.1⟩,?_,?_⟩
    · rintro x ⟨y,d⟩
      obtain ⟨d',_,e⟩ := (pF x y).mp d
      rcases (pairs x y).mp d' with old|a|b
      · exact ⟨y,old⟩
      · exact (e (congrArg k a.1)).elim
      · exact (e ((congrArg k b.1).trans uv.2.symm)).elim
    · intro sub
      obtain ⟨y,d⟩ := sub bp
      exact ((pF p y).mp d).2.1 rfl
  by_cases he : Even m
  · by_cases ho : Nonempty (DetData.SmoothOrientation S)
    · obtain ⟨o⟩ := ho
      obtain ⟨t⟩ := DPairArcs.euclideanOrientation T ht
      let x : OrientationCoverData.Space S := ⟨p,o.val p⟩
      let y : OrientationCoverData.Space S := ⟨r,o.val r⟩
      obtain ⟨s,hs⟩ := DPairArcs.signExists (x := x) (y := y) hm t (hf.2.2.2 p r pr)
      have vs := DPairArcs.signValues hs
      have old : HasOrderedSign o t f p r s := hs
      obtain ⟨b,vb,gb,hb⟩ := sg o t
      by_cases eq : b = -s
      · rw [eq] at gb
        exact ⟨g,G,.inr (.inr ⟨he,o,t,s,signs (G.2.2.2.2.1 p bp).symm
          (G.2.2.2.2.1 r br).symm old,gb⟩)⟩
      have eq' : b = s := by rcases vs with rfl|rfl <;> rcases vb with rfl|rfl <;> norm_num at *
      rw [eq'] at hb
      exact ⟨h,H,.inr (.inr ⟨he,o,t,s,signs (H.2.2.2.2.1 p bp).symm
        (H.2.2.2.2.1 r br).symm old,hb⟩)⟩
    exact ⟨g,G,.inr (.inl ho)⟩
  exact ⟨g,G,.inl (Nat.not_even_iff_odd.mp he)⟩

private theorem descend {f : M → Euclidean (m+m)} [ConnectedSpace M] (hS : IsClosedManifold S) (hm : 3 ≤ m)
    (ht : HasStandardEuclideanChart T)
    (insertPair : ∀ g, Generic S T g → (Bad g).Nonempty → Alternatives S T g)
    (hf : Generic S T f) : ∃ F, IsSmoothEmbedding S T F := by
  let := hS.1
  by_cases b : (Bad f).Nonempty
  · obtain ⟨p,r,pr⟩ := b
    obtain ⟨g,hg,lt⟩ := reduce hS hm ht hf (insertPair f hf ⟨p,r,pr⟩) pr
    exact descend hS hm ht insertPair hg
  exact ⟨f,WeakWhitney.compactEmbedding S T f hf.1
    (fun x y e => Classical.byContradiction fun ne => b ⟨x,y,ne,e⟩)⟩
termination_by (Bad f).ncard
decreasing_by exact ncard_lt_ncard lt hf.2.1

open Module Kink
open scoped ContDiff
private def both (G : X m → Y m) (i j : X m) :=
  (fderiv ℝ G i).toLinearMap.coprod (fderiv ℝ G j).toLinearMap

private def std (m : ℕ) := (Pi.basisFun ℝ (Fin m)).prod (Pi.basisFun ℝ (Fin m))

private theorem joinMatrix (G : X m → Y m) (i j : X m) :
    LinearMap.toMatrix (std m) (std m) (both G i j) = joinFrames (frame G i) (frame G j) := by
  ext k l
  cases k <;> cases l <;> simp [std,both,LinearMap.toMatrix_apply,LinearMap.coprod_apply,
    frame,joinFrames,Pi.basisFun_apply]

private theorem full (G : X m → Y m) (i j : X m)
    (hn : (joinFrames (frame G i) (frame G j)).det ≠ 0) :
    Function.Bijective (both G i j) := by
  rw [← joinMatrix,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    LinearMap.isUnit_toMatrix_iff,Module.End.isUnit_iff] at hn
  exact hn

private theorem complementary {V W Z : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (A : V →ₗ[ℝ] Z) (B : W →ₗ[ℝ] Z) (inj : Function.Bijective (A.coprod B)) :
    IsCompl (LinearMap.range A) (LinearMap.range B) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have eq : (x,(0 : W)) = (0,y) := inj.1 (by simp [LinearMap.coprod_apply,e])
    rw [show x = 0 from congrArg Prod.fst eq,map_zero]
  · rw [codisjoint_iff,← LinearMap.range_coprod]
    exact LinearMap.range_eq_top.mpr inj.2

private theorem signProduct (x y : ℝ) : Real.sign (x*y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with h|h|h <;> rcases lt_trichotomy y 0 with k|k|k
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg h k),Real.sign_of_neg h,Real.sign_of_neg k];norm_num
  · simp [k]
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h k),Real.sign_of_neg h,Real.sign_of_pos k];norm_num
  · simp [h]
  · simp [h]
  · simp [h]
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg h k),Real.sign_of_pos h,Real.sign_of_neg k];norm_num
  · simp [k]
  · rw [Real.sign_of_pos (mul_pos h k),Real.sign_of_pos h,Real.sign_of_pos k];norm_num

private theorem factor {V W Z : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (A : V →ₗ[ℝ] Z) (B : W →ₗ[ℝ] Z) (E : (V × W) ≃ₗ[ℝ] Y m) (L : Y m ≃ₗ[ℝ] Z)
    (p : Basis (Fin m) ℝ V) (q : Basis (Fin m) ℝ W) (b : Basis (Fin m ⊕ Fin m) ℝ Z)
    (G : X m → Y m) (i j : X m)
    (eq : A.coprod B = L.toLinearMap.comp ((both G i j).comp E.toLinearMap)) :
    orderedSign (LinearMap.toMatrix p b A) (LinearMap.toMatrix q b B) =
      Real.sign (LinearMap.toMatrix (std m) b L.toLinearMap).det *
      orderedSign (frame G i) (frame G j) *
      Real.sign (LinearMap.toMatrix (p.prod q) (std m) E.toLinearMap).det := by
  have J : joinFrames (LinearMap.toMatrix p b A) (LinearMap.toMatrix q b B) =
      LinearMap.toMatrix (p.prod q) b (A.coprod B) := by
    ext i j
    cases j <;> simp [joinFrames,LinearMap.toMatrix_apply,LinearMap.coprod_apply]
  unfold orderedSign
  rw [J,eq,LinearMap.toMatrix_comp _ (std m),LinearMap.toMatrix_comp _ (std m),
    joinMatrix,Matrix.det_mul,Matrix.det_mul,signProduct,signProduct,mul_assoc]

local notation "Tan" => TangentData.TangentSpace
private def Realizes (S : Manifold m a M) (T : Ambient m) (g : M → Euclidean (m+m))
    (u v : M) (z : Euclidean (m+m)) (E : (Tan S u × Tan S v) ≃ₗ[ℝ] Y m)
    (L : Y m ≃ₗ[ℝ] Tan T z) (G : X m → Y m) (i j : X m) :=
  ∃ (A : Tan S u →ₗ[ℝ] Tan T z) (B : Tan S v →ₗ[ℝ] Tan T z),
    AtValue S T g u z A ∧ AtValue S T g v z B ∧
    A.coprod B = L.toLinearMap.comp ((both G i j).comp E.toLinearMap)

private theorem realizeConsequences {g : M → Euclidean (m+m)}
    {u v : M} {z : Euclidean (m+m)} {E : (Tan S u × Tan S v) ≃ₗ[ℝ] Y m}
    {L : Y m ≃ₗ[ℝ] Tan T z} {G : X m → Y m} {i j : X m}
    (dp : DoublePair g u v) (r : Realizes S T g u v z E L G i j)
    (hn : (joinFrames (frame G i) (frame G j)).det ≠ 0) :
    TransverseDouble S T g u v ∧ TransverseDouble S T g v u ∧
    ∀ (o : DetData.SmoothOrientation S) (t : DetData.SmoothOrientation T)
      (p : Basis (Fin m) ℝ (Tan S u)) (q : Basis (Fin m) ℝ (Tan S v))
      (b : Basis (Fin (m+m)) ℝ (Tan T z)),
      OrientationData.IsPositive (o.val u) (exteriorPower.ιMulti ℝ m p) →
      OrientationData.IsPositive (o.val v) (exteriorPower.ιMulti ℝ m q) →
      OrientationData.IsPositive (t.val z) (exteriorPower.ιMulti ℝ (m+m) b) →
      HasOrderedSign o t g u v
        (Real.sign (LinearMap.toMatrix (std m) (b.reindex finSumFinEquiv.symm) L.toLinearMap).det *
        orderedSign (frame G i) (frame G j) *
        Real.sign (LinearMap.toMatrix (p.prod q) (std m) E.toLinearMap).det) := by
  obtain ⟨A,B,ha,hb,e⟩ := r
  have hc := complementary (V := Tan S u) (W := Tan S v) (Z := Tan T z) A B (by
    rw [e]
    exact L.bijective.comp ((full G i j hn).comp E.bijective))
  refine ⟨⟨dp,?_⟩,⟨⟨dp.1.symm,dp.2.symm⟩,?_⟩,?_⟩
  · rw [← ha.choose]
    exact ⟨A,B,ha,hb,hc⟩
  · rw [← hb.choose]
    exact ⟨B,A,hb,ha,hc.symm⟩
  · have hz := ha.choose
    subst z
    intro o t p q b hp hq hpos
    have fac := @factor m (Tan S u) (Tan S v) (Tan T (g u)) _ _ _ _ _ _ A B E L p q (b.reindex finSumFinEquiv.symm) G i j e
    exact ⟨dp,A,B,p,q,b,ha,hb,hc,hp,hq,hpos,fac⟩

private def LocalForm (S : Manifold m a M) (g : M → Euclidean (m+m)) (x : M) :=
  ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧ ∃ G : X m → Euclidean (m+m),
    (∀ᶠ y in 𝓝 (c x).val, ContDiffAt ℝ ∞ G y) ∧
    Function.Injective (fderiv ℝ G (c x).val) ∧
    (fun p => G (c p).val) =ᶠ[𝓝 x] g

private theorem chartForm (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val) (x : M) (hx : x ∈ c.source) :
    ∃ G : X m → Euclidean (m+m), (∀ᶠ y in 𝓝 (c x).val, ContDiffAt ℝ ∞ G y) ∧
    Function.Injective (fderiv ℝ G (c x).val) ∧ (fun p => G (c p).val) =ᶠ[𝓝 x] f := by
  obtain ⟨d,hd,hu,hid⟩ := ht
  have hy : f x ∈ d.source := by rw [hu]; trivial
  obtain ⟨U,ho,hU,G,hG,e⟩ := (hf.1 x).2 c hc d hd hx hy
  have hj := (MapClasses.chart_invariants S T f (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hf.1)
    x c d hc hd hx hy).2.1.mp (hf.2 x)
  have he : FiniteRegularityData.chartDerivative c d f x = fderiv ℝ G (c x).val :=
    FiniteRegularity.coordinateDerivative_eq c _ x hx _
      ⟨G,((hG.contDiffAt (ho.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt,e⟩
  rw [he] at hj
  simp only [hid] at e
  exact ⟨G,(ho.eventually_mem hU).mono fun y h => hG.contDiffAt (ho.mem_nhds h),hj,e⟩

private theorem ofLocal (ht : HasStandardEuclideanChart T) (h : ∀ x, LocalForm S f x) :
    IsSmoothImmersion S T f := by
  obtain ⟨d,hd,hu,hid⟩ := ht
  have hy (x) : f x ∈ d.source := by rw [hu]; trivial
  have hs : IsSmooth S T f := by
    intro x
    obtain ⟨c,hc,hx,G,hG,_,e⟩ := h x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 f x).mpr
    refine ⟨?_,c,hc,d,hd,hx,hy x,?_⟩
    · have cc : ContinuousAt (fun y => (c y).val) x := continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
      exact (hG.self_of_nhds.continuousAt.comp (f := fun y => (c y).val)
        cc).congr e
    · obtain ⟨U,hs,ho,hU⟩ := mem_nhds_iff.mp hG
      refine ⟨U,ho,hU,G,fun y h => (show ContDiffAt ℝ ∞ G y from hs h).contDiffWithinAt,?_⟩
      simpa only [hid] using e
  refine ⟨hs,?_⟩
  intro x
  obtain ⟨c,hc,hx,G,hG,hi,e⟩ := h x
  apply (MapClasses.chart_invariants S T f (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hs)
    x c d hc hd hx (hy x)).2.1.mpr
  have he : FiniteRegularityData.chartDerivative c d f x = fderiv ℝ G (c x).val :=
    FiniteRegularity.coordinateDerivative_eq c _ x hx _
      ⟨G,(hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt,by simpa only [hid] using e⟩
  rwa [he]

open InteriorInverse
private theorem extendSheet {G : X m → Euclidean (m+m)}
    (hs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ G y) (hi : Function.Injective (fderiv ℝ G 0)) :
    ∃ V : Y m → Euclidean (m+m), (∀ x, V (x,0) = G x) ∧
      (∃ U ∈ 𝓝 0, InjOn V U) ∧
      ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ V z ∧ Function.Injective (fderiv ℝ V z) := by
  let D := fderiv ℝ G 0
  obtain ⟨K,hK⟩ := (LinearMap.range D.toLinearMap).exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hK
  rw [LinearMap.finrank_range_of_inj hi] at dim
  simp [Euclidean,ModelData.Euclidean,X] at dim
  let E : X m ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq (by simp [X]; exact dim.symm)
  let B := K.subtypeL.comp E.toContinuousLinearMap
  have inj := DDiskCollar.sum_inj (A := D) (B := B) hi (Subtype.val_injective.comp E.injective)
    (hK.disjoint.mono_right (by rintro _ ⟨y,rfl⟩; exact (E y).property))
  let V : Y m → Euclidean (m+m) := fun z => G z.1 + B z.2
  have smooth : ∀ᶠ z in 𝓝 (0 : Y m), ContDiffAt ℝ ∞ V z := by
    filter_upwards [(continuous_fst.tendsto (0 : Y m)).eventually hs] with z hz
    exact (hz.comp z contDiffAt_fst).add (B.contDiff.contDiffAt.comp z contDiffAt_snd)
  have dv : HasFDerivAt V (D.coprod B) 0 :=
    (((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : Y m)
      (ContinuousLinearMap.fst ℝ (X m) (X m)).hasFDerivAt).add
      (B.hasFDerivAt.comp (0 : Y m) (ContinuousLinearMap.snd ℝ (X m) (X m)).hasFDerivAt))
  have h : Function.Injective (fderiv ℝ V 0) := dv.fderiv.symm ▸ inj
  refine ⟨V,fun x => by simp [V],DDiskCollar.locally_inj smooth.self_of_nhds h,?_⟩
  exact smooth.and ((smooth.self_of_nhds.continuousAt_fderiv (by simp)).eventually
    (ContinuousLinearMap.isOpen_injective.eventually_mem h))

private theorem interiorPt (hs : IsBoundaryless S) {c : ModelChart m a M}
    (hc : c ∈ S.smoothStructure.val) {x} (hx : x ∈ c.source) :
    x ∈ (ambientChart c).source := by
  refine ⟨hx,?_⟩
  change (c x).val ∈ interior (ModelData.modelSet m a)
  by_contra hn
  have hh : x ∈ boundary S := ⟨_,hc,hx,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩
  rw [hs] at hh
  exact hh

private theorem fresh [NeZero m] [ConnectedSpace M] (hs : IsBoundaryless S)
    (fin : (Bad f).Finite) : ∃ x, x ∉ Bad f := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  let C := ambientChart c
  have h := C.map_source (interiorPt hs hc hp)
  have inf := infinite_of_mem_nhds _ (C.open_target.mem_nhds h)
  by_contra! bad
  apply inf
  apply (fin.image C).subset
  intro y hy
  exact ⟨_,bad (C.symm y),C.right_inv hy⟩

private theorem flatten [ConnectedSpace M] [NeZero m] (hs : IsClosedManifold S)
    (ht : HasStandardEuclideanChart T) (hf : Generic S T f) :
    ∃ c ∈ S.smoothStructure.val, ∃ b : X m, ∃ e : OpenPartialHomeomorph (X m) M,
      (∀ p, e.symm p = (c p).val - b) ∧ (∀ p ∈ e.target, p ∈ c.source) ∧
      ∃ (V : Y m → Euclidean (m+m)) (U : Set (Y m)), U ∈ 𝓝 0 ∧ InjOn V U ∧
      (∀ z ∈ U, ContDiffAt ℝ ∞ V z ∧ Function.Injective (fderiv ℝ V z) ∧
        ∀ p, f p = V z → z.2 = 0 ∧ p = e z.1) ∧
      ∀ᶠ y in 𝓝 (0 : X m), y ∈ e.source ∧ (y,0) ∈ U ∧ f (e y) = V (y,0) := by
  let := hs.1
  obtain ⟨x,hx⟩ := fresh hs.2 hf.2.1
  obtain ⟨c,hc,hxc⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨G,hG,hi,eq⟩ := chartForm ht hf.1 c hc x hxc
  let C := ambientChart c
  let b := (c x).val
  let e := (Homeomorph.addRight b).toOpenPartialHomeomorph.trans C.symm
  have h0 : (0 : X m) ∈ e.source := ⟨trivial, by
    change (0 : X m) + b ∈ C.target
    rw [zero_add]
    exact C.map_source (interiorPt hs.2 hc hxc)⟩
  have e0 : e 0 = x := by
    change C.symm (0 + b) = x
    rw [zero_add]
    exact C.left_inv (interiorPt hs.2 hc hxc)
  let H := fun y : X m => G (y+b)
  have sm : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ H y := by
    have hc' : Tendsto (fun y : X m => y+b) (𝓝 0) (𝓝 b) := by
      have hh := (show Continuous (fun y : X m => y+b) by fun_prop).tendsto 0
      rwa [zero_add] at hh
    filter_upwards [hc'.eventually hG] with y hy
    exact hy.comp y (contDiffAt_id.add contDiffAt_const)
  have inj : Function.Injective (fderiv ℝ H 0) := by
    have d : HasFDerivAt H (fderiv ℝ G b) 0 := by
      have dg : HasFDerivAt G (fderiv ℝ G b) (0+b) := by
        rw [zero_add]; exact (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      exact dg.comp (0 : X m) ((hasFDerivAt_id (𝕜 := ℝ) (0 : X m)).add_const b)
    rwa [d.fderiv]
  obtain ⟨V,hV,⟨O,ho,io⟩,reg⟩ := extendSheet sm inj
  have base : ∀ᶠ y in 𝓝 (0 : X m), y ∈ e.source ∧ (y,0) ∈ O ∧ f (e y) = V (y,0) := by
    have t : Tendsto e (𝓝 0) (𝓝 x) := e0 ▸ (e.continuousAt h0).tendsto
    have s : ContinuousAt (fun y : X m => (y,(0 : X m))) 0 := by fun_prop
    filter_upwards [e.open_source.mem_nhds h0,s.preimage_mem_nhds ho,t.eventually eq]
      with y hy hz hp
    refine ⟨hy,hz,?_⟩
    rw [hV,← show G (c (e y)).val = f (e y) from hp]
    exact congrArg G (C.right_inv hy.2)
  have n := e.image_mem_nhds h0 base
  rw [e0] at n
  obtain ⟨W,ow,xw,sub,_⟩ := DProperDouble.singleSheet S T f hf.1
    (ProperEmbedding.compact_isProper S T f hf.1.1) x
    (fun y he => Classical.byContradiction fun ne => hx ⟨y,Ne.symm ne,he.symm⟩) _ n
  have v0 : V 0 = f x := by rw [← e0]; exact base.self_of_nhds.2.2.symm
  have vw := reg.self_of_nhds.1.continuousAt.preimage_mem_nhds
    (ow.mem_nhds (show V 0 ∈ W by rwa [v0]))
  let U := O ∩ ({z | ContDiffAt ℝ ∞ V z ∧ Function.Injective (fderiv ℝ V z)} ∩ V ⁻¹' W)
  have un : U ∈ 𝓝 0 := inter_mem ho (inter_mem reg vw)
  refine ⟨c,hc,b,e,fun p => ?_,fun p hp => hp.1.1,V,U,un,io.mono inter_subset_left,?_,?_⟩
  · change (c p).val + -b = _
    rw [sub_eq_add_neg]
  · intro z hz
    refine ⟨hz.2.1.1,hz.2.1.2,?_⟩
    intro p he
    obtain ⟨y,hy,rfl⟩ := sub (show f p ∈ W from he.symm ▸ (show V z ∈ W from hz.2.2))
    have ez : z = (y,0) := io hz.1 hy.2.1 (he.symm.trans hy.2.2)
    rw [ez]
    exact ⟨rfl,rfl⟩
  · have s : ContinuousAt (fun y : X m => (y,(0 : X m))) 0 := by fun_prop
    filter_upwards [base,s.preimage_mem_nhds un] with y hy hu
    exact ⟨hy.1,hu,hy.2.2⟩

private structure Patch (S : Manifold m a M) (f : M → Euclidean (m+m)) where
  c : ModelChart m a M
  hc : c ∈ S.smoothStructure.val
  e : OpenPartialHomeomorph (X m) M
  R : X m → X m
  smooth : ContDiff ℝ ∞ R
  inj : ∀ x, Function.Injective (fderiv ℝ R x)
  coord : ∀ p, R (c p).val = e.symm p
  covered : ∀ p ∈ e.target, p ∈ c.source
  V : Y m → Euclidean (m+m)
  O : Set (Y m)
  one : InjOn V O
  reg : ∀ z ∈ O, ContDiffAt ℝ ∞ V z ∧ Function.Injective (fderiv ℝ V z)
  fiber : ∀ z ∈ O, ∀ p, f p = V z → z.2 = 0 ∧ p = e z.1
  flat : ∀ x ∈ disk m, x ∈ e.source ∧ (x,0) ∈ O ∧ f (e x) = V (x,0)

open private compactDisk from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
private theorem patchExists [ConnectedSpace M] [NeZero m] (hs : IsClosedManifold S)
    (ht : HasStandardEuclideanChart T) (hf : Generic S T f) (G H : X m → Y m)
    (g : Continuous G) (h : Continuous H) :
    ∃ P : Patch S f, (∀ x ∈ disk m, G x ∈ P.O) ∧ (∀ x ∈ disk m, H x ∈ P.O) := by
  obtain ⟨c,hc,b,e,ec,ce,V,U,hu,io,reg,base⟩ := flatten hs ht hf
  have small (F : X m → Y m) (hF : Continuous F) :
      ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ disk m, d • F x ∈ U := by
    apply (compactDisk m).eventually_forall_of_forall_eventually
    intro x _
    exact (continuous_fst.smul (hF.comp continuous_snd)).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((0:ℝ) • F x) by simpa)
  have sb : ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ disk m, d • x ∈ e.source ∧
      (d • x, (0 : X m)) ∈ U ∧ f (e (d • x)) = V (d • x,0) := by
    apply (compactDisk m).eventually_forall_of_forall_eventually
    intro x _
    have t := (show Continuous (fun z : ℝ × X m => z.1 • z.2) by fun_prop).tendsto (0,x)
    simp only [zero_smul] at t
    exact t.eventually base
  obtain ⟨d,hd,db,dg,dh⟩ := (eventually_mem_nhdsWithin.and
    ((sb.and ((small G g).and (small H h))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  have dn : d ≠ 0 := (show 0 < d from hd).ne'
  let A := (Homeomorph.smulOfNeZero (α := X m) d dn).toOpenPartialHomeomorph.trans e
  let R := fun y : X m => d⁻¹ • (y-b)
  have ir (x) : Function.Injective (fderiv ℝ R x) := by
    have dd : HasFDerivAt R (d⁻¹ • ContinuousLinearMap.id ℝ (X m)) x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const b).const_smul d⁻¹
    rw [dd.fderiv]
    exact smul_right_injective _ (inv_ne_zero dn)
  refine ⟨⟨c,hc,A,R,by unfold R; fun_prop,ir,fun p => congrArg (d⁻¹ • ·) (ec p).symm,
    fun p hp => ce p hp.1,fun z => V (d • z), (d • ·) ⁻¹' U,?_,?_,?_,?_⟩,dg,dh⟩
  · intro z hz w hw he
    exact smul_right_injective _ dn (io hz hw he)
  · intro z hz
    obtain ⟨s,i,_⟩ := reg _ hz
    have dm : HasFDerivAt (fun y : Y m => d • y) (d • ContinuousLinearMap.id ℝ (Y m)) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).const_smul d
    refine ⟨s.comp z (by fun_prop),?_⟩
    rw [show (fun y => V (d • y)) = V ∘ (fun y => d • y) from rfl,
      fderiv_comp z (s.differentiableAt (by simp)) dm.differentiableAt,dm.fderiv]
    exact i.comp (smul_right_injective _ dn)
  · intro z hz p he
    obtain ⟨k,l⟩ := (reg _ hz).2.2 p he
    exact ⟨smul_right_injective _ dn (k.trans (smul_zero d).symm),l⟩
  · intro x hx
    have eq : d • (x,(0 : X m)) = (d • x,0) := Prod.ext rfl (smul_zero d)
    refine ⟨⟨trivial,(db x hx).1⟩,?_,?_⟩
    · change d • (x,(0 : X m)) ∈ U
      rw [eq]; exact (db x hx).2.1
    · rw [eq]; exact (db x hx).2.2

private def Updated (S : Manifold m a M) (T : Ambient m) (f g : M → Euclidean (m+m))
    (u v : M) :=
  IsSmoothImmersion S T g ∧ DoublePair g u v ∧ u ∉ Bad f ∧ v ∉ Bad f ∧
  (∀ x ∈ Bad f, g =ᶠ[𝓝 x] f) ∧
  ∀ x y, DoublePair g x y ↔ DoublePair f x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

open private transverse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_10_A1

private theorem finishUpdate {g : M → Euclidean (m+m)} {u v : M}
    (hf : Generic S T f) (k : Updated S T f g u v)
    (uv : TransverseDouble S T g u v) (vu : TransverseDouble S T g v u) :
    Adds S T f g u v := by
  obtain ⟨ig,dp,nu,nv,fix,pairs⟩ := k
  have away {x y} (h : DoublePair f x y) : g =ᶠ[𝓝 x] f := fix x ⟨y,h⟩
  have newOnly (x) (e : g x = g u) : x = u ∨ x = v := by
    by_cases h : x = u
    · exact .inl h
    rcases (pairs x u).mp ⟨h,e⟩ with old|a|b
    · exact (nu ⟨x,Ne.symm h,old.2.symm⟩).elim
    · exact .inl a.1
    exact .inr b.1
  refine ⟨⟨ig,?_,?_,?_⟩,dp,nu,nv,fix,pairs⟩
  · apply ((hf.2.1.insert u).insert v).subset
    rintro x ⟨y,d⟩
    rcases (pairs x y).mp d with h|h|h
    · exact .inr (.inr ⟨y,h⟩)
    · exact .inr (.inl h.1)
    exact .inl h.1
  · intro z
    by_cases e : z = g u
    · exact .inr ⟨u,v,fun p h => newOnly p (h.trans e)⟩
    by_cases s : Set.Subsingleton {x | g x = z}
    · exact .inl s
    have bad (x) (hx : g x = z) : x ∈ Bad f := by
      by_contra n
      have unique (y) (hy : g y = z) : y = x := by
        by_contra h
        rcases (pairs x y).mp ⟨Ne.symm h,hx.trans hy.symm⟩ with d|d|d
        · exact n ⟨y,d⟩
        · exact e (hx.symm.trans (congrArg g d.1))
        exact e (hx.symm.trans ((congrArg g d.1).trans dp.2.symm))
      exact s (fun {a} ha {b} hb => (unique a ha).trans (unique b hb).symm)
    have sub : {x | g x = z} ⊆ {x | f x = z} :=
      fun x hx => (fix x (bad x hx)).eq_of_nhds.symm.trans hx
    rcases hf.2.2.1 z with t|⟨a,b,t⟩
    · exact .inl (fun _ ha _ hb => t (sub ha) (sub hb))
    exact .inr ⟨a,b,fun x hx => t x (sub hx)⟩
  · intro x y d
    rcases (pairs x y).mp d with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact transverse (away old).symm (fix y ⟨x,old.1.symm,old.2.symm⟩).symm d
        (hf.2.2.2 x y old)
    · exact uv
    exact vu

private def Formula (P : Patch S f) (G : X m → Y m) (g : M → Euclidean (m+m)) (x : X m) :=
  (fun p => P.V (G (P.R (P.c p).val))) =ᶠ[𝓝 (P.e x)] g

private theorem formulaLocal (P : Patch S f) {G : X m → Y m} {g : M → Euclidean (m+m)}
    {x : X m} (hx : x ∈ disk m) (ho : G x ∈ P.O) (smooth : ContDiff ℝ ∞ G)
    (inj : Function.Injective (fderiv ℝ G x)) (eq : Formula P G g x)
    (nearV : ∀ᶠ z in 𝓝 x, G z ∈ P.O) :
    LocalForm S g (P.e x) := by
  have hx' := (P.flat x hx).1
  have er : P.R (P.c (P.e x)).val = x := (P.coord _).trans (P.e.left_inv hx')
  let F := P.V ∘ G ∘ P.R
  refine ⟨P.c,P.hc,P.covered _ (P.e.map_source hx'),F,?_,?_,eq⟩
  · have t := (P.smooth.continuous.tendsto (P.c (P.e x)).val)
    simp only [er] at t
    filter_upwards [t.eventually nearV] with y hy
    exact (P.reg _ hy).1.comp y ((smooth.comp P.smooth).contDiffAt)
  · have dv := (P.reg _ ho).1.differentiableAt (by simp)
    unfold F
    rw [fderiv_comp _ (by simpa [er] using dv) ((smooth.comp P.smooth).differentiable (by simp) _),
      fderiv_comp _ (smooth.differentiable (by simp) _) (P.smooth.differentiable (by simp) _)]
    simp only [Function.comp_apply,er]
    exact (P.reg _ ho).2.comp (inj.comp (P.inj _))

open private offCore from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
private theorem graft [NeZero m] (ht : HasStandardEuclideanChart T)
    (hf : Generic S T f) (P : Patch S f) {θ : ℝ → ℝ} {w : X m}
    (hm : model θ 3 w) (inside : ∀ x ∈ disk m, F θ 3 w x ∈ P.O) :
    ∃ g, Updated S T f g (P.e (axis m 1)) (P.e (axis m (-1))) ∧
      Formula P (F θ 3 w) g (axis m 1) ∧ Formula P (F θ 3 w) g (axis m (-1)) := by
  classical
  let := S.topologicalManifold.hausdorff
  let G := F θ 3 w
  let D := P.e '' disk m
  let g := fun p => if p ∈ D then P.V (G (P.e.symm p)) else f p
  have src (x) (hx : x ∈ disk m) := (P.flat x hx).1
  have onD (x) (hx : x ∈ disk m) : g (P.e x) = P.V (G x) := by
    simp only [g,ite_eq_left (show P.e x ∈ D from ⟨x,hx,rfl⟩),P.e.left_inv (src x hx)]
  have out (p) (hp : p ∉ D) : g p = f p := ite_eq_right hp
  have rim (x) (hx : x ∈ disk m) (h : 36 < radiusSq x) : g (P.e x) = f (P.e x) := by
    rw [onD x hx,(P.flat x hx).2.2,show G x = (x,0) from hm.2.1 x (by linarith)]
  have fixed := offCore (e := P.e) (g := g) (f := f) (d := 1) one_pos
    (by simpa using src) (by simpa using rim) (by simpa [D] using out)
  simp only [one_smul] at fixed
  have freshD (p) (hp : p ∈ D) : p ∉ Bad f := by
    obtain ⟨x,hx,rfl⟩ := hp
    rintro ⟨q,ne,eq⟩
    exact ne (P.fiber _ (P.flat x hx).2.1 q (eq.symm.trans (P.flat x hx).2.2)).2.symm
  have fix (p) (hp : p ∈ Bad f) := fixed.1 p (fun h => freshD _ h hp)
  have nb (x : X m) (hx : radiusSq x < 3600) : disk m ∈ 𝓝 x :=
    smoothRadius.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds hx)
  have form (x : X m) (hx : radiusSq x < 3600) : Formula P G g x := by
    have h := src x hx.le
    filter_upwards [P.e.image_mem_nhds h (nb x hx)] with p hp
    rw [P.coord]
    exact (ite_eq_left (show p ∈ D from hp)).symm
  have ig : IsSmoothImmersion S T g := by
    apply ofLocal ht
    intro p
    suffices g =ᶠ[𝓝 p] f ∨ ∃ x, p = P.e x ∧ radiusSq x < 3600 by
      rcases this with eq|⟨x,rfl,hx⟩
      · obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
        obtain ⟨A,s,i,e⟩ := chartForm ht hf.1 c hc p hp
        exact ⟨c,hc,hp,A,s,i,e.trans eq.symm⟩
      exact formulaLocal P hx.le (inside x hx.le) hm.1 (hm.2.2.1 x) (form x hx)
        (Eventually.mono (nb x hx) inside)
    by_cases hp : p ∈ D
    · obtain ⟨x,hx,rfl⟩ := hp
      by_cases h : 36 < radiusSq x
      · exact .inl (fixed.2 x hx h)
      exact .inr ⟨x,rfl,by linarith⟩
    exact .inl (fixed.1 p hp)
  have iso (x) (hx : x ∈ disk m) (p) (eq : f p = P.V (G x)) : p = P.e x := by
    obtain ⟨h,hp⟩ := P.fiber _ (inside x hx) p eq
    have ha : Kink.a θ 3 x = 0 := by simpa [F] using congrFun h 0
    have he : (F θ 3 w x).1 = x := by
      ext i
      by_cases hi : i = 0 <;> simp [F,hi,ha]
    rwa [he] at hp
  have left : radiusSq (axis m 1) < 3600 := by norm_num [radius_axis]
  have right : radiusSq (axis m (-1)) < 3600 := by norm_num [radius_axis]
  have dp : DoublePair g (P.e (axis m 1)) (P.e (axis m (-1))) := by
    have d := (hm.2.2.2.1 (axis m 1) (axis m (-1))).mpr (.inl ⟨rfl,rfl⟩)
    refine ⟨fun e => d.1 (P.e.injOn (src _ left.le) (src _ right.le) e),?_⟩
    rw [onD _ left.le,onD _ right.le]
    exact congrArg P.V d.2
  refine ⟨g,⟨ig,dp,freshD _ ⟨_,left.le,rfl⟩,freshD _ ⟨_,right.le,rfl⟩,fix,?_⟩,
    form _ left, form _ right⟩
  intro p q
  constructor
  · rintro ⟨ne,eq⟩
    by_cases hp : p ∈ D
    · obtain ⟨x,hx,rfl⟩ := hp
      rw [onD x hx] at eq
      by_cases hq : q ∈ D
      · obtain ⟨y,hy,rfl⟩ := hq
        rw [onD y hy] at eq
        have d : DoublePair G x y :=
          ⟨fun e => ne (congrArg P.e e),P.one (inside x hx) (inside y hy) eq⟩
        right
        rcases (hm.2.2.2.1 _ _).mp d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl ⟨rfl,rfl⟩
        exact .inr ⟨rfl,rfl⟩
      exact (ne (iso x hx q ((out q hq).symm.trans eq.symm)).symm).elim
    by_cases hq : q ∈ D
    · obtain ⟨y,hy,rfl⟩ := hq
      exact (ne (iso y hy p ((out p hp).symm.trans (eq.trans (onD y hy))))).elim
    exact .inl ⟨ne,(out p hp).symm.trans (eq.trans (out q hq))⟩
  · rintro (d|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨d.1,(fix p ⟨q,d⟩).eq_of_nhds.trans
        (d.2.trans (fix q ⟨p,d.1.symm,d.2.symm⟩).eq_of_nhds.symm)⟩
    · exact dp
    exact ⟨dp.1.symm,dp.2.symm⟩

private theorem branch (P : Patch S f) {x : X m} (hx : x ∈ disk m)
    (A : Tan S (P.e x) ≃ₗ[ℝ] Euclidean m) (hA : IsChartCoordinates S (P.e x) P.c A)
    (z : Euclidean (m+m)) (d : ModelChart (m+m) .euclidean (Euclidean (m+m)))
    (hd : d ∈ T.smoothStructure.val) (hz : z ∈ d.source) (hid : ∀ y, (d y).val = y)
    (D : Tan T z ≃ₗ[ℝ] Euclidean (m+m)) (hD : IsChartCoordinates T z d D)
    (w : Y m) (hw : w ∈ P.O) (eq : P.V w = z)
    {g : M → Euclidean (m+m)} (hg : IsSmooth S T g) {G : X m → Y m}
    (s : ContDiff ℝ ∞ G) (gw : G x = w) (e : Formula P G g x) :
    ∃ L, AtValue S T g (P.e x) z L ∧ ∀ v, L v =
      D.symm (fderiv ℝ P.V w (fderiv ℝ G x (fderiv ℝ P.R (P.c (P.e x)).val (A v)))) := by
  have src := (P.flat x hx).1
  have er : P.R (P.c (P.e x)).val = x := (P.coord _).trans (P.e.left_inv src)
  have eg : g (P.e x) = z := by
    rw [← e.eq_of_nhds,er,gw,eq]
  clear eq
  subst z
  have cx := P.covered _ (P.e.map_source src)
  have hL := differential_spec S T g hg (P.e x)
  refine ⟨_,⟨rfl,hL⟩,?_⟩
  intro v
  apply D.injective
  rw [D.apply_symm_apply]
  have h := FiniteRegularity.smooth_jacobian_coordinateDerivative S T g hg _ _ hL
    P.c d P.hc hd cx hz A D hA hD v
  have dv : HasFDerivAt P.V (fderiv ℝ P.V w) (G (P.R (P.c (P.e x)).val)) := by
    rw [er,gw]
    exact ((P.reg _ hw).1.differentiableAt (by simp)).hasFDerivAt
  have dg : HasFDerivAt G (fderiv ℝ G x) (P.R (P.c (P.e x)).val) := by
    rw [er]; exact (s.differentiable (by simp) x).hasFDerivAt
  have dr := (P.smooth.differentiable (by simp) (P.c (P.e x)).val).hasFDerivAt
  have de := dv.comp (P.c (P.e x)).val (f := G ∘ P.R) (dg.comp _ dr)
  simp only [FiniteRegularityData.chartDerivative,hid] at h
  rw [h,FiniteRegularity.coordinateDerivative_eq P.c g _ cx _
    ⟨P.V ∘ G ∘ P.R,de,e⟩]
  rfl

private theorem commonFrames (ht : HasStandardEuclideanChart T)
    (P : Patch S f) {i j : X m} (hi : i ∈ disk m) (hj : j ∈ disk m)
    (w : Y m) (hw : w ∈ P.O) :
    ∃ (E : (Tan S (P.e i) × Tan S (P.e j)) ≃ₗ[ℝ] Y m)
      (L : Y m ≃ₗ[ℝ] Tan T (P.V w)), ∀ g, IsSmooth S T g → ∀ G : X m → Y m,
      ContDiff ℝ ∞ G → G i = w → G j = w → Formula P G g i → Formula P G g j →
      Realizes S T g (P.e i) (P.e j) (P.V w) E L G i j := by
  obtain ⟨d,hd,hu,hid⟩ := ht
  have hz : P.V w ∈ d.source := by rw [hu]; trivial
  obtain ⟨D,hD⟩ := FiniteRegularity.exists_smooth_chart_coordinates T _ d hd hz
  obtain ⟨A,hA⟩ := FiniteRegularity.exists_smooth_chart_coordinates S _ P.c P.hc
    (P.covered _ (P.e.map_source (P.flat i hi).1))
  obtain ⟨B,hB⟩ := FiniteRegularity.exists_smooth_chart_coordinates S _ P.c P.hc
    (P.covered _ (P.e.map_source (P.flat j hj).1))
  let R (x : X m) : X m ≃ₗ[ℝ] X m :=
    LinearEquiv.ofBijective (fderiv ℝ P.R x).toLinearMap
      ⟨P.inj x,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (P.inj x)⟩
  let E := (A.trans (R (P.c (P.e i)).val)).prodCongr (B.trans (R (P.c (P.e j)).val))
  let J := (fderiv ℝ P.V w).toLinearMap
  have dim : finrank ℝ (Y m) = finrank ℝ (Euclidean (m+m)) := by
    simp [Y,X,finrank_prod,Euclidean,ModelData.Euclidean]
  let V := LinearEquiv.ofBijective J ⟨(P.reg _ hw).2,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp (P.reg _ hw).2⟩
  let L := V.trans D.symm
  refine ⟨E,L,?_⟩
  intro g hg G s gi gj ei ej
  obtain ⟨a,ha,ea⟩ := branch P hi A hA _ d hd hz hid D hD w hw rfl hg s gi ei
  obtain ⟨b,hb,eb⟩ := branch P hj B hB _ d hd hz hid D hD w hw rfl hg s gj ej
  refine ⟨a,b,ha,hb,LinearMap.ext ?_⟩
  rintro ⟨x,y⟩
  change a x + b y = L (fderiv ℝ G i (R _ (A x)) + fderiv ℝ G j (R _ (B y)))
  rw [map_add,ea,eb]
  rfl

/-- Compare the two choices using the very same positive bases at both
preimages and the common target. The changes of coordinates therefore
contribute identical factors to the determinants. -/
private theorem compareModels (hm : 3 ≤ m) (hf : Generic S T f)
    {g h : M → Euclidean (m+m)} {u v : M}
    (ug : Updated S T f g u v) (uh : Updated S T f h u v)
    {z : Euclidean (m+m)} {E : (Tan S u × Tan S v) ≃ₗ[ℝ] Y m}
    {L : Y m ≃ₗ[ℝ] Tan T z} {G H : X m → Y m} {i j : X m}
    (rg : Realizes S T g u v z E L G i j) (rh : Realizes S T h u v z E L H i j)
    (ng : (joinFrames (frame G i) (frame G j)).det ≠ 0)
    (nh : (joinFrames (frame H i) (frame H j)).det ≠ 0)
    (op : orderedSign (frame H i) (frame H j) = -orderedSign (frame G i) (frame G j)) :
    Alternatives S T f := by
  obtain ⟨tg,vg,sg⟩ := realizeConsequences ug.2.1 rg ng
  obtain ⟨th,vh,sh⟩ := realizeConsequences uh.2.1 rh nh
  refine ⟨u,v,g,h,finishUpdate hf ug tg vg,finishUpdate hf uh th vh,?_⟩
  intro o t
  obtain ⟨p,hp⟩ := DPairArcs.positiveBasis (by omega) S u (o.val u)
  obtain ⟨q,hq⟩ := DPairArcs.positiveBasis (by omega) S v (o.val v)
  obtain ⟨b,hb⟩ := DPairArcs.positiveBasis (by omega) T z (t.val z)
  have first := sg o t p q b hp hq hb
  have second := sh o t p q b hp hq hb
  rw [op,mul_neg,neg_mul] at second
  refine ⟨_,?_,first,second⟩
  exact DPairArcs.signValues (x := ⟨u,o.val u⟩) (y := ⟨v,o.val v⟩)
    (S := S) (t := t) (f := g) first

private theorem insertPair [ConnectedSpace M] (hs : IsClosedManifold S)
    (hm : 3 ≤ m) (ht : HasStandardEuclideanChart T) (hf : Generic S T f) :
    Alternatives S T f := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨θ,cut⟩ := cutoff
  let k : Fin m := ⟨1,by omega⟩
  have kn : k ≠ 0 := by simp [k]
  obtain ⟨base,other⟩ := kink (m := m) (by omega) cut (R := 3) (by norm_num)
  obtain ⟨flip,op⟩ := other k kn
  let G := F θ 3 (1 : X m)
  let H := F θ 3 (reflect k)
  obtain ⟨P,inG,inH⟩ := patchExists hs ht hf G H base.1.continuous flip.1.continuous
  obtain ⟨g,ug,gi,gj⟩ := graft ht hf P base inG
  obtain ⟨h,uh,hi,hj⟩ := graft ht hf P flip inH
  let i := axis m 1
  let j := axis m (-1)
  have ci : i ∈ disk m := by norm_num [disk,i,radius_axis]
  have cj : j ∈ disk m := by norm_num [disk,j,radius_axis]
  have ge : G j = G i := ((base.2.2.2.1 i j).mpr (.inl ⟨rfl,rfl⟩)).2.symm
  have he : H i = G i := by
    apply Prod.ext
    · rfl
    funext l
    by_cases e : l = 0 <;> simp [H,G,F,i,axis,e]
  have he' : H j = G i := ((flip.2.2.2.1 i j).mpr (.inl ⟨rfl,rfl⟩)).2.symm.trans he
  obtain ⟨E,L,frames⟩ := commonFrames ht P ci cj (G i) (inG i ci)
  exact compareModels hm hf ug uh (frames g ug.1.1 G base.1 rfl ge gi gj)
    (frames h uh.1.1 H flip.1 he he' hi hj) base.2.2.2.2.2 flip.2.2.2.2.2 op

/-- Cancel each original crossing with a newly inserted partner. This
interleaves balancing and cancellation and strictly decreases the finite
set of double preimages at every step. -/
theorem closedEmbedding : Contracts.closedEmbeddingType := by
  intro m a M _ _ S hS hm
  obtain ⟨T,ht,f,hf⟩ := start hS hm
  rw [two_mul]
  exact ⟨T,ht,descend hS hm ht (fun _ h _ => insertPair hS hm ht h) hf⟩

end JointTopology.Differential
