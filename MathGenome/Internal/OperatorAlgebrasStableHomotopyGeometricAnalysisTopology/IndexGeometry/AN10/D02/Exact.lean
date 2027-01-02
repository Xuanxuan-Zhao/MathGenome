import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Exact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Amenable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IdealProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CcApprox

noncomputable section
namespace IndexGeometry.AN10.D02.Exact
open MeasureTheory Covariance.Spec FullNorm.Spec ExpandedFA.CStar.Quotient
open scoped CStarAlgebra
universe u v w z t y
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
set_option maxHeartbeats 1200000
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {μ : Measure G} {hμ : Haar.Spec.LeftHaar μ}
    {B : Type z} [NonUnitalCStarAlgebra B]
    {j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B}

private theorem full (h : Spec.Completion.{u,v,w,z} α μ hμ j) : IsFull α μ hμ j := by
  rcases h with h | ⟨hm,hi,hd,hp,hs,H,n,i,c,π,hπ,hin,hn⟩
  · exact h
  obtain ⟨X,_,k,hk⟩ := FullNorm.construction α μ hμ
  obtain ⟨Y,_,l,_,_,_,_,hl,q,_,he⟩ := Reduced.quotient α μ hμ π hπ hin k hk
  have his := Amenable.isometric α μ hμ hm π hπ hin k hk q
    (fun f T ht => by rw [he]; exact (hl f).2 T ht)
  have eq (f) : ‖j f‖ = ‖k f‖ := by
    obtain ⟨T,ht⟩ := (hl f).1
    rw [hn f T ht,← (hl f).2 T ht,← he,show ‖q (k f)‖ = ‖k f‖ by simpa using his.dist_eq (k f) 0]
  exact ⟨hi,hd,hp,hs,fun f => by rw [eq]; exact hk.2.2.2.2.1 f,
    fun f => by rw [eq]; exact hk.2.2.2.2.2 f⟩

private theorem action (I : Star.Spec.ClosedTwoSidedIdeal A)
    (hi : ∀ s (a : A), a ∈ I → α.val s a ∈ I) :
    letI := quotientCStarAlgebra I
    let q := Quotient.Spec.projection A I
    ∃ γ : System (A ⧸ I.toSubmodule) G, ∀ s a, γ.val s (q a) = q (α.val s a) := by
  letI := quotientCStarAlgebra I
  let q := Quotient.Spec.projection A I
  have sur : Function.Surjective q := (Quotient.properties A I).1
  let F (s : G) : A →⋆ₙₐ[ℂ] (A ⧸ I.toSubmodule) := {
    toFun := fun a => q (α.val s a)
    map_zero' := by simp
    map_add' := by intros; simp
    map_mul' := by intros; simp
    map_star' := fun a => (congrArg q (map_star (α.val s) a)).trans (map_star q _)
    map_smul' := by intros; simp }
  choose T ht using fun s => (Quotient.universal A I _ (F s)
    (fun a ha => ((Quotient.properties A I).2.2.1 _).mpr (hi s a ha))).exists
  have e (s a) : T s (q a) = q (α.val s a) := ht s a
  have mul (s t : G) (x) : T (s*t) x = T s (T t x) := by
    obtain ⟨a,rfl⟩ := sur x
    simp [e]
  have one (x) : T 1 x = x := by
    obtain ⟨a,rfl⟩ := sur x
    simp [e]
  let U (s : G) : (A ⧸ I.toSubmodule) ≃⋆ₐ[ℂ] (A ⧸ I.toSubmodule) := {
    toFun := T s
    invFun := T s⁻¹
    left_inv := fun x => by rw [← mul, inv_mul_cancel, one]
    right_inv := fun x => by rw [← mul, mul_inv_cancel, one]
    map_add' := map_add _
    map_mul' := map_mul _
    map_star' := map_star _
    map_smul' := map_smul _ }
  let R : G →* ((A ⧸ I.toSubmodule) ≃⋆ₐ[ℂ] (A ⧸ I.toSubmodule)) := {
    toFun := U
    map_one' := DFunLike.ext _ _ one
    map_mul' := fun s t => DFunLike.ext _ _ (mul s t) }
  refine ⟨⟨R,?_⟩,e⟩
  intro x
  obtain ⟨a,rfl⟩ := sur x
  exact ((map_continuous q).comp (α.property a)).congr (fun s => (e s a).symm)

variable {Q : Type u} [NonUnitalCStarAlgebra Q] {γ : System Q G}
    {D : Type y} [NonUnitalCStarAlgebra D]
    {l : CompactlySupportedContinuousMap G Q →ₗ[ℂ] D}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "CA" => CompactlySupportedContinuousMap G A
local notation "CQ" => CompactlySupportedContinuousMap G Q

private def post (q : A →⋆ₙₐ[ℂ] Q) (f : CA) : CQ :=
  ⟨⟨fun s => q (f s),(map_continuous q).comp f.continuous⟩,
   f.hasCompactSupport.comp_left (map_zero q)⟩

private theorem onto (hl : IsFull γ μ hμ l) (q : A →⋆ₙₐ[ℂ] Q)
    (hs : Function.Surjective q) (p : B →⋆ₙₐ[ℂ] D)
    (he : ∀ f, p (j f) = l (post q f)) : Function.Surjective p := by
  intro d
  have hc : IsClosed (Set.range p) := C02.Homomorphisms.quotientAndControl.2.2.2 B D p
  refine hl.2.1.induction_on d hc ?_
  intro f
  obtain ⟨_,_,_,ha⟩ := CcApprox.single μ hμ f f.continuous f.hasCompactSupport
  change l f ∈ Set.range p
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,g,_,_,hb⟩ := ha ε hε
  choose a ea using hs
  let F (i : G) : CA := ⟨⟨fun t => g i t • a (f i),
    (g i).continuous.smul continuous_const⟩,
    (g i).hasCompactSupport.comp_left (g := fun c : ℂ => c • a (f i)) (zero_smul _ _)⟩
  let L := ∑ i ∈ s, F i
  refine ⟨p (j L),⟨_,rfl⟩,?_⟩
  rw [he,dist_eq_norm,← map_sub]
  apply lt_of_le_of_lt (hl.2.2.2.2.2 _)
  have eq (x : G) : (f - post q L) x = f x - ∑ i ∈ s, g i x • f i := by
    change f x - q ((∑ i ∈ s, F i) x) = _
    rw [CompactlySupportedContinuousMap.sum_apply,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change q (g i x • a (f i)) = _
    rw [map_smul,ea]
  simp_rw [eq]
  exact hb

private theorem pullDense (q : A →⋆ₙₐ[ℂ] Q) (hs : Function.Surjective q)
    (R : Star.Spec.Representation Q H) (hr : Star.Spec.Nondegenerate Q H R) :
    Star.Spec.Nondegenerate A H (R.comp q) := by
  apply hr.mono
  apply Submodule.span_mono
  rintro _ ⟨a,x,rfl⟩
  obtain ⟨b,rfl⟩ := hs a
  exact ⟨b,x,rfl⟩

private theorem quotientMap (hj : IsFull α μ hμ j) (hl : IsFull γ μ hμ l)
    (q : A →⋆ₙₐ[ℂ] Q) (hs : Function.Surjective q)
    (hq : ∀ s a, γ.val s (q a) = q (α.val s a)) :
    ∃ p : B →⋆ₙₐ[ℂ] D, ∀ f, p (j f) = l (post q f) := by
  obtain ⟨K,n,i,c,R,r,hi,_,hr,_⟩ := (Full.universal.{u,v,y,y}.2.2 μ hμ l hl).2
  let a : CovariantPair α K := ⟨⟨r.val.1.comp q,r.val.2⟩,
    pullDense q hs _ r.property.1,fun s b x => by
      have h := r.property.2 s (q b) x; rw [hq] at h; exact h⟩
  obtain ⟨T,⟨_,ht,_⟩,_⟩ := FullNorm.extension μ hμ j hj a
  have e (f : CA) : T (j f) = R (l (post q f)) :=
    ContinuousLinearMap.ext fun x => (ht f x).trans (hr.1 (post q f) x).symm
  have hc : IsClosed (Set.range R) := C02.Homomorphisms.quotientAndControl.2.2.2 D _ R
  have mem (b : B) : T b ∈ Set.range R :=
    hj.2.1.induction_on b (hc.preimage (map_continuous T))
      (fun f => ⟨_,(e f).symm⟩)
  choose P hp using mem
  let p : B →⋆ₙₐ[ℂ] D := {
    toFun := P
    map_zero' := hi.injective (by rw [hp,map_zero,map_zero])
    map_add' := fun b d => hi.injective (by rw [hp,map_add,map_add,hp,hp])
    map_mul' := fun b d => hi.injective (by rw [hp,map_mul,map_mul,hp,hp])
    map_smul' := fun c b => hi.injective (by rw [hp,map_smul,map_smul,hp]; rfl)
    map_star' := fun b => hi.injective (by rw [hp,map_star,map_star,hp]) }
  exact ⟨p,fun f => hi.injective ((hp _).trans (e f))⟩

private theorem kernelRep (J : Star.Spec.ClosedTwoSidedIdeal B) :
    ∃ (K : Type z) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (R : Star.Spec.Representation B K),
      Star.Spec.Nondegenerate B K R ∧ ∀ b, R b = 0 ↔ b ∈ J := by
  letI := quotientCStarAlgebra J
  let q := Quotient.Spec.projection B J
  obtain ⟨K,n,i,c,π,ξ,R,_,_,hi,hr⟩ := C03.Faithful.faithfulSum (B ⧸ J.toSubmodule)
  refine ⟨lp K 2,inferInstance,inferInstance,inferInstance,R.comp q,
    pullDense q (Quotient.properties B J).1 R hr,?_⟩
  intro b
  change R (q b) = 0 ↔ _
  rw [← map_zero R,hi.injective.eq_iff]
  exact (Quotient.properties B J).2.2.1 b

private theorem recover (hj : IsFull α μ hμ j) (R : Star.Spec.Representation B H)
    (hr : Star.Spec.Nondegenerate B H R) :
    ∃ r : CovariantPair α H, Full.Spec.Realizes μ hμ j r R := by
  obtain ⟨E,he⟩ := (Full.universal.{u,v,w,z}.2.2 μ hμ j hj).1 (H := H)
  obtain ⟨r,h⟩ := E.surjective ⟨R,hr⟩
  have e := he r
  rw [h] at e
  exact ⟨r,e⟩

private theorem kill (hj : IsFull α μ hμ j) (R : Star.Spec.Representation B H)
    (hr : Star.Spec.Nondegenerate B H R) (r : CovariantPair α H)
    (he : Full.Spec.Realizes μ hμ j r R) (a : A)
    (hz : ∀ f : CA, (∀ s, ∃ b, f s = a * b) → R (j f) = 0) :
    r.val.1 a = 0 := by
  have e (b : B) : r.val.1 a * R b = 0 := by
    refine hj.2.1.induction_on b
      (isClosed_eq (continuous_const.mul (map_continuous R)) continuous_const) ?_
    intro f
    obtain ⟨k,hk,h⟩ := he.2.1 a f
    exact h.trans (hz k (fun s => ⟨_,hk s⟩))
  ext x
  refine closure_minimal ?_ (isClosed_eq (r.val.1 a).continuous
    (0 : H →L[ℂ] H).continuous) (hr x)
  apply (Submodule.span_le (p := LinearMap.ker (r.val.1 a).toLinearMap)).mpr
  rintro _ ⟨b,y,rfl⟩
  exact DFunLike.congr_fun (e b) y

private theorem factor (hj : IsFull α μ hμ j) (hl : IsFull γ μ hμ l)
    (q : A →⋆ₙₐ[ℂ] Q) (hs : Function.Surjective q)
    (hq : ∀ s a, γ.val s (q a) = q (α.val s a))
    (p : B →⋆ₙₐ[ℂ] D) (hp : ∀ f, p (j f) = l (post q f))
    (R : Star.Spec.Representation B H) (r : CovariantPair α H)
    (he : Full.Spec.Realizes μ hμ j r R)
    (π : Star.Spec.Representation Q H) (hπ : ∀ a, π (q a) = r.val.1 a)
    (b : B) (hb : p b = 0) : R b = 0 := by
  have hd : Star.Spec.Nondegenerate Q H π := by
    apply r.property.1.mono
    apply Submodule.span_mono
    rintro _ ⟨a,x,rfl⟩
    exact ⟨q a,x,by rw [hπ]⟩
  let t : CovariantPair γ H := ⟨⟨π,r.val.2⟩,hd,by
    intro s a x
    obtain ⟨d,rfl⟩ := hs a
    change r.val.2.val s (π (q d) _) = π (γ.val s (q d)) x
    rw [hπ,hq,hπ]
    exact r.property.2 s d x⟩
  obtain ⟨T,⟨_,ht,_⟩,_⟩ := FullNorm.extension μ hμ l hl t
  have eq : R b = T (p b) := by
    refine hj.2.1.induction_on b
      (isClosed_eq (map_continuous R) ((map_continuous T).comp (map_continuous p))) ?_
    intro f
    rw [hp]
    ext x
    rw [he.1,ht]
    apply integral_congr_ae
    filter_upwards with s
    change r.val.1 (f s) (r.val.2.val s x) = π (q (f s)) (r.val.2.val s x)
    rw [hπ]
  rw [eq,hb,map_zero]

theorem exactness : Spec.exactness.{u,v,w,z,t,y} := by
  intro A _ G _ _ _ _ _ α I hi
  letI := quotientCStarAlgebra I
  let q := Quotient.Spec.projection A I
  have hs : Function.Surjective q := (Quotient.properties A I).1
  have ker (a : A) : q a = 0 ↔ a ∈ I := (Quotient.properties A I).2.2.1 a
  obtain ⟨S,hS,β,hI,hβ⟩ := IdealProduct.realize α I hi
  obtain ⟨γ,hγ⟩ := action I hi
  refine ⟨S,hS,β,γ,hI,hβ,hγ,?_⟩
  intro μ hμ C _ B _ D _ k j l hk' hj' hl'
  have hk := full hk'
  have hj := full hj'
  have hl := full hl'
  have mem (a : A) : a ∈ S ↔ a ∈ I := Set.ext_iff.mp hI a
  have left (a : A) (i : S) : a * (i : A) ∈ S :=
    (mem _).mpr (I.mul_mem_left _ _ ((mem _).mp i.property))
  obtain ⟨ι,his,hι,J,hJ⟩ := IdealProduct.inclusion α S β left hβ μ hμ j k hj hk
  obtain ⟨p,hp⟩ := quotientMap hj hl q hs hγ
  refine ⟨ι,p,his,onto hl q hs p hp,?_,hι,?_⟩
  · intro b
    rw [← hJ]
    constructor
    · intro hb
      obtain ⟨K,n,i,c,R,hr,hR⟩ := kernelRep J
      obtain ⟨r,he⟩ := recover hj R hr
      have hz (a : A) (ha : a ∈ I) : r.val.1 a = 0 := by
        apply kill hj R hr r he a
        intro f hf
        have hfS (s : G) : f s ∈ S := by
          obtain ⟨d,hd⟩ := hf s
          rw [hd]
          exact (mem _).mpr (I.mul_mem_right _ _ ha)
        let g : CompactlySupportedContinuousMap G S :=
          ⟨⟨fun s => ⟨f s,hfS s⟩,f.continuous.subtype_mk _⟩,by
            apply HasCompactSupport.intro f.hasCompactSupport
            intro s h
            apply Subtype.ext
            change f s = 0
            exact image_eq_zero_of_notMem_tsupport h⟩
        apply (hR _).mpr
        change j f ∈ (J : Set B)
        rw [hJ]
        exact ⟨k g,hι g f (fun _ => rfl)⟩
      obtain ⟨π,hπ,_⟩ := Quotient.universal A I _ r.val.1 hz
      exact (hR b).mp (factor hj hl q hs hγ p hp R r he π hπ b hb)
    · rw [hJ]
      rintro ⟨d,rfl⟩
      refine hk.2.1.induction_on d
        (isClosed_eq ((map_continuous p).comp his.continuous) continuous_const) ?_
      intro f
      let g : CompactlySupportedContinuousMap G A :=
        ⟨⟨fun s => (f s : A),continuous_subtype_val.comp f.continuous⟩,
          f.hasCompactSupport.comp_left (g := fun i : S => (i : A)) rfl⟩
      have eq : post q g = 0 :=
        DFunLike.ext _ _ fun s => (ker _).mpr ((mem _).mp (f s).property)
      rw [hι f g (fun _ => rfl),hp,eq,map_zero]
  · intro g h e
    exact (hp g).trans (congrArg l (DFunLike.ext _ _ fun s => (e s).symm))

end IndexGeometry.AN10.D02.Exact
