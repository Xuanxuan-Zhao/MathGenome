import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective

noncomputable section
namespace IndexGeometry.TOP05.ProjectiveK
open JointTopology JointTopology.Bundles Projective LineSpaces
open BundleKSpec Products ComplexProjectiveSpec P202Specs.ComplexProjectiveRing
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

instance compact (n : ℕ) : CompactSpace (CPn n) := Grass.Schubert.compact_planes ℂ 1 (n+1)
instance hausdorff (n : ℕ) : T2Space (CPn n) := by
  let := Grass.Schubert.union_t2 ℂ 1
  exact (Grass.Schubert.embedding_plane ℂ 1 (n+1)).t2Space

theorem restrictions (t : Binary.{0}) (ht : TensorRing t) (T : UniversalLine)
    (d : T.dual.rank = 1) (n : ℕ) : Restrictions T d n := by
  let f := ComplexProjective.inc (Nat.le_succ n)
  obtain ⟨p,hp,hu⟩ := BundleGroup.pull f
  refine ⟨f,fun _ => rfl,p,⟨hp,?_⟩,fun q hq => hu q hq.1⟩
  unfold u
  rw [map_sub, hp, (ht.natural f p hp).1]
  apply congrArg (· - line (CPn n))
  apply BundleK.ofBundle_iso
  let E := plane T.dual d

  refine BundleGroup.isoOf (fun _ => LinearEquiv.refl _ _) ?_
  intro Z _ x hx a
  erw [BundleGroup.pulled _ f x hx,BundleGroup.pulled E _ _ (f.continuous.comp hx),
    BundleGroup.pulled E (stage n) x hx]
  rfl
section Algebra
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def atClass (x : R) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) x

@[simp] lemma atClass_X (x : R) : atClass x X = x := eval₂_X _ _
@[simp] lemma atClass_C (x : R) (a : ℤ) : atClass x (C a) = a := eval₂_C _ _

lemma commute (p : R →+* S) (x : R) (f : ℤ[X]) :
    p (atClass x f) = atClass (p x) f := by
  have e : p.comp (atClass x) = atClass (p x) :=
    Polynomial.ringHom_ext (by intro; simp) (by simp)
  exact DFunLike.congr_fun e f

def Presents (n : ℕ) (x : R) : Prop :=
  Function.Surjective (atClass x) ∧ ∀ f, atClass x f = 0 ↔ X^(n+1) ∣ f

lemma presents_zero (x : R) (hx : x = 0)
    (h : Function.Bijective (fun z : ℤ => z • (1 : R))) : Presents 0 x := by
  subst x
  simp only [zsmul_eq_mul, mul_one] at h
  constructor
  · intro y
    obtain ⟨a,rfl⟩ := h.2 y
    exact ⟨C a, atClass_C _ _⟩
  · intro f
    have e : atClass (0 : R) f = (f.coeff 0 : R) := eval₂_at_zero _
    rw [e, pow_one, X_dvd_iff]
    exact ⟨fun h' => h.1 (h'.trans (Int.cast_zero.symm)),fun h' => by rw [h',Int.cast_zero]⟩

lemma presents_succ (n : ℕ) (x : R) (p : R →+* S) (prev : Presents n (p x))
    (gen : ∀ y, p y = 0 → ∃ z : ℤ, z • x^(n+1) = y)
    (free : Function.Injective (fun z : ℤ => z • x^(n+1)))
    (nil : x^(n+1+1) = 0) : Presents (n+1) x := by
  constructor
  · intro y
    obtain ⟨f,hf⟩ := prev.1 (p y)
    obtain ⟨z,hz⟩ := gen (y - atClass x f) (by rw [map_sub, commute, hf, sub_self])
    refine ⟨f + C z * X^(n+1), ?_⟩
    rw [map_add,map_mul,map_pow,atClass_X,atClass_C,← zsmul_eq_mul,hz,add_sub_cancel]
  · intro f
    constructor
    · intro hf
      obtain ⟨g,rfl⟩ := (prev.2 f).mp (by rw [← commute,hf,map_zero])
      have hd : X ∣ g - C (g.coeff 0) := by rw [X_dvd_iff]; simp
      obtain ⟨a,ha⟩ := hd
      have eq := sub_eq_iff_eq_add.mp ha
      rw [eq,map_mul,map_pow,atClass_X,map_add,map_mul,atClass_X,atClass_C,
        mul_add,← mul_assoc,← pow_succ,nil,zero_mul,zero_add,mul_comm,← zsmul_eq_mul] at hf
      have hz : g.coeff 0 = 0 := free (hf.trans (zero_smul ℤ _).symm)
      rw [pow_succ]
      exact mul_dvd_mul_left _ (X_dvd_iff.mpr hz)
    · rintro ⟨g,rfl⟩
      rw [map_mul,map_pow,atClass_X,nil,zero_mul]

lemma presentationEquiv {n : ℕ} {x : R} (h : Presents n x) :
    ∃ e : truncatedPolynomial n ≃+* R, e (polynomialClass n X) = x := by
  have hz : ∀ f ∈ truncationIdeal n, atClass x f = 0 :=
    fun f hf => (h.2 f).mpr (Ideal.mem_span_singleton.mp hf)
  let e := Ideal.Quotient.lift _ _ hz
  have inj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact fun hf => Ideal.mem_span_singleton.mpr ((h.2 f).mp hf)
  have surj : Function.Surjective e := by
    intro y
    obtain ⟨f,rfl⟩ := h.1 y
    exact ⟨polynomialClass n f,rfl⟩
  exact ⟨RingEquiv.ofBijective e ⟨inj,surj⟩,atClass_X x⟩
end Algebra

@[instance_reducible] def kRing (t : Binary.{0}) (ht : TensorRing t) (n : ℕ)
    [CompactSpace (CPn n)] [T2Space (CPn n)] : CommRing (K0 (CPn n)) where
  __ := BundleKSpec.groupStructure
  mul := fun x y => t _ x y
  one := line _
  mul_assoc := ht.assoc
  mul_comm := ht.comm
  one_mul := ht.unit
  mul_one x := (ht.comm _ _).trans (ht.unit _)
  zero_mul x := by change t _ 0 x = 0; rw [map_zero]; rfl
  mul_zero x := map_zero (t _ x)
  left_distrib x := map_add (t _ x)
  right_distrib x y z := by change t _ (x+y) z = _; rw [map_add]; rfl

lemma ofPresents (t : Binary.{0}) (ht : TensorRing t)
    (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ)
    [CompactSpace (CPn n)] [T2Space (CPn n)]
    (h : let := kRing t ht n; Presents n (u T d n)) : Presentation t T d n := by
  let := kRing t ht n
  obtain ⟨e,he⟩ := presentationEquiv h
  exact ⟨e.toAddEquiv,map_one e,map_mul e,he⟩

open PeriodicTheory RelativeSequence JointGeometry.Spectra.Specs

def origin : CPn 0 := complexEquiv 0 (projectiveOrigin 0)

instance pointSpace : Subsingleton (CPn 0) :=
  (complexEquiv 0).symm.injective.subsingleton

def pick : C(Unit, CPn 0) := ContinuousMap.const _ origin

lemma pick_inj : Function.Injective (pb pick) := by
  let g : C(CPn 0,Unit) := ContinuousMap.const _ ()
  have e : pick.comp g = ContinuousMap.id _ := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  apply Function.LeftInverse.injective (g := pb g)
  intro z
  rw [pb_comp,e,pb_id]

lemma pointClass (T : UniversalLine) (d : T.dual.rank = 1) : u T d 0 = 0 := by
  apply pick_inj
  apply pointRank.injective
  rw [u,map_sub,pb_of,(tensorRing.natural pick _ (pb_of _)).1,map_sub,
    ConnectiveK.pt_rank,map_zero,map_zero]
  change ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = 0
  decide

lemma pointBasis : Function.Bijective (fun z : ℤ => z • line (CPn 0)) := by
  have h (z : ℤ) : rankAt ℂ () (pb pick (z • line (CPn 0))) = z := by
    rw [map_zsmul,(tensorRing.natural pick _ (pb_of _)).1,map_zsmul,
      ConnectiveK.pt_rank,smul_eq_mul,mul_one]
  exact ⟨fun a b e => (h a).symm.trans ((congrArg (fun v => rankAt ℂ () (pb pick v)) e).trans (h b)),
    fun y => ⟨_,pick_inj (pointRank.injective (h (rankAt ℂ () (pb pick y))))⟩⟩

lemma pointOdd : Subsingleton (reducedKU 1 (pointed (CPn 0))) := by
  have h : Nice (pointed (CPn 0)) := ⟨(plusGood _).compact,(plusGood _).sep⟩
  let f : BasedMap S0 (pointed (CPn 0)) :=
    ⟨⟨Sum.map pick id, pick.continuous.sumMap continuous_id⟩,rfl⟩
  have e : IsHomeomorph f.hom := by
    let := niceZero.1
    let := h.2
    refine isHomeomorph_iff_continuous_bijective.mpr ⟨f.hom.continuous,?_⟩
    change Function.Bijective (Sum.map pick id)
    exact Function.Bijective.sumMap
      ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨(),Subsingleton.elim _ _⟩⟩
      Function.bijective_id
  let : Subsingleton (H 1 S0) := oddBase
  exact (maps_excision 1 niceZero h f e).1.subsingleton

lemma pointPresentation (t : Binary.{0}) (ht : TensorRing t)
    (T : UniversalLine) (d : T.dual.rank = 1) : Presentation t T d 0 := by
  apply ofPresents t ht
  let := kRing t ht 0
  exact presents_zero _ (pointClass T d) pointBasis

local instance ringCP (n : ℕ) : CommRing (K0 (CPn n)) := kRing times tensorRing n

def rho (n : ℕ) : K0 (CPn (n+1)) →+* K0 (CPn n) :=
  let f := ComplexProjective.inc (Nat.le_succ n)
  { pb f with
    map_one' := (tensorRing.natural f _ (pb_of f)).1
    map_mul' := (tensorRing.natural f _ (pb_of f)).2 }

lemma rho_u (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) :
    rho n (u T d (n+1)) = u T d n := by
  obtain ⟨f,hf,p,⟨hp,he⟩,_⟩ := restrictions times tensorRing T d n
  have e : f = ComplexProjective.inc (Nat.le_succ n) := ContinuousMap.ext hf
  subst f
  have eq := (BundleGroup.pull _).unique (pb_of _) hp
  change pb _ _ = _
  rw [eq,he]

/-- The top cell calculation needed for the induction. -/
def TopCell (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) : Prop :=
  let v := u T d (n+1)
  (∀ y, rho n y = 0 → ∃ z : ℤ, z • v^(n+1) = y) ∧
    Function.Injective (fun z : ℤ => z • v^(n+1)) ∧
    ∀ y, rho n y = 0 → y * v = 0

lemma fromCells (T : UniversalLine) (d : T.dual.rank = 1)
    (h : ∀ n, TopCell T d n) (n : ℕ) : Presents n (u T d n) := by
  induction n with
  | zero => exact presents_zero _ (pointClass T d) pointBasis
  | succ n ih =>
    obtain ⟨gen,free,ann⟩ := h n
    refine presents_succ n _ (rho n) (by rw [rho_u]; exact ih) gen free ?_
    rw [pow_succ]
    apply ann
    rw [map_pow,rho_u]
    have hz := (ih.2 (Polynomial.X ^ (n+1))).mpr dvd_rfl
    rwa [map_pow,atClass_X] at hz

lemma assemble
    (odd : ∀ n, Subsingleton (reducedKU 1 (pointed (CPn (n+1)))))
    (cells : ∀ T : UniversalLine, LineClass.Taut T → T.rank = 1 →
      ∀ d : T.dual.rank = 1, ∀ n, TopCell T d n) : result := by
  obtain ⟨_,_,_,a,c,hc,_,_,dual,_⟩ := ComplexProjective.calculation
  refine ⟨hc.1,compact,hausdorff,?_,times,tensorRing,?_⟩
  · rintro (_|n)
    · exact pointOdd
    · exact odd n
  · intro T ht h
    obtain ⟨d,_⟩ := dual T ht h
    exact ⟨d,fun n => ofPresents times tensorRing T d n (fromCells T d (cells T ht h d) n),
      restrictions times tensorRing T d⟩

section Odd
open P202.Homology.CellLocalization P202.ComplexProjective P202.Cellular Topology Set Filter
open scoped OnePoint

lemma nicePlus (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    Nice (pointed X) := ⟨(plusGood _).compact,(plusGood _).sep⟩

lemma transportOdd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [CompactSpace X] [T2Space Y] [CompactSpace Y] (e : X ≃ₜ Y)
    (h : Subsingleton (H 1 (pointed X))) : Subsingleton (H 1 (pointed Y)) := by
  let f : BasedMap (pointed X) (pointed Y) :=
    ⟨⟨Sum.map e id, e.continuous.sumMap continuous_id⟩,rfl⟩
  let := (nicePlus X).1
  let := (nicePlus Y).2
  have hf : IsHomeomorph f.hom := isHomeomorph_iff_continuous_bijective.mpr
    ⟨f.hom.continuous,e.bijective.sumMap Function.bijective_id⟩
  exact (maps_excision 1 (nicePlus X) (nicePlus Y) f hf).1.subsingleton

lemma niceSphere (m : ℕ) : Nice (PowerSpec.sphere m) :=
  ⟨(PowerSlot.spheres m).1,(PowerSlot.spheres m).2.1⟩

lemma sphereGroups (m : ℕ) : Subsingleton (H 1 (PowerSpec.sphere (2*m))) ∧
    Nonempty (ℤ ≃+ H 0 (PowerSpec.sphere (2*m))) := by
  induction m with
  | zero =>
    let b : Bool → Unit ⊕ PUnit := fun a => if a then .inl () else .inr PUnit.unit
    let f : BasedMap (PowerSpec.sphere 0) S0 := ⟨⟨b,show Continuous b from continuous_of_discreteTopology⟩,rfl⟩
    have bij : Function.Bijective b := by
      constructor
      · intro x y
        cases x <;> cases y <;> simp [b]
      · rintro (⟨⟩|⟨⟩)
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
    let := (niceSphere 0).1
    let := niceZero.2
    have hf : IsHomeomorph f.hom :=
      isHomeomorph_iff_continuous_bijective.mpr ⟨f.hom.continuous,bij⟩
    let : Subsingleton (H 1 S0) := oddBase
    refine ⟨(maps_excision 1 (niceSphere 0) niceZero f hf).2.subsingleton,?_⟩
    exact ⟨rankIso.choose.trans (AddEquiv.ofBijective _
      (maps_excision 0 (niceSphere 0) niceZero f hf))⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    obtain ⟨h,⟨e⟩⟩ := ih
    let : Subsingleton (G 1 (PowerSpec.sphere (2*m))) := h
    exact ⟨(raise _ (niceSphere (2*m)) 1).surjective.subsingleton,
      ⟨e.trans (raise _ (niceSphere (2*m)) 0)⟩⟩

lemma quotientChart (P : ProductSpec.Pair.{0}) (E : Type) [TopologicalSpace E] [T2Space E]
    (a : E → P.space) (ha : IsEmbedding a)
    (hr : Set.range a = P.subᶜ) :
    ∃ e : OnePoint (E) ≃ₜ Products.space P,
      e ∞ = (Products.space P).point := by
  let c := GluingSpec.collapse P.sub P.closed
  let z := (Products.space P).point
  let f : OnePoint (E) → Products.space P :=
    fun x => x.elim z (c ∘ a)
  have out (x) : a x ∈ P.subᶜ := hr ▸ Set.mem_range_self x
  have cont : Continuous f := by
    refine (OnePoint.continuous_iff f).mpr ⟨?_,c.continuous.comp ha.continuous⟩
    change Tendsto (c ∘ a) (coclosedCompact _) (nhds z)
    rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_left_iff]
    intro N hN
    obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp hN
    refine ⟨a ⁻¹' (c ⁻¹' Uᶜ), ?_, ?_⟩
    · rw [ha.isCompact_iff, image_preimage_eq_iff.mpr]
      · exact (ho.isClosed_compl.preimage c.continuous).isCompact
      · rw [hr]
        intro x hx h
        exact hx (((spaceModel P).base x h).symm ▸ hz)
    · intro x hx
      exact hU (not_not.mp hx)
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      cases x using OnePoint.rec <;> cases y using OnePoint.rec
      · exact fun _ => rfl
      · exact fun h => (outside P (out _) h.symm).elim
      · exact fun h => (outside P (out _) h).elim
      · intro h
        exact congrArg _ (ha.injective (ConnectiveK.collapse_faithful P _ _ h (out _)))
    · intro y
      rcases cover P y with rfl|⟨x,hx,rfl⟩
      · exact ⟨∞,rfl⟩
      · rw [← hr] at hx
        obtain ⟨v,rfl⟩ := hx
        exact ⟨↑v,rfl⟩
  exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨cont,bij⟩).homeomorph,rfl⟩

lemma relativeGroups (m : ℕ) (h : IsClosed (lowerSpace m m)) :
    Subsingleton (H 1 (pairSpace (lowerSpace m m) h)) ∧
    Nonempty (ℤ ≃+ H 0 (pairSpace (lowerSpace m m) h)) := by
  let P : ProductSpec.Pair := {space := Space m, sub := lowerSpace m m, closed := h}
  let r := (realComplexIsometry m).toHomeomorph.trans
    (PiLp.homeomorph 2 (fun _ : Fin m => ℂ))
  let a := affineChart m m le_rfl
  have hr : range (a ∘ r) = P.subᶜ := by
    rw [range_comp, r.surjective.range_eq, image_univ]
    change range (affineChart m m le_rfl) = (lowerSpace m m)ᶜ
    rw [affineChart_range,stratum,lowerSpace_top]
    ext x; exact ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  obtain ⟨e,he⟩ := quotientChart P (OrthogonalSpec.V (2*m)) (a ∘ r)
    ((affineChart_embedding _ _ _).comp r.isEmbedding) hr
  obtain ⟨s,hs⟩ := Assembly.sphere_chart (2*m)
  let g := s.symm.trans e
  let f : BasedMap (PowerSpec.sphere (2*m)) (Products.space P) :=
    ⟨⟨g,g.continuous⟩,by change e (s.symm _) = _; rw [← hs,s.symm_apply_apply,he]⟩
  obtain ⟨ho,⟨v⟩⟩ := sphereGroups m
  exact ⟨(maps_excision 1 (niceSphere _) (nicePair P) f g.isHomeomorph).1.subsingleton,
    ⟨v.trans (AddEquiv.ofBijective _
      (maps_excision 0 (niceSphere _) (nicePair P) f g.isHomeomorph)).symm⟩⟩

lemma lowerCW (m : ℕ) :
    ∃ c : CWStructure (Space m), let := c
      ∃ A : Subcomplex (Space m), A.carrier = lowerSpace m m := by
  obtain ⟨c,l,h,_,_⟩ := P202.ComplexProjective.cellStructure m
  let := c
  refine ⟨c,skeletalSubcomplex (Space m) (2*m),?_⟩
  rw [skeletalSubcomplex_carrier]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    rw [h] at hb
    have eq := (l i b).property
    exact lowerSpace_mono m (by omega) hb.1
  · intro hx
    rw [lowerSpace_partition] at hx
    obtain ⟨r,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hr,hx⟩ := mem_iUnion.mp hx
    let b : CellIndex m (2*r.val) := ⟨r,rfl⟩
    refine mem_iUnion.mpr ⟨2*r.val,mem_iUnion.mpr ⟨by omega,
      mem_iUnion.mpr ⟨(l _).symm b,?_⟩⟩⟩
    rw [h,Equiv.apply_symm_apply]
    exact hx

lemma oddStep {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [CWStructure X] (A : Subcomplex X) (h : IsClosed A.carrier)
    (hA : Subsingleton (H 1 (pointed A.carrier)))
    (hQ : Subsingleton (H 1 (pairSpace A.carrier h))) :
    Subsingleton (H 1 (pointed X)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ex⟩ := PeriodicTheory.pairs X A h
  have zero (x : H 1 (pointed X)) : x = 0 := by
    obtain ⟨y,rfl⟩ := ((ex 1).1 x).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0,map_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem oddSpace (m : ℕ) : Subsingleton (H 1 (pointed (Space m))) := by
  induction m with
  | zero => exact transportOdd (complexEquiv 0).symm pointOdd
  | succ n ih =>
    obtain ⟨c,A,he⟩ := lowerCW (n+1)
    let := c
    have hr := inclusion_range (n+1) n (Nat.le_succ n)
    have emb := inclusion_embedding (n+1) n (Nat.le_succ n)
    have h : IsClosed A.carrier := by
      rw [he,← hr]
      exact (isCompact_range emb.continuous).isClosed
    let := isCompact_iff_compactSpace.mp h.isCompact
    apply oddStep A h
    · exact transportOdd (emb.toHomeomorph.trans (.setCongr (hr.trans he.symm))) ih
    · generalize A.carrier = D at h he ⊢
      subst D
      exact (relativeGroups _ _).1

theorem oddK (n : ℕ) : Subsingleton (reducedKU 1 (pointed (CPn n))) :=
  transportOdd (complexEquiv n) (oddSpace n)

def closedPair {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (D : Set X) (h : IsClosed D) : ProductSpec.Pair where
  space := X
  sub := D
  closed := h

lemma pairKernel {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [CWStructure X] (A : Subcomplex X) (h : IsClosed A.carrier)
    [CompactSpace A.carrier] (ho : Subsingleton (H 1 (pointed A.carrier))) :
    Function.Injective (forgetR (closedPair A.carrier h)) ∧
      ∀ x, pb (RelativeKSpec.inc A.carrier) x = 0 ↔
        ∃ y, forgetR (closedPair A.carrier h) y = x := by
  let D := A.carrier
  let P := closedPair D h
  let i := incl D
  let j := extend (GluingSpec.collapse D h)
  obtain ⟨_,_,_,_,_,_,_,_,ha,hx,hq,_,ex⟩ := PeriodicTheory.pairs X A h
  obtain ⟨_,_,_,_,_,_,_,_,e,a,p,v,b,w,_,_,hp,hv,hb,hw,ep,ev⟩ := RelativeSequence.sequence A h
  have pe : p = maps 0 ha hx i := rp_unique ha hx i hp
  have ve : v = maps 0 hx hq j := rp_unique hx hq j hv
  have be : b = pb (RelativeKSpec.inc D) := (BundleGroup.pull _).unique hb (pb_of _)
  let := hq.1
  let := hq.2
  have we : w = pb (GluingSpec.collapse D h) :=
    (BundleGroup.pull _).unique hw (pb_of _)
  have eq (y) : e (v y) = forgetR P y := (ev y).trans (DFunLike.congr_fun we y.val)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hv0 : v y = 0 := e.injective ((eq y).trans (hy.trans (map_zero e).symm))
    rw [ve] at hv0
    have inj (q : ℤ) (hs : Subsingleton (H q (pointed A.carrier))) :
        Function.Injective (maps (q+1) hx hq j) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro u hu
      obtain ⟨z,hz⟩ := ((ex q).2.2 u).mp hu
      rw [Subsingleton.elim z 0,map_zero] at hz
      exact hz.symm
    have hi := inj (-1) (show Subsingleton (H (-1) (pointed A.carrier)) from ho)
    rw [show (-1 : ℤ) + 1 = 0 by decide] at hi
    exact hi (hv0.trans (map_zero _).symm)
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [← be,← ep,map_eq_zero_iff _ a.injective, pe]
    erw [(ex 0).1]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,(eq y).symm.trans (congrArg e (DFunLike.congr_fun ve y))⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(DFunLike.congr_fun ve y).symm.trans (e.injective ((eq y).trans hy))⟩

lemma lowerClosed (n : ℕ) : IsClosed (lowerSpace (n+1) (n+1)) := by
  rw [← inclusion_range (n+1) n (Nat.le_succ n)]
  exact (isCompact_range (inclusion_continuous _ _ _)).isClosed

def topPair (n : ℕ) := closedPair _ (lowerClosed n)

instance lowerCompact (n : ℕ) : CompactSpace (lowerSpace (n+1) (n+1)) :=
  isCompact_iff_compactSpace.mp (lowerClosed n).isCompact

def subHomeo (n : ℕ) : Space n ≃ₜ lowerSpace (n+1) (n+1) :=
  (inclusion_embedding (n+1) n (Nat.le_succ n)).toHomeomorph.trans
    (.setCongr (inclusion_range (n+1) n (Nat.le_succ n)))

lemma topKernel (n : ℕ) :
    Function.Injective (forgetR (topPair n)) ∧
      ∀ x, pb (RelativeKSpec.inc (lowerSpace (n+1) (n+1))) x = 0 ↔
        ∃ y, forgetR (topPair n) y = x := by
  obtain ⟨c,A,he⟩ := lowerCW (n+1)
  let := c
  have hs : Subsingleton (H 1 (pointed (lowerSpace (n+1) (n+1)))) :=
    transportOdd (subHomeo n) (oddSpace n)
  have aux (D : Set (Space (n+1))) (hd : D = A.carrier) (h : IsClosed D)
      [CompactSpace D] (ho : Subsingleton (H 1 (pointed D))) :
      Function.Injective (forgetR (closedPair D h)) ∧
        ∀ x, pb (RelativeKSpec.inc D) x = 0 ↔ ∃ y, forgetR (closedPair D h) y = x := by
    subst D
    exact pairKernel A h ho
  exact aux _ he.symm (lowerClosed n) hs


lemma projectiveSquare (n : ℕ) (x : Space n) :
    ComplexProjective.inc (Nat.le_succ n) (complexEquiv n x) =
      complexEquiv (n+1) (P202.ComplexProjective.inclusion (n+1) n (Nat.le_succ n) x) := by
  obtain ⟨v,rfl⟩ := (quotientMap_quotient n).surjective x
  let w := inclusionVector (n+1) n (Nat.le_succ n) v.val
  have hn : w ≠ 0 := fun hz => v.property ((inclusionVector_injective _ _ (Nat.le_succ n))
    (hz.trans (map_zero _).symm))
  apply line_ext
  change (Projective.line v).space = (Projective.line (n := n+1) ⟨w,hn⟩).space
  rw [line_span,line_span]
  have hp : pad v.val = pad w := by
    funext j
    by_cases h : j < n+1
    · have h' : j < n+1+1 := by omega
      simp [pad,h,h',w,inclusionVector,show j ≤ n by omega]
    · by_cases h' : j < n+1+1 <;>
        simp [pad,h,h',w,inclusionVector,show ¬ j ≤ n by omega]
  rw [hp]

def asMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X,Y) :=
  ⟨e,e.continuous⟩

def pullEquiv {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (e : X ≃ₜ Y) : K0 Y ≃+ K0 X where
  toFun := pb (asMap e)
  invFun := pb (asMap e.symm)
  left_inv x := by
    rw [pb_comp,show (asMap e).comp (asMap e.symm) = ContinuousMap.id _
      from ContinuousMap.ext e.apply_symm_apply,pb_id]
  right_inv x := by
    rw [pb_comp,show (asMap e.symm).comp (asMap e) = ContinuousMap.id _
      from ContinuousMap.ext e.symm_apply_apply,pb_id]
  map_add' := map_add _

def layerMap (n : ℕ) : H 0 (Products.space (topPair n)) →+ K0 (CPn (n+1)) :=
  (pullEquiv (complexEquiv (n+1))).symm.toAddMonoidHom.comp (forgetR (topPair n))

lemma layerExact (n : ℕ) : Function.Injective (layerMap n) ∧
    ∀ x, rho n x = 0 ↔ ∃ y, layerMap n y = x := by
  refine ⟨(pullEquiv (complexEquiv (n+1))).symm.injective.comp (topKernel n).1,?_⟩
  intro x
  let a := pullEquiv (complexEquiv n)
  let b := pullEquiv (complexEquiv (n+1))
  let c := pullEquiv (subHomeo n)
  let i := RelativeKSpec.inc (lowerSpace (n+1) (n+1))
  have he : a (rho n x) = c (pb i (b x)) := by
    change pb (asMap (complexEquiv n)) (pb (ComplexProjective.inc (Nat.le_succ n)) x) =
      pb (asMap (subHomeo n)) (pb i (pb (asMap (complexEquiv (n+1))) x))
    rw [pb_comp,pb_comp,pb_comp]
    exact congrArg (fun f => pb f x) (ContinuousMap.ext (projectiveSquare n))
  rw [← map_eq_zero_iff a a.injective,he,map_eq_zero_iff c c.injective,(topKernel n).2]
  exact exists_congr fun y => (b.symm_apply_eq).symm

open scoped unitInterval
open ProductSpec (prod)
open GluingSpec (collapse)

lemma collapseContinuous (P : ProductSpec.Pair.{0}) (g : I × P.space → P.space)
    (hg : ∀ p : I × P.space, p.2 ∉ P.sub → ContinuousAt g p) :
    let Q := prod P (absolute P.space)
    Continuous (fun p : I × P.space => collapse Q.sub Q.closed (p.2,g p)) := by
  intro Q
  let c := collapse Q.sub Q.closed
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p.2 ∈ P.sub
  · apply tendsto_def.mpr
    intro U hu
    obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp hu
    let F := Prod.fst '' (c ⁻¹' Vᶜ)
    have hc : IsClosed F :=
      ((ho.isClosed_compl.preimage c.continuous).isCompact.image continuous_fst).isClosed
    have hp' : p.2 ∉ F := by
      rintro ⟨⟨x,y⟩,hy,eq⟩
      change x = p.2 at eq
      subst x
      apply hy
      have e : c (p.2,y) = c (p.2,g p) :=
        ((spaceModel Q).base _ (Or.inl h)).trans ((spaceModel Q).base _ (Or.inl h)).symm
      rw [e]
      exact hp
    refine mem_of_superset ((hc.isOpen_compl.preimage continuous_snd).mem_nhds
      (show p ∈ Prod.snd ⁻¹' Fᶜ from hp')) ?_
    intro q hq
    apply hv
    by_contra hn
    exact hq ⟨(q.2,g q),hn,rfl⟩
  · exact c.continuous.continuousAt.comp (continuousAt_snd.prodMk_nhds (hg p h))

lemma actionOnLayer (P : ProductSpec.Pair.{0}) (v : K0 P.space) (y : H 0 (Products.space P))
    (x₀ : P.space) (hzero : pb (ContinuousMap.const P.space x₀) v = 0)
    (g : I × P.space → P.space)
    (hg : ∀ p : I × P.space, p.2 ∉ P.sub → ContinuousAt g p)
    (g0 : ∀ x ∉ P.sub, g (0,x) = x)
    (g1 : ∀ x ∉ P.sub, g (1,x) = x₀) :
    times P.space (forgetR P y) v = 0 := by
  let Q := prod P (absolute P.space)
  let c := collapse Q.sub Q.closed
  let k := (ContinuousMap.id P.space).prodMap (ContinuousMap.const P.space x₀)
  let d := diag P.space
  have h : (c.comp d).Homotopic (c.comp (k.comp d)) := by
    refine ⟨⟨⟨_,collapseContinuous P g hg⟩,?_,?_⟩⟩
    · intro x
      change c (x,g (0,x)) = c (x,x)
      by_cases hx : x ∈ P.sub
      · exact ((spaceModel Q).base _ (Or.inl hx)).trans ((spaceModel Q).base _ (Or.inl hx)).symm
      rw [g0 x hx]
    · intro x
      change c (x,g (1,x)) = c (x,x₀)
      by_cases hx : x ∈ P.sub
      · exact ((spaceModel Q).base _ (Or.inl hx)).trans ((spaceModel Q).base _ (Or.inl hx)).symm
      rw [g1 x hx]
  obtain ⟨z,hz⟩ := (emptyEquiv (absolute P.space) rfl).2 v
  let w := boxK P (absolute P.space) y z
  have hw : pb c w.val = cross (forgetR P y) v :=
    (forget_mul _ _ y z).trans (by rw [hz]; rfl)
  have eq := BundleGroup.homotopy _ _ _ _ h (pb_of _) (pb_of _)
  erw [times_eq,← hw,pb_comp d c,eq,← pb_comp (k.comp d) c,hw,← pb_comp d k]
  have e := cross_nat (ContinuousMap.id P.space) (ContinuousMap.const P.space x₀) (forgetR P y) v
  rw [pb_id,hzero,map_zero] at e
  rw [show pb k _ = 0 from e.symm,map_zero]


lemma pointPull (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) (x : CPn n) :
    pb (ContinuousMap.const Unit x) (u T d n) = 0 := by
  apply pointRank.injective
  rw [u,map_sub,pb_of,(tensorRing.natural _ _ (pb_of _)).1,map_sub,
    ConnectiveK.pt_rank,map_zero]
  change ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = 0
  decide

lemma topAction (n : ℕ) (v : K0 (Space (n+1)))
    (hv : ∀ x, pb (ContinuousMap.const Unit x) v = 0)
    (y : H 0 (Products.space (topPair n))) :
    times _ (forgetR (topPair n) y) v = 0 := by
  let m := n+1
  let a := affineChart m m le_rfl
  let r := ratios m m le_rfl
  let g : I × Space m → Space m := fun p => a ((1 - (p.1 : ℝ)) • r p.2)
  have ha (x : Space m) (h : x ∉ (topPair n).sub) : ∃ z, a z = x := by
    change x ∈ range (affineChart m m le_rfl)
    rw [affineChart_range,stratum,lowerSpace_top]
    exact ⟨trivial,h⟩
  apply actionOnLayer (topPair n) v y (a 0) _ g
  · intro p h
    have hr : ContinuousAt r p.2 := by
      obtain ⟨z,hz⟩ := ha _ h
      rw [← hz]
      exact ratios_continuousAt m m le_rfl
        ⟨coordinateVector m m z 1,coordinateVector_nonzero m m le_rfl z⟩ (by simp [coordinateVector])
    exact (affineChart_continuous m m le_rfl).continuousAt.comp
      ((continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt).smul
        (hr.comp continuousAt_snd))
  · intro x h
    obtain ⟨z,rfl⟩ := ha _ h
    change a ((1 - ((0 : I) : ℝ)) • ratios m m le_rfl (affineChart m m le_rfl z)) = a z
    simp [ratios_affineChart]
  · intro x _
    change a ((1 - ((1 : I) : ℝ)) • r x) = a 0
    simp
  · have eq := pb_comp (ContinuousMap.const (Space m) ()) (ContinuousMap.const Unit (a 0)) v
    rw [hv,map_zero] at eq
    exact eq.symm

lemma annihilate (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ)
    (x : K0 (CPn (n+1))) (hx : rho n x = 0) : x * u T d (n+1) = 0 := by
  obtain ⟨y,rfl⟩ := ((layerExact n).2 x).mp hx
  let e := complexEquiv (n+1)
  let f := asMap e
  apply (pullEquiv e).injective
  rw [map_zero]
  change pb f (times _ _ _) = 0
  rw [(tensorRing.natural f _ (pb_of f)).2]
  have eq : pb f (layerMap n y) = forgetR (topPair n) y :=
    (pullEquiv e).apply_symm_apply _
  rw [eq]
  apply topAction
  intro x
  rw [pb_comp]
  exact pointPull T d _ (f x)

theorem nilpotent (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) :
    u T d n ^ (n+1) = 0 := by
  induction n with
  | zero => rw [pow_one,pointClass]
  | succ n ih =>
    rw [pow_succ]
    apply annihilate
    rw [map_pow,rho_u,ih]


/-- The normalized top power is a relative class since its restriction is zero. -/
lemma topLift (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) :
    ∃! y, layerMap n y = u T d (n+1) ^ (n+1) := by
  have h : rho n (u T d (n+1) ^ (n+1)) = 0 := by
    rw [map_pow,rho_u,nilpotent]
  obtain ⟨y,hy⟩ := ((layerExact n).2 _).mp h
  exact ⟨y,hy,fun _ hz => (layerExact n).1 (hz.trans hy.symm)⟩

def liftPower (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) :=
  (topLift T d n).exists.choose

lemma layerGenerator (n : ℕ) : Nonempty (ℤ ≃+ H 0 (Products.space (topPair n))) :=
  (relativeGroups (n+1) (lowerClosed n)).2

lemma topCellOfPrimitive (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ)
    (h : Function.Surjective (fun z : ℤ => z • liftPower T d n)) :
    TopCell T d n := by
  have hl : layerMap n (liftPower T d n) = u T d (n+1) ^ (n+1) :=
    (topLift T d n).exists.choose_spec
  obtain ⟨e⟩ := layerGenerator n
  have hn : e.symm (liftPower T d n) ≠ 0 := by
    obtain ⟨z,hz⟩ := h (e 1)
    have hz' := congrArg e.symm hz
    rw [map_zsmul,e.symm_apply_apply] at hz'
    intro he
    rw [he,smul_zero] at hz'
    exact zero_ne_one hz'
  refine ⟨?_,?_,annihilate T d n⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := ((layerExact n).2 x).mp hx
    obtain ⟨z,rfl⟩ := h y
    exact ⟨z,by rw [map_zsmul,hl]⟩
  · intro a b hab
    have he : a • liftPower T d n = b • liftPower T d n := by
      apply (layerExact n).1
      rw [map_zsmul,map_zsmul,hl]
      exact hab
    have eq := congrArg e.symm he
    rw [map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul] at eq
    exact mul_right_cancel₀ hn eq

lemma ofPrimitivePowers
    (h : ∀ T : UniversalLine, LineClass.Taut T → T.rank = 1 →
      ∀ d : T.dual.rank = 1, ∀ n, Function.Surjective (fun z : ℤ => z • liftPower T d n)) :
    result :=
  assemble (fun n => oddK (n+1)) fun T ht hr d n =>
    topCellOfPrimitive T d n (h T ht hr d n)


section First
open Bundle BundleGroup FamilyLoops.DualLine

lemma classifyOnSurface {X : Type} [TopologicalSpace X] [CWStructure X]
    (dim : HasDimensionLE X 2)
    (T : UniversalLine) (ht : LineClass.Taut T) (hr : T.rank = 1)
    (V : JointTopology.VBundle ℂ X) (hv : V.rank = 1) :
    ∃ f : C(X,CPn 1), Nonempty (V.Iso (T.dual.pullback ((stage 1).comp f))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,univ⟩ := LineClasses.classification
  obtain ⟨_,h,_⟩ := univ T ht hr
  obtain ⟨a,ha⟩ := h.1 V hv
  obtain ⟨S,_⟩ := LineSpaces.complexCells
  let := S.cw
  let E := skeletalSubcomplex X 0
  have emp : E.carrier = ∅ := by
    unfold E; rw [skeletalSubcomplex_carrier]
    simp [skeletonLT]
  obtain ⟨b,hb,⟨H⟩⟩ := P202.Topology.mapIntoSkeleton 2 E a dim
    (by intro i; simp [emp,Set.MapsTo])
  obtain ⟨A,ra,ca,emb,_⟩ := S.stages 2
  have ran : range b ⊆ range (stage 1) := by
    change range b ⊆ range (Grass.extendPlane (𝕜 := ℂ) (r := 1) (s := ↑(2 : ℕ)) le_top)
    rw [← ra]
    refine hb.trans ?_
    intro x hx
    simp only [skeleton,mem_iUnion] at hx
    obtain ⟨j,hj,c,hc⟩ := hx
    have hd := S.dimension j c
    simp [Grass.Schubert.dim] at hd
    have hc' : c ∈ A.cells j := by
      rw [ca]
      simp [Grass.Schubert.bounded,Fin.forall_fin_one]
      omega
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨c,hc'⟩,hc⟩⟩
  let f : C(X,CPn 1) :=
    ⟨fun x => emb.toHomeomorph.symm ⟨b x,ran (mem_range_self x)⟩,
      emb.toHomeomorph.symm.continuous.comp (b.continuous.subtype_mk _)⟩
  have eq : (stage 1).comp f = b := ContinuousMap.ext fun x =>
    congrArg Subtype.val (emb.toHomeomorph.apply_symm_apply ⟨b x,ran (mem_range_self x)⟩)
  have hi := (h.2 a b).mpr ⟨H.toHomotopy⟩
  refine ⟨f,?_⟩
  rw [eq]
  obtain ⟨l⟩ := ha
  obtain ⟨k⟩ := hi
  exact ⟨⟨fun x => (l.equiv x).trans (k.equiv x),k.continuous.comp l.continuous,
    l.continuous_inv.comp k.continuous_inv⟩⟩

def projSphere : BottSpec.S2 ≃ₜ Space 1 := by
  let a : ℂ ≃ₜ (Fin 1 → ℂ) :=
    { toFun := fun z _ => z
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun i => congrArg v (Subsingleton.elim _ _)
      continuous_toFun := continuous_pi fun _ => continuous_id
      continuous_invFun := continuous_apply _ }
  let x := P202.ComplexProjective.inclusion 1 0 (by decide) (projectiveOrigin 0)
  refine OnePoint.equivOfIsEmbeddingOfRangeEq x (affineChart 1 1 le_rfl ∘ a)
    ((affineChart_embedding _ _ _).comp a.isEmbedding) ?_
  have eq : lowerSpace 1 1 = {x} := by
    rw [← inclusion_range 1 0 (by decide)]
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact congrArg _ (Subsingleton.elim z (projectiveOrigin 0))
    · rintro rfl
      exact ⟨_,rfl⟩
  rw [range_comp,a.surjective.range_eq,image_univ,affineChart_range,stratum,lowerSpace_top,eq]
  ext y
  exact ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩

lemma lineDimension : ∃ c : CWStructure (Space 1), let := c
    HasDimensionLE (Space 1) 2 := by
  obtain ⟨c,l,_⟩ := P202.ComplexProjective.cellStructure 1
  let := c
  refine ⟨c,?_⟩
  change skeleton (Space 1) 2 = univ
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ ⋃ i, ⋃ b : Cell (Space 1) i, openCell (Space 1) i b := by
    rw [c.cover]; trivial
  simp only [mem_iUnion] at hx
  obtain ⟨i,b,hb⟩ := hx
  have hi := (l i b).property
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨by omega,mem_iUnion.mpr ⟨b,hb⟩⟩⟩


lemma vPull {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (E : JointTopology.VBundle ℂ Y) (f : C(X,Y)) (p : Z → X) (hp : Continuous p)
    (v : ∀ z, E.E (f (p z))) :
    Continuous (fun z => (⟨p z,v z⟩ : (E.pullback f).Total)) ↔
      Continuous (fun z => (⟨f (p z),v z⟩ : E.Total)) :=
  ⟨fun h => (Pullback.continuous_lift E.F E.E f).comp h,
   fun h => (inducing_pullbackTotalSpaceEmbedding E.F E.E f).continuous_iff.mpr (hp.prodMk h)⟩

lemma planeGood {Z : Type} [TopologicalSpace Z]
    (V : UniversalLine) (hv : V.rank = 1) (p : Z → LineSpaces.Infinite ℂ) (hp : Continuous p)
    (v : ∀ z, V.E (p z)) :
    BundleGroup.Good (plane V hv) p v ↔ Continuous (fun z => (⟨p z,v z⟩ : V.Total)) := by
  let q : Z → Level (plane V hv).rank 1 := fun z => ⟨p z,rfl⟩
  exact (Transport.level_cont _ _ q v).trans
    (vPull V ⟨Subtype.val,continuous_subtype_val⟩ q (hp.subtype_mk _) v)

lemma isoGoodV {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {V W : JointTopology.VBundle ℂ X} (e : V.Iso W) (p : Z → X) (v : ∀ z, W.E (p z)) :
    Continuous (fun z => (⟨p z,v z⟩ : W.Total)) ↔
      Continuous (fun z => (⟨p z,(e.equiv (p z)).symm (v z)⟩ : V.Total)) := by
  refine ⟨fun h => e.continuous_inv.comp h,fun h => ?_⟩
  have k := e.continuous.comp h
  simpa only [Function.comp_def,LinearEquiv.apply_symm_apply] using k

lemma betaPull (T : UniversalLine) (ht : LineClass.Taut T) (hr : T.rank = 1)
    (d : T.dual.rank = 1) : ∃ f : C(BottSpec.S2,CPn 1), pb f (u T d 1) = BottSpec.beta := by
  obtain ⟨c,dim⟩ := lineDimension
  let := c
  let b := asMap projSphere.symm
  let l : C(Space 1,L) := ⟨fun x => liftPoint (b x),b.continuous.subtype_mk _⟩
  have hW : W.rank = 1 := model.symm.toLinearEquiv.finrank_eq.trans (by change Module.finrank ℂ (Fin 1 → ℂ) = 1; simp)
  obtain ⟨f,⟨e⟩⟩ := classifyOnSurface dim T ht hr (W.pullback l) hW
  have eq : pb f (u T d 1) = pb b BottSpec.beta := by
    rw [u,BottSpec.beta,map_sub,map_sub,pb_of f,pb_of b,(tensorRing.natural f _ (pb_of f)).1]
    erw [(tensorRing.natural b _ (pb_of b)).1]
    apply congrArg (· - Products.line _)
    apply BundleK.ofBundle_iso
    refine isoOf (fun x => (e.equiv x).symm.trans (assembly (b x))) ?_
    intro Z _ p hp v
    refine (pulled ((plane T.dual d).pullback (stage 1)) f p hp v).trans ?_
    refine (pulled (plane T.dual d) (stage 1) (fun z => f (p z)) (f.continuous.comp hp) v).trans ?_
    refine (planeGood T.dual d (fun z => stage 1 (f (p z))) ((stage 1).continuous.comp (f.continuous.comp hp)) v).trans ?_
    refine (vPull T.dual ((stage 1).comp f) p hp v).symm.trans ?_
    refine (isoGoodV e p v).trans ?_
    refine (vPull W l p hp (fun z => (e.equiv (p z)).symm (v z))).trans ?_
    exact (assemblyGood (fun z => b (p z)) (b.continuous.comp hp) (fun z => (e.equiv (p z)).symm (v z))).trans (pulled BottSpec.H.dual b p hp _).symm
  refine ⟨f.comp (asMap projSphere),?_⟩
  rw [← pb_comp,eq,pb_comp,show b.comp (asMap projSphere) = ContinuousMap.id _
    from ContinuousMap.ext projSphere.symm_apply_apply,pb_id]


lemma betaPrimitive (z : ℤ) (x : K0 BottSpec.S2) (h : z • x = BottSpec.beta) :
    ∃ k : ℤ, z*k = 1 := by
  have inj (a b : ℤ) (he : a • BottSpec.beta = b • BottSpec.beta) : a = b :=
    ConnectiveK.beta_bijective.1 (Subtype.ext he)
  have hn : z ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at h
    exact zero_ne_one (inj 0 1 (by rw [zero_smul,one_smul,h]))
  have hx : evaluation ℂ (∞ : BottSpec.S2) x = 0 := by
    have r := (BundleK.evaluation_zero_iff _ _).mp ConnectiveK.beta_reduced
    rw [← h,map_zsmul,smul_eq_mul] at r
    exact (BundleK.evaluation_zero_iff _ _).mpr ((mul_eq_zero.mp r).resolve_left hn)
  obtain ⟨k,hk⟩ := ConnectiveK.beta_bijective.2 ⟨x,hx⟩
  have ex : k • BottSpec.beta = x := congrArg Subtype.val hk
  exact ⟨k,inj _ _ (by rw [mul_smul,ex,h,one_smul])⟩

def Generates {A : Type*} [AddCommGroup A] (x : A) :=
  Function.Surjective (fun z : ℤ => z • x)

lemma cyclicDetect {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : ℤ ≃+ A)
    (f : A →+ B) (x : A) (h : ∀ z : ℤ, ∀ y : B, z • y = f x → ∃ k : ℤ, z*k = 1) :
    Generates x := by
  have eq (y : A) : e.symm y • e 1 = y := by
    rw [← map_zsmul,smul_eq_mul,mul_one,e.apply_symm_apply]
  obtain ⟨k,hk⟩ := h (e.symm x) (f (e 1)) (by rw [← map_zsmul,eq])
  intro y
  refine ⟨e.symm y * k,?_⟩
  change (e.symm y * k) • x = y
  conv_lhs => rhs; rw [← eq x]
  rw [← mul_smul,mul_assoc,mul_comm k,hk,mul_one,eq]

lemma firstPrimitive (T : UniversalLine) (ht : LineClass.Taut T) (hr : T.rank = 1)
    (d : T.dual.rank = 1) : Generates (liftPower T d 0) := by
  obtain ⟨f,hf⟩ := betaPull T ht hr d
  obtain ⟨e⟩ := layerGenerator 0
  apply cyclicDetect e ((pb f).comp (layerMap 0))
  intro z y h
  have he : layerMap 0 (liftPower T d 0) = u T d 1 ^ (0+1) := (topLift T d 0).exists.choose_spec
  rw [AddMonoidHom.comp_apply,he,pow_one,hf] at h
  exact betaPrimitive z y h

end First
open ProductSpec (Pair)
open BottSpec (S2 beta)

lemma Generates.map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {x : A} (h : Generates x) (f : A →+ B) (hf : Function.Surjective f) :
    Generates (f x) := by
  intro y
  obtain ⟨a,rfl⟩ := hf y
  obtain ⟨z,rfl⟩ := h a
  exact ⟨z,(map_zsmul f z x).symm⟩

lemma Generates.of_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {x : A} (f : A →+ B) (hf : Function.Injective f) (h : Generates (f x)) :
    Generates x := by
  intro y
  obtain ⟨z,hz⟩ := h (f y)
  exact ⟨z,hf ((map_zsmul f z x).trans hz)⟩

lemma resBij (P Q : ProductSpec.Pair.{0}) (f : C(P.space,Q.space)) h
    (hf : Set.BijOn f P.subᶜ Q.subᶜ) : Function.Bijective (res P Q f h) := by
  obtain ⟨g,e,_,b⟩ := pairMaps P Q f h
  have eq : res P Q f h = maps 0 (nicePair P) (nicePair Q) g := by
    ext x
    exact res_val P Q f h g.hom (fun z => (e z).symm) g.point_eq.symm x
  rw [eq]
  exact (b hf).2 0

lemma prodBij {P Q U V : ProductSpec.Pair.{0}}
    {f : C(P.space,U.space)} {g : C(Q.space,V.space)}
    (hf : Set.BijOn f P.subᶜ U.subᶜ) (hg : Set.BijOn g Q.subᶜ V.subᶜ) :
    Set.BijOn (f.prodMap g) (prod P Q).subᶜ (prod U V).subᶜ := by
  refine ⟨fun p hp h => h.elim (hf.1 (fun a => hp (.inl a)))
    (hg.1 (fun a => hp (.inr a))),?_,?_⟩
  · intro a ha b hb eq
    exact Prod.ext (hf.2.1 (fun h => ha (.inl h)) (fun h => hb (.inl h)) (congrArg Prod.fst eq))
      (hg.2.1 (fun h => ha (.inr h)) (fun h => hb (.inr h)) (congrArg Prod.snd eq))
  · rintro ⟨x,y⟩ h
    obtain ⟨a,ha,rfl⟩ := hf.2.2 (show x ∈ U.subᶜ from fun t => h (.inl t))
    obtain ⟨b,hb,rfl⟩ := hg.2.2 (show y ∈ V.subᶜ from fun t => h (.inr t))
    exact ⟨(a,b),fun t => t.elim ha hb,rfl⟩

lemma quotientBij (P : ProductSpec.Pair.{0}) :
    Set.BijOn (collapse P.sub P.closed) P.subᶜ (pt (Products.space P)).subᶜ := by
  refine ⟨fun _ h => outside P h,fun x hx y _ e => ConnectiveK.collapse_faithful P x y e hx,?_⟩
  intro y hy
  exact (cover P y).resolve_left hy

lemma boxSurj (P Q : ProductSpec.Pair.{0})
    (g : C(Q.space,S2)) (hg : MapsTo g Q.sub S.sub) (bg : BijOn g Q.subᶜ S.subᶜ)
    (z : Products.R (prod P Q)) :
    ∃ x, boxK P Q x (res Q S g hg hopf) = z := by
  let X := Products.space P
  let f := collapse P.sub P.closed
  have h : MapsTo f P.sub (pt X).sub := fun x hx => (spaceModel P).base _ hx
  have a := prodBij (P := P) (Q := Q) (U := pt X) (V := S) (f := f) (g := g)
    (quotientBij P) bg
  have l : MapsTo (f.prodMap g) (prod P Q).sub (prod (pt X) S).sub :=
    fun _ i => Or.imp (fun j => h j) (fun j => hg j) i
  obtain ⟨w,hw⟩ := (resBij (prod P Q) (prod (pt X) S) (f.prodMap g) l a).2 z
  obtain ⟨v,hv⟩ := (toSmash X).surjective w
  have he : boxK (pt X) S (single X v) hopf = w := (smash_box X v).symm.trans hv
  refine ⟨res P (pt X) f h (single X v),?_⟩
  exact (boxK_nat P Q (pt X) S f h g hg (single X v) hopf).trans
    ((congrArg (res (prod P Q) (prod (pt X) S) (f.prodMap g) l) he).trans hw)

lemma boxGenerates (P Q : ProductSpec.Pair.{0})
    (g : C(Q.space,S2)) (hg : MapsTo g Q.sub S.sub) (bg : BijOn g Q.subᶜ S.subᶜ)
    {x : Products.R P} {y : Products.R Q} (hx : Generates x) (hy : Generates y) :
    Generates (boxK P Q x y) := by
  intro z
  obtain ⟨a,rfl⟩ := boxSurj P Q g hg bg z
  obtain ⟨k,hk⟩ := hx a
  obtain ⟨j,hj⟩ := hy (res Q S g hg hopf)
  change k • x = a at hk
  change j • y = res Q S g hg hopf at hj
  let l : Products.R P →+ Products.R (prod P Q) :=
    AddMonoidHom.mk' (fun u => boxK P Q u y) (fun u v => boxK_left P Q u v y)
  let r : Products.R Q →+ Products.R (prod P Q) :=
    AddMonoidHom.mk' (boxK P Q a) (boxK_right P Q a)
  refine ⟨j*k,?_⟩
  change (j*k) • l x = r _
  rw [mul_smul,← map_zsmul,hk,← hj,map_zsmul]
  rfl


abbrev DiskC := ↥(Metric.closedBall (0 : ℂ) 1)
def circleSet : Set DiskC := {x | ‖x.val‖ = 1}
def diskPair : ProductSpec.Pair.{0} where
  space := DiskC
  sub := circleSet
  closed := isClosed_eq continuous_subtype_val.norm continuous_const

lemma boundC (z : DiskC) : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property

lemma diskCollapse : ∃ g : C(diskPair.space,S2), MapsTo g diskPair.sub S.sub ∧
    BijOn g diskPair.subᶜ S.subᶜ := by
  let b := (Homeomorph.unitBall : ℂ ≃ₜ Metric.ball (0 : ℂ) 1)
  let a : ℂ → DiskC := fun x => ⟨(b x).val,Metric.ball_subset_closedBall (b x).property⟩
  have ha : IsEmbedding a := by
    have he : IsEmbedding (fun z => (b z).val) := IsEmbedding.subtypeVal.comp b.isEmbedding
    exact IsEmbedding.subtypeVal.of_comp_iff.mp he
  have hr : range a = diskPair.subᶜ := by
    ext x
    change _ ↔ ‖x.val‖ ≠ 1
    constructor
    · rintro ⟨y,rfl⟩
      exact ne_of_lt (show ‖(b y).val‖ < 1 by simpa only [Metric.mem_ball,dist_zero_right] using (b y).property)
    · intro hx
      have hm : x.val ∈ Metric.ball (0 : ℂ) 1 := by simpa using (boundC x).lt_of_ne hx
      obtain ⟨y,hy⟩ := b.surjective ⟨_,hm⟩
      exact ⟨y,Subtype.ext (congrArg (fun u : Metric.ball (0 : ℂ) 1 => u.val) hy)⟩
  obtain ⟨e,he⟩ := quotientChart diskPair ℂ a ha hr
  let g := (asMap e.symm).comp (collapse diskPair.sub diskPair.closed)
  have h : e.symm (Products.space diskPair).point = ∞ := e.symm_apply_eq.mpr he.symm
  refine ⟨g,fun x hx => ?_,?_⟩
  · exact (congrArg e.symm ((spaceModel diskPair).base x hx)).trans h
  · have bij : BijOn e.symm (pt (Products.space diskPair)).sub S.sub := by
      change BijOn e.symm {(Products.space diskPair).point} {∞}
      exact ⟨by rintro _ rfl; exact h,e.symm.injective.injOn,by rintro _ rfl; exact ⟨_,rfl,h⟩⟩
    exact (bij.compl e.symm.bijective).comp (quotientBij diskPair)


abbrev Poly (n : ℕ) := Fin n → DiskC
def sides (n : ℕ) : Set (Poly n) := {v | ∃ i, v i ∈ circleSet}
lemma closedSides (n : ℕ) : IsClosed (sides n) := by
  change IsClosed {v : Poly n | ∃ i, v i ∈ circleSet}
  simp only [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    (show IsClosed circleSet from diskPair.closed).preimage (continuous_apply i)

def polyPair (n : ℕ) := closedPair _ (closedSides n)

def centerC : DiskC := ⟨0,by simp⟩
def axis {n : ℕ} (i : Fin n) : C(DiskC,Poly n) where
  toFun z j := if j = i then z else centerC
  continuous_toFun := continuous_pi fun j => by
    by_cases h : j = i
    · simp only [h,ite_true]; exact continuous_id
    · simp only [ite_eq_right h]; exact continuous_const

def keepTail (n : ℕ) : C(Poly n,Poly (n+1)) where
  toFun v := Fin.cons centerC v
  continuous_toFun := continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ i => simp only [Fin.cons_succ]; exact continuous_apply _

lemma axis_tail {n : ℕ} (i : Fin n) :
    (keepTail n).comp (axis i) = axis i.succ := by
  ext z j
  cases j using Fin.cases <;> simp [axis,keepTail,(Fin.succ_ne_zero i).symm]

def splitDisk (n : ℕ) : C(Poly (n+1),Poly n × DiskC) :=
  ⟨fun v => (fun i => v i.succ,v 0),
    (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)⟩

lemma splitBoundary (n : ℕ) (v : Poly (n+1)) :
    splitDisk n v ∈ (prod (polyPair n) diskPair).sub ↔ v ∈ sides (n+1) := by
  change ((∃ i : Fin n, v i.succ ∈ circleSet) ∨ v 0 ∈ circleSet) ↔
    ∃ i, v i ∈ circleSet
  constructor
  · rintro (⟨i,h⟩|h)
    · exact ⟨i.succ,h⟩
    · exact ⟨0,h⟩
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact .inr hi
    | succ i => exact .inl ⟨i,hi⟩

lemma splitBij (n : ℕ) : BijOn (splitDisk n) (sides (n+1))ᶜ
    (prod (polyPair n) diskPair).subᶜ := by
  refine ⟨fun x h hx => h ((splitBoundary n x).mp hx),?_,?_⟩
  · intro x _ y _ h
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.snd h
    | succ i => exact congrFun (congrArg Prod.fst h) i
  · rintro ⟨v,z⟩ h
    let w : Poly (n+1) := Fin.cons z v
    have e : splitDisk n w = (v,z) := by
      apply Prod.ext
      · funext i; simp [splitDisk,w]
      · simp [splitDisk,w]
    exact ⟨w,fun hw => h (e ▸ (splitBoundary n w).mpr hw),e⟩

def interpolate (x y : DiskC) (t : I) : DiskC :=
  ⟨AffineMap.lineMap x.val y.val t.val,
    (convex_closedBall (0 : ℂ) 1).lineMap_mem x.property y.property t.property⟩

lemma interpolate_cont {X : Type} [TopologicalSpace X] {x y : X → DiskC} {t : X → I}
    (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun p => interpolate (x p) (y p) (t p)) := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply]
  fun_prop

def polyHom {n : ℕ} (f g : C(Poly n,Poly n)) : C(Poly n × I,Poly n) :=
  ⟨fun z i => interpolate (f z.1 i) (g z.1 i) z.2,continuous_pi fun i =>
    interpolate_cont ((continuous_apply i).comp (f.continuous.comp continuous_fst))
      ((continuous_apply i).comp (g.continuous.comp continuous_fst)) continuous_snd⟩

lemma polyStart {n : ℕ} (f g : C(Poly n,Poly n)) (v : Poly n) :
    polyHom f g (v,0) = f v := funext fun i => Subtype.ext (by simp [polyHom,interpolate])
lemma polyEnd {n : ℕ} (f g : C(Poly n,Poly n)) (v : Poly n) :
    polyHom f g (v,1) = g v := funext fun i => Subtype.ext (by simp [polyHom,interpolate])
lemma polyFixed {n : ℕ} (f : C(Poly n,Poly n)) (v : Poly n) (t : I) (i : Fin n)
    (h : f v i = v i) : polyHom (.id _) f (v,t) i = v i := by
  apply Subtype.ext
  simp [polyHom,interpolate,h]


section LocalProduct
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

def joint {n : ℕ} (A : Fin n → Set X) := {x | ∃ i, x ∈ A i}

lemma jointClosed {n : ℕ} {A : Fin n → Set X} (h : ∀ i, IsClosed (A i)) :
    IsClosed (joint A) := by
  unfold joint
  simp only [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite h

def MatchesFace {n : ℕ} (a : C(Poly n,X)) (A : Fin n → Set X) :=
  ∀ v i, v i ∈ circleSet → a v ∈ A i

lemma mapsJoint {n : ℕ} {a : C(Poly n,X)} {A : Fin n → Set X} (h : MatchesFace a A) :
    MapsTo a (sides n) (joint A) := by
  rintro v ⟨i,hi⟩
  exact ⟨i,h v i hi⟩

lemma mapsAxis {n : ℕ} {a : C(Poly n,X)} {A : Fin n → Set X} (h : MatchesFace a A) (i : Fin n) :
    MapsTo (a.comp (axis i)) circleSet (A i) := by
  intro v hv
  exact h _ i (by simpa [axis] using hv)

lemma localMul (P Q : ProductSpec.Pair.{0}) (n : ℕ)
    (a : C(Poly (n+1),P.space)) (b : C(Poly (n+1),Q.space))
    (ha : ∀ v : Poly (n+1), (fun i : Fin n => v i.succ) ∈ sides n → a v ∈ P.sub)
    (hb : ∀ v : Poly (n+1), v 0 ∈ circleSet → b v ∈ Q.sub)
    (h : MapsTo (a.prodMk b) (sides (n+1)) (prod P Q).sub)
    (l : MapsTo (a.comp (keepTail n)) (sides n) P.sub)
    (r : MapsTo (b.comp (axis 0)) circleSet Q.sub)
    (x : Products.R P) (y : Products.R Q)
    (hx : Generates (res (polyPair n) P (a.comp (keepTail n)) l x))
    (hy : Generates (res diskPair Q (b.comp (axis 0)) r y)) :
    Generates (res (polyPair (n+1)) (prod P Q) (a.prodMk b) h (boxK P Q x y)) := by
  let f := a.comp (keepTail n)
  let g := b.comp (axis (0 : Fin (n+1)))
  let s := splitDisk n
  let u := (keepTail n).comp (ContinuousMap.fst.comp s)
  let v := (axis (0 : Fin (n+1))).comp (ContinuousMap.snd.comp s)
  have hl : MapsTo (f.prodMap g) (prod (polyPair n) diskPair).sub (prod P Q).sub :=
    fun _ t => Or.imp (fun j => l j) (fun j => r j) t
  have hs : MapsTo s (sides (n+1)) (prod (polyPair n) diskPair).sub :=
    fun z => (splitBoundary n z).mpr
  let H := (a.comp (polyHom (.id _) u)).prodMk (b.comp (polyHom (.id _) v))
  have e : res (polyPair (n+1)) (prod P Q) (a.prodMk b) h (boxK P Q x y) =
      res (polyPair (n+1)) (prod P Q) ((f.prodMap g).comp s) (hl.comp hs) (boxK P Q x y) := by
    apply res_hom _ _ H
    · intro z
      exact Prod.ext (congrArg a (polyStart _ _ _)) (congrArg b (polyStart _ _ _))
    · intro z
      exact Prod.ext (congrArg a (polyEnd _ _ _)) (congrArg b (polyEnd _ _ _))
    · rintro z ⟨i,hi⟩ t
      cases i using Fin.cases with
      | zero =>
        apply Or.inr
        apply hb (polyHom (.id _) v (z,t))
        rw [polyFixed _ _ _ _ (by simp [v,axis,s,splitDisk])]
        exact hi
      | succ i =>
        apply Or.inl
        apply ha (polyHom (.id _) u (z,t))
        refine ⟨i,?_⟩
        change polyHom (.id _) u (z,t) i.succ ∈ circleSet
        rw [polyFixed _ _ _ _ (by simp [u,keepTail,s,splitDisk])]
        exact hi
  erw [e,← res_comp (polyPair (n+1)) (prod (polyPair n) diskPair) (prod P Q) s (f.prodMap g) hs hl]
  obtain ⟨q,hq,bq⟩ := diskCollapse
  have t := boxGenerates (polyPair n) diskPair q hq bq hx hy
  rw [boxK_nat] at t
  exact t.map _ (resBij (polyPair (n+1)) (prod (polyPair n) diskPair) s hs (splitBij n)).2


lemma axisBij : BijOn (axis (0 : Fin 1)) circleSetᶜ (sides 1)ᶜ := by
  refine ⟨?_,?_,?_⟩
  · rintro z hz ⟨i,hi⟩
    apply hz
    simpa [axis,Subsingleton.elim i (0 : Fin 1)] using hi
  · intro x _ y _ h
    simpa [axis] using congrFun h 0
  · intro v hv
    refine ⟨v 0,fun h => hv ⟨0,h⟩,?_⟩
    funext i
    simp [axis,Subsingleton.elim i (0 : Fin 1)]

lemma polyLift (w : ℕ → K0 X) (hw : ∀ n, w (n+1) = times _ (w n) (w 1))
    (n : ℕ) (a : C(Poly (n+1),X)) (A : Fin (n+1) → Set X)
    (c : ∀ i, IsClosed (A i)) (h : MatchesFace a A)
    (each : ∀ i, ∃ y : Products.R (closedPair _ (c i)),
      forgetR _ y = w 1 ∧ Generates (res diskPair (closedPair _ (c i))
        (a.comp (axis i)) (mapsAxis h i) y)) :
    ∃ z : Products.R (closedPair _ (jointClosed c)), forgetR _ z = w (n+1) ∧
      Generates (res (polyPair (n+1)) (closedPair _ (jointClosed c)) a (mapsJoint h) z) := by
  induction n with
  | zero =>
    obtain ⟨y,hy,gy⟩ := each 0
    let P := closedPair _ (jointClosed c)
    let Q := closedPair _ (c 0)
    have hh : MapsTo (ContinuousMap.id X) P.sub Q.sub := by
      rintro x ⟨i,hx⟩
      rw [show i = 0 by omega] at hx
      exact hx
    refine ⟨res P Q _ hh y,?_,?_⟩
    · erw [forget_res,pb_id]
      exact hy
    · have ha : MapsTo (axis (0 : Fin 1)) circleSet (sides 1) :=
        fun x hx => ⟨0,by simpa [axis] using hx⟩
      apply Generates.of_map _ (resBij diskPair (polyPair 1) _ ha axisBij).1
      rw [res_comp,res_comp]
      exact gy
  | succ n ih =>
    let B := fun i : Fin (n+1) => A i.succ
    let b := a.comp (keepTail (n+1))
    have cb : ∀ i, IsClosed (B i) := fun i => c i.succ
    have hb : MatchesFace b B := by
      intro v i hv
      apply h _ i.succ
      simpa [keepTail] using hv
    have eb : ∀ i, ∃ y : Products.R (closedPair _ (cb i)),
        forgetR _ y = w 1 ∧ Generates (res diskPair (closedPair _ (cb i))
          (b.comp (axis i)) (mapsAxis hb i) y) := by
      intro i
      obtain ⟨y,hy,gy⟩ := each i.succ
      refine ⟨y,hy,?_⟩
      have eq : b.comp (axis i) = a.comp (axis i.succ) :=
        congrArg (fun k => a.comp k) (axis_tail i)
      have re := res_eq diskPair (closedPair _ (cb i)) (h := mapsAxis hb i)
        (l := mapsAxis h i.succ) (DFunLike.congr_fun eq) y
      rw [re]
      exact gy
    obtain ⟨x,hx,gx⟩ := ih b B cb hb eb
    obtain ⟨y,hy,gy⟩ := each 0
    let P := closedPair _ (jointClosed cb)
    let Q := closedPair _ (c 0)
    let R := closedPair _ (jointClosed c)
    have hd : MapsTo (diag X) R.sub (prod P Q).sub := by
      rintro z ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => exact .inr hi
      | succ i => exact .inl ⟨i,hi⟩
    refine ⟨res R (prod P Q) _ hd (boxK P Q x y),?_,?_⟩
    · erw [forget_res,forget_mul,hx,hy,hw (n+1)]
      rfl
    · rw [res_comp]
      have ht (v : Poly (n+1+1)) (hv : (fun i : Fin (n+1) => v i.succ) ∈ sides (n+1)) :
          a v ∈ P.sub := by
        obtain ⟨i,hi⟩ := hv
        exact ⟨i,h v i.succ hi⟩
      exact localMul P Q (n+1) a a ht (fun v => h v 0) (hd.comp (mapsJoint h))
        (mapsJoint hb) (mapsAxis h 0) x y gx gy
end LocalProduct


section Patches
variable {m : ℕ}

def peak (i : Fin (m+1)) : Set (Space m) :=
  {x | ∀ v : NonzeroVectors m, quotientMap m v = x → ∀ j, ‖v.val j‖ ≤ ‖v.val i‖}

lemma peak_mk (i : Fin (m+1)) (v : Fin (m+1) → ℂ) (hv : v ≠ 0) :
    P202.ComplexProjective.mk v hv ∈ peak i ↔ ∀ j, ‖v j‖ ≤ ‖v i‖ := by
  refine ⟨fun h => h ⟨v,hv⟩ rfl,?_⟩
  intro h w e j
  obtain ⟨a,ha⟩ := (mk_eq_mk w.val v w.property hv).mp e
  rw [← ha]
  simp only [Pi.smul_apply,Units.smul_def,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

lemma peakClosed (i : Fin (m+1)) : IsClosed (peak i) := by
  rw [← (quotientMap_quotient m).isClosed_preimage]
  have eq : quotientMap m ⁻¹' peak i = ⋂ j, {v : NonzeroVectors m | ‖v.val j‖ ≤ ‖v.val i‖} := by
    ext v
    rw [mem_iInter]
    exact peak_mk i v.val v.property
  rw [eq]
  exact isClosed_iInter fun j => isClosed_le
    ((continuous_apply j).comp continuous_subtype_val).norm
    ((continuous_apply i).comp continuous_subtype_val).norm

instance compactPeak (i : Fin (m+1)) : CompactSpace (peak i) :=
  isCompact_iff_compactSpace.mp (peakClosed i).isCompact

def patch (m : ℕ) (i : Fin m) := peak i.castSucc
lemma patchClosed (m : ℕ) (i : Fin m) : IsClosed (patch m i) := peakClosed _

def chartD (m : ℕ) : C(Poly m,Space m) :=
  ⟨fun v => affineChart m m le_rfl (fun j => (v j).val),
    (affineChart_continuous m m le_rfl).comp (continuous_pi fun j =>
      continuous_subtype_val.comp (continuous_apply j))⟩

lemma chartInj (m : ℕ) : Function.Injective (chartD m) := by
  intro x y e
  have eq : (fun j => (x j).val) = (fun j => (y j).val) :=
    (affineChart_embedding m m le_rfl).injective e
  exact funext fun j => Subtype.ext (congrFun eq j)

lemma peakAffine (z : Fin m → ℂ) :
    affineChart m m le_rfl z ∈ peak (Fin.last m) ↔ ∀ i, ‖z i‖ ≤ 1 := by
  rw [affineChart,peak_mk]
  constructor
  · intro h i
    simpa [coordinateVector,i.isLt] using h i.castSucc
  · intro h j
    cases j using Fin.lastCases with
    | last => exact le_rfl
    | cast i => simpa [coordinateVector,i.isLt] using h i

lemma chartRange (m : ℕ) : range (chartD m) = peak (Fin.last m) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact (peakAffine _).mpr fun i => boundC (v i)
  · intro hx
    have ht : x ∈ range (affineChart m m le_rfl) := by
      rw [affineChart_range,stratum,lowerSpace_top]
      refine ⟨trivial,?_⟩
      obtain ⟨v,rfl⟩ := (quotientMap_quotient m).surjective x
      intro h
      have he := (lowerSpace_mk _ v.property).mp h (Fin.last m) le_rfl
      apply v.property
      funext j
      have e := hx v rfl j
      rw [he,norm_zero] at e
      exact norm_le_zero_iff.mp e
    obtain ⟨z,rfl⟩ := ht
    have hz := (peakAffine z).mp hx
    exact ⟨fun i => ⟨z i,by simpa only [Metric.mem_closedBall,dist_zero_right] using hz i⟩,rfl⟩

lemma patchChart (v : Poly m) (i : Fin m) : chartD m v ∈ patch m i ↔ v i ∈ circleSet := by
  let z := fun j => (v j).val
  change affineChart m m le_rfl z ∈ peak i.castSucc ↔ ‖(v i).val‖ = 1
  have hp := (peakAffine z).mpr fun j => boundC (v j)
  rw [affineChart,peak_mk] at hp ⊢
  have e : ‖coordinateVector m m z 1 i.castSucc‖ = ‖(v i).val‖ := by simp [coordinateVector,i.isLt,z]
  have l : ‖coordinateVector m m z 1 (Fin.last m)‖ = 1 := by simp [coordinateVector]
  rw [e]
  constructor
  · intro h
    exact le_antisymm (boundC _) (l.ge.trans (h (Fin.last m)))
  · intro h j
    exact (hp j).trans (l.le.trans h.ge)

lemma chartFace (m : ℕ) : MatchesFace (chartD m) (patch m) :=
  fun v i => (patchChart v i).mpr

lemma peakMax (x : Space m) : ∃ i, x ∈ peak i := by
  obtain ⟨v,rfl⟩ := (quotientMap_quotient m).surjective x
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v.val i‖)
    Finset.univ_nonempty
  exact ⟨i,(peak_mk i v.val v.property).mpr fun j => hi j (Finset.mem_univ _)⟩

lemma chartBij (m : ℕ) : BijOn (chartD m) (sides m)ᶜ (joint (patch m))ᶜ := by
  refine ⟨?_,(chartInj m).injOn,?_⟩
  · rintro v hv ⟨i,hi⟩
    exact hv ⟨i,(patchChart v i).mp hi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := peakMax x
    have ht : x ∈ peak (Fin.last m) := by
      cases i using Fin.lastCases with
      | last => exact hi
      | cast i => exact (hx ⟨i,hi⟩).elim
    rw [← chartRange] at ht
    obtain ⟨v,rfl⟩ := ht
    exact ⟨v,fun h => hx (mapsJoint (chartFace m) h),rfl⟩


lemma peakPerm (e : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) (x : Space m) :
    coordinatePermutation m e x ∈ peak i ↔ x ∈ peak (e i) := by
  obtain ⟨v,rfl⟩ := (quotientMap_quotient m).surjective x
  let w := (LinearEquiv.funCongrLeft ℂ ℂ e) v.val
  have hw : w ≠ 0 := fun he => v.property
    ((LinearEquiv.funCongrLeft ℂ ℂ e).injective (he.trans (map_zero _).symm))
  change P202.ComplexProjective.mk w hw ∈ peak i ↔
    P202.ComplexProjective.mk v.val v.property ∈ peak (e i)
  rw [peak_mk,peak_mk]
  change (∀ j, ‖v.val (e j)‖ ≤ ‖v.val (e i)‖) ↔ _
  exact ⟨fun h j => by obtain ⟨k,rfl⟩ := e.surjective j; exact h k, fun h j => h _⟩

def peakHomeo (i : Fin (m+1)) : Poly m ≃ₜ peak i := by
  let e := coordinatePermutation m (Equiv.swap i (Fin.last m))
  have h (v : Poly m) : e (chartD m v) ∈ peak i := by
    rw [show e = coordinatePermutation _ _ from rfl,peakPerm,Equiv.swap_apply_left,← chartRange]
    exact mem_range_self _
  let f : Poly m → peak i := fun v => ⟨_,h v⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ he => chartInj m (e.injective (congrArg Subtype.val he))
    · intro x
      obtain ⟨y,hy⟩ := e.surjective x.val
      have ht : e y ∈ peak i := hy.symm ▸ x.property
      unfold e at ht
      rw [peakPerm,Equiv.swap_apply_left,← chartRange] at ht
      obtain ⟨v,rfl⟩ := ht
      exact ⟨v,Subtype.ext hy⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((e.continuous.comp (chartD m).continuous).subtype_mk _)

def valK (T : UniversalLine) (d : T.dual.rank = 1) (m k : ℕ) : K0 (Space m) :=
  pb (asMap (complexEquiv m)) (u T d m ^ k)

lemma valOne (T : UniversalLine) (d : T.dual.rank = 1) (m : ℕ) :
    valK T d m 1 = pb (asMap (complexEquiv m)) (u T d m) := by rw [valK,pow_one]

lemma valMul (T : UniversalLine) (d : T.dual.rank = 1) (m k : ℕ) :
    valK T d m (k+1) = times _ (valK T d m k) (valK T d m 1) := by
  rw [valOne,valK,pow_succ]
  exact (tensorRing.natural _ _ (pb_of _)).2 _ _

lemma liftPatch (T : UniversalLine) (d : T.dual.rank = 1) (i : Fin (m+1)) :
    ∃ y : Products.R (closedPair _ (peakClosed i)), forgetR _ y = valK T d m 1 := by
  let : CompactSpace (closedPair _ (peakClosed i)).sub := compactPeak i
  apply kernelLift
  let e := peakHomeo i
  let f := RelativeKSpec.inc (peak i)
  let z := fun _ : Fin m => centerC
  let q := ContinuousMap.const (peak i) (e z).val
  let H : C(I × peak i,Space m) :=
    ⟨fun p => (e (polyHom (.id _) (ContinuousMap.const _ z) (e.symm p.2,p.1))).val,
      continuous_subtype_val.comp (e.continuous.comp
        ((polyHom (.id _) (ContinuousMap.const _ z)).continuous.comp
          ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst)))⟩
  have hom : f.Homotopic q := by
    refine ⟨⟨H,?_,?_⟩⟩
    · intro x
      change (e (polyHom _ _ (e.symm x,0))).val = x.val
      rw [polyStart,ContinuousMap.id_apply,e.apply_symm_apply]
    · intro x
      change (e (polyHom _ _ (e.symm x,1))).val = (e z).val
      rw [polyEnd]; rfl
  have hp := BundleGroup.homotopy f q _ _ hom (pb_of _) (pb_of _)
  change pb f _ = _
  rw [hp,valOne,pb_comp]
  let x := complexEquiv m (e z).val
  have he := pb_comp (ContinuousMap.const (peak i) ()) (ContinuousMap.const Unit x) (u T d m)
  rw [pointPull,map_zero] at he
  exact he.symm


def enter (n m : ℕ) (h : n ≤ m) : C(Space n,Space m) :=
  ⟨P202.ComplexProjective.inclusion m n h,inclusion_continuous _ _ _⟩

lemma valStep (T : UniversalLine) (d : T.dual.rank = 1) (n : ℕ) :
    pb (enter n (n+1) (Nat.le_succ n)) (valK T d (n+1) 1) = valK T d n 1 := by
  rw [valOne,valOne,pb_comp]
  have eq : (asMap (complexEquiv (n+1))).comp (enter n (n+1) (Nat.le_succ n)) =
      (ComplexProjective.inc (Nat.le_succ n)).comp (asMap (complexEquiv n)) :=
    ContinuousMap.ext fun x => (projectiveSquare n x).symm
  rw [eq,← pb_comp]
  exact congrArg (pb (asMap (complexEquiv n))) (rho_u T d n)

lemma valEnter (T : UniversalLine) (d : T.dual.rank = 1) (n m : ℕ) (h : n ≤ m) :
    pb (enter n m h) (valK T d m 1) = valK T d n 1 := by
  induction m, h using Nat.le_induction with
  | base =>
    have eq : enter n n le_rfl = ContinuousMap.id _ := ContinuousMap.ext fun x =>
      CategoryTheory.ConcreteCategory.congr_hom
        (P202.ComplexProjectiveRing.standardInclusion_self n le_rfl) x
    rw [eq,pb_id]
  | succ m h ih =>
    have eq : enter n (m+1) (Nat.le.step h) =
        (enter m (m+1) (Nat.le_succ m)).comp (enter n m h) := ContinuousMap.ext fun x =>
      (P202.ComplexProjectiveRing.inclusion_comp (m+1) m n (Nat.le_succ m) h x).symm
    rw [eq,← pb_comp,valStep,ih]

def exchange (i j : Fin (m+1)) := asMap (coordinatePermutation m (Equiv.swap i j))

lemma swapK (i j : Fin (m+1)) (x : K0 (Space m)) : pb (exchange i j) x = x := by
  have h : (ContinuousMap.id (Space m)).Homotopic (exchange i j) :=
    ⟨coordinateSwapHomotopy m i j⟩
  rw [← BundleGroup.homotopy _ _ _ _ h (pb_of _) (pb_of _),pb_id]

def second (m : ℕ) : Fin (m+1+1) := ⟨1,by omega⟩
def slice (i : Fin (m+1)) : C(Space 1,Space (m+1)) :=
  (exchange 0 i.castSucc).comp ((exchange (second m) (Fin.last (m+1))).comp
    (enter 1 (m+1) (by omega)))

lemma sliceK (T : UniversalLine) (d : T.dual.rank = 1) (i : Fin (m+1)) :
    pb (slice i) (valK T d (m+1) 1) = valK T d 1 1 := by
  rw [slice,← pb_comp,swapK,← pb_comp,swapK,valEnter]

def orderAxes (i : Fin (m+1)) : Equiv.Perm (Fin (m+1+1)) :=
  (Equiv.swap 0 i.castSucc).trans (Equiv.swap (second m) (Fin.last (m+1)))

lemma orderZero (i : Fin (m+1)) : orderAxes i i.castSucc = 0 := by
  rw [orderAxes,Equiv.trans_apply,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => by have := congrArg Fin.val h; simp [second] at this
  · exact fun h => by have := congrArg Fin.val h; simp at this

lemma orderLast (i : Fin (m+1)) : orderAxes i (Fin.last (m+1)) = second m := by
  rw [orderAxes,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (a := 0) (b := i.castSucc),Equiv.swap_apply_right]
  · exact fun h => by have := congrArg Fin.val h; simp at this
  · exact fun h => by have := congrArg Fin.val h; simp at this; omega

def sliceVec (i : Fin (m+1)) (v : Fin 2 → ℂ) (j : Fin (m+1+1)) :=
  inclusionVector (m+1) 1 (by omega) v (orderAxes i j)

lemma sliceZero (i : Fin (m+1)) (v : Fin 2 → ℂ) : sliceVec i v i.castSucc = v 0 := by
  rw [sliceVec,orderZero]
  rfl

lemma sliceLast (i : Fin (m+1)) (v : Fin 2 → ℂ) : sliceVec i v (Fin.last (m+1)) = v 1 := by
  rw [sliceVec,orderLast]
  rfl

lemma sliceOther (i : Fin (m+1)) (v : Fin 2 → ℂ) (j : Fin (m+1+1))
    (h : j ≠ i.castSucc) (k : j ≠ Fin.last (m+1)) : sliceVec i v j = 0 := by
  have hn : 2 ≤ (orderAxes i j).val := by
    by_contra! ht
    have h0 : (orderAxes i j).val ≠ 0 := fun e => h ((orderAxes i).injective
      ((Fin.ext e : orderAxes i j = 0).trans (orderZero i).symm))
    have h1 : (orderAxes i j).val ≠ 1 := fun e => k ((orderAxes i).injective
      ((Fin.ext e : orderAxes i j = second m).trans (orderLast i).symm))
    omega
  simp [sliceVec,inclusionVector]; intro h; omega

lemma sliceNe (i : Fin (m+1)) (v : NonzeroVectors 1) : sliceVec i v.val ≠ 0 := by
  intro h
  apply v.property
  funext j
  fin_cases j
  · exact (sliceZero i _).symm.trans (congrFun h _)
  · exact (sliceLast i _).symm.trans (congrFun h _)

lemma sliceMk (i : Fin (m+1)) (v : NonzeroVectors 1) : slice i (quotientMap 1 v) =
    P202.ComplexProjective.mk (sliceVec i v.val) (sliceNe i v) := rfl


def hemi := closedPair _ (peakClosed (0 : Fin (1+1)))
def unitAxis := (chartD 1).comp (axis (0 : Fin 1))

lemma unitAxisSub : MapsTo unitAxis circleSet hemi.sub := mapsAxis (chartFace 1) 0

lemma unitAxisBij : BijOn unitAxis circleSetᶜ hemi.subᶜ := by
  have eq : hemi.sub = joint (patch 1) := by
    ext x
    constructor
    · exact fun h => ⟨0,h⟩
    · rintro ⟨i,hi⟩
      rw [Subsingleton.elim i 0] at hi
      exact hi
  rw [eq]
  exact (chartBij 1).comp axisBij

lemma diskCyclic : Nonempty (ℤ ≃+ Products.R diskPair) := by
  obtain ⟨g,h,b⟩ := diskCollapse
  let e : ℤ ≃+ G 0 sphereB := AddEquiv.ofBijective ConnectiveK.betaHom ConnectiveK.beta_bijective
  exact ⟨(e.trans (single sphereB)).trans (AddEquiv.ofBijective _
    (resBij diskPair S g h b))⟩

lemma hemiPrimitive (T : UniversalLine) (ht : LineClass.Taut T) (hr : T.rank = 1)
    (d : T.dual.rank = 1) (x : Products.R hemi) (hx : forgetR hemi x = valK T d 1 1) :
    Generates x := by
  obtain ⟨a⟩ := diskCyclic
  let b := AddEquiv.ofBijective _ (resBij diskPair hemi unitAxis unitAxisSub unitAxisBij)
  obtain ⟨f,hf⟩ := betaPull T ht hr d
  let l := (pullEquiv (complexEquiv 1)).symm.toAddMonoidHom
  apply cyclicDetect (a.trans b.symm) ((pb f).comp (l.comp (forgetR hemi)))
  intro z y hy
  have e : l (forgetR hemi x) = u T d 1 := by
    rw [hx,valOne]
    exact (pullEquiv (complexEquiv 1)).symm_apply_apply _
  exact betaPrimitive z y (hy.trans ((congrArg (pb f) e).trans hf))

lemma sliceSub (i : Fin (m+1)) : MapsTo (slice i) hemi.sub (patch (m+1) i) := by
  intro x hx
  obtain ⟨v,rfl⟩ := (quotientMap_quotient 1).surjective x
  have h := (peak_mk 0 v.val v.property).mp hx
  rw [sliceMk,patch,peak_mk,sliceZero]
  intro j
  by_cases h0 : j = i.castSucc
  · rw [h0,sliceZero]
  by_cases ht : j = Fin.last (m+1)
  · rw [ht,sliceLast]
    exact h 1
  rw [sliceOther _ _ _ h0 ht,norm_zero]
  exact norm_nonneg _

lemma sliceAxis (i : Fin (m+1)) (z : DiskC) :
    slice i (unitAxis z) = chartD (m+1) (axis i z) := by
  let w : Fin 1 → ℂ := fun j => (axis (0 : Fin 1) z j).val
  let v : NonzeroVectors 1 :=
    ⟨coordinateVector 1 1 w 1, coordinateVector_nonzero 1 1 le_rfl w⟩
  let y := fun j => (axis i z j).val
  change slice i (quotientMap 1 v) = affineChart _ _ le_rfl y
  rw [sliceMk,affineChart,mk_eq_mk]
  refine ⟨1,?_⟩
  rw [one_smul]
  funext j
  cases j using Fin.lastCases with
  | last =>
    rw [sliceLast]
    simp [coordinateVector,v]
  | cast j =>
    by_cases hj : j = i
    · subst j
      rw [sliceZero]
      simp [coordinateVector,v,w,y,axis,i.isLt]
    · have ne : j.castSucc ≠ i.castSucc := fun e => hj (Fin.castSucc_injective _ e)
      rw [sliceOther _ _ _ ne (Fin.castSucc_ne_last j)]
      simp [coordinateVector,y,axis,hj,j.isLt,centerC]

lemma axisPrimitive (T : UniversalLine) (ht : LineClass.Taut T) (hr : T.rank = 1)
    (d : T.dual.rank = 1) (i : Fin (m+1)) :
    ∃ y : Products.R (closedPair _ (patchClosed (m+1) i)),
      forgetR _ y = valK T d (m+1) 1 ∧ Generates (res diskPair (closedPair _ (patchClosed (m+1) i))
        ((chartD (m+1)).comp (axis i)) (mapsAxis (chartFace (m+1)) i) y) := by
  obtain ⟨y,hy⟩ := liftPatch T d i.castSucc
  refine ⟨y,hy,?_⟩
  let P := closedPair _ (patchClosed (m+1) i)
  have he : forgetR hemi (res hemi P (slice i) (sliceSub i) y) = valK T d 1 1 := by
    erw [forget_res,hy,sliceK]
  have g := (hemiPrimitive T ht hr d _ he).map _
    (resBij diskPair hemi unitAxis unitAxisSub unitAxisBij).2
  rw [res_comp] at g
  have e := res_eq diskPair P (f := (slice i).comp unitAxis)
    (g := (chartD (m+1)).comp (axis i)) (h := (sliceSub i).comp unitAxisSub)
    (l := mapsAxis (chartFace (m+1)) i) (sliceAxis i) y
  rw [e] at g
  exact g

def bigPair (m : ℕ) := closedPair _ (jointClosed (patchClosed m))

lemma bigGenerator (T : UniversalLine) (ht : LineClass.Taut T) (hr : T.rank = 1)
    (d : T.dual.rank = 1) (n : ℕ) :
    ∃ x : Products.R (bigPair (n+1)), forgetR _ x = valK T d (n+1) (n+1) ∧ Generates x := by
  obtain ⟨x,hx,hg⟩ := polyLift _ (valMul T d (n+1)) n _ _ _ (chartFace (n+1))
    (axisPrimitive T ht hr d)
  exact ⟨x,hx,Generates.of_map _ (resBij (polyPair (n+1)) (bigPair (n+1)) _
    (mapsJoint (chartFace (n+1))) (chartBij (n+1))).1 hg⟩


abbrev Region (m : ℕ) := joint (patch m)
abbrev Above (m : ℕ) := quotientMap m ⁻¹' Region m
def projRegion (m : ℕ) := (Region m).restrictPreimage (quotientMap m)

lemma projOpen (m : ℕ) : IsOpenQuotientMap (projRegion m) :=
  (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (quotientMap_open m)
    (quotientMap_quotient m)).restrictPreimage _

def scaleVec (t : I) (v : Fin (m+1) → ℂ) (i : Fin (m+1)) :=
  if i = Fin.last m then (1 - (t.val : ℂ)) * v i else v i

lemma scaleNe (t : I) (v : Above m) : scaleVec t v.val.val ≠ 0 := by
  obtain ⟨i,hi⟩ := v.property
  intro e
  have h := congrFun e i.castSucc
  simp [scaleVec,Fin.castSucc_ne_last] at h
  apply v.val.property
  funext j
  have k := hi v.val rfl j
  rw [h,norm_zero] at k
  exact norm_le_zero_iff.mp k

def scaled (p : I × Above m) : Space m :=
  P202.ComplexProjective.mk _ (scaleNe p.1 p.2)

def repRegion (x : Region m) := (projOpen m).surjective x |>.choose

def shrink (p : I × Region m) := scaled (p.1,repRegion p.2)

lemma shrink_proj (t : I) (v : Above m) : shrink (t,projRegion m v) = scaled (t,v) := by
  let w := repRegion (projRegion m v)
  have e : projRegion m w = projRegion m v := ((projOpen m).surjective _).choose_spec
  obtain ⟨a,h⟩ := (mk_eq_mk w.val.val v.val.val w.val.property v.val.property).mp
    (congrArg Subtype.val e)
  apply (mk_eq_mk _ _ (scaleNe t w) (scaleNe t v)).mpr
  refine ⟨a,?_⟩
  rw [← h]
  funext i
  simp only [scaleVec,Pi.smul_apply,Units.smul_def,smul_eq_mul]
  split <;> ring

lemma shrinkCont : Continuous (shrink (m := m)) := by
  rw [← (IsOpenQuotientMap.id.prodMap (projOpen m)).continuous_comp_iff]
  have e : shrink ∘ Prod.map (id : I → I) (projRegion m) = scaled := by
    funext p
    exact shrink_proj _ _
  rw [e]
  apply (quotientMap_continuous m).comp (f := fun p : I × Above m =>
    (⟨_,scaleNe p.1 p.2⟩ : NonzeroVectors m))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hv : Continuous (fun p : I × Above m => p.2.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))
  by_cases h : i = Fin.last m
  · simp only [scaleVec,if_pos h]
    exact (continuous_const.sub (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst))).mul hv
  · simp only [scaleVec,if_neg h]
    exact hv

lemma shrinkStart (x : Region m) : shrink (0,x) = x.val := by
  obtain ⟨v,rfl⟩ := (projOpen m).surjective x
  rw [shrink_proj]
  apply (mk_eq_mk _ _ (scaleNe 0 v) v.val.property).mpr
  refine ⟨1,?_⟩
  rw [one_smul]
  funext j
  simp [scaleVec]

lemma shrinkEnd (x : Region m) : shrink (1,x) ∈ lowerSpace m m := by
  apply (lowerSpace_mk _ (scaleNe 1 (repRegion x))).mpr
  intro i hi
  have e : i = Fin.last m := Fin.ext (by simp; omega)
  simp [scaleVec,e]

instance regionCompact (m : ℕ) : CompactSpace (Region m) :=
  isCompact_iff_compactSpace.mp (jointClosed (patchClosed m)).isCompact

lemma vanishBig (n : ℕ) (y : Products.R (topPair n)) :
    pb (RelativeKSpec.inc (Region (n+1))) (forgetR (topPair n) y) = 0 := by
  let f := RelativeKSpec.inc (Region (n+1))
  let g := RelativeKSpec.inc (lowerSpace (n+1) (n+1))
  let r : C(Region (n+1),lowerSpace (n+1) (n+1)) :=
    ⟨fun x => ⟨_,shrinkEnd x⟩, (shrinkCont.comp
      ((continuous_const (y := (1 : I))).prodMk continuous_id)).subtype_mk _⟩
  have h : f.Homotopic (g.comp r) :=
    ⟨⟨⟨shrink,shrinkCont⟩,shrinkStart,fun _ => rfl⟩⟩
  have hz : pb g (forgetR (topPair n) y) = 0 := ((topKernel n).2 _).mpr ⟨y,rfl⟩
  change pb f _ = _
  erw [BundleGroup.homotopy f (g.comp r) _ _ h (pb_of _) (pb_of _),← pb_comp,hz,map_zero]

theorem calculation : result := by
  apply ofPrimitivePowers
  intro T ht hr d n y
  obtain ⟨x,hx,gx⟩ := bigGenerator T ht hr d n
  let P := bigPair (n+1)
  let : CompactSpace P.sub := regionCompact (n+1)
  obtain ⟨z,hz⟩ := kernelLift P (forgetR (topPair n) y) (vanishBig n y)
  obtain ⟨k,hk⟩ := gx z
  change k • x = z at hk
  have hl : layerMap n (liftPower T d n) = u T d (n+1) ^ (n+1) :=
    (topLift T d n).exists.choose_spec
  have hv : forgetR (topPair n) (liftPower T d n) = valK T d (n+1) (n+1) :=
    (pullEquiv (complexEquiv (n+1))).symm_apply_eq.mp hl
  refine ⟨k,(topKernel n).1 ?_⟩
  change forgetR (topPair n) (k • liftPower T d n) = _
  erw [map_zsmul,hv,← hx,← map_zsmul,hk]
  exact hz
end Patches

end Odd
end IndexGeometry.TOP05.ProjectiveK
