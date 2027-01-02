import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.SingularSimplexLifts
import Mathlib.Topology.Covering.Quotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealProjective
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing

noncomputable section
open CategoryTheory P202Specs.SpheresDisks P202Specs.RealProjectiveHomology
open P202Specs.RealProjectiveRing P202Specs.CupProduct P202Specs.SingularChains
open P202.Cohomology.RealProjectiveRing
namespace IndexGeometry.TOP05.RealProjective
open RealProjectiveSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem cellular : RealProjectiveSpec.cellular :=
  P202.Homology.RealProjectiveHomology.cellularModel

theorem finiteRing : RealProjectiveSpec.finiteRing := by
  intro μ n u hu
  apply presentationWithPowers
  · intro k
    rw [cupPower_one, cupPower_homogeneous]
  · intro k hk
    cases n with
    | zero =>
      have : k = 0 := by omega
      subst k
      exact degreeZeroUnitGenerator 0 _
    | succ n =>
      obtain ⟨G⟩ := (completeRing μ).2 n
      have hu' := generatorOfNonzero (Classical.choice (cohomologyGroups (n+1) 1 (by omega)))
        u (hu (by omega))
      have he := modTwoGeneratorUnique _ _ _ hu' (hyperplaneGenerator n G.geometry)
      rw [he, ← G.powers_eq]
      exact G.presentation.generators k hk
  · exact modTwoCohomologyAboveDimension n

open Polynomial

theorem calculationOf (hs : RealProjectiveSpec.stableRestriction)
    (hc : RealProjectiveSpec.universalClass) : RealProjectiveSpec.calculation := by
  intro μ
  let _ := (μ.ring RP).gradedRing
  let _ := (μ.ring RP).algebra
  obtain ⟨x,hx,hd,hn⟩ := hc
  have hp (n : ℕ) : ∃ P : Presentation n (μ.ring (projective n)),
      ∀ k, hPullback F (inclusion n) k (cupPower (μ.ring RP) x k) = P.powers k := by
    obtain ⟨P,hP⟩ := finiteRing μ n _ (hn n)
    exact ⟨P, fun k => by rw [hP, cupPower_natural]⟩
  have hg (k : ℕ) : Function.Bijective (fun r : F => r • cupPower (μ.ring RP) x k) := by
    obtain ⟨P,hP⟩ := hp k
    have hi := (hs k k le_rfl).1
    have hb := P.generators k le_rfl
    constructor
    · intro r s he
      apply hb.1
      dsimp only at he ⊢
      rw [← hP, ← map_smul, ← map_smul, he]
    · intro y
      obtain ⟨r,hr⟩ := hb.2 (hPullback F (inclusion k) k y)
      refine ⟨r, hi ?_⟩
      rw [map_smul, hP]
      exact hr
  let f : Polynomial F →ₐ[F] HStar F RP := aeval (DirectSum.of (H F RP) 1 x)
  have hf (k : ℕ) : f (X ^ k) = DirectSum.of _ k (cupPower (μ.ring RP) x k) := by
    rw [show f (X ^ k) = (DirectSum.of (H F RP) 1 x)^k from aeval_X_pow _,
      cupPower_homogeneous]
  have hm (k : ℕ) (a : F) :
      f (monomial k a) = DirectSum.of _ k (a • cupPower (μ.ring RP) x k) := by
    rw [← smul_X_eq_monomial, map_smul, hf, ← DirectSum.lof_eq_of F,
      ← DirectSum.lof_eq_of F, map_smul]
  have hcoeff (p : Polynomial F) (k : ℕ) :
      f p k = p.coeff k • cupPower (μ.ring RP) x k := by
    induction p using Polynomial.induction_on' with
    | add p q h i => rw [map_add, DirectSum.add_apply, h, i, coeff_add, add_smul]
    | monomial n a =>
      rw [hm, coeff_monomial]
      by_cases h : n = k
      · subst n
        simp [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
        simp [h]
  have hb : Function.Bijective f := by
    constructor
    · intro p q h
      ext k
      apply (hg k).1
      dsimp only
      rw [← hcoeff, ← hcoeff, h]
    · intro y
      induction y using DirectSum.induction_on with
      | zero => exact ⟨0,map_zero f⟩
      | of k z =>
        obtain ⟨r,rfl⟩ := (hg k).2 z
        exact ⟨_,hm k r⟩
      | add a b ha hb =>
        obtain ⟨p,rfl⟩ := ha
        obtain ⟨q,rfl⟩ := hb
        exact ⟨_,map_add f p q⟩
  exact ⟨x,AlgEquiv.ofBijective f hb,hx,hf,hg,fun n => ⟨hd n,hp n⟩⟩

def coord (i n : ℕ) (x : sphere n) : ℝ :=
  if h : i < n+1 then x.val ⟨i,h⟩ else 0

lemma coord_extend (i n m : ℕ) (h : n ≤ m) (x : sphere n) :
    coord i n x = coord i m (standardSphereInclusion n m h x) := by
  unfold coord
  by_cases hi : i < n+1
  · rw [dite_eq_left hi, dite_eq_left (show i < m+1 by omega)]
    let f := Fin.castLEEmb (Nat.succ_le_succ h)
    change _ = LinearIsometry.piLpExtendByZero 2 ℝ ℝ f x.val (f ⟨i,hi⟩)
    simp [f.injective.extend_apply]
  · rw [dite_eq_right hi]
    split
    · symm
      apply LinearIsometry.piLpExtendByZero_apply_eq_zero
      rintro ⟨j,hj⟩
      have : j.val = i := congrArg Fin.val hj
      omega
    · rfl

def coordinate (i : ℕ) : C(E,ℝ) where
  toFun := Quot.lift (fun a => coord i a.1 a.2) (by
    rintro _ _ ⟨n,m,h,x⟩
    exact coord_extend i n m h x)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma_iff.mpr
    intro n
    change Continuous (coord i n)
    unfold coord
    split
    · exact (PiLp.continuous_apply _ _ _).comp continuous_subtype_val
    · exact continuous_const

lemma stage_injective (n : ℕ) : Function.Injective (stage n) := by
  intro x y h
  apply Subtype.ext
  ext i
  have hc : coord i n x = coord i n y := congrArg (coordinate i) h
  simpa only [coord, dite_eq_left i.isLt] using hc

def flip : C(E,E) where
  toFun := Quot.lift (fun a => stage a.1 (antipodal a.1 a.2)) (by
    rintro _ _ ⟨n,m,h,x⟩
    have he : antipodal m (standardSphereInclusion n m h x) =
        standardSphereInclusion n m h (antipodal n x) :=
      Subtype.ext (map_neg (standardCoordinateInclusion n m h) x.val).symm
    dsimp only
    rw [he]
    exact Quot.sound (Step.extend n m h _))
  continuous_toFun := by
    apply continuous_quot_lift
    exact continuous_sigma_iff.mpr fun n => (stage n).continuous.comp (antipodal n).hom.continuous

lemma flip_flip (x : E) : flip (flip x) = x := by
  induction x using Quot.inductionOn with
  | _ a =>
    exact congrArg (stage a.1) (show antipodal a.1 (antipodal a.1 a.2) = a.2 from
      Subtype.ext (neg_neg _))

lemma fiber (x y : E) : projection y = projection x ↔ y = x ∨ y = flip x := by
  let f : B → Set E := Quot.lift (fun z : E => ({z,flip z} : Set E)) (by
    rintro _ _ ⟨n,u⟩
    change _ = ({flip (stage n u),flip (flip (stage n u))} : Set E)
    rw [flip_flip, Set.pair_comm])
  constructor
  · intro h
    change y ∈ f (projection x)
    rw [← h]
    exact Set.mem_insert _ _
  · rintro (rfl|rfl)
    · rfl
    · induction x using Quot.inductionOn with
      | _ a => exact (Quot.sound (Orbit.flip a.1 a.2)).symm

lemma coordinate_flip (i : ℕ) (x : E) : coordinate i (flip x) = - coordinate i x := by
  induction x using Quot.inductionOn with
  | _ a =>
    change coord i a.1 (antipodal a.1 a.2) = -coord i a.1 a.2
    unfold coord
    split
    · rfl
    · exact neg_zero.symm

lemma exists_coord (x : E) : ∃ i, coordinate i x ≠ 0 := by
  induction x using Quot.inductionOn with
  | _ a =>
    by_contra! h
    have hz : a.2.val = 0 := by
      ext i
      have hc : coord i a.1 a.2 = 0 := h i
      change a.2.val i = (0 : ℝ)
      simpa only [coord, dite_eq_left i.isLt] using hc
    have hm := a.2.property
    simp [hz] at hm

@[instance_reducible] def signAction : AddAction (Fin 2) E where
  vadd g x := if g = 0 then x else flip x
  zero_vadd := by intro x; rfl
  add_vadd := by
    intro g h x
    fin_cases g <;> fin_cases h
    · rfl
    · rfl
    · rfl
    · exact (flip_flip x).symm

theorem covering : IsCoveringMap projection := by
  let _ := signAction
  suffices h : IsAddQuotientCoveringMap projection (Fin 2) from h.isCoveringMap
  refine { toIsQuotientMap := isQuotientMap_quot_mk
           continuous_const_vadd := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro g
    fin_cases g
    · exact continuous_id
    · exact flip.continuous
  · intro y x
    rw [fiber]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨g,rfl⟩
      fin_cases g
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro x
    obtain ⟨i,hi⟩ := exists_coord x
    let U := {y | 0 < coordinate i y * coordinate i x}
    have ho : IsOpen U := isOpen_lt continuous_const ((coordinate i).continuous.mul continuous_const)
    refine ⟨U, ho.mem_nhds (mul_self_pos.mpr hi), ?_⟩
    rintro g ⟨z,⟨y,hy,rfl⟩,hz⟩
    fin_cases g
    · rfl
    · change 0 < coordinate i (flip y) * coordinate i x at hz
      rw [coordinate_flip, neg_mul, neg_pos] at hz
      exact False.elim ((not_lt_of_ge (le_of_lt hz)) hy)

theorem classifyingSpaceOf (hc : ContractibleSpace E) : RealProjectiveSpec.classifyingSpace := by
  refine ⟨hc,covering,fun n x => ⟨?_,fiber (stage n x)⟩⟩
  intro h
  obtain ⟨i,hi⟩ := exists_coord (stage n x)
  have he : coordinate i (stage n x) = coordinate i (flip (stage n x)) := congrArg _ h
  rw [coordinate_flip] at he
  exact hi (by linarith)

open scoped unitInterval
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def trim (n : ℕ) (f : ℕ → ℝ) : V n := WithLp.toLp 2 fun i => f i

lemma trim_extend {n m : ℕ} (h : n ≤ m) (f : ℕ → ℝ) (hf : ∀ i, n < i → f i = 0) :
    standardCoordinateInclusion n m h (trim n f) = trim m f := by
  ext i
  let g := Fin.castLEEmb (Nat.succ_le_succ h)
  by_cases he : i ∈ Set.range g
  · obtain ⟨j,rfl⟩ := he
    change LinearIsometry.piLpExtendByZero 2 ℝ ℝ g (trim n f) (g j) = f j
    simp [g.injective.extend_apply,trim]
  · change _ = f i
    rw [LinearIsometry.piLpExtendByZero_apply_eq_zero he,hf]
    by_contra! hi
    exact he ⟨⟨i,by omega⟩,rfl⟩

def baseSeq (b : Bool) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if b then (if i = 0 then 1 else 0) else f i

def move (b : Bool) (f : ℕ → ℝ) (t : I) (i : ℕ) : ℝ :=
  (1 - t.val) * baseSeq b f i + t.val * (if i = 0 then 0 else f (i-1))

lemma move_support (b : Bool) (n : ℕ) (x : sphere n) (t : I) :
    ∀ i, n+1 < i → move b (fun j => coord j n x) t i = 0 := by
  intro i hi
  have h : i ≠ 0 := by omega
  simp [move,baseSeq,h,coord,show ¬ i ≤ n by omega,show ¬ i-1 ≤ n by omega]

lemma move_ne (b : Bool) (n : ℕ) (x : sphere n) (t : I) :
    trim (n+1) (move b (fun j => coord j n x) t) ≠ 0 := by
  intro hz
  let f := fun i => coord i n x
  have hall (i : ℕ) : move b f t i = 0 := by
    by_cases hi : i < n+2
    · exact congrArg (fun v : V (n+1) => v ⟨i,hi⟩) hz
    exact move_support b n x t i (by omega)
  obtain ⟨i,hi⟩ := exists_coord (stage n x)
  change f i ≠ 0 at hi
  by_cases ht : 1 - t.val = 0
  · have h := hall (i+1)
    simp [move,show t.val = 1 by linarith] at h
    exact hi h
  cases b
  · apply hi
    clear hi
    induction i with
    | zero =>
      have h := hall 0
      simpa [move,baseSeq,ht] using h
    | succ i ih =>
      have h := hall (i+1)
      simp [move,baseSeq,ht,ih] at h
      exact h
  · have h := hall 0
    simp [move,baseSeq,ht] at h

def motion (b : Bool) (n : ℕ) (x : sphere n) (t : I) : V (n+1) :=
  trim (n+1) (move b (fun j => coord j n x) t)

def unitMotion (b : Bool) (n : ℕ) (x : sphere n) (t : I) : sphere (n+1) :=
  ⟨‖motion b n x t‖⁻¹ • motion b n x t, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr (move_ne b n x t)⟩

lemma motion_compat (b : Bool) (n m : ℕ) (h : n ≤ m) (x : sphere n) (t : I) :
    standardSphereInclusion (n+1) (m+1) (Nat.succ_le_succ h) (unitMotion b n x t) =
      unitMotion b m (standardSphereInclusion n m h x) t := by
  have he : standardCoordinateInclusion _ _ (Nat.succ_le_succ h) (motion b n x t) =
      motion b m (standardSphereInclusion n m h x) t := by
    unfold motion
    rw [trim_extend _ _ (move_support b n x t), funext (fun i => coord_extend i n m h x)]
  apply Subtype.ext
  change standardCoordinateInclusion _ _ (Nat.succ_le_succ h) (_ • motion b n x t) =
    ‖motion b m (standardSphereInclusion n m h x) t‖⁻¹ • motion b m (standardSphereInclusion n m h x) t
  rw [← he, LinearIsometry.norm_map,map_smul]

def localMotion (b : Bool) (n : ℕ) : C(sphere n × I,E) where
  toFun p := stage (n+1) (unitMotion b n p.1 p.2)
  continuous_toFun := by
    have hc (i : ℕ) : Continuous (fun p : sphere n × I => coord i n p.1) :=
      (coordinate i).continuous.comp ((stage n).continuous.comp continuous_fst)
    have hv : Continuous (fun p : sphere n × I => motion b n p.1 p.2) := by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      change Continuous (fun p : sphere n × I => move b (fun j => coord j n p.1) p.2 i)
      unfold move baseSeq
      split_ifs <;> fun_prop
    apply (stage (n+1)).continuous.comp
    exact (Continuous.smul (hv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr
      (move_ne b n p.1 p.2))) hv).subtype_mk _

def paths (b : Bool) : C(E,C(I,E)) where
  toFun := Quot.lift (fun a => (localMotion b a.1).curry a.2) (by
    rintro _ _ ⟨n,m,h,x⟩
    ext t
    change stage (n+1) (unitMotion b n x t) =
      stage (m+1) (unitMotion b m (standardSphereInclusion n m h x) t)
    rw [← motion_compat]
    exact Quot.sound (Step.extend _ _ _ _))
  continuous_toFun := by
    apply continuous_quot_lift
    exact continuous_sigma_iff.mpr fun n => (localMotion b n).curry.continuous

lemma start (x : E) : paths false x 0 = x := by
  induction x using Quot.inductionOn with
  | _ a =>
    obtain ⟨n,x⟩ := a
    have hu : unitMotion false n x 0 = standardSphereInclusion n (n+1) (by omega) x := by
      have hm : motion false n x 0 = standardCoordinateInclusion n (n+1) (by omega) x.val := by
        let f := fun i => coord i n x
        have hf : trim n f = x.val := by
          ext i
          change coord i n x = _
          simp only [coord,dite_eq_left i.isLt]
        have hs : ∀ i, n < i → f i = 0 := by
          intro i hi
          simp [f,coord,not_le.mpr hi]
        rw [← show standardCoordinateInclusion n (n+1) (by omega) (trim n f) =
          standardCoordinateInclusion n (n+1) (by omega) x.val from congrArg _ hf,
          trim_extend _ _ hs]
        ext i
        change move false f 0 i = f i
        simp [move,baseSeq]
      apply Subtype.ext
      change ‖motion false n x 0‖⁻¹ • motion false n x 0 = _
      have hx : ‖x.val‖ = 1 := by simp
      rw [hm,LinearIsometry.norm_map,hx,inv_one,one_smul]
      rfl
    change stage (n+1) (unitMotion false n x 0) = stage n x
    rw [hu]
    exact (Quot.sound (Step.extend n _ _ x)).symm

lemma finish (x : E) : paths false x 1 = paths true x 1 := by
  induction x using Quot.inductionOn with
  | _ a =>
    apply congrArg (stage (a.1+1))
    have hm : motion false a.1 a.2 1 = motion true a.1 a.2 1 := by
      apply congrArg (trim (a.1+1))
      funext i
      simp [move]
    exact Subtype.ext (by simp only [unitMotion,hm])

lemma common_start (x y : E) : paths true x 0 = paths true y 0 := by
  induction x using Quot.inductionOn with
  | _ a =>
    induction y using Quot.inductionOn with
    | _ b =>
      let n := a.1+b.1
      let u := standardSphereInclusion a.1 n (by unfold n; omega) a.2
      let v := standardSphereInclusion b.1 n (by unfold n; omega) b.2
      have ha : Quot.mk Step a = stage n u := Quot.sound (Step.extend _ _ _ _)
      have hb : Quot.mk Step b = stage n v := Quot.sound (Step.extend _ _ _ _)
      rw [ha,hb]
      apply congrArg (stage (n+1))
      have hm : motion true n u 0 = motion true n v 0 := by
        apply congrArg (trim (n+1))
        funext i
        simp [move,baseSeq]
      exact Subtype.ext (by simp only [unitMotion,hm])

theorem contractible : ContractibleSpace E := by
  let z : E := stage 0 ⟨EuclideanSpace.single 0 1, by simp⟩
  let shift : C(E,E) := ⟨fun x => paths true x 1,
    (paths true).uncurry.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let H : (ContinuousMap.id E).Homotopy shift :=
    { toFun := fun p => paths false p.2 p.1
      continuous_toFun := (paths false).uncurry.continuous.comp continuous_swap
      map_zero_left := start
      map_one_left := finish }
  let K : (ContinuousMap.const E (paths true z 0)).Homotopy shift :=
    { toFun := fun p => paths true p.2 p.1
      continuous_toFun := (paths true).uncurry.continuous.comp continuous_swap
      map_zero_left := fun x => common_start x z
      map_one_left := fun _ => rfl }
  exact (contractible_iff_id_nullhomotopic E).mpr ⟨_,⟨H.trans K.symm⟩⟩

theorem classifyingSpace : RealProjectiveSpec.classifyingSpace :=
  classifyingSpaceOf contractible


lemma inclusion_injective (n : ℕ) : Function.Injective (inclusion n) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      intro h
      apply Quotient.sound
      rcases (fiber (stage n y) (stage n x)).mp h with he|he
      · exact Or.inl (congrArg Subtype.val (stage_injective n he))
      · exact Or.inr (congrArg Subtype.val (stage_injective n
          (show stage n x = stage n (antipodal n y) from he)))

lemma inclusion_comp (n m : ℕ) (h : n ≤ m) :
    standardInclusion n m h ≫ inclusion m = inclusion n := by
  ext a
  induction a using Quotient.inductionOn with
  | _ x => exact congrArg projection (Quot.sound (Step.extend n m h x)).symm

lemma inclusion_range_mono {n m : ℕ} (h : n ≤ m) :
    Set.range (inclusion n) ⊆ Set.range (inclusion m) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨standardInclusion n m h x,ConcreteCategory.congr_hom (inclusion_comp n m h) x⟩

lemma exhaust (x : RP) : ∃ n, x ∈ Set.range (inclusion n) := by
  induction x using Quot.inductionOn with
  | _ z =>
    induction z using Quot.inductionOn with
    | _ a => exact ⟨a.1,quotientMap a.1 a.2,rfl⟩

lemma closed_of_stages (s : Set RP) (h : ∀ n, IsClosed (inclusion n ⁻¹' s)) : IsClosed s := by
  have hq : Topology.IsQuotientMap (fun a : Σ n, ↥(sphere n) => projection (stage a.1 a.2)) :=
    (isQuotientMap_quot_mk (r := Orbit)).comp (isQuotientMap_quot_mk (r := Step))
  rw [← isOpen_compl_iff, ← hq.isCoinducing.isOpen_preimage,Set.preimage_compl,
    isOpen_compl_iff,isClosed_sigma_iff]
  exact fun n => (h n).preimage (quotientMap n).hom.continuous

lemma inclusion_embedding (n : ℕ) : Topology.IsClosedEmbedding (inclusion n) := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (inclusion n).hom.continuous (inclusion_injective n)
  intro s hs
  apply closed_of_stages
  intro m
  let k := n+m
  let i := standardInclusion n k (by unfold k; omega)
  let j := standardInclusion m k (by unfold k; omega)
  have hi (x : projective n) : inclusion k (i x) = inclusion n x :=
    ConcreteCategory.congr_hom (inclusion_comp _ _ _) x
  have hj (x : projective m) : inclusion k (j x) = inclusion m x :=
    ConcreteCategory.congr_hom (inclusion_comp _ _ _) x
  have he : inclusion m ⁻¹' (inclusion n '' s) = j ⁻¹' (i '' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact exists_congr fun y => and_congr_right fun _ => by
      rw [← hi, ← hj, (inclusion_injective k).eq_iff]
  rw [he]
  exact (hs.isCompact.image i.hom.continuous).isClosed.preimage j.hom.continuous

lemma compact_stage {K : Set RP} (hK : IsCompact K) :
    ∃ n, K ⊆ Set.range (inclusion n) := by
  by_contra! he
  choose x hx hout using fun n => Set.not_subset.mp (he n)
  let T (n : ℕ) := x '' Set.Ici n
  have ht (n : ℕ) : IsClosed (T n) := by
    apply closed_of_stages
    intro m
    apply Set.Finite.isClosed
    apply Set.Finite.subset (((Set.finite_Iio m).image x).preimage (inclusion_injective m).injOn)
    rintro y ⟨i,_,hi⟩
    refine ⟨i,?_,hi⟩
    exact lt_of_not_ge fun h => hout i (inclusion_range_mono h ⟨y,hi.symm⟩)
  have hk : T 0 ⊆ K := Set.image_subset_iff.mpr fun i _ => hx i
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun i => Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ i)))
    (fun i => ⟨x i,i,Set.self_mem_Ici,rfl⟩) (hK.of_isClosed_subset (ht 0) hk) ht
  obtain ⟨m,hm⟩ := exhaust y
  obtain ⟨i,hi,rfl⟩ := Set.mem_iInter.mp hy m
  exact hout i (inclusion_range_mono hi hm)

open HomologicalComplex
open scoped Simplicial
open Opposite

lemma simplex_stage (k : ℕ) (s : Simplex RP k) :
    ∃ N, ∀ n ≥ N, ∃ u : Simplex (projective n) k,
      (TopCat.toSSet.map (inclusion n)).app (op ⦋k⦌) u = s := by
  let f := simplexEquiv RP k s
  obtain ⟨N,hN⟩ := compact_stage (isCompact_range f.continuous)
  refine ⟨N,fun n hn => ?_⟩
  choose g hg using fun z => inclusion_range_mono hn (hN (Set.mem_range_self z))
  have he : (inclusion n) ∘ g = f := funext hg
  have hc := (inclusion_embedding n).isInducing.continuous_iff.mpr (he.symm ▸ f.continuous :
    Continuous ((inclusion n) ∘ g))
  refine ⟨(simplexEquiv _ _).symm ⟨g,hc⟩, (simplexEquiv _ _).injective ?_⟩
  rw [P202.SingularChains.simplexEquiv_postcomp, Equiv.apply_symm_apply]
  exact ContinuousMap.ext hg

lemma chains_stage (k : ℕ) (z : Chains F RP k) :
    ∃ N, ∀ n ≥ N, ∃ u : Chains F (projective n) k,
      ((chainMap F F (inclusion n)).f k).hom u = z := by
  induction z using Finsupp.induction with
  | zero => exact ⟨0,fun _ _ => ⟨0,map_zero _⟩⟩
  | single_add s a z _ _ ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := simplex_stage k s
    refine ⟨max N M, fun n hn => ?_⟩
    obtain ⟨u,hu⟩ := hN n (le_max_left _ _ |>.trans hn)
    obtain ⟨v,hv⟩ := hM n (le_max_right _ _ |>.trans hn)
    exact ⟨Finsupp.single v a + u, by rw [map_add,hu,P202.SingularChains.chainMap_single,hv]⟩

abbrev incChain (n : ℕ) : ordinaryComplex F F (projective n) ⟶ ordinaryComplex F F RP := (ordinaryFunctor F F).map (inclusion n)

lemma incChain_eq (n k : ℕ) :
    (incChain n).f k = (ordinaryNonnegativeIso F F (projective n) k).hom ≫
      (chainMap F F (inclusion n)).f k ≫ (ordinaryNonnegativeIso F F RP k).inv :=
  extendMap_f _ _ (show (degreeEmbedding 0).f k = (k : ℤ) by change 0 + (k : ℤ) = _; omega)

lemma inc_inj (n : ℕ) (i : ℤ) : Function.Injective ((incChain n).f i) := by
  by_cases hi : i < 0
  · have hsub := ModuleCat.isZero_iff_subsingleton.mp
      (P202.SingularChains.ordinary_negative_chains F F (projective n) i hi)
    exact fun a b _ => hsub.elim a b
  lift i to ℕ using le_of_not_gt hi
  have hm : Mono ((chainMap F F (inclusion n)).f i) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (Finsupp.mapDomain (M := F)
      ((TopCat.toSSet.map (inclusion n)).app (op ⦋i⦌)))
    apply Finsupp.mapDomain_injective
    intro a b h
    apply (simplexEquiv (projective n) i).injective
    have he := congrArg (simplexEquiv RP i) h
    rw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp] at he
    exact ContinuousMap.ext fun z => inclusion_injective n (ContinuousMap.congr_fun he z)
  rw [incChain_eq]
  exact (ModuleCat.mono_iff_injective _).mp (by infer_instance)

lemma iso_lift {A B C D : ModuleCat.{0} F} (e : A ≅ B) (d : D ≅ C) (g : B ⟶ C)
    (u : B) (z : D) (hu : g u = d.hom z) :
    ∃ a, (e.hom ≫ g ≫ d.inv) a = z := by
  refine ⟨e.inv u,?_⟩
  rw [ConcreteCategory.comp_apply,e.inv_hom_id_apply,ConcreteCategory.comp_apply,hu,d.hom_inv_id_apply]

lemma ordinary_stage (i : ℤ) (z : (ordinaryComplex F F RP).X i) :
    ∃ N, ∀ n ≥ N, ∃ u, (incChain n).f i u = z := by
  by_cases hi : i < 0
  · have hsub := ModuleCat.isZero_iff_subsingleton.mp
      (P202.SingularChains.ordinary_negative_chains F F RP i hi)
    exact ⟨0,fun _ _ => ⟨0,hsub.elim _ _⟩⟩
  lift i to ℕ using le_of_not_gt hi
  obtain ⟨N,hN⟩ := chains_stage i ((ordinaryNonnegativeIso F F RP i).hom z)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨u,hu⟩ := hN n hn
  rw [incChain_eq]
  exact iso_lift _ _ _ u z hu

section
variable {K L : ChainComplex (ModuleCat.{0} F) ℤ} (f : K ⟶ L) (i : ℤ)

lemma cycle_of (a : K.X i) (ha : K.d i ((ComplexShape.down ℤ).next i) a = 0) :
    ∃ b, K.iCycles i b = a := by
  let s := K.sc i
  let u : LinearMap.ker s.g.hom := ⟨a,ha⟩
  exact ⟨s.moduleCatCyclesIso.inv u, ConcreteCategory.congr_hom s.moduleCatCyclesIso_inv_iCycles u⟩

lemma pi_surj : Function.Surjective (K.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

lemma hom_zero (a : K.cycles i) : K.homologyπ i a = 0 ↔
    ∃ u, K.d ((ComplexShape.down ℤ).prev i) i u = K.iCycles i a :=
  P202.CupProduct.shortComplex_homologyπ_eq_zero_iff F (K.sc i) a

lemma induced_pi (a : K.cycles i) :
    homologyMap f i (K.homologyπ i a) = L.homologyπ i (cyclesMap f i a) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f i) a

lemma induced_cycle (a : K.cycles i) :
    L.iCycles i (cyclesMap f i a) = f.f i (K.iCycles i a) :=
  ConcreteCategory.congr_hom (cyclesMap_i f i) a

lemma lift_class (hf : ∀ j, Function.Injective (f.f j))
    (a : L.cycles i) (u : K.X i) (hu : f.f i u = L.iCycles i a) :
    ∃ b, homologyMap f i b = L.homologyπ i a := by
  let j := (ComplexShape.down ℤ).next i
  have h : K.d i j u = 0 := by
    apply hf j
    rw [map_zero,← ConcreteCategory.comp_apply,← f.comm,ConcreteCategory.comp_apply,hu]
    exact ConcreteCategory.congr_hom (L.iCycles_d i j) a
  obtain ⟨b,hb⟩ := cycle_of i u h
  refine ⟨K.homologyπ i b,?_⟩
  rw [induced_pi]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance
  rw [induced_cycle,hb,hu]

end

lemma hom_comp (n m : ℕ) (h : n ≤ m) (i : ℤ)
    (z : homology F F (projective n) i) :
    homologyMap (incChain m) i ((homologyFunctor F F i).map (standardInclusion n m h) z) =
      homologyMap (incChain n) i z :=
  ConcreteCategory.congr_hom (((homologyFunctor F F i).map_comp
    (standardInclusion n m h) (inclusion m)).symm.trans
      (congrArg _ (inclusion_comp n m h))) z

lemma hom_surj (n k : ℕ) (hk : k ≤ n) :
    Function.Surjective (homologyMap (incChain n) (k : ℤ)) := by
  intro y
  obtain ⟨a,rfl⟩ := pi_surj (K := ordinaryComplex F F RP) k y
  obtain ⟨N,hN⟩ := ordinary_stage k ((ordinaryComplex F F RP).iCycles k a)
  let m := max n N
  obtain ⟨u,hu⟩ := hN m (le_max_right _ _)
  obtain ⟨b,hb⟩ := lift_class (incChain m) k (inc_inj m) a u hu
  let h : n ≤ m := le_max_left _ _
  have he := (ConcreteCategory.isIso_iff_bijective _).mp
    (StandardRestriction.homology_isIso n m k h hk)
  obtain ⟨z,hz⟩ := he.2 b
  exact ⟨z,(hom_comp n m h k z).symm.trans ((congrArg _ hz).trans hb)⟩

lemma hom_inj (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (homologyMap (incChain n) (k : ℤ)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a,rfl⟩ := pi_surj (K := ordinaryComplex F F (projective n)) k z
  rw [induced_pi,hom_zero] at hz
  obtain ⟨u,hu⟩ := hz
  let j := (ComplexShape.down ℤ).prev (k : ℤ)
  obtain ⟨N,hN⟩ := ordinary_stage j u
  let m := max n N
  obtain ⟨v,hv⟩ := hN m (le_max_right _ _)
  let h : n ≤ m := le_max_left _ _
  have he := (ConcreteCategory.isIso_iff_bijective _).mp
    (StandardRestriction.homology_isIso n m k h hk)
  apply he.1
  let f : ordinaryComplex F F (projective n) ⟶ ordinaryComplex F F (projective m) :=
    (ordinaryFunctor F F).map (standardInclusion n m h)
  change homologyMap f (k : ℤ) _ = homologyMap f (k : ℤ) 0
  rw [map_zero,induced_pi,hom_zero]
  refine ⟨v,inc_inj m k ?_⟩
  have hf : f ≫ incChain m = incChain n :=
    ((ordinaryFunctor F F).map_comp _ _).symm.trans (congrArg _ (inclusion_comp n m h))
  rw [induced_cycle,← ConcreteCategory.comp_apply,← (incChain m).comm,
      ConcreteCategory.comp_apply,hv,hu,induced_cycle,← hf]
  rfl

lemma hom_iso (n k : ℕ) (hk : k ≤ n) :
    IsIso ((homologyFunctor F F (k : ℤ)).map (inclusion n)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hom_inj n k hk,hom_surj n k hk⟩

theorem stableRestriction : RealProjectiveSpec.stableRestriction := by
  intro n k hk
  have := hom_iso n k hk
  let e := (asIso ((homologyFunctor F F (k : ℤ)).map (inclusion n))).toLinearEquiv
  let dual (Y : TopCat.{0}) := LinearEquiv.ofBijective
    (P202Specs.UniversalCoefficients.evaluation F F (ordinaryComplex F F Y) (k : ℤ))
    ((P202.UniversalCoefficients.field_duality F).1 Y k)

  let b := (dual RP).trans ((LinearEquiv.arrowCongr e.symm (LinearEquiv.refl F F)).trans (dual (projective n)).symm)
  suffices he : (⇑(hPullback F (inclusion n) k)) = b by rw [he]; exact b.bijective
  funext a
  apply (dual (projective n)).injective
  change _ = dual (projective n) ((dual (projective n)).symm _)
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro z
  have hn := P202.UniversalCoefficientsCohomology.evaluation_natural F F F
    (incChain n) (LinearMap.id : F →ₗ[F] F) (k : ℤ) a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at hn
  exact hn

open Top03.SingularSimplexLifts P202Specs.CohomologyPairs
abbrev Total := TopCat.of E
lemma cov : P202Specs.Topology.Covering projection :=
  (P202.Topology.coveringBridge _ _ _).mpr ⟨covering,isQuotientMap_quot_mk.surjective⟩

def sectionPoint (x : RP) : E := (cov.1 x).choose
lemma section_eq (x : RP) : projection (sectionPoint x) = x := (cov.1 x).choose_spec

def sheet (e : E) : F := by
  classical
  exact if e = sectionPoint (projection e) then 0 else 1

lemma flip_ne (x : E) : x ≠ flip x := by
  induction x using Quot.inductionOn with
  | _ a => exact (classifyingSpace.2.2 a.1 a.2).1

lemma proj_flip (x : E) : projection (flip x) = projection x :=
  (fiber x _).mpr (Or.inr rfl)

lemma sheet_flip (x : E) : sheet (flip x) = 1 - sheet x := by
  classical
  unfold sheet
  rw [proj_flip]
  rcases (fiber x _).mp (section_eq (projection x)) with h|h
  · simp [h,(flip_ne x).symm]
  · simp [h,flip_ne x]

lemma sheet_eq (x y : E) (h : projection x = projection y) :
    sheet x = sheet y ↔ x = y := by
  rcases (fiber y x).mp h with rfl|rfl
  · simp
  · rw [sheet_flip]
    have ha : ∀ a : F, 1 - a ≠ a := by decide
    simp [ha,(flip_ne y).symm]

abbrev push {X Y : TopCat.{0}} (p : X ⟶ Y) {n : ℕ} (s : Simplex X n) : Simplex Y n :=
  (TopCat.toSSet.map p).app (op ⦋n⦌) s

lemma vertex_push {X Y : TopCat.{0}} (p : X ⟶ Y) {n : ℕ} (s : Simplex X n)
    (i : Fin (n+1)) : vertex (push p s) i = p (vertex s i) := by
  rw [show push p s = postcompose p.hom s from (postcompose_eq_sSetMap p s).symm,vertex_postcompose]

lemma lifts {n : ℕ} (s : Simplex RP n) : ∃ u, push projection u = s := by
  obtain ⟨u,⟨hu,_⟩,_⟩ := existsUniqueLift (E := Total) projection cov s _ (section_eq _)
  exact ⟨u,(simplexEquiv RP n).injective (ContinuousMap.ext hu)⟩

def chosen {n : ℕ} (s : Simplex RP n) := (lifts s).choose

def changeSheet (s : Simplex RP 1) : F :=
  sheet (vertex (chosen s) 1) - sheet (vertex (chosen s) 0)

lemma change_push (s : Simplex Total 1) :
    changeSheet (push projection s) = sheet (vertex s 1) - sheet (vertex s 0) := by
  let t := chosen (push projection s)
  have ht : push projection t = push projection s := (lifts _).choose_spec
  have hl : IsLift (E := Total) projection (push projection s) t := by
    rw [← ht]
    exact fun _ => rfl
  have he := congrArg (fun a => vertex a 0) ht
  dsimp only at he
  rw [vertex_push,vertex_push] at he
  have uniq := (existsUniqueLift (E := Total) projection cov (push projection s)
    (vertex t 0) (hl _))
  change sheet (vertex t 1) - sheet (vertex t 0) = _
  rcases (fiber _ _).mp he with h|h
  · rw [show t = s from uniq.unique ⟨hl,rfl⟩ ⟨fun _ => rfl,h.symm⟩]
  · let v : Simplex Total 1 := postcompose (X' := Total) flip s
    have hv : IsLift (E := Total) projection (push projection s) v := by
      intro x
      simp only [v,postcompose,Equiv.apply_symm_apply,ContinuousMap.comp_apply]
      exact proj_flip _
    have hv0 : vertex v 0 = vertex t 0 := (vertex_postcompose (X := Total) (n := 1) (X' := Total) flip s 0).trans h.symm
    rw [show t = v from uniq.unique ⟨hl,rfl⟩ ⟨hv,hv0⟩]
    simp only [v,vertex_postcompose,sheet_flip]
    exact (by decide : ∀ a b : F, 1-a-(1-b) = a-b) _ _

lemma vertex_face {X : TopCat.{0}} {n : ℕ} (s : Simplex X (n+1))
    (i : Fin (n+2)) (j : Fin (n+1)) :
    vertex (face i s) j = vertex s (i.succAbove j) :=
  vertex_restrict (SimplexCategory.δ i) s j

lemma closed_edge {X : TopCat.{0}} (s : Simplex X 1) :
    face 0 s = face 1 s ↔ vertex s 1 = vertex s 0 := by
  have hv (a : Simplex X 0) : TopCat.toSSetObj₀Equiv a = vertex a 0 := by
    change simplexEquiv X 0 a default = _
    exact congrArg _ (Subsingleton.elim _ _)
  rw [← TopCat.toSSetObj₀Equiv.injective.eq_iff,hv,hv,vertex_face,vertex_face]
  rfl

def χ : Cochain F RP 1 := Finsupp.llift F F F _ changeSheet

lemma χ_single (s : Simplex RP 1) : χ (Finsupp.single s 1) = changeSheet s := by
  simp [χ]

lemma χ_closed : delta F RP 1 χ = 0 := by
  apply (Finsupp.basisSingleOne : Module.Basis _ F (Chains F RP 2)).ext
  intro s
  obtain ⟨u,rfl⟩ := lifts s
  change χ (boundary F F RP 1 (Finsupp.single (push projection u) 1)) = 0
  rw [P202.SingularChains.boundary_single,Fin.sum_univ_three]
  have hp (i : Fin 3) : face i (push projection u) = push projection (face i u) := rfl
  simp only [hp,map_add,map_zsmul,χ_single,change_push,vertex_face]
  change ( (-1 : ℤ)^0 • (sheet (vertex u 2) - sheet (vertex u 1)) +
    (-1 : ℤ)^1 • (sheet (vertex u 2) - sheet (vertex u 0)) +
    (-1 : ℤ)^2 • (sheet (vertex u 1) - sheet (vertex u 0))) = 0
  norm_num

def coc := P202.CupProduct.cycleOfCochain F RP 1 χ χ_closed
def xClass : H F RP 1 := (ordinaryCochains F F RP).homologyπ 1 coc

lemma detects_edge (s : Simplex Total 1)
    (h : face 0 (push projection s) = face 1 (push projection s)) :
    χ (Finsupp.single (push projection s) 1) = 0 ↔ face 0 s = face 1 s := by
  rw [closed_edge,vertex_push,vertex_push] at h
  rw [χ_single,change_push,sub_eq_zero,sheet_eq _ _ h,closed_edge]

lemma detects : Detects projection xClass := by
  refine ⟨coc,rfl,fun s h => ?_⟩
  simp only [coc,P202.CupProduct.cocycleValue_cycleOfCochain]
  exact detects_edge s h

lemma detects_finite (n : ℕ) :
    Detects (quotientMap n) (hPullback F (inclusion n) 1 xClass) := by
  refine ⟨_,(P202.CupProduct.hPullback_homologyπ F (inclusion n) 1 coc).symm,?_⟩
  intro s t h
  let g : sphere n ⟶ Total := TopCat.ofHom (stage n)
  have hh : face 0 (push projection (push g s)) = face 1 (push projection (push g s)) :=
    congrArg (push (inclusion n) (n := 0)) h
  have heq : face 0 (push g s) = face 1 (push g s) ↔ face 0 s = face 1 s := by
    rw [closed_edge,closed_edge,vertex_push,vertex_push]
    exact (stage_injective n).eq_iff
  rw [P202.CupProduct.cocycleValue_pullback]
  simp only [coc,P202.CupProduct.cocycleValue_cycleOfCochain]
  change χ (((chainMap F F (inclusion n)).f 1).hom (Finsupp.single (push (quotientMap n) s) 1)) = 0 ↔ _
  rw [P202.SingularChains.chainMap_single]
  exact (detects_edge _ hh).trans heq

lemma vanishes_on_loop {X : TopCat.{0}} (a : (ordinaryCochains F F X).cycles 1)
    (ha : (ordinaryCochains F F X).homologyπ 1 a = 0)
    (s : Simplex X 1) (hs : face 0 s = face 1 s) :
    cocycleValue F X 1 a (Finsupp.single s 1) = 0 := by
  obtain ⟨u,hu⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff F
    ((ordinaryCochains F F X).sc 1) a).mp ha
  have hb : ∃ u, (ordinaryCochains F F X).d 0 1 u = (ordinaryCochains F F X).iCycles 1 a := by
    have hp : (ComplexShape.up ℤ).prev 1 = 0 := by simp
    have hb : ∃ u, (ordinaryCochains F F X).d ((ComplexShape.up ℤ).prev 1) 1 u =
        (ordinaryCochains F F X).iCycles 1 a := ⟨u,hu⟩
    rwa [hp] at hb
  obtain ⟨v,hv⟩ := hb
  unfold cocycleValue
  have hval : ordinaryCochainsEquiv F F X 1 ((ordinaryCochains F F X).iCycles (1 : ℕ) a) =
      delta F X 0 (ordinaryCochainsEquiv F F X 0 v) :=
    (congrArg (ordinaryCochainsEquiv F F X 1) hv.symm).trans
      (P202.CupProduct.ordinaryCochainsEquiv_d F X 0 v)
  rw [hval]
  change ordinaryCochainsEquiv F F X 0 v (boundary F F X 0 (Finsupp.single s 1)) = 0
  rw [P202.SingularChains.boundary_single,Fin.sum_univ_two,hs]
  simp


lemma nonzero_finite (n : ℕ) (hn : 1 ≤ n) : hPullback F (inclusion n) 1 xClass ≠ 0 := by
  obtain ⟨a,ha,he⟩ := detects_finite n
  intro hz
  have : PathConnectedSpace (sphere n) := by
    cases n with
    | zero => omega
    | succ k => exact P202.SpheresDisks.sphere_pathConnected k
  let x : sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p := PathConnectedSpace.somePath x (antipodal n x)
  let s := (simplexEquiv (sphere n) 1).symm
    (p.toContinuousMap.comp ⟨Convexity.StdSimplex.homeomorphI,Convexity.StdSimplex.homeomorphI.continuous⟩)
  have h0 : vertex s 0 = x := by simp [s,vertex,p]
  have h1 : vertex s 1 = antipodal n x := by simp [s,vertex,p]
  have hc : face 0 (push (quotientMap n) s) = face 1 (push (quotientMap n) s) := by
    rw [closed_edge,vertex_push,vertex_push,h0,h1]
    exact Quotient.sound (Or.inr rfl)
  have hs := (he s hc).mp (vanishes_on_loop a (ha.trans hz) _ hc)
  rw [closed_edge,h1,h0] at hs
  exact (classifyingSpace.2.2 n x).1 (congrArg (stage n) hs.symm)

theorem universalClass : RealProjectiveSpec.universalClass :=
  ⟨xClass,detects,detects_finite,nonzero_finite⟩

theorem calculation : RealProjectiveSpec.calculation :=
  calculationOf stableRestriction universalClass

end IndexGeometry.TOP05.RealProjective
