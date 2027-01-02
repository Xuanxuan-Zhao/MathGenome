import Mathlib.GroupTheory.Perm.Fin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnFrames
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesWeights.Columns
open Insertion JamesSplittingSpec TriangleSpec Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- The positions of the left column among the heights in the merged column.
Column sizes here are actual sizes. -/
abbrev Shuffles (i j : ℕ) :=
  ↥(Finset.univ.powersetCard i : Finset (Finset (Fin (i+j))))

variable {i j : ℕ}

lemma first_size (s : Shuffles i j) : s.val.card = i :=
  (Finset.mem_powersetCard.mp s.property).2

lemma second_size (s : Shuffles i j) : s.valᶜ.card = j := by
  simp [Finset.card_compl,first_size]

def interleave (s : Shuffles i j) : Equiv.Perm (Fin (i+j)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (s.val.orderIsoOfFin (first_size s)).toEquiv
    ((s.valᶜ.orderIsoOfFin (second_size s)).toEquiv.trans
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))).trans
    (Equiv.sumCompl (· ∈ s.val)))

lemma interleave_left (s : Shuffles i j) (x : Fin i) :
    interleave s (Fin.castAdd j x) = s.val.orderEmbOfFin (first_size s) x := by
  change interleave s (finSumFinEquiv (.inl x)) = _
  unfold interleave
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma interleave_right (s : Shuffles i j) (x : Fin j) :
    interleave s (Fin.natAdd i x) = s.valᶜ.orderEmbOfFin (second_size s) x := by
  change interleave s (finSumFinEquiv (.inr x)) = _
  unfold interleave
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma interleave_injective : Function.Injective (interleave (i := i) (j := j)) := by
  have eq (s : Shuffles i j) : Set.range (fun x => interleave s (Fin.castAdd j x)) =
      (s.val : Set (Fin (i+j))) := by
    ext y
    simp only [Set.mem_range,interleave_left,Finset.mem_coe]
    constructor
    · rintro ⟨x,rfl⟩; exact Finset.orderEmbOfFin_mem _ _ _
    · intro h
      obtain ⟨x,hx⟩ := (s.val.orderIsoOfFin (first_size s)).surjective ⟨y,h⟩
      exact ⟨x,congrArg Subtype.val hx⟩
  intro s t h
  apply Subtype.ext
  apply Finset.coe_injective
  rw [← eq,← eq,h]

lemma sign_twist (u : ℤˣ) {m : ℕ} (hm : 1 ≤ m) :
    (u : ℤ) * (u : ℤ)^(2*m-1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (by omega),pow_mul]
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

/-- With the orientation sign and the odd-label sign, the total local
coefficient is the unsigned binomial. -/
theorem shuffle_coefficient (R : Type) [CommRing R] (a b m : ℕ) (hm : 1 ≤ m) :
    (∑ s : Shuffles (a+1) (b+1),
      let u : ℤ := Equiv.Perm.sign (interleave s)
      ((u * u^(2*m-1) : ℤ) : R)) = bin a b := by
  simp only [sign_twist _ hm,Int.cast_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  simp [Shuffles,bin]

open Classical
open JointGeometry.StableModels.SuspensionGeometry.Specs
open IndexGeometry.TOP05.Sequential (suspensionSpectrumOf)
attribute [local instance] Fintype.ofFinite
variable {n r : ℕ} {b : Bool}

namespace Incidence

/-- Each column contributes a factor of minus one to the power one plus the number of preceding slots. -/
def orient : ℕ → List ℕ → ℤ
  | _, [] => 1
  | k, a::l => (-1)^(k+1) * orient (k+a+1) l

lemma orient_sq (k : ℕ) (w : List ℕ) : orient k w * orient k w = 1 := by
  induction w generalizing k with
  | nil => simp [orient]
  | cons a w ih =>
    rw [orient,mul_mul_mul_comm,ih,← mul_pow]
    simp

/-- Sum over splits with a sign for each preceding moving coordinate and each moving slot in the left half.
The function f selects the merged word. -/
def weighted (m : ℕ) (f : Co ℤ) (a c : ℕ) (l : List ℕ) : ℤ :=
  (-1)^a * (∑ s : Shuffles (a+1) (c+1),
    let u : ℤ := Equiv.Perm.sign (interleave s)
    u * u^(2*m-1)) * f ((a+c+1)::l)

def raw (m : ℕ) (f : Co ℤ) : List ℕ → ℤ
  | [] => 0
  | a::l => (match l with
    | [] => 0
    | c::t => weighted m f a c t) + (-1)^a * raw m (pre a f) l

lemma raw_orient (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (f : Co ℤ) (w : List ℕ) :
    raw m (fun t => orient k t * f t) w =
      orient k w * ((-1)^k * d f w) := by
  induction w generalizing k f with
  | nil => simp [raw,d]
  | cons a l ih =>
    rw [raw.eq_def,d]
    dsimp only
    have e : pre a (fun t => orient k t * f t) =
        fun t => orient (k+a+1) t * pre a (fun u => (-1)^(k+1) * f u) t := by
      funext t
      simp only [pre,orient]
      ring
    have lin (z : ℤ) (g : Co ℤ) (v : List ℕ) :
        d (fun t => z * g t) v = z * d g v := by
      induction v generalizing g with
      | nil => simp [d]
      | cons p v hv =>
        rw [d,d,show pre p (fun t => z * g t) = fun t => z * pre p g t from rfl,hv]
        cases v <;> simp only [merge] <;> ring
    rw [e,ih,show pre a (fun u => (-1)^(k+1) * f u) = fun u => (-1)^(k+1) * pre a f u from rfl,lin]
    have sq (j : ℕ) : ((-1:ℤ)^j)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
    have tail : (-1:ℤ)^a * (orient (k+a+1) l *
        ((-1)^(k+a+1) * ((-1)^(k+1) * d (pre a f) l))) =
        -(orient k (a::l) * ((-1)^k * d (pre a f) l)) := by
      rw [orient,pow_succ (n := k+a),pow_add,pow_succ]
      ring_nf
      simp only [pow_mul,sq,mul_one]
    rw [tail,mul_sub,mul_sub,sub_eq_add_neg]
    congr 1
    cases l with
    | nil => simp [merge]
    | cons c t =>
      have count := shuffle_coefficient ℤ a c m hm
      simp only [Int.cast_id] at count
      simp only [weighted,count,merge,orient,show k+(a+c+1)+1 = k+a+1+c+1 by omega]
      simp only [pow_add,pow_one]
      ring_nf
      simp only [show k*3 = k*2+k by omega,pow_add,pow_mul,sq,one_mul]


variable [Preadditive CatSp]

lemma additive (T : CatSp ≌ CatSp) : T.functor.Additive := by
  let : HasFiniteBiproducts CatSp :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryBiproducts CatSp := hasBinaryBiproducts_of_finite_biproducts _
  exact Functor.additive_of_preserves_binary_products _

def signed {D Z : CatSp} (g : Index n b i → (D ⟶ Z)) (w : Index n b i) :=
  orient 0 w.val • g w

lemma signed_colimit {D Z : CatSp} {g : Index n b i → (D ⟶ Z)}
    (h : IsColimit (Cofan.mk Z g)) :
    Nonempty (IsColimit (Cofan.mk Z (signed g))) := by
  refine ⟨Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc h
    (fun j => orient 0 j.val • t.inj j)) (fun t j => ?_) (fun t m hm => ?_)⟩
  · change signed g j ≫ _ = _
    have eq : g j ≫ Cofan.IsColimit.desc h (fun k => orient 0 k.val • t.inj k) = orient 0 j.val • t.inj j := Cofan.IsColimit.fac h _ j
    rw [signed,Preadditive.zsmul_comp,eq,smul_smul,orient_sq,one_smul]
  · apply Cofan.IsColimit.hom_ext h
    intro j
    have he : signed g j ≫ m = t.inj j := hm j
    rw [Cofan.IsColimit.fac,← he,signed,Preadditive.zsmul_comp,smul_smul,orient_sq,one_smul]
    rfl

def entry (m : ℕ) (x : Index n b (i+1)) (y : Index n b i) :=
  raw m (extend (fun t : Index n b (i+1) => if x = t then (1 : ℤ) else 0)) y.val

omit [Preadditive CatSp] in
lemma entry_eq (m : ℕ) (hm : 1 ≤ m) (x : Index n b (i+1)) (y : Index n b i) :
    orient 0 x.val * entry m x y = orient 0 y.val * coefficient x y := by
  let f := extend (fun t : Index n b (i+1) => if x = t then (1 : ℤ) else 0)
  have e : (fun t => orient 0 t * f t) = fun t => orient 0 x.val * f t := by
    funext t
    unfold f extend
    split
    · dsimp only
      split
      · rename_i h
        rw [h]
      · simp
    · simp
  have lin (z : ℤ) (g : Co ℤ) (v : List ℕ) :
      raw m (fun t => z * g t) v = z * raw m g v := by
    induction v generalizing g with
    | nil => simp [raw]
    | cons a v ih =>
      rw [raw.eq_def,raw.eq_def]
      dsimp only
      rw [show pre a (fun t => z * g t) = fun t => z * pre a g t from rfl,ih]
      cases v <;> simp only [weighted] <;> ring
  have h := raw_orient m hm 0 f y.val
  rw [e,lin,pow_zero,one_mul] at h
  exact h

lemma change_signs {E Z W : CatSp} (T : CatSp ≌ CatSp)
    (g : Index n b (i+1) → (T.functor.obj E ⟶ Z)) (f : Index n b i → (E ⟶ W))
    (δ : Z ⟶ T.functor.obj W) (x : Index n b (i+1)) (m : ℕ) (hm : 1 ≤ m)
    (h : g x ≫ δ = ∑ y, entry m x y • T.functor.map (f y)) :
    signed g x ≫ δ = ∑ y, coefficient x y • T.functor.map (signed f y) := by
  have := additive T
  rw [signed,Preadditive.zsmul_comp,h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [signed,Functor.map_zsmul,smul_smul,smul_smul,entry_eq m hm,mul_comm]

abbrev sus (X : Spaces.Objects.{0}) := diskSphere X 1

omit [Preadditive CatSp] in
lemma free_naturality {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val)
    (s : F X 1 ≅ convenientSuspension (F X 0))
    (t : F Y 1 ≅ convenientSuspension (F Y 0))
    (hs : ∀ x, s.hom.hom.level 0 x = x) (ht : ∀ x, t.hom.hom.level 0 x = x) :
    freeMap (X := sus X) (Y := sus Y) (suspMap f) ≫ t.hom =
      s.hom ≫ suspensionFunctor.map (freeMap (X := X) (Y := Y) f) := by
  apply ObjectProperty.hom_ext convenientStages
  apply Triangles.free_ext (X := suspension X.val)
  intro x
  change t.hom.hom.level 0 (suspMap f x) = suspMap f (s.hom.hom.level 0 x)
  rw [ht,hs]

abbrev liftMap {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) :=
  L.map (freeMap (X := X) (Y := Y) f)

abbrev upMap {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) :=
  liftMap (X := sus X) (Y := sus Y) (suspMap f)

variable {T : CatSp ≌ CatSp} (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor)

abbrev comparison {X : Spaces.Objects.{0}}
    (s : F X 1 ≅ convenientSuspension (F X 0)) :=
  L.map s.hom ≫ α.hom.app (F X 0)

omit [Preadditive CatSp] in
lemma comparison_nat {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val)
    (s : F X 1 ≅ convenientSuspension (F X 0))
    (t : F Y 1 ≅ convenientSuspension (F Y 0))
    (hs : ∀ x, s.hom.hom.level 0 x = x) (ht : ∀ x, t.hom.hom.level 0 x = x) :
    upMap (X := X) (Y := Y) f ≫ comparison α (X := Y) t =
      comparison α (X := X) s ≫ T.functor.map (liftMap (X := X) (Y := Y) f) := by
  unfold upMap liftMap comparison
  rw [← Category.assoc,← Functor.map_comp,free_naturality (X := X) (Y := Y) f s t hs ht,
    Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (L.map s.hom ≫ ·) (α.hom.naturality _)

abbrev coneObj (hc : IsCGWH (mappingCone (step n r b i))) : Spaces.Objects.{0} :=
  ⟨_,hc⟩

def DiskFormula (m n r : ℕ) (b : Bool) (i : ℕ)
    (c : ∀ j, IsCGWH (Stage n r b j)) : Prop :=
  ∀ (hs : IsCGWH (Spaces.sphere (n*r)))
    (l : (Fin n → Spaces.sphere r) → Spaces.sphere (n*r)),
    IsQuotientMap l →
    (∀ x, l x = (Spaces.sphere (n*r)).point ↔ ∃ k, x k = (Spaces.sphere r).point) →
    (∀ x y, l x = l y → x = y ∨ l x = (Spaces.sphere (n*r)).point) →
    let X : Spaces.Objects := ⟨_,hs⟩
    ∀ (hc : IsCGWH (mappingCone (step n r b i)))
      (hk : IsCGWH (mappingCone (step n r b (i+1))))
      (p : BasedMap (mappingCone (step n r b (i+1))) (suspension (Stage n r b (i+1)))),
      CofiberSpec.Boundary (step n r b (i+1)) p →
      ∀ (d : Index n b i → BasedMap (diskSphere X i).val (mappingCone (step n r b i))),
      (∀ y, DiskMap (X := X) l y (d y)) →
      ∀ (x : Index n b (i+1)) (a : BasedMap (diskSphere X (i+1)).val
        (mappingCone (step n r b (i+1)))), DiskMap (X := X) l x a →
      liftMap (X := diskSphere X (i+1)) (Y := coneObj hk) a ≫
        liftMap (X := coneObj hk) (Y := sus (objAt c (i+1))) p ≫
        upMap (X := objAt c (i+1)) (Y := coneObj hc) (coneInclusion (step n r b i)) =
        ∑ y, entry m x y • upMap (X := diskSphere X i) (Y := coneObj hc) (d y)

lemma from_disks (m : ℕ) (c : ∀ j, IsCGWH (Stage n r b j))
    {S : CatSp} {g : ∀ j, Index n b j → (iter T S j ⟶ B c j)}
    (hg : NormalFrames c T α S g) (h : DiskFormula m n r b i c) (x : Index n b (i+1)) :
    g (i+1) x ≫ delta c T α i = ∑ y, entry m x y • T.functor.map (g i y) := by
  obtain ⟨hs,l,hq,hb,hl,e,he,hD⟩ := hg
  let X : Spaces.Objects := ⟨_,hs⟩
  obtain ⟨hc,_,_,_,v,_,inc,_,hv⟩ := hD i
  obtain ⟨hk,p,hp,s,w,hs',_,bd,hw⟩ := hD (i+1)
  obtain ⟨a,ha,ea⟩ := hw x
  choose d hd using hv
  obtain ⟨t,ht,et⟩ := he i
  obtain ⟨_,_,_,z,_,hz,_⟩ := Triangles.freeCofiber (X := coneObj hc)
    (Y := coneObj hc) (BasedMap.id _)
  have H := h hs l hq hb hl hc hk p hp d (fun y => (hd y).1) x a ha
  let U := comparison α (X := coneObj hc) z ≫ T.functor.map (L.map v.hom)
  have eq := congrArg (fun f => f ≫ U) H
  rw [Preadditive.sum_comp] at eq
  apply (cancel_epi (e (i+1)).hom).mp
  rw [Preadditive.comp_sum]
  refine Eq.trans ?_ (eq.trans ?_)
  · have nat := comparison_nat α (X := objAt c (i+1)) (Y := coneObj hc)
      (coneInclusion (step n r b i)) s z hs' hz
    unfold U
    rw [← Category.assoc,ea,Functor.map_comp,delta]
    rw [Category.assoc (liftMap _),Category.assoc (liftMap _),Category.assoc (liftMap _),
      ← Category.assoc (upMap _) (comparison α z),nat,Category.assoc (comparison α s)]
    unfold comparison liftMap
    rw [← Functor.map_comp T.functor,← Functor.map_comp L _ v.hom,inc]
    simp only [Category.assoc]
    rw [← Category.assoc (L.map w.hom),← Functor.map_comp,bd.symm,Functor.map_comp,Category.assoc]
    rfl
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul]
    congr 1
    have nat := comparison_nat α (X := diskSphere X i) (Y := coneObj hc) (d y) t z ht hz
    unfold U
    rw [← Category.assoc,nat,Category.assoc,et]
    simp only [Category.assoc]
    rw [← Functor.map_comp T.functor (e i).hom,(hd y).2,Functor.map_comp L]
    rw [Functor.map_comp T.functor]
    rfl

lemma of_positive (m : ℕ) (hm : 1 ≤ m) (hn : (if b then 0 else 1) < n)
    (hp : IsCGWH (power n (2*m-1))) (c : ∀ j, IsCGWH (Stage n (2*m-1) b j))
    (h : ∀ i, Nonempty (Index n b i) → Nonempty (Index n b (i+1)) →
      DiskFormula m n (2*m-1) b i c) :
    ∃ (S : CatSp) (g : ∀ j, Index n b j → (iter T S j ⟶ B c j)),
      (∀ j, Nonempty (IsColimit (Cofan.mk (B c j) (g j)))) ∧
      ∀ j (x : Index n b (j+1)), g (j+1) x ≫ delta c T α j =
        ∑ y : Index n b j, coefficient x y • T.functor.map (g j y) := by
  obtain ⟨S,g,hg,hc⟩ := frames m hm n b hn hp c T α
  refine ⟨S,fun j => signed (g j),fun j => signed_colimit (hc j).some,fun i x => ?_⟩
  cases isEmpty_or_nonempty (Index n b i) with
  | inr hi =>
    exact change_signs T (g (i+1)) (g i) _ x m hm
      (from_disks α m c hg (h i hi ⟨x⟩) x)
  | inl hi =>
    let _ := empty_step_iso (i := i) (by omega) c
    have hz : IsZero (B c i) := iso_cone_zero (u c i)
    exact (T.functor.map_isZero hz).eq_of_tgt _ _

omit [Preadditive CatSp] in
lemma bounds (w : Index n b i) (hn : 0 < n) : i < n ∧ (b = true → 0 < i) := by
  have e := w.property.2.1
  have h := w.property.1
  have t := w.property.2.2
  cases hw : w.val with
  | nil => rw [hw,wt] at h; omega
  | cons a l =>
    rw [hw,wt] at h
    rw [hw,List.length_cons] at e
    refine ⟨by omega,fun hb => ?_⟩
    have ha : a ≠ 0 := by intro ha; exact t hb l (by rw [hw,ha])
    have := length_le l
    omega

theorem small_relative (m : ℕ) (hm : 1 ≤ m) (hn : 0 < n) (hn' : n ≤ 2)
    (hp : IsCGWH (power n (2*m-1))) (c : ∀ j, IsCGWH (Stage n (2*m-1) true j)) :
    ∃ (S : CatSp) (g : ∀ j, Index n true j → (iter T S j ⟶ B c j)),
      (∀ j, Nonempty (IsColimit (Cofan.mk (B c j) (g j)))) ∧
      ∀ j (x : Index n true (j+1)), g (j+1) x ≫ delta c T α j =
        ∑ y : Index n true j, coefficient x y • T.functor.map (g j y) := by
  apply of_positive α m hm (by simpa) hp c
  rintro i ⟨y⟩ ⟨x⟩
  have := (bounds y hn).2 rfl
  have := (bounds x hn).1
  omega

omit [Preadditive CatSp] in
/-- On the part of the attaching collar lying in the new stratum of the
preceding stage, precisely one original column has split in two. -/
lemma one_split {x : Index n b (i+1)} (A : Layout x) (t : Fin (i+1) → I)
    (ht : 1/2 ≤ radius t) (h : ¬ allowed b i (A.sitesAt t)) :
    ∃ j : Fin n, let z := A.sitesAt t
      (z.val j).1 ≠ A.base z.val (A.col j) ∧
      ∀ k : Fin n, (z.val k).1 = A.base z.val (A.col k) ∨
        A.col k = A.col j ∧ (z.val k).1 = (z.val j).1 := by
  let z := A.sitesAt t
  have tube : A.Tube z.val := A.sites_tube t
  have same {j k} (e : (z.val j).1 = (z.val k).1) : A.col j = A.col k := by
    rcases lt_trichotomy (A.col j) (A.col k) with l|l|l
    · linarith [A.sep tube l,tube.1]
    · exact l
    · linarith [A.sep tube l,tube.1]
  let s := Finset.univ.image (A.base z.val)
  have sub : s ⊆ coords z := A.tube_coords tube
  have card : s.card = x.val.length := by
    unfold s
    rw [Finset.card_image_of_injective _ (A.base_mono tube.1).injective,
      Finset.card_univ,Fintype.card_fin]
  have new : n < (coords z).card + (i+1) := by
    rcases A.outside t (by linarith) with l|l
    · exact l
    · exact (h (.inr l)).elim
  have old : ¬ n < (coords z).card + i := fun e => h (.inl e)
  have diff : (coords z \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub]
    have := x.property.2.1
    omega
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp diff
  have mem : u ∈ coords z \ s := by simp [hu]
  obtain ⟨hu',hs⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu'
  refine ⟨j,fun e => hs (Finset.mem_image.mpr ⟨A.col j,Finset.mem_univ _,e.symm⟩),fun k => ?_⟩
  by_cases hk : (z.val k).1 ∈ s
  · obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hk
    have eq := same (j := A.first c) (k := k) hc
    rw [A.col_first] at eq
    exact .inl (eq ▸ hc.symm)
  · have mk : (z.val k).1 ∈ coords z \ s := Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,hk⟩
    rw [hu,Finset.mem_singleton] at mk
    exact .inr ⟨same mk,mk⟩

def attaching {X : Spaces.Objects.{0}}
    (p : BasedMap (mappingCone (step n r b (i+1))) (suspension (Stage n r b (i+1))))
    (a : BasedMap (diskSphere X (i+1)).val (mappingCone (step n r b (i+1)))) :=
  (suspMap (coneInclusion (step n r b i))).comp (p.comp a)

omit [Preadditive CatSp] in
lemma attaching_eval {X : Spaces.Objects.{0}} {l : (Fin n → Spaces.sphere r) → X.val}
    {p : BasedMap (mappingCone (step n r b (i+1))) (suspension (Stage n r b (i+1)))}
    (hp : CofiberSpec.Boundary (step n r b (i+1)) p)
    {a : BasedMap (diskSphere X (i+1)).val (mappingCone (step n r b (i+1)))}
    {x : Index n b (i+1)} (ha : DiskMap (X := X) l x a) :
    ∃ A : Layout x, ∀ (t : Fin (i+1) → I) (u : Fin n → Spaces.sphere r),
      let v := attaching (X := X) p a (evaluate X (i+1) t (l u))
      (radius t ≤ 1/2 → v = (suspension (mappingCone (step n r b i))).point) ∧
      ∀ h : 1/2 ≤ radius t,
        v = suspMk _ (height t h) (coneInclusion (step n r b i)
          (q ⟨.inl (A.sitesAt t,u),A.outside t (by linarith)⟩)) := by
  obtain ⟨A,hA⟩ := ha
  refine ⟨A,fun t u => ?_⟩
  obtain ⟨z,hz,hd⟩ := hA t
  have e := A.sites_unique hz
  subst z
  let f := suspMap (coneInclusion (step n r b i))
  change (radius t ≤ 1/2 → f (p (a _)) = _) ∧ (∀ h, f (p (a _)) = _)
  constructor
  · intro h
    obtain ⟨_,eq⟩ := (hd u).1 h
    rw [eq,hp.1,f.point_eq]
  · intro h
    obtain ⟨_,s,es,eq⟩ := (hd u).2 h
    have he : s = height t h := Subtype.ext es
    rw [eq,hp.2,he]
    rfl

omit [Preadditive CatSp] in
lemma attaching_lift {X : Spaces.Objects.{0}} (c : ∀ j, IsCGWH (Stage n r b j))
    (hc : IsCGWH (mappingCone (step n r b i)))
    (hk : IsCGWH (mappingCone (step n r b (i+1))))
    (p : BasedMap (mappingCone (step n r b (i+1))) (suspension (Stage n r b (i+1))))
    (a : BasedMap (diskSphere X (i+1)).val (mappingCone (step n r b (i+1)))) :
    liftMap (X := diskSphere X (i+1)) (Y := coneObj hk) a ≫
      liftMap (X := coneObj hk) (Y := sus (objAt c (i+1))) p ≫
      upMap (X := objAt c (i+1)) (Y := coneObj hc) (coneInclusion (step n r b i)) =
    liftMap (X := diskSphere X (i+1)) (Y := sus (coneObj hc)) (attaching (X := X) p a) := by
  unfold upMap liftMap
  rw [← Functor.map_comp,← Functor.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext convenientStages
  apply Triangles.free_ext (X := (diskSphere X (i+1)).val)
  intro z
  rfl


open JointGeometry.StableExact.Biproducts
open private wedgeSpaceDesc from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

section
variable {J : Type} {D Y Z : Spaces.Objects.{0}}

omit [Preadditive CatSp] in
lemma lift_comp (f : BasedMap D.val Y.val) (g : BasedMap Y.val Z.val) :
    liftMap (X := D) (Y := Y) f ≫ liftMap (X := Y) (Y := Z) g =
    liftMap (X := D) (Y := Z) (g.comp f) := by
  unfold liftMap
  rw [← Functor.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext convenientStages
  exact Triangles.free_ext (X := D.val) (fun _ => rfl)

lemma lift_zero (f : BasedMap D.val Y.val) (h : ∀ z, f z = Y.val.point) :
    liftMap (X := D) (Y := Y) f = 0 := by
  have e : freeMap (X := D) (Y := Y) f =
      constantConvenientMap (suspensionSpectrumOf D) (suspensionSpectrumOf Y) := by
    apply ObjectProperty.hom_ext convenientStages
    exact Triangles.free_ext (X := D.val) h
  unfold liftMap
  rw [e,localizationMap_constant]

omit [Preadditive CatSp] in
lemma lift_id (f : BasedMap D.val D.val) (h : ∀ z, f z = z) :
    liftMap (X := D) (Y := D) f = 𝟙 _ := by
  unfold liftMap
  rw [← L.map_id]
  apply congrArg L.map
  apply ObjectProperty.hom_ext convenientStages
  exact Triangles.free_ext (X := D.val) h

def retractWedge (D : Spaces.Objects.{0}) (j : J) : BasedMap (spaceWedge D J).val D.val :=
  wedgeSpaceDesc (X := fun _ : J => D.val)
    (fun k => if k = j then BasedMap.id _ else BasedMap.const _ _)

omit [Preadditive CatSp] in
lemma retractWedge_apply (j k : J) (z : D.val) :
    retractWedge D j (wedgeInclusion (fun _ => D.val) k z) =
      if k = j then z else D.val.point := by
  change (if k = j then BasedMap.id D.val else BasedMap.const D.val D.val) z = _
  split <;> rfl

lemma retractWedge_lift (D : Spaces.Objects.{0}) (j k : J) :
    L.map (inc D k) ≫ liftMap (X := spaceWedge D J) (Y := D) (retractWedge D j) =
      if k = j then 𝟙 _ else 0 := by
  unfold inc
  rw [lift_comp (D := D) (Y := spaceWedge D J) (Z := D)]
  split
  · rename_i h
    apply lift_id (D := D)
    intro z
    exact (retractWedge_apply (D := D) j k z).trans (ite_eq_left h)
  · rename_i h
    apply lift_zero (D := D) (Y := D)
    intro z
    exact (retractWedge_apply (D := D) j k z).trans (ite_eq_right h)

lemma resolve [Fintype J] {U V : CatSp} (g : J → (U ⟶ V)) (p : J → (V ⟶ U))
    (h : IsColimit (Cofan.mk V g)) (e : ∀ k j, g k ≫ p j = if k = j then 𝟙 _ else 0) :
    ∑ j, p j ≫ g j = 𝟙 V := by
  apply Cofan.IsColimit.hom_ext h
  intro k
  change g k ≫ _ = g k ≫ _
  rw [Preadditive.comp_sum,Category.comp_id,Finset.sum_eq_single k]
  · rw [← Category.assoc,e,ite_eq_left rfl,Category.id_comp]
  · intro j _ hj
    rw [← Category.assoc,e,ite_eq_right hj.symm,zero_comp]
  · simp

lemma resolve_up [Fintype J] (d : J → BasedMap D.val Y.val)
    (p : J → BasedMap Y.val D.val)
    (h : ∑ j, liftMap (X := Y) (Y := D) (p j) ≫ liftMap (X := D) (Y := Y) (d j) = 𝟙 _) :
    ∑ j, upMap (X := Y) (Y := D) (p j) ≫ upMap (X := D) (Y := Y) (d j) = 𝟙 _ := by
  obtain ⟨T,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
  have := additive T
  obtain ⟨_,_,_,s,_,hs,_⟩ := Triangles.freeCofiber (X := D) (Y := D) (BasedMap.id _)
  obtain ⟨_,_,_,t,_,ht,_⟩ := Triangles.freeCofiber (X := Y) (Y := Y) (BasedMap.id _)
  apply (cancel_mono (comparison α (X := Y) t)).mp
  rw [Preadditive.sum_comp,Category.id_comp]
  have e := congrArg (fun k => comparison α (X := Y) t ≫ T.functor.map k) h
  simp only [Functor.map_sum,Functor.map_comp,Preadditive.comp_sum] at e
  erw [T.functor.map_id,Category.comp_id] at e
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) e
  rw [Category.assoc,comparison_nat α (X := D) (Y := Y) (d j) s t hs ht,
    ← Category.assoc,comparison_nat α (X := Y) (Y := D) (p j) t s ht hs,Category.assoc]

end

section
open Tubes
variable {X : Spaces.Objects.{0}} {A : ∀ w : Index n b i, Layout w}
    {l : Labels n r X} {g : BasedMap (Cone n r b i) (W n i b X)}

def project (g : BasedMap (Cone n r b i) (W n i b X)) (w : Index n b i) :=
  (retractWedge (diskSphere X i) w).comp g

omit [Preadditive CatSp] in
lemma project_inside (hg : l.Inverse A g) (y w : Index n b i)
    (z : Sites n) (u : Lab n r) (hz : allowed b (i+1) z)
    (s : Perm n) (ht : (A w).Tube (z.val ∘ s)) :
    project (X := X) g y (coneInclusion (step n r b i) (Tubes.mk z u hz)) =
      if w = y then evaluate X i ((A w).localCoord (z.val ∘ s)) (l.l (u ∘ s))
      else (diskSphere X i).val.point := by
  let v : Up (A w) := ⟨permute z s,ht,(perm_allowed z s).mpr hz⟩
  rw [← mk_perm z u s hz]
  change retractWedge (diskSphere X i) y (g (incl v (u ∘ s))) = _
  rw [hg.inside]
  exact retractWedge_apply (D := diskSphere X i) y w _

omit [Preadditive CatSp] in
lemma project_away (hg : l.Inverse A g) (y : Index n b i)
    (z : Sites n) (u : Lab n r) (hz : allowed b (i+1) z) (h : Away A z) :
    project (X := X) g y (coneInclusion (step n r b i) (Tubes.mk z u hz)) =
      (diskSphere X i).val.point := by
  change retractWedge (diskSphere X i) y (g _) = _
  rw [hg.far z u hz h]
  exact (retractWedge _ _).point_eq

lemma project_resolve (hn : 0 < n) (hc : IsCGWH (Cone n r b i))
    (hx : JointGeometry.CWReplacement.Specs.HasCWStructure (F X i).obj)
    (d : Index n b i → BasedMap (diskSphere X i).val (Cone n r b i))
    (hf : ∀ w t u, d w (evaluate X i t (l.l u)) = (A w).rawDisk (t,u))
    (hg : l.Inverse A g) :
    ∑ w, upMap (X := coneObj hc) (Y := diskSphere X i) (project (X := X) g w) ≫
      upMap (X := diskSphere X i) (Y := coneObj hc) (d w) = 𝟙 _ := by
  apply resolve_up (D := diskSphere X i) (Y := coneObj hc)
  let f : BasedMap (W n i b X) (Cone n r b i) :=
    wedgeSpaceDesc (X := fun _ : Index n b i => (diskSphere X i).val) d
  have hr : Realizes l A f := hf
  let D := diskSphere X i
  let V := spaceWedge D (Index n b i)
  have h := homotopy_inverse (X := coneObj hc) (Y := V) g f (right_homotopy hn hr hg)
  obtain ⟨hw⟩ := stable_free_wedge D (Index n b i) hx
  have e := resolve (fun w : Index n b i => L.map (inc D w))
    (fun w => liftMap (X := V) (Y := D) (retractWedge D w)) hw
    (fun k j => retractWedge_lift D j k)
  let G := liftMap (X := coneObj hc) (Y := V) g
  let H := liftMap (X := V) (Y := coneObj hc) f
  have eq : G ≫ (∑ w : Index n b i, liftMap (X := V) (Y := D) (retractWedge D w) ≫
      L.map (inc D w)) ≫ H = 𝟙 _ := by rw [e,Category.id_comp]; exact h
  rw [Preadditive.sum_comp,Preadditive.comp_sum] at eq
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) eq
  have h1 := lift_comp (D := coneObj hc) (Y := V) (Z := D) g (retractWedge D j)
  have h2 := lift_comp (D := D) (Y := V) (Z := coneObj hc)
    (wedgeInclusion (fun _ : Index n b i => D.val) j) f
  change G ≫ _ = liftMap (X := coneObj hc) (Y := D) (project (X := X) g j) at h1
  change L.map (inc D j) ≫ H = liftMap (X := D) (Y := coneObj hc) (d j) at h2
  rw [Category.assoc _ (L.map (inc D j)),h2,← Category.assoc G,h1]

end

section
open Tubes
variable {X : Spaces.Objects.{0}} {A : ∀ w : Index n b i, Layout w}
    {l : Labels n r X} {g : BasedMap (Cone n r b i) (W n i b X)}
    {x : Index n b (i+1)} {y : Index n b i}

/-- The chart formula on a single projected component. The permutation
orders the sites by the *lower* layout and acts on labels by precomposition. -/
def Chart (l : Labels n r X) (a : Layout x) (c : Layout y)
    (f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val) : Prop :=
  ∀ (t : Cube (i+1)) (u : Lab n r),
    let v := f (evaluate X (i+1) t (l.l u))
    let z := (a.sitesAt t).val
    (radius t ≤ 1/2 → v = (diskSphere X (i+1)).val.point) ∧
    ∀ h : 1/2 ≤ radius t,
      (∀ s : Perm n, c.Tube (z ∘ s) →
        v = suspMk _ (height t h) (evaluate X i (c.localCoord (z ∘ s)) (l.l (u ∘ s)))) ∧
      ((∀ s : Perm n, ¬ c.Tube (z ∘ s)) → v = (diskSphere X (i+1)).val.point)

omit [Preadditive CatSp] in
lemma project_missing (hg : l.Inverse A g) (y : Index n b i)
    (z : Sites n) (u : Lab n r) (hz : allowed b (i+1) z)
    (h : ∀ s : Perm n, ¬ (A y).Tube (z.val ∘ s)) :
    project (X := X) g y (coneInclusion (step n r b i) (Tubes.mk z u hz)) =
      (diskSphere X i).val.point := by
  rcases cases_site A z with he|⟨w,s,ht⟩
  · exact project_away hg y z u hz he
  · have ne : w ≠ y := by rintro rfl; exact h s ht
    exact (project_inside hg y w z u hz s ht).trans (ite_eq_right ne)

omit [Preadditive CatSp] in
lemma chart_of_projection (hg : l.Inverse A g)
    {p : BasedMap (Cone n r b (i+1)) (suspension (Stage n r b (i+1)))}
    (hp : CofiberSpec.Boundary (step n r b (i+1)) p)
    {a : BasedMap (diskSphere X (i+1)).val (Cone n r b (i+1))}
    (ha : DiskMap (X := X) l.l x a) (y : Index n b i) :
    ∃ U : Layout x, Chart l U (A y) ((suspMap (project (X := X) g y)).comp
      (attaching (X := X) p a)) := by
  obtain ⟨U,hU⟩ := attaching_eval hp ha
  refine ⟨U,fun t u => ?_⟩
  let P := project (X := X) g y
  let v := attaching (X := X) p a (evaluate X (i+1) t (l.l u))
  have e : ((suspMap P).comp (attaching (X := X) p a)) (evaluate X (i+1) t (l.l u)) =
      suspMap P v := rfl
  dsimp only
  erw [e]
  constructor
  · intro h
    have hv : v = (suspension (Cone n r b i)).point := (hU t u).1 h
    rw [hv]
    exact (suspMap P).point_eq
  intro h
  let z := U.sitesAt t
  have hz : allowed b (i+1) z := U.outside t (by linarith)
  have hv : v = suspMk _ (height t h) (coneInclusion (step n r b i) (Tubes.mk z u hz)) :=
    (hU t u).2 h
  rw [hv]
  constructor
  · intro s ht
    exact congrArg (suspMk _ (height t h))
      ((project_inside hg y y z u hz s ht).trans (ite_eq_left rfl))
  · intro hn
    exact (congrArg (suspMk _ (height t h)) (project_missing hg y z u hz hn)).trans
      (suspMk_eq_point (.inr (.inr rfl)))

/-- Local degree problem, with the actual normal chart and label action. -/
def ChartDegree (m n r : ℕ) (b : Bool) (i : ℕ) : Prop :=
  ∀ (hs : IsCGWH (Spaces.sphere (n*r))),
    let X : Spaces.Objects := ⟨_,hs⟩
    ∀ l : Labels n r X, (∀ u v, l.l u = l.l v → u = v ∨ l.l u = X.val.point) →
    ∀ (x : Index n b (i+1)) (y : Index n b i) (a : Layout x) (c : Layout y)
      (f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val),
      Chart l a c f → liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) f =
        Incidence.entry m x y • 𝟙 (L.obj (F X (i+1)))
end

lemma disk_of_chart {m : ℕ} (hn : 0 < n) (hr : 0 < r) (c : ∀ j, IsCGWH (Stage n r b j))
    (h : ChartDegree m n r b i) : DiskFormula m n r b i c := by
  intro hs l hq hb hl X hc hk p hp d hd x a ha
  let lab : Tubes.Labels n r X := ⟨l,hq,hb⟩
  choose A hA using hd
  obtain ⟨g,hg⟩ := lab.inverse hn A
  have hf : ∀ w t u, d w (evaluate X i t (lab.l u)) = (A w).rawDisk (t,u) := by
    intro w t u
    obtain ⟨z,hz,hv⟩ := hA w t
    have ez := (A w).sites_unique hz
    subst z
    unfold Layout.rawDisk
    split
    · rename_i h
      exact ((hv u).1 h).choose_spec
    · rename_i h
      obtain ⟨_,s,es,eq⟩ := (hv u).2 (le_of_not_ge h)
      have eh : s = height t (le_of_not_ge h) := Subtype.ext es
      subst s
      exact eq
  have res := project_resolve hn hc (disk_cw _ (Nat.mul_pos hn hr) hs i) d hf hg
  rw [attaching_lift (X := X) c hc hk p a]
  let H := liftMap (X := diskSphere X (i+1)) (Y := sus (coneObj hc)) (attaching (X := X) p a)
  have eq := congrArg (fun k => H ≫ k) res
  simp only [Preadditive.comp_sum,Category.comp_id] at eq
  refine eq.symm.trans (Finset.sum_congr rfl (fun y _ => ?_))
  obtain ⟨U,hu⟩ := chart_of_projection (l := lab) hg hp (x := x) ha y
  have deg := h hs lab hl x y U (A y) _ hu
  rw [← Category.assoc]
  have factor := lift_comp (D := diskSphere X (i+1)) (Y := sus (coneObj hc))
    (Z := diskSphere X (i+1)) (attaching (X := X) p a) (suspMap (project (X := X) g y))
  erw [factor,deg,Preadditive.zsmul_comp,Category.id_comp]

omit [Preadditive CatSp] in
theorem of_chart (h : ∀ [Preadditive CatSp] (m : ℕ), 1 ≤ m →
    ∀ (n : ℕ) (b : Bool), (if b then 0 else 1) < n → ∀ i,
      Nonempty (Index n b i) → Nonempty (Index n b (i+1)) →
      ChartDegree m n (2*m-1) b i) : incidenceStatement := by
  intro _ m hm r n b hn hp c T α
  exact of_positive α m hm hn hp c (fun i hi hj =>
    disk_of_chart (by omega) (by unfold r; omega) c (h m hm n b hn i hi hj))

section
open Tubes Filter
variable {J : Type} {X : Spaces.Objects.{0}}

def separate (Y : BasedSpace.{0}) (U : J → Set (Cube i)) (t : Cube i) (z : Y) :
    wedgeSpace (fun _ : J => Y) :=
  if h : ∃ j, t ∈ U j then wedgeInclusion (fun _ : J => Y) h.choose z
  else (wedgeSpace (fun _ : J => Y)).point

omit [Preadditive CatSp] in
lemma separate_pt (Y : BasedSpace.{0}) (U : J → Set (Cube i)) (t : Cube i) :
    separate Y U t Y.point = (wedgeSpace (fun _ : J => Y)).point := by
  unfold separate
  split
  · exact (wedgeInclusion _ _).point_eq
  · rfl

omit [Preadditive CatSp] in
lemma separate_mem (Y : BasedSpace.{0}) {U : J → Set (Cube i)}
    (dis : ∀ t j k, t ∈ U j → t ∈ U k → j = k)
    {j : J} {t : Cube i} (h : t ∈ U j) (z : Y) :
    separate Y U t z = wedgeInclusion (fun _ : J => Y) j z := by
  have e : ∃ k, t ∈ U k := ⟨_,h⟩
  rw [separate,dite_eq_left e,dis t _ _ e.choose_spec h]

omit [Preadditive CatSp] in
lemma separate_cont [Finite J] (Y : BasedSpace.{0}) {U : J → Set (Cube i)}
    (op : ∀ j, IsOpen (U j)) (dis : ∀ t j k, t ∈ U j → t ∈ U k → j = k)
    (f : Cube i × X.val → Y) (hf : Continuous f)
    (hz : ∀ p, (∀ j, p.1 ∉ U j) → f p = Y.point) :
    Continuous (fun p : Cube i × X.val => separate Y U p.1 (f p)) := by
  let w := wedgeInclusion (fun _ : J => Y)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : ∃ j, p.1 ∈ U j
  · obtain ⟨j,hj⟩ := h
    have c : Continuous (fun q => w j (f q)) := (w j).hom.continuous.comp hf
    apply c.continuousAt.congr_of_eventuallyEq
    filter_upwards [(op j).preimage continuous_fst |>.mem_nhds hj] with q hq
    exact separate_mem Y dis (j := j) hq _
  push Not at h
  rw [ContinuousAt]
  rw [hz p h,separate_pt]
  apply tendsto_def.mpr
  intro S hS
  have hs : ∀ᶠ q in 𝓝 p, ∀ j, w j (f q) ∈ S := by
    apply eventually_all.mpr
    intro j
    have c : Continuous (fun q => w j (f q)) := (w j).hom.continuous.comp hf
    exact c.continuousAt.preimage_mem_nhds (by simpa only [hz p h,(w j).point_eq] using hS)
  filter_upwards [hs] with q hq
  change separate Y U q.1 (f q) ∈ S
  unfold separate
  split
  · exact hq _
  · exact mem_of_mem_nhds hS

omit [Preadditive CatSp] in
lemma lift_congr {D Y : Spaces.Objects.{0}} {f g : BasedMap D.val Y.val}
    (h : ∀ z, f z = g z) : liftMap (X := D) (Y := Y) f = liftMap (X := D) (Y := Y) g := by
  apply congrArg L.map
  apply ObjectProperty.hom_ext convenientStages
  exact Triangles.free_ext (X := D.val) h

/-- A finite family of disjoint open sets covering the nonconstant part of
a map out of a disk gives an additive splitting after stabilization. -/
lemma split_open [Fintype J] (U : J → Set (Cube i))
    (op : ∀ j, IsOpen (U j)) (dis : ∀ t j k, t ∈ U j → t ∈ U k → j = k)
    {Y : Spaces.Objects.{0}} (hy : JointGeometry.CWReplacement.Specs.HasCWStructure
      (suspensionSpectrumOf Y).obj)
    (f : BasedMap (diskSphere X i).val Y.val)
    (hz : ∀ t, (∀ j, t ∉ U j) → ∀ x, f (evaluate X i t x) = Y.val.point) :
    ∃ g : J → BasedMap (diskSphere X i).val Y.val,
      (∀ j t x, g j (evaluate X i t x) =
        if t ∈ U j then f (evaluate X i t x) else Y.val.point) ∧
      liftMap (X := diskSphere X i) (Y := Y) f =
        ∑ j, liftMap (X := diskSphere X i) (Y := Y) (g j) := by
  let W := spaceWedge Y J
  let H := fun (_ : Unit) (t : Cube i) (x : X.val) =>
    separate Y.val U t (f (evaluate X i t x))
  have hH := separate_cont (X := X) Y.val op dis
    (fun p => f (evaluate X i p.1 p.2)) (f.hom.continuous.comp (eval_cont X i))
    (fun p h => hz _ h _)
  obtain ⟨G,_,hG⟩ := disk_desc X W.val i H (hH.comp continuous_snd) (by
    intro _ t
    unfold H
    rw [eval_pt X i t _ (.inl rfl),f.point_eq,separate_pt]
    rfl) (by
    intro _ t k hk x
    have he : radius t = 1 := by
      refine le_antisymm (radius_le t) ?_
      have e := norm_le_pi_norm (fun j => 2 * (t j : ℝ) - 1) k
      rcases hk with h|h <;> simpa [radius,h,Real.norm_eq_abs,show (2:ℝ)-1=1 by norm_num] using e
    unfold H
    rw [eval_pt X i t _ (.inr he),f.point_eq,separate_pt]
    rfl)
  let fold : BasedMap W.val Y.val :=
    wedgeSpaceDesc (X := fun _ : J => Y.val) (fun _ => BasedMap.id _)
  refine ⟨fun j => (retractWedge Y j).comp (G ()),?_,?_⟩
  · intro j t x
    change retractWedge Y j (G () _) = _
    rw [hG]
    unfold H
    by_cases h : ∃ k, t ∈ U k
    · obtain ⟨k,hk⟩ := h
      rw [separate_mem _ dis hk,retractWedge_apply]
      simp only [show (k = j) ↔ t ∈ U j from ⟨fun e => e ▸ hk,dis t k j hk⟩]
    · push Not at h
      rw [hz t h,separate_pt,ite_eq_right (h j)]
      exact (retractWedge Y j).point_eq
  have hf : ∀ z, f z = fold (G () z) := by
    intro z
    obtain ⟨t,x,rfl⟩ := eval_surj X i z
    rw [hG]
    unfold H
    by_cases h : ∃ k, t ∈ U k
    · obtain ⟨k,hk⟩ := h
      rw [separate_mem _ dis hk]
      rfl
    · push Not at h
      rw [hz t h,separate_pt]
      exact fold.point_eq.symm
  obtain ⟨hw⟩ := stable_free_wedge Y J hy
  have res := resolve (fun j : J => L.map (inc Y j))
    (fun j => liftMap (X := W) (Y := Y) (retractWedge Y j)) hw
    (fun k j => retractWedge_lift Y j k)
  let R := liftMap (X := diskSphere X i) (Y := W) (G ())
  let K := liftMap (X := W) (Y := Y) fold
  have e := congrArg (fun k => R ≫ k ≫ K) res
  simp only [Preadditive.sum_comp,Preadditive.comp_sum] at e
  erw [Category.id_comp] at e
  refine (lift_congr (D := diskSphere X i) (Y := Y) (g := fold.comp (G ())) hf).trans ?_
  rw [← lift_comp (Y := W)]
  refine e.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have h : L.map (inc Y j) ≫ K = 𝟙 _ :=
    (lift_comp (D := Y) (Y := W) (Z := Y) (wedgeInclusion (fun _ : J => Y.val) j) fold).trans
      (lift_id (D := Y) _ (fun _ => rfl))
  rw [Category.assoc _ (L.map (inc Y j)),h,Category.comp_id]
  exact lift_comp (D := diskSphere X i) (Y := W) (Z := Y) _ _
end

section
open Tubes Layout
variable {X : Spaces.Objects.{0}} {x : Index n b (i+1)} {y : Index n b i}
    (a : Layout x) (c : Layout y)

def region (s : Perm n) : Set (Cube (i+1)) :=
  {t | 1/2 < radius t ∧ c.spanX ((a.sitesAt t).val ∘ s) < c.gap ((a.sitesAt t).val ∘ s)}

omit [Preadditive CatSp] in
lemma region_open (s : Perm n) : IsOpen (region a c s) := by
  have h : Continuous (fun t => (a.sitesAt t).val ∘ s) :=
    continuous_subtype_val.comp (perm_cont a.sites_continuous s)
  exact (isOpen_lt continuous_const radius_cont).inter
    (isOpen_lt (c.span_cont.comp h) (c.gap_cont.comp h))

omit [Preadditive CatSp] in
lemma region_tube {t : Cube (i+1)} {s : Perm n} (h : t ∈ region a c s) :
    c.Tube ((a.sitesAt t).val ∘ s) :=
  ⟨lt_of_le_of_lt (by unfold spanX; positivity) h.2,h.2.le⟩

omit [Preadditive CatSp] in
lemma region_disjoint (t : Cube (i+1)) (s u : Perm n)
    (h : t ∈ region a c s) (k : t ∈ region a c u) : s = u := by
  have e : ((a.sitesAt t).val ∘ s) ∘ (u.trans s.symm) = (a.sitesAt t).val ∘ u := by
    funext j
    simp
  have q := (c.overlap c (u.trans s.symm) (region_tube a c h)
    (by rw [e]; exact region_tube a c k)).2
  exact Equiv.ext fun j => by
    have hj : s.symm (u j) = j := DFunLike.congr_fun q j
    exact (s.symm_apply_eq.mp hj).symm

omit [Preadditive CatSp] in
lemma chart_vanish {l : Labels n r X}
    {f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val}
    (hf : Chart l a c f) (t : Cube (i+1)) (h : ∀ s, t ∉ region a c s) (v : X.val) :
    f (evaluate X (i+1) t v) = (diskSphere X (i+1)).val.point := by
  obtain ⟨u,rfl⟩ := l.quot.surjective v
  rcases le_or_gt (radius t) (1/2) with hr|hr
  · exact (hf t u).1 hr
  obtain ⟨ht,ho⟩ := (hf t u).2 hr.le
  by_cases e : ∃ s : Perm n, c.Tube ((a.sitesAt t).val ∘ s)
  · obtain ⟨s,hs⟩ := e
    have eq := hs.2.eq_or_lt.resolve_right (fun lt => h s ⟨hr,lt⟩)
    have one : radius (c.localCoord ((a.sitesAt t).val ∘ s)) = 1 := by
      rw [c.coord_rad hs,eq,div_self hs.1.ne']
    exact (ht s hs).trans (suspMk_eq_point (.inr (.inr
      (eval_pt _ _ _ _ (.inr one)))))
  · exact ho (not_exists.mp e)

/-- The lower columns refine the upper ones and are individually read in
increasing height order. The surjection loses one column. -/
def Compatible (s : Perm n) : Prop :=
  (∃ ρ : Fin y.val.length → Fin x.val.length, Monotone ρ ∧ Function.Surjective ρ ∧
    ∀ j, a.col (s j) = ρ (c.col j)) ∧
  ∀ j k, j < k → c.col j = c.col k → s j < s k

omit [Preadditive CatSp] in
lemma compatible_of_region {s : Perm n} {t : Cube (i+1)}
    (h : t ∈ region a c s) : Compatible a c s := by
  let z := (a.sitesAt t).val
  have ha := a.sites_tube t
  have hc := region_tube a c h
  have small : c.gap (z ∘ s) ≤ 1 := c.gap_le _ none
  have big : a.gap z = 1 := a.sites_gap t
  have mono (j k : Fin n) (e : c.col j ≤ c.col k) : a.col (s j) ≤ a.col (s k) := by
    by_contra! lt
    have dx : 3 * a.gap z ≤ (z (s j)).1 - (z (s k)).1 := a.sep ha lt
    rcases e.eq_or_lt with e|e
    · have bound : (z (s j)).1 - (z (s k)).1 ≤ c.gap (z ∘ s) := c.near hc e.symm
      linarith
    · have dy : 3 * c.gap (z ∘ s) ≤ (z (s k)).1 - (z (s j)).1 := c.sep hc e
      have pos : 0 < c.gap (z ∘ s) := hc.1
      linarith
  let ρ := fun k => a.col (s (c.first k))
  have eq (j) : a.col (s j) = ρ (c.col j) :=
    le_antisymm (mono j _ (by simp)) (mono _ j (by simp))
  refine ⟨⟨ρ,fun k l e => mono _ _ (by simpa),?_,eq⟩,?_⟩
  · intro k
    obtain ⟨j,hj⟩ := s.surjective (a.first k)
    exact ⟨c.col j,by rw [← eq,hj,a.col_first]⟩
  · intro j k lt e
    have dy := c.gap_y (z ∘ s) e lt
    have pos := lt_of_lt_of_le hc.1 dy
    have order := sub_pos.mp pos
    change ((a.sitesAt t).val (s j)).2 < ((a.sitesAt t).val (s k)).2 at order
    rw [(a.normal t).1,(a.normal t).1] at order
    exact_mod_cast order

def SectorMap (l : Labels n r X) (s : Perm n)
    (g : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val) : Prop :=
  ∀ (t : Cube (i+1)) (u : Lab n r),
    g (evaluate X (i+1) t (l.l u)) =
      if h : t ∈ region a c s then
        suspMk _ (height t h.1.le) (evaluate X i
          (c.localCoord ((a.sitesAt t).val ∘ s)) (l.l (u ∘ s)))
      else (diskSphere X (i+1)).val.point

lemma split_chart {l : Labels n r X}
    (hx : JointGeometry.CWReplacement.Specs.HasCWStructure (F X (i+1)).obj)
    {f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val}
    (hf : Chart l a c f) :
    ∃ g : Perm n → BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val,
      (∀ s, SectorMap a c l s (g s)) ∧
      liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) f =
        ∑ s : Perm n with Compatible a c s,
          liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) (g s) := by
  obtain ⟨g,hg,eq⟩ := split_open (X := X) (Y := diskSphere X (i+1)) (region a c)
    (region_open a c) (region_disjoint a c) hx f (chart_vanish a c hf)
  refine ⟨g,?_,eq.trans ?_⟩
  · intro s t u
    rw [hg]
    split
    · rename_i h
      exact ((hf t u).2 h.1.le).1 s (region_tube a c h)
    · rfl
  · symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s _ hs
    apply lift_zero (D := diskSphere X (i+1)) (Y := diskSphere X (i+1))
    intro z
    obtain ⟨t,u,rfl⟩ := eval_surj X (i+1) z
    rw [hg,ite_eq_right (fun h => hs (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,compatible_of_region a c h⟩))]

omit [Preadditive CatSp] in
lemma fold_position {p q : ℕ} (le : p = q+1) (ρ : Fin p → Fin q)
    (hm : Monotone ρ) (hs : Function.Surjective ρ) :
    ∃ k : Fin q, ∀ j, (ρ j).val = if j.val ≤ k.val then j.val else j.val - 1 := by
  subst p
  have nh : ¬ StrictMono ρ := by
    intro h
    have e := Fintype.card_le_of_injective _ h.injective
    simp at e
  rw [Fin.strictMono_iff_lt_succ] at nh
  push Not at nh
  obtain ⟨k,hk⟩ := nh
  have eq := le_antisymm (hm (show k.castSucc < k.succ from Fin.castSucc_lt_succ).le) hk
  let f := ρ ∘ k.succ.succAbove
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨u,rfl⟩ := hs j
    by_cases hu : u = k.succ
    · subst u
      exact ⟨k,by simpa [f,Fin.succAbove_of_castSucc_lt _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)] using eq⟩
    obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hu
    exact ⟨v,congrArg ρ hv⟩
  have inj : Function.Injective f := (Finite.injective_iff_surjective).mpr sur
  have ident : f = id :=
    (Monotone.strictMono_of_injective (hm.comp (Fin.strictMono_succAbove _).monotone) inj).eq_id
  refine ⟨k,fun j => ?_⟩
  by_cases hj : j = k.succ
  · subst j
    have ek : ρ k.castSucc = k := by
      simpa [f,Fin.succAbove_of_castSucc_lt _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)] using congrFun ident k
    rw [← eq,ek]
    simp
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hj
  rw [show ρ (k.succ.succAbove u) = u from congrFun ident u]
  by_cases hu : u.castSucc < k.succ
  · rw [Fin.succAbove_of_castSucc_lt _ _ hu]
    change u.val < k.val+1 at hu
    simp only [Fin.val_castSucc]
    split <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hu)]
    change ¬ u.val < k.val+1 at hu
    simp only [Fin.val_succ]
    split <;> omega

omit [Preadditive CatSp] in
lemma merge_position {s : Perm n} (h : Compatible a c s) :
    ∃ k : Fin x.val.length, ∀ j, (a.col (s j)).val =
      if (c.col j).val ≤ k.val then (c.col j).val else (c.col j).val - 1 := by
  obtain ⟨⟨ρ,hm,hs,e⟩,_⟩ := h
  have he : y.val.length = x.val.length + 1 := by
    have := y.property.2.1
    have := x.property.2.1
    omega
  obtain ⟨k,hk⟩ := fold_position he ρ hm hs
  exact ⟨k,fun j => by rw [e,hk]⟩

omit [Preadditive CatSp] in
lemma card_group (s : Perm n) (v : Fin x.val.length) :
    (Finset.univ.filter fun j => a.col (s j) = v).card = x.val.get v + 1 := by
  rw [← a.sizes]
  exact Finset.card_equiv s (by intro j; simp)

def Adjacent (v w : List ℕ) : Prop :=
  ∃ p l : List ℕ, ∃ d e : ℕ, v = p ++ (d+e+1)::l ∧ w = p ++ d::e::l

omit [Preadditive CatSp] in
lemma adjacent_position {s : Perm n} (h : Compatible a c s) :
    ∃ p l : List ℕ, ∃ d e : ℕ, x.val = p ++ (d+e+1)::l ∧ y.val = p ++ d::e::l ∧
      ∀ j, (a.col (s j)).val = if (c.col j).val ≤ p.length then (c.col j).val else (c.col j).val - 1 := by
  obtain ⟨k,hk⟩ := merge_position a c h
  have len : y.val.length = x.val.length + 1 := by
    have := x.property.2.1
    have := y.property.2.1
    omega
  have other (j : Fin x.val.length) (l : Fin y.val.length)
      (he : j.val < k.val ∧ l.val = j.val ∨ k.val < j.val ∧ l.val = j.val+1) :
      x.val.get j = y.val.get l := by
    have eq : (Finset.univ.filter fun z => a.col (s z) = j) = c.group l := by
      ext z
      simp only [group,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,hk]
      split <;> omega
    have e := card_group a s j
    rw [eq,group,c.sizes] at e
    exact Nat.succ.inj e.symm
  let u : Fin y.val.length := ⟨k.val,by omega⟩
  let v : Fin y.val.length := ⟨k.val+1,by omega⟩
  have middle : x.val.get k = y.val.get u + y.val.get v + 1 := by
    have eq : (Finset.univ.filter fun z => a.col (s z) = k) = c.group u ∪ c.group v := by
      ext z
      simp only [group,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,hk,u,v]
      split <;> omega
    have dis : Disjoint (c.group u) (c.group v) := by
      apply Finset.disjoint_left.mpr
      intro j hu hv
      have he : u = v := (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2
      have bad : k.val = k.val+1 := congrArg Fin.val he
      omega
    have e := card_group a s k
    rw [eq,Finset.card_union_of_disjoint dis,group,group,c.sizes,c.sizes] at e
    omega
  have pref : x.val.take k.val = y.val.take k.val := by
    apply List.ext_getElem (by simp only [List.length_take]; omega)
    intro j hj hl
    rw [List.getElem_take,List.getElem_take]
    rw [List.length_take] at hj hl
    exact other ⟨j,by omega⟩ ⟨j,by omega⟩ (.inl ⟨by dsimp; omega,rfl⟩)
  have suff : x.val.drop (k.val+1) = y.val.drop (k.val+1+1) := by
    apply List.ext_getElem (by simp only [List.length_drop]; omega)
    intro j hj hl
    rw [List.getElem_drop,List.getElem_drop]
    rw [List.length_drop] at hj hl
    exact other ⟨k.val+1+j,by omega⟩ ⟨k.val+1+1+j,by omega⟩ (.inr (by dsimp; constructor <;> omega))
  refine ⟨y.val.take k.val,y.val.drop (k.val+1+1),y.val.get u,y.val.get v,?_,?_,?_⟩
  · rw [← pref,← middle,← suff]
    exact (List.take_append_drop k.val x.val).symm.trans (congrArg (x.val.take k.val ++ ·)
      (List.drop_eq_getElem_cons k.isLt))
  · have e := (List.take_append_drop k.val y.val).symm
    rw [List.drop_eq_getElem_cons (l := y.val) u.isLt] at e
    rw [List.drop_eq_getElem_cons (l := y.val) v.isLt] at e
    exact e
  · rw [List.length_take,min_eq_left (by omega)]
    exact hk

omit [Preadditive CatSp] in
lemma adjacent_of_compatible {s : Perm n} (h : Compatible a c s) : Adjacent x.val y.val := by
  obtain ⟨p,l,d,e,eq,he,_⟩ := adjacent_position a c h
  exact ⟨p,l,d,e,eq,he⟩

omit [Preadditive CatSp] in
lemma raw_support (m : ℕ) (f : Co ℤ) (w : List ℕ)
    (h : ∀ v, Adjacent v w → f v = 0) : raw m f w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons d w ih =>
    have ht := ih (pre d f) (by
      rintro v ⟨p,l,j,k,rfl,rfl⟩
      exact h _ ⟨d::p,l,j,k,rfl,rfl⟩)
    rw [raw.eq_def]
    dsimp only
    rw [ht,mul_zero,add_zero]
    cases w with
    | nil => rfl
    | cons e l =>
      exact mul_eq_zero_of_right _ (h _ ⟨[],l,d,e,rfl,rfl⟩)

def indicator (v : List ℕ) : Co ℤ := fun w => if v = w then 1 else 0

omit [Preadditive CatSp] in
lemma entry_indicator (m : ℕ) (x : Index n b (i+1)) (y : Index n b i) :
    Incidence.entry m x y = raw m (indicator x.val) y.val := by
  unfold Incidence.entry
  congr 1
  funext w
  unfold extend indicator
  split
  · rename_i h
    have e : (x = (⟨w,h⟩ : Index n b (i+1))) ↔ x.val = w :=
      ⟨fun h => congrArg (fun t : Index n b (i+1) => t.val) h,fun h => Subtype.ext h⟩
    simp only [e]
  · rename_i h
    exact (ite_eq_right (fun e : x.val = w => h (e ▸ x.property))).symm

omit [Preadditive CatSp] in
lemma raw_merge (m : ℕ) (hm : 1 ≤ m) (p l : List ℕ) (d e : ℕ) :
    raw m (indicator (p ++ (d+e+1)::l)) (p ++ d::e::l) =
      (-1)^(p.sum+d) * (bin d e : ℤ) := by
  induction p with
  | nil =>
    have ht := raw_support m (pre d (indicator ((d+e+1)::l))) (e::l)
      (by intro v _; simp [pre,indicator,show d+e+1 ≠ d by omega])
    have count := shuffle_coefficient ℤ d e m hm
    simp only [Int.cast_id] at count
    rw [List.nil_append,List.nil_append,raw.eq_def]
    dsimp only
    rw [ht]
    simp only [weighted,count,indicator,ite_true,mul_one,mul_zero,add_zero,List.sum_nil,zero_add]
  | cons j p ih =>
    have hp : pre j (indicator (j::(p ++ (d+e+1)::l))) =
        indicator (p ++ (d+e+1)::l) := by funext v; simp [pre,indicator]
    rw [List.cons_append,List.cons_append,raw.eq_def]
    dsimp only
    rw [hp,ih,List.sum_cons,add_assoc j p.sum d,pow_add (-1:ℤ) j (p.sum+d)]
    rw [mul_assoc ((-1:ℤ)^j) ((-1:ℤ)^(p.sum+d))]
    generalize p ++ d::e::l = w
    cases w with
    | nil => exact zero_add _
    | cons k t => simp [weighted,indicator,show j ≠ j+k+1 by omega]

lemma chart_nonadjacent {l : Labels n r X}
    (hx : JointGeometry.CWReplacement.Specs.HasCWStructure (F X (i+1)).obj)
    {f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val}
    (hf : Chart l a c f) (hne : ¬ Adjacent x.val y.val) (m : ℕ) :
    liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) f = 0 ∧
      Incidence.entry m x y = 0 := by
  obtain ⟨g,_,e⟩ := split_chart a c hx hf
  constructor
  · rw [e]
    refine Finset.sum_eq_zero (fun s hs => ?_)
    exact (hne (adjacent_of_compatible a c (Finset.mem_filter.mp hs).2)).elim
  · rw [entry_indicator]
    apply raw_support
    intro w hw
    exact ite_eq_right (fun e : x.val = w => hne (e.symm ▸ hw))

/-- The stable contribution of one admissible sector, before changing the disk orientations. -/
def SectorDegree (m n r : ℕ) (b : Bool) (i : ℕ) : Prop :=
  ∀ (hs : IsCGWH (Spaces.sphere (n*r))),
    let X : Spaces.Objects := ⟨_,hs⟩
    ∀ l : Labels n r X, (∀ u v, l.l u = l.l v → u = v ∨ l.l u = X.val.point) →
    ∀ (x : Index n b (i+1)) (y : Index n b i) (a : Layout x) (c : Layout y)
      (p q : List ℕ) (d e : ℕ), x.val = p ++ (d+e+1)::q → y.val = p ++ d::e::q →
    ∀ s : Perm n, Compatible a c s →
    ∀ g : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val, SectorMap a c l s g →
      liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) g =
        ((-1:ℤ)^(p.sum+d) * (Equiv.Perm.sign s : ℤ) * (Equiv.Perm.sign s : ℤ)^(2*m-1)) •
          𝟙 (L.obj (F X (i+1)))

def Counting (n : ℕ) (b : Bool) (i : ℕ) : Prop :=
  ∀ (x : Index n b (i+1)) (y : Index n b i) (a : Layout x) (c : Layout y)
    (p q : List ℕ) (d e : ℕ), x.val = p ++ (d+e+1)::q → y.val = p ++ d::e::q →
    (Finset.univ.filter (Compatible a c)).card = Nat.choose (d+1+(e+1)) (d+1)

lemma chart_of_sectors {m : ℕ} (hm : 1 ≤ m) (hn : 0 < n) (hr : 0 < r)
    (hc : Counting n b i) (hd : SectorDegree m n r b i) : ChartDegree m n r b i := by
  intro hs X l hl x y a c f hf
  have hx := disk_cw _ (Nat.mul_pos hn hr) hs (i+1)
  by_cases he : Adjacent x.val y.val
  · obtain ⟨p,q,d,e,h1,h2⟩ := he
    obtain ⟨g,hg,eg⟩ := split_chart a c hx hf
    rw [eg,entry_indicator,h1,h2,raw_merge m hm]
    let z := 𝟙 (L.obj (F X (i+1)))
    have eq : ∀ s ∈ Finset.univ.filter (Compatible a c),
        liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) (g s) =
          ((-1:ℤ)^(p.sum+d)) • z := by
      intro s h
      rw [hd hs l hl x y a c p q d e h1 h2 s (Finset.mem_filter.mp h).2 _ (hg s),
        mul_assoc,sign_twist _ hm,mul_one]
    rw [Finset.sum_congr rfl eq,Finset.sum_const,hc x y a c p q d e h1 h2,
      ← natCast_zsmul,smul_smul,mul_comm]
    rfl
  · obtain ⟨e,k⟩ := chart_nonadjacent a c hx hf he m
    rw [e,k,zero_smul]
end

section
open Tubes Layout
variable {x : Index n b (i+1)} {y : Index n b i}
    (a : Layout x) (c : Layout y)

omit [Preadditive CatSp] in
lemma prefix_unique (p q p' q' : List ℕ) (d e u v : ℕ)
    (hx : p ++ (d+e+1)::q = p' ++ (u+v+1)::q')
    (hy : p ++ d::e::q = p' ++ u::v::q') : p.length = p'.length := by
  induction p generalizing p' with
  | nil =>
    cases p' with
    | nil => rfl
    | cons j t =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at hx hy
      omega
  | cons j t ih =>
    cases p' with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at hx hy
      omega
    | cons k w =>
      simp only [List.cons_append,List.cons.injEq] at hx hy
      exact congrArg Nat.succ (ih w hx.2 hy.2)

def parts (k : ℕ) (S : Finset (Fin n)) (j : Fin n) : ℕ :=
  if (a.col j).val < k then (a.col j).val
  else if (a.col j).val = k ∧ j ∈ S then k else (a.col j).val+1

def chosen (k : ℕ) (s : Perm n) :=
  Finset.univ.filter fun j => (c.col (s.symm j)).val = k

omit [Preadditive CatSp] in
lemma parts_correct {p q : List ℕ} {d e : ℕ}
    (hx : x.val = p ++ (d+e+1)::q) (hy : y.val = p ++ d::e::q)
    {s : Perm n} (h : Compatible a c s) :
    ∀ j, parts a p.length (chosen c p.length s) (s j) = (c.col j).val := by
  obtain ⟨p',q',u,v,h1,h2,h3⟩ := adjacent_position a c h
  rw [← prefix_unique p q p' q' d e u v (hx.symm.trans h1) (hy.symm.trans h2)] at h3
  intro j
  simp only [parts,chosen,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply,h3]
  split_ifs <;> omega

omit [Preadditive CatSp] in
lemma parts_injective {s t : Perm n} {p q : List ℕ} {d e : ℕ}
    (hx : x.val = p ++ (d+e+1)::q) (hy : y.val = p ++ d::e::q)
    (hs : Compatible a c s) (ht : Compatible a c t)
    (he : chosen c p.length s = chosen c p.length t) : s = t := by
  have es := parts_correct a c hx hy hs
  have et := parts_correct a c hx hy ht
  rw [he] at es
  let f := fun j => t.symm (s j)
  have hf (j) : c.col (f j) = c.col j := by
    apply Fin.ext
    rw [← et,← es]
    simp [f]
  have mono : StrictMono f := by
    intro j k lt
    rcases (c.sorted lt.le).eq_or_lt with e|e
    · apply lt_of_not_ge
      intro h
      have ne : f k ≠ f j := (t.symm.injective.comp s.injective).ne lt.ne.symm
      have h' := ht.2 _ _ (lt_of_le_of_ne h ne) (by rw [hf,hf,e])
      simp only [f,Equiv.apply_symm_apply] at h'
      exact (hs.2 _ _ lt e).not_ge h'.le
    · exact lt_of_not_ge (fun h => e.not_ge (by simpa only [hf] using c.sorted h))
  exact Equiv.ext fun j => t.symm_apply_eq.mp (congrFun mono.eq_id j)

omit [Preadditive CatSp] in
lemma compatible_of_parts {s : Perm n} {k : ℕ} {S : Finset (Fin n)}
    (hk : k < x.val.length) (hs : ∀ j, parts a k S (s j) = (c.col j).val)
    (ho : ∀ j l, j < l → c.col j = c.col l → s j < s l) : Compatible a c s := by
  have len : y.val.length = x.val.length+1 := by
    have := x.property.2.1
    have := y.property.2.1
    omega
  let ρ := fun j : Fin y.val.length =>
    (⟨if j.val ≤ k then j.val else j.val-1,by split <;> omega⟩ : Fin x.val.length)
  have eq : ∀ j, a.col (s j) = ρ (c.col j) := by
    intro j
    apply Fin.ext
    simp only [ρ,← hs,parts]
    split_ifs <;> omega
  refine ⟨⟨ρ,?_,?_,eq⟩,ho⟩
  · intro j l e
    simp only [ρ,Fin.le_def]
    split_ifs <;> omega
  · intro j
    obtain ⟨k,hk⟩ := s.surjective (a.first j)
    exact ⟨_,(eq k).symm.trans (by rw [hk,a.col_first])⟩

omit [Preadditive CatSp] in
lemma get_some (w : List ℕ) (k : Fin w.length) : some (w.get k) = w[k.val]? :=
  (List.getElem?_eq_getElem k.isLt).symm

omit [Preadditive CatSp] in
lemma group_size {p q : List ℕ} {d : ℕ} (hx : x.val = p ++ d::q)
    (k : Fin x.val.length) (hk : k.val = p.length) : (a.group k).card = d+1 := by
  rw [group,a.sizes]
  have e := get_some x.val k
  rw [hk] at e
  have h : x.val[p.length]? = some d := by
    rw [hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  rw [Option.some.inj (e.trans h)]

omit [Preadditive CatSp] in
lemma parts_size {p q : List ℕ} {d e : ℕ}
    (hx : x.val = p ++ (d+e+1)::q) (hy : y.val = p ++ d::e::q)
    (k : Fin x.val.length) (hk : k.val = p.length)
    {S : Finset (Fin n)} (hs : S ⊆ a.group k) (hcard : S.card = d+1)
    (j : Fin y.val.length) :
    (Finset.univ.filter fun l => parts a p.length S l = j.val).card = y.val.get j + 1 := by
  have len : y.val.length = x.val.length+1 := by
    have := x.property.2.1
    have := y.property.2.1
    omega
  have mem (l) (h : l ∈ S) : (a.col l).val = p.length :=
    (congrArg Fin.val (Finset.mem_filter.mp (hs h)).2).trans hk
  have eqy : some (y.val.get j) = (p ++ d::e::q)[j.val]? :=
    (get_some y.val j).trans (congrArg (fun w => w[j.val]?) hy)
  rcases lt_trichotomy j.val p.length with h|h|h
  · let u : Fin x.val.length := ⟨j.val,by omega⟩
    have eq : (Finset.univ.filter fun l => parts a p.length S l = j.val) = a.group u := by
      ext l
      simp only [parts,group,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,u]
      split_ifs <;> omega
    have eqx : some (x.val.get u) = (p ++ (d+e+1)::q)[j.val]? :=
      (get_some x.val u).trans (congrArg (fun w => w[j.val]?) hx)
    rw [List.getElem?_append_left h] at eqx eqy
    rw [eq,group,a.sizes,Option.some.inj (eqx.trans eqy.symm)]
  · have eq : (Finset.univ.filter fun l => parts a p.length S l = j.val) = S := by
      ext l
      simp only [parts,Finset.mem_filter,Finset.mem_univ,true_and,h]
      by_cases hl : l ∈ S
      · simp [mem l hl,hl]
      · simp only [hl,and_false,ite_false,iff_false]; split <;> omega
    rw [h,List.getElem?_append_right le_rfl,Nat.sub_self] at eqy
    have e : y.val.get j = d := Option.some.inj eqy
    rw [eq,hcard,e]
  · rw [List.getElem?_append_right h.le] at eqy
    by_cases hj : j.val = p.length+1
    · have eq : (Finset.univ.filter fun l => parts a p.length S l = j.val) = a.group k \ S := by
        ext l
        simp only [parts,group,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,hk,hj]
        by_cases hl : l ∈ S
        · simp [mem l hl,hl]
        · simp only [hl,and_false,ite_false,not_false_eq_true,and_true]; split <;> omega
      rw [hj,Nat.add_sub_cancel_left] at eqy
      have e' : y.val.get j = e := Option.some.inj eqy
      rw [eq,Finset.card_sdiff_of_subset hs,group_size a hx k hk,e']
      omega
    · let u : Fin x.val.length := ⟨j.val-1,by omega⟩
      have eq : (Finset.univ.filter fun l => parts a p.length S l = j.val) = a.group u := by
        ext l
        simp only [parts,group,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,u]
        split_ifs <;> omega
      have eqx : some (x.val.get u) = (p ++ (d+e+1)::q)[j.val-1]? :=
        (get_some x.val u).trans (congrArg (fun w => w[j.val-1]?) hx)
      rw [List.getElem?_append_right (by omega : p.length ≤ j.val-1),
        show j.val-1-p.length = (j.val-p.length-2)+1 by omega] at eqx
      rw [show j.val-p.length = (j.val-p.length-2)+1+1 by omega] at eqy
      rw [eq,group,a.sizes,Option.some.inj (eqx.trans eqy.symm)]
omit [Preadditive CatSp] in
lemma counting : Counting n b i := by
  intro x y a c p q d e hx hy
  have hx' : p.length < x.val.length := by simp [hx]
  have hy' : p.length < y.val.length := by simp [hy]
  let k : Fin x.val.length := ⟨p.length,hx'⟩
  let u : Fin y.val.length := ⟨p.length,hy'⟩
  have card : (a.group k).card = d+1+(e+1) := by
    rw [group_size a hx k rfl]; omega
  rw [← card,← Finset.card_powersetCard]
  refine Finset.card_bij (fun s _ => chosen c p.length s) ?_ ?_ ?_
  · intro s hs
    have h := (Finset.mem_filter.mp hs).2
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro j hj
      obtain ⟨j,rfl⟩ := s.surjective j
      have e := parts_correct a c hx hy h j
      simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply] at hj
      rw [hj] at e
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Fin.ext ?_⟩
      change (a.col (s j)).val = p.length
      unfold parts at e
      split_ifs at e <;> omega
    · have eq : (chosen c p.length s).card = (c.group u).card :=
        Finset.card_equiv s.symm (by intro j; simp [chosen,group,Fin.ext_iff,u])
      rw [eq,group,c.sizes]
      have ey : some (y.val.get u) = (p ++ d::e::q)[p.length]? :=
        (get_some y.val u).trans (congrArg (fun w => w[p.length]?) hy)
      rw [List.getElem?_append_right le_rfl,Nat.sub_self] at ey
      exact congrArg Nat.succ (Option.some.inj ey)
  · intro s hs t ht he
    exact parts_injective a c hx hy (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2 he
  · intro S hS
    obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hS
    let z : Sites n := ⟨fun j => ((parts a p.length S j : ℝ),(j.val : ℝ)),by
      intro j l he
      have eq : (j.val : ℝ) = l.val := congrArg Prod.snd he
      exact Fin.ext (by exact_mod_cast eq)⟩
    let ξ := fun j : Fin y.val.length => (j.val : ℝ)
    have hm : StrictMono ξ := fun j l h => by
      change (j.val : ℝ) < l.val
      exact_mod_cast Fin.lt_def.mp h
    have size (j) : (vertical z (ξ j)).card = y.val.get j + 1 := by
      simpa only [vertical,z,ξ,Nat.cast_inj] using parts_size a hx hy k rfl hs hcard j
    obtain ⟨s,es,ys⟩ := order_vertical z c ξ hm size
    have eq (j) : parts a p.length S (s j) = (c.col j).val := Nat.cast_injective (R := ℝ) (es j)
    have h : Compatible a c s := compatible_of_parts a c hx' eq (by
      intro j l ht he
      have h' : ((s j).val : ℝ) < (s l).val := ys j l he ht
      exact_mod_cast h')
    refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
    ext j
    simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and,← eq,Equiv.apply_symm_apply]
    by_cases hj : j ∈ S
    · have ej : (a.col j).val = p.length := congrArg Fin.val (Finset.mem_filter.mp (hs hj)).2
      simp [parts,hj,ej]
    · simp only [parts,hj,and_false,ite_false,iff_false]
      split <;> omega

end

omit [Preadditive CatSp] in
theorem of_sector_degree (h : ∀ [Preadditive CatSp] (m : ℕ), 1 ≤ m →
    ∀ (n : ℕ) (b : Bool), (if b then 0 else 1) < n → ∀ i,
      Nonempty (Index n b i) → Nonempty (Index n b (i+1)) →
      SectorDegree m n (2*m-1) b i) : incidenceStatement := by
  apply of_chart
  intro _ m hm n b hn i hi hj
  exact chart_of_sectors hm (by omega) (by omega) counting (h m hm n b hn i hi hj)

section
open JointGeometry.CWReplacement.Specs
open private reflectCoordinate suspended_id_has_inverse stablePreadditiveStructure from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity

lemma reflection_stable (E : Spc) (hE : HasCWStructure E.obj) :
    L.map (reflectCoordinate E) = -𝟙 (L.obj (convenientSuspension E)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  rename_i P
  let : HasFiniteBiproducts CatSp := stableHasFiniteBiproducts _
  let : HasBinaryBiproducts CatSp := hasBinaryBiproducts_of_finite_biproducts _
  have hs : Subsingleton (Preadditive CatSp) := inferInstance
  have e : P = stablePreadditiveStructure.{0} := hs.elim _ _
  subst P
  exact suspended_id_has_inverse E hE

lemma lift_reflection (X : Spaces.Objects.{0}) (hX : HasCWStructure (F X 0).obj)
    (f : BasedMap (suspension X.val) (suspension X.val))
    (hf : ∀ t u, f (suspMk X.val t u) = suspMk X.val (unitInterval.symm t) u) :
    liftMap (X := sus X) (Y := sus X) f = -𝟙 (L.obj (F X 1)) := by
  obtain ⟨_,_,_,s,_,hs,_⟩ := Triangles.freeCofiber (X := X) (Y := X) (BasedMap.id _)
  have eq : freeMap (X := sus X) (Y := sus X) f ≫ s.hom =
      s.hom ≫ reflectCoordinate (F X 0) := by
    apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext (X := suspension X.val)
    intro z
    change s.hom.hom.level 0 (f z) = (reflectCoordinate (F X 0)).hom.level 0 (s.hom.hom.level 0 z)
    rw [hs,hs]
    exact Cofiber.susInd X.val
      (P := fun z => f z = (reflectCoordinate (F X 0)).hom.level 0 z) hf z
  apply (cancel_mono (L.map s.hom)).mp
  unfold liftMap
  erw [← Functor.map_comp,eq,Functor.map_comp,reflection_stable _ hX,
    Preadditive.comp_neg,Preadditive.neg_comp,Category.id_comp,Category.comp_id]
end
section
variable {J : Type} {Y : Spaces.Objects.{0}}

def Face (t : J → I) : Prop := ∃ j, t j = 0 ∨ t j = 1

/-- A sphere with specified cube coordinates. -/
structure Box (J : Type) (Y : Spaces.Objects.{0}) where
  q : (J → I) → Y.val
  quot : IsQuotientMap q
  base : ∀ t, q t = Y.val.point ↔ Face t
  fiber : ∀ t u, q t = q u → t = u ∨ q t = Y.val.point

namespace Box
variable (B : Box J Y)
omit [Preadditive CatSp] in
lemma descend (f : (J → I) → (J → I)) (hf : Continuous f)
    (hb : ∀ t, Face t → Face (f t)) :
    ∃ F : BasedMap Y.val Y.val, ∀ t, F (B.q t) = B.q (f t) := by
  let g := fun z => B.q (f (B.quot.surjective z).choose)
  have eq (t) : g (B.q t) = B.q (f t) := by
    have e := (B.quot.surjective (B.q t)).choose_spec
    unfold g
    rcases B.fiber _ _ e with h|h
    · rw [h]
    · exact ((B.base _).2 (hb _ ((B.base _).1 h))).trans
        ((B.base _).2 (hb _ ((B.base _).1 (e.symm.trans h)))).symm
  have cg : Continuous g := B.quot.continuous_iff.mpr
    ((B.quot.continuous.comp hf).congr fun t => (eq t).symm)
  exact ⟨⟨⟨g,cg⟩,(B.base _).2 (hb _ ((B.base _).1 (B.quot.surjective _).choose_spec))⟩,eq⟩

omit [Preadditive CatSp] in
lemma homotopy (f g : BasedMap Y.val Y.val) (H : I → (J → I) → (J → I))
    (hc : Continuous (Function.uncurry H)) (hb : ∀ s t, Face t → Face (H s t))
    (h0 : ∀ t, f (B.q t) = B.q (H 0 t)) (h1 : ∀ t, g (B.q t) = B.q (H 1 t)) :
    liftMap (X := Y) (Y := Y) f = liftMap (X := Y) (Y := Y) g := by
  let F := fun p : I × Y.val => B.q (H p.1 (B.quot.surjective p.2).choose)
  have eq (s t) : F (s,B.q t) = B.q (H s t) := by
    have e := (B.quot.surjective (B.q t)).choose_spec
    change B.q (H s (B.quot.surjective (B.q t)).choose) = _
    rcases B.fiber _ _ e with h|h
    · rw [h]
    · exact ((B.base _).2 (hb _ _ ((B.base _).1 h))).trans
        ((B.base _).2 (hb _ _ ((B.base _).1 (e.symm.trans h)))).symm
  have c : Continuous F := by
    apply B.quot.continuous_lift_prod_right
    exact (B.quot.continuous.comp hc).congr fun p => (eq p.1 p.2).symm
  have h : f.hom.HomotopicRel g.hom {Y.val.point} := by
    refine ⟨⟨⟨⟨F,c⟩,?_,?_⟩,?_⟩⟩
    · intro z
      obtain ⟨t,rfl⟩ := B.quot.surjective z
      exact (eq 0 t).trans (h0 t).symm
    · intro z
      obtain ⟨t,rfl⟩ := B.quot.surjective z
      exact (eq 1 t).trans (h1 t).symm
    · rintro s _ (rfl : _ = Y.val.point)
      exact ((B.base _).2 (hb s _ ((B.base _).1
        (B.quot.surjective Y.val.point).choose_spec))).trans f.point_eq.symm
  exact JointGeometry.StableModels.localized_maps_eq_of_homotopy
    (JointGeometry.StableModels.suspensionSpectrumExtensionHomotopy h.some)
end Box
end
section
open Tubes
namespace Box
variable {J : Type} [DecidableEq J] {Y : Spaces.Objects.{0}}

def reflect (j : J) (t : J → I) (k : J) := if k = j then unitInterval.symm (t k) else t k

def blend (s x y : I) : ℝ :=
  ((s:ℝ)*((y:ℝ)-1/2) - (1-(s:ℝ))*((x:ℝ)-1/2)) / ((1-(s:ℝ))^2 + (s:ℝ)^2)

def turn (j k : J) (s : I) (t : J → I) (l : J) :=
  if l = j then clip (blend s (t j) (t k) + 1/2)
  else if l = k then clip (blend s (unitInterval.symm (t k)) (t j) + 1/2)
  else t l

omit [Preadditive CatSp] in
lemma blend_bound {z : ℝ} (h : clip (z+1/2) ≠ 0) (h' : clip (z+1/2) ≠ 1) :
    -(1/2) < z ∧ z < 1/2 := by
  have l : ¬ z+1/2 ≤ 0 := fun e => h (Set.projIcc_of_le_left zero_le_one e)
  have r : ¬ 1 ≤ z+1/2 := fun e => h' (Set.projIcc_of_right_le zero_le_one e)
  constructor <;> linarith

omit [Preadditive CatSp] in
lemma blend_pos (s : I) : 0 < (1-(s:ℝ))^2 + (s:ℝ)^2 := by
  nlinarith [sq_nonneg ((s:ℝ)-1/2)]

omit [Preadditive CatSp] in
lemma blend_interior (s x y : I)
    (h : -(1/2) < blend s x y ∧ blend s x y < 1/2)
    (h' : -(1/2) < blend s (unitInterval.symm y) x ∧ blend s (unitInterval.symm y) x < 1/2) :
    0 < (x:ℝ) ∧ (x:ℝ) < 1 ∧ 0 < (y:ℝ) ∧ (y:ℝ) < 1 := by
  let u := blend s x y
  let v := blend s (unitInterval.symm y) x
  have recov : (x:ℝ)-1/2 = (s:ℝ)*v - (1-(s:ℝ))*u ∧
      (y:ℝ)-1/2 = (s:ℝ)*u + (1-(s:ℝ))*v := by
    have hd := (blend_pos s).ne'
    simp only [u,v,blend,unitInterval.coe_symm_eq]
    constructor <;> field_simp <;> ring
  have small (a b : ℝ) (ha : -(1/2) < a ∧ a < 1/2)
      (hb : -(1/2) < b ∧ b < 1/2) :
      -(1/2) < (s:ℝ)*a+(1-(s:ℝ))*b ∧ (s:ℝ)*a+(1-(s:ℝ))*b < 1/2 := by
    have l : 0 ≤ (s:ℝ) := s.property.1
    have r : (s:ℝ) ≤ 1 := s.property.2
    rcases l.eq_or_lt with e|e
    · simpa [← e] using hb
    · constructor
      · linarith [mul_lt_mul_of_pos_left ha.1 e,mul_le_mul_of_nonneg_left hb.1.le (sub_nonneg.mpr r)]
      · linarith [mul_lt_mul_of_pos_left ha.2 e,mul_le_mul_of_nonneg_left hb.2.le (sub_nonneg.mpr r)]
  have hx := small v (-u) h' (by unfold u; constructor <;> linarith)
  have hy := small u v h h'
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

omit [Preadditive CatSp] in
lemma turn_face {j k : J} (hne : j ≠ k) (s : I) (t : J → I) (ht : Face t) :
    Face (turn j k s t) := by
  by_contra h
  unfold Face at h
  push Not at h
  have hj := h j
  have hk := h k
  simp only [turn,ite_true,hne.symm,ite_false] at hj hk
  obtain ⟨l,r,u,v⟩ := blend_interior s (t j) (t k) (blend_bound hj.1 hj.2)
    (blend_bound hk.1 hk.2)
  obtain ⟨w,hw⟩ := ht
  by_cases he : w = j
  · subst w
    rcases hw with H|H <;> simp [H] at l r
  by_cases he' : w = k
  · subst w
    rcases hw with H|H <;> simp [H] at u v
  have hw' := h w
  simp only [turn,he,he',ite_false] at hw'
  exact hw.elim hw'.1 hw'.2

omit [Preadditive CatSp] in
lemma turn_cont (j k : J) : Continuous (Function.uncurry (turn j k)) := by
  have c {D : Type} [TopologicalSpace D] {s x y : D → I}
      (hs : Continuous s) (hx : Continuous x) (hy : Continuous y) :
      Continuous (fun p => clip (blend (s p) (x p) (y p)+1/2)) := by
    apply continuous_projIcc.comp
    unfold blend
    exact Continuous.add (Continuous.div (by fun_prop) (by fun_prop)
      (fun p => (blend_pos (s p)).ne')) continuous_const
  apply continuous_pi
  intro l
  simp only [Function.uncurry,turn]
  split
  · apply c <;> fun_prop
  split
  · apply c <;> fun_prop
  fun_prop

omit [Preadditive CatSp] in
lemma turn_zero (j k : J) (t : J → I) : turn j k 0 t = reflect j t := by
  have e (x y : I) : clip (blend 0 x y+1/2) = unitInterval.symm x := by
    have eq : blend 0 x y+1/2 = (unitInterval.symm x : ℝ) := by
      simp [blend]; ring
    rw [eq]; exact Set.projIcc_val _ _
  funext l
  by_cases h : l = j
  · subst l; simp [-one_div,turn,reflect,e]
  by_cases hk : l = k
  · subst l; simp [-one_div,turn,reflect,e,h]
  simp [-one_div,turn,reflect,h,hk]

omit [Preadditive CatSp] in
lemma turn_one {j k : J} (hne : j ≠ k) (t : J → I) :
    turn j k 1 t = t ∘ Equiv.swap j k := by
  have e (x y : I) : clip (blend 1 x y+1/2) = y := by
    have eq : blend 1 x y+1/2 = (y : ℝ) := by simp [blend]
    rw [eq]; exact Set.projIcc_val _ _
  funext l
  by_cases h : l = j
  · subst l; simp [-one_div,turn,e]
  by_cases hk : l = k
  · subst l; simp [-one_div,turn,e,hne.symm]
  simp [turn,h,hk,Equiv.swap_apply_of_ne_of_ne h hk]

variable (B : Box J Y)
omit [Preadditive CatSp] [DecidableEq J] in
lemma permutation_map (s : Equiv.Perm J) :
    ∃ f : BasedMap Y.val Y.val, ∀ t, f (B.q t) = B.q (t ∘ s) := by
  apply B.descend (fun t => t ∘ s) (continuous_pi fun j => continuous_apply _)
  rintro t ⟨j,hj⟩
  exact ⟨s.symm j,by simpa using hj⟩

omit [Preadditive CatSp] in
lemma reflection_map (j : J) :
    ∃ f : BasedMap Y.val Y.val, ∀ t, f (B.q t) = B.q (reflect j t) := by
  apply B.descend (reflect j)
  · apply continuous_pi
    intro l
    unfold reflect
    split <;> fun_prop
  · rintro t ⟨k,hk⟩
    refine ⟨k,?_⟩
    unfold reflect
    split
    · rcases hk with h|h <;> simp [h]
    · exact hk

omit [Preadditive CatSp] in
lemma lift_swap {j k : J} (hne : j ≠ k) {f g : BasedMap Y.val Y.val}
    (hf : ∀ t, f (B.q t) = B.q (reflect j t))
    (hg : ∀ t, g (B.q t) = B.q (t ∘ Equiv.swap j k)) :
    liftMap (X := Y) (Y := Y) f = liftMap (X := Y) (Y := Y) g := by
  apply B.homotopy f g (turn j k) (turn_cont j k) (turn_face hne)
  · intro t; rw [hf,turn_zero]
  · intro t; rw [hg,turn_one hne]

def Negative (j : J) : Prop :=
  ∀ f : BasedMap Y.val Y.val, (∀ t, f (B.q t) = B.q (reflect j t)) →
    liftMap (X := Y) (Y := Y) f = -𝟙 (L.obj (suspensionSpectrumOf Y))

lemma negative_all {j : J} (h : B.Negative j) (k : J) : B.Negative k := by
  by_cases e : j = k
  · exact e ▸ h
  obtain ⟨f,hf⟩ := B.reflection_map j
  obtain ⟨g,hg⟩ := B.permutation_map (Equiv.swap j k)
  intro u hu
  have h' := B.lift_swap e hf hg
  rw [Equiv.swap_comm] at hg
  exact (B.lift_swap (Ne.symm e) hu hg).trans (h'.symm.trans (h f hf))

lemma permutation_degree [Fintype J] {j : J} (h : B.Negative j)
    (s : Equiv.Perm J) (f : BasedMap Y.val Y.val)
    (hf : ∀ t, f (B.q t) = B.q (t ∘ s)) :
    liftMap (X := Y) (Y := Y) f =
      (Equiv.Perm.sign s : ℤ) • 𝟙 (L.obj (suspensionSpectrumOf Y)) := by
  induction s using Equiv.Perm.swap_induction_on generalizing f with
  | one =>
    rw [map_one,Units.val_one,one_smul]
    apply lift_id (D := Y)
    intro z
    obtain ⟨t,rfl⟩ := B.quot.surjective z
    exact hf t
  | swap_mul s x y ne ih =>
    obtain ⟨r,hr⟩ := B.reflection_map x
    obtain ⟨u,hu⟩ := B.permutation_map (Equiv.swap x y)
    obtain ⟨v,hv⟩ := B.permutation_map s
    have e : liftMap (X := Y) (Y := Y) f = liftMap (X := Y) (Y := Y) (v.comp u) := by
      apply lift_congr (D := Y) (Y := Y)
      intro z
      obtain ⟨t,rfl⟩ := B.quot.surjective z
      change f (B.q t) = v (u (B.q t))
      rw [hf,hu,hv]
      rfl
    rw [e,← lift_comp (Y := Y),← B.lift_swap ne hr hu,B.negative_all h x r hr,
      ih v hv,Preadditive.neg_comp,Category.id_comp,map_mul,Equiv.Perm.sign_swap ne]
    simp
end Box
end
section
open Tubes
variable {J : Type} {X : Spaces.Objects.{0}}

omit [Preadditive CatSp] in
lemma prod_quot {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [LocallyCompactSpace C] {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (fun p : C × A => (p.1,q p.2)) := by
  refine ⟨isCoinducing_iff.mpr (fun s => ⟨?_,fun h =>
    h.preimage (continuous_fst.prodMk (hq.continuous.comp continuous_snd))⟩),?_⟩
  · intro h
    exact continuous_Prop.mp (hq.continuous_lift_prod_right (g := fun p => p ∈ s)
      (continuous_Prop.mpr h))
  · rintro ⟨c,b⟩
    obtain ⟨a,rfl⟩ := hq.surjective b
    exact ⟨(c,a),rfl⟩

omit [Preadditive CatSp] in
lemma sus_fiber {Z : BasedSpace.{0}} (s t : I) (x y : Z)
    (h : suspMk Z s x = suspMk Z t y) :
    s = t ∧ x = y ∨ s = 0 ∨ s = 1 ∨ x = Z.point := by
  let P := fun z : I × Z => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = Z.point
  let f : suspension Z → Option (I × Z) := Quot.lift (fun z => if P z then none else some z)
    (by intro a b h; rw [ite_eq_left (show P a from h.1),ite_eq_left (show P b from h.2)])
  have e := congrArg f h
  change (if P (s,x) then none else some (s,x)) = (if P (t,y) then none else some (t,y)) at e
  split at e
  · exact .inr ‹P (s,x)›
  split at e
  · contradiction
  exact .inl (Prod.mk.inj (Option.some.inj e))

omit [Preadditive CatSp] in
lemma eval_quot (X : Spaces.Objects.{0}) (i : ℕ) :
    IsQuotientMap (fun p : Cube i × X.val => evaluate X i p.1 p.2) := by
  induction i with
  | zero =>
    exact isOpenMap_snd.isQuotientMap continuous_snd (fun x => ⟨(default,x),rfl⟩)
  | succ i ih =>
    have qh : IsQuotientMap (fun p : I × (diskSphere X i).val =>
        suspMk _ p.1 p.2) := isQuotientMap_quot_mk
    let f : I × Cube i × X.val → Cube (i+1) × X.val := fun p : I × Cube i × X.val => (Fin.cons p.1 p.2.1,p.2.2)
    have cf : Continuous f := by
      apply Continuous.prodMk _ continuous_snd.snd
      apply continuous_pi
      intro j
      cases j using Fin.cases <;> simp <;> fun_prop
    refine IsQuotientMap.of_comp cf (eval_cont X (i+1)) ?_
    have e : (fun p : Cube (i+1) × X.val => evaluate X (i+1) p.1 p.2) ∘ f =
        (fun p : I × (diskSphere X i).val => suspMk _ p.1 p.2) ∘
        (fun p : I × Cube i × X.val => (p.1,evaluate X i p.2.1 p.2.2)) := by
      funext p
      simp [f,evaluate]
    rw [e]
    exact qh.comp (prod_quot ih)

omit [Preadditive CatSp] in
lemma eval_fiber (X : Spaces.Objects.{0}) (i : ℕ) (t u : Cube i) (x y : X.val)
    (h : evaluate X i t x = evaluate X i u y) :
    t = u ∧ x = y ∨ Face t ∨ x = X.val.point := by
  induction i generalizing y with
  | zero => exact .inl ⟨Subsingleton.elim _ _,h⟩
  | succ i ih =>
    let a := fun j : Fin i => t j.succ
    let b := fun j : Fin i => u j.succ
    have tail (h : Face a ∨ x = X.val.point) : Face t ∨ x = X.val.point :=
      h.imp_left (by rintro ⟨j,hj⟩; exact ⟨j.succ,hj⟩)
    rcases sus_fiber (t 0) (u 0) (evaluate X i a x) (evaluate X i b y) h with ⟨e,eq⟩|e|e|e
    · rcases ih a b y eq with ⟨he,hx⟩|he
      · refine .inl ⟨?_,hx⟩
        funext j
        cases j using Fin.cases with
        | zero => exact e
        | succ j => exact congrFun he j
      · exact .inr (tail he)
    · exact .inr (.inl ⟨0,.inl e⟩)
    · exact .inr (.inl ⟨0,.inr e⟩)
    · exact .inr (tail ((ih a a X.val.point (e.trans (eval_pt X i a X.val.point (.inl rfl)).symm)).elim
        (fun H => .inr H.2) id))

namespace Box
variable (B : Box J X)

omit [Preadditive CatSp] in
lemma eval_base (i : ℕ) (t : Cube i) (x : X.val) :
    evaluate X i t x = (diskSphere X i).val.point ↔ Face t ∨ x = X.val.point := by
  constructor
  · intro e
    exact (eval_fiber X i t t x X.val.point (e.trans (eval_pt X i t _ (.inl rfl)).symm)).elim
      (fun h => .inr h.2) id
  · rintro (⟨j,h⟩|h)
    · apply eval_pt
      right
      refine le_antisymm (radius_le t) ?_
      have e := norm_le_pi_norm (fun l => 2 * (t l : ℝ) - 1) j
      rcases h with h|h <;> simpa [radius,h,Real.norm_eq_abs,show (2:ℝ)-1=1 by norm_num] using e
    · exact eval_pt _ _ _ _ (.inl h)

def disk (i : ℕ) : Box (Fin i ⊕ J) (diskSphere X i) where
  q t := evaluate X i (t ∘ Sum.inl) (B.q (t ∘ Sum.inr))
  quot := by
    let r := fun p : Cube i × (J → I) => Sum.elim p.1 p.2
    have cr : Continuous r := by
      apply continuous_pi
      rintro (j|j) <;> simp [r] <;> fun_prop
    have c : Continuous (fun t : (Fin i ⊕ J) → I =>
        evaluate X i (t ∘ Sum.inl) (B.q (t ∘ Sum.inr))) :=
      (eval_cont X i).comp (f := fun t => (t ∘ Sum.inl,B.q (t ∘ Sum.inr)))
        ((continuous_pi fun j => continuous_apply _).prodMk
          (B.quot.continuous.comp (continuous_pi fun j => continuous_apply _)))
    apply IsQuotientMap.of_comp cr c
    exact (eval_quot X i).comp (prod_quot B.quot)
  base t := by
    rw [eval_base,B.base]
    constructor
    · rintro (⟨j,h⟩|⟨j,h⟩)
      · exact ⟨.inl j,h⟩
      · exact ⟨.inr j,h⟩
    · rintro ⟨j|j,h⟩
      · exact .inl ⟨j,h⟩
      · exact .inr ⟨j,h⟩
  fiber t u h := by
    rcases eval_fiber X i _ _ _ _ h with ⟨ht,he⟩|ht
    · rcases B.fiber _ _ he with e|e
      · left
        funext j
        cases j with
        | inl j => exact congrFun ht j
        | inr j => exact congrFun e j
      · exact .inr (eval_pt _ _ _ _ (.inl e))
    · exact .inr ((eval_base _ _ _).2 ht)

lemma disk_negative [DecidableEq J] (i : ℕ) (hx : JointGeometry.CWReplacement.Specs.HasCWStructure (F X i).obj) :
    (B.disk (i+1)).Negative (Sum.inl 0) := by
  intro f hf
  apply lift_reflection (diskSphere X i) hx f
  intro s x
  obtain ⟨t,x,rfl⟩ := eval_surj X i x
  obtain ⟨u,rfl⟩ := B.quot.surjective x
  let v : (Fin (i+1) ⊕ J) → I := Sum.elim (Fin.cons s t) u
  have e := hf v
  simp [disk,evaluate,Function.comp_def,reflect,v] at e
  exact e
end Box

open P202Specs.Topology

omit [Preadditive CatSp] in
lemma label_box (l : Labels n r X) (hr : 0 < r)
    (hl : ∀ u v, l.l u = l.l v → u = v ∨ l.l u = X.val.point) :
    ∃ (B : Box (Fin n × Fin r) X) (q : (Fin r → I) → Spaces.sphere r),
      Function.Surjective q ∧ ∀ t, B.q t = l.l (fun j => q (fun k => t (j,k))) := by
  obtain ⟨q,hq,hb,he⟩ := chart r hr
  let f := fun (t : Fin n × Fin r → I) j => q (fun k => t (j,k))
  have cf : Continuous f := continuous_pi fun j =>
    q.continuous.comp (continuous_pi fun k => continuous_apply _)
  have sf : Function.Surjective f := by
    intro x
    choose t ht using fun j => hq.surjective (x j)
    exact ⟨fun z => t z.1 z.2,funext ht⟩
  have : T2Space (Spaces.sphere r) :=
    inferInstanceAs (T2Space (P202.Cellular.Sphere (r+1)))
  have qf := cf.isClosedMap.isQuotientMap cf sf
  refine ⟨⟨l.l ∘ f,l.quot.comp qf,?_,?_⟩,q,hq.surjective,fun _ => rfl⟩
  · intro t
    rw [Function.comp_apply,l.base]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨k,hk⟩ := (hb _).mp hj
      exact ⟨(j,k),hk⟩
    · rintro ⟨⟨j,k⟩,hk⟩
      exact ⟨j,(hb _).mpr ⟨k,hk⟩⟩
  · intro t u h
    by_cases e : l.l (f t) = X.val.point
    · exact .inr e
    have eq := (hl _ _ h).resolve_right e
    left
    funext z
    exact congrFun ((he _ _ (congrFun eq z.1)).resolve_right
      (fun h => e ((l.base _).2 ⟨z.1,h⟩))) z.2
end

section
open Tubes
variable {X : Spaces.Objects.{0}}

lemma permute_labels (l : Labels n r X) (hr : 0 < r)
    (hl : ∀ u v, l.l u = l.l v → u = v ∨ l.l u = X.val.point)
    (hx : JointGeometry.CWReplacement.Specs.HasCWStructure (F X i).obj)
    (s : Perm n) :
    ∃ f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val,
      (∀ (t : Cube (i+1)) (u : Lab n r),
        f (evaluate X (i+1) t (l.l u)) = evaluate X (i+1) t (l.l (u ∘ s))) ∧
      liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) f =
        (Equiv.Perm.sign s : ℤ)^r • 𝟙 (L.obj (F X (i+1))) := by
  obtain ⟨B,q,hq,hB⟩ := label_box l hr hl
  let blockPerm : Equiv.Perm (Fin (i+1) ⊕ (Fin n × Fin r)) :=
    Equiv.sumCongr (1 : Equiv.Perm (Fin (i+1))) (Equiv.prodCongrLeft (fun _ : Fin r => s))
  obtain ⟨f,hf⟩ := (B.disk (i+1)).permutation_map blockPerm
  refine ⟨f,?_,?_⟩
  · intro t u
    choose v hv using fun j => hq (u j)
    let w := Sum.elim t (fun p : Fin n × Fin r => v p.1 p.2)
    have e := hf w
    change f (evaluate X (i+1) t (B.q (fun p => v p.1 p.2))) =
      evaluate X (i+1) t (B.q (fun p => v (s p.1) p.2)) at e
    rw [hB,hB] at e
    simpa only [hv,Function.comp_def] using e
  · have h := (B.disk (i+1)).permutation_degree (B.disk_negative i hx) blockPerm f hf
    have es : Equiv.Perm.sign blockPerm = Equiv.Perm.sign s ^ r := by
      unfold blockPerm
      rw [Equiv.Perm.sign_sumCongr,Equiv.Perm.sign_prodCongrLeft]
      simp
    rw [es,Units.val_pow_eq_pow_val] at h
    exact h
end

section
open Tubes
variable {x : Index n b (i+1)} {y : Index n b i} {X : Spaces.Objects.{0}}

def NormalSector (a : Layout x) (c : Layout y) (s : Perm n)
    (f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val) : Prop :=
  ∀ (t : Cube (i+1)) (u : X.val),
    f (evaluate X (i+1) t u) =
      if h : t ∈ region a c s then
        suspMk _ (height t h.1.le) (evaluate X i
          (c.localCoord ((a.sitesAt t).val ∘ s)) u)
      else (diskSphere X (i+1)).val.point

lemma remove_labels {a : Layout x} {c : Layout y} {l : Labels n r X}
    (hr : 0 < r) (hl : ∀ u v, l.l u = l.l v → u = v ∨ l.l u = X.val.point)
    (hx : JointGeometry.CWReplacement.Specs.HasCWStructure (F X i).obj)
    {s : Perm n} {g : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val}
    (hg : SectorMap a c l s g) :
    ∃ f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val,
      NormalSector (X := X) a c s f ∧
      liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) g =
        (Equiv.Perm.sign s : ℤ)^r • liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) f := by
  obtain ⟨P,hP,deg⟩ := permute_labels l hr hl hx s
  obtain ⟨Q,hQ,_⟩ := permute_labels l hr hl hx s.symm
  refine ⟨g.comp Q,?_,?_⟩
  · intro t v
    obtain ⟨u,rfl⟩ := l.quot.surjective v
    change g (Q _) = _
    rw [hQ,hg]
    simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  · let D := diskSphere X (i+1)
    have e : ∀ z, g z = ((g.comp Q).comp P) z := by
      intro z
      obtain ⟨t,v,rfl⟩ := eval_surj X (i+1) z
      obtain ⟨u,rfl⟩ := l.quot.surjective v
      change g _ = g (Q (P _))
      rw [hP,hQ]
      simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    rw [lift_congr (D := D) (Y := D) (f := g) (g := (g.comp Q).comp P) e,
      ← lift_comp (Y := D),deg,Preadditive.zsmul_comp,Category.id_comp]

def NormalDegree (n r : ℕ) (b : Bool) (i : ℕ) : Prop :=
  ∀ (hs : IsCGWH (Spaces.sphere (n*r))),
    let X : Spaces.Objects := ⟨_,hs⟩
    ∀ (x : Index n b (i+1)) (y : Index n b i) (a : Layout x) (c : Layout y)
      (p q : List ℕ) (d e : ℕ), x.val = p ++ (d+e+1)::q → y.val = p ++ d::e::q →
    ∀ s : Perm n, Compatible a c s →
    ∀ f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val,
      NormalSector (X := X) a c s f →
      liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) f =
        ((-1:ℤ)^(p.sum+d) * (Equiv.Perm.sign s : ℤ)) • 𝟙 (L.obj (F X (i+1)))

omit [Preadditive CatSp] in
theorem of_normal_degree (h : ∀ [Preadditive CatSp] (m : ℕ), 1 ≤ m →
    ∀ (n : ℕ) (b : Bool), (if b then 0 else 1) < n → ∀ i,
      Nonempty (Index n b i) → Nonempty (Index n b (i+1)) →
      NormalDegree n (2*m-1) b i) : incidenceStatement := by
  apply of_sector_degree
  intro _ m hm n b hn i hi hj hs X l hl x y a c p q d e hx hy s hc g hg
  have hr : 0 < 2*m-1 := by omega
  obtain ⟨f,hf,eq⟩ := remove_labels hr hl (disk_cw _ (Nat.mul_pos (by omega) hr) hs i) hg
  rw [eq,h m hm n b hn i hi hj hs x y a c p q d e hx hy s hc f hf,smul_smul,mul_comm]
end

namespace Pivot
open Tubes
section
omit [Preadditive CatSp]

def head (t : Cube (i+1)) := off t 0
def rest (t : Cube (i+1)) : Fin i → ℝ := fun j => off t j.succ
def mix (s : I) (a b : ℝ) := (1-(s:ℝ))*a + (s:ℝ)*b
def coordsAt (a : ℝ) (w : Fin i → ℝ) (D : ℝ) : Cube (i+1) :=
  Fin.cons (clip (a+1/2)) (encode w D)

lemma coords_cont {P : Type} [TopologicalSpace P] {a D : P → ℝ} {v : P → Fin i → ℝ}
    (ha : Continuous a) (hv : Continuous v) (hd : Continuous D) (hp : ∀ p, 0 < D p) :
    Continuous (fun p => coordsAt (a p) (v p) (D p)) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [coordsAt,Fin.cons_zero]
    exact continuous_projIcc.comp (ha.add continuous_const)
  | succ j =>
    simp only [coordsAt,Fin.cons_succ]
    exact (continuous_apply j).comp (encode_cont hv hd hp)

lemma interior {a D : ℝ} {w : Fin i → ℝ} (hd : 0 < D)
    (h : ¬ Face (coordsAt a w D)) : (-(1/2) < a ∧ a < 1/2) ∧ 2 * ‖w‖ < D := by
  unfold Face at h
  push Not at h
  have h0 := h 0
  simp only [coordsAt,Fin.cons_zero] at h0
  refine ⟨Box.blend_bound h0.1 h0.2,?_⟩
  have l : ‖w‖ < D/2 := by
    apply (pi_norm_lt_iff (by linarith : 0 < D/2)).mpr
    intro j
    have hj := h j.succ
    simp only [coordsAt,Fin.cons_succ,encode] at hj
    obtain ⟨u,v⟩ := Box.blend_bound hj.1 hj.2
    rw [Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [(lt_div_iff₀ hd).mp u,(div_lt_iff₀ hd).mp v]
  linarith

lemma mix_low (s : I) {a b v : ℝ} (ha : v ≤ a) (hb : v ≤ b) : v ≤ mix s a b := by
  unfold mix
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.property.2),
    mul_le_mul_of_nonneg_left hb s.property.1]

lemma mix_high (s : I) {a b v : ℝ} (ha : a ≤ v) (hb : b ≤ v) : mix s a b ≤ v := by
  unfold mix
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.property.2),
    mul_le_mul_of_nonneg_left hb s.property.1]

lemma coord_bound (t : Cube (i+1)) : |head t| ≤ 1/2 := by
  unfold head off
  rw [abs_le]
  constructor <;> linarith [(t 0).property.1,(t 0).property.2]

lemma face_radius {t : Cube i} (h : Face t) : radius t = 1 := by
  obtain ⟨j,hj⟩ := h
  refine le_antisymm (radius_le t) ?_
  have e := norm_le_pi_norm (fun k => 2 * (t k : ℝ) - 1) j
  rcases hj with h|h <;> simpa [radius,h,Real.norm_eq_abs,show (2:ℝ)-1=1 by norm_num] using e

/-- A shear of all the non-pivot coordinates by the pivot displacement. -/
def shear (b : Fin i → ℝ) (t : Cube (i+1)) : Fin i → ℝ :=
  fun j => rest t j - b j * head t

lemma radius_le_shear {b : Fin i → ℝ} (hb : ∀ j, |b j| ≤ 1) (t : Cube (i+1)) :
    radius t ≤ 2 * (|head t| + ‖shear b t‖) := by
  rw [rad]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |head t| + ‖shear b t‖)).mpr
  intro j
  cases j using Fin.cases with
  | zero => exact (Real.norm_eq_abs _).le.trans (le_add_of_nonneg_right (norm_nonneg _))
  | succ j =>
    rw [Real.norm_eq_abs]
    have l : |b j * head t| ≤ |head t| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb j)
    have e : off t j.succ = b j * head t + shear b t j := by
      unfold shear rest; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add l (norm_le_pi_norm (shear b t) j))

def start (b : Fin i → ℝ) (t : Cube (i+1)) :=
  2 * min (radius t) (2*(head t+‖shear b t‖)) - 3/2
def denom (t : Cube (i+1)) := max (head t) (1/8) / 4
def center (t : Cube (i+1)) := 8 * head t - 3

lemma denom_pos (t : Cube (i+1)) : 0 < denom t := by unfold denom; positivity
lemma denom_le (t : Cube (i+1)) : denom t ≤ 1/8 := by
  unfold denom
  have h := (abs_le.mp (coord_bound t)).2
  rcases le_total (head t) (1/8) with l|l
  · rw [max_eq_right l]; norm_num
  · rw [max_eq_left l]; linarith

def first (b : Fin i → ℝ) (s : I) (t : Cube (i+1)) :=
  coordsAt (mix s (start b t) (center t)) (shear b t) (mix s (denom t) (1/8))
def second (b : Fin i → ℝ) (s : I) (t : Cube (i+1)) :=
  coordsAt (center t) (shear ((1-(s:ℝ)) • b) t) (1/8)
def third (s : I) (t : Cube (i+1)) :=
  coordsAt (mix s (center t) (head t)) (rest t) (mix s (1/8) 1)

lemma first_face {b : Fin i → ℝ} (hb : ∀ j, |b j| ≤ 1)
    (s : I) (t : Cube (i+1)) (ht : Face t) : Face (first b s t) := by
  by_contra h
  have pos := lt_of_lt_of_le (denom_pos t) (mix_low s le_rfl (denom_le t))
  obtain ⟨⟨l,u⟩,v⟩ := interior pos h
  have hw := v.trans_le (mix_high s (denom_le t) le_rfl)
  have hr := radius_le_shear hb t
  rw [face_radius ht] at hr
  rcases le_total 0 (head t) with e|e
  · rw [abs_of_nonneg e] at hr
    apply u.not_ge
    apply mix_low
    · unfold start
      rw [face_radius ht,min_eq_left hr]
      norm_num
    · unfold center; linarith
  · apply l.not_ge
    apply mix_high
    · unfold start
      linarith [min_le_right (radius t) (2*(head t+‖shear b t‖))]
    · unfold center; linarith

lemma second_face {b : Fin i → ℝ} (hb : ∀ j, |b j| ≤ 1)
    (s : I) (t : Cube (i+1)) (ht : Face t) : Face (second b s t) := by
  by_contra h
  obtain ⟨⟨l,u⟩,v⟩ := interior (by norm_num : (0:ℝ) < 1/8) h
  have hb' (j) : |((1-(s:ℝ)) • b) j| ≤ 1 := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr s.property.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [s.property.1])).trans (hb j)
  have hr := radius_le_shear hb' t
  unfold center at l u
  rw [face_radius ht,abs_of_nonneg (by linarith : 0 ≤ head t)] at hr
  linarith

lemma third_face (s : I) (t : Cube (i+1)) (ht : Face t) : Face (third s t) := by
  by_contra h
  obtain ⟨⟨l,u⟩,v⟩ := interior (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8)
    (mix_low s le_rfl (by norm_num : (1:ℝ)/8 ≤ 1))) h
  obtain ⟨j,hj⟩ := ht
  cases j using Fin.cases with
  | zero =>
    unfold center head off at l u
    rcases hj with e|e
    · apply l.not_ge; apply mix_high <;> norm_num [e]
    · apply u.not_ge; apply mix_low <;> norm_num [e]
  | succ j =>
    have hw := v.trans_le (mix_high s (by norm_num : (1:ℝ)/8 ≤ 1) le_rfl)
    have bound := abs_le.mp (show |rest t j| ≤ ‖rest t‖ from norm_le_pi_norm (rest t) j)
    unfold rest off at bound hw
    rcases hj with e|e <;> rw [e] at bound <;> norm_num at bound <;> linarith
def BoundaryPreserving (f : C(Cube (i+1),Cube (i+1))) := ∀ t, Face t → Face (f t)

lemma deform {b : Fin i → ℝ} (hb : ∀ j, |b j| ≤ 1) :
    ∃ F : C(Cube (i+1),Cube (i+1)), (∀ t, F t = first b 0 t) ∧
      F.HomotopicWith (.id _) BoundaryPreserving := by
  have h₁ : Continuous (Function.uncurry (first b)) := by
    apply coords_cont
    · unfold start mix center shear head rest off radius
      fun_prop
    · unfold shear rest head off
      fun_prop
    · unfold mix denom head off
      fun_prop
    · exact fun p => lt_of_lt_of_le (denom_pos p.2) (mix_low _ le_rfl (denom_le _))
  have h₂ : Continuous (Function.uncurry (second b)) := by
    apply coords_cont
    · unfold center head off
      fun_prop
    · unfold shear rest head off
      fun_prop
    · exact continuous_const
    · intro; norm_num
  have h₃ : Continuous (Function.uncurry (third (i := i))) := by
    apply coords_cont
    · unfold mix center head off
      fun_prop
    · unfold rest off
      fun_prop
    · unfold mix
      fun_prop
    · intro
      exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) (mix_low _ le_rfl (by norm_num))
  let F : C(Cube (i+1),Cube (i+1)) :=
    ⟨first b 0,h₁.comp (continuous_const.prodMk continuous_id)⟩
  let G : C(Cube (i+1),Cube (i+1)) :=
    ⟨second b 0,h₂.comp (continuous_const.prodMk continuous_id)⟩
  let H : C(Cube (i+1),Cube (i+1)) :=
    ⟨third 0,h₃.comp (continuous_const.prodMk continuous_id)⟩
  have e : F.HomotopicWith G BoundaryPreserving := by
    refine ⟨⟨⟨⟨_,h₁⟩,fun _ => rfl,?_⟩,first_face hb⟩⟩
    intro t
    change first b 1 t = second b 0 t
    simp [first,second,mix]
  have g : G.HomotopicWith H BoundaryPreserving := by
    refine ⟨⟨⟨⟨_,h₂⟩,fun _ => rfl,?_⟩,second_face hb⟩⟩
    intro t
    change second b 1 t = third 0 t
    have zz : shear (0 : Fin i → ℝ) t = rest t := by funext j; simp [shear]
    simp [second,third,mix,zz]
  refine ⟨F,fun _ => rfl,e.trans (g.trans ?_)⟩
  refine ⟨⟨⟨⟨_,h₃⟩,fun _ => rfl,?_⟩,third_face⟩⟩
  intro t
  change third 1 t = t
  have e₁ : mix 1 (center t) (head t) = head t := by simp [mix]
  have e₂ : mix 1 (1/8) 1 = 1 := by simp [mix]
  rw [third,e₁,e₂,coordsAt,head,off,sub_add_cancel,show clip (t 0 : ℝ) = t 0 from Set.projIcc_val _ _]
  have h : rest t = off (fun j : Fin i => t j.succ) := rfl
  rw [h,encode_one]
  funext j
  cases j using Fin.cases <;> simp

end

omit [Preadditive CatSp] in
lemma stable_deform {X : Spaces.Objects.{0}} {b : Fin i → ℝ} (hb : ∀ j, |b j| ≤ 1)
    (p : Cube (i+1) → Cube (i+1)) (hp : Continuous p) (hp' : ∀ t, Face t → Face (p t))
    (f g : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val)
    (hf : ∀ t u, f (evaluate X (i+1) t u) = evaluate X (i+1) (first b 0 (p t)) u)
    (hg : ∀ t u, g (evaluate X (i+1) t u) = evaluate X (i+1) (p t) u) :
    liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) f =
    liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) g := by
  obtain ⟨F,e,⟨H⟩⟩ := deform hb
  let k := fun s t u => evaluate X (i+1) (H (s,p t)) u
  have hc : Continuous (fun v : I × Cube (i+1) × X.val => k v.1 v.2.1 v.2.2) :=
    (eval_cont X (i+1)).comp
      ((H.continuous.comp (continuous_fst.prodMk (hp.comp continuous_snd.fst))).prodMk
        continuous_snd.snd)
  obtain ⟨G,hG,fac⟩ := disk_desc X (diskSphere X (i+1)).val (i+1) k hc
    (fun _ _ => eval_pt _ _ _ _ (.inl rfl))
    (fun s t j hj u => (Box.eval_base _ _ _).mpr (.inl (H.prop s _ (hp' t ⟨j,hj⟩))))
  have h : f.hom.HomotopicRel g.hom {(diskSphere X (i+1)).val.point} := by
    refine ⟨⟨⟨⟨_,hG⟩,?_,?_⟩,?_⟩⟩
    · intro z
      obtain ⟨t,u,rfl⟩ := eval_surj X (i+1) z
      exact (fac 0 t u).trans ((congrArg (fun v => evaluate X (i+1) v u)
        ((H.apply_zero _).trans (e _))).trans (hf t u).symm)
    · intro z
      obtain ⟨t,u,rfl⟩ := eval_surj X (i+1) z
      exact (fac 1 t u).trans ((congrArg (fun v => evaluate X (i+1) v u)
        (H.apply_one _)).trans (hg t u).symm)
    · rintro s _ (rfl : _ = (diskSphere X (i+1)).val.point)
      exact (G s).point_eq.trans f.point_eq.symm
  exact JointGeometry.StableModels.localized_maps_eq_of_homotopy
    (JointGeometry.StableModels.suspensionSpectrumExtensionHomotopy h.some)
section
open Layout
variable {x : Index n b (i+1)} {y : Index n b i} {X : Spaces.Objects.{0}}

omit [Preadditive CatSp] in
lemma first_eval {a : Layout x} {c : Layout y} {s : Perm n}
    {b' : Fin i → ℝ} (hb : ∀ j, |b' j| ≤ 1)
    {f : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val}
    (hf : NormalSector (X := X) a c s f) (t v : Cube (i+1))
    (hr : radius t = radius v)
    (hd : c.gap ((a.sitesAt t).val ∘ s) = head v / 4)
    (hw : c.vec ((a.sitesAt t).val ∘ s) = shear b' v)
    (u : X.val) :
    f (evaluate X (i+1) t u) = evaluate X (i+1) (first b' 0 v) u := by
  have e : first b' 0 v = coordsAt (start b' v) (shear b' v) (denom v) := by
    simp [first,mix]
  rw [hf,e]
  split
  · rename_i h
    have ht := h.1
    have he := h.2
    rw [spanX,hw,hd] at he
    have r := radius_le_shear hb v
    rw [hr] at ht
    have pos : 0 ≤ head v := by linarith [norm_nonneg (shear b' v)]
    rw [abs_of_nonneg pos] at r
    have hmax : 1/8 ≤ head v := by linarith
    have h1 : clip (start b' v + 1/2) = height t h.1.le := by
      rw [start,min_eq_left r]
      have e' : 2 * radius v - 3/2 + 1/2 = (height t h.1.le : ℝ) := by
        change _ = 2 * radius t - 1
        rw [hr]
        ring
      rw [e']
      exact Set.projIcc_val _ _
    rw [localCoord,hw,hd,coordsAt,h1,denom,max_eq_left hmax,evaluate]
    simp only [Fin.cons_zero,Fin.cons_succ]
  · rename_i h
    symm
    apply (Box.eval_base _ _ _).mpr
    left
    by_contra hface
    obtain ⟨⟨l,_⟩,w⟩ := interior (denom_pos v) hface
    have small := lt_of_lt_of_le w (denom_le v)
    have hd' : 1/8 ≤ head v := by
      unfold start at l
      linarith [min_le_right (radius v) (2*(head v+‖shear b' v‖))]
    apply h
    constructor
    · unfold start at l
      rw [hr]
      linarith [min_le_left (radius v) (2*(head v+‖shear b' v‖))]
    · rw [spanX,hw,hd]
      rwa [denom,max_eq_left hd'] at w
end

section
variable {X : Spaces.Objects.{0}} {J : Type} [Fintype J] [DecidableEq J]

def reindex (π : Perm (i+1)) (neg : Bool) (t : Cube (i+1)) :=
  if neg then Box.reflect 0 (t ∘ π) else t ∘ π

omit [Preadditive CatSp] in
lemma reindex_cont (π : Perm (i+1)) (neg : Bool) : Continuous (reindex π neg) := by
  apply continuous_pi
  intro j
  cases neg <;> simp only [reindex,Bool.false_eq_true,ite_false,ite_true,Box.reflect,Function.comp_apply]
  · fun_prop
  split <;> fun_prop

omit [Preadditive CatSp] in
lemma reindex_face (π : Perm (i+1)) (neg : Bool) (t : Cube (i+1)) (h : Face t) :
    Face (reindex π neg t) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨π.symm k,?_⟩
  cases neg
  · simpa [reindex] using hk
  · simp only [reindex,ite_true,Box.reflect,Function.comp_apply,Equiv.apply_symm_apply]
    split
    · rcases hk with e|e <;> simp [e]
    · exact hk

omit [Preadditive CatSp] in
lemma reindex_radius (π : Perm (i+1)) (neg : Bool) (t : Cube (i+1)) :
    radius t = radius (reindex π neg t) := by
  rw [rad,rad,← π.surjective.pi_norm_comp (off t)]
  congr 1
  have eq (j) : ‖(off t ∘ π) j‖ = ‖off (reindex π neg t) j‖ := by
    cases neg
    · rfl
    · simp only [off,reindex,ite_true,Box.reflect,Function.comp_apply]
      split
      · rw [unitInterval.coe_symm_eq,show 1 - (t (π j) : ℝ) - 1/2 =
          -((t (π j) : ℝ)-1/2) by ring,norm_neg]
      · rfl
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    rw [eq]
    exact norm_le_pi_norm _ j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    rw [← eq]
    exact norm_le_pi_norm _ j

def direction (neg : Bool) : ℤ := if neg then -1 else 1

lemma reindex_degree (B : Box J X)
    (hx : JointGeometry.CWReplacement.Specs.HasCWStructure (F X i).obj)
    (π : Perm (i+1)) (neg : Bool) :
    ∃ g : BasedMap (diskSphere X (i+1)).val (diskSphere X (i+1)).val,
      (∀ t u, g (evaluate X (i+1) t u) = evaluate X (i+1) (reindex π neg t) u) ∧
      liftMap (X := diskSphere X (i+1)) (Y := diskSphere X (i+1)) g =
        (direction neg * (Equiv.Perm.sign π : ℤ)) • 𝟙 (L.obj (F X (i+1))) := by
  let D := diskSphere X (i+1)
  let p := Equiv.sumCongr π (1 : Equiv.Perm J)
  obtain ⟨g,hg⟩ := (B.disk (i+1)).permutation_map p
  have gd := (B.disk (i+1)).permutation_degree (B.disk_negative i hx) p g hg
  have ep : Equiv.Perm.sign p = Equiv.Perm.sign π := by simp [p]
  rw [ep] at gd
  have eg (t : Cube (i+1)) (u : X.val) :
      g (evaluate X (i+1) t u) = evaluate X (i+1) (t ∘ π) u := by
    obtain ⟨z,rfl⟩ := B.quot.surjective u
    exact hg (Sum.elim t z)
  cases neg with
  | false =>
    refine ⟨g,eg,?_⟩
    simpa [direction] using gd
  | true =>
    obtain ⟨r,hr⟩ := (B.disk (i+1)).reflection_map (Sum.inl 0)
    have rd := B.disk_negative i hx r hr
    refine ⟨r.comp g,?_,?_⟩
    · intro t u
      change r (g _) = _
      rw [eg]
      obtain ⟨z,rfl⟩ := B.quot.surjective u
      have e := hr (Sum.elim (t ∘ π) z)
      simp [Box.disk,Function.comp_def,Box.reflect] at e
      exact e
    · rw [← lift_comp (Y := D),gd,rd,Preadditive.comp_neg,Category.comp_id]
      simp [direction]
end

/-- The discrete choice of coordinates needed in one sector. -/
def Presentation {x : Index n b (i+1)} {y : Index n b i} (a : Layout x) (c : Layout y)
    (s : Perm n) (z : ℤ) : Prop :=
  ∃ (π : Perm (i+1)) (neg : Bool) (b' : Fin i → ℝ),
    (∀ j, |b' j| ≤ 1) ∧ direction neg * (Equiv.Perm.sign π : ℤ) = z ∧
    ∀ t : Cube (i+1),
      c.gap ((a.sitesAt t).val ∘ s) = head (reindex π neg t) / 4 ∧
      c.vec ((a.sitesAt t).val ∘ s) = shear b' (reindex π neg t)

lemma normal_of_presentation (hn : 0 < n) (hr : 0 < r)
    (h : ∀ (x : Index n b (i+1)) (y : Index n b i) (a : Layout x) (c : Layout y)
      (p q : List ℕ) (d e : ℕ), x.val = p ++ (d+e+1)::q → y.val = p ++ d::e::q →
      ∀ s : Perm n, Compatible a c s →
        Presentation a c s ((-1:ℤ)^(p.sum+d) * (Equiv.Perm.sign s : ℤ))) :
    NormalDegree n r b i := by
  intro hs X x y a c p q d e hx hy s hc f hf
  obtain ⟨π,neg,b',hb,he,hm⟩ := h x y a c p q d e hx hy s hc
  obtain ⟨Q,hQ,base,fiber⟩ := chart (n*r) (Nat.mul_pos hn hr)
  let B : Box (Fin (n*r)) X := ⟨Q,hQ,base,fiber⟩
  obtain ⟨g,hg,deg⟩ := reindex_degree B (disk_cw _ (Nat.mul_pos hn hr) hs i) π neg
  rw [← he,← deg]
  apply stable_deform (X := X) hb _ (reindex_cont π neg) (reindex_face π neg) f g _ hg
  intro t u
  exact first_eval hb hf t _ (reindex_radius π neg t) (hm t).1 (hm t).2 u

end Pivot
end Incidence
end IndexGeometry.TOP05.JamesWeights.Columns
end

/-! ### Identifying the pivot for a particular shuffle

The old upper anchor belongs to one of the two lower columns. The other
anchor is a moving slot of the upper word. Its position in the ordered list
of movers gives the sign of moving the separation coordinate to the front.
If the old anchor belongs to the right column, exchanging the two anchors
and reflecting the separation coordinate give cancelling signs. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesWeights.Columns.Incidence.Pivot
open Insertion JamesSplittingSpec TriangleSpec Topology
open Tubes Layout Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n i : ℕ} {b : Bool} {x : Index n b (i+1)} {y : Index n b i}
  {a : Layout x} {c : Layout y} {s : Perm n}
lemma sorted_perm {m : ℕ} (f : Fin n → Fin m) (s : Perm n) (hf : Monotone f)
    (hs : Monotone (f ∘ s)) : ∀ j, f (s j) = f j := by
  have le (u : Fin n → Fin m) (p : Perm n) (hu : Monotone u)
      (hp : Monotone (u ∘ p)) (j) : u (p j) ≤ u j := by
    by_contra! lt
    have sub : Finset.Iic j ⊆ (Finset.Iio j).image p := by
      intro k hk
      have h := (hu (Finset.mem_Iic.mp hk)).trans_lt lt
      have l : p.symm k < j := lt_of_not_ge fun he => h.not_ge (by
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hp he)
      exact Finset.mem_image.mpr ⟨_,Finset.mem_Iio.mpr l,p.apply_symm_apply k⟩
    have e := (Finset.card_le_card sub).trans Finset.card_image_le
    simp at e
  intro j
  exact le_antisymm (le f s hf hs j) (by
    simpa [Function.comp_def] using le (f ∘ s) s.symm hs (by simpa [Function.comp_def]) j)

structure Cut (a : Layout x) (c : Layout y) (s : Perm n) where
  left : Fin y.val.length
  right : Fin y.val.length
  next : right.val = left.val+1
  same : ∀ j, a.col (s j) = a.col j
  merge : ∀ j, (a.col j).val =
    if (c.col j).val ≤ left.val then (c.col j).val else (c.col j).val-1
  order : ∀ j k, j < k → c.col j = c.col k → s j < s k

lemma cut_exists {p q : List ℕ} {d e : ℕ}
    (hx : x.val = p ++ (d+e+1)::q) (hy : y.val = p ++ d::e::q)
    (h : Compatible a c s) : ∃ C : Cut a c s, C.left.val = p.length := by
  obtain ⟨p',q',u,v,h1,h2,h3⟩ := adjacent_position a c h
  rw [← prefix_unique p q p' q' d e u v (hx.symm.trans h1) (hy.symm.trans h2)] at h3
  obtain ⟨⟨ρ,hm,_,eq⟩,ho⟩ := h
  have same := sorted_perm a.col s a.sorted (by
    intro j k e
    simp only [Function.comp_apply,eq]
    exact hm (c.sorted e))
  refine ⟨⟨⟨p.length,by simp [hy]⟩,⟨p.length+1,by simp [hy]⟩,rfl,same,?_,ho⟩,rfl⟩
  exact fun j => (congrArg Fin.val (same j)).symm.trans (h3 j)

namespace Cut
variable (C : Cut a c s)
abbrev Lft := c.first C.left
abbrev Rgt := c.first C.right

lemma left_lt : C.Lft < C.Rgt := by
  apply lt_of_not_ge
  intro he
  have h := c.sorted he
  rw [Lft,Rgt,col_first,col_first] at h
  have := C.next
  omega

include C in
lemma coincident (j k) : a.col j = a.col k ↔ c.col j = c.col k ∨
    c.col j = C.left ∧ c.col k = C.right ∨ c.col j = C.right ∧ c.col k = C.left := by
  simp only [Fin.ext_iff,C.merge]
  have := C.next
  split_ifs <;> omega

lemma heads : a.col C.Lft = a.col C.Rgt :=
  (C.coincident _ _).mpr (.inr (.inl ⟨c.col_first _,c.col_first _⟩))

include C in
lemma fixed {j : Fin n} (h : j ∉ Set.range a.moving) :
    j ∉ Set.range c.moving := by
  rw [a.moves] at h
  rw [c.moves]
  rintro ⟨k,l,e⟩
  exact h ⟨k,l,(C.coincident _ _).mpr (.inl e)⟩

lemma moving (j : Fin n) : j ∈ Set.range a.moving ↔ j = C.Rgt ∨ j ∈ Set.range c.moving := by
  constructor
  · intro h
    by_cases hc : j ∈ Set.range c.moving
    · exact .inr hc
    left
    rw [a.moves] at h
    obtain ⟨k,l,e⟩ := h
    have hj : c.first (c.col j) = j := le_antisymm (c.first_le j)
      (le_of_not_gt fun lt => hc ((c.moves j).mpr ⟨_,lt,c.col_first _⟩))
    rcases (C.coincident _ _).mp e with eq|⟨_,eq⟩|⟨eq,he⟩
    · exact (hc ((c.moves j).mpr ⟨_,l,eq⟩)).elim
    · rw [eq] at hj
      exact hj.symm
    · have hle := c.sorted l.le
      rw [eq,he] at hle
      have := C.next
      omega
  · rintro (rfl|h)
    · exact (a.moves _).mpr ⟨_,C.left_lt,C.heads⟩
    · exact by_contra fun hn => C.fixed hn h

lemma lfixed : C.Lft ∉ Set.range a.moving := by
  rw [C.moving]
  exact fun h => h.elim C.left_lt.ne (c.first_fixed _)

lemma first_eq {w : Index n b i} (d : Layout w) {j : Fin n} (h : j ∉ Set.range d.moving) :
    d.first (d.col j) = j :=
  le_antisymm (d.first_le j) (le_of_not_gt fun lt => h ((d.moves j).mpr ⟨_,lt,d.col_first _⟩))

include C in
lemma pre_fixed {j : Fin n} (hj : j ∉ Set.range a.moving) :
    s.symm j ∉ Set.range c.moving := by
  rw [c.moves]
  rintro ⟨k,hk,he⟩
  have l := C.order _ _ hk he
  rw [Equiv.apply_symm_apply] at l
  have e : a.col (s k) = a.col (s (s.symm j)) := by
    rw [C.same,C.same]
    exact (C.coincident _ _).mpr (.inl he)
  rw [Equiv.apply_symm_apply] at e
  exact hj ((a.moves j).mpr ⟨_,l,e⟩)

lemma pre_eq {j : Fin n} (hj : j ∉ Set.range a.moving) :
    s.symm j = j ∨ j = C.Lft ∧ s.symm j = C.Rgt := by
  have e := C.same (s.symm j)
  rw [Equiv.apply_symm_apply] at e
  have l := first_eq c (C.fixed hj)
  have r := first_eq c (C.pre_fixed hj)
  rcases (C.coincident _ _).mp e with h|⟨h,k⟩|⟨h,_⟩
  · left; exact r.symm.trans ((congrArg c.first h.symm).trans l)
  · exact .inr ⟨l.symm.trans (congrArg c.first h),r.symm.trans (congrArg c.first k)⟩
  · exfalso
    exact hj ((C.moving j).mpr (.inl (l.symm.trans (congrArg c.first h))))

def neg : Bool := decide (s C.Rgt = C.Lft)
def adjusted : Perm n := if C.neg then s * Equiv.swap C.Lft C.Rgt else s

lemma neg_iff : C.neg = true ↔ s C.Rgt = C.Lft := by simp [neg]

lemma pos (h : C.neg = false) : s C.Lft = C.Lft := by
  rcases C.pre_eq C.lfixed with he|⟨_,he⟩
  · exact (s.symm_apply_eq.mp he).symm
  · exact (Bool.false_ne_true (h.symm.trans (C.neg_iff.mpr (s.symm_apply_eq.mp he).symm))).elim

lemma adjusted_fixed {j : Fin n} (hj : j ∉ Set.range a.moving) : C.adjusted j = j := by
  by_cases e : j = C.Lft
  · subst j
    cases h : C.neg with
    | false => simp [adjusted,h,C.pos h]
    | true => simp [adjusted,h,C.neg_iff.mp h]
  have ne := not_or.mp (mt (C.moving j).mpr hj)
  have eq := (C.pre_eq hj).resolve_right (fun he => e he.1)
  have hs : s j = j := (s.symm_apply_eq.mp eq).symm
  unfold adjusted
  split <;> simp [Equiv.swap_apply_of_ne_of_ne e ne.1,hs]

lemma adjusted_moving (j : Fin i) : C.adjusted (c.moving j) = s (c.moving j) := by
  have ne (k) : c.moving j ≠ c.first k := fun e => c.first_fixed k ⟨j,e⟩
  unfold adjusted
  split
  · exact congrArg s (Equiv.swap_apply_of_ne_of_ne (ne C.left) (ne C.right))
  · rfl

lemma adjusted_sign : direction C.neg * (Equiv.Perm.sign C.adjusted : ℤ) =
    (Equiv.Perm.sign s : ℤ) := by
  cases h : C.neg <;> simp [adjusted,h,direction,Equiv.Perm.sign_swap C.left_lt.ne]

lemma restrict :
    ∃ τ : Perm (i+1), Equiv.Perm.sign τ = Equiv.Perm.sign C.adjusted ∧
        ∀ j, a.moving (τ j) = C.adjusted (a.moving j) := by
  have inv (j) : C.adjusted j ∈ Set.range a.moving ↔ j ∈ Set.range a.moving := by
    by_cases h : j ∈ Set.range a.moving
    · refine iff_of_true (by_contra fun e => ?_) h
      have eq := C.adjusted.injective (C.adjusted_fixed e)
      exact e (eq.symm ▸ h)
    · rw [C.adjusted_fixed h]
  let : Fintype ↥(Set.range a.moving) := Subtype.fintype _
  let e := Equiv.ofInjective a.moving a.ordered.injective
  let v := C.adjusted.subtypePerm inv
  refine ⟨e.symm.permCongr v,?_,?_⟩
  · rw [Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.sign_subtypePerm _ inv (fun j h => by_contra fun e => h (C.adjusted_fixed e))
  · intro j
    change (e (e.symm (v (e j)))).val = _
    rw [e.apply_symm_apply]
    rfl

lemma pivot_mem : C.Rgt ∈ Set.range a.moving := (C.moving _).mpr (.inl rfl)
def pivot : Fin (i+1) := C.pivot_mem.choose
lemma pivot_eq : a.moving C.pivot = C.Rgt := C.pivot_mem.choose_spec

lemma lower_moving (j : Fin i) : a.moving (C.pivot.succAbove j) = c.moving j := by
  let f := a.moving ∘ C.pivot.succAbove
  have mf := a.ordered.comp (Fin.strictMono_succAbove C.pivot)
  have e (k) : f k ∈ Set.range c.moving := by
    have ne : f k ≠ C.Rgt := by
      rw [← C.pivot_eq]
      exact a.ordered.injective.ne (Fin.succAbove_ne _ _)
    exact ((C.moving _).mp ⟨_,rfl⟩).resolve_left ne
  choose g hg using e
  have mono : StrictMono g := by
    intro j k h
    apply c.ordered.lt_iff_lt.mp
    rw [hg,hg]
    exact mf h
  exact (hg j).symm.trans (congrArg c.moving (congrFun mono.eq_id j))

lemma before (j : Fin n) : j < C.Rgt ↔ c.col j < C.right := by
  constructor
  · intro h
    have e := c.sorted h.le
    rw [Rgt,col_first] at e
    exact e.lt_of_ne fun he => h.not_ge (by simpa [he,Rgt] using c.first_le j)
  · intro h
    exact lt_of_not_ge fun e => h.not_ge (by simpa [Rgt] using c.sorted e)

lemma fiber_size (l : Fin y.val.length) (hl : l < C.right) :
    ((Finset.Iio C.pivot).filter fun j => c.col (a.moving j) = l).card = y.val.get l := by
  have hmem : c.first l ∈ c.group l := by simp [group]
  have size : ((c.group l).erase (c.first l)).card = y.val.get l := by
    rw [Finset.card_erase_of_mem hmem,group,c.sizes]; rfl
  rw [← size]
  refine Finset.card_bij (fun j _ => a.moving j) ?_ (fun _ _ _ _ e => a.ordered.injective e) ?_
  · intro j hj
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hj
    have lt := a.ordered (Finset.mem_Iio.mp h)
    rw [C.pivot_eq] at lt
    have m : a.moving j ∈ Set.range c.moving :=
      ((C.moving _).mp ⟨_,rfl⟩).resolve_left lt.ne
    exact Finset.mem_erase.mpr ⟨fun eq => c.first_fixed l (eq ▸ m),by simp [group,e]⟩
  · intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    have e := (Finset.mem_filter.mp mem).2
    have m : j ∈ Set.range c.moving := by
      by_contra h
      exact ne ((first_eq c h).symm.trans (congrArg c.first e))
    obtain ⟨u,rfl⟩ := (C.moving j).mpr (.inr m)
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (a.ordered.lt_iff_lt.mp (by
      rw [C.pivot_eq,C.before,e]; exact hl)),e⟩,rfl⟩

lemma rank {p q : List ℕ} {d e : ℕ} (hy : y.val = p ++ d::e::q)
    (h : C.left.val = p.length) : C.pivot.val = p.sum + d := by
  have E : (Finset.Iio C.pivot).filter (fun j => c.col (a.moving j) ∈ Finset.Iio C.right) =
      Finset.Iio C.pivot := by
    apply Finset.filter_true_of_mem
    intro j hj
    rw [Finset.mem_Iio,← C.before,← C.pivot_eq]
    exact a.ordered (Finset.mem_Iio.mp hj)
  have en := Finset.sum_card_fiberwise_eq_card_filter (Finset.Iio C.pivot) (Finset.Iio C.right)
    (fun j => c.col (a.moving j))
  rw [E,Fin.card_Iio] at en
  rw [← en,Finset.sum_congr rfl (fun j hj => C.fiber_size j (Finset.mem_Iio.mp hj))]
  let l := p ++ [d]
  have le : C.right.val = l.length := by simp [l,C.next,h]
  have ey : y.val = l ++ e::q := by simp [l,hy]
  have es : ∑ j : Fin l.length, l.get j = l.sum := by
    generalize l = v
    induction v with
    | nil => simp
    | cons t v ih =>
      simp only [List.length_cons,Fin.sum_univ_succ,List.get_cons_zero,List.sum_cons]
      exact congrArg (t+·) ih
  have ep : l.sum = p.sum+d := by simp [l]
  rw [← ep,← es]
  refine Finset.sum_bij (fun j hj => ⟨j.val,by rw [← le]; exact Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩)
    (fun _ _ => Finset.mem_univ _) (fun j _ k _ e => Fin.ext (congrArg (fun z : Fin l.length => z.val) e)) ?_ ?_
  · intro j _
    have e : j.val < C.right.val := by rw [le]; exact j.isLt
    exact ⟨⟨j.val,lt_trans e C.right.isLt⟩,Finset.mem_Iio.mpr e,rfl⟩
  · intro j hj
    have e : j.val < l.length := by rw [← le]; exact Fin.lt_def.mp (Finset.mem_Iio.mp hj)
    apply Option.some.inj
    rw [get_some,get_some]
    exact (congrArg (fun w => w[j.val]?) ey).trans (List.getElem?_append_left e)

def shift (t : Cube (i+1)) := a.displacement (C.adjusted C.Rgt) t
def offset (k : Fin y.val.length) (t : Cube (i+1)) :=
  if k = (if C.neg then C.left else C.right) then C.shift t else 0

lemma offset_eq (k : Fin y.val.length) (t : Cube (i+1)) :
    a.displacement (s (c.first k)) t = C.offset k t := by
  have leftzero : a.displacement C.Lft t = 0 := by
    rw [displacement,dite_eq_right C.lfixed]
  by_cases hk : k = C.left
  · subst k
    change a.displacement (s C.Lft) _ = _
    cases h : C.neg with
    | true => simp [offset,h,shift,adjusted,Lft,Rgt]
    | false => simp [offset,h,C.pos h,leftzero,
        show C.left ≠ C.right by have := C.next; omega]
  by_cases he : k = C.right
  · subst k
    change a.displacement (s C.Rgt) _ = _
    cases h : C.neg with
    | true => simp [offset,h,hk,C.neg_iff.mp h,leftzero]
    | false => simp [offset,h,shift,adjusted]
  have h₁ : c.first k ≠ C.Lft := fun h =>
    hk (by simpa [Lft] using congrArg c.col h)
  have h₂ : c.first k ≠ C.Rgt := fun h =>
    he (by simpa [Rgt] using congrArg c.col h)
  have h : c.first k ∉ Set.range a.moving := by
    rw [C.moving]
    exact fun l => l.elim h₂ (c.first_fixed _)
  have eq := (C.pre_eq h).resolve_right (fun l => h₁ l.1)
  rw [← s.symm_apply_eq.mp eq,displacement,dite_eq_right h]
  cases hn : C.neg <;> simp [offset,hn,hk,he]

lemma lower_base (k : Fin y.val.length) (t : Cube (i+1)) :
    c.base ((a.sitesAt t).val ∘ s) k =
      4 * ((a.col (c.first k)).val : ℝ) + C.offset k t := by
  simp only [base,Function.comp_apply,sitesAt,C.same,C.offset_eq]

lemma disp_bound (a : Layout x) (j : Fin n) (t : Cube (i+1)) :
    -(1/2) ≤ a.displacement j t ∧ a.displacement j t ≤ 1/2 := by
  unfold displacement
  split
  · rename_i h
    constructor <;> linarith [(t h.choose).property.1,(t h.choose).property.2]
  · norm_num

lemma offset_bound (k : Fin y.val.length) (t : Cube (i+1)) :
    -(1/2) ≤ C.offset k t ∧ C.offset k t ≤ 1/2 := by
  unfold offset
  split_ifs <;> first | exact disp_bound a (C.adjusted C.Rgt) t | norm_num

def dist (t : Cube (i+1)) := C.offset C.right t - C.offset C.left t

lemma dist_eq (t : Cube (i+1)) :
    C.dist t = if C.neg then -C.shift t else C.shift t := by
  have ne : C.left ≠ C.right := by have := C.next; omega
  cases h : C.neg <;> simp [dist,offset,h,ne,Ne.symm ne]

lemma lower_gap (t : Cube (i+1)) :
    c.gap ((a.sitesAt t).val ∘ s) = C.dist t / 4 := by
  let z := (a.sitesAt t).val ∘ s
  have hl : C.left < C.right := by have := C.next; omega
  have hd : c.base z C.right - c.base z C.left = C.dist t := by
    unfold z
    rw [C.lower_base,C.lower_base,show a.col (c.first C.right) =
      a.col (c.first C.left) from C.heads.symm,dist]
    ring
  have hd' : C.dist t ≤ 1 := by
    unfold dist
    linarith [C.offset_bound C.left t,C.offset_bound C.right t]
  have he : C.dist t / 4 ≤ 1 := by linarith
  refine le_antisymm (by linarith [c.gap_x z hl]) ?_
  rw [gap,Finset.le_inf'_iff]
  rintro (_|⟨j,k⟩) _
  · exact he
  simp only [test]
  split
  · rename_i h
    change _ ≤ (c.base z (c.col k) - c.base z (c.col j))/4
    have m := a.sorted (show c.first (c.col j) ≤ c.first (c.col k) from
      le_of_not_gt fun l => h.not_ge (by simpa using c.sorted l.le))
    rcases m.eq_or_lt with e|e
    · have ce := (C.coincident _ _).mp e
      simp only [col_first] at ce
      rcases ce with eq|⟨u,v⟩|⟨u,v⟩
      · exact (h.ne eq).elim
      · rw [u,v,hd]
      · rw [u,v] at h; exact (hl.not_ge h.le).elim
    · have d : ((a.col (c.first (c.col j))).val : ℝ)+1 ≤
          (a.col (c.first (c.col k))).val := by exact_mod_cast Fin.lt_def.mp e
      unfold z
      rw [C.lower_base,C.lower_base]
      linarith [C.offset_bound (c.col j) t,C.offset_bound (c.col k) t]
  · split
    · rename_i h
      have l := C.order j k h.2 h.1
      have l' : ((s j).val : ℝ)+1 ≤ (s k).val := by exact_mod_cast Fin.lt_def.mp l
      simp only [Function.comp_apply,(a.normal t).1]
      linarith
    · exact he

def mask (j : Fin i) : ℝ :=
  if c.col (c.moving j) = (if C.neg then C.left else C.right)
  then (if C.neg then -1 else 1) else 0

lemma mask_bound (j : Fin i) : |C.mask j| ≤ 1 := by
  unfold mask
  split_ifs <;> norm_num

lemma offset_mask (j : Fin i) (t : Cube (i+1)) :
    C.offset (c.col (c.moving j)) t = C.mask j * C.dist t := by
  rw [C.dist_eq]
  unfold mask offset
  split_ifs <;> ring

lemma normal_vec (t : Cube (i+1)) (j : Fin i) :
    c.vec ((a.sitesAt t).val ∘ s) j =
      a.displacement (s (c.moving j)) t - C.mask j * C.dist t := by
  have e : a.col (c.first (c.col (c.moving j))) = a.col (c.moving j) :=
    (C.coincident _ _).mpr (.inl (c.col_first _))
  rw [vec,dev,C.lower_base,e,C.offset_mask]
  simp only [Function.comp_apply,sitesAt,C.same]
  ring

lemma disp_move (a : Layout x) (t : Cube (i+1)) (j : Fin (i+1)) :
    a.displacement (a.moving j) t = off t j := by
  have eq := (a.normal t).2.2 j
  change 4 * ((a.col (a.moving j)).val : ℝ) + a.displacement (a.moving j) t = _ at eq
  unfold off
  linarith

lemma coordinate_system :
    ∃ π : Perm (i+1),
      direction C.neg * (Equiv.Perm.sign π : ℤ) =
        (-1:ℤ)^C.pivot.val * (Equiv.Perm.sign s : ℤ) ∧
      (∀ t : Cube (i+1), C.dist t = head (reindex π C.neg t)) ∧
      ∀ (t : Cube (i+1)) (j : Fin i),
        a.displacement (s (c.moving j)) t = rest (reindex π C.neg t) j := by
  obtain ⟨τ,hτ,hmove⟩ := C.restrict
  let π : Perm (i+1) := τ * (C.pivot.cycleRange)⁻¹
  have h0 : a.moving (π 0) = C.adjusted C.Rgt := by
    change a.moving (τ (C.pivot.cycleRange.symm 0)) = _
    rw [Fin.cycleRange_symm_zero,hmove,C.pivot_eq]
  have hj (j : Fin i) : a.moving (π j.succ) = s (c.moving j) := by
    change a.moving (τ (C.pivot.cycleRange.symm j.succ)) = _
    rw [Fin.cycleRange_symm_succ,hmove,C.lower_moving,C.adjusted_moving]
  refine ⟨π,?_,?_,?_⟩
  · have es : Equiv.Perm.sign π = Equiv.Perm.sign C.adjusted * (-1)^C.pivot.val := by
      unfold π
      rw [map_mul,hτ,Equiv.Perm.sign_inv,Fin.sign_cycleRange]
    rw [es,Units.val_mul,Units.val_pow_eq_pow_val,← mul_assoc,C.adjusted_sign,mul_comm]
    rfl
  · intro t
    rw [C.dist_eq,shift,← h0,disp_move]
    cases h : C.neg
    · rfl
    · simp only [head,reindex,ite_true,Box.reflect,off,Function.comp_apply,unitInterval.coe_symm_eq]
      ring
  · intro t j
    rw [← hj,disp_move]
    cases h : C.neg <;> simp [reindex,Box.reflect,off,rest]

lemma presentation : Presentation a c s
    ((-1:ℤ)^C.pivot.val * (Equiv.Perm.sign s : ℤ)) := by
  obtain ⟨π,he,h0,hj⟩ := C.coordinate_system
  refine ⟨π,C.neg,C.mask,C.mask_bound,he,fun t => ⟨?_,?_⟩⟩
  · rw [C.lower_gap,h0]
  · funext j
    rw [C.normal_vec,hj,h0]
    rfl
end Cut

end IndexGeometry.TOP05.JamesWeights.Columns.Incidence.Pivot
namespace IndexGeometry.TOP05.JamesWeights.Columns

theorem incidence : incidenceStatement := by
  apply Incidence.of_normal_degree
  intro _ m hm n b hn i _ _
  apply Incidence.Pivot.normal_of_presentation (by omega) (by omega)
  intro x y a c p q d e hx hy s hc
  obtain ⟨C,hC⟩ := Incidence.Pivot.cut_exists hx hy hc
  have h := C.presentation
  rw [C.rank hy hC] at h
  exact h

end IndexGeometry.TOP05.JamesWeights.Columns


