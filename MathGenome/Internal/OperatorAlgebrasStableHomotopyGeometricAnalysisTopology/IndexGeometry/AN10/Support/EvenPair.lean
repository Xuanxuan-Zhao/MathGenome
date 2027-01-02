import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.EvenPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D04.Sign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Fredholm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics

noncomputable section
namespace IndexGeometry.AN10.EvenPair
open Spec StableData.Spec ExpandedFA.Fredholm ExpandedFA.Compactness D01.Groups.Spec Algebra
universe u v
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} [IsClosed (C : Set (H →L[ℂ] H))]
  {m n : ℕ} {g F : H →L[ℂ] H} {e f : Mat C n}

lemma act_apply (a : Mat C n) (x : Fin n → H) (i : Fin n) :
    act a x i = ∑ j, (a i j).val (x j) := by
  simp [act]

lemma act_mul (a b : Mat C n) (x : Fin n → H) :
    act (a*b) x = act a (act b x) := by
  funext i
  rw [act_apply,act_apply]
  simp_rw [act_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change C.subtype (∑ k, a i k * b k j) (x j) = _
  rw [map_sum,sum_apply]
  rfl

lemma mem (x : Fin n → H) :
    x ∈ sector g e ↔ act e x = x ∧ diag n g x = x := by
  simp [sector, sub_eq_zero]

lemma closed (g : H →L[ℂ] H) (a : Mat C n) :
    IsClosed (sector g a : Set (Fin n → H)) :=
  (act a - 1).isClosed_ker.inter (diag n g - 1).isClosed_ker

instance sectorComplete (g : H →L[ℂ] H) (a : Mat C n) : CompleteSpace (sector g a) :=
  (closed g a).completeSpace_coe

lemma compactRows (T : (Fin n → H) →L[ℂ] (Fin n → H))
    (h : ∀ i, IsCompactOperator ((ContinuousLinearMap.proj i).comp T)) :
    IsCompactOperator T := by
  let s (i : Fin n) := ContinuousLinearMap.single ℂ (fun _ : Fin n => H) i
  have he : T = ∑ i, (s i).comp ((ContinuousLinearMap.proj i).comp T) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact (ContinuousLinearMap.sum_comp_single ℂ (fun _ : Fin n => H) (ContinuousLinearMap.id ℂ (Fin n → H)) (T x)).symm
  rw [he]
  exact (compactOperator (RingHom.id ℂ) (Fin n → H) (Fin n → H)).sum_mem
    (fun i _ => (h i).clm_comp (s i))

structure Data (C : StarSubalgebra ℂ (H →L[ℂ] H)) (g F : H →L[ℂ] H) : Prop where
  commute : ∀ a : C, g * a.val = a.val * g
  odd : g * F = -(F * g)
  square : IsCompactOperator (F ^ 2 - 1 : H →L[ℂ] H)
  comm : ∀ a : C, IsCompactOperator (F * a.val - a.val * F : H →L[ℂ] H)

variable (d : Data C g F)
include d

lemma flip : Data C (-g) F := by
  exact ⟨fun a => by rw [neg_mul,mul_neg,d.commute], by rw [neg_mul,mul_neg,d.odd],
    d.square,d.comm⟩

lemma commute (a : Mat C n) (x : Fin n → H) :
    diag n g (act a x) = act a (diag n g x) := by
  funext i
  change g (act a x i) = _
  rw [act_apply, map_sum, act_apply]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (d.commute (a i j)) (x j)

lemma comm (a : Mat C n) :
    IsCompactOperator (diag n F * act a - act a * diag n F : (Fin n → H) →L[ℂ] (Fin n → H)) := by
  apply compactRows
  intro i
  let K (j : Fin n) := (F * (a i j).val - (a i j).val * F).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) j)
  have he : (ContinuousLinearMap.proj i).comp (diag n F * act a - act a * diag n F) =
      ∑ j, K j := by
    apply ContinuousLinearMap.ext
    intro x
    change F (act a x i) - act a (diag n F x) i = _
    rw [act_apply,map_sum,act_apply,← Finset.sum_sub_distrib,sum_apply]
    rfl
  rw [he]
  exact (compactOperator (RingHom.id ℂ) (Fin n → H) H).sum_mem
    (fun j _ => (d.comm (a i j)).comp_clm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) j))

lemma square (n : ℕ) : IsCompactOperator (diag n F ^ 2 - 1 : (Fin n → H) →L[ℂ] (Fin n → H)) := by
  apply compactRows
  intro i
  rw [pow_two]
  have h := d.square
  rw [pow_two] at h
  exact h.comp_clm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) i)

lemma maps (he : Projection C e) (x : sector g e) :
    act e (diag n F x.val) ∈ sector (-g) e := by
  rw [mem, ← act_mul,he.2, commute (flip d)]
  refine ⟨rfl, congrArg (act e) ?_⟩
  funext i
  have hx : g (x.val i) = x.val i := congrFun ((mem _).mp x.property).2 i
  change -(g (F (x.val i))) = _
  have h : g (F (x.val i)) = -(F (g (x.val i))) := DFunLike.congr_fun d.odd _
  rw [h,hx,neg_neg]
  rfl

def compT (he : Projection C e) : sector g e →L[ℂ] sector (-g) e :=
  ((act e).comp ((diag n F).comp (sector g e).subtypeL)).codRestrict _ (maps d he)

lemma defect (he : Projection C e) (S : sector (-g) e →L[ℂ] sector g e)
    (hs : ∀ x, (S x).val = act e (diag n F x.val)) :
    IsCompactOperator (S.comp (compT d he) - ContinuousLinearMap.id ℂ _ : sector g e →L[ℂ] sector g e) := by
  let K := (act e).comp (((diag n F * act e - act e * diag n F).comp (diag n F)) +
    (diag n F ^ 2 - 1))
  have hk : IsCompactOperator K :=
    (((comm d e).comp_clm (diag n F)).add (square d n)).clm_comp (act e)
  let L := S.comp (compT d he) - ContinuousLinearMap.id ℂ _
  have h : (sector g e).subtypeL.comp L = K.comp (sector g e).subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    change (S (compT d he x)).val - x.val = K x.val
    rw [hs]
    change act e (diag n F (act e (diag n F x.val))) - x.val = _
    simp only [K, pow_two, ContinuousLinearMap.comp_apply, add_apply,
      sub_apply, mul_apply_eq_comp, one_apply_eq_self,
      map_add, map_sub, ← act_mul, he.2, ((mem _).mp x.property).1]
    abel
  have hc : IsCompactOperator ((sector g e).subtypeL.comp L) := h.symm ▸
    hk.comp_clm (sector g e).subtypeL
  exact hc.codRestrict (fun x => (L x).property) (closed g e)

lemma fred (he : Projection C e) : IsFredholm (compT d he) := by
  have aux : ∃ S : sector (-g) e →L[ℂ] sector g e,
      (∀ x, (S x).val = act e (diag n F x.val)) ∧
      IsCompactOperator ((compT d he).comp S - ContinuousLinearMap.id ℂ _ : sector (-g) e →L[ℂ] sector (-g) e) := by
    have aux2 (b : H →L[ℂ] H) (db : Data C b F) (hb : -b = g)
        (T : sector g e →L[ℂ] sector b e) (ht : ∀ x, (T x).val = act e (diag n F x.val)) :
        ∃ S : sector b e →L[ℂ] sector g e, (∀ x, (S x).val = act e (diag n F x.val)) ∧
        IsCompactOperator (T.comp S - ContinuousLinearMap.id ℂ _ : sector b e →L[ℂ] sector b e) := by
      subst g
      exact ⟨compT db he,fun x => rfl,defect db he T ht⟩
    exact aux2 _ (flip d) (neg_neg g) _ (fun x => rfl)
  obtain ⟨S,hs,h⟩ := aux
  exact (Fredholm.atkinson _).mpr ⟨S,(compact_iff_isCompactOperator _).mpr (defect d he S hs),
    (compact_iff_isCompactOperator _).mpr h⟩

def idx (he : Projection C e) := fredholmIndex (compT d he) (fred d he)

omit d in
lemma compareIndex {X Y Z W : Type v}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (T : X →L[ℂ] Y) (U : Z →L[ℂ] W) (ht : IsFredholm T) (hu : IsFredholm U)
    (a : X ≃L[ℂ] Z) (b : Y ≃L[ℂ] W)
    (hk : IsCompactOperator (U.comp a.toContinuousLinearMap - b.toContinuousLinearMap.comp T :
      X →L[ℂ] W)) : fredholmIndex T ht = fredholmIndex U hu := by
  have h := hk.comp_clm a.symm.toContinuousLinearMap
  let V := b.toContinuousLinearMap.comp (T.comp a.symm.toContinuousLinearMap)
  have h' : IsCompactOperator (U - V : Z →L[ℂ] W) := by
    have he : U - V = (U.comp a.toContinuousLinearMap - b.toContinuousLinearMap.comp T).comp
        a.symm.toContinuousLinearMap := by
      ext x
      simp [V]
    rw [he]
    exact h
  obtain ⟨hv,hi⟩ := Fredholm.transportIndex T ht a.symm b
  obtain ⟨hp,hh⟩ := Fredholm.compactPerturbation V hv (U-V)
    ((compact_iff_isCompactOperator _).mpr h')
  have eq := hh.trans hi
  rw [fredholmIndex_eq_native, add_sub_cancel] at eq
  rw [fredholmIndex_eq_native U]
  exact eq.symm

lemma move (a b : Mat C n) (ha : b*a = e) (hb : a*b = f) (x : sector g e) :
    act a x.val ∈ sector g f := by
  obtain ⟨h,k⟩ := (mem _).mp x.property
  rw [mem,← hb,← act_mul,mul_assoc,ha,act_mul,h,commute d,k]
  exact ⟨rfl,rfl⟩

def changeSector (a b : Mat C n) (ha : b*a = e) (hb : a*b = f) :
    sector g e ≃L[ℂ] sector g f where
  toFun x := ⟨act a x.val, move d a b ha hb x⟩
  invFun y := ⟨act b y.val, move d b a hb ha y⟩
  left_inv x := Subtype.ext (show act b (act a x.val) = x.val by
    rw [← act_mul, ha, ((mem _).mp x.property).1])
  right_inv x := Subtype.ext (show act a (act b x.val) = x.val by
    rw [← act_mul, hb, ((mem _).mp x.property).1])
  map_add' x y := Subtype.ext (map_add (act a) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (act a) c x.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma same (he : Projection C e) (hf : Projection C f) (h : Equivalent C e f) :
    idx d he = idx d hf := by
  obtain ⟨a,_,ha,hb⟩ := h
  let A := changeSector d a (star a) ha hb
  let B := changeSector (flip d) a (star a) ha hb
  apply compareIndex _ _ (fred d he) (fred d hf) A B
  let L := (compT d hf).comp A.toContinuousLinearMap - B.toContinuousLinearMap.comp (compT d he)
  have hL : (sector (-g) f).subtypeL.comp L =
      (act f).comp ((diag n F * act a - act a * diag n F).comp (sector g e).subtypeL) := by
    apply ContinuousLinearMap.ext
    intro x
    change act f (diag n F (act a x.val)) - act a (act e (diag n F x.val)) =
      act f (diag n F (act a x.val) - act a (diag n F x.val))
    rw [map_sub, ← act_mul, ← act_mul, show a * e = f * a by rw [← ha, ← hb, mul_assoc]]
  have hc : IsCompactOperator ((sector (-g) f).subtypeL.comp L) := by
    rw [hL]
    exact ((comm d a).comp_clm (sector g e).subtypeL).clm_comp (act f)
  exact hc.codRestrict (fun x => (L x).property) (closed (-g) f)

open StableOperations
omit d
variable (a : Mat C m) (b : Mat C n)

def splitVec : (Fin (m+n) → H) ≃L[ℂ] (Fin m → H) × (Fin n → H) :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin (m+n) => H) finSumFinEquiv).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin m) (Fin n) (fun _ => H))

lemma splitAct (x : Fin (m+n) → H) :
    splitVec (act (B a b) x) = (act a (splitVec x).1, act b (splitVec x).2) := by
  apply Prod.ext
  · funext i
    change act (B a b) x (i.castAdd n) = act a (fun j => x (j.castAdd n)) i
    rw [act_apply,act_apply,← Equiv.sum_comp finSumFinEquiv
      (fun j => (B a b (i.castAdd n) j).val (x j)), Fintype.sum_sum_type]
    simp
  · funext i
    change act (B a b) x (i.natAdd m) = act b (fun j => x (j.natAdd m)) i
    rw [act_apply,act_apply,← Equiv.sum_comp finSumFinEquiv
      (fun j => (B a b (i.natAdd m) j).val (x j)), Fintype.sum_sum_type]
    simp

lemma splitMem (x : Fin (m+n) → H) :
    x ∈ sector g (B a b) ↔ (splitVec x).1 ∈ sector g a ∧ (splitVec x).2 ∈ sector g b := by
  have h (y : Fin (m+n) → H) : y = x ↔ splitVec (m:=m) (n:=n) y = splitVec x :=
    splitVec.injective.eq_iff.symm
  rw [mem,mem,mem,h (act (B a b) x),h (diag (m+n) g x),splitAct]
  have hd : splitVec (diag (m+n) g x) = (diag m g (splitVec x).1, diag n g (splitVec x).2) := rfl
  rw [hd]
  simp only [Prod.ext_iff]
  tauto

def splitSector (g : H →L[ℂ] H) : sector g (B a b) ≃L[ℂ] sector g a × sector g b where
  toFun x := (⟨_, ((splitMem a b _).mp x.property).1⟩,⟨_, ((splitMem a b _).mp x.property).2⟩)
  invFun y := ⟨splitVec.symm (y.1.val,y.2.val), by
    rw [splitMem, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨y.1.property,y.2.property⟩⟩
  left_inv x := Subtype.ext (splitVec.symm_apply_apply x.val)
  right_inv y := by
    have h := splitVec.apply_symm_apply (y.1.val,y.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  map_add' x y := by
    have h := map_add splitVec x.val y.val
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  map_smul' c x := by
    have h := map_smul splitVec c x.val
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

include d
lemma add (ha : Projection C a) (hb : Projection C b) (hab : Projection C (B a b)) :
    idx d hab = idx d ha + idx d hb := by
  obtain ⟨hp,hi⟩ := Fredholm.productIndex _ (fred d ha) _ (fred d hb)
  refine Eq.trans (compareIndex _ _ (fred d hab) hp (splitSector a b g)
    (splitSector a b (-g)) ?_) hi
  rw [sub_eq_zero.mpr (show ((compT d ha).prodMap (compT d hb)).comp
      (splitSector a b g).toContinuousLinearMap =
      (splitSector a b (-g)).toContinuousLinearMap.comp (compT d hab) by
    apply ContinuousLinearMap.ext
    intro x
    have h := (splitAct a b (diag (m+n) F x.val)).symm
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))]
  exact isCompactOperator_zero

open ProjectionNormal

omit d in
lemma nullSector (g : H →L[ℂ] H) (x : sector g (0 : Mat C n)) : x = 0 := by
  apply Subtype.ext
  rw [← ((mem _).mp x.property).1]
  funext i
  rw [act_apply]
  simp

lemma zeroIndex (n : ℕ) : idx d (pz (n:=n) (C:=↥C)) = 0 := by
  unfold idx
  rw [fredholmIndex_eq_native]
  apply LinearMap.index_of_bijective
  exact ⟨fun x y _ => (nullSector _ x).trans (nullSector _ y).symm,
    fun y => ⟨0, (nullSector _ _).trans (nullSector _ y).symm⟩⟩

lemma padIndex (he : Projection C e) (h : n ≤ m) :
    ∃ hp : Projection C (zeroPad C h e), idx d hp = idx d he := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have eq : zeroPad C h e = B e (0 : Mat C k) :=
    (projTheory C).pad_add e k
  rw [eq]
  exact ⟨projB he pz, (add d e 0 he pz _).trans (by rw [zeroIndex,add_zero])⟩

def onV : V C → ℤ :=
  Quot.lift (fun x : Projections C => idx d x.2.property) (by
    rintro x y ⟨N,hx,hy,h⟩
    obtain ⟨px,ix⟩ := padIndex d x.2.property hx
    obtain ⟨py,iy⟩ := padIndex d y.2.property hy
    exact ix.symm.trans ((same d px py h).trans iy))

def onVHom : D01.Groups.V C →+ ℤ where
  toFun := onV d
  map_zero' := by
    rw [← vz (C:=↥C) (n:=0)]
    exact zeroIndex d 0
  map_add' x y := by
    obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep x
    obtain ⟨⟨j,y,hy⟩,rfl⟩ := Quot.exists_rep y
    change onV d (v hx + v hy) = _
    rw [← vadd]
    exact add d x y hx hy (projB hx hy)

omit d

theorem pairing : Spec.pairing.{u,v} := by
  intro A _ _ _ _ H _ _ _ π D ht γ hg
  obtain ⟨⟨E,hE⟩,hs⟩ := Sign.compactCommutators π D ht
  obtain ⟨_,ho,_,_,hsq,_,hc⟩ := (hs E hE).2.2 γ hg
  let C := Triple.Spec.B π
  letI : IsClosed (C : Set (H →L[ℂ] H)) := isClosed_closure
  let F := E (Set.Ioi 0) - E (Set.Iio 0)
  have hd : Data C γ F := by
    refine ⟨?_,ho,hsq,fun a => hc a.val a.property⟩
    have cl : IsClosed {a : H →L[ℂ] H | γ * a = a * γ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    intro a
    apply closure_minimal (s := (π.range : Set (H →L[ℂ] H))) _ cl a.property
    rintro _ ⟨b,rfl⟩
    exact hg.2.2.1 b
  obtain ⟨p,r,h⟩ := D01.Basics.unital.{v}
  obtain ⟨q,hq,j,hj⟩ := h C
  let f := onVHom hd
  let k := GrothendieckAddGroup.lift f
  refine ⟨E,hE,p,r,q,j,k.comp j.toAddMonoidHom,f,k,hq,hj,fun _ => rfl,?_,?_⟩
  · intro x
    exact DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply f) x
  · intro n e he
    exact ⟨compT hd he, fun _ => rfl, fred hd he, rfl⟩

end IndexGeometry.AN10.EvenPair
