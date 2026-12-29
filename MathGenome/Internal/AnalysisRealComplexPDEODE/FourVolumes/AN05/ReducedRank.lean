import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ReducedRank
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_IMPLICIT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
noncomputable section
open Filter Topology Set Module
namespace FourVolumes.AN05
namespace RankTest
variable {n d s k : ℕ} {Z Y U : Set (Cn n)} {x : Cn n}

lemma diff {f : Cn n → Cn d} (h : HolomorphicMapOn f U) (a : x ∈ U) :
    DifferentiableAt ℂ f x := (h.smoothOne a).differentiableAt one_ne_zero

lemma transfer (r : ReducedRegularAt Z x d) (e : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ Y) :
    ReducedRegularAt Y x d := by
  obtain ⟨a,U,V,f,g,b,F,G,m,l,p,q⟩ := r
  obtain ⟨W,h,o,w⟩ := mem_nhds_iff.mp e
  have ov := ((holomorphicMapIff G.1).mp G).continuousOn.isOpen_inter_preimage G.1 o
  refine ⟨e.self_of_nhds.mp a,U ∩ W,V ∩ g ⁻¹' W,f,g,⟨b,w⟩,
    (holomorphicMapIff (F.1.inter o)).mpr (((holomorphicMapIff F.1).mp F).mono inter_subset_left),
    (holomorphicMapIff ov).mpr (((holomorphicMapIff G.1).mp G).mono inter_subset_left),?_,?_,?_,
    fun _ hy => q hy.1⟩
  · rintro y ⟨⟨u,v⟩,z⟩
    have t : y ∈ U ∩ Z := ⟨u,(h v).mpr z⟩
    exact ⟨m t,show g (f y) ∈ W from (p t).symm ▸ v⟩
  · exact fun _ hy => ⟨⟨(l hy.1).1,hy.2⟩,(h hy.2).mp (l hy.1).2⟩
  · exact fun _ hy => p ⟨hy.1.1,(h hy.1.2).mpr hy.2⟩

def DenseReg (Z : Set (Cn n)) (d : ℕ) :=
  ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → ∃ᶠ y in 𝓝 x, ReducedRegularAt Z y d

lemma denseTransfer (r : DenseReg Z d) (e : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z ↔ y ∈ Y) :
    DenseReg Y d := by
  filter_upwards [r,e.eventually_nhds] with x a b c
  exact ((a (b.self_of_nhds.mpr c)).and_eventually b.eventually_nhds).mono
    fun _ h => transfer h.1 h.2

lemma outside (h : IsAnalyticSubset U Z) (a : x ∈ U) (b : x ∉ Z) :
    ∀ᶠ y in 𝓝 x, y ∉ Z := by
  obtain ⟨V,o,v,_,m,g,H,E⟩ := h.2.2 x a
  obtain ⟨i,hi⟩ := not_forall.mp (mt (E x v).mpr b)
  have t := ((powerDifferentiable (H i)).differentiableAt (o.mem_nhds v)).continuousAt
  filter_upwards [o.mem_nhds v,t.eventually_ne hi] with y u l z
  exact l ((E y u).mp z i)

lemma denseUnion {V : Set (Cn n)} (h : IsAnalyticSubset U Z) (l : IsAnalyticSubset V Y)
    (a : (0 : Cn n) ∈ U) (b : (0 : Cn n) ∈ V) (p : DenseReg Z d) (q : DenseReg Y d) :
    DenseReg (Z ∪ Y) d := by
  filter_upwards [h.1.mem_nhds a,l.1.mem_nhds b,p.eventually_nhds,q.eventually_nhds]
    with x u v P Q z
  by_cases t : ∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ Y
  · have yx : x ∈ Y := z.elim t.self_of_nhds id
    exact ((Q.self_of_nhds yx).and_eventually t.eventually_nhds).mono fun y hy =>
      transfer hy.1 (hy.2.mono fun _ j => iff_or_self.mpr j)
  · have f : ∃ᶠ y in 𝓝 x, y ∈ Z ∧ y ∉ Y := by
      intro hn
      exact t (hn.mono fun _ r z => Classical.byContradiction fun y => r ⟨z,y⟩)
    apply frequently_iff_forall_eventually_exists_and.mpr
    intro A ha
    obtain ⟨y,⟨yz,yn⟩,yp,yv,ya⟩ :=
      (f.and_eventually (P.and ((l.1.eventually_mem v).and ha.eventually_nhds))).exists
    obtain ⟨w,r,o,c⟩ := ((yp yz).and_eventually
      ((outside l yv yn).eventually_nhds.and ya)).exists
    exact ⟨w,transfer r (o.mono fun _ j => by simp [j]),c⟩

lemma analyticUnion {V : Set (Cn n)} (h : IsAnalyticSubset U Z) (l : IsAnalyticSubset V Y) :
    IsAnalyticSubset (U ∩ V) ((Z ∪ Y) ∩ (U ∩ V)) := by
  refine ⟨h.1.inter l.1,inter_subset_right,?_⟩
  intro a ha
  obtain ⟨A,o,b,c,m,f,F,p⟩ := h.2.2 a ha.1
  obtain ⟨B,u,v,w,k,g,G,q⟩ := l.2.2 a ha.2
  let e := (Fintype.equivFin (Fin m × Fin k)).symm
  have sub : A ∩ B ⊆ U ∩ V := inter_subset_inter c w
  refine ⟨A ∩ B,o.inter u,⟨b,v⟩,sub,_,fun i z => f (e i).1 z * g (e i).2 z,?_,?_⟩
  · intro i
    exact (holomorphicIff (o.inter u)).mpr
      (((powerDifferentiable (F _)).mono inter_subset_left).mul
        ((powerDifferentiable (G _)).mono inter_subset_right))
  intro z hz
  simp only [mem_inter_iff,sub hz,and_true,mem_union,p z hz.1,q z hz.2,mul_eq_zero]
  constructor
  · intro r i
    exact r.imp (fun j => j _) (fun j => j _)
  · intro r
    by_cases t : ∀ i, f i z = 0
    · exact Or.inl t
    obtain ⟨i,hi⟩ := not_forall.mp t
    right
    intro j
    simpa [hi] using r (e.symm (i,j))

lemma finiteDense (C : Expected.connectedRegularRepresentatives)
    (B : Set (OriginGerm n)) (f : B.Finite)
    (h : ∀ T ∈ B, IrreducibleGerm T ∧ GermDimension T d) :
    ∃ S : OriginGerm n, IsLUB B S ∧ ∃ U Z, (0 : Cn n) ∈ U ∧ IsAnalyticSubset U Z ∧
      RepresentsGerm S Z ∧ DenseReg Z d := by
  induction B,f using Set.Finite.induction_on with
  | empty =>
    have H : IsAnalyticSubset (univ : Set (Cn n)) ∅ := by
      refine ⟨isOpen_univ,empty_subset _,fun x _ => ⟨univ,isOpen_univ,mem_univ _,Subset.rfl,
        1,fun _ _ => 1,fun _ => (holomorphicIff isOpen_univ).mpr (differentiableOn_const _),?_⟩⟩
      simp
    exact ⟨⟨⊥,univ,∅,mem_univ _,H,rfl⟩,⟨by simp [upperBounds],fun _ _ =>
      show (⊥ : Germ (𝓝 (0 : Cn n)) Prop) ≤ _ from bot_le⟩,
      univ,∅,mem_univ _,H,rfl,Eventually.of_forall fun _ z => False.elim z⟩
  | @insert T B _ _ ih =>
    obtain ⟨S,L,U,Z,a,H,R,D⟩ := ih fun t ht => h t (mem_insert_of_mem _ ht)
    obtain ⟨i,j⟩ := h T (mem_insert _ _)
    obtain ⟨k,_,K,M⟩ := C T i
    obtain rfl := K.unique j
    obtain ⟨V,Y,b,_,J,Q,_,E,_⟩ := M univ univ_mem
    have DY : DenseReg Y k := Eventually.of_forall fun _ y => mem_closure_iff_frequently.mp (E y)
    have r : ((fun x => x ∈ Z ∪ Y) : Germ (𝓝 (0 : Cn n)) Prop) = S.val ⊔ T.val := by
      rw [← show _ = S.val from R,← show _ = T.val from Q]
      rfl
    have e : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z ∪ Y ↔ y ∈ (Z ∪ Y) ∩ (U ∩ V) :=
      ((H.1.inter J.1).eventually_mem ⟨a,b⟩).mono fun y hy => by simp [hy]
    have A := analyticUnion H J
    have W : ((fun x => x ∈ (Z ∪ Y) ∩ (U ∩ V)) : Germ (𝓝 (0 : Cn n)) Prop) = S.val ⊔ T.val :=
      Eq.trans (Germ.coe_eq.mpr (e.mono fun _ t => propext t.symm)) r
    refine ⟨⟨S.val ⊔ T.val,U ∩ V,_,⟨a,b⟩,A,W⟩,⟨?_,?_⟩,U ∩ V,(Z ∪ Y) ∩ (U ∩ V),⟨a,b⟩,A,W,
      denseTransfer (denseUnion H J a b D DY) e⟩
    · intro t ht
      rcases ht with rfl | ht
      · exact le_sup_right (a := S.val)
      · change t.val ≤ S.val ⊔ T.val
        exact le_trans (show t.val ≤ S.val from L.1 ht) le_sup_left
    · intro t ht
      exact sup_le (show S.val ≤ t.val from L.2 fun _ m => ht (mem_insert_of_mem _ m))
        (show T.val ≤ t.val from ht (mem_insert _ _))

variable {G : Cn n → Cn s}

lemma tangent (H : GeneratesReducedAt Z G x) (z : x ∈ Z)
    (D : DifferentiableAt ℂ G x) {v : Cn n} (hv : fderiv ℂ G x v = 0)
    {h : Cn n → ℂ} (o : IsOpen U) (a : x ∈ U) (F : HolomorphicOn h U)
    (w : ∀ᶠ y in 𝓝 x, y ∈ Z → h y = 0) : fderiv ℂ h x v = 0 := by
  obtain ⟨W,c,b,C,e⟩ := H.2 h U o a F w
  have r := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin s) _ =>
    (((ContinuousLinearMap.proj i : Cn s →L[ℂ] ℂ).hasFDerivAt.comp x
      (diff C b).hasFDerivAt).mul
    ((ContinuousLinearMap.proj i : Cn s →L[ℂ] ℂ).hasFDerivAt.comp x D.hasFDerivAt)))
  rw [(r.congr_of_eventuallyEq (f₁ := h) e).fderiv]
  simp [hv,H.1.self_of_nhds z]

lemma derivLeft {f : Cn k → Cn n} {g : Cn n → Cn k} {a : Cn k}
    (F : DifferentiableAt ℂ f a) (L : DifferentiableAt ℂ g (f a))
    (e : ∀ᶠ t in 𝓝 a, g (f t) = t) :
    Function.LeftInverse (fderiv ℂ g (f a)) (fderiv ℂ f a) := by
  have t := (L.hasFDerivAt.comp a F.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) a).congr_of_eventuallyEq (f₁ := g ∘ f) e)
  exact fun v => DFunLike.congr_fun t v

lemma regularDim (H : GeneratesReducedAt Z G x) (D : DifferentiableAt ℂ G x)
    (R : ReducedRegularAt Z x k) :
    finrank ℂ (LinearMap.ker (fderiv ℂ G x).toLinearMap) = k := by
  obtain ⟨z,A,B,f,g,a,F,L,m,l,p,q⟩ := R
  have b := m (show x ∈ A ∩ Z from ⟨a,z⟩)
  have e : g (f x) = x := p ⟨a,z⟩
  have df := diff F a
  have dg := diff L b
  have inj := (derivLeft dg (by rw [e]; exact df)
    (L.1.eventually_mem b |>.mono fun _ h => q h) (g := f)).injective
  let K := LinearMap.ker (fderiv ℂ G x).toLinearMap
  have sub : ∀ v, fderiv ℂ g (f x) v ∈ K := by
    have E : G ∘ g =ᶠ[𝓝 (f x)] fun _ => 0 := by
      have t := H.1
      rw [← e] at t
      filter_upwards [dg.continuousAt.eventually t,L.1.eventually_mem b] with y h j
      exact h (l j).2
    have T := ((show DifferentiableAt ℂ G (g (f x)) by rw [e]; exact D).hasFDerivAt.comp
      (f x) dg.hasFDerivAt).unique ((hasFDerivAt_const (𝕜 := ℂ) (0 : Cn s) (f x)).congr_of_eventuallyEq E)
    rw [e] at T
    exact fun v => DFunLike.congr_fun T v
  have ret (v : Cn n) (hv : v ∈ K) : fderiv ℂ g (f x) (fderiv ℂ f x v) = v := by
    let W := A ∩ f ⁻¹' B
    have o : IsOpen W := ((holomorphicMapIff F.1).mp F).continuousOn.isOpen_inter_preimage F.1 L.1
    have c : x ∈ W := ⟨a,b⟩
    let h := fun y => g (f y) - y
    have dh : DifferentiableOn ℂ h W := fun y hy =>
      (((diff L hy.2).comp y (diff F hy.1)).sub (differentiableAt_id)).differentiableWithinAt
    have T := (dg.hasFDerivAt.comp x df.hasFDerivAt).sub (hasFDerivAt_id (𝕜 := ℂ) x)
    funext i
    have t := tangent H z D (v := v) hv o c ((holomorphicMapIff o).mpr dh |>.2 i)
      ((F.1.eventually_mem a).mono fun y u j => by simp [h,show g (f y) = y from p ⟨u,j⟩])
    have J := (ContinuousLinearMap.proj i : Cn n →L[ℂ] ℂ).hasFDerivAt.comp x T
    change fderiv ℂ ((ContinuousLinearMap.proj i : Cn n →L[ℂ] ℂ) ∘ ((g ∘ f) - id)) x v = 0 at t
    rw [J.fderiv] at t
    exact sub_eq_zero.mp (show _ - _ = (0 : ℂ) from t)
  have low := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℂ g (f x)).toLinearMap.codRestrict K sub)
    (fun _ _ h => inj (congrArg Subtype.val h))
  have high := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℂ f x).toLinearMap.comp K.subtype)
    (fun u v h => Subtype.ext ((ret u u.property).symm.trans
      ((congrArg (fderiv ℂ g (f x)) h).trans (ret v v.property))))
  simpa [Cn] using le_antisymm high low

lemma openImage {A : Set (Cn n)} {B : Set (Cn d)} {f : Cn n → Cn d} {g : Cn d → Cn n}
    (F : HolomorphicMapOn f A) (L : HolomorphicMapOn g B)
    (m : MapsTo f (A ∩ Z) B) (p : LeftInvOn g f (A ∩ Z))
    (a : x ∈ A) (R : ReducedRegularAt Z x d) :
    ∀ᶠ t in 𝓝 (f x), g t ∈ Z := by
  obtain ⟨z,U,V,u,v,b,H,J,h,j,r,l⟩ := R
  have c := h (show x ∈ U ∩ Z from ⟨b,z⟩)
  have e : v (u x) = x := r ⟨b,z⟩
  let W := V ∩ v ⁻¹' A
  have w : u x ∈ W := ⟨c,show v (u x) ∈ A by rw [e]; exact a⟩
  have o : IsOpen W := ((holomorphicMapIff J.1).mp J).continuousOn.isOpen_inter_preimage J.1 F.1
  have D : HolomorphicMapOn (f ∘ v) W := (holomorphicMapIff o).mpr fun y hy =>
    ((diff F hy.2).comp y (diff J hy.1)).differentiableWithinAt
  have i := derivLeft (diff D w) (g := u ∘ g)
    (by
      simp only [Function.comp_apply,e]
      exact (diff H (by rw [show g (f x) = x from p ⟨a,z⟩]; exact b)).comp _
        (diff L (m ⟨a,z⟩)))
    (by
      filter_upwards [o.mem_nhds w] with y hy
      change u (g (f (v y))) = y
      rw [show g (f (v y)) = v y from p ⟨hy.2,(j hy.1).2⟩]
      exact l hy.1)
  obtain ⟨P,Q,t,_,s,y,_,O,_,M,_,I⟩ := holomorphicInverse D w
    ⟨i.injective,LinearMap.injective_iff_surjective (f := (fderiv ℂ (f ∘ v) (u x)).toLinearMap)
      |>.mp i.injective⟩
  simp only [Function.comp_apply,e] at y
  filter_upwards [O.1.mem_nhds y] with k hk
  have tW := s (M hk)
  have tz := (j tW.1).2
  have eq : g (f (v (t k))) = v (t k) := p ⟨tW.2,tz⟩
  rw [show f (v (t k)) = k from I hk] at eq
  exact eq.symm ▸ tz

lemma restrictMap {f : Cn n → Cn d} {A : Set (Cn n)} (F : HolomorphicMapOn f U)
    (o : IsOpen A) (s : A ⊆ U) : HolomorphicMapOn f A :=
  (holomorphicMapIff o).mpr (((holomorphicMapIff F.1).mp F).mono s)

open Metric in
lemma fillChart {A : Set (Cn n)} {B : Set (Cn d)} {f : Cn n → Cn d} {g : Cn d → Cn n}
    (H : IsAnalyticSubset U Z) (z : x ∈ Z) (D : ∃ᶠ y in 𝓝 x, ReducedRegularAt Z y d)
    (F : HolomorphicMapOn f A) (L : HolomorphicMapOn g B)
    (a : x ∈ A) (b : f x ∈ B)
    (p : ∀ᶠ y in 𝓝 x, y ∈ Z → g (f y) = y)
    (q : ∀ᶠ t in 𝓝 (f x), f (g t) = t) : ReducedRegularAt Z x d := by
  obtain ⟨V,o,v,_,k,h,J,E⟩ := H.2.2 x (H.2.1 z)
  have e := p.self_of_nhds z
  obtain ⟨W,w,u,c⟩ := _root_.mem_nhds_iff.mp (inter_mem (F.1.mem_nhds a) p)
  have T : g (f x) ∈ W ∩ V := by rw [e]; exact ⟨c,v⟩
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (L.1.mem_nhds b)
    (inter_mem ((diff L b).continuousAt.preimage_mem_nhds ((u.inter o).mem_nhds T)) q))
  let P := ball (f x) r
  have O : IsOpen P := isOpen_ball
  have fx : f x ∈ P := mem_ball_self pos
  have G := restrictMap L O (fun _ t => (sub t).1)
  let X := W ∩ f ⁻¹' P
  have fw := restrictMap F u (fun _ t => (w t).1)
  have ox : IsOpen X := ((holomorphicMapIff u).mp fw).continuousOn.isOpen_inter_preimage u O
  have ax : x ∈ X := ⟨c,fx⟩
  have M := restrictMap fw ox inter_subset_left
  have m : MapsTo f (X ∩ Z) P := fun _ t => t.1.2
  have l : LeftInvOn g f (X ∩ Z) := fun _ t => (w t.1.1).2 t.2
  obtain ⟨y,R,Y⟩ := (D.and_eventually (ox.eventually_mem ax)).exists
  obtain ⟨N,ns,no,ny⟩ := _root_.mem_nhds_iff.mp (inter_mem (O.mem_nhds (m ⟨Y,R.1⟩))
    (openImage M G m l Y R))
  refine ⟨z,X,P,f,g,ax,M,G,m,?_,l,fun _ ht => (sub ht).2.2⟩
  intro t ht
  have gv : g t ∈ W ∩ V := (sub ht).2.1
  refine ⟨⟨gv.1,show f (g t) ∈ P by rw [show f (g t) = t from (sub ht).2.2]; exact ht⟩,
    (E _ gv.2).mpr ?_⟩
  intro i
  have hh : HolomorphicOn (h i ∘ g) P := (holomorphicIff O).mpr
    ((powerDifferentiable (J i)).comp ((holomorphicMapIff O).mp G)
      (fun _ hy => (sub hy).2.1.2))
  exact identityOnDomain O (convex_ball (f x) r |>.isConnected ⟨_,fx⟩) hh
    ((holomorphicIff O).mpr (differentiableOn_const 0)) no ⟨_,ny⟩ (fun _ j => (ns j).1)
    (fun _ j => (E _ (sub (ns j).1).2.1.2).mp (ns j).2 i) ht

lemma splitDerivative (A : Cn n →L[ℂ] Cn s)
    (dim : finrank ℂ (LinearMap.ker A.toLinearMap) = d) :
    ∃ (B : Cn s →L[ℂ] Cn n) (P : Cn n →L[ℂ] Cn d) (I : Cn d →L[ℂ] Cn n),
      (∀ y, I (P y) = y - B (A y)) ∧ ∀ t, P (I t) = t := by
  let a := A.toLinearMap
  obtain ⟨r,hr⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨l,hl⟩ := a.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr a.range.subtype_injective)
  let B := (r.comp l).toContinuousLinearMap
  have ba (y : Cn n) : a (B (a y)) = a y := by
    have h : l (a y) = a.rangeRestrict y := DFunLike.congr_fun hl (a.rangeRestrict y)
    change a (r (l (a y))) = _
    rw [h]
    exact congrArg Subtype.val (show a.rangeRestrict (r (a.rangeRestrict y)) =
      a.rangeRestrict y from DFunLike.congr_fun hr _)
  let E : a.ker ≃ₗ[ℂ] Cn d := LinearEquiv.ofFinrankEq _ _ (by simpa [Cn] using dim)
  let p := (LinearMap.id - B.toLinearMap.comp a).codRestrict a.ker
    (fun y => show a (y - B (a y)) = 0 by rw [map_sub,ba,sub_self])
  refine ⟨B,(E.toLinearMap.comp p).toContinuousLinearMap,
    (a.ker.subtype.comp E.symm.toLinearMap).toContinuousLinearMap,?_,?_⟩
  · intro y
    change (E.symm (E (p y))).val = _
    rw [E.symm_apply_apply]
    rfl
  · intro t
    change E (p (E.symm t).val) = t
    have h : p (E.symm t).val = E.symm t := by
      apply Subtype.ext
      change (E.symm t).val - B (a (E.symm t).val) = _
      rw [show a (E.symm t).val = 0 from (E.symm t).property,map_zero,sub_zero]
    rw [h,E.apply_symm_apply]

/-- Straighten a containing manifold by a change of coordinates tangent to the identity. -/
lemma regularOfKernel (H : IsAnalyticSubset U Z) (z : x ∈ Z)
    (D : ∃ᶠ y in 𝓝 x, ReducedRegularAt Z y d) (F : HolomorphicMapOn G U)
    (w : GeneratesReducedAt Z G x)
    (dim : finrank ℂ (LinearMap.ker (fderiv ℂ G x).toLinearMap) = d) :
    ReducedRegularAt Z x d := by
  let A := fderiv ℂ G x
  obtain ⟨B,P,I,ip,pi⟩ := splitDerivative A dim
  let h := fun y => y + B (G y - A y)
  have a := H.2.1 z
  have J : HolomorphicMapOn h U := (holomorphicMapIff H.1).mpr fun y hy =>
    (differentiableAt_id.add (B.differentiableAt.comp y
      ((diff F hy).sub A.differentiableAt))).differentiableWithinAt
  have dh : fderiv ℂ h x = ContinuousLinearMap.id ℂ (Cn n) := by
    have r := (hasFDerivAt_id (𝕜 := ℂ) x).add
      (B.hasFDerivAt.comp x ((diff F a).hasFDerivAt.sub A.hasFDerivAt))
    change fderiv ℂ (id + B ∘ (G - ⇑A)) x = _
    rw [r.fderiv]
    simp [A]
  obtain ⟨V,W,t,b,_,c,L,R,_,_,l,r⟩ := holomorphicInverse J a
    (by rw [dh]; exact Function.bijective_id)
  have eq : ∀ᶠ y in 𝓝 x, y ∈ Z → I (P (h y)) = h y := by
    filter_upwards [w.1] with y hy yz
    have m : h y = I (P y) := by simp [h,hy yz,ip,sub_eq_add_neg]
    rw [m,pi]
  have O := R.1.preimage I.continuous
  have hx : P (h x) ∈ I ⁻¹' W := by
    change I (P (h x)) ∈ W
    rw [eq.self_of_nhds z]
    exact c
  refine fillChart H z D (f := P ∘ h) (g := t ∘ I)
    ((holomorphicMapIff L.1).mpr fun y hy =>
      (P.differentiableAt.comp y (diff L hy)).differentiableWithinAt)
    ((holomorphicMapIff O).mpr fun y hy =>
      ((diff R hy).comp y I.differentiableAt).differentiableWithinAt) b hx ?_ ?_
  · filter_upwards [eq,L.1.mem_nhds b] with y m v yz
    change t (I (P (h y))) = y
    rw [m yz]
    exact l v
  · filter_upwards [O.mem_nhds hx] with y m
    change P (h (t (I y))) = y
    rw [show h (t (I y)) = I y from r m,pi]

lemma rankNullity (G : Cn n → Cn s) (x : Cn n) :
    finrank ℂ (LinearMap.range (fderiv ℂ G x).toLinearMap) +
    finrank ℂ (LinearMap.ker (fderiv ℂ G x).toLinearMap) = n := by
  simpa [Cn] using (fderiv ℂ G x).toLinearMap.finrank_range_add_finrank_ker

end RankTest
open RankTest

theorem reducedRank_conditional (C : Expected.connectedRegularRepresentatives)
    (B : Expected.uniqueBranches) : Expected.reducedRank := by
  intro n d s U Z S G _ H R pure F w
  obtain ⟨f,L,_,_⟩ := (B S).1
  obtain ⟨T,M,V,Y,_,_,Q,D⟩ := finiteDense C _ f
    (fun t ht => ⟨ht.1,pure t ht⟩)
  obtain rfl := L.unique M
  have E := Germ.coe_eq.mp ((show _ = S.val from Q).trans (show _ = S.val from R).symm)
  have K := denseTransfer D (Y := Z) (E.mono fun _ h => Iff.of_eq h)
  filter_upwards [K] with x hx z
  have a := rankNullity G x
  constructor
  · rintro ⟨k,r⟩
    have e := regularDim (w x z) (diff F (H.2.1 z)) r
    obtain ⟨_,A,W,u,v,b,J,I,m,l,p,q⟩ := r
    obtain ⟨y,t,j⟩ := ((hx z).and_eventually (J.1.eventually_mem b)).exists
    have r' : ReducedRegularAt Z y k := ⟨t.1,A,W,u,v,j,J,I,m,l,p,q⟩
    have c := regularDim (w y t.1) (diff F (H.2.1 t.1)) r'
    have g := regularDim (w y t.1) (diff F (H.2.1 t.1)) t
    omega
  · intro rank
    obtain ⟨y,t⟩ := (hx z).exists
    have g := regularDim (w y t.1) (diff F (H.2.1 t.1)) t
    have c := rankNullity G y
    exact ⟨d,regularOfKernel H z (hx z) F (w x z) (by omega)⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«reducedRank» : _root_.«FourVolumes».«AN05».«Expected».«reducedRank» :=
  @_root_.«FourVolumes».«AN05».«reducedRank_conditional» (@_root_.«FourVolumes».«AN05».«connectedRegularRepresentatives») (@_root_.«FourVolumes».«AN05».«uniqueBranches»)
