import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DivisorSolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PresentedCoherence

noncomputable section
universe u
namespace JointExpansions.AN19.Hypersurface
open CategoryTheory CategoryTheory.Limits TopologicalSpace FourVolumes.AN05
open AnalyticSpec OperatorSpec JetSpec SheafSpec SolutionSpec Filtered DivisorSol
open SymbolSpec CharProof TopCat.Presheaf
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

section
variable {D : Type u} [Ring D] {B : Filtered.Order D}

lemma first_zero (d : ℕ) (L : D →+ ℂ) (s : Ops D)
    (h : ∀ p ∈ s, ∀ a ∈ B.F ((d : ℤ)-p.1), L (a*p.2) = 0)
    (y : ((chain B s).pos 0).M) (hy : y ∈ ((chain B s).pos 0).F d) :
    L ((chain B s).first.f y) = 0 := by
  induction s using List.reverseRecOn with
  | nil => exact map_zero L
  | append_singleton s p ih =>
    revert y
    have step : chain B (s ++ [p]) = extend (chain B s) p := by
      unfold chain
      rw [List.foldl_append]
      rfl
    rw [step]
    intro y hy
    change L ((show D from (chain B s).first.f y.1) + (show D from y.2) * p.2) = 0
    rw [map_add,ih (fun q hq => h q (List.mem_append_left _ hq)) y.1 hy.1,
      h p (by simp) y.2 hy.2,zero_add]

lemma generator_drop (s : Ops D) (G : ℤ → Set D)
    (hg : ∀ k a, a ∈ G k ↔ ∃ b ∈ leftIdeal s, a-b ∈ B.F k)
    (p : ℕ × D) (hp : p ∈ s) (ho : p.2 ∈ B.F p.1) :
    ∀ k : ℤ, ∀ a ∈ G k, p.2*a ∈ G (k+p.1-1) := by
  intro k a ha
  obtain ⟨b,hb,h⟩ := (hg k a).mp ha
  have m : p.2 ∈ leftIdeal s := Submodule.subset_span ⟨⟨p,hp⟩,rfl⟩
  apply (hg _ _).mpr
  refine ⟨p.2*b+(a-b)*p.2,(leftIdeal s).add_mem ((leftIdeal s).smul_mem _ hb)
    ((leftIdeal s).smul_mem _ m),?_⟩
  rw [← sub_sub,← mul_sub]
  by_cases l : k < 0
  · rw [B.low k l _ h,mul_zero,zero_mul,sub_zero]
    exact (B.F _).zero_mem
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt l)
  rw [add_comm]
  exact B.drop _ _ _ _ ho h

lemma iterate {F : ℤ → Set D} {a : D} {d : ℕ}
    (h : ∀ k : ℤ, ∀ b ∈ F k, a*b ∈ F (k+d-1)) (N : ℕ) (k : ℤ) (b : D) (hb : b ∈ F k) :
    a^N*b ∈ F (k+↑(N*d : ℕ)-N) := by
  induction N with
  | zero => simpa
  | succ N ih =>
    rw [pow_succ',mul_assoc,Nat.succ_mul,Nat.cast_add,Nat.cast_succ,
      show k + ((↑(N*d : ℕ) : ℤ)+d) - (↑N+1) = k+↑(N*d : ℕ)-N+d-1 by omega]
    exact h _ _ ih
end

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n : ℕ} (e : coordinateChart A (n+1)) {U : Opens X} (h : U ≤ chartDomain e)
  (x : U) (ζ : Cn (n+1))

include h in
lemma transferChar {F G : ℤ → Set (St O x.val)} (c : ℕ) (m : Monotone G)
    (fg : ∀ k : ℤ, F k ⊆ G (k+c)) (gf : ∀ k : ℤ, G k ⊆ F (k+c))
    (a : characteristic O e U x G ζ) : characteristic O e U x F ζ := by
  intro V v hx d Q q
  let N := 2*c+1
  have z := a V v hx (N*d) ⟨_,powOrder Q N⟩ (by
    intro k b hb
    change atPoint O x.val hx (Q.val ^ N) * b ∈ _
    rw [map_pow]
    apply m _ (fg _ (iterate q N _ b (gf k hb)))
    unfold N
    omega)
  rw [vanish (v.trans h)] at z ⊢
  change symbol O e (N*d) (Q.val^N) _ ζ = 0 at z
  rw [symbolPow (v.trans h) Q (2*c),Pi.pow_apply,Pi.pow_apply] at z
  exact eq_zero_of_pow_eq_zero z

/-- Evaluate an operator germ on the holomorphic stalk. -/
def action (y : X) : St O y →+* AddMonoid.End (OperatorSpec.Germ O y) :=
  (colimit.desc ((OpenNhds.inclusion y).op ⋙ operatorPresheaf O) {
    pt := RingCat.of (AddMonoid.End (OperatorSpec.Germ O y))
    ι := {
      app V := RingCat.ofHom {
        toFun := fun P => P.val ⟨y,V.unop.property⟩
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
      naturality := by intros; rfl } }).hom

lemma action_germ {V : Opens X} {y : X} (hy : y ∈ V) (Q : operators O V) :
    action O y (atPoint O y hy Q) = Q.val ⟨y,hy⟩ := by
  let W : (OpenNhds y)ᵒᵖ := Opposite.op ⟨V,hy⟩
  let f : stalk (operatorPresheaf O) y ⟶ RingCat.of (AddMonoid.End (OperatorSpec.Germ O y)) := RingCat.ofHom (action O y)
  change f (colimit.ι ((OpenNhds.inclusion y).op ⋙ operatorPresheaf O) W Q) = _
  refine (ConcreteCategory.comp_apply (colimit.ι ((OpenNhds.inclusion y).op ⋙ operatorPresheaf O) W) f Q).symm.trans ?_
  change (colimit.ι ((OpenNhds.inclusion y).op ⋙ operatorPresheaf O) W ≫ colimit.desc _ _) Q = _
  rw [colimit.ι_desc]
  rfl

def testAt (h : U ≤ chartDomain e) (d : ℕ) : St O x.val →+ ℂ where
  toFun a := Jets.ev O e x.val (h x.property)
    (action O x.val a (((Jets.E O e x.val (h x.property)).symm (Jets.linearPart ζ)) ^ d))
  map_zero' := by rw [map_zero]; exact map_zero _
  map_add' a b := by rw [map_add]; exact map_add _ _ _

lemma test_germ {V : Opens X} (v : V ≤ chartDomain e) (hx : x.val ∈ V)
    {d : ℕ} (Q : filtration O V d) (h : U ≤ chartDomain e) :
    testAt O e x ζ h d (atPoint O x.val hx Q.val) =
      (d.factorial : ℂ) * symbol O e d Q.val ⟨x.val,hx⟩ ζ := by
  simp only [testAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,action_germ]
  exact Symbols.test O e v Q ⟨x.val,hx⟩ ζ

lemma local_rep {k : ℤ} {a : St O x.val} (ha : localOrder O x.val k a) :
    ∃ (V : Opens X) (_ : V ≤ U) (hx : x.val ∈ V) (Q : filtration O V k),
      atPoint O x.val hx Q.val = a := by
  obtain ⟨W,hw,R,hr,rfl⟩ := ha
  exact ⟨W ⊓ U,inf_le_right,⟨hw,x.property⟩,
    ⟨OperatorSpec.restrictOp O (W.infLELeft U) R,fun y => hr (W.infLELeft U y)⟩,
    (operatorPresheaf O).germ_res_apply (W.infLELeft U) x.val _ R⟩

lemma lower_zero (h : U ≤ chartDomain e) (d : ℕ) {a : St O x.val}
    (ha : localOrder O x.val (d-1 : ℤ) a) : testAt O e x ζ h d a = 0 := by
  obtain ⟨V,v,hx,Q,rfl⟩ := local_rep O x ha
  let R : filtration O V d := ⟨Q.val,fun y => below_mono (by omega) (Q.property y)⟩
  rw [test_germ O e x ζ (v.trans h) hx R h,
    (Symbols.symKernel O e (v.trans h) R).mpr Q.property,Pi.zero_apply,Pi.zero_apply,mul_zero]

lemma product_zero (h : U ≤ chartDomain e) (d j : ℕ) (R : filtration O U j)
    (hr : symbol O e j R.val x ζ = 0) (a : St O x.val)
    (ha : localOrder O x.val ((d : ℤ)-j) a) :
    testAt O e x ζ h d (a * atPoint O x.val x.property R.val) = 0 := by
  by_cases lt : d < j
  · rw [(orderAt O x.val).low _ (by omega : (d : ℤ)-j < 0) a ha,zero_mul,map_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt lt)
  rw [Nat.cast_add,add_sub_cancel_right] at ha
  obtain ⟨V,v,hx,Q,rfl⟩ := local_rep O x ha
  let S : filtration O V j := cut v R
  have eq : atPoint O x.val hx S.val = atPoint O x.val x.property R.val :=
    (operatorPresheaf O).germ_res_apply (homOfLE v) x.val hx R.val
  let T : filtration O V (↑(k+j : ℕ)) :=
    ⟨Q.val*S.val,by rw [Nat.cast_add]; exact filtration_mul O Q.property S.property⟩
  have z : symbol O e j S.val ⟨x.val,hx⟩ ζ = 0 :=
    (congrFun (Symbols.symRes O e h V (homOfLE v) R ⟨x.val,hx⟩) ζ).trans hr
  rw [← eq,← map_mul,test_germ O e x ζ (v.trans h) hx T h]
  change _ * symbol O e (k+j) (Q.val*S.val) _ ζ = _
  rw [Symbols.symMul O e (v.trans h) Q S,Pi.mul_apply,Pi.mul_apply,z,mul_zero,mul_zero]

variable (Z : filtration O U 0) (P : Fin n → filtration O U 1)
section
variable {Y : TopCat.{u}} {R : Rings Y} {L M N : Modules R}
lemma stalkPresentation (f : L ⟶ M) (g : M ⟶ N) [Epi g] (z : f ≫ g = 0)
    (ex : (ShortComplex.mk f g z).Exact) (y : Y) :
    Function.Surjective ((stalkF R y).map g) ∧
    ∀ a, (stalkF R y).map g a = 0 ↔ ∃ b, (stalkF R y).map f b = a := by
  let := Solution.underlying_colimits R
  constructor
  · have ep : Epi ((SheafOfModules.toSheaf R).map g) := by infer_instance
    rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,locally_surjective_iff_surjective_on_stalks] at ep
    exact ep y
  rw [← ShortComplex.exact_map_iff_of_faithful _ (SheafOfModules.toSheaf R),
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact] at ex
  have H := ex y
  rw [ShortComplex.ab_exact_iff] at H
  intro a
  refine ⟨H a,?_⟩
  rintro ⟨b,rfl⟩
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,z]
  change (stalkFunctor _ y).map ((SheafOfModules.toSheaf R).map (0 : L ⟶ N)).hom b = 0
  rw [Functor.map_zero,show (0 : (SheafOfModules.toSheaf R).obj L ⟶ (SheafOfModules.toSheaf R).obj N).hom = 0 from rfl,Functor.map_zero]
  rfl
end

/-- Identify the actual cokernel on the open subspace with the cyclic
presentation used to test characteristic support. -/
lemma stalk_quotient (B : Filtered.Order (St O x.val))
    (res : resolution B (Divisor.generators O U Z P x)) :
    let F := stalkF (ringOn (operatorSheaf O) U) x
    let q := F.map (cokernel.π (relMap O U Z P))
    Function.Surjective q ∧ ∀ a, q a = 0 ↔
      unitEquiv (operatorSheaf O) x a ∈ leftIdeal (Divisor.generators O U Z P x) := by
  let R := operatorSheaf O
  let F := stalkF (ringOn R U) x
  let r := fun i => right R U (ops O U Z P i)
  have H := stalkPresentation _ _ _ (Rows.aug_exact r (indices n) (relMap O U Z P)
    (presentation_iff O U Z P)) x
  let : F.Additive := by
    constructor
    intro M N f g
    change (stalkFunctor _ x).map ((SheafOfModules.toSheaf _).map (f+g)).hom = _
    rw [show ((SheafOfModules.toSheaf _).map (f+g)).hom = ((SheafOfModules.toSheaf _).map f).hom + ((SheafOfModules.toSheaf _).map g).hom from rfl,Functor.map_add]
    rfl
  obtain ⟨m⟩ := Rows.models_build F (unitEquiv R x) r (germs R U (ops O U Z P) order x)
    (fun i => unit_right R x (ops O U Z P i)) B (indices n)
  have eq : (indices n).map (germs R U (ops O U Z P) order x) =
      Divisor.generators O U Z P x := by
    simp only [indices,List.map_cons,List.map_map,Divisor.generators]
    congr 1
  rw [eq] at m
  refine ⟨H.1,fun a => ?_⟩
  rw [H.2,← res.2.2.2.2.1]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(m.first b).symm⟩
  rintro ⟨b,hb⟩
  refine ⟨(m.b 0).symm b,(unitEquiv R x).injective ?_⟩
  rw [m.first,AddEquiv.apply_symm_apply]
  exact hb


lemma char_iff (h : U ≤ chartDomain e)
    (sz : ∀ y ξ, symbol O e 0 Z.val y ξ = e.val y.val 0)
    (sp : ∀ j y ξ, symbol O e 1 (P j).val y ξ = ξ j.succ)
    (B : Filtered.Order (St O x.val))
    (ord : ∀ k a, a ∈ B.F k ↔ localOrder O x.val k a)
    (res : resolution B (Divisor.generators O U Z P x)) :
    characteristic O e U x (induced O U Z P x) ζ ↔
      e.val x.val 0 = 0 ∧ ∃ c : ℂ, ζ = Pi.single 0 c := by
  let s := Divisor.generators O U Z P x
  let G := induced O U Z P x
  have hg : ∀ k a, a ∈ G k ↔ ∃ b ∈ leftIdeal s, a-b ∈ B.F k := by
    intro k a
    simp only [G,induced,Set.mem_ofPred_eq,ord,s]
  constructor
  · intro H
    have kill (j : ℕ) (Q : filtration O U j)
        (m : (j,atPoint O x.val x.property Q.val) ∈ s) :
        symbol O e j Q.val x ζ = 0 := by
      apply (vanish h x ζ Q).mp
      exact H U le_rfl x.property j Q (generator_drop (B := B) s G hg (j,atPoint O x.val x.property Q.val) m
        ((ord _ _).mpr ⟨U,x.property,Q.val,Q.property,rfl⟩))
    refine ⟨(sz x ζ).symm.trans (kill 0 Z List.mem_cons_self),ζ 0,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
      exact (sp j x ζ).symm.trans (kill 1 (P j) (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)))
  rintro ⟨hz,c,hc⟩ V v hx d Q ann
  have one : (1 : St O x.val) ∈ G 0 :=
    (hg _ _).mpr ⟨0,(leftIdeal s).zero_mem,by rw [sub_zero]; exact B.unit⟩
  have hd := ann 0 1 one
  rw [mul_one,zero_add] at hd
  obtain ⟨b,hb,low⟩ := (hg _ _).mp hd
  change atPoint O x.val hx Q.val - b ∈ B.F ((d : ℤ)-1) at low
  have ha := (ord d (atPoint O x.val hx Q.val)).mpr ⟨V,hx,Q.val,Q.property,rfl⟩
  have bd : b ∈ B.F d := by
    have t := (B.F d).sub_mem ha (B.mono (by omega : (d:ℤ)-1 ≤ d) low)
    rwa [sub_sub_cancel] at t
  obtain ⟨_,_,_,_,_,_,_,_,_,strict,_⟩ := res
  obtain ⟨y,hy,eq⟩ := strict d b bd hb
  have z : testAt O e x ζ h d b = 0 := by
    rw [← eq]
    refine first_zero (B := B) d _ s ?_ y hy
    intro p hp a ha'
    rcases List.mem_cons.mp hp with rfl | hp
    · exact product_zero O e x ζ h d 0 Z ((sz x ζ).trans hz) a ((ord _ _).mp ha')
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact product_zero O e x ζ h d 1 (P j) ((sp j x ζ).trans (by
      rw [hc,Pi.single_eq_of_ne (Fin.succ_ne_zero j)])) a ((ord _ _).mp ha')
  have l := lower_zero O e x ζ h d ((ord _ _).mp low)
  change testAt O e x ζ h d (atPoint O x.val hx Q.val - b) = 0 at l
  rw [map_sub,z,sub_zero,test_germ O e x ζ (v.trans h) hx Q h] at l
  exact (vanish (v.trans h) _ ζ Q).mpr ((mul_eq_zero.mp l).resolve_left (Symbols.facNZ d))

theorem divisor : expected.{u} := by
  intro X A O n e U h
  obtain ⟨z,Z,P,hz,hm,sz,hp,_,_,H⟩ := Divisor.divisorResolution O e U h
  have der := fun j => (hp j).1
  refine ⟨z,Z,P,hz,hm,der,?_,DivisorSol.solution O e U h z Z P hz hm der⟩
  intro x ζ
  obtain ⟨B,ord,_,res,_⟩ := H x
  refine ⟨char_iff O e x ζ Z P h sz (fun j => (hp j).2) B ord res,?_⟩
  rintro F ⟨m,c,t⟩
  have mg : Monotone (induced O U Z P x) := by
    rintro k l kl a ⟨b,hb,ha⟩
    exact ⟨b,hb,(ord _ _).mp (B.mono kl ((ord _ _).mpr ha))⟩
  exact ⟨transferChar O e h x ζ c m (fun k => (t k).1) (fun k => (t k).2),
    transferChar O e h x ζ c mg (fun k => (t k).2) (fun k => (t k).1)⟩

end JointExpansions.AN19.Hypersurface
