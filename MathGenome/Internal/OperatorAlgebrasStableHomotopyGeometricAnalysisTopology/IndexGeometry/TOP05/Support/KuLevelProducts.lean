import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuLevelProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelSigns
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
open CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.KuLevelProducts
open BottDiagonalMapSpec BottDiagonalProductSpec ConnectiveSpec ConfigurationSpec PermutationSpec
open OrthogonalSpec IndexGeometry.TOP05.Convolution KuLevelProductsSpec
open KuStableProduct (B Cube up up_apply paired paired_congr stepEquiv)
open private jl jr sp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DiagonalRing
set_option maxHeartbeats 1000000
variable (M : Model) {l r p q i j : ℕ}

abbrev U (x : B p l) := up M.a M.v x

lemma susp (x : B p l) (h : l ≤ p) (hp : 0 < p) :
    coeff M (l+1) (p+1) (U M x) (by omega) = coeff M l p x h := by
  match p with
  | 0 => omega
  | 1 => rfl
  | n+2 => exact KuLevelSigns.suspension M l n h x

lemma stage {z : PiK M.a M.v i} {x : B (i+2) 2} (h : Stage M.a M.v i x z) :
    coeff M 2 (i+2) x (by omega) = M.c i z := by
  refine (KuLevelSigns.coefficient M (l := 2) (n := i) (d := i) (by omega) rfl x).trans ?_
  apply congrArg (M.c i)
  apply (ConnectiveK.stage_unique M.a M.v i x).unique _ h
  unfold cls
  exact ⟨_,(cast_heq _ x).symm,rfl⟩

lemma lift {z : PiK M.a M.v i} {x : Rep i} (h : Lift M.a M.v i x z) :
    coeff M 1 (i+1) x (by omega) = M.c i z := by
  obtain ⟨b,hb,e⟩ := h
  rw [← susp M x _ (by omega), show U M x = b from GenLoop.ext _ _ fun w => (e w).symm]
  exact stage M hb

lemma parity (x : B q r) (k : r ≤ q) (hq : 0 < q) :
    (-1 : ℤ)^q * coeff M r q x k = (-1 : ℤ)^r * coeff M r q x k := by
  have hr : coeff M r q x k ∈ Set.range (M.c (q-r)) := by
    match q with
    | 0 => omega
    | 1 =>
      rw [← susp M x k hq,coeff,KuLevelSigns.coefficient M _ (show 1-r+(r+1) = 0+2 by omega)]
      exact ⟨_,rfl⟩
    | n+2 => exact ⟨_,rfl⟩
  rcases ((M.coeff _).2 _).mp hr with e|e
  · rw [show (-1 : ℤ)^q = (-1 : ℤ)^r by
          calc
            _ = (-1 : ℤ)^(q-r+r) := by rw [Nat.sub_add_cancel k]
            _ = _ := by rw [pow_add,e.neg_one_pow,one_mul]]
  · simp [e]

def cut (p q : ℕ) : KuStableProduct.Cut (p+q) p q where
  l w i := w (Fin.castAdd q i)
  r w i := w (Fin.natAdd p i)
  cl := continuous_pi fun _ => continuous_apply _
  cr := continuous_pi fun _ => continuous_apply _
  cover := fun w => KuStableProduct.bd_split w

def mul (x : B p l) (y : B q r) := paired M.m.toPairing (cut p q) x y

lemma mul_apply (x : B p l) (y : B q r) (u : Cube p) (v : Cube q) :
    mul M x y (Fin.append u v) = M.m.pair l r (x u) (y v) := by
  change M.m.pair l r (x fun i => Fin.append u v (Fin.castAdd q i))
    (y fun i => Fin.append u v (Fin.natAdd p i)) = _
  simp only [Fin.append_left,Fin.append_right]

lemma split (w : Cube (p+q)) : ∃ u : Cube p, ∃ v : Cube q, w = Fin.append u v :=
  ⟨_,_,Fin.append_castAdd_natAdd.symm⟩

lemma hom (x y : B p l) (h : l ≤ p) (hp : 2 ≤ p) (e : GenLoop.Homotopic x y) :
    coeff M l p x h = coeff M l p y h := by
  obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2,by omega⟩
  have aux {a b : ℕ} (ha : l=a) (hb : n=b) :
      Quotient.mk' (cast (congrArg₂ (fun i j => ↥(B (j+2) i)) ha hb) x) =
      (Quotient.mk' (cast (congrArg₂ (fun i j => ↥(B (j+2) i)) ha hb) y) :
        HomotopyGroup.Pi (b+2) (level a) (level a).point) := by
    subst a b
    exact Quotient.sound e
  unfold coeff KuLevelSignsSpec.C cls
  dsimp only
  congr 3
  apply aux <;> simp only [excessDegree,tailStart] <;> omega

lemma blockSign (a : Equiv.Perm (Fin p)) (b : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (DiagonalSpec.block a b) = a.sign * b.sign := by
  exact (Equiv.Perm.sign_permCongr finSumFinEquiv (Equiv.Perm.sumCongr a b)).trans
    (Equiv.Perm.sign_sumCongr a b)

lemma domainCast (hp : p = q) (hl : l = r) (k : 2 ≤ q)
    (s : Equiv.Perm (Fin q)) (x : B p l) (y : B q r) (h : l ≤ p)
    (e : ∀ w : Cube q, M.a (permutation (finCongr hl)) (x (w ∘ Fin.cast hp)) =
      y (w ∘ s)) :
    coeff M l p x h = (s.sign : ℤ) * coeff M r q y (by omega) := by
  subst p l
  obtain ⟨n,rfl⟩ : ∃ n, q = n+2 := ⟨q-2,by omega⟩
  apply KuLevelSigns.domain M r n h s y x
  intro w
  have H := e w
  change (diagram M.a).act (permutation (Equiv.refl _)) (x w) = _ at H
  erw [Diagonal.permId,M.v.identity] at H
  exact H

lemma slide (hl : l = r) (k : 0 < p+q)
    (x : B (p+1+q) l) (y : B (p+q+1) r) (h : l ≤ p+1+q)
    (e : ∀ (u : Cube p) (v : Cube q) (s : I),
      M.a (permutation (finCongr hl)) (x (Fin.append (Fin.snoc u s) v)) =
      y (Fin.snoc (Fin.append u v) s)) :
    coeff M l (p+1+q) x h = (-1 : ℤ)^q * coeff M r (p+q+1) y (by omega) := by
  let a : Equiv.Perm (Fin (p+(q+1))) := DiagonalSpec.block (Equiv.refl (Fin p)) (finRotate (q+1))
  have ha : (a.sign : ℤ) = (-1 : ℤ)^q := by simp [a,blockSign]
  rw [← ha]
  refine domainCast M (Nat.succ_add_eq_add_succ p q) hl (by omega) a x y h ?_
  intro w
  obtain ⟨u,z,rfl⟩ := split (p := p) (q := q+1) w
  cases z using Fin.consCases with
  | cons s v =>
    have H := e u v s
    rw [Fin.append_left_snoc,← Fin.append_snoc] at H
    refine H.trans (congrArg y ?_)
    funext i
    change Fin.append u (Fin.snoc v s) i = Fin.append u (Fin.cons s v) (a i)
    cases i using Fin.addCases with
    | left i => simp [a]
    | right i => simp [a,Fin.snoc_eq_cons_rotate]

lemma base (x : Rep i) (y : Rep j) :
    coeff M 2 (i+1+(j+1)) (mul M x y) (by omega) =
    (-1 : ℤ)^(1*1) * coeff M 1 (i+1) x (by omega) * coeff M 1 (j+1) y (by omega) := by
  obtain ⟨a,ha,_⟩ := M.unique i x
  obtain ⟨b,hb,_⟩ := M.unique j y
  obtain ⟨z,c,hc,eq,hz⟩ := M.product i j x y a b ha hb
  have hs := slide M (p := i) (q := j+1) (l := 2) (r := 2) rfl (by omega)
    (mul M x y) z (by omega) (by
      intro u v s
      cases v using Fin.snocCases with
      | snoc v t =>
        change (diagram M.a).act (permutation (Equiv.refl _)) _ = _
        erw [Diagonal.permId,M.v.identity,mul_apply,Fin.append_snoc,hz]
        simp only [Fin.append_left,Fin.append_right])
  erw [hs,stage M hc,eq,← lift M ha,← lift M hb]
  have H := parity M y (by omega) (by omega)
  rw [mul_left_comm,H]
  ring

abbrev shift (l r : ℕ) :=
  (finCongr (Nat.succ_add_eq_add_succ l r)).permCongr
    (DiagonalSpec.block (finRotate (l+1)) (Equiv.refl (Fin r)))

lemma shiftL (i : Fin l) :
    shift l r (Fin.castAdd (r+1) i) = (Fin.castAdd r i).succ := by
  change Fin.cast (Nat.succ_add_eq_add_succ l r) (DiagonalSpec.block (finRotate (l+1)) (Equiv.refl (Fin r))
    (Fin.castAdd r i.castSucc)) = _
  rw [Diagonal.bl,show finRotate (l+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
  rfl

lemma shiftZ : shift l r (Fin.natAdd l (0 : Fin (r+1))) = 0 := by
  change Fin.cast (Nat.succ_add_eq_add_succ l r) (DiagonalSpec.block (finRotate (l+1)) (Equiv.refl (Fin r))
    (Fin.castAdd r (Fin.last l))) = _
  rw [Diagonal.bl,finRotate_last]
  rfl

lemma shiftR (i : Fin r) :
    shift l r (Fin.natAdd l i.succ) = (Fin.natAdd l i).succ := by
  have h : Fin.cast (Nat.succ_add_eq_add_succ l r).symm (Fin.natAdd l i.succ) =
      Fin.natAdd (l+1) i := by ext; simp; omega
  change Fin.cast (Nat.succ_add_eq_add_succ l r) (DiagonalSpec.block (finRotate (l+1))
    (Equiv.refl (Fin r)) (Fin.cast (Nat.succ_add_eq_add_succ l r).symm (Fin.natAdd l i.succ))) = _
  rw [h,Diagonal.br]
  ext
  simp
  omega

lemma rightStep (t : I) :
    compose (permutation (shift l r)) (directSum (unit l) (circle r t)) =
      circle (l+r) t := by
  unfold circle
  split
  · apply jext
    intro u
    obtain ⟨x,y,rfl⟩ := decomp (a := l) (b := r) u
    refine ⟨_,?_,sSome (standard (l+r) _) _⟩
    refine ((sUnit x).ds (sSome (standard r _) y)).comp (sp _ _ _ ?_)
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [jl,shiftL]
      simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,jl]
    | right i =>
      rw [jr]
      cases i using Fin.cases with
      | zero =>
        rw [shiftZ]
        simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner]
      | succ i =>
        rw [shiftR]
        simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,jr]
  · rw [dsInfR,compose_infty]

lemma leftStep (t : I) :
    compose (permutation (finCongr (Nat.succ_add_eq_add_succ l r)))
      (directSum (circle l t) (unit r)) = circle (l+r) t := by
  unfold circle
  split
  · apply jext
    intro u
    obtain ⟨x,y,rfl⟩ := decomp (a := l) (b := r) u
    refine ⟨_,?_,sSome (standard (l+r) _) _⟩
    refine ((sSome (standard l _) x).ds (sUnit y)).comp (sp _ _ _ ?_)
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [jl]
      cases i using Fin.cases with
      | zero =>
        rw [show finCongr (Nat.succ_add_eq_add_succ l r) (Fin.castAdd r 0) = 0 from rfl]
        simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner]
      | succ i =>
        rw [show finCongr (Nat.succ_add_eq_add_succ l r) (Fin.castAdd r i.succ) =
          (Fin.castAdd r i).succ from rfl]
        simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,jl]
    | right i =>
      rw [jr,show finCongr (Nat.succ_add_eq_add_succ l r) (Fin.natAdd (l+1) i) =
          (Fin.natAdd l i).succ by ext; simp; omega]
      simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,jr]
  · rw [dsInfL,compose_infty]

lemma pairL (x : level l) (y : level r) (t : I) :
    M.a (permutation (finCongr (Nat.succ_add_eq_add_succ l r)))
      (M.m.pair (l+1) r (M.a (circle l t) x) y) =
      M.a (circle (l+r) t) (M.m.pair l r x y) := by
  have H := M.m.nat (circle l t) (unit r) x y
  erw [M.v.identity] at H
  erw [H,← leftStep (l := l) (r := r)]
  exact (M.v.composition _ _ _).symm

lemma pairR (x : level l) (y : level r) (t : I) :
    M.a (permutation (shift l r))
      (M.m.pair l (r+1) x (M.a (circle r t) y)) =
      M.a (circle (l+r) t) (M.m.pair l r x y) := by
  have H := M.m.nat (unit l) (circle r t) x y
  erw [M.v.identity] at H
  erw [H,← rightStep (l := l) (r := r)]
  exact (M.v.composition _ _ _).symm

lemma right (x : B p l) (y : B q r) (h : l ≤ p) (k : r ≤ q) (hp : 0 < p) :
    coeff M (l+r) (p+q) (mul M x y) (by omega) =
      (-1 : ℤ)^l * coeff M (l+(r+1)) (p+(q+1)) (mul M x (U M y)) (by omega) := by
  have H : ((shift l r).sign : ℤ) = (-1 : ℤ)^l := by
    simp [shift,Equiv.Perm.sign_permCongr,blockSign]
  rw [← susp M (mul M x y) _ (by omega),← H]
  have aux {d a : ℕ} (hd : 2 ≤ d) (ha : a ≤ d) (s : Equiv.Perm (Fin a))
      (b c : B d a) (e : ∀ w, c w = M.a (permutation s) (b w)) :
      coeff M a d c ha = (s.sign : ℤ) * coeff M a d b ha := by
    obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
    exact KuLevelSigns.target M a m ha s b c e
  refine aux (d := p+q+1) (by omega) (by omega) (shift l r) _ _ ?_
  intro w
  cases w using Fin.snocCases with
  | snoc w t =>
    obtain ⟨u,v,rfl⟩ := split (p := p) (q := q) w
    unfold U
    erw [up_apply,mul_apply,← Fin.append_snoc,mul_apply,up_apply,pairR]

lemma left (x : B p l) (y : B q r) (h : l ≤ p) (k : r ≤ q) (hp : 0 < p) :
    coeff M (l+1+r) (p+1+q) (mul M (U M x) y) (by omega) =
      (-1 : ℤ)^q * coeff M (l+r) (p+q) (mul M x y) (by omega) := by
  rw [← susp M (mul M x y) _ (by omega)]
  refine slide M (Nat.succ_add_eq_add_succ l r) (by omega) _ _ _ ?_
  intro u v s
  unfold U
  rw [mul_apply,up_apply,up_apply,mul_apply,pairL]

def Good (x : B p l) (y : B q r) (h : l ≤ p) (k : r ≤ q) : Prop :=
  coeff M (l+r) (p+q) (mul M x y) (by omega) =
    (-1 : ℤ)^(l*r) * coeff M l p x h * coeff M r q y k

lemma goodL (x : B p l) (y : B q r) (h : l ≤ p) (k : r ≤ q)
    (hp : 0 < p) (hq : 0 < q) :
    Good M (U M x) y (by omega) k ↔ Good M x y h k := by
  unfold Good
  rw [left M x y h k hp,susp M x h hp,add_mul,one_mul,pow_add]
  have E := parity M y k hq
  have A : (-1 : ℤ)^(l*r) * (-1)^r * coeff M l p x h * coeff M r q y k =
      (-1)^q * ((-1)^(l*r) * coeff M l p x h * coeff M r q y k) := by
    linear_combination -((-1 : ℤ)^(l*r) * coeff M l p x h) * E
  rw [A,mul_right_inj' (by simp : (-1 : ℤ)^q ≠ 0)]

lemma goodR (x : B p l) (y : B q r) (h : l ≤ p) (k : r ≤ q)
    (hp : 0 < p) (hq : 0 < q) :
    Good M x (U M y) h (by omega) ↔ Good M x y h k := by
  unfold Good
  rw [right M x y h k hp,susp M y k hq,mul_add,mul_one,pow_add]
  have A : (-1 : ℤ)^l * ((-1)^(l*r) * (-1)^l * coeff M l p x h * coeff M r q y k) =
      (-1)^(l*r) * coeff M l p x h * coeff M r q y k := by
    have E : (-1 : ℤ)^l * (-1)^l = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : ℤ)^(l*r) * coeff M l p x h * coeff M r q y k) * E
  exact (mul_right_inj' (by simp : (-1 : ℤ)^l ≠ 0)).symm.trans (by rw [A])

lemma down (hl : 0 < l) (x : B (p+1) (l+1)) :
    ∃ a : B p l, GenLoop.Homotopic (U M a) x := by
  let e := stepEquiv (ConnectiveSpec.spectrum M.a M.v).obj M.pos l p hl
  obtain ⟨z,hz⟩ := e.surjective (Quotient.mk' x)
  revert hz
  refine Quotient.inductionOn z fun a ha => ⟨a,?_⟩
  have he : e (Quotient.mk' a) = Quotient.mk' (U M a) :=
    congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  exact Quotient.exact (he.symm.trans ha)

lemma atOne (x : Rep i) (y : B q r) (k : r ≤ q) (hq : 0 < q) :
    Good M x y (by omega) k := by
  have pos (s : ℕ) (d : ℕ) (z : B d (s+1)) (h : s+1 ≤ d) :
      Good M x z (by omega) h := by
    induction s generalizing d with
    | zero =>
      cases d with
      | zero => omega
      | succ d => exact base M x z
    | succ s ih =>
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨a,ha⟩ := down M (by omega) z
        have H := (goodR M x a (by omega) (by omega) (by omega) (by omega)).mpr
          (ih d a (by omega))
        unfold Good at H
        rw [hom M (U M a) z _ (by omega) ha,
          hom M (mul M x (U M a)) (mul M x z) _ (by omega)
            (paired_congr _ _ (GenLoop.Homotopic.refl _) ha)] at H
        exact H
  cases r with
  | zero => exact (goodR M x y (by omega) k (by omega) hq).mp (pos 0 _ _ (by omega))
  | succ r => exact pos r q y k

lemma allLevels (x : B p l) (y : B q r) (h : l ≤ p) (k : r ≤ q)
    (hp : 0 < p) (hq : 0 < q) : Good M x y h k := by
  have pos (s : ℕ) (d : ℕ) (z : B d (s+1)) (hz : s+1 ≤ d) :
      Good M z y hz k := by
    induction s generalizing d with
    | zero =>
      cases d with
      | zero => omega
      | succ d => exact atOne M z y k hq
    | succ s ih =>
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨a,ha⟩ := down M (by omega) z
        have H := (goodL M a y (by omega) k (by omega) hq).mpr (ih d a (by omega))
        unfold Good at H
        rw [hom M (U M a) z _ (by omega) ha,
          hom M (mul M (U M a) y) (mul M z y) _ (by omega)
            (paired_congr _ _ ha (GenLoop.Homotopic.refl _))] at H
        exact H
  cases l with
  | zero => exact (goodL M x y h k hp hq).mp (pos 0 _ _ (by omega))
  | succ l => exact pos l p x h

def pointCube : B 0 0 :=
  ⟨⟨fun _ => M.m.one,continuous_const⟩, by
    rintro w ⟨i,_⟩
    exact Fin.elim0 i⟩

lemma unitCoeff : coeff M 1 1 (U M (pointCube M)) le_rfl = 1 := by
  have e : mul M M.b (pointCube M) = M.b := by
    apply GenLoop.ext
    intro w
    obtain ⟨u,v,rfl⟩ := split (p := 3) (q := 0) w
    rw [mul_apply]
    have a : Fin.append u v = u := by
      funext i
      exact Fin.append_left u v i
    rw [a]
    exact M.m.rightUnit _ _
  have h := right M M.b (pointCube M) (by decide) le_rfl (by decide)
  have b := lift M M.lift
  rw [M.norm] at b
  erw [e,b,base M M.b (U M (pointCube M)),b] at h
  simpa using h.symm

theorem product : KuLevelProductsSpec.product := by
  intro M
  refine ⟨?_,⟨U M (pointCube M),fun _ => rfl,unitCoeff M⟩,?_⟩
  · erw [lift M M.signed,map_zsmul,M.norm]
    simp
  intro l r p q h k hp hq x y z eq
  have ez : z = mul M x y := by
    apply GenLoop.ext
    intro w
    obtain ⟨u,v,rfl⟩ := split (p := p) (q := q) w
    rw [eq,mul_apply]
  rw [ez]
  exact allLevels M x y h k hp hq

end IndexGeometry.TOP05.KuLevelProducts
