import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.UniformColumns
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ColumnLifts

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.Columns
open AnalyticSpec OperatorSpec
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} {A : ComplexAtlas X} {O : HolomorphicRingSheaf A}
  {U V : Opens X} {r m p : ℕ}
  {d : Fin r → ℤ} {q : Fin m → ℤ} {c : Fin m → Vec O U r}
  {t : Fin p → ℤ} {v : Fin p → Vec O U m}

lemma corrected.vanish (H : corrected O d q c t v) (l : V ≤ U) (g : Vec O V p) :
    comb O (res O l ∘ c) (comb O (res O l ∘ v) g) = 0 := by
  rw [combComp]
  have E : comb O (res O l ∘ c) ∘ (res O l ∘ v) = fun _ => 0 := by
    funext j
    rw [Function.comp_apply,Function.comp_apply,← resComb,(H.1 j).2]
    rfl
  rw [E]
  funext i
  simp [comb]

/-- Reduce the coefficient tuple modulo the fixed relations, keeping track
of the whole correction as well as the unchanged image. -/
lemma corrected.reduceAt (H : corrected O d q c t v) (k : ℤ) (y : X)
    (l : V ≤ U) (hy : y ∈ V) (b : Vec O V m)
    (hb : ord O d k (comb O (res O l ∘ c) b)) :
    ∃ (W : Opens X) (w : W ≤ V), y ∈ W ∧ ∃ f : Vec O W p,
      ord O q k (res O w b - comb O (res O (w.trans l) ∘ v) f) := by
  have aux (n : ℕ) (T : Opens X) (z : T ≤ U) (ht : y ∈ T)
      (a : Vec O T m) (ha : ord O q (k+n) a)
      (hd : ord O d k (comb O (res O z ∘ c) a)) :
      ∃ (W : Opens X) (w : W ≤ T), y ∈ W ∧ ∃ f : Vec O W p,
        ord O q k (res O w a - comb O (res O (w.trans z) ∘ v) f) := by
    induction n generalizing T with
    | zero =>
      refine ⟨T,le_rfl,ht,0,?_⟩
      have Z : comb O (res O ((le_refl T).trans z) ∘ v) 0 = 0 := by
        funext i
        simp [comb]
      rw [Z,sub_zero]
      rw [Nat.cast_zero,add_zero] at ha
      exact ordRes ha le_rfl
    | succ n ih =>
      obtain ⟨B,u,hu,g,_,D⟩ := H.2 T z _ a ha (ordMono hd (by omega)) y ht
      rw [show k + (↑(n+1) : ℤ) - 1 = k + n by omega] at D
      have E : ord O d k (comb O (res O (u.trans z) ∘ c)
          (res O u a - comb O (res O (u.trans z) ∘ v) g)) := by
        rw [combSub,H.vanish,sub_zero]
        have F := ordRes hd u
        rw [resComb] at F
        exact F
      obtain ⟨W,w,hw,f,hf⟩ := ih B (u.trans z) hu _ D E
      refine ⟨W,w.trans u,hw,res O w g + f,?_⟩
      have R (P Q : Vec O B m) : res O w (P-Q) = res O w P - res O w Q := by
        funext i
        exact map_sub (restrictOp O (homOfLE w)) _ _
      rw [R,resComb] at hf
      rw [combAdd,← sub_sub]
      exact hf
  obtain ⟨T,z,ht,s,hs⟩ := bounds O q (fun _ : Fin 1 => b) y hy
  have D := ordRes hb z
  rw [resComb] at D
  obtain ⟨W,w,hw,f,hf⟩ := aux (s 0 - k).toNat T (z.trans l) ht (res O z b)
    (ordMono (hs 0) (by omega)) D
  exact ⟨W,w.trans z,hw,f,hf⟩

theorem cancellation : cancellationType.{u} := by
  intro X A O U r m p d q c t v _hc H
  constructor
  · intro y _ V l hy k b hb
    obtain ⟨W,w,hw,f,hf⟩ := H.reduceAt k y l hy b hb
    refine ⟨W,w,hw,_,hf,?_⟩
    rw [combSub,H.vanish,sub_zero,resComb]
    rfl
  · intro V l b hb y hy
    let N := Finset.univ.sup (fun i => (-q i).toNat)
    let k : ℤ := -↑N - 1
    have D : ord O d k (comb O (res O l ∘ c) b) := by
      rw [hb]
      exact fun i => AddSubgroup.zero_mem _
    obtain ⟨W,w,hw,f,hf⟩ := H.reduceAt k y l hy b D
    refine ⟨W,w,hw,f,(sub_eq_zero.mp ?_).symm⟩
    funext i
    have L : (-q i).toNat ≤ N :=
      Finset.le_sup (f := fun j => (-q j).toNat) (Finset.mem_univ i)
    have Z := hf i
    rw [filtration_negative O _ (by dsimp [k]; omega)] at Z
    exact Z

theorem uniformColumns : uniformColumnsType.{u} := by
  intro X A O n e U l r m d a b ha x hx
  obtain ⟨V,w,hv,p,q,c,ι,I,C,_,s,t,v,H⟩ := lifts O e l d a b ha x hx
  obtain ⟨S,K⟩ := cancellation O d q c t v (fun j => (C j).1) H
  refine ⟨V,w,hv,p,q,c,ι,I,C,?_,s,t,v,H,K⟩
  intro y hy W z hw k g hg
  let F : Fin m → Vec O W p := fun j => Pi.single (ι j) 1
  have E : comb O (res O z ∘ c) (comb O F g) =
      comb O (res O z ∘ (res O w ∘ a)) g := by
    rw [combComp]
    apply congrArg (fun D => comb O D g)
    funext j
    rw [Function.comp_apply,show F j = Pi.single (ι j) 1 from rfl,oneComb,
        Function.comp_apply,(I j).2]
    rfl
  rw [← E] at hg ⊢
  exact S y hy W z hw k _ hg

end JointExpansions.AN19.Columns
