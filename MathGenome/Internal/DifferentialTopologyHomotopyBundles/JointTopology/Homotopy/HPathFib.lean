import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HReplacements
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_5

noncomputable section
universe u v
namespace JointTopology.Homotopy.HPathFib
open HCG HReplacements C1_5
open scoped unitInterval

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def track (f : C(X,Y)) : C(mappingPath f, pathSpace Y) :=
  ⟨fun z => (forgetK z).val.2, (continuous_subtype_val.comp continuous_forgetK).snd⟩

private theorem path_ext {f : C(X,Y)} {z w : mappingPath f}
    (h : pathSource f z = pathSource f w)
    (e : ∀ s, forgetK (track f z) s = forgetK (track f w) s) : z = w :=
  forgetK.injective (Subtype.ext (Prod.ext h
    (forgetK.injective (ContinuousMap.ext e))))

theorem endpoint : Spec.endpointType.{u} := by
  intro X Y _ _ _ _ f
  refine ⟨inferInstance, continuous_pathProj f, ?_⟩
  intro A _ _ h a seam
  let b : C(A × I,Y) := ⟨_, h.continuous.comp (HCGMaps.product A I)⟩
  obtain ⟨F, h0, rule⟩ := HCGMaps.append ((track f).comp a) b seam
  have start (x : A) (t : I) : forgetK (F (x,t)) 0 = f (pathSource f (a x)) :=
    ((rule x t 0).1 0 (by simp)).trans (forgetK (a x)).property
  let := HCGMaps.generatedProduct A I
  let L : C(A × I,mappingPath f) :=
    ⟨fun p => forgetK.symm ⟨(pathSource f (a p.1), F p), start p.1 p.2⟩,
      continuous_toK (Continuous.subtype_mk
        (((continuous_pathSource f).comp (a.continuous.comp continuous_fst)).prodMk F.continuous)
        _)⟩
  refine ⟨⟨_, L.continuous.comp continuous_forgetK⟩, ?_, ?_⟩
  · intro x
    refine path_ext (f := f) ?_ ?_
    · rfl
    intro s
    exact congrArg (fun ω : pathSpace Y => forgetK ω s) (h0 x)
  · intro x t
    exact (rule x t 1).2 t (by simp)

theorem shrink : Spec.shrinkType.{u} := by
  intro X Y _ _ _ _ f
  refine ⟨continuous_constantPath f, continuous_pathSource f, path_retract f, ?_⟩
  obtain ⟨S, hs⟩ := HCGMaps.shorten Y
  let F : C(mappingPath f × I, pathSpace Y) :=
    ⟨fun p => S (track f p.1,p.2),
      S.continuous.comp (((track f).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have start (z : mappingPath f) (t : I) :
      forgetK (F (z,t)) 0 = f (pathSource f z) := by
    refine (hs (track f z) t 0).trans ?_
    rw [mul_zero]
    exact (forgetK z).property
  let := HCGMaps.generatedProduct (mappingPath f) I
  let L : C(mappingPath f × I, mappingPath f) :=
    ⟨fun p => forgetK.symm ⟨(pathSource f p.1, F p), start p.1 p.2⟩,
      continuous_toK (Continuous.subtype_mk
        (((continuous_pathSource f).comp continuous_fst).prodMk F.continuous) _)⟩
  refine ⟨⟨_, L.continuous.comp continuous_forgetK⟩, ?_, ?_, ?_,
    fun z t => ⟨rfl, hs (track f z) t⟩⟩
  · intro z
    refine path_ext (f := f) ?_ ?_
    · rfl
    intro s
    refine (hs (track f z) 0 s).trans ?_
    rw [zero_mul]
    exact (forgetK z).property
  · intro z
    refine path_ext (f := f) ?_ ?_
    · rfl
    intro s
    refine (hs (track f z) 1 s).trans ?_
    rw [one_mul]
  · intro x t
    refine path_ext (f := f) ?_ ?_
    · rfl
    exact hs (track f (constantPath f x)) t

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]

def pullbackProjection (p : C(E,B)) (g : C(X,B)) : C(kPullback p g, X) :=
  ⟨fun z => (forgetK z).val.2, (continuous_subtype_val.comp continuous_forgetK).snd⟩

theorem pullbackLifting (p : C(E,B)) (g : C(X,B))
    (A : Type v) [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} (kProd A I)]
    (hp : HasHomotopyLiftingProperty p A) :
    HasHomotopyLiftingProperty (pullbackProjection p g) A := by
  intro h a ha
  let e : C(A,E) := ⟨fun x => (forgetK (a x)).val.1,
    (continuous_subtype_val.comp (continuous_forgetK.comp a.continuous)).fst⟩
  obtain ⟨L,h0,hL⟩ := hp (g.comp h) e
    (fun x => (forgetK (a x)).property.trans (congrArg g (ha x)))
  have compat (z : kProd A I) : p (L z) = g (h z) :=
    hL (forgetK z).1 (forgetK z).2
  refine ⟨⟨fun z => forgetK.symm ⟨(L z,h z), compat z⟩,
    HCGMaps.liftContinuous (Continuous.subtype_mk (L.continuous.prodMk h.continuous) compat)⟩,
    ?_, fun _ _ => rfl⟩
  intro x
  exact forgetK.injective (Subtype.ext (Prod.ext (h0 x) (ha x).symm))

theorem pullback : Spec.pullbackType.{u} := by
  intro E B X _ _ _ _ _ _ p g
  refine ⟨inferInstance, pullbackProjection p g, fun _ => rfl, ?_, ?_⟩
  · intro hp A _ _
    exact pullbackLifting p g A (hp A)
  · intro hp m
    let := HCGMaps.raiseProbes.{0,u} (kProd (Fin m → I) I)
    exact pullbackLifting p g (Fin m → I) (hp m)

end JointTopology.Homotopy.HPathFib
