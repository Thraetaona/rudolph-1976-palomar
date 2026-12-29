module

public import Frontier.RudolphLabels9F.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Topology Filter
open scoped Classical OnePoint unitInterval
open Frontier.RudolphPhase Frontier.RudolphPatternChart Frontier.RudolphSingular
  Frontier.RudolphTiles8Sphere Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair
  Frontier.RudolphStar8 Frontier.RudolphFold8 Frontier.RudolphMesh8 Frontier.RudolphBridge8
  Frontier.RudolphCount8 Frontier.RudolphCaps5Glue
namespace Frontier.RudolphLabels9

variable {Z α ι : Type} [TopologicalSpace Z]
    {f : C(Z,R)} {w : Z ≃ₜ Z} {A B u : Equiv.Perm ι} {p n : ι → Tri Z}
    {d e : Tri R} {h : C(R,Δ2)} {θ : α → ℝ}
    {b : α ≃ {x // w x = x}}

theorem distinct : Function.Injective pointAt := by
  intro i j hij
  cases i <;> cases j <;> simp_all [pointAt]

abbrev Over (f : C(Z,R)) (b : α ≃ {x // w x = x}) (c : Mark) :=
  {t : α // f (b t).val = pointAt c}

def forget (f : C(Z,R)) (b : α ≃ {x // w x = x}) :
    Over f b .one ⊕ Over f b .pole ⊕ Over f b .zero → α
  | .inl t => t.val
  | .inr (.inl t) => t.val
  | .inr (.inr t) => t.val

theorem bij (hits : ∀ t, ∃ c, f (b t).val = pointAt c) :
    Function.Bijective (forget f b) := by
  constructor
  · have inj {c d : Mark} (s : Over f b c) (t : Over f b d) (e : s.val = t.val) : c = d :=
      distinct (s.property.symm.trans ((congrArg (fun x => f (b x).val) e).trans t.property))
    rintro (s|s|s) (t|t|t) e
    all_goals
      first
      | exact congrArg Sum.inl (Subtype.ext e)
      | exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext e))
      | exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext e))
      | cases inj s t e
  intro t
  obtain ⟨c,eq⟩ := hits t
  cases c with
  | one => exact ⟨.inl ⟨t,eq⟩,rfl⟩
  | pole => exact ⟨.inr (.inl ⟨t,eq⟩),rfl⟩
  | zero => exact ⟨.inr (.inr ⟨t,eq⟩),rfl⟩

theorem assemble [Fintype ι]
    (finite : ∀ y, (f ⁻¹' {y}).Finite)
    (hits : ∀ t, ∃ c, f (b t).val = pointAt c)
    (stationary : ∀ c i, (∃ j : ℕ, u i = ((corner A B c)^j) i) →
      w (onVertex p h c i) = onVertex p h c i ∧ f (onVertex p h c i) = pointAt c)
    (rev : Bool)
    (cycles : ∀ c (q : Over f b c),
      Clocked (corner A B c) u (incident p h c (b q.val).val)
        (sense rev (θ q.val)) (forward c)) :
    Labels A B u θ := by
  have fi (c) : Fintype (Over f b c) := by
    let _ := (finite (pointAt c)).fintype
    exact Fintype.ofInjective (fun q : Over f b c =>
      (⟨(b q.val).val,q.property⟩ : ↥(f ⁻¹' {pointAt c})))
      (fun _ _ t => Subtype.ext (b.injective (Subtype.ext (congrArg (fun x : ↥(f ⁻¹' {pointAt c}) => x.val) t))))
  choose k lt shift period sign using cycles
  have full (c i) (stat : ∃ j : ℕ, u i = ((corner A B c)^j) i) :
      ∃! q : Over f b c, i ∈ incident p h c (b q.val).val := by
    obtain ⟨fix,loc⟩ := stationary c i stat
    obtain ⟨t,ht⟩ := b.surjective ⟨onVertex p h c i,fix⟩
    have he : (b t).val = onVertex p h c i := congrArg Subtype.val ht
    refine ⟨⟨t,he.symm ▸ loc⟩,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩
    intro q hq
    exact Subtype.ext (b.injective (Subtype.ext (((Finset.mem_filter.mp hq).2).symm.trans he.symm)))
  let C (c) : Corners (corner A B c) u (Over f b c) :=
    ⟨fun q => incident p h c (b q.val).val,k c,lt c,shift c,period c,full c⟩
  exact ⟨_,_,_,fi .one,fi .pole,fi .zero,C .one,C .pole,C .zero,
    Equiv.ofBijective _ (bij hits),rev,sign .one,sign .pole,sign .zero⟩

theorem labels : Label_Stmt := by
  intro Z α ι _ _ _ f w A B u p n b θ rev cov mos chars
  obtain ⟨_,both,_,_,action,_,d,e,h,fold,fp,fn,v0,v1,v2,top,bot⟩ := mos
  have H : Atlas d e h := ⟨fold,v0,v1,v2,top,bot⟩
  have obs := orbit cov.2.2.1 H fp fn both action
  have hits (t) : ∃ c, f (b t).val = pointAt c := by
    obtain ⟨c,g,eq,_,G,_⟩ := chars t
    exact ⟨c,eq ▸ G.1⟩
  apply assemble cov.2.1 hits (fun c => (obs c).1) rev
  intro c q
  obtain ⟨k,g,eq,hg,G,rot⟩ := chars q.val
  have e : k = c := distinct (G.1.symm.trans ((congrArg f eq).trans q.property))
  subst k
  rw [← eq]
  exact (obs c).2 g _ hg G rot

open Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphCaps5Mount
  Frontier.RudolphCaps5Moves Frontier.RudolphTowers

theorem actual : Actual_Stmt := by
  intro X Y E Q _ _ _ _ p s r n _ _ T K M _ _ _ L f l i a v P U D _ F ι _ A B u pos neg cov mos germ
  apply labels (b := D.fixed) (rev := true) cov mos
  intro t
  obtain ⟨k,_,_,eq,_,rot⟩ := D.location t
  obtain ⟨c,hc⟩ := germ k (by rw [← eq];exact (D.fixed t).property)
  exact ⟨c,disk D.γ k,eq.symm,((glued D.γ).2.2.1 k).1,hc,rot⟩

end Frontier.RudolphLabels9
end
